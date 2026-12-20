"""Check this release's Palomar files. Requires PyYAML. Run Comparator separately."""
import json
import os
from pathlib import Path
import re

import yaml

from verify import ALLOWED, ROOT, require, run, sha, unique_fields


class MetadataLoader(yaml.SafeLoader):
    """Disallow duplicate mapping keys and YAML merges in the submission."""

    def construct_mapping(self, node, deep=False):
        require(all(key.tag == 'tag:yaml.org,2002:str' for key, _ in node.value),
                'Expected string keys without YAML merges')
        return unique_fields(self.construct_pairs(node, deep=deep))


def sources():
    count = 0
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in {'.git', '.lake'}]
        for name in files:
            if not name.endswith('.lean'):
                continue
            p = Path(directory) / name
            require(p.is_file() and not p.is_symlink(), p)
            data = p.read_bytes()
            # The only preambles in this release are ordinary copyright comments.
            code = re.sub(rb'^(?:\s*/-(?![-!]).*?-/)*\s*', b'', data, flags=re.S)
            require(code.startswith(b'module\n') and len(data.splitlines()) <= 10_000, p)
            count += 1
    require(count == 285, f'Unexpected source count {count}')
    print('Checked module headers and line limits in 285 Lean files.')


def comparison():
    # These exact statement and proof modules were reviewed together. The library
    # is independently bound and audited by verify.py. Never import both modules.
    for name, digest in {
        'Challenge.lean': 'f15d2cc80bed5016e6871da5c4fc41e22c753a703edecc0e67b02fba92e28e18',
        'Solution.lean': 'd0ecf00f38ec6c50520d7723b1fa12e920dad4e57cf40a08ba643124b4991819',
    }.items():
        require(sha(ROOT / name) == digest, f'Review changes to {name}')
    challenge = (ROOT / 'Challenge.lean').read_text(encoding='utf-8')
    solution = (ROOT / 'Solution.lean').read_text(encoding='utf-8')
    require(len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 102400,
            'Challenge exceeds the size limit')
    names = re.findall(r'^theorem (\w+) :', challenge, re.M)
    imports = re.findall(r'^public import (SurfaceEnergies\.\S+)', solution, re.M)
    require(len(imports) == len(set(names)) == len(names) == 10, 'Expected ten statements')
    for module, name in zip(imports, names):
        original = (ROOT / (module.replace('.', '/') + '.lean')).read_text(encoding='utf-8')
        start = original.index('theorem ' + name + ' :')
        end = original.index('\nby exact SurfaceEnergies.Providers.' + name + '\n', start)
        signature = original[start:end]
        require(signature + '\nby sorry\n' in challenge, f'Challenge mismatch for {name}')
        require(signature + '\nby exact _root_.SurfaceEnergies.' + name + '\n' in solution,
                f'Solution mismatch for {name}')
    targets = ['SurfaceEnergies.Palomar.' + name for name in names]
    config = json.loads((ROOT / 'comparator.json').read_bytes(), object_pairs_hook=unique_fields)
    require(config == dict(challenge_module='Challenge', solution_module='Solution',
                           theorem_names=targets, enable_nanoda=True,
                           permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
            and config['enable_nanoda'] is True, 'Unexpected Comparator configuration')
    print('Checked ten theorem signatures, proof references and Comparator targets.')
    return targets


def metadata(targets):
    data = (ROOT / 'formalization.yaml').read_bytes()
    require(len(data) <= 256 * 1024, 'Metadata is too large')
    meta = yaml.load(data.decode('utf-8'), Loader=MetadataLoader)
    project = meta['project']
    require(meta['version'] == 'v0.4' and project['license'] == 'Apache-2.0' and
            sha(ROOT / 'LICENSE') == 'b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1',
            'Check metadata version or license')
    authors = ['Aelson Sobral', 'Eduardo V. Teixeira', 'José Miguel Urbano']
    require(project['authors'] == authors, 'Check formalization authors and order')
    require(project['responsible_maintainers'] == ['Aelson Sobral'], 'Check sole maintainer')
    require(project['name'].strip() and project['description'].strip(), 'Check project details')
    require(meta['classification']['arxiv'] == ['math.AP', 'math.OC'] and
            meta['classification']['msc2020'] == ['49N60', '49Q05', '35R35', '35A21'],
            'Check subject classifications')
    require(any(s['title'] == project['name'] and s['relationship'] == 'formalizes'
                for s in meta['sources']), 'Missing paper')
    methods = meta['automation']['methods']
    require(isinstance(methods, list) and methods and all(m['method'].strip() for m in methods)
            and meta['review']['status'].strip() and meta['status']['scope'].strip(),
            'Missing disclosure')
    status = meta['status']
    require(status['sorry_count'] == status['sorry_in_definitions'] == 0
            and sorted(status['axioms']) == sorted(ALLOWED), 'Inconsistent proof status')
    statements = meta['alignment']['statements']
    labels = re.findall(r'^/-- ((?:Lemma|Remark|Theorem) [0-9]+\.[0-9]+)[.,]',
                        (ROOT / 'Challenge.lean').read_text(encoding='utf-8'), re.M)
    require(meta['alignment']['namespace'] == 'SurfaceEnergies.Palomar' and
            [s['lean'] for s in statements] == targets and
            [s['source'].split(',')[0] for s in statements] == labels and
            all(s['note'].strip() for s in statements),
            'Check the source correspondence for each Comparator target')
    print('Checked selected metadata fields and the ten alignment entries.')


def check_solution(targets):
    """Compare the actual definition values, including all implicit arguments."""
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'ELAN_TOOLCHAIN', 'LEAN_SYSROOT', 'LAKE_PACKAGES_DIR'):
        os.environ.pop(key, None)
    groups = {
        'ASU': 'E test wp interior_region wp_loc wp_zero representative free_boundary',
        'SurfaceEnergies': ('Point is_test H1 zero_trace is_replacement has_energy '
                            'local_minimizer smooth_domain has_bracket admissible_at '
                            'has_modulus has_weight logPotential'),
    }
    probe = ['module', 'import Solution']
    for namespace, names in groups.items():
        prefix = 'SurfaceEnergies.Palomar.' + ('ASU.' if namespace == 'ASU' else '')
        for name in names.split():
            probe.append(f'example : @{prefix}{name} = @{namespace}.{name} := rfl')
    probe.extend('#print axioms ' + name for name in targets)
    run('lake', '--no-cache', '--no-build', 'build', 'Challenge', 'Solution')
    output = run('lake', 'env', 'lean', '--stdin', source='\n'.join(probe) + '\n')
    lines = output.splitlines()
    require(len(lines) == len(targets), output or 'No axiom report')
    for name, line in zip(targets, lines):
        prefix = f"'{name}' depends on axioms: ["
        require(line.startswith(prefix) and line.endswith(']') and
                sorted(line[len(prefix):-1].split(', ')) == sorted(ALLOWED), line)
    print('Lean checked 21 definition equalities and the axioms of all ten solutions.')


if __name__ == '__main__':
    sources()
    selection = comparison()
    metadata(selection)
    check_solution(selection)
