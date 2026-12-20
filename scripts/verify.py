"""Audit the compiled library and its mathematical interfaces or replay it with Lean.

Adapted for SurfaceEnergies from the ASU verifier at 93fbea6d under Apache-2.0.
See NOTICE.md for credits. Run from an unchanged release after 'lake build'.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / '.lake/build/lib/lean'
INDEX = ROOT / 'blueprint/lean_decls'
INTERFACES = ROOT / 'tests/Interfaces.lean'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
# The reference digests describe one release. Do not regenerate them to resolve a failure.
SOURCE = '5cadef1d394c4652721e3ec7132940d20578324dbaad039b6f36d47d095242bd'
GRAPH = '00ec09fa2c51a62d0d03316aa5ccb8357e499c65cb83c67a07195deffe5926fd'
PINS = {
    'lakefile.toml': 'e0382397f5ac8f7bce39e7bdda42265ff2436fc3a2fad63b8d4f875b97fc4562',
    'lake-manifest.json': '3f075e7ee242d3fb5389787c4c93de525b02dda49bd9d9d774885e29f271868c',
    'lean-toolchain': 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
    'tests/Interfaces.lean': '06c3550df348d700d6aa158468627051bdd072e060e0e6a83622ae64b7424193',
    'blueprint/lean_decls': '4a3c3b5969abc8d13299b0e55df59e83eee44caae074dd1bed0c5d8e92652b20',
}
SUFFIXES = ('.olean', '.olean.private', '.olean.server')


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, source=None):
    result = subprocess.run(args, cwd=ROOT, input=source, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    require(result.returncode == 0, result.stdout or f'Failed command {args}')
    return result.stdout


def digest(data):
    return hashlib.sha256(data.encode('utf-8')).hexdigest()


def sha(path):
    require(path.is_file() and path.resolve() == path, f'Missing file or symbolic link: {path}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_files():
    files = [ROOT / 'SurfaceEnergies.lean']
    for directory in ('SurfaceEnergies', 'ASU'):
        files.extend((ROOT / directory).rglob('*.lean'))
    return sorted(files, key=lambda p: p.relative_to(ROOT).as_posix())


def inventory():
    for name, expected in PINS.items():
        require(sha(ROOT / name) == expected, 'Changed release input ' + name)
    files = source_files()
    paths = ''.join(f'{p.relative_to(ROOT).as_posix()} {sha(p)}\n' for p in files)
    require(len(files) == 282 and digest(paths) == SOURCE, 'Unexpected library sources')
    names = sorted('.'.join(p.relative_to(ROOT).with_suffix('').parts) for p in files)
    require(len(set(names)) == 282, 'Duplicate module')

    # The digest above binds all source bytes. These simple scans are diagnostics
    # for this library's header conventions, not a parser for arbitrary Lean.
    for p in files + [INTERFACES]:
        code = re.sub(r'/-.*?-/|--[^\n]*', ' ', p.read_text(encoding='utf-8'), flags=re.S)
        require(code.lstrip().startswith('module\n'), f'Missing module header in {p}')
        require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|native_decide|'
                              r'implemented_by|extern|run_tac|run_cmd|opaque)\b|#eval|'
                              r'\bset_option\s+(?!autoImplicit false\b)', code), f'Review {p}')
        for dep in re.findall(r'^(?:public )?import (\S+)', code, re.M):
            require(dep in names or dep.startswith('Mathlib.'), f'Unknown import {dep}')
            if p.is_relative_to(ROOT / 'ASU'):
                require(not dep.startswith('SurfaceEnergies'), f'Reverse dependency in {p}')

    packages = json.loads((ROOT / 'lake-manifest.json').read_bytes())['packages']
    require(len(packages) == 9, 'Dependency count')
    for pkg in packages:
        dep = ROOT / '.lake/packages' / pkg['name']
        require(dep.is_dir() and dep.resolve() == dep, f'Check dependency {dep}')
        require(run('git', '-C', dep, 'rev-parse', 'HEAD').strip() == pkg['rev'], pkg['name'])
        require(not run('git', '--no-optional-locks', '-C', dep, 'status', '--porcelain',
                        '--untracked-files=no').strip(), 'Modified dependency ' + pkg['name'])
    run('lake', '--no-cache', '--no-build', 'build')
    for suffix in SUFFIXES:
        expected = {LIB / (n.replace('.', '/') + suffix) for n in names}
        # The optional Comparator targets are separate from both audited libraries.
        optional = {LIB / (name + suffix) for name in ('Challenge', 'Solution')}
        require(set(LIB.rglob('*' + suffix)) - optional == expected, f'Unexpected {suffix} inventory')
    print('Verified 282 modules, nine dependency revisions and the release inputs.', flush=True)
    return names


def fingerprints(names):
    paths = source_files() + [ROOT / name for name in PINS] + [Path(__file__).resolve()]
    for name in names:
        paths.extend(LIB / (name.replace('.', '/') + s) for s in SUFFIXES)
    return {p: sha(p) for p in paths}


def replay(names):
    print('Replaying the two libraries against their imports.', flush=True)
    seen = []
    with subprocess.Popen(['lake', 'env', 'leanchecker', '--verbose', 'ASU', 'SurfaceEnergies'],
                          cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True) as proc:
        diagnostics = []
        for line in proc.stdout:
            if line.startswith('replaying '):
                seen.append(line.strip()[10:])
                if len(seen) % 25 == 0:
                    print('Replay progress', len(seen), 'of', len(names), flush=True)
            else:
                diagnostics.append(line)
        status = proc.wait()
    require(not diagnostics, ''.join(diagnostics))
    require(status == 0, f'Kernel replay failed (exit {status})')
    require(Counter(seen) == Counter(names), 'Incomplete or duplicate kernel replay')
    print('Lean kernel replay passed for all 282 modules exactly once.')


# Import private declarations too. A bounded number of modules per command
# keeps the standard elaboration budgets in force.
PROBE = r'''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[NAMES]
  let mut owners : Std.HashMap Nat Name := {}
  for idx in [:env.header.moduleNames.size] do
    let owner := env.header.moduleNames[idx]!
    if selected.contains owner then owners := owners.insert idx owner
  unless owners.size == selected.size do throwError "missing module"
  let items := env.constants.fold (init := #[]) fun acc name info =>
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      match owners[idx.toNat]? with
      | none => acc
      | some owner => acc.push (owner, name, info)
  for (owner, name, info) in items do
    if info.isUnsafe || info.isPartial then throwError "unsafe or partial declaration: {name}"
    let axioms ← Lean.collectAxioms name
    let body := info.value? (allowOpaque := true)
    let uses := match body with
      | some e => e.getUsedConstants.filter fun c => (`ASU).isPrefixOf c || (`STU).isPrefixOf c ||
        (`SurfaceEnergies).isPrefixOf c || (`_private).isPrefixOf c
      | none => #[]
    let row := Json.mkObj [
      ("module", toJson owner.toString), ("name", toJson name.toString),
      ("axioms", toJson (axioms.map Name.toString)), ("body", toJson body.isSome),
      ("uses", toJson (uses.map Name.toString))]
    liftIO <| IO.println ("ROW " ++ row.compress)
  liftIO <| IO.println ("COUNT " ++ toString items.size)
'''


def unique_fields(entries):
    require(len(dict(entries)) == len(entries), 'Duplicate field')
    return dict(entries)


def audit(modules):
    source = 'module\nimport Lean\n' + ''.join('import all ' + n + '\n' for n in modules)
    groups = [modules[i:i + 48] for i in range(0, len(modules), 48)]
    for group in groups:
        source += PROBE.replace('NAMES', ', '.join('`' + n for n in group))
    rows = {}
    pos = count = 0
    for line in run('lake', 'env', 'lean', '--stdin', source=source).splitlines():
        require(pos < len(groups), line)
        if line == f'COUNT {count}':
            pos += 1
            count = 0
            continue
        require(line.startswith('ROW '), line)
        row = json.loads(line[4:], object_pairs_hook=unique_fields)
        require(set(row) == {'name', 'module', 'body', 'axioms', 'uses'} and
                isinstance(row['name'], str) and row['body'] is True and
                all(isinstance(row[k], list) and all(isinstance(x, str) for x in row[k])
                    for k in ('axioms', 'uses')), line)
        name = row['name']
        require(name not in rows and row['module'] in groups[pos], f'Bad owner or duplicate {name}')
        require(set(row['axioms']) <= ALLOWED, (name, row['axioms']))
        rows[name] = row
        count += 1
    require(pos == len(groups) and len(rows) == 1016, 'Incomplete declaration audit')
    graph = sorted((n, row['module'], sorted(row['uses'])) for n, row in rows.items())
    require(digest(json.dumps(graph)) == GRAPH, 'Owners or local proof dependencies changed')

    targets = INDEX.read_text(encoding='utf-8').splitlines()
    require(len(targets) == len(set(targets)) == 44, 'Invalid declaration index')
    proved = 0
    for name in targets:
        require(name in rows, 'Missing ' + name)
        row = rows[name]
        require(row['module'].startswith(('SurfaceEnergies.Frozen.', 'SurfaceEnergies.Supporting.')),
                f'Unexpected owner of {name}')
        provider = name.replace('SurfaceEnergies.', 'SurfaceEnergies.Providers.', 1)
        if provider in rows:
            stem = row['module'].split('.')[-1]
            require(rows[provider]['module'] == 'SurfaceEnergies.Providers.' + stem and
                    row['uses'] == [provider], f'Check proof of {name}')
            print(name, ', '.join(sorted(row['axioms'])) or 'no axioms')
            proved += 1
    require(proved == 28, 'Missing theorem proofs')
    print('Axiom audit passed for all 1,016 declarations including 28 public theorems.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='Replay proofs separately.')
    args = parser.parse_args()
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH', 'ELAN_TOOLCHAIN', 'LEAN_SYSROOT', 'LAKE_PACKAGES_DIR'):
        os.environ.pop(key, None)
    if args.replay:
        os.environ['LEAN_NUM_THREADS'] = '1'
    else:
        os.environ.setdefault('LEAN_NUM_THREADS', '3')
    names = inventory()
    before = fingerprints(names)
    if args.replay:
        replay(names)
    else:
        audit(names)
        log = run('lake', 'env', 'lean', 'tests/Interfaces.lean')
        require(not log.strip(), log)
        print('Checked 24 definition equations and 28 theorem types.')
    require(inventory() == names and fingerprints(names) == before, 'Verification inputs changed')
    print('All verification inputs remained stable.')


if __name__ == '__main__':
    main()
