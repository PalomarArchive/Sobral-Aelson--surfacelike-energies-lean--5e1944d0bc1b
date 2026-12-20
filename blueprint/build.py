"""Rebuild a mathematical reading guide or check both editions using the standard library."""
import argparse
import base64
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "src"
NAME = "SurfaceEnergies."
NUMBERED = {
    "replacement_energy_identity": "Lemma 2.1", "oscillation_decay": "Lemma 2.2",
    "universal_regularity": "Theorem 3.1", "holder_and_precompact": "Remark 3.1",
    "exponent_range": "Remark 3.2", "no_linear_growth": "Theorem 5.1",
    "small_or_bounded_gradient": "Lemma 5.1", "log_lipschitz": "Theorem 5.2",
}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def digest(contents):
    return hashlib.sha256(contents).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def declarations():
    """Read complete public declarations, including theorem bodies, and their proof modules."""
    folder = HERE.parent / "SurfaceEnergies"
    paths = sorted(p for sub in ("Frozen", "Supporting") for p in (folder / sub).glob("*.lean"))
    records = {}
    for path in paths:
        source = read(path)
        match = re.search(r"^((?:@\[[^\n]*\] )?(?:noncomputable )?(def|theorem) (\w+)\b.*)"
                          r"\nend SurfaceEnergies\nend\nend\s*\Z", source, re.M | re.S)
        require(match, f"Cannot read the full declaration in {path}")
        lean, kind, name = match.groups()
        require(name not in records, f"Repeated declaration {name}")
        proof = ""
        provider = ""
        if kind == "theorem":
            module = folder / "Providers" / path.name
            provider = module.relative_to(HERE.parent).as_posix()
            proof = read(module)
            require(lean.endswith("by exact SurfaceEnergies.Providers." + name), name)
            require(re.search(r"^(?:public )?theorem " + re.escape(name) + r"\b", proof, re.M),
                    f"Missing proof for {name} in {provider}")
        records[name] = dict(lean=lean, definition=kind == "def",
                             origin=path.relative_to(HERE.parent).as_posix(),
                             provider=provider, proof=proof)
    require(sum(r["definition"] for r in records.values()) == 16 and len(records) == 44,
            "Expected 16 definitions and 28 theorem declarations")
    require({r["provider"] for r in records.values() if r["proof"]} ==
            {p.relative_to(HERE.parent).as_posix() for p in (folder / "Providers").glob("*.lean")},
            "Incomplete proof module coverage")
    return records


def inputs():
    commands = declarations()
    records, names = [], []
    section, heading = None, None
    for line in read(SRC / "contents.tex").splitlines():
        if not line or line == r"\clearpage" or line.startswith((r"\section{", r"\input{figures/")):
            continue
        group = re.fullmatch(r"\\spread\{([^}]+)\}\{([^}]+)\}", line)
        if group:
            section, heading = group.groups()
            continue
        cmd = re.fullmatch(r"\\input\{nodes/(\w+)\}", line)
        require(cmd and section, f"Bad contents line {line}")
        name = cmd[1]
        tex = read(SRC / "nodes" / (name + ".tex"))
        head, body = tex.split("\n", 1)
        match = re.fullmatch(r"\\record" + r"\{([^{}]+)\}" * 5, head)
        require(match, "Bad record header " + head)
        key, slug, tag, short, title = match.groups()
        require(name == slug and key == f"{len(names)+1:02d}" and name not in names, name)
        statement, label, tail = re.split(r"\n\\plan\{([^}]+)\}\n", body)
        plan, uses = tail.split("\n\\depends\n")
        require(plan.strip() and statement.strip() and uses.endswith("\\finish\n"), name)
        links = []
        for edge in uses.splitlines()[:-1]:
            m = re.fullmatch(r"\\edge\{(\d\d)\}\{(\w+)\}\{(.+)\}", edge)
            require(m and 1 <= int(m[1]) <= len(names) and names[int(m[1])-1] == m[2],
                    "Missing or non-earlier dependency " + edge)
            require(all(e["to"] != m[2] for e in links), "Repeated link " + edge)
            links.append(dict(to=m[2], why=m[3]))
        names.append(name)
        command = commands[name]
        require(command["definition"] == (tag == "Definition"), "Role mismatch " + name)
        if name in NUMBERED:
            require(NUMBERED[name] == tag, "Number mismatch " + name)
        records.append(dict(id=key, name=name, tag=tag, short=short, title=title,
                            chapter=section, heading=heading, page=None, statement=statement.strip(),
                            plan=plan.strip(), label=label, links=links, numbered=name in NUMBERED,
                            **command))
    require(set(names) == set(commands) == {p.stem for p in (SRC / "nodes").glob("*.tex")},
            "Entry coverage differs from the public declarations")
    require(read(HERE / "lean_decls").splitlines() == [NAME + n for n in names], "Name list mismatch")
    require(sum(x["numbered"] for x in records) == 8, "Numbered result coverage")
    print(f"{len(names)} entries · {sum(len(x['links']) for x in records)} links · "
          "all eight numbered results")
    return records


def fingerprint(rows, binary, template):
    files = [*sorted(p for p in SRC.rglob("*") if p.is_file() and p.suffix in {".html", ".tex", ".js"}),
             HERE / "build.py", HERE / "render.cjs", HERE / "package.json", HERE / "KATEX-LICENSE.txt"]
    data = [[p.relative_to(HERE).as_posix(), digest(p.read_bytes())] for p in files]
    return digest(json.dumps([rows, data, digest(binary), digest(template.encode())], sort_keys=True).encode())


def pdf(rows, temp):
    for _ in range(3):
        result = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                                 "-interaction=nonstopmode", "-output-directory", temp, "blueprint.tex"],
                                cwd=SRC, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout.decode(errors="replace")[-2200:])
    log = (temp / "blueprint.log").read_text(errors="replace")
    bad = re.findall(r"^.*(?:Overfull|Missing character|undefined references|Label\(s\) may have changed).*$",
                     log, re.M)
    require(not bad, "\n".join(bad))
    # A section can span several pages and several entries can share a page.
    # Use the same labels as the print indexes for the reader's page targets.
    labels = re.findall(r"\\newlabel\{node:(\w+)\}\{\{[^}]*\}\{(\d+)\}", read(temp / "blueprint.aux"))
    require([name for name, _ in labels] == [r["name"] for r in rows], "PDF entry labels differ")
    for row, (_, page) in zip(rows, labels):
        row["page"] = int(page)


def verify(folder, rows):
    html = read(folder / "blueprint.html")
    binary = (folder / "blueprint.pdf").read_bytes()
    payload = re.search(r'<script id="records" type="application/json">(.+?)</script>', html, re.S)
    require(payload, "Reader data missing")
    data = json.loads(payload[1])
    require(len(data["rows"]) == len(rows), "Missing reader entries")
    for r, item in zip(rows, data["rows"]):
        if r["page"] is None:
            # In read-only mode the build identity binds the page map to the exact PDF.
            r["page"] = item["page"]
        require(type(r["page"]) is int and r["page"] > 0, "Bad page")
        for field, expected in r.items():
            if field not in {"statement", "plan", "links"}:
                require(item[field] == expected, "Reader mismatch " + r["name"] + " " + field)
        require(item["search"] == r["statement"] + " " + r["plan"], "Stale article " + r["name"])
        require([e["to"] for e in item["links"]] == [e["to"] for e in r["links"]], "Link mismatch")
        require('id="v' + r["id"] + '"' in data["graphs"][r["name"]], "Missing diagram")
    match = re.search(r'<meta name="blueprint-inputs" content="([0-9a-f]{64})">', html)
    require(match, "Reader fingerprint missing")
    template = html[:match.start(1)] + "@@STAMP@@" + html[match.end(1):]
    require(match[1] == fingerprint(rows, binary, template),
            "Stale blueprint sources, page links, PDF or declarations")
    require(data["graphs"]["all"].count('class="edge"') == sum(len(r["links"]) for r in rows),
            "Incomplete dependency map")
    require(binary.startswith(b"%PDF-") and binary.rstrip().endswith(b"%%EOF"), "Bad PDF")
    match = re.search(r'<script id="pdf-data" type="text/plain">([A-Za-z0-9+/=]+)</script>', html)
    require(match and base64.b64decode(match[1], validate=True) == binary, "Embedded PDF differs")
    require(not re.search(r'<(?:link|script|img|iframe)\b[^>]*\b(?:href|src)="https?://', html),
            "Reader requests an external resource")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify without rebuilding or running Lean")
    opt = parser.parse_args()
    rows = inputs()
    if not opt.check:
        with tempfile.TemporaryDirectory() as d:
            temp = Path(d)
            pdf(rows, temp)
            (temp / "entries.json").write_text(json.dumps(dict(rows=rows)), encoding="utf-8")
            subprocess.run(["node", HERE / "render.cjs", temp], check=True, cwd=HERE)
            html = temp / "blueprint.html"
            template = read(html)
            require(template.count("@@STAMP@@") == 1, "Reader template")
            stamp = fingerprint(rows, (temp / "blueprint.pdf").read_bytes(), template)
            html.write_text(template.replace("@@STAMP@@", stamp), encoding="utf-8")
            verify(temp, rows)
            for fn in ["blueprint.pdf", "blueprint.html"]:
                (HERE / fn).write_bytes((temp / fn).read_bytes())
    verify(HERE, rows)
    print("All 44 declarations, 28 proof modules, page links and the embedded PDF agree.")

if __name__ == "__main__":
    main()
