"""Generate a standalone proof browser from Lean's compiler-produced .ilean index."""
from collections import defaultdict
from html import escape
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
OUT = ROOT / "site"
REPO = "https://github.com/coharuhi/arithmetic"
REV = sys.argv[1] if len(sys.argv) > 1 else "main"
if not re.fullmatch("main|[0-9a-f]{40}", REV):
    raise SystemExit("Pass a source commit SHA or omit it for local builds")


def read_index(environment):
    """Only take current source files. Offsets in .ilean use zero-based UTF-16."""
    modules, decls = {}, {}
    for path in sorted(LEAN.glob("FiniteBasis/**/*.lean")):
        relative = path.relative_to(LEAN)
        info = LEAN / ".lake/build/lib/lean" / relative.with_suffix(".ilean")
        if not info.exists() or info.stat().st_mtime < path.stat().st_mtime:
            raise SystemExit(f"Run lake build to refresh {relative}")
        index = json.loads(info.read_text())
        module = index["module"]
        lines = path.read_text().splitlines(keepends=True)
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line))

        def position(row, column):
            if row == len(lines) and not column:
                return offsets[-1]
            line = lines[row]
            if not line.isascii():
                column = len(line.encode("utf-16-le")[:2*column].decode("utf-16-le"))
            return offsets[row] + column

        refs = defaultdict(list)
        for key, entry in index["references"].items():
            symbol = json.loads(key).get("c", {})
            if not symbol.get("m", "").startswith("FiniteBasis"):
                continue
            name = symbol["n"]
            # Lean can record a top-level definition in references without an
            # entry in decls. Recover its complete range from the environment.
            if entry["definition"] and name not in index["decls"] and name in environment:
                r = environment[name]
                if r["column"] == 0:
                    index["decls"][name] = [r["start"]-1, 0, r["stop"]-1, r["endColumn"]]
            for line, col, end, stop, *_ in entry["usages"]:
                refs[line].append((position(line, col), position(end, stop), symbol["n"]))
        source = "".join(lines)
        title = re.search(r"^# (.+)$", source, re.M)
        modules[module] = (title[1] if title else module, relative)
        for name, pos in sorted(index["decls"].items(), key=lambda item: item[1]):
            start, end = position(*pos[:2]), position(*pos[2:4])
            if name in decls:
                raise ValueError(f"Ambiguous declaration {name}")
            uses = {ref for row in range(pos[0], pos[2]+1) for ref in refs[row]
                    if start <= ref[0] < ref[1] <= end}
            decls[name] = (module, source, start, end, pos, sorted(uses))
    return modules, decls


def signature_end(source, start, end):
    """Split at the outer := only. Without a safe split show the entire declaration."""
    depth = 0
    for m in re.finditer(r'--[^\n]*|"(?:[^"\\]|\\.)*"|:=|[()\[\]{}⦃⦄]', source[start:end]):
        if m[0] == ":=" and depth == 0:
            return start + m.start()
        if m[0] in "([{⦃":
            depth += 1
        elif m[0] in ")]}⦄":
            depth -= 1
    return end


def decorate(src, start, end, uses, decls, owner):
    """Turn compiler-resolved project references into anchors, including dot notation."""
    cursor, parts = start, []
    for left, right, name in uses:
        if left < cursor or right > end:
            continue
        # Projections and constructors lead to the enclosing structure or inductive.
        if name not in decls:
            name = name.rpartition(".")[0]
        if name not in decls or name == owner:
            continue
        parts.extend([escape(src[cursor:left]), f'<a href="#{quote(name)}">{escape(src[left:right])}</a>'])
        cursor = right
    return "".join(parts) + escape(src[cursor:end])


def generate():
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Docs.lean"],
                            cwd=LEAN, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout)
    environment = {entry["name"]: entry for entry in map(json.loads, result.stdout.splitlines())}
    modules, decls = read_index(environment)
    log = (LEAN / "verification.log").read_text()
    if not log.rstrip().endswith("Export checking completed."):
        raise SystemExit("Generate the verification log first as described in the README")
    audits = dict(re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", log, re.M))
    audits.update((n, "none") for n in re.findall(r"^'([^']+)' does not depend on any axioms$", log, re.M))
    if not audits or not audits.keys() <= decls.keys():
        raise ValueError("The audit does not match the current build")
    cards, nav = defaultdict(list), defaultdict(list)
    md = ["# Arithmetic · Lean reference", "",
          "[Open the generated HTML](https://coharuhi.github.io/arithmetic/) · "
          "[Download for offline use](https://raw.githubusercontent.com/coharuhi/arithmetic/docs/index.html)", "",
          f"Generated from [{REV[:10]}]({REPO}/tree/{REV}) after verification.", ""]
    url = f"{REPO}/blob/{REV}/lean/"

    def source_link(name):
        module, _, _, _, pos, _ = decls[name]
        return f"{url}{modules[module][1]}#L{pos[0]+1}-L{pos[2]+1}"

    for name, (module, src, start, end, pos, uses) in decls.items():
        title, path = modules[module]
        batch = path.name == "Statements.lean"
        if batch and name not in audits:
            raise ValueError(f"Missing audit for {name}")
        doc = re.match(r"/--(.*?)-/\s*", src[start:end], re.S)
        description = f'<p>{escape(doc[1].strip())}</p>' if doc else ""
        if doc:
            start += doc.end()
        target = source_link(name)
        info = environment[name]
        split = signature_end(src, start, end) if info["theorem"] else end
        if batch and (not info["theorem"] or split == end):
            raise ValueError(f"Expected a theorem with a proof for {name}")
        # The type comes directly from ConstantInfo, including implicit arguments.
        expanded = escape(info["type"])
        for dep in sorted(info["uses"], key=len, reverse=True):
            if dep in decls:
                expanded = re.sub(r"(?<![\w.])" + re.escape(dep) + r"(?![\w.'])",
                                  lambda m: f'<a href="#{quote(dep)}">{escape(dep)}</a>', expanded)
        statement = decorate(src, start, split, uses, decls, name).rstrip()
        proof = ""
        if split != end:
            text = decorate(src, split, end, uses, decls, name)
            proof = f'<details><summary>Proof</summary><pre><code>{text}</code></pre></details>'
        simple = escape(name.rsplit(".", 1)[-1])
        link = f'<a href="#{quote(name)}">{simple}</a>'
        nav[module].append(f'<li data-name="{escape(name)}">{link}</li>')
        audit = ""
        if name in audits:
            audit = f'<details><summary>Axioms</summary><code>{escape(audits[name])}</code></details>'
        cards[module].append(f'''<article id="{escape(name)}">
<div class="entry"><h3>{link}</h3><a class="source" href="{target}">Source ↗</a></div>
<div class="qual">{escape(name)}</div>{description}<pre class="sig"><code>{statement}</code></pre>
<div class="extra">{proof}<details><summary>Lean type</summary><pre><code>{expanded}</code></pre></details>{audit}</div></article>''')
        if batch:
            if len(cards[module]) == 1:
                md.extend([f"## {title}", ""])
            md.extend([f"### [{simple}]({target})", "", "```lean", src[start:split].strip(), "```", ""])
            # A GitHub-native view of the same proof, useful without JavaScript.
            names = dict.fromkeys(dep for left, right, dep in uses
                                  if right <= split and dep in decls and dep != name)
            links = [f"[`{dep.split('.')[-1]}`]({source_link(dep)})" for dep in names]
            if links:
                md.extend(["**Definitions**  " + " · ".join(links), ""])
            md.extend(["<details><summary>Proof</summary>", "", "```lean",
                       src[split:end].strip(), "```", "", "</details>", "",
                       "<details><summary>Lean type and axioms</summary>", "",
                       "```lean", info["type"].strip(), "```", "",
                       f"**Axioms**  `{audits[name]}`", "", "</details>", ""])
    sidebar, sections = [], []
    ordered = sorted(modules, key=lambda m: (modules[m][1].name != "Statements.lean", m))
    for module in ordered:
        title, path = modules[module]
        batch = path.name == "Statements.lean"
        if not cards[module]:
            continue
        short = escape(title if batch else module.removeprefix("FiniteBasis."))
        label = "Main results" if batch else "Module"
        sidebar.append(f'<details {"open" if batch else ""}><summary>{short}</summary>'
                       f'<ul>{"".join(nav[module])}</ul></details>')
        sections.append(f'<section id="module-{module}"><small>{label}</small>'
                        f'<h2><a href="{url}{path}">{escape(title)}</a></h2>{"".join(cards[module])}</section>')
    template = (ROOT / "tools/template.html").read_text()
    fields = dict(sidebar="".join(sidebar), sections="".join(sections), repo=REPO, rev=REV, short=REV[:9],
                  toolchain=escape((LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]),
                  total=str(len(decls)), audited=str(len(audits)))
    page = re.sub(r"\{\{(\w+)\}\}", lambda m: fields[m[1]], template)
    OUT.mkdir(exist_ok=True)
    (OUT / "index.html").write_text(page)
    (OUT / "README.md").write_text("\n".join(md))
    print(f"Generated {len(decls)} declarations in {len(modules)} modules from Lean's reference index.")


if __name__ == "__main__":
    generate()
