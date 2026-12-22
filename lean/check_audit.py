"""Validate Lean's axiom reports and require coverage of every batch statement."""
import json
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main():
    declarations = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    expected = ["FiniteBasis." + n for n in declarations]
    lines = Path(sys.argv[1]).read_text().splitlines()
    if not expected or len(set(expected)) != len(expected) or len(lines) != len(expected):
        raise SystemExit("Empty or duplicate audit, or unexpected number of reports")
    primary = {"FiniteBasis.BA.FO." + n for n in
               ["adjacentCollapse", "wilkieEquality", "wilkie", "noncollapse"]}
    statements = set()
    for path in sorted(Path("FiniteBasis").rglob("Statements.lean")):
        index = Path(".lake/build/lib/lean") / path.with_suffix(".ilean")
        names = json.loads(index.read_text())["decls"]
        if not names:
            raise SystemExit(f"Empty statements module {path}")
        statements.update(names)
    if not primary <= statements or not statements <= set(expected):
        raise SystemExit(f"Missing main results {primary - statements}, unaudited {statements - set(expected)}")
    for name, line in zip(expected, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'(\S+)' depends on axioms: \[(.*)\]", line)
        if not match or match[1] != name or set(match[2].split(", ")) - ALLOWED:
            raise SystemExit(f"Unexpected audit line {line}")
    print(f"{len(expected)} named proofs passed the axiom audit including all {len(statements)} batch statements.")


if __name__ == "__main__":
    main()
