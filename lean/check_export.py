"""Confirm each audited theorem occurs with a proof in the kernel export."""
import json
from pathlib import Path
import sys

def checked_names(path):
    names = {0: ""}
    proved = set()
    with Path(path).open(encoding="utf-8") as data:
        for line in data:
            row = json.loads(line)
            if "in" in row:
                info = row.get("str", row.get("num"))
                name = str(info.get("str", info.get("i")))
                parent = names[info["pre"]]
                names[row["in"]] = f"{parent}.{name}" if parent else name
            if "thm" in row and "value" in row["thm"]:
                proved.add(names[row["thm"]["name"]])
    return proved

def main():
    targets = set(sys.argv[2:])
    if not targets or len(targets) != len(sys.argv[2:]):
        raise SystemExit("Missing or repeated audit targets")
    exported = checked_names(sys.argv[1])
    missing = targets - exported
    if missing:
        raise SystemExit(f"Missing theorem proofs in the export {sorted(missing)}")
    print(f"Found proofs for all {len(targets)} audit targets in the export.")

if __name__ == "__main__":
    main()
