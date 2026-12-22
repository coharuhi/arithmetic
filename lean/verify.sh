#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
lean --version
if grep -rnEw --include='*.lean' 'sorry|admit|sorryAx|native_decide|axiom' -- *.lean FiniteBasis; then
    echo "Forbidden placeholder, native decision or axiom in project Lean sources" >&2
    exit 1
fi
lake build
lake env lean -DwarningAsError=true Tests.lean
echo "Statement and syntax checks passed."
lake env lean Audit.lean | tee "$work/audit"
python3 check_audit.py "$work/audit"
checker="$(lean --print-prefix)/src/lean/LeanChecker.lean"
lake env lean --run "$checker" -v FiniteBasis
mapfile -t roots < <(awk '/^#print axioms / { print "FiniteBasis." $3 }' Audit.lean)
lake env leanexport FiniteBasis -- "${roots[@]}" > "$work/export.ndjson"
python3 check_export.py "$work/export.ndjson" "${roots[@]}"
lake env leanchecker-paranoid --from-export "$work/export.ndjson"
python3 - "$work" <<'PY'
from pathlib import Path
import sys,json
work=Path(sys.argv[1])
(work/'nano.json').write_text(json.dumps({
 'export_file_path': str(work/'export.ndjson'),
 'permitted_axioms':['propext','Classical.choice','Quot.sound'],
 'unpermitted_axiom_hard_error':True,
 'nat_extension':True,'string_extension':True,
 'pp_declars':[], 'pp_to_stdout':True, 'print_success_message':True
}))
PY
lake env nanoda_bin "$work/nano.json"
echo "Export checking completed."
