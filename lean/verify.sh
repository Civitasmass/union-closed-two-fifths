#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$DIR"

if ! command -v lake >/dev/null 2>&1; then
  if [ -n "${ELAN_HOME:-}" ] && [ -x "$ELAN_HOME/bin/lake" ]; then
    export PATH="$ELAN_HOME/bin:$PATH"
  elif [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi

echo "=== Toolchain ==="
lean --version

echo "=== [1/4] Forbidden-construct scan (all proof, checker, and verification files) ==="
# Note: Challenge.lean intentionally contains statement stubs.
if grep -rnE '\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|implemented_by|extern|ofReduceBool|trustCompiler|\bopaque\b|\bpartial\b|set_option|\bFloat\b' \
    C6V4Exec.lean C6V4/ C6V4.lean Solution.lean Verify.lean; then
  echo "FAIL: forbidden or suspicious construct detected" >&2
  exit 1
fi
echo "OK: zero forbidden constructs"

echo "=== [2/4] Strict native_decide isolation scan ==="
NON_CERT_FILES=(C6V4Exec.lean C6V4.lean Solution.lean Verify.lean)
for f in C6V4/*.lean; do
  case "$(basename "$f")" in
    CertGroup*.lean) ;;
    *) NON_CERT_FILES+=("$f") ;;
  esac
done
if grep -rn 'native_decide' "${NON_CERT_FILES[@]}"; then
  echo "FAIL: native_decide found outside C6V4/CertGroup*.lean" >&2
  exit 1
fi
ND_COUNT="$(grep -rn 'native_decide' C6V4/CertGroup*.lean | grep -v 'Contains' | wc -l | tr -d ' ')"
if [ "$ND_COUNT" -ne 64 ]; then
  echo "FAIL: expected exactly 64 native_decide band checks in C6V4/CertGroup*.lean, found $ND_COUNT" >&2
  exit 1
fi
echo "OK: native_decide strictly isolated to the 64 band checks in C6V4/CertGroup*.lean"

echo "=== [3/4] Clean build of C6V4Exec, C6V4, Challenge, and Solution ==="
rm -rf .lake/build/lib/lean/C6V4* .lake/build/ir/C6V4* \
       .lake/build/lib/libunion__closed__two__fifths_C6V4Exec* \
       .lake/build/lib/lean/Challenge* .lake/build/ir/Challenge* \
       .lake/build/lib/lean/Solution* .lake/build/ir/Solution*
lake build C6V4Exec C6V4 Challenge Solution

echo "=== [4/4] Independent statement & axiom check (Verify.lean) ==="
AXIOM_OUT="$(lake env lean Verify.lean)"
echo "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re, sys
out = sys.argv[1]
for name in ("verified_union_closed_two_fifths_exact", "verified_union_closed_two_fifths"):
    m = re.search(rf"'{name}' depends on axioms: \[(.*?)\]", out, re.S)
    if not m:
        sys.exit(f"FAIL: missing axioms block for {name}")
    axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
    base = {"propext", "Classical.choice", "Quot.sound"}
    extra = [a for a in axs if a not in base]
    if not base.issubset(set(axs)):
        sys.exit(f"FAIL: missing base axioms for {name}: {axs}")
    pat = re.compile(r"^_private\.C6V4\.CertGroup\d+\.0\.C6V4\.band(\d+)_ok\._native\.native_decide\.ax_1_1$")
    bands = set()
    for a in extra:
        mm = pat.match(a)
        if not mm:
            sys.exit(f"FAIL: unexpected axiom for {name}: {a}")
        bands.add(int(mm.group(1)))
    if bands != set(range(64)) or len(extra) != 64:
        sys.exit(f"FAIL: expected exactly bands 0..63 for {name}, got {len(extra)} entries / {len(bands)} distinct bands")
print("OK: both theorems depend strictly on [propext, Classical.choice, Quot.sound] + the 64 band0..63 native_decide checks.")
PY

echo "PASS: all Lean 4 checks succeeded."
