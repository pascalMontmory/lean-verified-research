#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${VORTEX_LEAN:-}" ]]; then
  export VORTEX_LEAN=lean
  exec lake env bash verify.sh
fi
build=$(mktemp -d)
export LEAN_PATH="$build:${LEAN_PATH:-}"
"$VORTEX_LEAN" --version
compile() {
  echo "Lean $1"
  "$VORTEX_LEAN" -DwarningAsError=true -o "$build/$1.olean" "$1.lean"
}
for mod in Saturation Rotation Example Pressure Profile Rankine Threshold Boundary Flux Axial ProfileAxial Comparison; do compile "$mod"; done
(compile Dry && compile Stretch) &
pid=$!
compile Switch
compile Envelope
compile Thermal
compile Bridge
wait "$pid"
compile Audit | tee "$build/audit.log"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$build/audit.log")" -eq 32
python3 signed.py >"$build/results.txt"
diff -u verified.txt "$build/results.txt"
for mod in Transport Coupling Annulus; do compile "$mod"; done
compile DiskAudit | tee "$build/disk.log"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$build/disk.log")" -eq 18
for n in coupled controls; do
  python3 "$n.py" >"$build/$n.log"
  diff -u "$n.log" "$build/$n.log"
done
compile Bound
compile Supply
compile Check | tee "$build/density.log"
test "$(grep -c 'depends on axioms:' "$build/density.log")" -eq 6
python3 certificate.py >"$build/bounds.log"
diff -u bounds.log "$build/bounds.log"
echo OK
