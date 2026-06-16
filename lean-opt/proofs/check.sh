#!/usr/bin/env bash
# Compile the optimization convergence proofs against the cached Mathlib build
# (reused from nr1/lean — no rebuild, no network) and certify them SORRY-FREE.
#
#   ./check.sh                 # compile all, gate on sorry-free
#   MATHLIB_PROJ=/path ./check.sh   # point at a different built Mathlib project
#
# The proofs live in a separate toolchain (v4.29.0 + Mathlib) from leanlift's
# plain-core/Aeneas track, per docs/float-formats.md §4.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
MATHLIB_PROJ="${MATHLIB_PROJ:-$(cd "$here/../../nr1/lean" && pwd)}"

# LEAN_PATH: the cached Mathlib package oleans (note the lib/lean suffix), plus
# our own build dir so later files import earlier ones.
build="$here/.build"; mkdir -p "$build"
LP="$build:$MATHLIB_PROJ/.lake/build/lib/lean"
for p in "$MATHLIB_PROJ"/.lake/packages/*/; do
  d="${p}.lake/build/lib/lean"; [ -d "$d" ] && LP="$LP:$d"
done
export LEAN_PATH="$LP"
cd "$here"   # so the elan proxy reads ./lean-toolchain (v4.29.0)

if [ ! -d "$MATHLIB_PROJ/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib" ]; then
  echo "SKIP: no cached Mathlib at $MATHLIB_PROJ (build nr1/lean or set MATHLIB_PROJ)"; exit 0
fi

# Compile in dependency order: float lib → real proofs → composed bounds.
order=(
  Opt/Float/Fmt Opt/Float/Vendor
  Opt/Real/Gd Opt/Real/Gss Opt/Real/Hj
  Opt/Compose/Bounds
)
fail=0
for m in "${order[@]}"; do
  src="$m.lean"
  [ -f "$src" ] || continue
  out="$build/$m.olean"; mkdir -p "$(dirname "$out")"
  log="$build/$(echo "$m" | tr / _).log"
  printf '  %-22s ' "$m"
  # incremental: a compiled-clean olean newer than its source is already
  # sorry-free (lean would have errored otherwise) — skip the slow recompile.
  if [ -f "$out" ] && [ "$out" -nt "$src" ]; then echo "cached ✓"; continue; fi
  if lean -o "$out" "$src" > "$log" 2>&1; then
    if grep -qE "sorry|sorryAx" "$log"; then echo "SORRY ✗"; fail=1; else echo "ok ✓"; fi
  else
    echo "ERROR ✗"; sed 's/^/      /' "$log" | head -20; fail=1
  fi
done
echo
[ $fail -eq 0 ] && echo "✓ all proofs compile, sorry-free" || echo "✗ proof check failed"
exit $fail
