#!/usr/bin/env bash
# lean-opt CI: build leanlift, verify the hand-written optimization models
# (bit-exact, the correctness gate), then sweep the four C++→Lean translation
# lanes and write a lane-quality report.
#
#   ./ci.sh                       # everything, available lanes
#   LANES="claude gemma" ./ci.sh  # restrict lanes   (claude skill gemma qwen)
#   KERNELS="gss" ./ci.sh         # restrict kernels  (gss gd hj)
#
# Exit status reflects the CORRECTNESS gate only (hand models + the negative
# control). Local-model misses are reported, not fatal — a quality signal, not a
# tool bug. Portable to macOS bash 3.2 + BSD tools (no assoc arrays, no grep -P).
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEANLIFT="${LEANLIFT:-$(cd "$here/../../leanlift" && pwd)}"
REPORT="$here/report"
KERNELS="${KERNELS:-gss gd hj}"
LANES="${LANES:-claude skill gemma qwen}"
mkdir -p "$REPORT"

fn_name() { case "$1" in
  gss) echo "golden-section";; gd) echo "gradient-descent";; hj) echo "hooke-jeeves";; *) echo "$1";;
esac; }

say() { printf '\033[1m%s\033[0m\n' "$*"; }
gate_fail=0
results="$REPORT/.results.tsv"   # kernel<TAB>lane<TAB>status<TAB>iters<TAB>secs
: > "$results"

# ── build ───────────────────────────────────────────────────────────────────
say "● building leanlift ($LEANLIFT)"
( cd "$LEANLIFT" && cargo build --release ) || { echo "build failed"; exit 1; }
LIFT="$LEANLIFT/target/release/lift"
cd "$LEANLIFT"   # examples use repo-relative paths

classify() {  # captured log → PASS | FAIL | SKIP
  if grep -q "level: L1 conformant" "$1"; then echo PASS
  elif grep -q "SKIPPED" "$1"; then echo SKIP
  else echo FAIL; fi
}
iters_of() { grep -oE "settled after [0-9]+ iter" "$1" | grep -oE "[0-9]+" | head -1; }

# ── A. hand-written models — the correctness gate (bit-exact, no model) ───────
say "● verifying hand-written models (bit-exact L1)"
for ex in fadd opt-gss opt-gd opt-hj; do
  log="$REPORT/hand-$ex.log"
  "$LIFT" verify "$ex" --out "$REPORT/$ex.json" >"$log" 2>&1
  st=$(classify "$log")
  pc=$(grep -oE "postcond: [0-9]+/[0-9]+ hold" "$log" | head -1)
  printf '   %-10s %s   %s\n' "$ex" "$st" "$pc"
  [ "$st" = PASS ] || gate_fail=1
done

# ── negative control: a corrupted candidate MUST be caught ────────────────────
say "● negative control (corrupted candidate must be rejected)"
bad="$REPORT/BadGss.lean"
sed 's/(x - 3.0) \* (x - 3.0)/(x - 2.0) * (x - 2.0)/' examples/opt/Gss.lean > "$bad"
if "$LIFT" verify opt-gss --lean "$bad" >"$REPORT/neg.log" 2>&1; then
  echo "   UNEXPECTED: corrupted candidate passed — oracle did not dispose"; gate_fail=1
else
  echo "   corrupted candidate rejected ✓ (exit nonzero)"
fi

# ── B. lane matrix — who reproduces the model, in how many repair iters ───────
say "● sweeping translation lanes: [$LANES] × [$KERNELS]"
for k in $KERNELS; do
  for lane in $LANES; do
    log="$REPORT/cpp-opt-$k-$lane.log"
    t0=$SECONDS
    "$LIFT" verify "cpp-opt-$k" --lane "$lane" --out "$REPORT/cpp-opt-$k-$lane.json" >"$log" 2>&1
    secs=$(( SECONDS - t0 ))
    st=$(classify "$log"); it=$(iters_of "$log"); it=${it:-–}
    printf '   %-4s %-7s %-5s %3ss  iters=%s\n' "$k" "$lane" "$st" "$secs" "$it"
    printf '%s\t%s\t%s\t%s\t%s\n' "$k" "$lane" "$st" "$it" "$secs" >> "$results"
  done
done

# ── B1 demo: the SAME kernel at f32 vs f64 gives genuinely different bits ─────
say "● float32 vs float64 — same inputs, different results (precision diff)"
"$LIFT" verify fadd32 --out "$REPORT/fadd32.json" >"$REPORT/hand-fadd32.log" 2>&1 \
  && echo "   fadd32 (Lean Float32 ≡ C++ float): $(grep -o 'L1 conformant/[0-9]*' "$REPORT/hand-fadd32.log")" \
  || { echo "   fadd32 FAILED"; gate_fail=1; }
demo="$REPORT/f32f64.cpp"
cat > "$demo" <<'EOF'
#include <cstdio>
int main(){
  double inputs[][2] = {{0.1,0.2},{1e7,1.0},{3.1415926535,2.7182818284}};
  for(auto&p:inputs){
    double d = p[0]+p[1];
    float  f = (float)p[0]+(float)p[1];
    printf("  %.17g + %.17g : f64=%.17g  f32=%.9g  Δ=%.3g\n", p[0],p[1], d,(double)f,(double)f-d);
  }
}
EOF
clang++ -O2 -ffp-contract=off "$demo" -o "$REPORT/f32f64" 2>/dev/null && "$REPORT/f32f64"

# ── convergence proofs (ℝ + float library + composed ε bound) ─────────────────
say "● convergence proofs over ℝ + float library + composed ε bound"
if [ -x "$here/proofs/check.sh" ]; then
  if "$here/proofs/check.sh"; then echo "   proofs: sorry-free ✓"
  else echo "   proofs: FAILED ✗"; gate_fail=1; fi
else
  echo "   (proofs/check.sh not found — skipped)"
fi

# ── report ───────────────────────────────────────────────────────────────────
md="$REPORT/lanes.md"; js="$REPORT/lanes.json"
{
  echo "# leanlift × lean-opt — C++→Lean lane quality"
  echo
  echo "Bit-exact L1 verification of the LLM-translated optimization kernels, per"
  echo "translation lane. \`✓\` = the lane produced a bit-exact-verified Lean model"
  echo "(with the repair-iteration count); \`✗\` = no conformant model within"
  echo "max_iters; \`skip\` = lane not available on this machine."
  echo
  printf '| kernel |'; for l in $LANES; do printf ' %s |' "$l"; done; echo
  printf '|---|';      for l in $LANES; do printf ':-:|'; done; echo
  for k in $KERNELS; do
    printf '| **%s** (%s) |' "$k" "$(fn_name "$k")"
    for l in $LANES; do
      line=$(awk -F'\t' -v k="$k" -v l="$l" '$1==k&&$2==l{print;exit}' "$results")
      st=$(printf '%s' "$line" | cut -f3); it=$(printf '%s' "$line" | cut -f4); sc=$(printf '%s' "$line" | cut -f5)
      case "$st" in
        PASS) printf ' ✓ %s it / %ss |' "$it" "$sc" ;;
        SKIP) printf ' skip |' ;;
        *)    printf ' ✗ |' ;;
      esac
    done
    echo
  done
  echo
  echo "_Reference lane: \`claude\`. Local: \`gemma\` (gemma4:e4b, 16 GB-class)._"
  echo "_\`qwen\` + 24 GB Gemma run on the RTX 6000 Pro / M4 boxes — see \`lanes/\`._"
} > "$md"

# minimal JSON (hand-serialized, matching leanlift's dependency-free style)
{
  printf '{\n  "kernels": ['; sep=""; for k in $KERNELS; do printf '%s"%s"' "$sep" "$k"; sep=", "; done; printf '],\n'
  printf '  "lanes": [';     sep=""; for l in $LANES; do printf '%s"%s"' "$sep" "$l"; sep=", "; done; printf '],\n'
  printf '  "matrix": [\n'
  first=1
  while IFS=$'\t' read -r k l st it sc; do
    [ $first -eq 1 ] || printf ',\n'; first=0
    printf '    {"kernel":"%s","lane":"%s","status":"%s","iters":"%s","secs":%s}' "$k" "$l" "$st" "$it" "$sc"
  done < "$results"
  printf '\n  ]\n}\n'
} > "$js"

say "● report → $md"
cat "$md"
echo
[ $gate_fail -eq 0 ] && say "✓ correctness gate PASSED" || say "✗ correctness gate FAILED"
exit $gate_fail
