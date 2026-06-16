# lean-opt/proofs — convergence over ℝ, a float library, and the composed ε bound

Machine-checked (Lean 4 + Mathlib, **sorry-free**) convergence theory for the
optimization kernels in `examples/opt/`. This is the answer to *"where is the
proof of numerical convergence?"* — separated honestly into three layers.

Run `./check.sh` — it compiles every file against the **cached Mathlib** (reused
from `../../nr1/lean`, no rebuild, no network) and gates on sorry-free.

## What is proved

### Layer 1 — convergence over ℝ (`Opt/Real/`)
The idealized real-valued algorithms (the `Float.iterate` recurrences of
`examples/opt/*`, restated over ℝ) provably converge:

| file | headline theorem | statement |
|---|---|---|
| `Gd.lean`  | `gd_converges`  | `0<η<1 → f(xₙ,yₙ) = (1-2η)^(2n)·f₀ → 0` (geometric) |
| `Gss.lean` | `gss_golden_converges` | bracket midpoint `→ 3` (width `= (1/φ)ⁿ·w₀ → 0`, minimizer stays enclosed) |
| `Hj.lean`  | `hj_converges` + `hj_stall` | best value monotone ↓ and converges (bounded below by f*=0); a fruitless sweep occurs only within `h` of the minimizer |

`Hj` is derivative-free pattern search — full *rate* convergence of the exact
coupled kernel is research-grade; the proved core is monotone convergence + the
near-optimal stall bound. The remaining tail (`h → 0 ⇒ limit = f*`) is stated,
never `sorry`-ed.

### Layer 2 — a proper float library (`Opt/Float/`)
`Fmt.lean`: a parametric, computable-over-ℚ rounding model with the **proven**
round-to-nearest bound
- `roundTo_le_half : |roundTo δ x − x| ≤ δ/2`  (the per-op RNE bound),
instantiated at the two real precisions — `f32Model` (prec 24, ulp 2⁻²³) and
`f64Model` (prec 53, ulp 2⁻⁵²) — with `f64_finer_than_f32` proving f64 rounds on
a strictly finer grid (the formal counterpart of leanlift's runtime
float32-vs-float64 divergence). `Vendor.lean` is the seam: Phase C composes
against the abstract `RoundingModel`, so **Flean/FLoPS** can be dropped in later
without touching the proofs.

### Layer 3 — compose (`Opt/Compose/Bounds.lean`)
`perturbed_contraction`: a ρ-contraction perturbed by ≤ δ per step satisfies
```
        |eₙ| ≤ ρⁿ·|e₀|  +  δ/(1-ρ)          (δ = ½·ulp)
                method      rounding floor
```
giving the end-to-end bounds `gd_error_bound`, `gss_error_bound` — *"the
floating-point implementation lands within ε of the true minimizer"*, with a
rounding floor that **shrinks with precision** (`floor_f64_lt_f32`).

## The honesty seam

Three linked, distinct facts — not conflated:
1. **(real)** the idealized algorithm converges — Layer 1.
2. **(float)** a faithful parametric float model stays within ε — Layers 2–3.
3. **(native)** the native-`Float` kernel leanlift difftests is **L1 bit-exact**
   to C++ (`lift verify opt-*`).

The one unbridged link is **native `Float` ↔ the parametric model**: native
`Float` is `@[extern]` (opaque to the kernel), which is *why* a float library is
needed. Layer 3 bridges the parametric model to ℝ; native Float stays L1. We do
not claim a proof about native `Float`.

## Layout
```
Opt/Real/{Gd,Gss,Hj}.lean    convergence over ℝ
Opt/Float/{Fmt,Vendor}.lean  rounding model (½ulp bound) + vendor seam
Opt/Compose/Bounds.lean      perturbed-contraction ⇒ method + rounding ε bound
check.sh                     compile all vs cached Mathlib, gate sorry-free
lean-toolchain               leanprover/lean4:v4.29.0 (matches the cached Mathlib)
```
