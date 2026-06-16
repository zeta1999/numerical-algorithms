/-
  Phase A — convergence over ℝ of GRADIENT DESCENT.

  The idealized real-valued counterpart of `leanlift/examples/opt/gd.cpp`:
  minimize  f(x,y) = (x-1)² + (y-2)²  by fixed-step gradient descent, step
  p ← p - η·∇f(p),  ∇f = (2(x-1), 2(y-2)).  Each coordinate is an independent
  affine contraction toward its target, so the deviation shrinks by (1-2η) per
  step and the objective by (1-2η)² — convergent iff 0 < η < 1.

  This is a theorem about the *real* algorithm (the rounding side is Phase B/C);
  the native-`Float` kernel that leanlift difftests is the same recurrence at L1.
-/
import Mathlib

namespace Opt.Real.Gd
open Filter Topology

/-- One coordinate descent step toward target `t`: `x ↦ x - η·(2(x-t))`. -/
def gstep (η t x : ℝ) : ℝ := x - η * (2 * (x - t))

/-- The step is an affine contraction of the deviation `x - t` by `(1-2η)`. -/
lemma gstep_dev (η t x : ℝ) : gstep η t x - t = (1 - 2 * η) * (x - t) := by
  unfold gstep; ring

/-- After `n` steps the deviation is `(1-2η)ⁿ · (x-t)`. -/
lemma giter_dev (η t x : ℝ) (n : ℕ) :
    (gstep η t)^[n] x - t = (1 - 2 * η) ^ n * (x - t) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', gstep_dev, ih]; ring

/-- The objective. -/
def obj (x y : ℝ) : ℝ := (x - 1) ^ 2 + (y - 2) ^ 2

/-- Gradient descent from `(x0,y0)`: `n` independent coordinate steps. -/
def gd (η : ℝ) (n : ℕ) (x0 y0 : ℝ) : ℝ × ℝ :=
  ((gstep η 1)^[n] x0, (gstep η 2)^[n] y0)

/-- **The objective decays geometrically:** `f(xₙ,yₙ) = (1-2η)^(2n) · f(x0,y0)`. -/
theorem gd_obj (η x0 y0 : ℝ) (n : ℕ) :
    obj (gd η n x0 y0).1 (gd η n x0 y0).2 = (1 - 2 * η) ^ (2 * n) * obj x0 y0 := by
  simp only [gd, obj]
  have hx := giter_dev η 1 x0 n
  have hy := giter_dev η 2 y0 n
  rw [hx, hy, mul_comm 2 n, pow_mul]
  ring

/-- **Convergence:** for a stable step `0 < η < 1`, the objective tends to 0. -/
theorem gd_converges (η x0 y0 : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Tendsto (fun n => obj (gd η n x0 y0).1 (gd η n x0 y0).2) atTop (𝓝 0) := by
  have hc0 : (0 : ℝ) ≤ (1 - 2 * η) ^ 2 := sq_nonneg _
  have hc1 : (1 - 2 * η) ^ 2 < 1 := by nlinarith [mul_pos h0 (by linarith : (0:ℝ) < 1 - η)]
  -- (1-2η)^(2n) = ((1-2η)²)ⁿ → 0, times the constant f₀
  have hpow : Tendsto (fun n : ℕ => ((1 - 2 * η) ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
  have := hpow.mul_const (obj x0 y0)
  simp only [zero_mul] at this
  refine this.congr (fun n => ?_)
  rw [gd_obj, ← pow_mul, mul_comm 2 n]

end Opt.Real.Gd
