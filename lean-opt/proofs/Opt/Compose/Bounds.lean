/-
  Phase C — COMPOSE: `|fl_result − x*| ≤ method_error + rounding_error`.

  The idealized algorithm contracts the distance-to-optimum by a ratio ρ < 1
  (Phase A: ρ = |1-2η| for gd, ρ = 1/φ for gss). A *floating-point* run perturbs
  each step by the rounding error ≤ ½·ulp (Phase B2, `RoundingModel.round_half`).
  The composition theorem `perturbed_contraction` bounds the accumulated effect:

      |eₙ| ≤ ρⁿ·|e₀|  +  δ/(1-ρ)         (δ = ½·ulp)
              ────────    ─────────
              method       rounding floor

  — geometric method decay plus a rounding floor that SHRINKS with precision
  (`δ_f64 < δ_f32`, from `Opt.Float.f64_finer_than_f32`). This is the end-to-end
  "implementation within ε of the true minimizer", ε precision-dependent.

  Honesty: the per-step hypothesis `|eₙ₊₁| ≤ ρ·|eₙ| + δ` is the rounding model's
  guarantee instantiated on the step; bridging it to the *native* `Float` kernel
  (opaque) is the documented seam — here it is closed for the parametric model.
-/
import Mathlib
import Opt.Float.Fmt

namespace Opt.Compose
open Opt.Float

/-- **Perturbed contraction.** If a nonnegative error sequence contracts by
    `ρ ∈ [0,1)` up to a per-step additive perturbation `δ ≥ 0`, then it is bounded
    by the geometric method term plus the fixed rounding floor `δ/(1-ρ)`. -/
theorem perturbed_contraction {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 ≤ δ)
    {e : ℕ → ℝ} (hstep : ∀ n, |e (n + 1)| ≤ ρ * |e n| + δ) :
    ∀ n, |e n| ≤ ρ ^ n * |e 0| + δ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hfloor : 0 ≤ δ / (1 - ρ) := div_nonneg hδ (le_of_lt h1ρ)
  -- δ/(1-ρ) is the fixed point: ρ·B + δ = B
  have hB : ρ * (δ / (1 - ρ)) + δ = δ / (1 - ρ) := by
    field_simp; ring
  intro n
  induction n with
  | zero => simpa using hfloor
  | succ k ih =>
    calc |e (k + 1)| ≤ ρ * |e k| + δ := hstep k
      _ ≤ ρ * (ρ ^ k * |e 0| + δ / (1 - ρ)) + δ := by gcongr
      _ = ρ ^ (k + 1) * |e 0| + (ρ * (δ / (1 - ρ)) + δ) := by ring
      _ = ρ ^ (k + 1) * |e 0| + δ / (1 - ρ) := by rw [hB]

/-- **gd composed bound.** Gradient descent in floating point: the distance to
    the minimizer `x* = 1` decays as `ρⁿ` (ρ = |1-2η|) down to the rounding floor
    `(½ulp)/(1-ρ)`. `flx` is the floated coordinate iterate; `hstep` is the
    per-step rounding guarantee from the model. -/
theorem gd_error_bound (M : RoundingModel) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (flx : ℕ → ℝ) (hstep : ∀ n, |flx (n + 1) - 1| ≤ ρ * |flx n - 1| + (M.ulp : ℝ) / 2) :
    ∀ n, |flx n - 1| ≤ ρ ^ n * |flx 0 - 1| + ((M.ulp : ℝ) / 2) / (1 - ρ) := by
  have hδ : (0 : ℝ) ≤ (M.ulp : ℝ) / 2 := by
    have : (0 : ℝ) < (M.ulp : ℝ) := by exact_mod_cast M.ulp_pos
    linarith
  exact perturbed_contraction hρ0 hρ1 hδ (e := fun n => flx n - 1) hstep

/-- **gss composed bound.** Golden-section search in floating point: the midpoint
    error `|mid − 3|` decays as `(1/φ)ⁿ` down to the rounding floor. -/
theorem gss_error_bound (M : RoundingModel) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (flmid : ℕ → ℝ) (hstep : ∀ n, |flmid (n + 1) - 3| ≤ ρ * |flmid n - 3| + (M.ulp : ℝ) / 2) :
    ∀ n, |flmid n - 3| ≤ ρ ^ n * |flmid 0 - 3| + ((M.ulp : ℝ) / 2) / (1 - ρ) := by
  have hδ : (0 : ℝ) ≤ (M.ulp : ℝ) / 2 := by
    have : (0 : ℝ) < (M.ulp : ℝ) := by exact_mod_cast M.ulp_pos
    linarith
  exact perturbed_contraction hρ0 hρ1 hδ (e := fun n => flmid n - 3) hstep

/-- **The rounding floor shrinks with precision:** f64's ε-floor is strictly
    below f32's (same method term) — quantifying why double precision converges
    closer to the true minimizer. -/
theorem floor_f64_lt_f32 {ρ : ℝ} (hρ1 : ρ < 1) :
    ((f64Model.ulp : ℝ) / 2) / (1 - ρ) < ((f32Model.ulp : ℝ) / 2) / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hf : (f64Model.ulp : ℝ) < (f32Model.ulp : ℝ) := by exact_mod_cast f64_finer_than_f32
  gcongr

end Opt.Compose
