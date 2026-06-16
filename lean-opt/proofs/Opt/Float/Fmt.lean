/-
  Phase B2 — a parametric float model with a PROVEN round-to-nearest bound.

  A minimal, self-contained, computable-over-ℚ rounding model: round to the grid
  of spacing `δ` (the local ulp) by nearest-integer rounding. The headline
  theorem `roundTo_le_half` is the per-operation RNE bound `|fl(x) − x| ≤ ½·ulp`
  that Phase C composes into the end-to-end error.

  The format's precision sets the ulp in the principal binade [1,2): f32 (prec
  24) → 2⁻²³, f64 (prec 53) → 2⁻⁵². Rounding at these two precisions genuinely
  differs (see `#eval`s below) — the formal counterpart of the runtime
  float32-vs-float64 divergence leanlift difftests.

  Scope: this is the significand-rounding core (uniform grid per binade), enough
  for the composed bound. Full IEEE exponent/subnormal/NaN handling is the
  vendored-library extension — see `Vendor.lean`.
-/
import Mathlib

namespace Opt.Float

/-- Round `x` to the nearest multiple of the grid spacing `δ` (round-to-nearest
    via Mathlib's `round : ℚ → ℤ`). -/
def roundTo (δ x : ℚ) : ℚ := δ * (round (x / δ) : ℚ)

/-- **The round-to-nearest bound:** `|roundTo δ x − x| ≤ δ/2`. -/
theorem roundTo_le_half {δ : ℚ} (hδ : 0 < δ) (x : ℚ) : |roundTo δ x - x| ≤ δ / 2 := by
  have hne : δ ≠ 0 := ne_of_gt hδ
  have key : roundTo δ x - x = δ * ((round (x / δ) : ℚ) - x / δ) := by
    unfold roundTo; field_simp
  rw [key, abs_mul, abs_of_pos hδ]
  have hr : |(round (x / δ) : ℚ) - x / δ| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round (x / δ)
  calc δ * |(round (x / δ) : ℚ) - x / δ| ≤ δ * (1 / 2) := by gcongr
    _ = δ / 2 := by ring

/-- The ulp in the principal binade [1,2) at precision `prec`. -/
def ulp1 (prec : ℕ) : ℚ := 1 / 2 ^ (prec - 1)

lemma ulp1_pos (prec : ℕ) : 0 < ulp1 prec := by unfold ulp1; positivity

/-- An abstract rounding model: a rounding map with a uniform ulp and the proven
    ½·ulp bound. Phase C is generic over this; the in-repo `fmtModel` is the
    default instance, and a vendored Flean/FLoPS model can supply another. -/
structure RoundingModel where
  round : ℚ → ℚ
  ulp : ℚ
  ulp_pos : 0 < ulp
  /-- the per-operation round-to-nearest guarantee -/
  round_half : ∀ x, |round x - x| ≤ ulp / 2

/-- The in-repo model at a given precision. -/
noncomputable def fmtModel (prec : ℕ) : RoundingModel where
  round := roundTo (ulp1 prec)
  ulp := ulp1 prec
  ulp_pos := ulp1_pos prec
  round_half := fun x => roundTo_le_half (ulp1_pos prec) x

/-- The two real precisions. -/
noncomputable def f32Model : RoundingModel := fmtModel 24
noncomputable def f64Model : RoundingModel := fmtModel 53

/-- f64 rounds on a strictly finer grid than f32 — the formal counterpart of the
    runtime float32/float64 precision difference. -/
theorem f64_finer_than_f32 : f64Model.ulp < f32Model.ulp := by
  simp only [f64Model, f32Model, fmtModel, ulp1]; norm_num

-- The two precisions round a >24-bit value to different rationals (computable):
-- #eval roundTo (ulp1 24) (4/3)   -- rounded at 2⁻²³
-- #eval roundTo (ulp1 53) (4/3)   -- rounded at 2⁻⁵² (different)

end Opt.Float
