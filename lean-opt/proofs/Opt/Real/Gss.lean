/-
  Phase A — convergence over ℝ of GOLDEN-SECTION SEARCH.

  The idealized real-valued counterpart of `leanlift/examples/opt/gss.cpp`:
  minimize the strictly-convex unimodal  f(x) = (x-3)² + 1  by shrinking a
  bracket [a,b] enclosing the minimizer x*=3. Each step keeps the minimizer
  bracketed and shrinks the width by the ratio r = 1/φ ∈ (½,1); after n steps
  width = rⁿ·w₀ → 0, so the midpoint → 3.

  The core is proved for an ABSTRACT ratio r ∈ (½,1); the golden value
  (√5-1)/2 is shown to lie in that range, instantiating convergence.
-/
import Mathlib

namespace Opt.Real.Gss
open Filter Topology

/-- The strictly-convex objective; minimizer x* = 3. -/
def f (x : ℝ) : ℝ := (x - 3) ^ 2 + 1

def width (s : ℝ × ℝ) : ℝ := s.2 - s.1
noncomputable def mid (s : ℝ × ℝ) : ℝ := (s.1 + s.2) / 2

/-- One golden-section step with ratio `r`: probe `c = a+(1-r)h`, `d = a+rh`;
    keep `[a,d]` if `f c < f d`, else `[c,b]`. (Mirrors gss.cpp's branch.) -/
noncomputable def step (r : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if f (s.1 + (1 - r) * (s.2 - s.1)) < f (s.1 + r * (s.2 - s.1)) then
    (s.1, s.1 + r * (s.2 - s.1))
  else
    (s.1 + (1 - r) * (s.2 - s.1), s.2)

/-- **Width contracts by `r` every step** — unconditionally (both branches). -/
lemma width_step (r : ℝ) (s : ℝ × ℝ) : width (step r s) = r * width s := by
  unfold width step
  split <;> · dsimp only; ring

/-- After `n` steps: `width = rⁿ · w₀`. -/
lemma width_iter (r : ℝ) (s : ℝ × ℝ) (n : ℕ) :
    width ((step r)^[n] s) = r ^ n * width s := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', width_step, ih]; ring

/-- The minimizer x*=3 is enclosed by the bracket. -/
def enc (s : ℝ × ℝ) : Prop := s.1 ≤ 3 ∧ 3 ≤ s.2

/-- **The step preserves enclosure** (uses strict convexity of `f` via the
    `f c < f d` test, and `r > ½` so `c ≤ d`). -/
lemma step_enc (r : ℝ) (hr1 : 1 / 2 < r) (s : ℝ × ℝ) (h : enc s) : enc (step r s) := by
  obtain ⟨ha, hb⟩ := h
  rcases eq_or_lt_of_le (le_trans ha hb) with heq | hlt2
  · -- degenerate: s.1 = s.2, so both equal 3; the step keeps (3,3)
    have hs1 : s.1 = 3 := le_antisymm ha (by linarith)
    have hs2 : s.2 = 3 := by linarith
    unfold step enc
    split <;> exact ⟨by simp only []; nlinarith [hs1, hs2], by simp only []; nlinarith [hs1, hs2]⟩
  · -- nondegenerate: s.1 < s.2 ⇒ c < d strictly (r > ½), so the comparison brackets 3
    have hcd : s.1 + (1 - r) * (s.2 - s.1) < s.1 + r * (s.2 - s.1) := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * r - 1) (by linarith : (0 : ℝ) < s.2 - s.1)]
    unfold step enc
    split
    · rename_i hlt
      unfold f at hlt
      exact ⟨ha, by nlinarith [hlt, hcd]⟩
    · rename_i hge
      have hle := not_lt.mp hge
      unfold f at hle
      exact ⟨by nlinarith [hle, hcd], hb⟩

/-- Enclosure is an invariant of the iteration. -/
lemma enc_iter (r : ℝ) (hr1 : 1 / 2 < r) (s : ℝ × ℝ) (h : enc s) (n : ℕ) :
    enc ((step r)^[n] s) := by
  induction n with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_enc r hr1 _ ih

/-- Under enclosure, the midpoint is within half the width of the minimizer. -/
lemma mid_close (s : ℝ × ℝ) (h : enc s) : |mid s - 3| ≤ width s / 2 := by
  obtain ⟨ha, hb⟩ := h
  unfold mid width
  rw [abs_le]; constructor <;> linarith

/-- **Convergence (abstract ratio `r ∈ (½,1)`):** the midpoint → x* = 3. -/
theorem gss_converges (r a0 b0 : ℝ) (hr1 : 1 / 2 < r) (hr2 : r < 1) (h0 : enc (a0, b0)) :
    Tendsto (fun n => mid ((step r)^[n] (a0, b0))) atTop (𝓝 3) := by
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hbound : ∀ n, |mid ((step r)^[n] (a0, b0)) - 3| ≤ r ^ n * width (a0, b0) / 2 := by
    intro n
    have := mid_close _ (enc_iter r hr1 _ h0 n)
    rwa [width_iter] at this
  have hto0 : Tendsto (fun n => r ^ n * width (a0, b0) / 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr2
    simpa using (hp.mul_const (width (a0, b0))).div_const 2
  have hsub : Tendsto (fun n => mid ((step r)^[n] (a0, b0)) - 3) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound n) hto0
  simpa using hsub.add_const 3

/-- The golden ratio's reciprocal lies in `(½, 1)`, so the concrete
    golden-section search converges to the minimizer. -/
theorem gss_golden_converges (a0 b0 : ℝ) (h0 : enc (a0, b0)) :
    Tendsto (fun n => mid ((step ((Real.sqrt 5 - 1) / 2))^[n] (a0, b0))) atTop (𝓝 3) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, h5]
  have hhi : (2 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, h5]
  exact gss_converges _ a0 b0 (by linarith) (by linarith) h0

end Opt.Real.Gss
