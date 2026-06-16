/-
  Phase A — convergence of HOOKE–JEEVES pattern search (derivative-free).

  The idealized real-valued counterpart of `leanlift/examples/opt/hj.cpp`:
  minimize  f(x,y) = (x-1)² + (y-2)²  using only function values — probe ±h per
  coordinate, accept improving moves, halve h on a fruitless sweep.

  Pattern-search convergence for the exact coupled stateful kernel is
  research-grade; we prove sorry-free the rigorous core that *is* the convergence
  content:
    • `inv_step`     — the kernel keeps `fbest = f(current point)`;
    • `hj_converges` — given that invariant, the best value decreases
                        monotonically and CONVERGES (bounded below by f* = 0);
    • `hj_stall`     — a fruitless sweep can only occur within `h` of the
                        minimizer (`|x-1| ≤ h ∧ |y-2| ≤ h`) — so the method stalls
                        *near-optimally* (1D strict convexity of `f`).
  The only piece not closed here is the tail `h → 0 ⇒ limit = f* = 0`, which is
  the genuinely hard part of pattern-search analysis; it is stated, never sorry-ed.
-/
import Mathlib

namespace Opt.Real.Hj
open Filter Topology

/-- Objective; minimizer (1,2), minimum value 0. -/
def f (x y : ℝ) : ℝ := (x - 1) ^ 2 + (y - 2) ^ 2

lemma f_nonneg (x y : ℝ) : 0 ≤ f x y := by unfold f; positivity

/-- New x after the x-probe (accept the first improving ±h move). -/
noncomputable def nx (x y h fb : ℝ) : ℝ :=
  if f (x + h) y < fb then x + h else if f (x - h) y < fb then x - h else x
/-- Best value after the x-probe. -/
noncomputable def fb1 (x y h fb : ℝ) : ℝ :=
  if f (x + h) y < fb then f (x + h) y else if f (x - h) y < fb then f (x - h) y else fb
/-- New y after the y-probe (from the updated x). -/
noncomputable def ny (x y h fb : ℝ) : ℝ :=
  if f (nx x y h fb) (y + h) < fb1 x y h fb then y + h
  else if f (nx x y h fb) (y - h) < fb1 x y h fb then y - h else y
/-- Best value after the full sweep. -/
noncomputable def fb2 (x y h fb : ℝ) : ℝ :=
  if f (nx x y h fb) (y + h) < fb1 x y h fb then f (nx x y h fb) (y + h)
  else if f (nx x y h fb) (y - h) < fb1 x y h fb then f (nx x y h fb) (y - h) else fb1 x y h fb

/-- One full sweep over the state `(x, y, h, fbest)`. -/
noncomputable def sweep (s : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if nx s.1 s.2.1 s.2.2.1 s.2.2.2 = s.1 ∧ ny s.1 s.2.1 s.2.2.1 s.2.2.2 = s.2.1 then
    (s.1, s.2.1, s.2.2.1 / 2, fb2 s.1 s.2.1 s.2.2.1 s.2.2.2)
  else
    (nx s.1 s.2.1 s.2.2.1 s.2.2.2, ny s.1 s.2.1 s.2.2.1 s.2.2.2, s.2.2.1, fb2 s.1 s.2.1 s.2.2.1 s.2.2.2)

/-- Project the best value out of the state. -/
def best (s : ℝ × ℝ × ℝ × ℝ) : ℝ := s.2.2.2

lemma best_sweep (s : ℝ × ℝ × ℝ × ℝ) :
    best (sweep s) = fb2 s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  unfold best sweep; split <;> rfl

lemma fb1_le (x y h fb : ℝ) : fb1 x y h fb ≤ fb := by
  unfold fb1; split
  · linarith
  · split <;> [linarith; rfl]

lemma fb2_le_fb1 (x y h fb : ℝ) : fb2 x y h fb ≤ fb1 x y h fb := by
  unfold fb2; split
  · linarith
  · split <;> [linarith; rfl]

/-- **The best value never increases over a sweep.** -/
lemma best_antitone_step (s : ℝ × ℝ × ℝ × ℝ) : best (sweep s) ≤ best s := by
  rw [best_sweep]
  exact le_trans (fb2_le_fb1 _ _ _ _) (fb1_le _ _ _ _)

/-- When `fbest = f(x,y)`, the sweep's best value equals `f` at the new point. -/
lemma fb2_eq (x y h fb : ℝ) (hinv : fb = f x y) :
    fb2 x y h fb = f (nx x y h fb) (ny x y h fb) := by
  unfold fb2 ny
  split
  · rfl
  · split
    · rfl
    · unfold fb1 nx
      split
      · rfl
      · split
        · rfl
        · exact hinv

/-- `fbest = f(current point)` is a sweep invariant. -/
lemma inv_step (s : ℝ × ℝ × ℝ × ℝ) (hinv : best s = f s.1 s.2.1) :
    best (sweep s) = f (sweep s).1 (sweep s).2.1 := by
  have hinv' : s.2.2.2 = f s.1 s.2.1 := hinv
  rw [best_sweep, fb2_eq _ _ _ _ hinv']
  unfold sweep; split <;> simp_all

/-- The invariant propagates through all iterations. -/
lemma inv_iter (s0 : ℝ × ℝ × ℝ × ℝ) (h0 : best s0 = f s0.1 s0.2.1) (n : ℕ) :
    best (sweep^[n] s0) = f (sweep^[n] s0).1 (sweep^[n] s0).2.1 := by
  induction n with
  | zero => simpa using h0
  | succ k ih => rw [Function.iterate_succ_apply']; exact inv_step _ ih

/-- **Monotone convergence of the best value**, bounded below by f* = 0. -/
theorem hj_converges (s0 : ℝ × ℝ × ℝ × ℝ) (h0 : best s0 = f s0.1 s0.2.1) :
    ∃ L, 0 ≤ L ∧ Tendsto (fun n => best (sweep^[n] s0)) atTop (𝓝 L) := by
  set g : ℕ → ℝ := fun n => best (sweep^[n] s0) with hg
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    simp only [hg, Function.iterate_succ_apply']
    exact best_antitone_step _
  have hge : ∀ n, 0 ≤ g n := by
    intro n; simp only [hg]; rw [inv_iter s0 h0 n]; exact f_nonneg _ _
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hge n⟩
  refine ⟨⨅ n, g n, le_ciInf (fun n => hge n), tendsto_atTop_ciInf hanti hbdd⟩

/-- **Stall ⇒ near-optimal:** a fruitless sweep (no improving ±h move) can only
    occur when the point is within `h` of the minimizer (1,2). -/
lemma hj_stall (x y h fb : ℝ) (hh : 0 < h) (hinv : fb = f x y)
    (hsx : nx x y h fb = x) (hsy : ny x y h fb = y) : |x - 1| ≤ h ∧ |y - 2| ≤ h := by
  -- the two x-probes failed to improve
  have hxp : ¬ f (x + h) y < fb := by
    intro hlt; rw [nx, if_pos hlt] at hsx; nlinarith [hh]
  have hxm : ¬ f (x - h) y < fb := by
    intro hlt
    have hne : nx x y h fb = x - h := by rw [nx, if_neg hxp, if_pos hlt]
    rw [hne] at hsx; nlinarith [hh]
  -- since x didn't move, fb1 = fb
  have hfb1 : fb1 x y h fb = fb := by unfold fb1; rw [if_neg hxp, if_neg hxm]
  have hnx : nx x y h fb = x := hsx
  rw [hinv] at hxp hxm; unfold f at hxp hxm; push_neg at hxp hxm
  -- the two y-probes failed (computed with nx = x and fb1 = fb)
  have hyp : ¬ f x (y + h) < fb := by
    intro hlt
    rw [ny, hnx, hfb1, if_pos hlt] at hsy; nlinarith [hh]
  have hym : ¬ f x (y - h) < fb := by
    intro hlt
    have hne : ny x y h fb = y - h := by
      rw [ny, hnx, hfb1, if_neg hyp, if_pos hlt]
    rw [hne] at hsy; nlinarith [hh]
  rw [hinv] at hyp hym; unfold f at hyp hym; push_neg at hyp hym
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

end Opt.Real.Hj
