/-
  Phase B2 — the vendoring seam for a "proper" float library.

  Phase C composes against the abstract `Opt.Float.RoundingModel` (a rounding map
  + ulp + the proven ½·ulp bound), NOT against the concrete in-repo `fmtModel`.
  So a heavier, fully-IEEE float formalization can be dropped in *without
  touching the composed proofs* — it only has to provide a `RoundingModel`:

    • Flean (parametric `FloatCfg`, computable over ℚ, sorry-free error bounds)
    • FLoPS (the P3109 low-precision standard; stochastic rounding + saturation)
    • FloatSpec (Flocq-style IEEE-754 structure)

  To vendor one (when network / Mathlib-version alignment allows), add it as a
  lake dependency and define, e.g.:

      noncomputable def fleanModel (cfg : Flean.FloatCfg) : RoundingModel where
        round := fun x => (Flean.round cfg x : ℚ)
        ulp   := Flean.ulp cfg
        ulp_pos := …            -- from Flean
        round_half := …         -- from Flean's proven relative/ulp bound

  and pass `fleanModel cfg` wherever `f32Model` / `f64Model` are used today.

  The point: the in-repo `fmtModel` is the *default* instance that closes the
  end-to-end bound now (offline, dependency-free); the vendored library is a
  drop-in upgrade behind the same interface.
-/
import Opt.Float.Fmt

namespace Opt.Float

/-- The default rounding model used by the composed bounds: binary64. -/
noncomputable def defaultModel : RoundingModel := f64Model

/-- Any model is usable by Phase C precisely because it carries the bound. -/
example (M : RoundingModel) (x : ℚ) : |M.round x - x| ≤ M.ulp / 2 := M.round_half x

end Opt.Float
