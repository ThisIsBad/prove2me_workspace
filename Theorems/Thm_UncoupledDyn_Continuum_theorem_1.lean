import Mathlib
import Definitions.Def_UncoupledDyn_Continuum_Setting

namespace UncoupledDyn.Continuum

/-- THEOREM 1 (§II case), p. 1831: let `𝒰` be a family of games, each with a single Nash
equilibrium, containing every game of `𝒰₀` close enough to `Γ₀`. Then every uncoupled dynamic for
`𝒰` is not Nash-convergent. -/
theorem theorem_1 (U : Set Game) (hU : ∀ G ∈ U, ∃! x, IsNash G x)
    (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ))
    (hnbhd : ∃ η > (0 : ℝ), ∀ G ∈ U0, IsNear G Gamma0 η → G ∈ U)
    (hF : Uncoupled U F) : ¬ NashConvergent U F := by sorry

end UncoupledDyn.Continuum

