import Mathlib
import Definitions.Def_UncoupledDyn_Continuum_Setting

namespace UncoupledDyn.Continuum

/-- LEMMA 2, p. 1832: let `F` be an uncoupled, Nash-convergent dynamic for `𝒰₀`. If `yⁱ` is the
unique `uⁱ`-best reply of `i` to `yʲ` in a game of `𝒰₀` with payoff `uⁱ` for `i`, then
`Fⁱ(yⁱ, yʲ; uⁱ) = 0` and the `2 × 2` matrix `Jⁱ = (∂Fⁱ_k(yⁱ, yʲ; uⁱ)/∂xⁱ_l)_{k,l}` has only
eigenvalues with negative real parts. -/
theorem lemma_2 (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ)) (hF : Uncoupled U0 F)
    (hNC : NashConvergent U0 F) (G : Game) (hG : G ∈ U0) (i : Fin 2) (y : Fin 2 → ℂ)
    (hy : y ∈ X) (hbest : ∀ z ∈ D, z ≠ y i → G i (Function.update y i z) < G i y) :
    F y G i = 0 ∧ FatkhullinPolyak.Discrete.IsHurwitz (ownJac F G i y) := by sorry

end UncoupledDyn.Continuum

