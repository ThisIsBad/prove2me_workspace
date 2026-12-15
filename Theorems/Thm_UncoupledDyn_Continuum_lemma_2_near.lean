import Mathlib
import Definitions.Def_UncoupledDyn_Continuum_Setting

namespace UncoupledDyn.Continuum

/-- Appendix, p. 1835: let `𝒰` have the single-Nash-equilibrium property and contain every game
of `𝒰₀` close to `Γ₀`, and let `F` be uncoupled and Nash-convergent for `𝒰`. Then the two
conclusions of Lemma 2 used in §II hold for `fⁱ = Fⁱ( · ; u₀ⁱ)`: `fⁱ(2xʲ, xʲ) = 0` for `xʲ` near `0`,
and `Jⁱ = (∂fⁱ_k(0,0)/∂xⁱ_l)_{k,l}` has only eigenvalues with negative real parts. -/
theorem lemma_2_near (U : Set Game) (hU : ∀ G ∈ U, ∃! x, IsNash G x)
    (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ))
    (hnbhd : ∃ η > (0 : ℝ), ∀ G ∈ U0, IsNear G Gamma0 η → G ∈ U)
    (hF : Uncoupled U F) (hNC : NashConvergent U F) :
    (∀ i : Fin 2, ∀ᶠ w in nhds (0 : ℂ),
        F (fun m => if m = i then 2 * w else w) Gamma0 i = 0) ∧
      ∀ i : Fin 2, FatkhullinPolyak.Discrete.IsHurwitz (ownJac F Gamma0 i 0) := by sorry

end UncoupledDyn.Continuum

