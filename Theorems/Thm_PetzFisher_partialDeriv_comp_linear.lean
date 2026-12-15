import Mathlib
import Definitions.Def_PetzFisher_partialDeriv
import Definitions.Def_PetzFisher_scoreOperator

open scoped Matrix ComplexOrder

namespace PetzFisher

/-- Petz–Ghinea, *Introduction to quantum Fisher information*, arXiv:1008.2417v1, proof of
Theorem 2.3, first sentence, p.15: "We set `B_i(θ) := ∂_{θ_i} ρ(θ)`. Then
`𝕁^{-1}_{β(ρ(θ))} β(B_i(θ))` is the score operator of `β(𝓜)`."

For a linear map `β : Mₙ → Mₘ` and a family `θ ↦ ρ(θ)` entrywise differentiable on an open set
`G ⊆ ℝᵏ`: the image family `θ ↦ β(ρ(θ))` is entrywise differentiable on `G`, and at every `θ ∈ G`
its partial derivatives are `∂_{θ_i} β(ρ(θ)) = β(B_i(θ))`, so that its score operator (25) is
`L^f_i(θ) = (𝕁^f_{β(ρ(θ))})^{-1}(β(B_i(θ)))`.

**Formalization Note.** Only ℂ-linearity of `β` is used; complete positivity and trace
preservation, which the theorem assumes, are not needed for this step. The score-operator clause
holds for every `f : ℝ → ℝ`. -/
theorem partialDeriv_comp_linear {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {k : ℕ} (β : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (G : Set (Fin k → ℝ)) (hG : IsOpen G) (ρ : (Fin k → ℝ) → Matrix I I ℂ)
    (hdiff : ∀ a b, DifferentiableOn ℝ (fun θ => ρ θ a b) G) :
    (∀ a b, DifferentiableOn ℝ (fun θ => β (ρ θ) a b) G) ∧
    (∀ θ ∈ G, ∀ i : Fin k, partialDeriv (fun θ' => β (ρ θ')) θ i = β (partialDeriv ρ θ i)) ∧
    (∀ (f : ℝ → ℝ), ∀ θ ∈ G, ∀ i : Fin k,
      scoreOperator f (fun θ' => β (ρ θ')) θ i =
        QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f (β (ρ θ))
          (β (partialDeriv ρ θ i))) := by sorry

end PetzFisher

