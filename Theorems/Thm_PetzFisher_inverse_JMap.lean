import Mathlib
import Definitions.Def_PetzFisher_JMap

open scoped Matrix ComplexOrder

namespace PetzFisher

/-- Petz–Ghinea, *Introduction to quantum Fisher information*, arXiv:1008.2417v1, §1.2, p.8
(unnumbered): "The inverse of `𝕁^f_D` is the mapping `(1/f)(𝕃_D ℝ_D^{-1}) ℝ_D^{-1}` which acts as
`B ↦ Y ∘ B` with `Y_{ij} = 1/m_f(λ_i, λ_j)`", where `m_f(x, y) = y f(x/y)` (p.8, above (12)).

Three clauses: for `f` positive on `(0, ∞)` and `D` positive definite, the published
`inverseMetric f D` (the mapping `(1/f)(𝕃_D ℝ_D^{-1}) ℝ_D^{-1}`) is a left and a right inverse of
`𝕁^f_D`; and for diagonal `D = Diag(λ₁, …, λₙ)` with `λ_i > 0` it acts entrywise as
`B_{ij} ↦ B_{ij} / (λ_j f(λ_i/λ_j))`.

**Formalization Note.** The page states this for the standard operator monotone functions of §1.2;
only positivity of `f` on `(0, ∞)` is assumed here, which every standard function has
(`2x/(x+1) ≤ f(x)`, p.8). -/
theorem inverse_JMap {I : Type} [Fintype I] [DecidableEq I] (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → 0 < f x) :
    (∀ (D : Matrix I I ℂ), D.PosDef → ∀ B : Matrix I I ℂ,
      QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f D (JMap f D B) = B ∧
      JMap f D (QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f D B) = B) ∧
    (∀ (lam : I → ℝ), (∀ i, 0 < lam i) → ∀ (B : Matrix I I ℂ) (i j : I),
      QAlgorithms.Papers.Independent.Bridge50.P31.inverseMetric f
          (Matrix.diagonal (fun a => ((lam a : ℝ) : ℂ))) B i j =
        ((((lam j * f (lam i / lam j)) : ℝ) : ℂ))⁻¹ * B i j) := by sorry

end PetzFisher

