import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_gwc

open MeasureTheory
open scoped ENNReal

namespace FDivToolkit

/-- Proposition 1, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.8. Assume (5). Then the
worst case in (4) is finite, and there is `κmax ∈ (0, ∞]` such that for all `κ ∈ (0, κmax)` there are
`(α₁, α₂) ∈ ℝ × (0, ∞)` for which the worst-case model has the density `g^wc` of (6); these parameters
are uniquely characterized by `∫ g^wc = 1` and `D_F(η^wc|ν) = κ`. If `sup 𝓢 = ∞` then `κmax = ∞`.

**Formalization Note.** "Finite" is stated for every `κ > 0` as: every member of the ball has an
integrable `x g(x)`, and the means are bounded above. "The worst-case model has the density `g^wc`"
is: `g^wc` is in the ball, its mean is the greatest mean, and every member of the ball with that mean
equals `g^wc` almost everywhere (proof, p.32: "the maximizer in (4) is unique"). -/
theorem proposition_1 {H f : ℝ → ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f) :
    (∀ κ : ℝ, 0 < κ →
      (∀ g ∈ ball H f κ, Integrable fun x => x * g x) ∧ BddAbove (meanSet H f κ)) ∧
    ∃ κmax : ℝ≥0∞, 0 < κmax ∧ (¬ BddAbove (refSupport f) → κmax = ⊤) ∧
      ∀ κ : ℝ, 0 < κ → ENNReal.ofReal κ < κmax →
        ∃ α : ℝ × ℝ, IsWcParam H f κ α ∧
          gwc H f α ∈ ball H f κ ∧
          IsGreatest (meanSet H f κ) (∫ x, x * gwc H f α x) ∧
          (∀ g ∈ ball H f κ, ∫ x, x * g x = ∫ x, x * gwc H f α x → g =ᵐ[volume] gwc H f α) ∧
          ∀ β : ℝ × ℝ, IsWcParam H f κ β → β = α := by sorry

end FDivToolkit

