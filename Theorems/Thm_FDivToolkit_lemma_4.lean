import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Cond7
import Definitions.Def_FDivToolkit_gwc
import Definitions.Def_FDivToolkit_weibullH
import Definitions.Def_FDivToolkit_WeibullTail

open MeasureTheory Filter Set
open scoped ENNReal

namespace FDivToolkit

/-- Lemma 4, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.13, in the Weibull setting of
§3.1, p.12: `𝓢 = [0, ∞)`, `ϕ = −log f ∈ Θ(x^k)` with `k > 0`, `θ > max{k, 1}`, and `H` the function of
(10). It holds that `F(0) = 1`, that `lim sup_{x→∞} H(ϕ(x))/x^θ < ∞`, that
`lim sup_{y→∞} H′(y)/H(y) < ∞` and that `lim inf_{x→∞} H(ϕ(x) − (t+1) log x − c)/x^t > 0` for all
`t ∈ (1, θ)` and `c ∈ (0, ∞)`. Moreover, Condition (7) is satisfied. Thus, the assertions of
Propositions 1, 2 and 3 hold true.

**Formalization Note.** The conclusions of the three propositions are written out in the last three
clauses, in the same form as `proposition_1`, `proposition_2` and `proposition_3`. Proposition 1 is
stated for every `κ > 0`, since `𝓢` is unbounded above and so `κmax = ∞`. For `x ≥ 0` the formula in
Proposition 2's lim sup condition is the second clause here. -/
theorem lemma_4 {k θ : ℝ} (hk : 0 < k) (hθ : max k 1 < θ) {H f : ℝ → ℝ} (hHdef : H = weibullH k θ)
    (hf : IsRefModel f) (hS : refSupport f = Ici 0) (hΘ : WeibullTail f k) :
    F0 H = 1 ∧
    (∃ C : ℝ, ∀ᶠ x in atTop, 0 < f x ∧ H (-Real.log (f x)) ≤ C * x ^ θ) ∧
    (∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y) ∧
    (∀ t ∈ Ioo 1 θ, ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in atTop,
      f x = 0 ∨ ε * x ^ t ≤ H (-Real.log (f x) - (t + 1) * Real.log x - c)) ∧
    Cond7 H f ∧
    (∀ κ : ℝ, 0 < κ →
      (∀ g ∈ ball H f κ, Integrable fun x => x * g x) ∧ BddAbove (meanSet H f κ) ∧
      ∃ α : ℝ × ℝ, IsWcParam H f κ α ∧
        gwc H f α ∈ ball H f κ ∧
        IsGreatest (meanSet H f κ) (∫ x, x * gwc H f α x) ∧
        (∀ g ∈ ball H f κ, ∫ x, x * g x = ∫ x, x * gwc H f α x → g =ᵐ[volume] gwc H f α) ∧
        ∀ β : ℝ × ℝ, IsWcParam H f κ β → β = α) ∧
    (∀ g : ℝ → ℝ, IsDensity g → densityMeasure g ≪ densityMeasure f →
      (∀ r : ℝ, 0 < r → ∫⁻ x in refSupport f ∩ Icc (-r) r, divIntegrand (Fbar H) f g x < ⊤) →
      (∃ c : ℝ, c < 1 ∧ ∀ᶠ x in cocompact ℝ, g x ≤ c) →
      ∫⁻ x in refSupport f, ENNReal.ofReal (|x| ^ θ * g x) < ⊤ →
      fDiv (Fbar H) f g < ⊤) ∧
    (∀ t ∈ Ioo 1 θ, ∀ g : ℝ → ℝ, IsDensity g → densityMeasure g ≪ densityMeasure f →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in atTop, δ ≤ x ^ (t + 1) * g x) →
      (∀ M : ℝ, ∀ᶠ x in atTop, M * f x < g x) →
      fDiv (Fbar H) f g = ⊤) := by sorry

end FDivToolkit

