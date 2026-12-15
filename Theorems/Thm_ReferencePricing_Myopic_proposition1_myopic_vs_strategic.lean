import Mathlib
import Definitions.Def_ReferencePricing_Myopic_Assumptions
import Definitions.Def_ReferencePricing_Myopic_optPrice
import Definitions.Def_ReferencePricing_Myopic_myopicPrice

open Filter Topology

namespace ReferencePricing.Myopic

/-- Proposition 1 (Myopic vs. Strategic Firm), p. 418, under the standing assumptions of §4:
(i) for every reference price `r ∈ P`, `p*(r) ≥ p̃(r)`;
(ii) for every initial reference price `r₀ ∈ P` and every `t`, `p^M_t ≤ p*_t`;
(iii) there is one price `p^{M*} ∈ P` such that every myopic price path, from every `r₀ ∈ P`,
is monotone (increasing or decreasing) and converges to `p^{M*}`. -/
theorem proposition1_myopic_vs_strategic (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (α β pbar : ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hR0 : ∀ r, R 0 r = 0) (hd : Differentiable ℝ d)
    (hA1 : Assumption1 d R pbar) (hA2 : Assumption2 R) (hA3 : Assumption3 d R pbar) :
    (∀ r ∈ Set.Icc (0 : ℝ) pbar,
        myopicPrice (profit d R) pbar r ≤ optPrice (profit d R) α β pbar r) ∧
      (∀ r₀ ∈ Set.Icc (0 : ℝ) pbar, ∀ t : ℕ,
        myopicPricePath (profit d R) α pbar r₀ t ≤ pricePath (profit d R) α β pbar r₀ t) ∧
      (∃ pM ∈ Set.Icc (0 : ℝ) pbar, ∀ r₀ ∈ Set.Icc (0 : ℝ) pbar,
        (Monotone (myopicPricePath (profit d R) α pbar r₀) ∨
            Antitone (myopicPricePath (profit d R) α pbar r₀)) ∧
          Tendsto (myopicPricePath (profit d R) α pbar r₀) atTop (𝓝 pM)) := by sorry

end ReferencePricing.Myopic

