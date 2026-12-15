import Mathlib
import Definitions.Def_PrettyGoodShadow_coinEntropy

open MeasureTheory

namespace PrettyGoodShadow

/-- **Lemma 4.13** (arXiv:2610.06781, sha256 bd055b7d…, p.27). Let `θ` be any random variable on `[0, 1]`, and let
`1 ≤ m ≤ n`. For `i ∈ [n]` let `z_i ∼ Ber(θ)`, conditionally independent given `θ`. Then
`H(z_1, …, z_n) − H(z_1, …, z_m) ≤ (n − m) · E_θ[h(θ)] + log((n + 1)/(m + 1))`.

**Formalization Note** `θ` is a probability measure `μ` on `ℝ` carried by `[0, 1]`, with no finiteness assumed.
`H` is Shannon entropy in nats and `h` is Mathlib's `Real.binEntropy`, also in nats. `Real.binEntropy` is
continuous and bounded on `[0, 1]`, so the integral is not a junk value. -/
theorem lemma_4_13 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1)
    (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    coinEntropy μ n - coinEntropy μ m ≤
      ((n : ℝ) - m) * ∫ θ, Real.binEntropy θ ∂μ + Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) := by sorry

end PrettyGoodShadow

