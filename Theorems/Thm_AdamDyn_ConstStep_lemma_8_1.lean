import Mathlib
import Definitions.Def_AdamDyn_ConstStep_StochasticModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace AdamDyn.ConstStep

/-- Lemma 8.1 (p. 21), corrected at `n = 0`: there is `γ̄0 > 0` such that for every `R > 0`
there is `s > 0` with
`sup { E‖H_γ(n+1, z, ξ)‖^{1+s} : γ ∈ (0, γ̄0], n ∈ ℕ, z ∈ 𝒵₊, ‖e_γ(n, z)‖ ≤ R } < ∞`,
where for `n = 0` the supremum is over `z = (x, 0, v)` (as printed, with `e_γ(0, z) = z` and
`m ≠ 0`, the `x`-block of `H_γ(1, z, ξ)` is of order `|m|/(1 − ᾱ(γ))` and the supremum is
infinite). Assumption 4.2 is read as 4.2 ii) with `p = 2`. -/
theorem lemma_8_1 {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : E d → Ξ → ℝ) (gf : E d → Ξ → E d) (αbar βbar : ℝ → ℝ) (a b ε : ℝ)
    (h22 : Assumption22 μ f gf)
    (h25 : Assumption25 αbar βbar a b)
    (h42 : Assumption42ii μ gf 2)
    (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ R : ℝ, 0 < R → ∃ s : ℝ, 0 < s ∧
      (⨆ (γ : ℝ) (_ : γ ∈ Set.Ioc 0 γ0) (n : ℕ) (z : Z d)
          (_ : InZplus z ∧ zNorm (eGamma αbar βbar γ n z) ≤ R ∧ (n = 0 → z.2.1 = 0)),
        ∫⁻ ξ, ENNReal.ofReal (zNorm (HGamma gf αbar βbar ε γ (n + 1) z ξ)) ^ (1 + s) ∂μ) < ⊤ := by sorry

end AdamDyn.ConstStep

