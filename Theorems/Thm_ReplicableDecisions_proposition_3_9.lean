import Mathlib
import Definitions.Def_ReplicableDecisions_IsValid
import Definitions.Def_ReplicableDecisions_hopSeparation
import Definitions.Def_ReplicableDecisions_confidenceBound

open MeasureTheory

namespace ReplicableDecisions

/-- **Proposition 3.9 (Confidence lower bound).** Chen, *Replicable Decisions in Finite Experiments*,
STOC 2027 submission (sha256 52d181db…), Proposition 3.9, p.14 (PDF p.16). Let `A₀, A₁ ≠ ∅` and
`0 < β < 1/4`. Any algorithm accurate with error at most `β` on `A₀ ∪ A₁` has `(1 − s₁²)^{2n} ≤ 4β`.
Consequently, for every `ρ`, `n⋆(β, ρ) ≥ log(1/(4β)) / (2 log(1/(1 − s₁²)))`, read as zero if `s₁ = 1`.
If `s₁² ≤ 1/2`, this is at least `log(1/(4β))/(4s₁²)`.

**Formalization Note.** The first assertion has no replication hypothesis and covers every `n`, including
`n = 0`, and every seed space. The second holds for every member of `validSampleSizes`, which gives the
bound on the minimum whenever it exists; when the set is empty, `n⋆ = +∞` and the bound is free. -/
theorem proposition_3_9 {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {β : ℝ} (hβ₀ : 0 < β) (hβ : β < 1 / 4) :
    (∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : (Fin n → Z) → Ω → Bool), IsSeedMeasurable A →
        (∀ i ∈ forcedClass Γ false ∪ forcedClass Γ true, err E Γ μ A i ≤ β) →
        (1 - hopSeparation E Γ 1 ^ 2) ^ (2 * n) ≤ 4 * β) ∧
      (∀ ρ : ℝ, ∀ n ∈ validSampleSizes E Γ β ρ, confidenceBound β (hopSeparation E Γ 1) ≤ n) ∧
      (hopSeparation E Γ 1 ^ 2 ≤ 1 / 2 →
        Real.log (1 / (4 * β)) / (4 * hopSeparation E Γ 1 ^ 2) ≤
          confidenceBound β (hopSeparation E Γ 1)) := by sorry

end ReplicableDecisions

