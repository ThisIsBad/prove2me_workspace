import Mathlib
import Definitions.Def_SumDiffExponents_GraphSums
import Definitions.Def_SumDiffExponents_Entropy
import Definitions.Def_SumDiffExponents_InjectivePair
open MeasureTheory

namespace SumDiffExponents

universe u v

/-- **Lemma 3.1** (Tomar, *Certified upper bounds for two sum-difference exponents*, hexagon:2611.00469v1, p. 5). Let `G` be an abelian group and `λ_X, λ_Y, λ_S ≥ 0`. If (3.1) holds for every injective
pair in `G`, then (a) the entropy inequality for `X − Y` holds for all pairs in `G`, and (b) the inequality for sums
and differences along a graph holds for all finite `A, B ⊆ G` and `E ⊆ A × B`.

**Formalization Note.** `lX, lY, lS` are `λ_X, λ_Y, λ_S`. The hypothesis is (3.1) for the injective pairs of the
given group only. The graph of the paper is `E`. When an exponent is `0`, `0 ^ 0 = 1`. -/
theorem lemma_3_1 {G : Type u} [AddCommGroup G] [DecidableEq G] {lX lY lS : ℝ}
    (hX : 0 ≤ lX) (hY : 0 ≤ lY) (hS : 0 ≤ lS)
    (h31 : ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → G),
      IsFinitelyValued X → IsFinitelyValued Y → IsInjectivePair μ X Y →
      entropy μ (fun ω => (X ω, Y ω)) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω)) :
    (∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → G),
      IsFinitelyValued X → IsFinitelyValued Y →
      entropy μ (fun ω => X ω - Y ω) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω)) ∧
    (∀ (A B : Finset G) (E : Finset (G × G)), E ⊆ A ×ˢ B →
      ((graphDiff E).card : ℝ) ≤
        (A.card : ℝ) ^ lX * (B.card : ℝ) ^ lY * ((graphSum E).card : ℝ) ^ lS) := by sorry

end SumDiffExponents

