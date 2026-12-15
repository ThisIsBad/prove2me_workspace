import Mathlib
import Definitions.Def_ReplicableDecisions_IsValid
import Definitions.Def_ReplicableDecisions_IsMaxLikelihood
import Definitions.Def_ReplicableDecisions_weakGraph
import Definitions.Def_ReplicableDecisions_boundary

open MeasureTheory

namespace ReplicableDecisions

/-- **Theorem 3.6 (Selection-to-samples conversion).** Chen, *Replicable Decisions in Finite
Experiments*, STOC 2027 submission (sha256 52d181db…), Theorem 3.6, p.13 (PDF p.15). Let `Y` be finite,
`r > 0`, `0 < δ < 1`, `G` contain `G_{<r}`, `f_R` a selector drawn independently of the data, and
`n ≥ r⁻² log(M/δ)`. Then `A(S; R) = f_R(P̂(S))` has, at each `P`: (1) if `Pr_R[P ∈ B_G(f_R)] ≤ η`, then
`err_P(A) ≤ η + δ` and `rep_P(A) ≤ η + 2δ`; (2) if every `f_R` is neighborhood correct and
`Pr_R[P ∈ ∂_G f_R] ≤ η`, then `err_P(A) ≤ δ` and `rep_P(A) ≤ η + 2δ`.

**Formalization Note.** `f : Ω → ι → Y` is a random selector on an arbitrary probability space, and the
independence from the data is the product form of `err` and `rep`. -/
theorem theorem_3_6 {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι] [Fintype Z]
    [Fintype Y] (E : Experiment ι Z) (Γ : ι → Set Y) (hΓ : ∀ i, (Γ i).Nonempty)
    (G : SimpleGraph ι) {r δ : ℝ} (hr : 0 < r) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hG : strictGraph E r ≤ G) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ι → Y) (hf : ∀ i y, MeasurableSet {ω | f ω i = y}) {n : ℕ}
    (hn : Real.log ((Fintype.card ι : ℝ) / δ) / r ^ 2 ≤ n) (mle : (Fin n → Z) → ι)
    (hmle : IsMaxLikelihood E mle) (i : ι) (η : ℝ) :
    (μ.real {ω | i ∈ badSet G Γ (f ω)} ≤ η →
        err E Γ μ (fun x ω => f ω (mle x)) i ≤ η + δ ∧
          rep E μ (fun x ω => f ω (mle x)) i ≤ η + 2 * δ) ∧
      ((∀ ω, NeighborhoodCorrect G Γ (f ω)) → μ.real {ω | i ∈ boundary G (f ω)} ≤ η →
        err E Γ μ (fun x ω => f ω (mle x)) i ≤ δ ∧
          rep E μ (fun x ω => f ω (mle x)) i ≤ η + 2 * δ) := by sorry

end ReplicableDecisions

