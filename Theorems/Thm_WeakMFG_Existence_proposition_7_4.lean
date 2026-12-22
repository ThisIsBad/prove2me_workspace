import Mathlib
import Definitions.Def_WeakMFG_Existence_UHC

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Proposition 7.4 (Carmona–Lacker, arXiv:1307.1152v2, p. 23), corrected: let `K` be a nonempty
compact convex metrizable subset of a locally convex topological vector space and `E` a normed
vector space. Suppose `Γ : K → 2^E` is upper hemicontinuous with nonempty, compact and convex
values, and `φ : K × E → K` is continuous. Then there is `x ∈ K` with
`x ∈ φ(x, Γ(x)) := {φ(x, y) : y ∈ Γ(x)}`.
Formalization Note: the page assumes closed (not compact) values and does not say nonempty. As
printed the statement is false (constant `Γ ≡ ∅`; and, with nonempty closed unbounded values, a
counterexample with `K = [0, 1]`, `E = ℝ²` recorded in the mission notes). The proof on the page
uses that `Γ(K)` is compact (A–B Lemma 17.8, which needs compact values) and Cellina's theorem
(nonempty values): those are the hypotheses stated here. -/
theorem proposition_7_4 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set V) (hKc : IsCompact K) (hKconv : Convex ℝ K)
    (hKm : TopologicalSpace.MetrizableSpace K) (hKne : K.Nonempty)
    (Γ : K → Set E) (hΓ : ∀ x, UHCAt Γ x) (hΓc : ∀ x, IsCompact (Γ x))
    (hΓconv : ∀ x, Convex ℝ (Γ x)) (hΓne : ∀ x, (Γ x).Nonempty)
    (φ : K × E → K) (hφ : Continuous φ) :
    ∃ x : K, ∃ y ∈ Γ x, φ (x, y) = x := by sorry

end WeakMFG.Existence

