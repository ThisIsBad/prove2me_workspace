import Mathlib
import Definitions.Def_ApproxNashSet_Model
import Definitions.Def_ApproxNashSet_Algorithm

open scoped Pointwise

namespace ApproxNashSet

/-- **Lemma 4.10 — the exact convex projections sandwich the Pareto set.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, Lemma 4.10, p.11: "Let Assumptions 4.1 and 4.2 be
satisfied. For any i = 1, ..., N it holds argMin{(x−i, −x−i, fi(x)) | x ∈ X} ⊆ ⋃_{j=1}^{ki} X̄j_i ⊆
ε1 argMin{(x−i, −x−i, fi(x)) | x ∈ X}."

Hypotheses: Assumption 4.2 (`X = conv V`, `V` nonempty and finite; this implies Assumption 4.1.1,
`X` convex and compact), Assumption 4.1.2 (every `fᵢ` convex), approximation levels `ε₁, ε₂ > 0`,
and a run `R` of Algorithm 4.8. `X̄ʲᵢ` is the convex projection (14) of the `j`-th set of step 2.

**Formalization Note.** The run abstracts the external subroutines of steps 1–3 by their stated
guarantees (see `Run`). -/
theorem lemma_4_10 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (V : Finset (Joint n))
    (hV : V.Nonempty) (hX : X = convexHull ℝ (↑V : Set (Joint n)))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (R : Run n f X V ε₁ ε₂) (i : ι) :
    argMin (g n f i) X ⊆ ⋃ j, convProj (g n f i) X (R.F i j) ∧
      (⋃ j, convProj (g n f i) X (R.F i j)) ⊆ epsArgMin (g n f i) X (cbar n i) ε₁ := by sorry

end ApproxNashSet

