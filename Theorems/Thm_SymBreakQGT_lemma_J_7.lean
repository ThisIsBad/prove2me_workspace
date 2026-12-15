import Mathlib
import Definitions.Def_SymBreakQGT_QLAN
import Definitions.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.7** (arXiv:2609.11926v3, SM p. 59). Fix a block `a` and list `I_a = {i₁ < ⋯ < i_{d_a}}`. Every
`ω ∈ Wt(E_λ)` satisfies `Σ_{r≤k} ω_{i_r} ≤ Σ_{r≤k} λ_{i_r}` (`1 ≤ k ≤ d_a`) and
`Σ_{r ≤ d_a} ω_{i_r} = Σ_{r ≤ d_a} λ_{i_r} = |λ(a)|` (J.21). The first `k` elements of `I_a` are
`{j ∈ I_a : j ≤ t}` for the `k`-th element `t`. -/
theorem lemma_J_7 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    ∀ wt ∈ Wt lam (Elam μ lam), ∀ i t : Fin D, μ t = μ i →
      (∑ j ∈ Finset.univ.filter (fun j => μ j = μ i ∧ j ≤ t), wt j ≤
        ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i ∧ j ≤ t), (lam j : ℝ)) ∧
      ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), wt j = blockTotal μ lam i := by sorry

end SymBreakQGT

