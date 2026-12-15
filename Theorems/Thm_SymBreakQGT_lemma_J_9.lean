import Mathlib
import Definitions.Def_SymBreakQGT_QLAN
import Definitions.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.9** (arXiv:2609.11926v3, SM p. 60). Let `λ ∈ Λ_n`. For any `ω ∈ Wt(E_λ)`, `|ω_i − λ̄_a| ≤ 2n^α`
for every block `a` and `i ∈ I_a` (J.28) (`λ̄_0 = 0` for the kernel block); in particular
`|ω_i − ω_j| ≤ 4n^α` for `i, j` in a common block. -/
theorem lemma_J_9 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ typicalSet μ α n) :
    ∀ wt ∈ Wt lam (Elam μ lam),
      (∀ i, |wt i - blockAvg μ lam i| ≤ 2 * (n : ℝ) ^ α) ∧
      (∀ i j, μ i = μ j → |wt i - wt j| ≤ 4 * (n : ℝ) ^ α) := by sorry

end SymBreakQGT

