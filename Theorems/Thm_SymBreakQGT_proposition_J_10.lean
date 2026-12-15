import Mathlib
import Definitions.Def_SymBreakQGT_QLAN
import Definitions.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition J.10** (spread of `F_kH_λ`-weights; arXiv:2609.11926v3, SM p. 60). Let `λ ∈ Λ_n` and `k ≥ 0`.
Every `ω ∈ Wt(F_kH_λ)` satisfies `|ω_i − λ̄_a| ≤ 2n^α + k` for all `a` and `i ∈ I_a` (J.33); in particular
`|ω_i − ω_j| ≤ 4(n^α + k)` for `i, j` in a common block (J.34). -/
theorem proposition_J_10 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) {n : ℕ} (lam : Fin D → ℕ) (hlam : lam ∈ typicalSet μ α n) (k : ℕ) :
    ∀ wt ∈ Wt lam (Fk μ lam k),
      (∀ i, |wt i - blockAvg μ lam i| ≤ 2 * (n : ℝ) ^ α + k) ∧
      (∀ i j, μ i = μ j → |wt i - wt j| ≤ 4 * ((n : ℝ) ^ α + k)) := by sorry

end SymBreakQGT

