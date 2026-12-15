import Mathlib
import Definitions.Def_SymBreakQGT_Basic
import Definitions.Def_SymBreakQGT_QLAN
import Definitions.Def_SymBreakQGT_SchurBlock

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.15** (arXiv:2609.11926v3, SM p. 64). For `λ ∈ Λ_n` and `n` large enough that (I.88) holds:
for any `x, u ∈ K_hor`, `‖L_λ(x)‖_HS ≤ √(2/(δ_* n)) ‖x‖` and `‖U^lin_λ(ū)‖_HS ≤ √(2/(δ_* n)) ‖u‖` (J.75); for
`X ∈ n_−` and `Y ∈ n_+`, `‖(L_λ)⁻¹(X)‖ ≤ √(2n) ‖X‖_HS` and `‖(U^lin_λ)⁻¹(Y)‖ ≤ √(2n) ‖Y‖_HS` (J.76). -/
theorem lemma_J_15 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n,
      (∀ x : JMode μ → ℂ, hsNorm (Lmat μ lam x) ≤ Real.sqrt (2 / (deltaStar μ * n)) * khorNorm x) ∧
      (∀ u : JMode μ → ℂ, hsNorm (Umat μ lam (fun j => star (u j))) ≤
        Real.sqrt (2 / (deltaStar μ * n)) * khorNorm u) ∧
      (∀ X ∈ nMinus μ, khorNorm (LmatInv μ lam X) ≤ Real.sqrt (2 * n) * hsNorm X) ∧
      (∀ Y ∈ nPlus μ, khorNorm (UmatInv μ lam Y) ≤ Real.sqrt (2 * n) * hsNorm Y) := by sorry

end SymBreakQGT

