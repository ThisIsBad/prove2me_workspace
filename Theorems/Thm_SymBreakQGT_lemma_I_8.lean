import Mathlib
import Definitions.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma I.8** (arXiv:2609.11926v3, SM p. 50). For the eigenvalues `μ₁ ≥ ⋯ ≥ μ_d ≥ 0` of `ρ₀`
(rank `R`) and `λ ⊢ n` with at most `d` rows, `p_{λ,n} > 0` iff `λ_{R+1} = 0`. -/
theorem lemma_I_8 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (n : ℕ) (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    0 < pLam μ lam ↔ RowsBeyondRankVanish μ lam := by sorry

end SymBreakQGT

