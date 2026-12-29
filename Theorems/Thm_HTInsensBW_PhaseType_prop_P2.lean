import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model
import Definitions.Def_HTInsensBW_PhaseType_InnerProduct

namespace HTInsensBW.PhaseType

open Matrix MeasureTheory

/-- **Property (P2'), p. 26.** (Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, pp. 26–27, (P2').)
There is a constant `η_min > 0` such that for every state `n` and every link `ℓ`,
`⟨b^(ℓ) - b̂^(ℓ), (-Sᵀ)(ρ^(0) - nx)⟩ ≥ κ_min η_min ‖b^(ℓ) - b̂^(ℓ)‖²`, with `κ_min = min_r κ_r`.

**Formalization Note** `η_min` is "a positive constant to be defined later" (p. 27), hence
existential, chosen before `n` and `ℓ`. `x` is arbitrary (no optimality is used). Hypotheses:
0/1 routing matrix, `κ_r > 0`, `λ^(0)_r > 0` (standing). -/
theorem prop_P2 {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r) (x : (Fin R → ℕ) → Fin R → ℝ) :
    ∃ ηmin : ℝ, 0 < ηmin ∧ ∀ (n : State N) (ℓ : Fin L),
      kappaMin N * ηmin * msq N (bvec N ℓ - bhat N x n ℓ) ≤
        mInner N (bvec N ℓ - bhat N x n ℓ) ((-Sfull N)ᵀ *ᵥ (rho0 N - nx N x n)) := by sorry

end HTInsensBW.PhaseType

