import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Theorem 6.6** (p. 96), corrected: `|C||K| = N` and `|K| ⩾ 2/ε²` added. Let
`ρ^{MCK} = (1/N) Σ_{m=1}^N |m⟩⟨m|^M ⊗ |ψ_m⟩⟨ψ_m|^{CK}` for orthonormal `|ψ_m⟩ ∈ CK` with
`|C||K| = N`, and let `0 < ε ⩽ e^{−2}`, `N ⩾ 8√2/ε`,
`|K| ⩾ (32/ε) √(log(4N²/ε) ln(1/ε))` and `|K| ⩾ 2/ε²`. Then there is a unitary `U^{CK}` such
that every measurement `M^{C→X}` (any POVM on `C` with finitely many outcomes) satisfies
`‖M(Tr_K[U · ρ^{MCK}]) − M(π^C) ⊗ ρ^M‖₁ ⩽ 7ε`. -/
theorem theorem_6_6 {C K : Type} [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K]
    (N : ℕ) (ψ : Fin N → C × K → ℂ) (hψ : IsOrthonormalFamily ψ)
    (hdim : Fintype.card C * Fintype.card K = N)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-2))
    (hN : 8 * Real.sqrt 2 / ε ≤ (N : ℝ))
    (hK : 32 / ε * Real.sqrt (Real.logb 2 (4 * (N : ℝ) ^ 2 / ε) * Real.log (1 / ε))
      ≤ (Fintype.card K : ℝ))
    (hK2 : 2 / ε ^ 2 ≤ (Fintype.card K : ℝ)) :
    ∃ U ∈ Matrix.unitaryGroup (C × K) ℂ,
      ∀ (X : Type) [Fintype X] [DecidableEq X] (E : X → Matrix C C ℂ), IsPOVM E →
        lockingDeviation ψ U E ≤ 7 * ε := by sorry

end DupuisDecoupling.Locking

