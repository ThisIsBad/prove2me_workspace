import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic
import Definitions.Def_DupuisDecoupling_Locking_QKD

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Theorem 6.7** (p. 99). Let `P` be truly secure with parameter `ε` (`σ^{SE}` the final state
of the `n`-bit string `s` and Eve's register `E`, `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε`), and let `P′` send
Eve the register `C` holding `s_c` locked with key `s_k`, `e(s) = (s_c, s_k)`, by a unitary `U^{CK}`
that makes `{U|e(s)⟩}` an `ε`-locking scheme in the sense of Theorem 6.6: every measurement
`N^{C→X}` has `‖N(Tr_K[U · ρ^{SCK}]) − N(π^C) ⊗ π^S‖₁ ⩽ ε` (the property (6.4) used in the
proof). Let `ρ^{CES}` be the state at the end of `P′`. Then
(1) for every measurement superoperator `M^{CE→X}` there is a state `ξ^X` with
`‖M(ρ^{CES}) − ξ^X ⊗ π^S‖₁ ⩽ 2ε`; and
(2) if `0 ⩽ ε ⩽ 1/2`, `I_acc(S; CE) ⩽ 2εn + 2η(1 − 2ε) + 2η(2ε)`, i.e. every measurement
`{A_x}` on `S` and `{B_y}` on `CE` has outcome mutual information at most this bound. -/
theorem theorem_6_7 {n : ℕ} {C K E : Type} [Fintype C] [DecidableEq C] [Fintype K]
    [DecidableEq K] [Fintype E] [DecidableEq E]
    (e : BitString n ≃ C × K) (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (ε : ℝ)
    (hlock : ∀ (X : Type) [Fintype X] [DecidableEq X] (F : X → Matrix C C ℂ), IsPOVM F →
      lockingDeviation (fun s => basisVec (e s)) U F ≤ ε)
    (σ : Matrix (BitString n × E) (BitString n × E) ℂ) (hσ : IsTrulySecure ε σ) :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (M : X → Matrix (C × E) (C × E) ℂ), IsPOVM M →
      ∃ ξ : Matrix X X ℂ, IsDensity ξ ∧
        WildeQIT.traceNorm (QFairEx.kronMap (cqMap M) id (endStateP' U e σ) -
          ξ ⊗ₖ DupuisDecoupling.Decoupling.maxMixed (BitString n)) ≤ 2 * ε) ∧
    (0 ≤ ε → ε ≤ 1 / 2 →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (A : X → Matrix (BitString n) (BitString n) ℂ)
        (B : Y → Matrix (C × E) (C × E) ℂ), IsPOVM A → IsPOVM B →
          mutualInfo (measJoint B A (endStateP' U e σ)) ≤
            2 * ε * n + 2 * eta (1 - 2 * ε) + 2 * eta (2 * ε)) := by sorry

end DupuisDecoupling.Locking

