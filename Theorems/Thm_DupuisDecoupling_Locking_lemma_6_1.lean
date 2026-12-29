import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Lemma 6.1** (p. 91). Let `{ρ_m^{CK} : m ∈ {1,…,N}}` be an `ε`-locking scheme
(Definition 6.2) and `ω^{MC} = (1/N) Σ_i |i⟩⟨i|^M ⊗ ρ_i^C`. Then
`I_acc(M; C)_ω ⩽ ε log N + 2η(1 − ε) + 2η(ε)`, `η(x) = −x log x`, `log` to base 2.
`I_acc(M; C)_ω ⩽ b` is stated as: for all measurements `{A_x}` on `M` and `{B_y}` on `C` (POVMs with
finitely many outcomes), the outcome mutual information is at most `b`. The message register is
the finite type `μ` with `N = |μ|`; `0 ⩽ ε ⩽ 1` is the domain of `η(1 − ε)`. -/
theorem lemma_6_1 {μ C K : Type} [Fintype μ] [DecidableEq μ] [Fintype C] [DecidableEq C]
    [Fintype K] [DecidableEq K] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ρ : μ → Matrix (C × K) (C × K) ℂ) (hlock : IsLockingScheme ε ρ)
    (X Y : Type) [Fintype X] [Fintype Y] (EM : X → Matrix μ μ ℂ) (EC : Y → Matrix C C ℂ)
    (hEM : IsPOVM EM) (hEC : IsPOVM EC) :
    mutualInfo (measJoint EM EC (omegaMC ρ)) ≤
      ε * Real.logb 2 (Fintype.card μ) + 2 * eta (1 - ε) + 2 * eta ε := by sorry

end DupuisDecoupling.Locking

