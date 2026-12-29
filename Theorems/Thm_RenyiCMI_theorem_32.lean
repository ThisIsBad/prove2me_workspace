import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.Def_RenyiCMI_Basic
import Definitions.Def_RenyiCMI_Core
import Definitions.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Theorem 32** (arXiv:1403.6102v6, p. 26, Eq. (7.6)), corrected for `α > 1`. For a pure
four-party state `ψ_ABCD` and `α ∈ (0,1) ∪ (1,∞)`, `I_α(A;B|C)_ψ = I_α(B;A|D)_ψ` (Definition 7 on
both sides; on the right `B` is the first system, `A` the second and `D` the conditioning one, for
`ψ_ABD`), provided `α < 1`, or `α > 1` and on each side the support of the (A.2) operator
`Tr_A{ψ_C^{(α−1)/2} ψ_AC^{(1−α)/2} ψ_ABC^α ψ_AC^{(1−α)/2} ψ_C^{(α−1)/2}}` (resp. its `ABD`
analogue) lies in the support of `ψ_BC` (resp. `ψ_AD`), the premise under which Proposition 8, used
by the paper's proof, holds. -/
theorem theorem_32 {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : A × B × C × D → ℂ) (hψ : IsUnitVec ψ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ (suppLE (sigmaStarCore (psiABC ψ) α) (margBC (psiABC ψ)) ∧
      suppLE (sigmaStarCore (psiBAD ψ) α) (margBC (psiBAD ψ)))) :
    renyiCMI (psiABC ψ) α = renyiCMI (psiBAD ψ) α := by sorry

end RenyiCMI

