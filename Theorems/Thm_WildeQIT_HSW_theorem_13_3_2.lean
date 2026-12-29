import Mathlib
import Definitions.Def_WildeQIT_QChannel
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_AFW_cqState
import Definitions.Def_WildeQIT_AFW_qMutualInfo
import Definitions.Def_WildeQIT_HSW_holevoInfo
import Definitions.Def_WildeQIT_HSW_holevoInfoMixed

open Matrix

namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.3.2,
p. 404: "It is sufficient to maximize the Holevo information with respect to pure states:
χ(N) = max_{ρ_XA} I(X; B)_ρ = max_{τ_XA} I(X; B)_τ, (13.104) where
τ_XA ≡ Σ_x p_X(x)|x⟩⟨x|_X ⊗ |φ_x⟩⟨φ_x|_A, (13.105) and ρ_XB and τ_XB are the states that result
from sending the A system of ρ_XA and τ_XA through the quantum channel N_{A→B}, respectively."

**Formalization Note.** The maximum over mixed ensembles (Definition 13.3.1) is
`WildeQIT.HSW.holevoInfoMixed N.apply`, the one over pure ensembles (20.8) is
`WildeQIT.HSW.holevoInfo N.apply`; both are `sSup`s. The first conjunct is the equality of the
two; the second states that the pure-state supremum is a maximum, attained by some ensemble
`{p_X(x), |φ_x⟩}` (a pure ensemble is a mixed one, so the mixed maximum is attained too). The
input space is nonempty (`[Nonempty A]`), as is every Hilbert space of the book. -/
theorem theorem_13_3_2 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B]
    [DecidableEq B] (N : WildeQIT.QChannel A B) :
    holevoInfoMixed N.apply = holevoInfo N.apply ∧
      ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (φ : Fin k → A → ℂ),
        (∀ x, star (φ x) ⬝ᵥ φ x = 1) ∧
        WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
          (fun x => N.apply (Matrix.vecMulVec (φ x) (star (φ x))))) = holevoInfo N.apply := by sorry

end WildeQIT.HSW

