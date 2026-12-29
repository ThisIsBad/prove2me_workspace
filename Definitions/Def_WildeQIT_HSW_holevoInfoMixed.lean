import Mathlib
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_AFW_cqState
import Definitions.Def_WildeQIT_AFW_qMutualInfo

namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Definition 13.3.1,
p. 401: the **Holevo information of a quantum channel** over mixed input ensembles,
`χ(N) ≡ max_{ρ_XA} I(X;B)_ρ` (13.84), "where the maximization is with respect to all input
classical–quantum states of the form in (13.82)", `ρ_XA ≡ Σ_x p_X(x)|x⟩⟨x|_X ⊗ ρ^x_A`, and
`I(X;B)_ρ` is evaluated on `ρ_XB ≡ Σ_x p_X(x)|x⟩⟨x|_X ⊗ N_{A→B}(ρ^x_A)` (13.83).

**Formalization Note.** As in `WildeQIT.HSW.holevoInfo` (the pure-state form (20.8)), except
that the signal states `ρ^x_A` are arbitrary density operators (`WildeQIT.IsDensityOperator`).
The alphabet is `Fin k`, the basis `{|x⟩}` standard, the maximum written as `sSup`. -/
noncomputable def holevoInfoMixed {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (ρ : Fin k → Matrix A A ℂ),
    (∀ x, WildeQIT.IsDensityOperator (ρ x)) ∧
    r = WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p (fun x => Φ (ρ x)))}

end WildeQIT.HSW
