import Mathlib
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_AFW_cqState
import Definitions.Def_WildeQIT_AFW_qMutualInfo

open Matrix

namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, (20.8)–(20.9), p. 561:
the **Holevo information of a channel**, `χ(N) ≡ max_ρ I(X;B)`, "where the maximization is with
respect to classical–quantum states ρ_XB of the following form:
ρ_XB ≡ Σ_x p_X(x)|x⟩⟨x|_X ⊗ N_{A′→B}(ψ^x_{A′})", with pure input states `ψ^x`.

**Formalization Note.** The map `Φ` is the channel's action on operators (`N.apply` for a
`WildeQIT.QChannel`, `WildeQIT.HSW.tensorPowMap N k` for `N^⊗k`). The classical alphabet is an
arbitrary finite set; it is taken to be `Fin k` for some `k`, which loses nothing because the
mutual information is invariant under relabelling the alphabet. `p_X` is a published
`WildeQIT.FinDist (Fin k)`, `ψ^x = |ψ_x⟩⟨ψ_x|` with `ψ_x` a unit vector, `|x⟩` the standard
basis (`U = 1`), and `I(X;B)` is `WildeQIT.AFW.qMutualInfo`. The maximum is written as `sSup`;
for a channel the set is nonempty (when `A` is nonempty) and bounded above by `log₂ |B|`, so
`sSup` is its least upper bound, and Theorem 13.3.2 states that it is attained. -/
noncomputable def holevoInfo {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (k : ℕ) (p : WildeQIT.FinDist (Fin k)) (ψ : Fin k → A → ℂ),
    (∀ x, star (ψ x) ⬝ᵥ ψ x = 1) ∧
    r = WildeQIT.AFW.qMutualInfo (WildeQIT.AFW.cqState (1 : Matrix (Fin k) (Fin k) ℂ) p
      (fun x => Φ (Matrix.vecMulVec (ψ x) (star (ψ x)))))}

end WildeQIT.HSW
