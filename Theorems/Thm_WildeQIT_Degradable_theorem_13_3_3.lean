import Definitions.Def_WildeQIT_Degradable_cqState
import Definitions.Def_DattaDiscord_mutualInfo
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_QChannel

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 13.3.3, p. 405.
-/

namespace WildeQIT.Degradable

/-- **Theorem 13.3.3** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 405, eqs. (13.109)–(13.112)). The Holevo information `I(X; B)`
is concave in the input distribution when the signal states are fixed:
`λ I(X; B)_σ + (1 − λ) I(X; B)_τ ≤ I(X; B)_ω`, where
`σ_{XB} ≡ ∑ₓ p_X(x)|x⟩⟨x|_X ⊗ N(ρˣ)`, `τ_{XB} ≡ ∑ₓ q_X(x)|x⟩⟨x|_X ⊗ N(ρˣ)`,
`ω_{XB} ≡ ∑ₓ [λ p_X(x) + (1 − λ) q_X(x)]|x⟩⟨x|_X ⊗ N(ρˣ)`, and `0 ≤ λ ≤ 1`.

**Formalization Note.** `X` is any finite alphabet, `p`, `q` are probability distributions on it,
the signal states `ρˣ` are density operators, and `lam` is the book's `λ`. -/
theorem theorem_13_3_3 {X a b : Type} [Fintype X] [DecidableEq X] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (N : QChannel a b) (ρ : X → Matrix a a ℂ)
    (hρ : ∀ x, IsDensityOperator (ρ x)) (p q : FinDist X) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    lam * DattaDiscord.mutualInfo (cqState p.prob fun x => N.apply (ρ x)) +
        (1 - lam) * DattaDiscord.mutualInfo (cqState q.prob fun x => N.apply (ρ x)) ≤
      DattaDiscord.mutualInfo (cqState (fun x => lam * p.prob x + (1 - lam) * q.prob x)
        fun x => N.apply (ρ x)) := by sorry

end WildeQIT.Degradable

