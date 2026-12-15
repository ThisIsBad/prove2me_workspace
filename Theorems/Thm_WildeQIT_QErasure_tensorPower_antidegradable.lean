import Definitions.Def_WildeQIT_QErasure_IsAntidegradable
import Definitions.Def_WildeQIT_Degradable_tensorPower

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, proof of Proposition 24.7.1,
p. 677 ("the fact that `N^{⊗n}` is antidegradable if `N` is").
-/

namespace WildeQIT.QErasure

/-- **Proof of Proposition 24.7.1, p. 677** (Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8): "the fact that `N^{⊗n}` is antidegradable if `N` is". For every quantum channel
`N` and every `n`, if `N` is antidegradable (Definition 13.5.3) then so is `N^{⊗n}`.

**Formalization Note.** `N^{⊗n}` is `tensorPower N n`, on the systems `Fin n → a` and `Fin n → b`,
with Kraus operators `K_{i₁} ⊗ ⋯ ⊗ K_{iₙ}`; its complementary channel is that of its own canonical
isometric extension (environment `Fin n → N.ι`). At `n = 0` the channel is the identity on a
one-dimensional system. -/
theorem tensorPower_antidegradable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (N : QChannel a b) (hN : IsAntidegradable N) (n : ℕ) :
    IsAntidegradable (WildeQIT.Degradable.tensorPower N n) := by sorry

end WildeQIT.QErasure

