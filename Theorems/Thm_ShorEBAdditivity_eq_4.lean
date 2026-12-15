import Mathlib
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_ShorEBAdditivity_tensorChannel
import Definitions.Def_ShorEBAdditivity_holevoCapacity

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (4), p.1: "χ* satisfies the superadditivity condition
χ*(Ψ ⊗ Φ) ≥ χ*(Ψ) + χ*(Φ)", for arbitrary quantum channels `Ψ` and `Φ` ("As the opposite
inequality is easy", p.5).

**Formalization Note.** Channels are `QAlgorithms.IsChannel` (finite normalized Kraus family,
equivalent to CPTP in finite dimension). `χ*` is `holevoCapacity`, the `EReal` supremum of the
Holevo quantity over all finite ensembles of density matrices; entropy in bits. No entanglement
breaking hypothesis. With an empty input type both `χ*(Ψ)` (or `χ*(Φ)`) and `χ*(Ψ ⊗ Φ)` are `⊥`,
and `⊥ + x = ⊥`. -/
theorem eq_4 {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) :
    holevoCapacity Ψ + holevoCapacity Φ ≤ holevoCapacity (tensorChannel Ψ Φ) := by sorry

end ShorEBAdditivity

