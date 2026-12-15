import Mathlib
import Definitions.Def_ImprovedSteinerForest_Main_Instance

namespace ImprovedSteinerForest.Main

open scoped Classical in
/-- Lemma 5.1 (Safe deletion spaces, p. 27): `F` a feasible forest with rows `w_f`; a compatible
collection of purchases, purchase `i` with label set `K i` (pairwise disjoint), bought basis
`B i ⊆ K i`, and `L` connecting every bought pair. For each purchase choose a subspace
`W i ⊆ F₂^{K i}` on which restriction to `B i` is injective, and delete every edge of `F` whose full
row lies in one of these spaces. If `D` is the deleted set, `(F \ D) ∪ L` is feasible. -/
theorem lemma_5_1 (I : Instance) (F : Finset I.Edge) (hF : I.IsForest F) (hFfeas : I.Feasible F)
    (m : ℕ) (K B : Fin m → Finset I.Pair)
    (hK : ∀ i i', i ≠ i' → Disjoint (K i) (K i')) (hB : ∀ i, B i ⊆ K i)
    (L : Finset I.Edge) (hL : ∀ i, ∀ p ∈ B i, I.Connected L (I.s p) (I.t p))
    (W : Fin m → Submodule (ZMod 2) (I.Pair → ZMod 2))
    (hW : ∀ i, W i ≤ I.supportedOn (K i))
    (hinj : ∀ i, ∀ x ∈ W i, (∀ p ∈ B i, x p = 0) → x = 0) :
    I.Feasible ((F \ F.filter (fun f => ∃ i, I.row F f ∈ W i)) ∪ L) := by sorry

end ImprovedSteinerForest.Main

