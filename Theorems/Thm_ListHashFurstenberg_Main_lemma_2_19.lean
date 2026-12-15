import Mathlib
import Definitions.Def_ListHashFurstenberg_Main_SurjLaw

namespace ListHashFurstenberg.Main

open Classical in
/-- Lemma 2.19, p.19 of Kumar–Mon, STOC 2027 submission #1578 (dimension reduction). Let `V` be
a vector space over the finite field `F` (`q = |F|`) and let `f : V → F^{2t}` be a uniformly
random surjective linear map. For every set `B ⊆ V` of size at most `q^t`,
`Pr_f[|f(B)| = |B|] ≥ 1/2`. -/
theorem lemma_2_19 {F : Type*} [Field F] [Fintype F] (V : Type*) [AddCommGroup V] [Module F V]
    (t : ℕ) (hsurj : ∃ f : V →ₗ[F] (Fin (2 * t) → F), Function.Surjective f)
    (B : Finset V) (hB : B.card ≤ Fintype.card F ^ t) :
    1 / 2 ≤ probSurj F V (2 * t) (fun f => (B.image f).card = B.card) := by sorry

end ListHashFurstenberg.Main

