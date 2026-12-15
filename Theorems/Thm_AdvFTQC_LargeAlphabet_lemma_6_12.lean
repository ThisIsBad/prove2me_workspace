import Mathlib
import Definitions.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.12** ([Bat68]; arXiv:2608.16857v2, p. 69). There is an absolute constant `C` such that
for every `s ∈ ℕ`, `S = [2]^s` and every permutation `π : S → S`, there is a circuit `Q` acting on
qudits labelled by `S` (of any prime power dimension `q`) using time `T ≤ C s²` and gate set
`{Swap}` that implements `π`: `Q(|x⟩⟨x'|) = |π(x)⟩⟨π(x')|`, where `π(x)` carries the value `x_v` of
qudit `v` to qudit `π(v)`. Furthermore, for every time step `t` there is `i(t) ∈ [s]` such that every
`Swap` gate of `Q_t` acts on a pair of qudits whose labels differ only in coordinate `i(t)`.
The circuit is given by its time steps, each a list of pairwise disjoint pairs of distinct qudits. -/
theorem lemma_6_12 : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : ℕ)
      (π : Equiv.Perm (Fin s → Fin 2)),
      ∃ (T : ℕ) (layers : Fin T → List ((Fin s → Fin 2) × (Fin s → Fin 2))),
        (T : ℝ) ≤ C * (s : ℝ) ^ 2 ∧
        (∀ t, (∀ p ∈ layers t, p.1 ≠ p.2) ∧
          (layers t).Pairwise fun p p' => p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧
        (∀ t, ∃ i : Fin s, ∀ p ∈ layers t, ∀ i' : Fin s, i' ≠ i → p.1 i' = p.2 i') ∧
        (swapCircuitSup layers : SupOp F (Fin s → Fin 2) (Fin s → Fin 2)) = relabelSup π := by sorry

end AdvFTQC.LargeAlphabet

