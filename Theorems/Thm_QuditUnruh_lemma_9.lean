import Mathlib
import Definitions.Def_QuditUnruh_Channel
import Definitions.Def_QuditUnruh_UnruhCloner
import Definitions.Def_QuditUnruh_Lemma9Kraus

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Lemma 9, p. 9:
"The following operators form a set of rank-one Kraus operators for the first block of the
complementary channel of the 1 → 2 universal qudit cloner `S_2^{(d)}`, in d-dimensions,
`(1/√(d+1))|1⟩⟨1|, …, (1/√(d+1))|d⟩⟨d|, (1/√(4^{d−1}(d+1))) |ψ(n⃗)⟩⟨ψ(n⃗)|σ_z(n⃗)`, where
`|ψ(n⃗)⟩ = ∑_{j=1}^d i^{n_j}|j⟩`, `σ_z(n⃗) = ∑_{j=1}^d (−1)^{n_j}|j⟩⟨j|`, `n⃗ = (n_1, …, n_d)`,
`n_1 = 0`, `n_{j≥2} ∈ {0, 1, 2, 3}`."

Appendix A (p. 21): "What remains to be shown is `S_2^{(d)}(ρ) = ∑_i E_i ρ E_i†` (98),
`I = ∑_i E_i† E_i` (99)."

Formalization: `S_2^{(d)}` is the complement `ρ ↦ Tr_B(V_2 ρ V_2†)` of the 1 → 2 cloner of
Definition 2; its environment is spanned by the one-photon states `|e_j⟩` (`e_j ∈ N(1)`), which
are identified with `|j⟩`. Reading: the "first block" is the whole complement of the
1 → 2 cloner (its environment is the single one-photon block). The appendix's "n_1 is fixed to be
equal to 1" (p. 22) differs from the statement's `n_1 = 0` only by a global phase of `|ψ(n⃗)⟩`,
which cancels in `|ψ⟩⟨ψ|`; the statement's `n_1 = 0` is used.
-/

namespace QuditUnruh

/-- **Lemma 9.** For `d ≥ 2`, the `d + 4^{d−1}` operators of Lemma 9 are rank one, form a Kraus
representation of the complementary channel `S_2^{(d)}` of the `1 → 2` universal qudit cloner
(environment basis `|e_j⟩ ↔ |j⟩`) on every input operator, and satisfy `∑_i E_i† E_i = I`. -/
theorem lemma_9 (d : ℕ) (hd : 2 ≤ d) :
    (∀ i, (lemma9Kraus d i).rank = 1) ∧
    (∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (e e' : Occ d (2 - 1)) (p q : Fin d),
        (e : Fin d → ℕ) = Pi.single p 1 → (e' : Fin d → ℕ) = Pi.single q 1 →
          chanE (clonerV d 2) ρ e e' =
            (∑ i, lemma9Kraus d i * ρ * (lemma9Kraus d i).conjTranspose) p q) ∧
    ∑ i, (lemma9Kraus d i).conjTranspose * lemma9Kraus d i = 1 := by sorry

end QuditUnruh

