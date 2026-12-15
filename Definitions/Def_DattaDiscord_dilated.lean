import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Ensemble

open scoped ComplexConjugate

namespace DattaDiscord

/-- **The dilated state** `ρ′_ABC` of Eq. (3), Datta, *A Condition for the Nullity of Quantum Discord*, arXiv:1003.5256v2, p.1: for an orthonormal basis `{e_j}` of
`B`, a system `C` (a copy of `B` with standard basis `{f_j}`) interacts with `B` so that
`U|e_j⟩ ⊗ |0⟩ = |e_j⟩ ⊗ |f_j⟩`, leaving
`ρ′_ABC = ∑_{j,k} ⟨e_j|ρ_AB|e_k⟩ ⊗ |e_j⟩⟨e_k| ⊗ |f_j⟩⟨f_k|`,
where `⟨e_j|ρ_AB|e_k⟩` is the operator on `A` with entries
`∑_{b,b'} conj(e_j(b)) ρ_AB((a,b),(a',b')) e_k(b')`.

**Formalization Note** `C` is indexed by `B` (so `f_j` is the standard basis vector of index `j`,
and `|f_j⟩⟨f_k|` is `Matrix.single j k 1`); `A ⊗ B ⊗ C` is indexed by `(A × B) × B`, so that
`ρ′_AB` is `QAlgorithms.traceRight ρ′_ABC`. -/
noncomputable def dilated {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((A × B) × B) ((A × B) × B) ℂ :=
  ∑ j, ∑ k, Matrix.kronecker
    (Matrix.kronecker
      (Matrix.of fun a a' => ∑ b, ∑ b', conj (e j b) * ρ (a, b) (a', b') * e k b')
      (Matrix.of fun b b' => e j b * conj (e k b')))
    (Matrix.single j k (1 : ℂ))

end DattaDiscord
