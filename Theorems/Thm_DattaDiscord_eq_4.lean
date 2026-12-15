import Definitions.Def_DattaDiscord_dilated
import Definitions.Def_DattaDiscord_condState

open QAlgorithms (IsDensityMatrix vnEntropy traceLeft traceRight pureDensity)

namespace DattaDiscord

/-- **Eqs. (3), (4a)–(4c)**, Datta, *A Condition for the Nullity of Quantum Discord*, arXiv:1003.5256v2, pp.1–2: for a density matrix `ρ_AB` and an orthonormal basis
`{e_j}` of `B`, the dilated state `ρ′_ABC` of Eq. (3) is a density matrix, and its marginals are
* (4a) `ρ′_AB = ∑_j p_j ρ_{A|j} ⊗ |e_j⟩⟨e_j|`, which also equals `∑_j P_j ρ_AB P_j` with
  `P_j = I_A ⊗ |e_j⟩⟨e_j|`;
* (4b) `ρ′_BC = ∑_{j,k} |e_j⟩⟨e_j|ρ_B|e_k⟩⟨e_k| ⊗ |f_j⟩⟨f_k|`;
* (4c) `ρ′_B = ∑_j p_j |e_j⟩⟨e_j|`,
where `p_j` and `ρ_{A|j}` are those of Eq. (1) for `Π_j = |e_j⟩⟨e_j|`.

**Formalization Note** `A ⊗ B` is indexed by `A × B` with `A` the first factor; `ρ_B = traceLeft ρ`
and `ρ_A = traceRight ρ` (the published partial traces); a projector `P` on `B` acts as
`I_A ⊗ P = Matrix.kronecker 1 P`; entropies are the published `vnEntropy`, in bits. `ρ′_AB = traceRight ρ′_ABC` (trace out `C`); `ρ′_BC` is `traceLeft` of `ρ′_ABC` re-indexed
from `(A × B) × C` to `A × (B × C)`; `ρ′_B = traceRight ρ′_BC`; `|f_j⟩⟨f_k| = Matrix.single j k 1`.
The equality with `∑_j P_j ρ_AB P_j` is an extra conjunct (true, and not printed). -/
theorem eq_4 {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ)
    (e : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)) :
    IsDensityMatrix (dilated e ρ) ∧
    traceRight (dilated e ρ) = ∑ j, Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) * ρ *
      Matrix.kronecker (1 : Matrix A A ℂ) (pureDensity (e j)) ∧
    traceRight (dilated e ρ) = ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) •
      Matrix.kronecker (condState ρ (pureDensity (e j))) (pureDensity (e j)) ∧
    traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ)) =
      ∑ j, ∑ k, Matrix.kronecker (pureDensity (e j) * traceLeft ρ * pureDensity (e k))
        (Matrix.single j k (1 : ℂ)) ∧
    traceRight (traceLeft (Matrix.reindex (Equiv.prodAssoc A B B) (Equiv.prodAssoc A B B) (dilated e ρ))) =
      ∑ j, (outcomeProb ρ (pureDensity (e j)) : ℂ) • pureDensity (e j) := by sorry

end DattaDiscord

