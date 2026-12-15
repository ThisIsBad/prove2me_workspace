import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Channel

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, arXiv:quant-ph/0201149v3, eq. (19), p.4 (and eq. (8), p.2): the flagged state
`σ_ABC = Σ_j q_j Ψ(|a_j⟩⟨a_j|) ⊗ |b_j⟩⟨b_j| ⊗ |j⟩⟨j|`
built from the data `q_j, |a_j⟩, |b_j⟩` of a decomposition (18), with `|j⟩` an orthonormal flag
basis of a classical register `C`.

**Formalization Note.** The register order is `((A' × B') × Fin m)`: the output of `Ψ` (the
paper's system A), then the output of `Φ` (system B), then the flag register C, built as the
Kronecker product `(Ψ(|a_j⟩⟨a_j|) ⊗ₖ |b_j⟩⟨b_j|) ⊗ₖ |j⟩⟨j|`. Hence `σ_AB = traceRight σ`,
`σ_B = traceLeft (traceRight σ)`, and `σ_BC` is `traceLeft` of `σ` reindexed along
`Equiv.prodAssoc A' B' (Fin m)`. `|a⟩⟨a|` is `QAlgorithms.pureDensity a`; `|j⟩⟨j|` is
`Matrix.single j j 1`. No condition on `q`, `a`, `b` is built in. -/
noncomputable def sigmaABC {A A' B' : Type*} {m : ℕ} (Ψ : Superop A A') (q : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℂ A) (b : Fin m → EuclideanSpace ℂ B') :
    Matrix ((A' × B') × Fin m) ((A' × B') × Fin m) ℂ :=
  ∑ j, (q j : ℂ) • ((Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) ⊗ₖ Matrix.single j j (1 : ℂ))

end ShorEBAdditivity
