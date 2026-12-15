import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.Def_KingDiagonal_IsDiagonalMap
import Definitions.Def_KingDiagonal_weightMatrix
import Definitions.Def_KingDiagonal_tau

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open scoped Matrix Kronecker

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eq. (15), p.5: for a diagonal map `Φ` (Definition 3), a CP map
`Ψ` and a state `ρ` on `C^{kn}`, with `A` and `τ` as in (10)–(12),
`(Φ ⊗ Ψ)(ρ) = (Φ(A) ⊗ J) ∗ ((I ⊗ Ψ)(τ))`.

**Formalization Note.** `Φ ⊗ Ψ` is `superopTensor Φ Ψ` and `I ⊗ Ψ` is `superopTensor id Ψ`
(block index first). `Ψ : M_k → M_m` is in finite Kraus form, with output dimension `m` possibly
different from `k`, so the all-ones matrix is `J_m` (the page's `J_k` with `m = k`). States with
some `α_i = 0` are included (`0⁻¹ = 0` in `tau`). -/
theorem eq_15 {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) :
    superopTensor Φ Ψ ρ =
      (Φ (weightMatrix ρ) ⊗ₖ (Matrix.of fun _ _ => (1 : ℂ) : Matrix m m ℂ)) ⊙
        superopTensor (id : Superop n n) Ψ (tau ρ) := by sorry

end KingDiagonal

