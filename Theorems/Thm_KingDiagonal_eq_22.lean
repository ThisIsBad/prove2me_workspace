import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.Def_KingDiagonal_IsDiagonalMap
import Definitions.Def_KingDiagonal_weightMatrix
import Definitions.Def_KingDiagonal_tau
import Definitions.Def_KingDiagonal_sqrtBlockRow
import Definitions.Def_KingDiagonal_blockDiag

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open scoped Matrix Kronecker

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eqs. (19)–(24), pp.5–6: for a diagonal map `Φ`, a CP map `Ψ` and
a state `ρ` on `C^{kn}`, the output of the product map is written in the factorized form
`(Φ ⊗ Ψ)(ρ) = V K V*` (22), where `V = diag(V_1, V_2, …, V_n)` (23) is block diagonal with the block
rows `V_i` of `((I ⊗ Ψ)(τ))^{1/2}` (16) on its diagonal, and `K = Φ(A) ⊗ I′` (24), with `I′` the
identity matrix (p.6) and `A`, `τ` as in (10)–(12).

**Formalization Note.** `Φ ⊗ Ψ` is `superopTensor Φ Ψ`, `I ⊗ Ψ` is `superopTensor id Ψ`, block index
first. `Ψ : M_k → M_m` is in finite Kraus form with output dimension `m` arbitrary (the page has
`m = k`), so `V_i` is `m × nm`, `V` is `nm × n²m`, and `I′` is the `nm × nm` identity. States with some
`α_i = 0` are included (`0⁻¹ = 0` in `tau`). -/
theorem eq_22 {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) :
    let V : Matrix (n × m) (n × (n × m)) ℂ :=
      blockDiag (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)))
    let K : Matrix (n × (n × m)) (n × (n × m)) ℂ :=
      Φ (weightMatrix ρ) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)
    superopTensor Φ Ψ ρ = V * K * Vᴴ := by sorry

end KingDiagonal

