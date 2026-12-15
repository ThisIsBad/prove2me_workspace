import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.Def_KingDiagonal_tau
import Definitions.Def_KingDiagonal_sqrtBlockRow

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open QAlgorithms.Papers.Independent.Information100.P50 (schattenNorm)
open scoped Matrix

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eqs. (16)–(18), p.5: for a CP map `Ψ` and a state `ρ` on
`C^{kn}`, with `τ` as in (11) and `V_1, …, V_n` the block rows of `((I ⊗ Ψ)(τ))^{1/2}` (16), the
diagonal blocks of `(I ⊗ Ψ)(τ) = (V_i V_j*)_{ij}` (17) are `Ψ((τ)_{ii}) = V_i V_i*`, and for every
`p ≥ 1`, `‖V_i V_i*‖_p ≤ ν_p(Ψ)` (18).

**Formalization Note.** `(τ)_{ii}` is `fun a b => tau ρ (i, a) (i, b)`; `‖·‖_p` is `schattenNorm` at
`ENNReal.ofReal p`, and `ν_p` is `nu` (supremum over density matrices). `Ψ : M_k → M_m` is in
finite Kraus form with output dimension `m` arbitrary. Both clauses are asserted for every `i`,
including `α_i = 0` (then `(τ)_{ii} = 0` under `0⁻¹ = 0`). -/
theorem eq_18 {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) (i : n) (p : ℝ) (hp : 1 ≤ p) :
    sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i *
          (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i)ᴴ =
        Ψ (Matrix.of fun a b => tau ρ (i, a) (i, b)) ∧
      schattenNorm (ENNReal.ofReal p)
          (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i *
            (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)) i)ᴴ) ≤
        nu (ENNReal.ofReal p) Ψ := by sorry

end KingDiagonal

