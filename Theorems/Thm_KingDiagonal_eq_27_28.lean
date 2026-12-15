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

/-- King, arXiv:quant-ph/0412046v1, eqs. (27)–(28), p.7: for a diagonal map `Φ`, a CP map `Ψ`, a
state `ρ` on `C^{kn}` and `p ≥ 1`, with `V` (23) and `K = Φ(A) ⊗ I′` (24) built from `ρ` as in
Sec. 3,
`Tr (V*V)^p K^p ≤ Σ_{i=1}^n (ν_p(Ψ))^p ((Φ(A))^p)_{ii}` (27) `= (ν_p(Ψ))^p Tr (Φ(A))^p` (28).

**Formalization Note.** `ν_p` is `nu (ENNReal.ofReal p)`; `(ν_p(Ψ))^p` is a real power of a nonnegative
real. Traces and diagonal entries are compared through their real parts. `Ψ : M_k → M_m` is in finite
Kraus form with output dimension `m` arbitrary; states with some `α_i = 0` are included. -/
theorem eq_27_28 {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) (p : ℝ) (hp : 1 ≤ p) :
    let V : Matrix (n × m) (n × (n × m)) ℂ :=
      blockDiag (sqrtBlockRow (superopTensor (id : Superop n n) Ψ (tau ρ)))
    let K : Matrix (n × (n × m)) (n × (n × m)) ℂ :=
      Φ (weightMatrix ρ) ⊗ₖ (1 : Matrix (n × m) (n × m) ℂ)
    (cfc (fun x : ℝ => x ^ p) (Vᴴ * V) * cfc (fun x : ℝ => x ^ p) K).trace.re ≤
        ∑ i, nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).re ∧
      ∑ i, nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ)) i i).re =
        nu (ENNReal.ofReal p) Ψ ^ p *
          (cfc (fun x : ℝ => x ^ p) (Φ (weightMatrix ρ))).trace.re := by sorry

end KingDiagonal

