import Mathlib
import Definitions.Def_KingDiagonal_blockDiag

open scoped Matrix Kronecker ComplexOrder

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eqs. (25)–(26), p.6: let `V = diag(V_1, …, V_n)` be block
diagonal (23) and `K = G ⊗ I′` with `G` positive semidefinite (the paper's `G = Φ(A)`, (24)). Then
for `p ≥ 1`:
1. `(V*V)^p` is block diagonal, `(V*V)^p = diag((V_1*V_1)^p, …, (V_n*V_n)^p)` (25);
2. `K^p = G^p ⊗ I′`;
3. `Tr (V*V)^p K^p = Σ_{i=1}^n Tr (V_i*V_i)^p (G^p)_{ii}` (26).

**Formalization Note.** Stated for arbitrary blocks `V_i : r × s` (the paper's `V_i : k × kn`) and
any positive semidefinite `G`, with `I′` the `s × s` identity. Real powers are
`cfc (fun x : ℝ => x ^ p)`, applied only to positive semidefinite matrices. -/
theorem eq_25_26 {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (V : n → Matrix r s ℂ) (G : Matrix n n ℂ) (hG : G.PosSemidef)
    (p : ℝ) (hp : 1 ≤ p) :
    cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) =
        blockDiag (fun i => cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)) ∧
      cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ)) =
        cfc (fun x : ℝ => x ^ p) G ⊗ₖ (1 : Matrix s s ℂ) ∧
      (cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) *
          cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ))).trace =
        ∑ i, (cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)).trace * cfc (fun x : ℝ => x ^ p) G i i := by sorry

end KingDiagonal

