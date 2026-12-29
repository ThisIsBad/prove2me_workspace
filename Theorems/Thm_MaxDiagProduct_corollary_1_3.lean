import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Definitions.Def_MaxDiagProduct_DirectSums
import Definitions.Def_MaxDiagProduct_HasForm

namespace MaxDiagProduct

/-- **Corollary 1.3** (divisible case). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Corollary 1.3, (1.9), p. 3 (PDF p. 3).

If `n = q k` with `q, k ≥ 1` and `A` is a row-stochastic or column-stochastic `n × n` matrix with
`rank A ≤ k`, then for every `σ ∈ S_n`, `d_σ(A) ≤ q^{-n}`, with equality iff
`A = Pᵀ (J_q^{⊕k}) P Π_σ` for a permutation matrix `P`.

**Formalization Note.** `J_q^{⊕k}` is `avgDirectSum (fun _ : Fin k => q)`, `k` consecutive blocks
`J_q`; `castSize` only identifies its size `∑_{i<k} q` with `n`. Stochastic includes entrywise
nonnegativity. -/
theorem corollary_1_3 {n q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hn : n = q * k)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n))
    (hrank : A.rank ≤ k) (σ : Equiv.Perm (Fin n)) :
    diagProd A σ ≤ ((q : ℝ) ^ n)⁻¹ ∧
      (diagProd A σ = ((q : ℝ) ^ n)⁻¹ ↔
        HasForm (castSize (show ∑ _i : Fin k, q = n by simp [hn, Nat.mul_comm])
          (avgDirectSum (fun _ : Fin k => q))) σ A) := by sorry

end MaxDiagProduct

