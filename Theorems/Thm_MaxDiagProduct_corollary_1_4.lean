import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Definitions.Def_MaxDiagProduct_DirectSums
import Definitions.Def_MaxDiagProduct_HasForm

namespace MaxDiagProduct

/-- **Corollary 1.4** (upper-half ranks). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Corollary 1.4, (1.10), p. 3 (PDF p. 3).

If `n/2 < k ≤ n - 2` and `A` is a row-stochastic or column-stochastic `n × n` matrix with
`rank A ≤ k`, then for every `σ ∈ S_n`, `d_σ(A) ≤ 4^{-(n-k)}`, with equality iff
`A = Pᵀ (J₂^{⊕(n-k)} ⊕ I_{2k-n}) P Π_σ` for a permutation matrix `P`.

**Formalization Note.** The range is written `n < 2 k` and `k + 2 ≤ n`, so the natural-number
differences `n - k` and `2 k - n` are not truncated. `castSize` only identifies the size
`2 (n - k) + (2 k - n)` with `n`. Stochastic includes entrywise nonnegativity. -/
theorem corollary_1_4 {n k : ℕ} (hlow : n < 2 * k) (hup : k + 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n))
    (hrank : A.rank ≤ k) (σ : Equiv.Perm (Fin n)) :
    diagProd A σ ≤ ((4 : ℝ) ^ (n - k))⁻¹ ∧
      (diagProd A σ = ((4 : ℝ) ^ (n - k))⁻¹ ↔
        HasForm (castSize
          (show ∑ _i : Fin (n - k), 2 + (2 * k - n) = n by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega)
          (directSum (avgDirectSum (fun _ : Fin (n - k) => 2))
            (1 : Matrix (Fin (2 * k - n)) (Fin (2 * k - n)) ℝ))) σ A) := by sorry

end MaxDiagProduct

