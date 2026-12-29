import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Definitions.Def_MaxDiagProduct_DirectSums
import Definitions.Def_MaxDiagProduct_HasForm

namespace MaxDiagProduct

/-- **Corollary 1.2** (singular matrices). Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Corollary 1.2, (1.8), p. 2 (PDF p. 2).

If `n ≥ 2` and `A` is a singular row-stochastic or column-stochastic `n × n` matrix, then for every
`σ ∈ S_n`, `d_σ(A) ≤ 1/4`, with equality iff `A = Pᵀ (J₂ ⊕ I_{n-2}) P Π_σ` for a permutation matrix
`P`.

**Formalization Note.** Singular means `det A = 0`. Stochastic includes entrywise nonnegativity.
For `n = 2` the identity block has size `0`, i.e. it is omitted, as on the page. `castSize` only
identifies the sizes `2 + (n - 2)` and `n`. -/
theorem corollary_1_2 {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n))
    (hsing : A.det = 0) (σ : Equiv.Perm (Fin n)) :
    diagProd A σ ≤ 1 / 4 ∧
      (diagProd A σ = 1 / 4 ↔
        HasForm (castSize (show 2 + (n - 2) = n by omega)
          (directSum (avgBlock 2) (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ))) σ A) := by sorry

end MaxDiagProduct

