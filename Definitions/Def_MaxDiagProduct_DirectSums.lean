import Mathlib

namespace MaxDiagProduct

/-!
# Averaging blocks and direct sums

Lavi, *The Maximum Diagonal Product of a Stochastic Matrix of Bounded Rank*, hexagon:2611.00296v1, Section 1, p. 1 (PDF p. 1): the averaging block `J_t` and `J_ρ = J_{t₁} ⊕ ⋯ ⊕ J_{t_k}`.

**Formalization Note.** All matrices are indexed by `Fin` types, with blocks listed consecutively
in the order written. `castSize` only renames `Fin m` as `Fin n` when `m = n`; it does not permute
or change entries.
-/

/-- The averaging block `J_t`: the `t × t` matrix with every entry `1/t` (p. 1). -/
noncomputable def avgBlock (t : ℕ) : Matrix (Fin t) (Fin t) ℝ := Matrix.of fun _ _ => 1 / (t : ℝ)

/-- `J_ρ = J_{ρ 0} ⊕ ⋯ ⊕ J_{ρ (k-1)}` for a list `ρ` of `k` block sizes (p. 1), as a matrix of size
`∑ᵢ ρ i` with consecutive blocks. -/
noncomputable def avgDirectSum {k : ℕ} (ρ : Fin k → ℕ) :
    Matrix (Fin (∑ i, ρ i)) (Fin (∑ i, ρ i)) ℝ :=
  Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
    (Matrix.blockDiagonal' fun i => avgBlock (ρ i))

/-- The direct sum `M ⊕ N` of two square matrices, `M` first. -/
def directSum {a b : ℕ} (M : Matrix (Fin a) (Fin a) ℝ) (N : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (a + b)) (Fin (a + b)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

/-- A matrix of size `m` read as a matrix of size `n` when `m = n`; entries are unchanged. -/
def castSize {m n : ℕ} (h : m = n) (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (finCongr h) (finCongr h) M

end MaxDiagProduct
