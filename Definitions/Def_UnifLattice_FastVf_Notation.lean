import Mathlib

open Matrix
open scoped Kronecker

/-!
# Notation of §2, §2.1 and §3.1: bit strings of indices, vector Kronecker products, the entry
norm and the compactification matrix `J_L` (Lemma 2.1)

Wee, Wichs, Wu, *SNARGs and ABE for Uniform Computations via Lattice Encodings*, STOC 2027
submission (manuscript sha256 fd77662e…), p. 16 (§2, §2.1), p. 17 (Lemma 2.1), p. 21 and p. 23
(§3.1 "Notation", the bit string associated with `(i, j, k)`).

Conventions. An index `i ∈ [L]` (`L = 2^ℓ`) of the paper is represented by the 0-based
`i - 1 : Fin (2 ^ ℓ)`. The paper's bit positions `1, …, ℓ` and `1, …, 3ℓ` are `0, …, ℓ - 1` and
`0, …, 3ℓ - 1`. A bit is an element of `Fin 2 = {0, 1}`.
-/

namespace UnifLattice.FastVf

/-- The bit string `(i₁, …, i_ℓ) ∈ {0,1}^ℓ` associated with an index (§3.1, p. 21): the binary
representation of `i - 1`, most significant bit first. Here `i` is the 0-based index `i - 1`, and
`assocBit ℓ i t` is the paper's `i_{t+1}`, i.e. the bit of weight `2^(ℓ - 1 - t)` of `i - 1`. -/
def assocBit (ℓ : ℕ) (i : Fin (2 ^ ℓ)) (t : Fin ℓ) : Fin 2 :=
  ⟨(i.val / 2 ^ (ℓ - 1 - t.val)) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The bit string `z = (i₁, …, i_ℓ, j₁, …, j_ℓ, k₁, …, k_ℓ) ∈ {0,1}^{3ℓ}` associated with
`(i, j, k) ∈ [L]³` (p. 23). Position `p` (0-based) is the paper's `z_{p+1}`. -/
def assocString (ℓ : ℕ) (i j k : Fin (2 ^ ℓ)) (p : Fin (3 * ℓ)) : Fin 2 :=
  if h₁ : p.val < ℓ then assocBit ℓ i ⟨p.val, h₁⟩
  else if h₂ : p.val < 2 * ℓ then assocBit ℓ j ⟨p.val - ℓ, by omega⟩
  else assocBit ℓ k ⟨p.val - 2 * ℓ, by omega⟩

/-- Split of a 0-based index of `[2L]` into its most significant bit and the remaining index of
`[L]`: `i ↦ (i / L, i mod L)` with `L = 2^ℓ`. The vector `x ∈ {0,1}^{2L}` parsed as
`(x₀; x₁)` (top half `x₀`) has `x₀ = x ∘ (splitMSB ℓ).symm (0, ·)`, and the column blocks of a
matrix `[A₀ | A₁]` with `L` blocks each are indexed the same way. -/
def splitMSB (ℓ : ℕ) : Fin (2 ^ (ℓ + 1)) ≃ Fin 2 × Fin (2 ^ ℓ) :=
  (finProdFinEquiv.trans (finCongr (by ring))).symm

/-- Kronecker product `u ⊗ v` of two column vectors (§2.1), indexed by pairs: `(u ⊗ v)_(a,b) =
u_a v_b`. With the lexicographic order on pairs this is the usual Kronecker product. -/
def kron {ι κ : Type} (u : ι → ℤ) (v : κ → ℤ) : ι × κ → ℤ :=
  fun p => u p.1 * v p.2

/-- The norm `∥A∥ = max_i ∥a_i∥` of an integer matrix (§2.1, p. 16): the maximum over the columns
`a_i` of their `ℓ∞` norm, i.e. the largest absolute value of an entry. It is `0` for a matrix with
no entries. -/
def entryNorm {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℤ) : ℕ :=
  Finset.univ.sup fun p : ι × κ => (A p.1 p.2).natAbs

/-- The compactification matrix `J_L = I_L ⊗ vec(I_m) ∈ {0,1}^{Lm² × L}` of Lemma 2.1 (p. 17), for
`L` the cardinality of the index type `ι`. `Matrix.vec` stacks columns, so `vec(I_m)` is indexed by
(column, row) pairs; the column vector `vec(I_m)` has the single column `Unit`. -/
def J (ι : Type) [DecidableEq ι] (m : ℕ) : Matrix (ι × (Fin m × Fin m)) (ι × Unit) ℤ :=
  (1 : Matrix ι ι ℤ) ⊗ₖ replicateCol Unit (vec (1 : Matrix (Fin m) (Fin m) ℤ))

end UnifLattice.FastVf
