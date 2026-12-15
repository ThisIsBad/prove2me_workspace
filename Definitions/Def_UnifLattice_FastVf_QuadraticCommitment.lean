import Mathlib
import Definitions.Def_UnifLattice_FastVf_Notation
import Definitions.Def_UnifLattice_FastVf_VectorCommitment

open Matrix
open scoped Kronecker

/-!
# Quadratic functions and wiring functions (Definition 3.6), the verification matrix
`V_f = Ver^q(pp, f)` of Construction 3.8 (Eq. (3.3) = Eq. (3.5)), and `v_g` of Eq. (3.10)

Wee, Wichs, Wu, *SNARGs and ABE for Uniform Computations via Lattice Encodings*, STOC 2027
submission (manuscript sha256 fd77662e…), p. 20 (Definition 3.6, Construction 3.8, Eq. (3.3)),
p. 21 (Eq. (3.5)), p. 25 (Eq. (3.10)).

`Ver^q(pp, f)` receives a quadratic function `f` *with* a wiring function `g`, and its output is a
function of `g` only (a quadratic `f` may have several wiring functions). It is therefore defined
as `verQ pp ℓ g`. Indices `i, j, k ∈ [L]` are 0-based (`Fin (2^ℓ)`). The rows of
`I_m ⊗ vec(A) ∈ ℤ^{m³ × m}`, hence of `V_f ∈ ℤ^{m³ × m}`, are `Fin m × (Fin m × Fin m)`
(`vec(A)` is indexed by (column, row)).
-/

namespace UnifLattice.FastVf

/-- Definition 3.6 (p. 20): `g : [L]³ → {−1, 0, 1}` is a wiring function of the quadratic function
`f = (f_1, …, f_L) : {0,1}^L → {0,1}^L` when `f_k(x) = Σ_{i,j ∈ [L]} g(i, j, k) · x_i x_j` for all
`k ∈ [L]` and `x ∈ {0,1}^L`. -/
def IsWiringFunction (L : ℕ) (f : (Fin L → Fin 2) → Fin L → Fin 2)
    (g : Fin L → Fin L → Fin L → ℤ) : Prop :=
  (∀ i j k, g i j k = -1 ∨ g i j k = 0 ∨ g i j k = 1) ∧
    ∀ (x : Fin L → Fin 2) (k : Fin L),
      ((f x k).val : ℤ) = ∑ i, ∑ j, g i j k * (x i).val * (x j).val

/-- `I_m ⊗ vec(A) ∈ ℤ^{m³ × m}` for `A ∈ ℤ^{m×m}`; rows `(a, (c, r))` with `(c, r)` the
(column, row) index of `vec(A)`. -/
def kronVecI {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m × (Fin m × Fin m)) (Fin m) ℤ :=
  ((1 : Matrix (Fin m) (Fin m) ℤ) ⊗ₖ replicateCol Unit (vec A)).submatrix
    id (fun j => (j, ()))

/-- The verification matrix of Construction 3.8 (Eq. (3.3), p. 20; Eq. (3.5), p. 21):
`V_f = Ver^q(pp, f) = Σ_{i,j,k ∈ [L]} g(i, j, k) · (I_m ⊗ vec(V_i)) V_j Ŵ_k ∈ ℤ^{m³ × m}`,
with `V^v_L = Ver^v(pp, 1^L) = [V_1 | ⋯ | V_L]` and `Ŵ_k = Com^v(pp, e_k)`, for `L = 2^ℓ` and a
wiring function `g` of `f`. The sum has `L³` terms. -/
def verQ {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (g : Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → ℤ) :
    Matrix (Fin m × (Fin m × Fin m)) (Fin m) ℤ :=
  ∑ i, ∑ j, ∑ k, g i j k • (kronVecI (blockV pp ℓ i) * blockV pp ℓ j * basisCom pp ℓ k)

/-- `ℤ^{m⁶}` as an index type: `vec(A) ⊗ vec(B) ⊗ vec(C)` for `A, B, C ∈ ℤ^{m×m}`. -/
abbrev K6 (m : ℕ) : Type := ((Fin m × Fin m) × (Fin m × Fin m)) × (Fin m × Fin m)

/-- Eq. (3.10) (p. 25): `v_g = Σ_{i,j,k ∈ [L]} g(i, j, k) · vec(V_i) ⊗ vec(V_j) ⊗ vec(Ŵ_k) ∈ ℤ^{m⁶}`. -/
def vg {m : ℕ} (pp : CommitParams m) (ℓ : ℕ) (g : Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → Fin (2 ^ ℓ) → ℤ) :
    K6 m → ℤ :=
  ∑ i, ∑ j, ∑ k, g i j k •
    kron (kron (vec (blockV pp ℓ i)) (vec (blockV pp ℓ j))) (vec (basisCom pp ℓ k))

end UnifLattice.FastVf
