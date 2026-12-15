import Mathlib
import Definitions.Def_QAlgorithms_Defs_TensorPermutationRepresentations

namespace PTCommutant.OperatorBasis
open QAlgorithms.Schur

/-- Computational basis labels of `(ℂ^d)^{⊗k}`: a string `x : Fin k → Fin d`.
System number `s + 1` of the paper is the index `s : Fin k` (0-based). -/
abbrev Site (d k : ℕ) := Fin k → Fin d

/-- Operators on `(ℂ^d)^{⊗k}` as matrices in the computational basis. -/
abbrev Op (d k : ℕ) := Matrix (Site d k) (Site d k) ℂ

/-- `′`: partial transposition on the last system only (§III.B, p. 4).
On matrix units, `|x⟩⟨y| ↦ |x[last ↦ y_last]⟩⟨y[last ↦ x_last]|`; entrywise
`X′ x y = X (x with last entry y_last) (y with last entry x_last)`. -/
def ptLast {d k : ℕ} (X : Op d (k + 1)) : Op d (k + 1) :=
  Matrix.of fun x y =>
    X (Function.update x (Fin.last k) (y (Fin.last k)))
      (Function.update y (Fin.last k) (x (Fin.last k)))

/-- The embedding `S(k) ↪ S(k + j)`: a permutation of the first `k` systems, fixing the
trailing `j` systems. It is a group homomorphism. -/
def liftPerm (k j : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + j)) :=
  Equiv.Perm.extendDomainHom (Fin.castLEquiv (Nat.le_add_right k j))

/-- The transposition `(n n−1)` of the last two systems of `n = m + 2` systems
(Lean indices `m` and `m + 1`). -/
def swapLast (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap ⟨m, by omega⟩ (Fin.last (m + 1))

/-- The map `f_ab : S(n−2) → S(n)`, `f_ab(σ) = π_b ∘ σ ∘ (n n−1) ∘ π_a⁻¹` (eq. (7)), with
`n = m + 2`, `π_k ∈ S(n−1)` and `σ ∈ S(n−2)` embedded into `S(n)` by `liftPerm`.
The labels `a b : Fin (m+1)` are the paper's `1, …, n−1` shifted to `0, …, m`. -/
def fPerm {m : ℕ} (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) :=
  liftPerm (m + 1) 1 (π b) * liftPerm m 2 σ * swapLast m * (liftPerm (m + 1) 1 (π a))⁻¹

/-- A family of irreducible matrix representations `φ^α` of `S(n−2) = S(m)` with real
orthogonal matrices (p. 7: "symmetric and real matrices"), irreducible over `ℂ` and pairwise
inequivalent over `ℂ` (Notation 32, p. 24). `dim α` is the paper's `d_α`. -/
structure IrrepFamily (m : ℕ) where
  /-- the labels `α` of the irreps -/
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  /-- `d_α = dim φ^α` -/
  dim : ι → ℕ
  /-- the matrix representation `σ ↦ φ^α(σ)` -/
  rep : (α : ι) → Equiv.Perm (Fin m) →* Matrix (Fin (dim α)) (Fin (dim α)) ℝ
  /-- real orthogonal matrices -/
  orth : ∀ α σ, rep α σ ∈ Matrix.orthogonalGroup (Fin (dim α)) ℝ
  dim_pos : ∀ α, 0 < dim α
  /-- irreducible over `ℂ`: the only invariant subspaces of `ℂ^{d_α}` are `0` and everything -/
  irred : ∀ α (W : Submodule ℂ (Fin (dim α) → ℂ)),
    (∀ σ, ∀ w ∈ W, ((rep α σ).map Complex.ofReal).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤
  /-- pairwise inequivalent: every intertwiner between distinct labels vanishes -/
  inequiv : ∀ α β, α ≠ β → ∀ T : Matrix (Fin (dim β)) (Fin (dim α)) ℂ,
    (∀ σ, T * (rep α σ).map Complex.ofReal = (rep β σ).map Complex.ofReal * T) → T = 0

attribute [instance] IrrepFamily.instFintype IrrepFamily.instDecEq

/-- A Schur basis `|φ_i(α,r)⟩` of `(ℂ^d)^{⊗(n−2)} = (ℂ^d)^{⊗m}` adapted to the family `F`
(eqs. (3)–(5), footnote 4): orthonormal, complete, and transforming by
`V(σ)|φ_j(α,r)⟩ = Σ_i φ^α_{ij}(σ) |φ_i(α,r)⟩`. `R α` indexes the multiplicity `r` of `α`
(possibly empty). -/
structure SchurBasis {m : ℕ} (F : IrrepFamily m) (d : ℕ) where
  /-- the multiplicity labels `r` of each irrep -/
  R : F.ι → Type
  [instFintype : ∀ α, Fintype (R α)]
  [instDecEq : ∀ α, DecidableEq (R α)]
  /-- the basis vector `|φ_i(α,r)⟩` -/
  vec : (α : F.ι) → R α → Fin (F.dim α) → (Site d m → ℂ)
  orth_same : ∀ α r i s j,
    star (vec α r i) ⬝ᵥ vec α s j = if r = s ∧ i = j then 1 else 0
  orth_diff : ∀ α β, α ≠ β → ∀ r i s j, star (vec α r i) ⬝ᵥ vec β s j = 0
  complete : Submodule.span ℂ
    (Set.range fun t : (Σ α, R α × Fin (F.dim α)) => vec t.1 t.2.1 t.2.2) = ⊤
  equivariant : ∀ α r j (σ : Equiv.Perm (Fin m)),
    (tensorPermutation d m σ).mulVec (vec α r j) =
      ∑ i, ((F.rep α σ i j : ℝ) : ℂ) • vec α r i

attribute [instance] SchurBasis.instFintype SchurBasis.instDecEq

/-- `|φ⟩|Φ+⟩`, with `|Φ+⟩ = (1/√d) Σ_l |l l⟩` on systems `n−1, n` (Remark 3, p. 5). -/
noncomputable def withPhiPlus {d m : ℕ} (φ : Site d m → ℂ) : Site d (m + 2) → ℂ :=
  fun x => φ (fun i => x (Fin.castLE (by omega) i)) *
    (if x ⟨m, by omega⟩ = x (Fin.last (m + 1)) then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0)

/-- `|ψ^k_i(α,r)⟩ = √d V(π_k)|φ_i(α,r)⟩|Φ+⟩` (Definition 4, eq. (15)). -/
noncomputable def psi {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)) (α : F.ι) (r : B.R α)
    (i : Fin (F.dim α)) : Site d (m + 2) → ℂ :=
  ((Real.sqrt d : ℝ) : ℂ) •
    (tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π k))).mulVec (withPhiPlus (B.vec α r i))

/-- `v^{ab}_{ij}(α) = Σ_r |ψ^a_i(α,r)⟩⟨ψ^b_j(α,r)|` (Definition 5, eq. (16)). -/
noncomputable def vOp {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d)
    (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) (α : F.ι)
    (i j : Fin (F.dim α)) : Op d (m + 2) :=
  ∑ r, Matrix.vecMulVec (psi B π a α r i) (star (psi B π b α r j))

/-- `E^α_{ij} = Σ_r |φ_i(α,r)⟩⟨φ_j(α,r)|` (footnote 4, p. 6). -/
noncomputable def EOp {m d : ℕ} {F : IrrepFamily m} (B : SchurBasis F d) (α : F.ι)
    (i j : Fin (F.dim α)) : Op d m :=
  ∑ r, Matrix.vecMulVec (B.vec α r i) (star (B.vec α r j))

/-- `X ⊗ 1_{n−1,n}`: an operator on the first `n−2` systems extended by the identity on the
last two. -/
def embedOp {d m : ℕ} (X : Op d m) : Op d (m + 2) :=
  Matrix.of fun x y =>
    X (fun i => x (Fin.castLE (by omega) i)) (fun i => y (Fin.castLE (by omega) i)) *
      (if x ⟨m, by omega⟩ = y ⟨m, by omega⟩ ∧ x (Fin.last (m + 1)) = y (Fin.last (m + 1))
        then 1 else 0)

/-- The represented group algebra `ℂ[S(n−2)]`: the span of permutation operators on the
first `m = n−2` systems. -/
noncomputable def groupAlg (d m : ℕ) : Submodule ℂ (Op d m) :=
  Submodule.span ℂ
    (Set.range fun σ : Equiv.Perm (Fin m) => tensorPermutation d m σ)

/-- The ideal `M` generated by the partially transposed permutations `V′(σ_ab)` with
`σ_ab(n) ≠ n` (§III.B–C, pp. 4–6). -/
noncomputable def algM (d m : ℕ) : Submodule ℂ (Op d (m + 2)) :=
  Submodule.span ℂ
    (Set.range fun τ : {τ : Equiv.Perm (Fin (m + 2)) //
        τ (Fin.last (m + 1)) ≠ Fin.last (m + 1)} =>
      ptLast (tensorPermutation d (m + 2) τ.1))

/-- The algebra `A` of partially transposed permutation operators on `n = m + 2` systems
(§I, p. 1): the span of `V′(τ)`, `τ ∈ S(n)`. -/
noncomputable def algA (d m : ℕ) : Submodule ℂ (Op d (m + 2)) :=
  Submodule.span ℂ
    (Set.range fun τ : Equiv.Perm (Fin (m + 2)) => ptLast (tensorPermutation d (m + 2) τ))

end PTCommutant.OperatorBasis
