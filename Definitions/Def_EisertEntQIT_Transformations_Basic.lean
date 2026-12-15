import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement

/-!
# Pure states, ordered Schmidt spectra, majorization, `E_k`, pure-state decompositions,
# local distinguishability and genuinely mixed states

J. Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1, Chapter 1
(p. 13, PDF 23: locally distinguishable states) and Chapter 3 (pp. 56-59, PDF 66-69: the ordered
eigenvalue lists of `tr_A[σ]`, the majorization relation `≺` of Eqs. (3.3)-(3.4), `E_k` of
Eq. (3.8), entangled pure states, genuinely mixed states).

A bipartite system `H = H_A ⊗ H_B` is indexed by `a × b` (Alice's index first); a state vector is
an element of `EuclideanSpace ℂ (a × b)`, `|ψ⟩⟨ψ|` is the published `QAlgorithms.pureDensity ψ`,
`tr_A` is the published `QAlgorithms.traceLeft` (trace over the first factor, an operator on
`H_B`) and `tr_B` is the published `QAlgorithms.traceRight` (an operator on `H_A`).
-/

namespace EisertEntQIT.Transformations

open scoped ComplexConjugate ComplexOrder Matrix

/-- The product vector `|x⟩ ⊗ |y⟩ ∈ H_A ⊗ H_B`, `(x ⊗ y)(i, j) = x(i) y(j)`. -/
noncomputable def kronVec {a b : Type*} (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) :
    EuclideanSpace ℂ (a × b) :=
  WithLp.toLp 2 fun p => x p.1 * y p.2

/-- `|ψ⟩ ∈ H_A ⊗ H_B` is a **product vector**, `|ψ⟩ = |ψ⟩_A ⊗ |ψ⟩_B` (p. 15, PDF 25). A pure
state `|ψ⟩⟨ψ|` is **entangled** when its vector is not a product vector. -/
def IsProductVec {a b : Type*} (ψ : EuclideanSpace ℂ (a × b)) : Prop :=
  ∃ (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b), ψ = kronVec x y

/-- **Ordered eigenvalue list** `α_1 ≥ α_2 ≥ … ≥ α_N` of a Hermitian matrix (p. 56, PDF 66: "the
eigenvalues … with `α_1 ≥ … ≥ α_N`"), indexed by `Fin N`, `N = card n`, in non-increasing order
(Mathlib's `Matrix.IsHermitian.eigenvalues₀`, counted with multiplicity).

**Formalization Note** Every use applies it to a reduced state `tr_A[·]` of a positive
semidefinite operator, which is Hermitian; on a non-Hermitian matrix the value is the junk list
`0`, which never enters a statement. -/
noncomputable def eigDesc {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Fin (Fintype.card n) → ℝ :=
  if h : A.IsHermitian then h.eigenvalues₀ else 0

/-- **Majorization** `A ≺ B` of Hermitian matrices on the same space, Eqs. (3.3)-(3.4), p. 56-57
(PDF 66-67): with `α_1 ≥ … ≥ α_N` and `β_1 ≥ … ≥ β_N` the ordered eigenvalues of `A` and `B`,
`Σ_{i=1}^k α_i ≤ Σ_{i=1}^k β_i` for all `k = 1, …, N`. (This is the book's convention, the one of
Nielsen's theorem: `tr_A[σ] ≺ tr_A[ρ]` is the condition for `σ → ρ`. The `k = 0` case, included
by `k ≤ N`, is trivially true.) -/
def Majorized {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Prop :=
  ∀ k : ℕ, k ≤ Fintype.card n →
    ∑ i : Fin (Fintype.card n) with i.val < k, eigDesc A i ≤
      ∑ i : Fin (Fintype.card n) with i.val < k, eigDesc B i

/-- **`E_k(|φ⟩) = Σ_{i=k}^N α_i`**, Eq. (3.8), p. 57 (PDF 67), `k = 1, …, N`, where
`α_1 ≥ … ≥ α_N` are the ordered eigenvalues of `tr_A[|φ⟩⟨φ|]` (1-based `k`: the sum runs over the
0-based indices `i ≥ k − 1`; `E_1 = tr`). -/
noncomputable def Ek {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (φ : EuclideanSpace ℂ (a × b)) (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card b) with k ≤ i.val + 1,
    eigDesc (QAlgorithms.traceLeft (QAlgorithms.pureDensity φ)) i

/-- **Decomposition of `ρ` in terms of pure states**, `ρ = Σ_{i=1}^n μ_i |ψ_i⟩⟨ψ_i|`
(pp. 57, 60, PDF 67, 70): finitely many unit vectors `ψ_i` with weights `μ_i > 0`,
`Σ_i μ_i = 1`. (Zero weights are excluded: a term of weight zero is not part of a decomposition.) -/
def IsPureDecomp {ι : Type*} [Fintype ι] {m : ℕ} (ρ : Matrix ι ι ℂ) (μ : Fin m → ℝ)
    (ψ : Fin m → EuclideanSpace ℂ ι) : Prop :=
  (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧ (∀ i, ‖ψ i‖ = 1) ∧
    ρ = ∑ i, (μ i : ℂ) • QAlgorithms.pureDensity (ψ i)

/-- **Locally distinguishable** operators (p. 13, PDF 23): `tr_A[σ_1]` and `tr_A[σ_2]`, or
`tr_B[σ_1]` and `tr_B[σ_2]`, are orthogonal (`X Y = 0`; for positive semidefinite operators this
says that their supports are orthogonal), so that a local projective measurement discriminates
between them with unit probability. -/
def LocallyDistinguishable {a b : Type*} [Fintype a] [Fintype b]
    (σ1 σ2 : Matrix (a × b) (a × b) ℂ) : Prop :=
  QAlgorithms.traceLeft σ1 * QAlgorithms.traceLeft σ2 = 0 ∨
    QAlgorithms.traceRight σ1 * QAlgorithms.traceRight σ2 = 0

/-- **Genuinely mixed state** (pp. 58-59, PDF 68-69): "states for which the projections of the
spectral decomposition cannot be locally distinguished". For every spectral decomposition
`σ = Σ_{i=1}^m p_i P_i` into nonzero mutually orthogonal orthogonal projections `P_i` with
pairwise distinct weights `p_i > 0` (this is the spectral decomposition of `σ` over its nonzero
eigenvalues, which it determines uniquely), some two of the projections are not locally
distinguishable.

**Formalization Note** A state whose spectral decomposition has a single projection (a pure state,
or a multiple of one projection) has no pair to distinguish and is not genuinely mixed. -/
def IsGenuinelyMixed {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (σ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (P : Fin m → Matrix (a × b) (a × b) ℂ),
    (∀ i, P i * P i = P i ∧ (P i)ᴴ = P i ∧ P i ≠ 0 ∧ 0 < p i) →
    (∀ i j, i ≠ j → P i * P j = 0 ∧ p i ≠ p j) →
    σ = ∑ i, (p i : ℂ) • P i →
    ∃ i j, i ≠ j ∧ ¬ LocallyDistinguishable (P i) (P j)

end EisertEntQIT.Transformations
