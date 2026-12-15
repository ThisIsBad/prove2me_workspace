import Mathlib
import Definitions.Def_WildeQIT_partialTrace

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

/-!
# Operators, states, completely positive maps and the generalized trace distance

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.1 (p. 47).

* A finite-dimensional Hilbert space `H_A` is `ℂ^a` for a finite type `a`; operators on it are
  `Matrix a a ℂ`; `d_A = Fintype.card a`. A bipartite operator on `H_A ⊗ H_B` is indexed by `a × b`
  (Mathlib's Kronecker convention `⊗ₖ`). The partial traces are the published
  `WildeQIT.partialTraceRight` (`tr_B`) and `WildeQIT.partialTraceLeft` (`tr_A`).
* The operator inequality `X ≤ Y` is `(Y - X).PosSemidef`.
* A completely positive map (CPM, Definition 2.2) from `H` to `H'` is given by a finite family of
  Kraus operators `E : κ → Matrix n' n ℂ`, `E[X] = ∑ₖ Eₖ X Eₖ†` (Lemma 2.3: every CPM has such a
  representation and every such map is a CPM). Its adjoint is `E†[Y] = ∑ₖ Eₖ† Y Eₖ`.
-/

/-- The sub-normalized states `S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1}` (p. 35). -/
def IsSubnormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- A real function applied to a Hermitian matrix through its spectral decomposition
(`0` on a non-Hermitian matrix; every use is on a Hermitian one). -/
noncomputable def hermFun {n : Type} [Fintype n] [DecidableEq n] (f : ℝ → ℝ)
    (A : Matrix n n ℂ) : Matrix n n ℂ :=
  if h : A.IsHermitian then h.cfc f else 0

/-- The positive part `{K}₊` of a Hermitian operator: the sum of its positive spectral terms. -/
noncomputable def posPart {n : Type} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    Matrix n n ℂ :=
  hermFun (fun x => max x 0) K

/-- The square root `√A` of a positive semi-definite operator. -/
noncomputable def msqrt {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  hermFun Real.sqrt A

/-- The Schatten 1-norm (trace norm) `‖X‖₁ = tr √(X† X)`. -/
noncomputable def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

section
open scoped Matrix.Norms.L2Operator

/-- The operator norm `‖X‖∞` (largest singular value). -/
noncomputable def opNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) : ℝ :=
  ‖X‖

end

/-- Definition 3.1: the generalized trace distance
`D(ρ, τ) = max {tr{ρ − τ}₊, tr{τ − ρ}₊}`. -/
noncomputable def genTraceDist {n : Type} [Fintype n] [DecidableEq n]
    (ρ τ : Matrix n n ℂ) : ℝ :=
  max (posPart (ρ - τ)).trace.re (posPart (τ - ρ)).trace.re

/-- The CPM with Kraus operators `E`: `E[X] = ∑ₖ Eₖ X Eₖ†`. -/
def krausMap {n n' κ : Type} [Fintype n] [Fintype κ] (E : κ → Matrix n' n ℂ)
    (X : Matrix n n ℂ) : Matrix n' n' ℂ :=
  ∑ k, E k * X * (E k)ᴴ

/-- The adjoint map `E†[Y] = ∑ₖ Eₖ† Y Eₖ` (so `E†[1] = ∑ₖ Eₖ† Eₖ`). -/
def krausAdj {n n' κ : Type} [Fintype n'] [Fintype κ] (E : κ → Matrix n' n ℂ)
    (Y : Matrix n' n' ℂ) : Matrix n n ℂ :=
  ∑ k, (E k)ᴴ * Y * E k

/-- Trace non-increasing (p. 32): `tr E[M] ≤ tr M` for all `M ∈ P(H)`. -/
def IsTraceNonIncreasing {n n' κ : Type} [Fintype n] [Fintype n'] [Fintype κ]
    (E : κ → Matrix n' n ℂ) : Prop :=
  ∀ M : Matrix n n ℂ, M.PosSemidef → (krausMap E M).trace.re ≤ M.trace.re

/-- Sub-unital (Table 4.1 vi): `F[1] ≤ 1`. -/
def IsSubUnital {n n' κ : Type} [Fintype n] [DecidableEq n] [DecidableEq n'] [Fintype κ]
    (F : κ → Matrix n' n ℂ) : Prop :=
  (1 - krausMap F (1 : Matrix n n ℂ)).PosSemidef

/-- `id_A ⊗ E`: the CPM `E` acting on the second tensor factor. -/
def onRight {m n n' κ : Type} [DecidableEq m] (E : κ → Matrix n' n ℂ) :
    κ → Matrix (m × n') (m × n) ℂ :=
  fun k => (1 : Matrix m m ℂ) ⊗ₖ E k

/-- `F ⊗ id_B`: the CPM `F` acting on the first tensor factor. -/
def onLeft {n n' m κ : Type} [DecidableEq m] (F : κ → Matrix n' n ℂ) :
    κ → Matrix (n' × m) (n × m) ℂ :=
  fun k => F k ⊗ₖ (1 : Matrix m m ℂ)

/-- `V` is an isometry: `V† V = 1`. -/
def IsIsometry {n n' : Type} [Fintype n'] [DecidableEq n] (V : Matrix n' n ℂ) : Prop :=
  Vᴴ * V = 1

/-- The tensor product `L_{A₁B₁} ⊗ K_{A₂B₂}` as an operator on `H_{A₁A₂} ⊗ H_{B₁B₂}`
(index `(a₁ × a₂) × (b₁ × b₂)`). -/
def tensorAB {a₁ b₁ a₂ b₂ : Type} (L : Matrix (a₁ × b₁) (a₁ × b₁) ℂ)
    (K : Matrix (a₂ × b₂) (a₂ × b₂) ℂ) :
    Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ :=
  Matrix.of fun i j => L (i.1.1, i.2.1) (j.1.1, j.2.1) * K (i.1.2, i.2.2) (j.1.2, j.2.2)

end TomamichelThesis.MinMax
