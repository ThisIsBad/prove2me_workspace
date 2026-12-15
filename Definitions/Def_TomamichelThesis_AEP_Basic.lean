import Mathlib
import Definitions.Def_TomamichelThesis_MinMax_Operators
import Definitions.Def_TomamichelThesis_PurDist_IsPurification
import Definitions.Def_TomamichelThesis_PurDist_IsSubNormalized

set_option autoImplicit false

open Matrix ComplexOrder

noncomputable section

/-!
# States, operator functions, the purified distance, the ε-ball and TP-CPMs
(Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Chapters 2, 3 and 5)

A finite-dimensional Hilbert space `H` (p. 34) is `ι → ℂ` for a finite index type `ι`; operators
on `H` are `Matrix ι ι ℂ`. `P(H)` is `Matrix.PosSemidef`. Logarithms are binary (Table 3, p. 6).

* `IsNormalized ρ` is `ρ ∈ S=(H)` and `IsSubnormalized ρ` is `ρ ∈ S≤(H)`, i.e. `ρ ≥ 0` and
  `0 < tr ρ ≤ 1` (p. 35, PDF 41): the zero operator is not sub-normalized.
* Functions of Hermitian operators are taken with the continuous functional calculus `cfc`.
  `Real.rpow 0 p = 0` for `p ≠ 0`, so `cfc (· ^ p)` with `p < 0` is the generalized inverse power.
* `genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ))` is the generalized fidelity in the
  closed form of Lemma 3.1 (p. 49, PDF 55) of Definition 3.2 (p. 48, PDF 54); it is the root
  fidelity (not squared). `purifiedDist ρ τ = √(1 − F(ρ, τ)²)` is Definition 3.3 (p. 49).
* `ball ρ ε = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` is the ε-ball of Definition 5.1 (p. 73, PDF 79) and
  `pureBall ρ ε` its rank-one part `B^ε_p(ρ)`. The set
  is defined by the same formula for every `ε`; Definition 5.1 states it for `0 ≤ ε < √tr ρ`.
* A super-operator `E : L(H) → L(H')` is a `ℂ`-linear map; it is completely positive
  (Definition 2.2, p. 31, PDF 37) if `E ⊗ id` maps positive operators on `H ⊗ H''` to positive
  operators for every finite auxiliary space `H''`; a TP-CPM also preserves the trace.
-/

namespace TomamichelThesis.AEP

section Basic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The operator square root `√A` of a positive operator. -/
def msqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt A

/-- The Schatten 1-norm `‖X‖₁ = tr √(X†X)`. -/
def traceNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℂ) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The positive part `{A}₊` of a Hermitian operator `A` (eigenvalues `x ↦ max x 0`). -/
def posPart (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => max x 0) A

/-- The projector onto the support of a Hermitian operator `A`. -/
def suppProj (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) A

/-- `supp{A} ⊆ supp{B}` for positive operators, i.e. `ker B ⊆ ker A`. -/
def SuppLE (A B : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, B *ᵥ v = 0 → A *ᵥ v = 0

/-- The i.i.d. operator `A^{⊗n}` on `H^{⊗n}`, indexed by `Fin n → ι`. -/
def tensorPow (A : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

/-- The identity on `H_A` tensored with an operator on `H_B`: `1_A ⊗ σ_B`. -/
def idTensor (a : Type) [Fintype a] [DecidableEq a] {b : Type} (σ : Matrix b b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) σ

/-- The partial trace over `A` of an operator on `H_A ⊗ H_B`: `ρ_B = tr_A ρ_AB`. -/
def trA {a b : Type} [Fintype a] (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun j j' => ∑ i, ρ (i, j) (i, j')

/-- The i.i.d. product `ρ_{AB}^{⊗n}` regrouped as an operator on `H_A^{⊗n} ⊗ H_B^{⊗n}`
(the state `ρ_{A^n B^n}` of Corollary 6.5). -/
def jointPow {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- The marginal `ρ_AB = tr_C ρ_ABC` of an operator on `H_A ⊗ H_B ⊗ H_C` (index `a × b × c`). -/
def margAB {a b c : Type} [Fintype c] (ρ : Matrix (a × b × c) (a × b × c) ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun x y => ∑ k, ρ (x.1, x.2, k) (y.1, y.2, k)

/-- The marginal `ρ_AC = tr_B ρ_ABC` of an operator on `H_A ⊗ H_B ⊗ H_C` (index `a × b × c`). -/
def margAC {a b c : Type} [Fintype b] (ρ : Matrix (a × b × c) (a × b × c) ℂ) :
    Matrix (a × c) (a × c) ℂ :=
  Matrix.of fun x y => ∑ j, ρ (x.1, j, x.2) (y.1, j, y.2)

/-- The generalized fidelity of `ρ, τ ∈ S≤(H)` (Definition 3.2, p. 48, PDF 54), in the closed form
of Lemma 3.1 (Eq. (3.6), p. 49, PDF 55): `F(ρ, τ) = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ))`. -/
def genFidelity (ρ τ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (msqrt ρ * msqrt τ) + Real.sqrt ((1 - ρ.trace.re) * (1 - τ.trace.re))

/-- The purified distance `P(ρ, τ) = √(1 − F(ρ, τ)²)` (Definition 3.3, p. 49, PDF 55). -/
def purifiedDist (ρ τ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ τ ^ 2)

/-- The ε-ball `B^ε(ρ) = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` (Definition 5.1, p. 73, PDF 79). -/
def ball (ρ : Matrix ι ι ℂ) (ε : ℝ) : Set (Matrix ι ι ℂ) :=
  {τ | TomamichelThesis.MinMax.IsSubnormalized τ ∧ purifiedDist τ ρ ≤ ε}

/-- The ε-ball of pure states `B^ε_p(ρ) = {τ ∈ B^ε(ρ) : rank τ = 1}` (Definition 5.1, p. 73,
PDF 79). -/
def pureBall (ρ : Matrix ι ι ℂ) (ε : ℝ) : Set (Matrix ι ι ℂ) :=
  {τ | τ ∈ ball ρ ε ∧ τ.rank = 1}

/-- `(E ⊗ id_{H''})(M)` for a super-operator `E : L(H) → L(H')` and an operator `M` on
`H ⊗ H''`: `E` is applied to each block `M_{kl} = (⟨·, k|M|·, l⟩)` of `M`. -/
def ampliate {k : Type} (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix (ι × k) (ι × k) ℂ) :
    Matrix (κ × k) (κ × k) ℂ :=
  Matrix.of fun x y => E (Matrix.of fun i j => M (i, x.2) (j, y.2)) x.1 y.1

/-- A completely positive map (Definition 2.2, p. 31, PDF 37): for every finite-dimensional
auxiliary space `H''`, `(E ⊗ id)(M) ≥ 0` for all `M ∈ P(H ⊗ H'')`. -/
def IsCPM (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  ∀ (k : Type) [Fintype k] [DecidableEq k] (M : Matrix (ι × k) (ι × k) ℂ),
    M.PosSemidef → (ampliate E M).PosSemidef

/-- A trace-preserving completely positive map (TP-CPM). -/
def IsTPCPM (E : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Prop :=
  IsCPM E ∧ ∀ M : Matrix ι ι ℂ, (E M).trace = M.trace

/-- An isometry `U : H → H'`, `U†U = 1_H`. -/
def IsIsometry (U : Matrix κ ι ℂ) : Prop :=
  Uᴴ * U = 1

end Basic

/-- `log₂ x` in `EReal`, with `log₂ 0 = −∞` (`x ≤ 0 ↦ ⊥`). -/
def log2E (x : ℝ) : EReal :=
  if x ≤ 0 then ⊥ else ((Real.logb 2 x : ℝ) : EReal)

/-- `log₂` on `[0, +∞]`: `log₂ (+∞) = +∞`, `log₂ 0 = −∞`. -/
def logE (x : EReal) : EReal :=
  if x = ⊤ then ⊤ else log2E x.toReal

/-- `2^x` on `[−∞, +∞]`: `2^{−∞} = 0`, `2^{+∞} = +∞`. -/
def exp2E (x : EReal) : EReal :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else (((2 : ℝ) ^ x.toReal : ℝ) : EReal)

end TomamichelThesis.AEP
