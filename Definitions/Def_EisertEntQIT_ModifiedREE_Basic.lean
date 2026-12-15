import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_EisertEntQIT_Negativity_Basic

open scoped ComplexOrder

/-!
# Bipartite states, partial traces, separable and PPT states, local measurements, and
# entanglement monotones (Eisert, *Entanglement in Quantum Information Theory*, Ch. 1–2)

Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1.

A bipartite operator on `H_A ⊗ H_B` is a complex matrix indexed by `a × b`, Alice's index first;
`a`, `b` are finite types (the book's `H = ℂ^N ⊗ ℂ^N` is `a = b = Fin N`). States are the published
`WildeQIT.IsDensityOperator` (positive semidefinite, trace one; p. 8, PDF 18).
-/

namespace EisertEntQIT.ModifiedREE

open Matrix WildeQIT

variable {a b : Type} [Fintype a] [Fintype b]

/-- `A ⊗ 1_B`: an operator `A` of Alice acting on the bipartite system. -/
def liftA [DecidableEq b] (A : Matrix a a ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) A (1 : Matrix b b ℂ)

/-- `1_A ⊗ B`: an operator `B` of Bob acting on the bipartite system. -/
def liftB [DecidableEq a] (B : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix a a ℂ) B

/-- The product operator `X ⊗ Y` on `a × b` (Kronecker product, Alice first). -/
def prodOp (X : Matrix a a ℂ) (Y : Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.kroneckerMap (· * ·) X Y

/-- `tr_A[ρ]`, the partial trace over Alice's system: an operator on `H_B`. -/
def trA (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun j j' => ∑ i, ρ (i, j) (i, j')

/-- `tr_B[ρ]`, the partial trace over Bob's system: an operator on `H_A`. -/
def trB (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i i' => ∑ j, ρ (i, j) (i', j)

/-- `ρ^{T_A}`, the partial transpose with respect to Alice in the product basis (Eq. (1.27),
p. 16, PDF 26): `(ρ^{T_A})_{(i,j),(i',j')} = ρ_{(i',j),(i,j')}`. -/
def ptA (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun x y => ρ (y.1, x.2) (x.1, y.2)

/-- **PPT states** `P(H)` (p. 16, PDF 26): a state `ρ` with `ρ^{T_A} ≥ 0`. -/
def IsPPT (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  IsDensityOperator ρ ∧ (ptA ρ).PosSemidef

/-- The pure state `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def pureState {n : Type} (ψ : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec ψ (star ψ)

/-- A unit vector: `∑ |ψ_i|² = 1`. -/
def IsUnitVector {n : Type} [Fintype n] (ψ : n → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The unnormalized post-measurement operator `∑_j K_j σ K_j†` of one outcome with Kraus
operators `K_j`. -/
def branch {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ∑ j, K j * σ * (K j)ᴴ

/-- The probability `p = tr[∑_j K_j σ K_j†]` of one outcome (Eq. (2.2), p. 21, PDF 31). -/
noncomputable def branchProb {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ)
    (σ : Matrix n n ℂ) : ℝ :=
  (branch K σ).trace.re

/-- The normalized post-measurement state `∑_j K_j σ K_j† / p` of one outcome (Eq. (2.2)).
For `p = 0` it is the zero matrix (Lean's `0⁻¹ = 0`); it then enters every average with
weight `p = 0`. -/
noncomputable def postState {n κ : Type} [Fintype n] [Fintype κ] (K : κ → Matrix n n ℂ)
    (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((branchProb K σ : ℂ))⁻¹ • branch K σ

/-- **Entanglement monotone** (conditions (i)–(iii), §2.2.1, pp. 20–21, PDF 30–31), for a
functional `E` with values in `[0, +∞]` (`EReal`; the book applies the notion to `E_1`, which
"maps `S(H)` on `ℝ ∪ {∞}`", p. 33, PDF 43):

* (i) `E(σ) ≥ 0` for every state, and `E(σ) = 0` for every separable state;
* (ii) convexity (2.1): `E(∑_{i=1}^n p_i σ_i) ≤ ∑_i p_i E(σ_i)` for states `σ_i` and a
  probability vector `p`;
* (iii) monotonicity under local generalized measurements (2.2)–(2.3), for Alice and for Bob:
  if the party implements outcomes `i` with Kraus operators `A_{i,j}`,
  `∑_i ∑_j A_{i,j}† A_{i,j} = 1`, leading to `σ_i = ∑_j (A_{i,j} ⊗ 1)σ(A_{i,j} ⊗ 1)† / p_i` with
  probability `p_i = tr[∑_j A_{i,j} σ A_{i,j}†]`, then `E(σ) ≥ ∑_i p_i E(σ_i)`.

Products `p · E` are taken in `EReal`, where `0 · (+∞) = 0`. -/
def IsEntanglementMonotone [DecidableEq a] [DecidableEq b]
    (E : Matrix (a × b) (a × b) ℂ → EReal) : Prop :=
  (∀ σ, IsDensityOperator σ → 0 ≤ E σ) ∧
  (∀ σ, EisertEntQIT.Negativity.IsSeparable σ → E σ = 0) ∧
  (∀ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Matrix (a × b) (a × b) ℂ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsDensityOperator (σ i)) →
      E (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, ((p i : ℝ) : EReal) * E (σ i)) ∧
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : ι → κ → Matrix a a ℂ)
      (σ : Matrix (a × b) (a × b) ℂ),
    IsDensityOperator σ → ∑ i, ∑ j, (A i j)ᴴ * A i j = 1 →
      ∑ i, ((branchProb (fun j => liftA (b := b) (A i j)) σ : ℝ) : EReal) *
          E (postState (fun j => liftA (b := b) (A i j)) σ) ≤ E σ) ∧
  (∀ (ι κ : Type) [Fintype ι] [Fintype κ] (B : ι → κ → Matrix b b ℂ)
      (σ : Matrix (a × b) (a × b) ℂ),
    IsDensityOperator σ → ∑ i, ∑ j, (B i j)ᴴ * B i j = 1 →
      ∑ i, ((branchProb (fun j => liftB (a := a) (B i j)) σ : ℝ) : EReal) *
          E (postState (fun j => liftB (a := a) (B i j)) σ) ≤ E σ)

/-- `σ ⊗ ρ` for `σ` on `H_A^{(1)} ⊗ H_B^{(1)}` and `ρ` on `H_A^{(2)} ⊗ H_B^{(2)}`, regrouped as an
operator on `(H_A^{(1)} ⊗ H_A^{(2)}) ⊗ (H_B^{(1)} ⊗ H_B^{(2)})`: Alice holds both `A` factors, Bob
both `B` factors (§2.2.5, Fig. 2.1, p. 31, PDF 41). -/
def tensorAcross {a₁ b₁ a₂ b₂ : Type} (σ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ)
    (ρ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ) :
    Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ :=
  Matrix.of fun x y => σ (x.1.1, x.2.1) (y.1.1, y.2.1) * ρ (x.1.2, x.2.2) (y.1.2, y.2.2)

end EisertEntQIT.ModifiedREE
