import Mathlib
import Definitions.Def_DupuisDecoupling_Decoupling_Basic
import Definitions.Def_LeftoverQKD_Basic

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-!
# The conditional 2-entropy and the smooth conditional 2-entropy

Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1,
Definition 2.11 (p. 17) and Definition 2.14 with the ball `𝔅(ρ, ε)` (p. 19).

Logarithms are base 2 (Notation, p. ix). Both entropies are `EReal`-valued: `H₂(A|B)_0 = +∞`.
`LeftoverQKD.log2E : ℝ≥0∞ → EReal` is `log₂` with `log₂ 0 = −∞`, and
`LeftoverQKD.twoPow : EReal → ℝ≥0∞` is `x ↦ 2^x` with `2^{−∞} = 0`, `2^{+∞} = ∞` (published).
The conditional min-entropy of Definition 2.10 is the published `LeftoverQKD.minEntropy`
(`sup{λ : ρ^{AB} ⩽ 2^{−λ} I^A ⊗ σ^B, σ^B a density operator}`, which equals
`−log min{Tr σ^B : σ^B ⩾ 0, ρ^{AB} ⩽ I^A ⊗ σ^B}`).
-/

/-- **Definition 2.11** (Quantum conditional 2-entropy), p. 17: for `ρ^{AB} ∈ Pos(A ⊗ B)`,
`H₂(A|B)_ρ = −log inf_{σ^B ∈ D(B), σ^B > 0} Tr[((I^A ⊗ σ^B)^{−1/2} ρ^{AB})²]`, written as the
supremum of `−log₂ Tr[((I^A ⊗ σ^{−1/2}) ρ)²]` over positive definite density operators `σ^B`
(`−log₂` is decreasing and continuous, so `−log inf = sup −log`). `−log₂ 0 = +∞`. -/
noncomputable def H2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ σ : Matrix B B ℂ, σ.PosDef ∧ σ.trace = 1 ∧
    y = -LeftoverQKD.log2E (ENNReal.ofReal
      ((((1 : Matrix A A ℂ) ⊗ₖ rpowM σ (-1 / 2)) * ρ) ^ 2).trace.re)}

/-- The smoothing ball `𝔅(ρ, ε) = {ρ̃^{AB} : Tr[ρ̃] ⩽ 1, d_F(ρ, ρ̃) ⩽ ε}` (p. 19), with `ρ̃`
positive semidefinite (subnormalized) and the plain fidelity distance of Definition 2.2. -/
def smoothBall {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (ε : ℝ) : Set (Matrix (A × B) (A × B) ℂ) :=
  {ρ' | ρ'.PosSemidef ∧ ρ'.trace.re ≤ 1 ∧ DupuisDecoupling.Coding.fidDist ρ ρ' ≤ ε}

/-- **Definition 2.14** (Smooth conditional 2-entropy), p. 19:
`H^ε_2(A|B)_ρ = max_{σ^{AB} ∈ 𝔅(ρ, ε)} H₂(A|B)_σ`, as an `EReal` supremum. -/
noncomputable def smoothH2 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup {y : EReal | ∃ ρ' ∈ smoothBall ρ ε, y = H2 ρ'}

end DupuisDecoupling.Decoupling
