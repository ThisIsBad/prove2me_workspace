import Mathlib
import Definitions.Def_TomamichelThesis_AEP_Basic

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

noncomputable section

open Classical

/-!
# Quasi-entropies, relative (Rényi, min-, max-, smooth min-) entropies, Υ and the conditional
entropies (Tomamichel, arXiv:1203.2142v2, Sections 4.2, 5.2, 6.3, 6.5 and B.2)

**Sign convention of the thesis** (Eq. (6.8), p. 93): `S(A‖B) = tr A(log B − log A)` is *minus*
the conventional relative entropy, and every relative entropy below follows it, so that
`S_min(ρ_AB‖1_A ⊗ σ_B)` is a conditional min-entropy. All entropies take values in `EReal`.

* `HasQuasiEntropy f A B L` says that the `ξ → 0` limit of Definition 6.1 (p. 93, PDF 99) exists
  in `[−∞, +∞]` and equals `L`, i.e. `S_f(A‖B) = L`; the regularization `ξ > 0` makes
  `B + ξ1` invertible.
* `relEnt A B` is `S(A‖B)` (6.8); on `supp A ⊄ supp B` its value is `−∞`, the value of the limit
  of Definition 6.1 for `h(t) = −t log t`.
* `renyi α A B` is `S_α(A‖B)` (6.9) for `α ≥ 0`: the closed form `(1/(1−α)) log tr(A^α B^{1−α})`
  for `α ∈ (0,1) ∪ (1,∞)` with the generalized inverse of `B` for `α > 1`, equal to `−∞` when
  `α > 1` and `supp A ⊄ supp B` (the limit of Definition 6.1 then diverges to `−∞`, p. 96);
  `S_0(A‖B) = log tr(Π_A B)`, the value of the continuous extension `α → 0`; and `S_1 ≡ S`.
* `relMin`, `relMax` are (6.10), `smoothRelMin ε ρ σ` is (6.11) (the maximum over the compact
  ε-ball is written as a supremum), `upsilon` is Definition 6.2 (p. 97), `gfun` and `delta` are
  `g(ε)` and `δ(ε, υ)` of Theorem 6.4 (p. 99).
* `condMin`, `condMax`, `condEnt`, `smoothCondMin`, `smoothCondMax` are Definitions 4.1, 4.2, 4.3
  and 5.2 (pp. 58, 60, 62, 74) and `condRenyi α ρ = S_α(ρ_AB‖1_A ⊗ ρ_B)` is the conditional Rényi
  entropy of p. 162.
-/

namespace TomamichelThesis.AEP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The regularized quantity of Definition 6.1 (p. 93, PDF 99):
`⟨Γ|(√(B+ξ1) ⊗ 1) f((B+ξ1)^{−1} ⊗ Aᵀ)(√(B+ξ1) ⊗ 1)|Γ⟩` with `|Γ⟩ = ∑ᵢ |i⟩ ⊗ |i⟩` in the
standard basis (the basis of the transpose). -/
def quasiIntegrand (f : ℝ → ℝ) (A B : Matrix ι ι ℂ) (ξ : ℝ) : ℝ :=
  let Bξ : Matrix ι ι ℂ := B + (ξ : ℂ) • (1 : Matrix ι ι ℂ)
  let W : Matrix (ι × ι) (ι × ι) ℂ := Matrix.kroneckerMap (· * ·) (msqrt Bξ) (1 : Matrix ι ι ℂ)
  let X : Matrix (ι × ι) (ι × ι) ℂ := Matrix.kroneckerMap (· * ·) Bξ⁻¹ Aᵀ
  let M : Matrix (ι × ι) (ι × ι) ℂ := W * cfc f X * W
  (∑ i, ∑ j, M (i, i) (j, j)).re

/-- `S_f(A‖B) = L` (Definition 6.1): the limit `ξ → 0⁺` of `quasiIntegrand f A B ξ` exists in
`[−∞, +∞]` and equals `L`. -/
def HasQuasiEntropy (f : ℝ → ℝ) (A B : Matrix ι ι ℂ) (L : EReal) : Prop :=
  Tendsto (fun ξ : ℝ => ((quasiIntegrand f A B ξ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L)

/-- `f` is operator concave on `[0, ∞)`: for positive operators `X, Y` of every finite
dimension and `t ∈ [0, 1]`, `f(tX + (1−t)Y) ≥ t f(X) + (1−t) f(Y)`. -/
def IsOperatorConcave (f : ℝ → ℝ) : Prop :=
  ∀ (k : Type) [Fintype k] [DecidableEq k] (X Y : Matrix k k ℂ), X.PosSemidef → Y.PosSemidef →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (cfc f (t • X + (1 - t) • Y) - (t • cfc f X + (1 - t) • cfc f Y)).PosSemidef

/-- The relative entropy in the thesis's sign, `S(A‖B) = tr A(log B − log A)` (Eq. (6.8),
p. 93, PDF 99), `−∞` when `supp A ⊄ supp B`. -/
def relEnt (A B : Matrix ι ι ℂ) : EReal :=
  if SuppLE A B then
    (((A * (cfc (Real.logb 2) B - cfc (Real.logb 2) A)).trace.re : ℝ) : EReal)
  else ⊥

/-- The relative Rényi entropy `S_α(A‖B)` (Eq. (6.9), pp. 93–94, PDF 99–100), for `α ≥ 0`:
`S_0(A‖B) = log tr(Π_A B)`; `S_1 ≡ S`; otherwise `(1/(1−α)) log tr(A^α B^{1−α})` with the
generalized inverse of `B` for `α > 1`, and `−∞` if `α > 1` and `supp A ⊄ supp B`. -/
def renyi (α : ℝ) (A B : Matrix ι ι ℂ) : EReal :=
  if α = 0 then log2E (suppProj A * B).trace.re
  else if α = 1 then relEnt A B
  else if 1 < α ∧ ¬ SuppLE A B then ⊥
  else (((1 / (1 - α) : ℝ)) : EReal) *
    log2E (cfc (fun x : ℝ => x ^ α) A * cfc (fun x : ℝ => x ^ (1 - α)) B).trace.re

/-- The relative min-entropy `S_min(A‖B) = sup{λ : A ≤ 2^{−λ} B}` (Eq. (6.10), p. 94, PDF 100);
`−∞` if no `λ` is feasible. -/
def relMin (A B : Matrix ι ι ℂ) : EReal :=
  sSup ((fun l : ℝ => (l : EReal)) '' {l : ℝ | (((2 : ℝ) ^ (-l)) • B - A).PosSemidef})

/-- The relative max-entropy `S_max(A‖B) = log ‖√A √B‖₁²` (Eq. (6.10), p. 94, PDF 100). -/
def relMax (A B : Matrix ι ι ℂ) : EReal :=
  log2E (traceNorm (msqrt A * msqrt B) ^ 2)

/-- The smooth relative min-entropy `S^ε_min(ρ‖σ) = max_{ρ̃ ∈ B^ε(ρ)} S_min(ρ̃‖σ)`
(Eq. (6.11), p. 94, PDF 100). -/
def smoothRelMin (ε : ℝ) (ρ σ : Matrix ι ι ℂ) : EReal :=
  sSup ((fun τ => relMin τ σ) '' ball ρ ε)

/-- The α-entropy convergence parameter `Υ(ρ‖σ) = 2^{−S_{3/2}(ρ‖σ)/2} + 2^{S_{1/2}(ρ‖σ)/2} + 1`
(Definition 6.2, p. 97, PDF 103), a value in `[1, +∞]`. -/
def upsilon (ρ σ : Matrix ι ι ℂ) : EReal :=
  exp2E (-(renyi (3 / 2) ρ σ) * ((1 / 2 : ℝ) : EReal)) +
    exp2E (renyi (1 / 2) ρ σ * ((1 / 2 : ℝ) : EReal)) + 1

/-- `g(ε) = −log(1 − √(1 − ε²))` (Proposition 6.2 and Theorem 6.4, pp. 95, 99). -/
def gfun (ε : ℝ) : ℝ :=
  -Real.logb 2 (1 - Real.sqrt (1 - ε ^ 2))

/-- `δ(ε, υ) = 4 log υ √g(ε)` (Theorem 6.4, p. 99, PDF 105), `+∞` when `υ = +∞`. -/
def delta (ε : ℝ) (υ : EReal) : EReal :=
  ((4 : ℝ) : EReal) * logE υ * ((Real.sqrt (gfun ε) : ℝ) : EReal)

section Conditional

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The conditional min-entropy `H_min(A|B)_ρ = max_{σ_B ∈ S≤(H_B)} sup{λ : ρ_AB ≤ 2^{−λ} 1_A ⊗ σ_B}`
(Definition 4.1, p. 58, PDF 64). -/
def condMin (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, TomamichelThesis.MinMax.IsSubnormalized σ ∧ h = relMin ρ (idTensor a σ)}

/-- The conditional max-entropy `H_max(A|B)_ρ = max_{σ_B ∈ S≤(H_B)} log ‖√ρ_AB √(1_A ⊗ σ_B)‖₁²`
(Definition 4.2, p. 60, PDF 66). -/
def condMax (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup {h : EReal | ∃ σ : Matrix b b ℂ, TomamichelThesis.MinMax.IsSubnormalized σ ∧ h = relMax ρ (idTensor a σ)}

/-- The von Neumann entropy `H(ρ) = −tr(ρ log ρ)` (Definition 4.3, p. 62, PDF 68). -/
def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(ρ * cfc (Real.logb 2) ρ).trace.re

/-- The conditional von Neumann entropy `H(A|B)_ρ = H(ρ_AB) − H(ρ_B)` (Definition 4.3). -/
def condEnt (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy ρ - vnEntropy (trA ρ)

/-- The smooth min-entropy `H^ε_min(A|B)_ρ = max_{ρ̃ ∈ B^ε(ρ_AB)} H_min(A|B)_ρ̃`
(Definition 5.2, p. 74, PDF 80, with the non-smooth entropy inside). -/
def smoothCondMin (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup (condMin '' ball ρ ε)

/-- The smooth max-entropy `H^ε_max(A|B)_ρ = min_{ρ̃ ∈ B^ε(ρ_AB)} H_max(A|B)_ρ̃`
(Definition 5.2, p. 74, PDF 80, with the non-smooth entropy inside). -/
def smoothCondMax (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sInf (condMax '' ball ρ ε)

/-- The conditional Rényi entropy `H_α(A|B)_ρ = S_α(ρ_AB‖1_A ⊗ ρ_B)` (p. 162, PDF 168). -/
def condRenyi (α : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  renyi α ρ (idTensor a (trA ρ))

end Conditional

end TomamichelThesis.AEP
