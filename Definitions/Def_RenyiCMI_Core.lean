import Mathlib
import Definitions.Def_RenyiCMI_Basic

/-!
# The core quantities `Δ`, `Q_α`, `Δ_α`, `Q̃_α`, `Δ̃_α`, `Δ_max`, `V`

M. Berta, K. P. Seshadreesan, M. M. Wilde, arXiv:1403.6102v6:
Eq. (4.1) and the support condition (4.3) (p. 8); Eqs. (5.3)-(5.5), (5.7)-(5.11) (pp. 13-14);
Eqs. (6.1)-(6.3), (6.7)-(6.11) (pp. 19-20); Eqs. (6.41)-(6.42) (p. 24); Eq. (E.23) (p. 44).

The four arguments always play fixed roles: `ρ` on `ABC`, `τ` on `AC`, `ω` on `C`, `θ` on `BC`.
The paper distinguishes the six variants of `Q_α`, `Δ_α`, `Q̃_α`, `Δ̃_α` by the operator ordering
of the last three arguments (p. 14: "uniquely identified by the operator ordering of its last
three arguments"); here the ordering is the explicit parameter `o : Ordering`, and the paper's
`Δ_α(ρ, X, Y, Z)` with `(X, Y, Z)` an arrangement of `(τ_AC, ω_C, θ_BC)` is
`deltaα o ρ τ ω θ α` with `o = (X, Y, Z)`. In every ordering `τ` and `θ` carry the exponent
`1−α` (resp. `(1−α)/α`) and `ω` the exponent `α−1` (resp. `(α−1)/α`); the middle operator
carries the full exponent and the outer two pairs half of it.
-/

noncomputable section

namespace RenyiCMI

open Matrix Classical
open scoped Kronecker ComplexOrder

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- The three operator slots `τ_AC`, `ω_C`, `θ_BC`. -/
inductive Slot
  | tau
  | omega
  | theta
  deriving DecidableEq

/-- The six operator orderings of the last three arguments of `Q_α` (p. 14), named by the order
`(X, Y, Z)` of the factors in `X^{·/2} Y^{·/2} Z^{·} Y^{·/2} X^{·/2}`. -/
inductive Ordering
  /-- `(τ_AC, ω_C, θ_BC)`, Eq. (5.3) / (6.1). -/
  | tau_omega_theta
  /-- `(θ_BC, ω_C, τ_AC)`, Eq. (5.7) / (6.7). -/
  | theta_omega_tau
  /-- `(ω_C, τ_AC, θ_BC)`, Eq. (5.8) / (6.8). -/
  | omega_tau_theta
  /-- `(ω_C, θ_BC, τ_AC)`, Eq. (5.9) / (6.9). -/
  | omega_theta_tau
  /-- `(τ_AC, θ_BC, ω_C)`, Eq. (5.10) / (6.10). -/
  | tau_theta_omega
  /-- `(θ_BC, τ_AC, ω_C)`, Eq. (5.11) / (6.11). -/
  | theta_tau_omega
  deriving DecidableEq

/-- The slots of an ordering, outermost first. -/
def Ordering.slots : Ordering → Slot × Slot × Slot
  | .tau_omega_theta => (.tau, .omega, .theta)
  | .theta_omega_tau => (.theta, .omega, .tau)
  | .omega_tau_theta => (.omega, .tau, .theta)
  | .omega_theta_tau => (.omega, .theta, .tau)
  | .tau_theta_omega => (.tau, .theta, .omega)
  | .theta_tau_omega => (.theta, .tau, .omega)

/-- The power of the operator in slot `s`, embedded in `ABC` with implicit identities:
`I_B ⊗ τ^t`, `I_AB ⊗ ω^{−t}`, `I_A ⊗ θ^t` (generalized-inverse powers). -/
def slotPow (s : Slot) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (t : ℝ) : Matrix (A × B × C) (A × B × C) ℂ :=
  match s with
  | .tau => onAC B (gpow τ t)
  | .omega => onC A B (gpow ω (-t))
  | .theta => onBC A (gpow θ t)

/-- For an ordering `(X, Y, Z)`: `X^{t/2} Y^{t/2} Z^{t} Y^{t/2} X^{t/2}`, where `τ`, `θ` are raised
to the displayed power and `ω` to its negative. With `t = 1 − α` this is the operator in
(5.3), (5.7)-(5.11); with `t = (1−α)/α` the one in (6.1), (6.7)-(6.11); with `t = 1` the operator
`τ^{1/2} ω^{−1/2} θ ω^{−1/2} τ^{1/2}` of (6.42) (and its reorderings). -/
def sandwichOp (o : Ordering) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (t : ℝ) : Matrix (A × B × C) (A × B × C) ℂ :=
  slotPow o.slots.1 τ ω θ (t / 2) * slotPow o.slots.2.1 τ ω θ (t / 2) *
    slotPow o.slots.2.2 τ ω θ t * slotPow o.slots.2.1 τ ω θ (t / 2) *
    slotPow o.slots.1 τ ω θ (t / 2)

/-- `Q_α` in ordering `o` (Eqs. (5.3), (5.7)-(5.11)): `Tr ρ^α X^{(1−α)/2} … X^{(1−α)/2}`
(real part; the trace is real and nonnegative for positive semidefinite arguments). -/
def Qα (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) (α : ℝ) : ℝ :=
  (gpow ρ α * sandwichOp o τ ω θ (1 - α)).trace.re

/-- `Δ_α = (α−1)⁻¹ log Q_α` in ordering `o` (Eq. (5.4)), in `EReal` with `log 0 = −∞`
(generalized inverses, p. 14). Meaningful for `α ∈ [0,1) ∪ (1,∞)`. -/
def deltaα (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) (α : ℝ) : EReal :=
  (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qα o ρ τ ω θ α)

/-- `Q̃_α` in ordering `o` (Eqs. (6.1), (6.7)-(6.11)):
`Tr (ρ^{1/2} X^{(1−α)/2α} Y^{·} Z^{·} Y^{·} X^{(1−α)/2α} ρ^{1/2})^α`
(`= ‖ρ^{1/2} X^{(1−α)/2α} Y^{·} Z^{·/2}‖_{2α}^{2α}`, (6.3)). -/
def Qtα (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) (α : ℝ) : ℝ :=
  (gpow (gpow ρ (1 / 2) * sandwichOp o τ ω θ ((1 - α) / α) * gpow ρ (1 / 2)) α).trace.re

/-- `Δ̃_α = (α−1)⁻¹ log Q̃_α` in ordering `o` (Eq. (6.2)), in `EReal` with `log 0 = −∞`.
Meaningful for `α ∈ (0,1) ∪ (1,∞)`. -/
def deltaTα (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) (α : ℝ) : EReal :=
  (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qtα o ρ τ ω θ α)

/-- The operator `log ρ_ABC − log τ_AC − log θ_BC + log ω_C` (support logarithms, implicit
identities). -/
def logOp (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (ω : Matrix C C ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  mlog ρ - onAC B (mlog τ) - onBC A (mlog θ) + onC A B (mlog ω)

/-- The core quantity (4.1): `Δ(ρ_ABC, τ_AC, θ_BC, ω_C) = Tr ρ [log ρ − log τ − log θ + log ω]`
(support logarithms, natural log). Note the argument order `(ρ, τ, θ, ω)` of (4.1). -/
def delta (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (ω : Matrix C C ℂ) : ℝ :=
  (ρ * logOp ρ τ θ ω).trace.re

/-- The support condition (4.3): `supp ρ_ABC ⊆ supp(I_B ⊗ τ_AC) ∩ supp(I_A ⊗ θ_BC) ∩
supp(I_AB ⊗ ω_C)`. -/
def SuppCond (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (ω : Matrix C C ℂ) : Prop :=
  suppLE ρ (onAC B τ) ∧ suppLE ρ (onBC A θ) ∧ suppLE ρ (onC A B ω)

/-- The non-orthogonality condition (5.5) for ordering `o = (X, Y, Z)`:
`ρ ̸⊥ |X^{(1−α)/2} Y^{(1−α)/2} Z^{(1−α)/2}|²`, i.e. `ρ · X^{·/2}Y^{·/2}Z^{·}Y^{·/2}X^{·/2} ≠ 0`. -/
def NonOrth (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ)
    (α : ℝ) : Prop :=
  ρ * sandwichOp o τ ω θ (1 - α) ≠ 0

/-- `Δ_max` in ordering `o` by the operator-inequality form (6.42):
`inf {λ ∈ ℝ : ρ ≤ e^λ · X^{1/2} Y^{1/2} Z Y^{1/2} X^{1/2}}` with `τ, θ` raised to `+`, `ω` to `−`
(for `o = (τ, ω, θ)`: `ρ ≤ e^λ τ^{1/2} ω^{−1/2} θ ω^{−1/2} τ^{1/2}`), in `EReal`
(`+∞` when no `λ` works). For positive definite arguments it equals (6.41). -/
def deltaMax (o : Ordering) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) : EReal :=
  sInf {x : EReal | ∃ l : ℝ, x = (l : EReal) ∧
    (((Real.exp l : ℝ) : ℂ) • sandwichOp o τ ω θ 1 - ρ).PosSemidef}

/-- The tripartite information variance (E.23):
`V(ρ, τ, ω, θ) = Tr ρ [log ρ − log τ − log θ + log ω − Δ(ρ, τ, θ, ω)]²`. -/
def variance (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (θ : Matrix (B × C) (B × C) ℂ) : ℝ :=
  (ρ * (logOp ρ τ θ ω - ((delta ρ τ θ ω : ℝ) : ℂ) • (1 : Matrix (A × B × C) (A × B × C) ℂ)) ^ 2).trace.re

end RenyiCMI
