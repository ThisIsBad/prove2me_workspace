import Mathlib
import Definitions.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.Def_QubitPhaseEst_phaseShift

open scoped Matrix

namespace QubitPhaseEst

/-- **The periodicized variance cost** `v(φ) = 4 sin²(φ/2)`, arXiv:quant-ph/0411133v3, Sec. II,
Eq. (6), p. 2. -/
noncomputable def vCost (φ : ℝ) : ℝ :=
  4 * Real.sin (φ / 2) ^ 2

/-- **The Uhlmann infidelity cost** `C(φ) = 1 − F(φ)` of arXiv:quant-ph/0411133v3, Sec. II, Eq. (7),
p. 2, with `F(φ) = [Tr √(√(u_φ ρ u_φ†) ρ √(u_φ ρ u_φ†))]²`, between the one-qubit state `ρ` and its
phase-shifted copy.

**Formalization Note.** The root fidelity is the published `QAlgorithms.rootFidelity`, which is
`Tr √(√σ₁ σ₂ √σ₁)` with `σ₁ = u_φ ρ u_φ†`, `σ₂ = ρ`; it is squared here. The arguments are positive
semidefinite for every state `ρ`, so `cfc` is not at a junk value. -/
noncomputable def infidCost (ρ : Matrix (Fin 2) (Fin 2) ℂ) (φ : ℝ) : ℝ :=
  1 - QAlgorithms.rootFidelity (oneQubitShift φ * ρ * (oneQubitShift φ)ᴴ) ρ ^ 2

end QubitPhaseEst
