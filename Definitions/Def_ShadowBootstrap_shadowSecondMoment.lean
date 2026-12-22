import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

open ClassicalShadow.Linear

namespace ShadowBootstrap

/-- Cho, Kim, *Shadow bootstrapping: Nearly minimal-setting pure-state tomography with shallow
Clifford measurements*, arXiv:2611.06073 (version of November 2, 2026, sha256 34fab758…),
Lemma 3.7, Eq. (7), p.10: the second moment of the shadow estimator,
`E ρ̂² = E_{U, b} [M⁻¹(U†|b⟩⟨b|U)²] = Σ_i w_i Σ_b ⟨b|U_i ρ U_i†|b⟩ ρ̂_{i,b}²`, where the record
`(U_i, b)` is drawn by sampling `U_i ∼ E` and measuring the state `ρ` in the rotated basis.

**Formalization Note** The shadow `ρ̂_{i,b}` is the published
`ClassicalShadow.Linear.shadow E (i, b) = M⁻¹(U_i†|b⟩⟨b|U_i)` and the outcome probability the
published `snapProb E ρ (i, b) = w_i ⟨b|U_i ρ U_i†|b⟩`; `M⁻¹` is `Ring.inverse`, so statements
assume or prove `IsUnit (measChannel E)`. -/
noncomputable def shadowSecondMoment {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (ρ : Op n) : Op n :=
  ∑ ω, ((snapProb E ρ ω : ℝ) : ℂ) • (shadow E ω * shadow E ω)

end ShadowBootstrap
