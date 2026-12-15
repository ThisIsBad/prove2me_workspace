import Mathlib
import Definitions.Def_DirectFidelity_State_Setting

namespace DirectFidelity.RandomState

open MeasureTheory

/-- The state space `ℂ^d` with its Euclidean (ℓ²) norm and inner product
`⟪φ, ψ⟫_ℂ = ∑ₓ conj (φ x) * ψ x` (conjugate-linear in the first slot, like `⟨φ|ψ⟩`). -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℂ (DirectFidelity.State.Q n)

/-- The Pauli expectation `⟨ψ|W_k|ψ⟩ = ⟪ψ, W_k ψ⟫_ℂ`. -/
noncomputable def pauliExp {n : ℕ} (k : DirectFidelity.State.P n) (ψ : E n) : ℂ :=
  inner ℂ ψ (Matrix.toEuclideanLin (DirectFidelity.State.W k) ψ)

/-- The uniform (normalized Haar / surface) probability measure on the unit sphere of `ℂ^d`,
regarded as the real `(2d-1)`-sphere: Mathlib's surface measure `toSphere` of an additive Haar
measure on `E n` (as a real vector space), divided by its total mass. -/
noncomputable def unifSphere (n : ℕ) : Measure (Metric.sphere (0 : E n) 1) :=
  ((Measure.addHaar : Measure (E n)).toSphere Set.univ)⁻¹ • (Measure.addHaar : Measure (E n)).toSphere

/-- `ε = √(9π³(log 2)c)` of Lemma 1. -/
noncomputable def epsC (c : ℝ) : ℝ := Real.sqrt (9 * Real.pi ^ 3 * Real.log 2 * c)

/-- `τ = √(72π³)` of Lemma 1. -/
noncomputable def tau : ℝ := Real.sqrt (72 * Real.pi ^ 3)

/-- The Levy-lemma constant `C₁ = 2/(9π³)` of (34) and (37). -/
noncomputable def C1 : ℝ := 2 / (9 * Real.pi ^ 3)

end DirectFidelity.RandomState
