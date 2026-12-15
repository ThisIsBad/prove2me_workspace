import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open scoped Matrix ComplexOrder

namespace PetzFisher

/-- The linear mapping `𝕁^f_D = f(𝕃_D ℝ_D^{-1}) ℝ_D : Mₙ → Mₙ` (Petz–Ghinea, *Introduction to
quantum Fisher information*, arXiv:1008.2417v1, §1.2, p.7): "Let `D ∈ Mₙ` be a positive invertible
matrix. The linear mapping `𝕁^f_D : Mₙ → Mₙ` is defined by the formula `𝕁^f_D = f(𝕃_D ℝ_D^{-1}) ℝ_D`,
where `f : ℝ⁺ → ℝ⁺`, `𝕃_D(X) = DX` and `ℝ_D(X) = XD`."

**Formalization Note.** `Mₙ` is `Matrix I I ℂ` for a finite index type `I`. The functional calculus
of the commuting pair `𝕃_D`, `ℝ_D` is written in spectral-projector form: with `P_u` the spectral
projection of `D` for its distinct eigenvalue `u` (`Support50.P12.spec`, `QAlgorithms.spectralProjector`),
the operators `B ↦ P_u B P_v` decompose `Mₙ`, and on their ranges `𝕃_D ℝ_D^{-1}` acts as `u / v`
and `ℝ_D` as `v`. Hence `𝕁^f_D B = Σ_{u,v} v f(u/v) P_u B P_v`, the same form as the published
inverse `Bridge50.P31.inverseMetric` (with `(v f(u/v))^{-1}` there). Only the values of `f` on
`(0, ∞)` enter when `D` is positive definite. For a non-Hermitian `D` the spectrum `spec D` is empty
and the value is `0`; every statement of this mission assumes `D` positive definite. -/
noncomputable def JMap {I : Type} [Fintype I] [DecidableEq I] (f : ℝ → ℝ) (D B : Matrix I I ℂ) :
    Matrix I I ℂ :=
  ∑ u ∈ QAlgorithms.Papers.Independent.Support50.P12.spec D,
    ∑ v ∈ QAlgorithms.Papers.Independent.Support50.P12.spec D,
      (((v * f (u / v)) : ℝ) : ℂ) •
        (QAlgorithms.spectralProjector D u * B * QAlgorithms.spectralProjector D v)

end PetzFisher
