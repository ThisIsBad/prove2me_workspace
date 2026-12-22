import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Theorem 21, PDF pp.10–11: quantum fixed-error strong converse.
SOURCE CORRECTION: insert log_2 before M. The printed display omits log, although p.10
defines M as dim C, p.11 proves an exponential dimension bound, and Question 24 includes log.
The p.11 success-prefactor inversion is also a proof typo and is not assumed here. -/
theorem theorem21 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (rho : A → Matrix B B ℂ)
    (hp : IsLaw p) (hrho : ∀ a, QAlgorithms.IsDensityMatrix (rho a))
    (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    labelInformation p rho ≤ Filter.liminf (quantumSizeRate p rho error) atTop := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

