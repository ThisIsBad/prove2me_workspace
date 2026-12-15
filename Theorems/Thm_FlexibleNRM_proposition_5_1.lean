import Mathlib
import Definitions.Def_FlexibleNRM_Substitutable
import Definitions.Def_FlexibleNRM_maxResources
import Definitions.Def_FlexibleNRM_IsCalibration
import Definitions.Def_FlexibleNRM_zLP

namespace FlexibleNRM

/-- **Proposition 5.1 (Optimal Performance Benchmark).** With `γ̂` computed through (4)–(6),
`(1 + θL) ∑_j ∑_{p ∈ R_j} γ̂_jp1 ≥ Z*_LP`.

Zhu, Topaloglu, manuscript of November 16, 2022, Proposition 5.1, p.14. -/
theorem proposition_5_1 {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    {θ : ℝ} (hθ : 1 ≤ θ) {γ : Fin n → Fin r → ℕ → ℝ} {phat : Fin n → ℕ → Fin r}
    {Shat : ℕ → Finset (Fin n)} (hcal : IsCalibration N θ γ phat Shat) :
    zLP N ≤ (1 + θ * (maxResources N : ℝ)) * ∑ j, ∑ p ∈ N.R j, γ j p 1 := by sorry

end FlexibleNRM

