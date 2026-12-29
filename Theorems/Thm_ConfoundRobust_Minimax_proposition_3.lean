import Mathlib
import Definitions.Def_ConfoundRobust_Minimax_Setting

open MeasureTheory

namespace ConfoundRobust.Minimax

theorem proposition_3 {𝒳 : Type} [MeasurableSpace 𝒳] (m : ℕ) (hm : 2 ≤ m)
    (μ : Measure (Obs 𝒳 m)) [IsProbabilityMeasure μ]
    (e : Fin m → 𝒳 → ℝ) (he : IsNominalPropensity μ e) (ν : ℝ) (hν : 0 < ν)
    (heν : ∀ t x, ν ≤ e t x) (he1 : ∀ t x, e t x ≤ 1)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ᵐ z ∂μ, |z.2.2| ≤ B)
    (Γ : ℝ) (hΓ : 1 ≤ Γ)
    (π0 : 𝒳 → Fin m → ℝ) (hπ0 : IsPolicy π0)
    (π : 𝒳 → Fin m → ℝ) (hπ : IsPolicy π) :
    worstRegret μ π π0 (WSet Γ e) =
        ∑ t, sSup ((fun W => regretT μ π π0 W t) '' WbarSet Γ e π π0) ∧
      ∀ (n : ℕ) (ω : Fin n → Obs 𝒳 m),
        sWorstRegret ω π π0 (WSetN Γ e ω) =
          ∑ t, sSup ((fun w => sRegretT ω π π0 w t) '' WbarSetN Γ e π π0 ω) := by sorry

end ConfoundRobust.Minimax

