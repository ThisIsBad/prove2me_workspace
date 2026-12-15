import Definitions.Def_AdvanceSales_Pricing_Setting

namespace NetworkDuopoly.Asymmetry

/- Imported declaration bodies (verbatim), included for standalone audit.
namespace AdvanceSales.Pricing
noncomputable def lambertW (a : ℝ) : ℝ :=
  by classical exact if h : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = a then Classical.choose h else 0
end AdvanceSales.Pricing
-/

noncomputable def h (t : ℝ) : ℝ := t + Real.log t

noncomputable def H (t : ℝ) : ℝ := AdvanceSales.Pricing.lambertW (Real.exp t)

noncomputable def stationaryCurve (α γ x : ℝ) : ℝ :=
  1 - x - x / H (α - 1 + γ * x)

end NetworkDuopoly.Asymmetry
