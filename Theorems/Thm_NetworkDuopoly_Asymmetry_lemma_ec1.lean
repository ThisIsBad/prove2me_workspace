import Definitions.Def_NetworkDuopoly_Asymmetry_bestResponse
import Definitions.Def_NetworkDuopoly_Asymmetry_stationaryCurve

namespace NetworkDuopoly.Asymmetry

/- Imported declaration bodies (verbatim), included for standalone audit.
namespace AdvanceSales.Pricing
noncomputable def lambertW (a : ℝ) : ℝ :=
  by classical exact if h : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = a then Classical.choose h else 0
end AdvanceSales.Pricing

noncomputable def revenue (α γ x y : ℝ) : EReal :=
  if x = 0 then 0
  else if 0 < x ∧ x + y < 1 then
    ((x * (α + γ * x / 2 - Real.log x + Real.log (1 - x - y)) : ℝ) : EReal)
  else ⊥

def bestResponse (α γ y : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, revenue α γ u y ≤ revenue α γ x y}

def IsEquilibrium (α γ x y : ℝ) : Prop :=
  x ∈ bestResponse α γ y ∧ y ∈ bestResponse α γ x

noncomputable def h (t : ℝ) : ℝ := t + Real.log t

noncomputable def H (t : ℝ) : ℝ := AdvanceSales.Pricing.lambertW (Real.exp t)

noncomputable def stationaryCurve (α γ x : ℝ) : ℝ :=
  1 - x - x / H (α - 1 + γ * x)
-/

theorem lemma_ec1 (α γ : ℝ) (hγ : 0 < γ) :
    ((∀ t : ℝ, 0 < H t) ∧
      (∀ t : ℝ, h (H t) = t) ∧
      (∀ t : ℝ, 0 < t → H (h t) = t) ∧
      StrictMonoOn h (Set.Ioi 0) ∧ StrictMono H ∧
      (∀ t : ℝ, 0 < t → HasDerivAt h (1 / t + 1) t) ∧
      (∀ t : ℝ, HasDerivAt H (H t / (1 + H t)) t) ∧
      (∀ t : ℝ, t < 1 → t < H t) ∧
      (∀ t : ℝ, 1 < t → H t < t)) ∧
    (ConcaveOn ℝ (Set.Ioo 0 ((3 - Real.sqrt 5) / 4))
        (fun x : ℝ => h (x / (1 - 2 * x))) ∧
      ConvexOn ℝ (Set.Ioo ((3 - Real.sqrt 5) / 4) (1 / 2))
        (fun x : ℝ => h (x / (1 - 2 * x)))) ∧
    (stationaryCurve α γ 0 = 1 ∧
      (bestResponse α γ 0).Nonempty ∧
      ∀ y ∈ bestResponse α γ 0, y < 1) ∧
    ((∀ x : ℝ, 0 ≤ x →
        HasDerivAt (stationaryCurve α γ)
          (-1 - (1 - γ * x / (H (α - 1 + γ * x) + 1)) /
            H (α - 1 + γ * x)) x) ∧
      ∀ x : ℝ, 0 ≤ x →
        (deriv (stationaryCurve α γ) x < -1 ↔ x < (Real.exp α + 1) / γ) ∧
        (deriv (stationaryCurve α γ) x = -1 ↔ x = (Real.exp α + 1) / γ) ∧
        (-1 < deriv (stationaryCurve α γ) x ↔ (Real.exp α + 1) / γ < x)) ∧
    (StrictMonoOn (deriv (stationaryCurve α γ))
        (Set.Ico 0 ((Real.exp α + 1) / γ)) ∧
      (∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ (deriv (stationaryCurve α γ)) x) ∧
      ∃! x : ℝ, 0 ≤ x ∧ deriv (deriv (stationaryCurve α γ)) x = 0) := by sorry

end NetworkDuopoly.Asymmetry

