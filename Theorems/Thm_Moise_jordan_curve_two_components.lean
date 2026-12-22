import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_Tame2D
namespace Moise

theorem jordan_curve_two_components
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V ∧ Disjoint U V ∧
      (Set.range γ)ᶜ = U ∪ V ∧ frontier U = Set.range γ ∧ frontier V = Set.range γ := by sorry

