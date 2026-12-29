import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false


namespace NobaMAP2020.Local
theorem weightedCausalSliceContinuous (V k : ℝ→ℝ) (hV0 : ∀ y<0,V y=0)
    (hVm : Measurable V) (hVc : ContinuousOn V (Ici 0))
    (hk : Measurable k) (L : ℝ) (hL : 0 ≤ L) (hkL : ∀ y≥0, ‖k y‖ ≤ L)
    (A : Set ℝ) (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    ContinuousOn (fun x => ∫ z in A,k z*V (x-z)) (Ici 0) := by
  sorry
end NobaMAP2020.Local

