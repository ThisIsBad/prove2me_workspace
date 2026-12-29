import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P33

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

-- Exact accepted type constructors; local notation only reorders Word's arguments.

local notation "Word" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P58.Word r d)

local notation "Op" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P21.Op
    (QAlgorithms.Papers.Independent.Information100.P58.Word r d))

open QAlgorithms.Papers.Independent.Information100.P07 (support)

open QAlgorithms.Papers.Independent.Gap20.P01 (spechtMatrix)

/-- PDF pp.20–21 Fact19: full mu indices even on subgroup inputs;
the Fourier sum is unscaled and the d_mu/N! prefactor is retained. -/
theorem fact19 (d k : ℕ) (hd : 2 ≤ d) (b : Schur.Partition d (k+2)) :
    Schur.isotypicProjector b = ((sdim b:ℂ) / ((k+2).factorial:ℂ)) •
      ∑ a : Fin (k+2), ∑ i : Fin (sdim b), ∑ j : Fin (sdim b),
        spechtMatrix b (Equiv.swap a (Fin.last (k+1))) i j •
          (Schur.tensorPermutation d (k+2) (Equiv.swap a (Fin.last (k+1))) *
          fourierSubgroup b i j) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P33

end

