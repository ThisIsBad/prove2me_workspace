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

/-- PDF p.22 Fact22: membership in the represented smaller permutation algebra;
no faithfulness of the group algebra is assumed. -/
theorem fact22 (d k : ℕ) (hd : 2 ≤ d) (A : Op d (k+3))
    (hA : A ∈ transposedSpan d (k+2)) :
    traceFinalQudits 1 A ∈ permutationSpan d (k+2) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P33

end

