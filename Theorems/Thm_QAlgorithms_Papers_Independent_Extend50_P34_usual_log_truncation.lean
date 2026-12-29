import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P34

noncomputable section

open scoped Matrix BigOperators

open MeasureTheory

namespace QAlgorithms.Papers.Independent.Extend50.P34

attribute [local instance] Classical.propDecidable

-- Reuse exact pinned definitions; these are imports, not local declarations.

open QAlgorithms.Papers.Independent.Support50.P38 (tv wordMass)

open QAlgorithms.Papers.Independent.Advance50.P28 (counts)

/-- Lemma 5.3, arXiv:1501.05028v1, PDF p.46. Summability excludes the default tsum value on divergent input. Usual event and omega≤sqrt(r) are retained. -/
theorem usual_log_truncation
    (r n C : ℕ) (omega : ℝ) (hregime : RankRegime r n omega)
    (lambda : YoungDiagram) (hsize : lambda.card = n) (husual : Usual r omega lambda)
    (hC : 3*Real.log (10*r)/Real.log (omega/10) ≤ (C : ℝ)) :
    Summable (fun k : ℕ => if 2 ≤ k then
      (-1 : ℝ)^k * starPower k lambda / ((k : ℝ)*((r : ℝ)+1/2)^k) else 0) ∧
    |logInfinite r lambda - logObservable r C lambda| ≤ 201/omega^3 := by sorry

end QAlgorithms.Papers.Independent.Extend50.P34

end

