import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Remark 10, PDF p.5: quantitative small-error refinement and noiseless passive feedback.
The constant and threshold are uniform in 0 < lambda <= 1/2; no lambda-dependent seed bound
is invented. The source's supporting tail (10) has a counterexample (see moderation ledger);
this statement retains the expressly stated resource claim without assuming that tail. -/
theorem remark10 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (w : A → B → ℝ)
    (hp : IsLaw p) (hw : IsStochastic w) (width : ℝ) (hd : 0 < width) :
    ∃ k : ℝ, 0 < k ∧ ∃ threshold : ℕ,
      ∀ error : ℝ, 0 < error → error ≤ 1 / 2 → ∀ n ≥ threshold, 0 < n →
        ∃ c : SharedCode A B n, c.Uniform ∧ c.PassiveFeedback ∧
          Real.logb 2 (c.size : ℝ) ≤
            n * sourceInformationBits p w + k * (-Real.logb 2 error) * Real.sqrt n ∧
          sourceAverageBlockError p w c.output ≤ error ∧
          ∀ x, VarianceTypicalWord p width x → tv (wordChannel w x) (c.output x) ≤ error := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

