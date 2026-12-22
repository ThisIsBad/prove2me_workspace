import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Theorem 11, PDF pp.5–6: both lower bounds hold for the SAME feedback code, even
for nonuniform independent seed laws. The positive exponential signs are those in the
printed theorem; the opposite sign in the final proof line on p.6 is a source typo. -/
theorem theorem11 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (p : A → ℝ) (w : A → B → ℝ)
    (hp : IsLaw p) (hw : IsStochastic w) (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    ∃ k : ℝ, 0 < k ∧ ∃ threshold : ℕ, ∀ n ≥ threshold, 0 < n →
      ∀ c : SharedCode A B n, c.PassiveFeedback → sourceAverageBlockError p w c.output ≤ error →
        n * sourceInformationBits p w - k * Real.sqrt n ≤ Real.logb 2 (c.size : ℝ) ∧
        n * shannon (sourceOutputMarginal p w) - k * Real.sqrt n ≤
          Real.logb 2 ((c.seeds : ℝ) * c.size) := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

