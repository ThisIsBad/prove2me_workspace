import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Corollary 12, PDF p.6: exact asymptotic rate region for uniform-on-input channel
simulation with noiseless passive feedback. The two suprema may use different input laws;
expressing each constraint for every law avoids any assumption of a common maximizer. -/
theorem corollary12 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] (w : A → B → ℝ) (hw : IsStochastic w)
    (error communication randomness : ℝ) (he : 0 ≤ error) (he1 : error < 1)
    (hr : 0 ≤ communication) (hc : 0 ≤ randomness) :
    FeedbackRates w error communication randomness ↔
      ((∀ p : A → ℝ, IsLaw p → sourceInformationBits p w ≤ communication) ∧
       (∀ p : A → ℝ, IsLaw p → shannon (sourceOutputMarginal p w) ≤ communication + randomness)) := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

