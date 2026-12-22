import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- PDF pp.2–4: the weak converse still holds for arbitrary independent shared seed laws.
The vanishing correction f-tilde is uniform over source laws and channels on the fixed
alphabets, as in the entropy-continuity bound f to which the source refers. -/
theorem commonRandomness_lowerBound {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    ∃ f : ℝ → ℝ, Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ (p : A → ℝ) (w : A → B → ℝ), IsLaw p → IsStochastic w →
        ∀ error : ℝ, 0 < error → error < 1 → ∀ n : ℕ, 0 < n →
          ∀ c : SharedCode A B n, sourceAverageBlockError p w c.output ≤ error →
            n * (sourceInformationBits p w - f error) ≤ Real.logb 2 (c.size : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

