import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P12

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Bridge50.P12

open QAlgorithms.Papers.Independent.Information100.P54 (relativeEntropyBits)

/-- PDF p.17, Proposition S16, S64: AA':BB' subadditivity. No monotonicity
assertion is part of this statement. -/
theorem measurementDiscord_subadditive {A B A2 B2 : Type}
    [Fintype A] [Fintype B] [Fintype A2] [Fintype B2]
    [DecidableEq A] [DecidableEq B] [DecidableEq A2] [DecidableEq B2]
    [Nonempty A] [Nonempty B] [Nonempty A2] [Nonempty B2]
    (rho : Matrix (A × B) (A × B) ℂ) (sigma : Matrix (A2 × B2) (A2 × B2) ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) :
    measurementDiscord (groupedBipartiteProduct rho sigma) ≤
      measurementDiscord rho + measurementDiscord sigma := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P12

end

