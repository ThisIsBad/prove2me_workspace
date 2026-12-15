import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P61

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P61

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

open QAlgorithms.Papers.Independent.Dependency50.P35 (supportRank)

open QAlgorithms.Papers.Independent.Bridge50.P40 (entropyInfinity)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

attribute [local instance] Classical.propDecidable

/-- PDF pp.7--8, (21)--(22) (displayed on p.8): exact finite harmonic-state
smooth spectral entropies, including delta=0 and n=1. -/
theorem harmonic_smooth_entropies (n : ℕ) (hn : 0 < n) (delta : ℝ)
    (hzero : 0 ≤ delta) (hone : delta < 1) :
    smoothZero (aliceDensity (harmonicState n)) delta =
      logTwo (finiteMin (harmonicTailCuts n delta) fun k => (k : ℝ)) ∧
    smoothInfinity (aliceDensity (harmonicState n)) delta =
      logTwo (harmonicSum n) + logTwo (finiteMax (harmonicHeadCuts n delta) fun k => (k : ℝ)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P61

end

