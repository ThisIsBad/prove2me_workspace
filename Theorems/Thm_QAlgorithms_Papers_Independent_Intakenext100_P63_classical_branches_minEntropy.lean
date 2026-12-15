import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P63

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P63

open QAlgorithms Filter

open QAlgorithms.Papers.Independent.Information100.P63 (Mat)

open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

open QAlgorithms.Papers.Independent.Information100.P71 (channelPower dilationMap SupportIncluded)

open QAlgorithms.Papers.Independent.Bridge50.P47 (SymmetricIndex universalSymmetricDilation)

open QAlgorithms.Learning (IsDistribution)

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.9, Remark 8: normalized classical branches, including zero-weight labels.
Smoothing uses half trace norm; the retained set has positive probability. -/
theorem classical_branches_minEntropy {A J : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (q : J → ℝ) (hq : IsDistribution q) (rho : J → Mat A)
    (hrho : ∀ j, IsDensityMatrix (rho j)) (eps delta : ℝ)
    (he : 0 ≤ eps) (hd0 : 0 ≤ delta) (hd1 : delta < 1)
    (T : Finset J) (hT : ∑ j ∈ Tᶜ, q j ≤ delta) :
    (sInf (Set.range (fun j => stateMinBits (rho j))) ≤ conditionalMinBits (qcBranchDensity q rho)) ∧
    (sInf {h | ∃ j ∈ T, h = traceSmoothStateMinBits eps (rho j)} ≤
      traceSmoothConditionalMinBits (eps + delta) (qcBranchDensity q rho)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P63

end

