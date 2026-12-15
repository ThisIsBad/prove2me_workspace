import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P16

open QAlgorithms Filter

open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)

open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)

open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.13, (S12), with the constructed standard form on p.15, (S16):
κ is the base-two logarithm of the value of the concrete finite SDP. -/
theorem concrete_sdp_representation {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (rho : BipMat A B) (hrho : IsDensityMatrix rho) :
    kappaEntanglement rho = extendedLogTwo (kappaSdpValue rho) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P16

end

