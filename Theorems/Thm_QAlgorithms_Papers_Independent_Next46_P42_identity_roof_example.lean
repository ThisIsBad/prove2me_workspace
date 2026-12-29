import Definitions.Def_QAlgorithms_Papers_Independent_Next46_P42

noncomputable section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState IsDensity IsBarycenter IsTraceClassChannel traceSize traceClosure
    productCoeff IsSeparable)

open QAlgorithms.Papers.Independent.Frontier18.P01
  (Channel IsPositive TraceOperatorLE RankAtMost SpectralPresentation spectralTruncation
    convexOperatorMixture traceSecond traceFirst channelTensorAction boundedConjugation)

open QAlgorithms.Papers.Independent.Frontier18.P07
  (GeneralizedEnsemble HasAverage HasFiniteSupport pureStates extendedEntropyNats
    extendedRelativeEntropyNats relativeIntegral finiteEnsembleCapacity stateChi)

open QAlgorithms.Papers.Independent.Claimed50.P13
  (PositiveObservable closedFormExpectation)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Next46.P42

variable {I J K L : Type}

/-- PDF pp.9–10: identity-channel roof zero everywhere, with infinite-entropy
states exhibiting a strict gap in every infinite-dimensional system. -/
theorem identity_roof_example [Countable I] [Nonempty I]
    :
    (∀ rho : State I, entropyRoof id rho.coefficients = 0) ∧
    (∀ rho : State I, extendedEntropyNats rho.coefficients = ⊤ →
      finiteHull id rho.coefficients = ⊤) ∧
    (Infinite I →
      (∃ rho : State I, extendedEntropyNats rho.coefficients = ⊤ ∧
        entropyRoof id rho.coefficients < finiteHull id rho.coefficients) ∧
      ¬ LowerSemicontinuous (fun rho : State I => finiteHull id rho.coefficients)) := by sorry

end QAlgorithms.Papers.Independent.Next46.P42

end

