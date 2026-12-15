import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P33

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P33

open scoped BigOperators ENNReal

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity rankOne)

open QAlgorithms.Papers.Independent.Dependency50.P39 (coherentCoefficient)

open QAlgorithms.Papers.Independent.Support50.P48 (vacuumAmplitude)

open QAlgorithms.Papers.Independent.Next46.P32 (FockPOVM realFockTracePair)

open QAlgorithms.Papers.Independent.Dependency50.P34
  (TwoModeFock fockKet photonMean)

open QAlgorithms.Papers.Independent.Frontier18.P14
  (coherentPair coherentPairCoefficients)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.5, Fig.3 and (21): construct the localized single-photon resend mixture
and evaluate its intrinsic monitor response on any illuminated tested pair.
Both within-decoy and cross-boundary pairs are covered. Trusted dark counts and
the unquantified first-order count-preservation assertion are separate. -/
theorem interceptResendMonitoring (n : ℕ) (w : Fin n → Fin 3) (x : ℝ) (hx : 0 < x) :
    IsDensity (interceptResend w x) ∧
    ∀ i j : Fin n × Bool, i ≠ j → sourceOccupation w i = 1 → sourceOccupation w j = 1 →
      FinitePairMoments (interceptResend w x) i j ∧
      monitorFlux (interceptResend w x) i j 0 = (1 - Real.exp (-x)) / 2 ∧
      monitorFlux (interceptResend w x) i j 1 = (1 - Real.exp (-x)) / 2 ∧
      0 < monitorFlux (interceptResend w x) i j 0 + monitorFlux (interceptResend w x) i j 1 ∧
      opticalVisibility (interceptResend w x) i j = 0 := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P33

end

