import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P56

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

open MeasureTheory Filter

namespace QAlgorithms.Papers.Independent.Intake100.P56

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Finite matrix-valued decoders use the Borel measurable space of their usual
entrywise topology. This supplies the measurable codomains in all code fields. -/
local instance (I J : Type) : MeasurableSpace (Matrix I J ℂ) := borel _

variable {A B E S : Type} [Fintype A] [Fintype B] [Fintype E]

variable [DecidableEq A] [DecidableEq B] [DecidableEq E] [MeasurableSpace S]

/-- Fig.2, PDF p.3 (explained on p.2): exact, public-label-dependent recovery
with a single receiver-held Bell half. Dimension one is included. -/
theorem entanglementReversal (d : ℕ) (hd : 0 < d) (s : RocketLabel d)
    (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : IsDensityMatrix rho) :
    rocketRecovery d s (rocketAssistedOutput d hd s rho) = rho := by sorry

end QAlgorithms.Papers.Independent.Intake100.P56

end

