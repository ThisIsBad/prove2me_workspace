import Mathlib
import Definitions.Def_TwoWayCVQKD_cloner
import Definitions.Def_TwoWayCVQKD_aliceVar
import Definitions.Def_TwoWayCVQKD_OneWaySrc

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7: quadrature `k` of the
entangling cloner of the one-way attack. Its input is Alice's signal `Q̂_A = Q_A + Q̂_A|Q_A`
(`P̂_A = P_A + P̂_A|P_A`) and Eve's mode `E`. The outputs are the modes `B` and `E'`. -/
noncomputable def oneWayCloner (T : ℝ) (k : Fin 2) : (OneWaySrc → ℝ) × (OneWaySrc → ℝ) :=
  cloner T (aliceVar k + Pi.single (Sum.inr (Sum.inl (0, k))) 1)
    (Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1)

end TwoWayCVQKD
