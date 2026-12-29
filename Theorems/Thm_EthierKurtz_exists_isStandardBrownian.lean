import Mathlib
import Definitions.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace EthierKurtz

theorem exists_isStandardBrownian (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ W : ℝ≥0 → Ω → SDEState d, IsStandardBrownian P W := by sorry

end EthierKurtz

