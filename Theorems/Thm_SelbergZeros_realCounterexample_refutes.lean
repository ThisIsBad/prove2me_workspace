import Mathlib
import Definitions.Def_SelbergZeros_Defs

namespace SelbergZeros
open scoped ComplexConjugate
open Complex Set
noncomputable section
theorem realCounterexample_refutes (h : RealCounterexample) : ¬ SelbergGRH := by sorry
end
end SelbergZeros

