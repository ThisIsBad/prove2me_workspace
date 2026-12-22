import Definitions.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Mathlib.Computability.TuringMachine.Computable

open Turing Turing.MultiTapeTM

theorem Turing.MultiTapeTM.computableInPolyTime_to_tm2 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (h : ComputableInPolyTime f encIn encOut) :
    Nonempty (TM2ComputableInPolyTime encIn encOut f) := by sorry

