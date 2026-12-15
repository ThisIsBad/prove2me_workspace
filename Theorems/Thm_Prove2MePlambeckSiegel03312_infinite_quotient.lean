import Definitions.Def_Prove2MePlambeckSiegel03312

open Prove2MePlambeckSiegel03312

open scoped BigOperators

theorem Prove2MePlambeckSiegel03312.infinite_quotient (i j : ℕ) (hij : i < j) :
    winning [heap i,heap i,heap i+1] ∧ ¬ winning [heap i,heap i,heap j+1] ∧
    ¬ equivalent [heap i+1] [heap j+1] := by sorry

