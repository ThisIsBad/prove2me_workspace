import Definitions.Def_Prove2MeLiang03123

open Prove2MeLiang03123

open scoped BigOperators

theorem Prove2MeLiang03123.bulk_outcome (x y : ℕ) (hm : 13 ≤ min x y) :
    ¬ winning [1,2,x,y] ↔
      0 < max x y-min x y ∧ LosesPair (min x y) (max x y-min x y) := by sorry

