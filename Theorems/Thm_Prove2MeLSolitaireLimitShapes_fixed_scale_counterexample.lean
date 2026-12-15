import Definitions.Def_Prove2MeLSolitaireLimitShapes

open Prove2MeLSolitaireLimitShapes

open scoped BigOperators

theorem Prove2MeLSolitaireLimitShapes.fixed_scale_counterexample :
    (∀ n : ℕ, 3 ≤ n → Recurrent (layers n) n [n] ∧ StableReference (layers n) n (reference n)) ∧
    ∀ x : ℝ, 0 < x →
      Filter.Tendsto (fun n : ℕ => profile 1 (reference n) x) Filter.atTop
        (nhds (if x < 1 then 3/4 else if x < 2 then 1/4 else 0)) ∧
      Filter.Tendsto (fun n : ℕ => profile 1 [n] x) Filter.atTop
        (nhds (if x < 1 then 1 else 0)) := by sorry

