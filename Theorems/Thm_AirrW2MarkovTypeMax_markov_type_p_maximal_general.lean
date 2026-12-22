import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem AirrW2MarkovTypeMax.markov_type_p_maximal_general (X : Type) [MetricSpace X] (p M : ℝ)
    (hp : 1 ≤ p) (hM : HasMarkovType X p M) :
    HasMaxMarkovType X p
      ((if p ≤ 2 then (88 * Real.exp 1 / 3) ^ (1 / p)
        else Real.sqrt (88 * Real.exp 1 / 3)) * M) := by sorry

