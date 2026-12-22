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

theorem AirrW2MarkovTypeMax.markov_type_2_implies_maximal_exists :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X : Type) [MetricSpace X] (M : ℝ),
        HasMarkovType X 2 M → HasMaxMarkovType X 2 (K * M) := by sorry

