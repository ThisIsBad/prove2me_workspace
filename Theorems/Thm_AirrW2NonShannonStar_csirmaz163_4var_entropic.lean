import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem AirrW2NonShannonStar.csirmaz163_4var_entropic {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (μ : JointDist4 A B C D) :
    0 ≤ 8 * ingleton μ + 9 * I_AB_C μ + 9 * I_AC_B μ + 5 * I_BC_A μ := by sorry

