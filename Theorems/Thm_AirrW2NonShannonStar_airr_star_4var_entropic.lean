import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem AirrW2NonShannonStar.airr_star_4var_entropic {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (μ : JointDist4 A B C D) :
    0 ≤ 5 * ingleton μ + I_AB_C μ + 3 * I_AB_D μ + 2 * I_AC_B μ + 2 * I_BC_A μ +
        3 * I_AD_B μ + 3 * I_BD_A μ := by sorry

