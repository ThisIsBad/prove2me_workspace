import Mathlib
import Definitions.Def_SilverRateLB_pSil
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_aBeta

open SilverRateSC

theorem solution :
    ∃ C' : ℝ, 0 < C' ∧ ∀ β : ℝ, 0 < β → β ≤ 1 / 4 →
      8 ≤ aBeta β ∧ 1 < cBeta β ∧ cBeta β < 2 ∧
      |cBeta β - 1| ≤ C' * β ∧ |Real.log (aBeta β)| ≤ C' / β ∧
      |1 / pOf (cBeta β) - 1 / SilverRateLB.pSil| ≤ C' * β := by
  refine ⟨20, by norm_num, fun β hβ0 hβ => ?_⟩
  have hs1 : 1 ≤ Real.sqrt (1 + 2 * β) := Real.one_le_sqrt.mpr (by linarith)
  have hs2 : Real.sqrt (1 + 2 * β) ≤ 1 + β := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hc1 : 1 < cBeta β := by unfold cBeta; linarith
  have hc2 : cBeta β ≤ 1 + 2 * β := by unfold cBeta; linarith
  have ha8 : 8 ≤ aBeta β := by
    unfold aBeta
    have := Real.exp_pos ((Real.sqrt 2 * RBeta β - β) / β)
    linarith
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  refine ⟨ha8, hc1, by linarith, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    set E := (Real.sqrt 2 * RBeta β - β) / β with hE
    have hE0 : 0 ≤ E := by
      apply div_nonneg _ hβ0.le
      unfold RBeta; nlinarith
    have hE1 : E ≤ 2 / β := by
      apply div_le_div_of_nonneg_right _ hβ0.le
      unfold RBeta; nlinarith
    have he1 : 1 ≤ Real.exp E := Real.one_le_exp hE0
    have h1 : aBeta β ≤ 13 * Real.exp E := by
      unfold aBeta; rw [← hE]; nlinarith
    have h2 : Real.log (aBeta β) ≤ Real.log 13 + E := by
      calc Real.log (aBeta β) ≤ Real.log (13 * Real.exp E) :=
            Real.log_le_log (by linarith) h1
        _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h3 : Real.log 13 ≤ 12 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 13 by norm_num)
      linarith
    have h4 : (12 : ℝ) ≤ 12 / β := by
      rw [le_div_iff₀ hβ0]; nlinarith
    have h5 : (20:ℝ) / β = 12 / β + 2 / β + 6 / β := by ring
    have h6 : 0 < 6 / β := by positivity
    linarith
  · have hl2 : (1:ℝ)/2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    set x := Real.sqrt (1 + cBeta β)
    have hx1 : Real.sqrt 2 ≤ x := Real.sqrt_le_sqrt (by linarith)
    have hx2 : x - Real.sqrt 2 ≤ 2 * β := by
      have a1 : x ^ 2 = 1 + cBeta β := Real.sq_sqrt (by linarith)
      have a2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by linarith)
      nlinarith
    set A := Real.log (1 + x) with hA
    set B := Real.log (1 + Real.sqrt 2) with hB
    have hB2 : Real.log 2 ≤ B := Real.log_le_log (by norm_num) (by linarith)
    have hAB : B ≤ A := Real.log_le_log (by linarith) (by linarith)
    have hAB2 : A - B ≤ 2 * β := by
      rw [hA, hB, ← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    have hp1 : pOf (cBeta β) = A / Real.log 2 := by simp [pOf, Real.logb, hA, x]
    have hp2 : SilverRateLB.pSil = B / Real.log 2 := by simp [SilverRateLB.pSil, Real.logb, hB]
    have hApos : 0 < A := by linarith
    have hBpos : 0 < B := by linarith
    rw [hp1, hp2, one_div_div, one_div_div, abs_sub_comm]
    have : Real.log 2 / B - Real.log 2 / A = Real.log 2 / B * ((A - B) / A) := by
      field_simp
    rw [this, abs_of_nonneg (by have : 0 ≤ A - B := by linarith
                                positivity)]
    have h1 : Real.log 2 / B ≤ 1 := by rw [div_le_one hBpos]; exact hB2
    have h2 : (A - B) / A ≤ 4 * β := by
      rw [div_le_iff₀ hApos]; nlinarith
    calc _ ≤ 1 * (4 * β) := by
          apply mul_le_mul h1 h2 (by have : 0 ≤ A - B := by linarith
                                     positivity) (by norm_num)
      _ ≤ _ := by linarith
