import Mathlib

open Real

theorem solution
    (hB : ∀ x : ℝ, 11 < x → x ≤ 10 ^ 19 → |Chebyshev.psi x - x| ≤ (94 / 100) * Real.sqrt x)
    (hS : ∀ x : ℝ, 10 ^ 8 ≤ x →
      Chebyshev.psi x - Chebyshev.theta x <
        (1 + 147 / 10 ^ 9) * Real.sqrt x + (178 / 100) * x ^ ((1 : ℝ) / 3))
    (hK : ∀ x : ℝ, Real.exp 43 < x →
      |Chebyshev.theta x - x| ≤ (57184 / 1000) * x / (Real.log x) ^ 4)
    (x : ℝ) (h1 : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) - x| < 100 * x / (Real.log x) ^ 4 := by
  rw [← Chebyshev.theta_eq_sum_primesLE]
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hL4 : 0 < (Real.log x) ^ 4 := by positivity
  by_cases hbig : Real.exp 43 < x
  · have h := hK x hbig
    have : (57184 / 1000) * x / (Real.log x) ^ 4 < 100 * x / (Real.log x) ^ 4 := by
      apply div_lt_div_of_pos_right _ hL4; nlinarith
    linarith
  · push_neg at hbig
    have he : Real.exp 43 ≤ 10 ^ 19 := by
      have h43 : Real.exp 43 = Real.exp 1 ^ 43 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h43]
      have hlt : Real.exp 1 ^ 43 < (2.7182818286 : ℝ) ^ 43 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      have : (2.7182818286 : ℝ) ^ 43 ≤ 10 ^ 19 := by norm_num
      linarith
    have hB' := hB x (by linarith) (le_trans hbig he)
    have hS' := hS x h1
    have htp := Chebyshev.theta_le_psi x
    have hcube : x ^ ((1 : ℝ) / 3) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have key : |Chebyshev.theta x - x| < 4 * Real.sqrt x := by
      rw [abs_lt]; constructor
      · have := (abs_le.mp hB').1
        nlinarith
      · have := (abs_le.mp hB').2
        nlinarith
    -- s = x^(1/8)
    set s : ℝ := x ^ ((1 : ℝ) / 8) with hs_def
    have hs0 : 0 ≤ s := Real.rpow_nonneg hx0.le _
    have hs8 : s ^ 8 = x := by
      rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hs10 : 10 ≤ s := by
      by_contra hc
      push_neg at hc
      have : s ^ 8 < (10 : ℝ) ^ 8 := pow_lt_pow_left₀ hc hs0 (by norm_num)
      linarith
    have hsqrt : Real.sqrt x = s ^ 4 := by
      rw [← hs8, show s ^ 8 = (s ^ 4) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hlogx : Real.log x = 8 * Real.log s := by
      rw [← hs8, Real.log_pow]; norm_num
    have hlog10 : Real.log 10 < 2.3106 := by
      have h1000 : Real.log 1000 < Real.log 1024 := Real.log_lt_log (by norm_num) (by norm_num)
      have e1 : Real.log 1000 = 3 * Real.log 10 := by
        rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]; norm_num
      have e2 : Real.log 1024 = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hlogs : Real.log s ≤ s / 10 - 1 + Real.log 10 := by
      have hpos : 0 < s / 10 := by linarith
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by linarith) (by norm_num)] at h
      linarith
    have hLs : Real.log x ≤ 1.85 * s := by
      rw [hlogx]; nlinarith
    have hL4s : (Real.log x) ^ 4 ≤ (1.85 * s) ^ 4 :=
      pow_le_pow_left₀ hlogpos.le hLs 4
    rw [lt_div_iff₀ hL4]
    have habs0 : 0 ≤ |Chebyshev.theta x - x| := abs_nonneg _
    have hkey' : |Chebyshev.theta x - x| < 4 * s ^ 4 := by rw [← hsqrt]; exact key
    calc |Chebyshev.theta x - x| * Real.log x ^ 4
        ≤ |Chebyshev.theta x - x| * (1.85 * s) ^ 4 := mul_le_mul_of_nonneg_left hL4s habs0
      _ < 4 * s ^ 4 * (1.85 * s) ^ 4 := by
          apply mul_lt_mul_of_pos_right hkey'; positivity
      _ ≤ 100 * x := by
          rw [← hs8]; nlinarith [pow_nonneg hs0 8]
