import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

open QAlgorithms.Papers.Independent.Intakenext100.P23
open QAlgorithms.Papers.Independent.Information100.P37 (quadratic)

/-- the additive character `exp (2 π i j / n)` -/
def ee (n : ℕ) (j : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))

theorem ee_add (n : ℕ) (i j : ℤ) : ee n (i + j) = ee n i * ee n j := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_zero (n : ℕ) : ee n 0 = 1 := by simp [ee]

theorem ee_ne (n : ℕ) (j : ℤ) : ee n j ≠ 0 := Complex.exp_ne_zero _

theorem ee_neg (n : ℕ) (j : ℤ) : ee n (-j) = (ee n j)⁻¹ := by
  unfold ee; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem ee_mul_nat (n : ℕ) (j : ℤ) (k : ℕ) : ee n (j * k) = ee n j ^ k := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ee_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j = 1 ↔ (n : ℤ) ∣ j := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : (j : ℂ) = n * m := by
      field_simp at hm
      have h2 := mul_left_cancel₀ hpi (show 2 * Real.pi * Complex.I * (j : ℂ) = 2 * Real.pi * Complex.I * (n * m) by
        linear_combination 2 * Real.pi * Complex.I * hm)
      exact h2
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; field_simp

theorem ee_sum {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ k : Fin (n - 1), ee n (j * ((k.val + 1 : ℕ) : ℤ)) = (if (n : ℤ) ∣ j then (n : ℂ) else 0) - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have h1 : ∑ k ∈ Finset.range (d + 1), ee (d+1) j ^ k = if ((d + 1 : ℕ) : ℤ) ∣ j then ((d + 1 : ℕ) : ℂ) else 0 := by
    by_cases h : ((d + 1 : ℕ) : ℤ) ∣ j
    · rw [if_pos h, (ee_eq_one_iff hn j).2 h]; simp
    · rw [if_neg h]
      have h2 : ee (d+1) j ≠ 1 := fun h' => h ((ee_eq_one_iff hn j).1 h')
      rw [geom_sum_eq h2, ← ee_mul_nat, (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)]
      simp
  rw [← h1, Finset.sum_range_succ', pow_zero, add_sub_cancel_right, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ee_mul_nat]

/-- coefficients -/
def sk (n : ℕ) (k : Fin (n - 1)) : ℝ := Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))

theorem sk_pos (n : ℕ) (k : Fin (n - 1)) : 0 < sk n k := by
  have hk := k.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((k.val + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : k.val + 1 < n)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left h1 Real.pi_pos

theorem sk_sq (n : ℕ) (k : Fin (n - 1)) :
    (4 * (sk n k : ℂ) ^ 2) = (1 - ee n ((k.val + 1 : ℕ) : ℤ)) * (1 - ee n (-((k.val + 1 : ℕ) : ℤ))) := by
  have hk := k.isLt
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set x : ℂ := Real.pi * ((k.val + 1 : ℕ) : ℂ) / n with hx
  have h1 : (sk n k : ℂ) = Complex.sin x := by
    unfold sk; rw [Complex.ofReal_sin]; congr 1; rw [hx]; push_cast; ring
  have h2 : ee n ((k.val + 1 : ℕ) : ℤ) = Complex.exp (x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h3 : ee n (-((k.val + 1 : ℕ) : ℤ)) = Complex.exp (-x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h4 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1, h2, h3, Complex.sin]
  generalize Complex.exp (x * Complex.I) = A at *
  generalize Complex.exp (-x * Complex.I) = B at *
  have : ((B - A) * Complex.I / 2) ^ 2 = -(B - A) ^ 2 / 4 := by
    rw [div_pow, mul_pow, Complex.I_sq]; ring
  rw [this]
  linear_combination (- 1 - A * B) * h4 + 2 * h4

theorem ee_pow_n' {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j ^ n = 1 := by
  rw [← ee_mul_nat]; exact (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)

theorem idx_not_dvd' {n : ℕ} (i : Fin (n - 1)) : ¬ ((n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := by
  have hi := i.isLt
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast <;> omega)
  push_cast at this; omega

theorem sin_sq_ee {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    (4 * (Real.sin (Real.pi * (j : ℝ) / n) : ℂ) ^ 2) = (1 - ee n j) * (1 - ee n (-j)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set x : ℂ := Real.pi * (j : ℂ) / n with hx
  have h1 : (Real.sin (Real.pi * (j : ℝ) / n) : ℂ) = Complex.sin x := by
    rw [Complex.ofReal_sin]; congr 1; rw [hx]; push_cast; ring
  have h2 : ee n j = Complex.exp (x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h3 : ee n (-j) = Complex.exp (-x * Complex.I) ^ 2 := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; rw [hx]; push_cast; ring
  have h4 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1, h2, h3, Complex.sin]
  generalize Complex.exp (x * Complex.I) = A at *
  generalize Complex.exp (-x * Complex.I) = B at *
  have : ((B - A) * Complex.I / 2) ^ 2 = -(B - A) ^ 2 / 4 := by
    rw [div_pow, mul_pow, Complex.I_sq]; ring
  rw [this]
  linear_combination (- 1 - A * B) * h4 + 2 * h4

theorem block_sum {N ell a : ℕ} (h : a + ell ≤ N) (x : ℂ) :
    ∑ j : Fin N, (if a ≤ j.val ∧ j.val < a + ell then x ^ j.val else 0) = x ^ a * ∑ i ∈ Finset.range ell, x ^ i := by
  rw [← Finset.sum_range (fun j => if a ≤ j ∧ j < a + ell then x ^ j else 0), ← Finset.sum_filter]
  have : (Finset.range N).filter (fun j => a ≤ j ∧ j < a + ell) = Finset.Ico a (a + ell) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Finset.mul_sum, add_tsub_cancel_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]

theorem block_quad {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) (a : Fin (n - ell)) (s : Bool) (k : Fin (n - 1)) :
    quadratic (cosineMatrix n (k.val + 1) (n - 1)) (fun j => (windingBlock n ell a.val s j : ℝ)) =
      (Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * (ell : ℝ) / (n : ℝ)) /
        Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2 := by
  have ha := a.isLt
  have hn : 1 ≤ n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs := sk_pos n k
  set K : ℤ := ((k.val + 1 : ℕ) : ℤ) with hK
  set c : ℂ := if s then 1 else -1 with hc
  have hcc : c * c = 1 := by cases s <;> simp [hc]
  let v : Fin (n - 1) → ℝ := fun j => (windingBlock n ell a.val s j : ℝ)
  -- Fourier transforms
  have hP : ∀ J : ℤ, ∑ j : Fin (n - 1), (v j : ℂ) * ee n (J * (j.val : ℤ)) = c * (ee n J ^ a.val * ∑ i ∈ Finset.range ell, ee n J ^ i) := by
    intro J
    rw [← block_sum (N := n - 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ee_mul_nat]
    simp only [v, windingBlock]
    split_ifs with h3 h4 <;> simp [hc, *]
  have hq : ((quadratic (cosineMatrix n (k.val + 1) (n - 1)) v : ℝ) : ℂ) =
      (∑ j : Fin (n - 1), (v j : ℂ) * ee n (K * (j.val : ℤ))) * (∑ j : Fin (n - 1), (v j : ℂ) * ee n ((-K) * (j.val : ℤ))) := by
    have hre : ∀ J : ℤ, ∀ j : Fin (n - 1), ee n (J * (j.val : ℤ)) = Complex.exp (((2 * Real.pi * (J : ℝ) / n * (j.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro J j; unfold ee; congr 1; push_cast; ring
    have e1 : ∑ j : Fin (n - 1), (v j : ℂ) * ee n (K * (j.val : ℤ)) =
        ((∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) +
        ((∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre, Complex.exp_mul_I]; push_cast; ring
    have e2 : ∑ j : Fin (n - 1), (v j : ℂ) * ee n ((-K) * (j.val : ℤ)) =
        ((∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) -
        ((∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show 2 * Real.pi * ((-K : ℤ) : ℝ) / n * (j.val : ℝ) = -(2 * Real.pi * (K : ℝ) / n * (j.val : ℝ)) by push_cast; ring,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have e3 : quadratic (cosineMatrix n (k.val + 1) (n - 1)) v =
        (∑ j : Fin (n - 1), v j * Real.cos (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ))) ^ 2 +
        (∑ j : Fin (n - 1), v j * Real.sin (2 * Real.pi * (K : ℝ) / n * (j.val : ℝ))) ^ 2 := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      unfold quadratic
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold cosineMatrix
      rw [mul_sub, Real.cos_sub, hK]; push_cast; ring
    rw [e1, e2, e3]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  have hg : ∀ J : ℤ, (1 - ee n J) * ∑ i ∈ Finset.range ell, ee n J ^ i = 1 - ee n (J * ell) := by
    intro J; rw [mul_neg_geom_sum, ee_mul_nat]
  have hprod : ee n K ^ a.val * ee n (-K) ^ a.val = 1 := by
    rw [← mul_pow, ← ee_add, add_neg_cancel, ee_zero, one_pow]
  have hs1 := sin_sq_ee hn K
  have hs2 := sin_sq_ee hn (K * ell)
  have hfin : ((quadratic (cosineMatrix n (k.val + 1) (n - 1)) v * Real.sin (Real.pi * (K : ℝ) / n) ^ 2 : ℝ) : ℂ) =
      ((Real.sin (Real.pi * ((K * ell : ℤ) : ℝ) / n) ^ 2 : ℝ) : ℂ) := by
    have g1 := hg K
    have g2 := hg (-K)
    rw [show -K * (ell : ℤ) = -(K * ell) by ring] at g2
    rw [Complex.ofReal_mul, hq, hP, hP]
    push_cast at hs1 hs2 ⊢
    generalize ∑ i ∈ Finset.range ell, ee n K ^ i = G1 at *
    generalize ∑ i ∈ Finset.range ell, ee n (-K) ^ i = G2 at *
    generalize ee n K ^ a.val = A1 at *
    generalize ee n (-K) ^ a.val = A2 at *
    rw [← g1, ← g2] at hs2
    have four : (4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ four
    rw [hs2]
    have : 4 * (c * (A1 * G1) * (c * (A2 * G2)) * Complex.sin (Real.pi * (K : ℂ) / n) ^ 2) =
      (c * c) * (A1 * A2) * (G1 * G2) * (4 * Complex.sin (Real.pi * (K : ℂ) / n) ^ 2) := by ring
    rw [this, hcc, hprod, hs1]; ring
  have hfin' := Complex.ofReal_injective hfin
  have hKr : (K : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by rw [hK]; push_cast; rfl
  have hs' : 0 < Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) := hs
  rw [div_pow, eq_div_iff (by positivity)]
  rw [hKr] at hfin'
  rw [show Real.pi * ((k.val + 1 : ℕ) : ℝ) * (ell : ℝ) / (n : ℝ) = Real.pi * ((K * ell : ℤ) : ℝ) / n by
    rw [Int.cast_mul, hKr]; push_cast; ring]
  exact hfin'

/-- real digamma -/
def psi (y : ℝ) : ℝ := logDeriv Real.Gamma y

theorem lgam_diff {y : ℝ} (hy : 0 < y) : HasDerivAt (fun t => Real.log (Real.Gamma t)) (psi y) y := by
  have hd : DifferentiableAt ℝ Real.Gamma y := Real.differentiableAt_Gamma (fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have h := hd.hasDerivAt.log (Real.Gamma_pos_of_pos hy).ne'
  exact h

theorem psi_add_one {y : ℝ} (hy : 0 < y) : psi (y + 1) = psi y + 1 / y := by
  have h1 : HasDerivAt (fun t => Real.log (Real.Gamma (t + 1))) (psi (y + 1)) y :=
    HasDerivAt.comp_add_const y 1 (lgam_diff (by linarith))
  have h2 : HasDerivAt (fun t => Real.log (Real.Gamma t) + Real.log t) (psi y + 1 / y) y := by
    have := (lgam_diff hy).add (Real.hasDerivAt_log hy.ne')
    rwa [one_div]
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hy] with t ht
  rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]

theorem psi_add_nat {y : ℝ} (hy : 0 < y) (J : ℕ) :
    psi (y + J) = psi y + ∑ j ∈ Finset.range J, 1 / (y + j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← psi_add_one (by positivity)]
    congr 1; push_cast; ring

theorem lgam_step {y : ℝ} (hy : 0 < y) : Real.log (Real.Gamma (y + 1)) - Real.log (Real.Gamma y) = Real.log y := by
  rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']; ring

theorem psi_le {y : ℝ} (hy : 0 < y) : psi y ≤ Real.log y := by
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (x := y) (y := y + 1) hy (show (0:ℝ) < y + 1 by linarith) (by linarith) (lgam_diff hy)
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [lgam_step hy] at h

theorem le_psi {y : ℝ} (hy : 0 < y) : Real.log y ≤ psi (y + 1) := by
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (x := y) (y := y + 1) hy (show (0:ℝ) < y + 1 by linarith) (by linarith) (lgam_diff (by linarith))
  rw [slope_def_field] at h
  simp only [Function.comp, add_sub_cancel_left, div_one] at h
  rwa [lgam_step hy] at h

theorem psi_asym {y : ℝ} (hy : 0 < y) : Tendsto (fun J : ℕ => psi (y + J) - Real.log J) atTop (𝓝 0) := by
  have hlog : ∀ c : ℝ, Tendsto (fun J : ℕ => Real.log (c + J) - Real.log J) atTop (𝓝 0) := by
    intro c
    have h1 : Tendsto (fun J : ℕ => c / (J : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_div_atTop_nhds_zero_nat c).add_const 1
    rw [zero_add] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |c|
    filter_upwards [eventually_ge_atTop (N + 1)] with J hJ
    have hJ' : (N : ℝ) + 1 ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) < J := by have := abs_nonneg c; linarith
    have hc : 0 < c + J := by have := neg_abs_le c; linarith
    simp only [Function.comp]
    rw [← Real.log_div hc.ne' hJ0.ne']; congr 1; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlog (y - 1)) (hlog y) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have := le_psi (y := y - 1 + J) (by linarith)
    rw [show y - 1 + (J : ℝ) + 1 = y + J by ring] at this
    linarith
  · refine Eventually.of_forall fun J => ?_
    have := psi_le (y := y + J) (by positivity)
    linarith

/-- the conditionally convergent logarithmic cosine series -/
theorem log_series {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, z ^ (m + 1) / ((m : ℂ) + 1)) atTop (𝓝 (-Complex.log (1 - z))) := by
  have hb : ∀ N, ‖∑ i ∈ Finset.range N, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro N
    have : ∑ i ∈ Finset.range N, z ^ (i + 1) = z * ((z ^ N - 1) / (z - 1)) := by
      rw [← geom_sum_eq hz1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ, mul_comm]
    rw [this, norm_mul, hz, one_mul, norm_div]
    gcongr
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
  have hanti : Antitone (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    show 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1)
    gcongr
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded tendsto_one_div_add_atTop_nhds_zero_nat hb
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hterm : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) • z ^ (m + 1) = z ^ (m + 1) / ((m : ℂ) + 1) := by
    intro m; rw [Complex.real_smul]; push_cast; ring
  simp_rw [hterm] at hL
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL
  -- the Abel means are `-log (1 - r z) / r`
  have h2 : Tendsto (fun r : ℂ => r * ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) * r ^ m)
      (map Complex.ofReal (nhdsWithin 1 (Iio 1))) (𝓝 (1 * L)) := by
    refine Tendsto.mul ?_ hAbel
    rw [tendsto_map'_iff]
    exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  rw [tendsto_map'_iff, one_mul] at h2
  have hslit : 1 - z ∈ Complex.slitPlane := by
    left
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    have h1 := Complex.re_le_norm z
    rw [hz] at h1
    refine lt_of_le_of_ne h1 fun h => hz1 ?_
    have h3 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h] at h3
    apply Complex.ext
    · simp [h]
    · simp only [Complex.one_im]; nlinarith
  have h3 : Tendsto (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) (nhdsWithin 1 (Iio 1)) (𝓝 (-Complex.log (1 - z))) := by
    have hcont : ContinuousAt (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) 1 := by
      refine (ContinuousAt.clog (by fun_prop) ?_).neg
      simpa using hslit
    have := hcont.tendsto
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) =ᶠ[nhdsWithin 1 (Iio 1)]
      ((fun r : ℂ => r * ∑' m : ℕ, z ^ (m + 1) / ((m : ℂ) + 1) * r ^ m) ∘ Complex.ofReal) := by
    have : ∀ᶠ r : ℝ in nhdsWithin 1 (Iio 1), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [this, self_mem_nhdsWithin] with r h0 h1
    have h1' : r < 1 := h1
    have hn : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1'
    rw [← (Complex.hasSum_taylorSeries_neg_log' hn).tsum_eq]
    simp only [Function.comp]
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [mul_pow, pow_succ (r : ℂ)]; ring
  have := tendsto_nhds_unique (h3.congr' h4) h2
  rw [this]
  exact hL

theorem cos_series {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1)) atTop
      (𝓝 (-Real.log (2 * Real.sin (Real.pi * ell / n)))) := by
  have hn : 1 ≤ n := by omega
  have hsin : 0 < Real.sin (Real.pi * ell / n) := sk_pos n ⟨ell - 1, by omega⟩ |> fun h => by
    unfold sk at h; simpa [Nat.sub_add_cancel h1] using h
  have hz1 : ee n ell ≠ 1 := by
    intro h
    have := (ee_eq_one_iff hn _).1 h
    have := Int.le_of_dvd (by omega) this
    omega
  have hre : ∀ j : ℤ, ee n j = Complex.exp (((2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) := by
    intro j; unfold ee; congr 1; push_cast; ring
  have hz : ‖ee n ell‖ = 1 := by rw [hre, Complex.norm_exp_ofReal_mul_I]
  have h := (Complex.continuous_re.tendsto _).comp (log_series hz hz1)
  rw [Complex.neg_re, Complex.log_re] at h
  have hnorm : ‖1 - ee n ell‖ = 2 * Real.sin (Real.pi * ell / n) := by
    have e := sin_sq_ee hn ell
    have e2 : ee n (-(ell : ℤ)) = (starRingEnd ℂ) (ee n ell) := by
      rw [hre, hre, ← Complex.exp_conj]; congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    have e3 : ((‖1 - ee n ell‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.sin (Real.pi * ell / n)) ^ 2 : ℝ) := by
      rw [Complex.sq_norm, ← Complex.mul_conj, map_sub, map_one, ← e2, ← e]; push_cast; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (Complex.ofReal_injective e3)
  rw [hnorm] at h
  refine h.congr fun N => ?_
  simp only [Function.comp, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← ee_mul_nat, hre, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
    Complex.exp_ofReal_mul_I_re]
  congr 2; push_cast; ring

theorem block_split (n J : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n * J), f m = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range n, f (n * j + k) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_add]

theorem cos_period {n ell : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    Real.cos (2 * Real.pi * ((n * j + k + 1 : ℕ) : ℝ) * ell / n) = Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : 2 * Real.pi * ((n * j + k + 1 : ℕ) : ℝ) * ell / n = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n + ((j * ell : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp; ring
  rw [this, Real.cos_add_nat_mul_two_pi]

theorem cos_total {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    ∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n) = 0 := by
  have hn : 1 ≤ n := by omega
  have hd : ¬ (n : ℤ) ∣ (ell : ℤ) := by
    intro h; have := Int.le_of_dvd (by omega) h; omega
  have hz1 : ee n ell ≠ 1 := fun h => hd ((ee_eq_one_iff hn _).1 h)
  have h : ∑ k ∈ Finset.range n, ee n (ell * ((k + 1 : ℕ) : ℤ)) = 0 := by
    simp_rw [ee_mul_nat, pow_succ]
    rw [← Finset.sum_mul, geom_sum_eq hz1, ee_pow_n' hn]; simp
  have h' := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ee n (ell * ((k + 1 : ℕ) : ℤ)) = Complex.exp (((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem digamma_cos {n ell : ℕ} (h1 : 1 ≤ ell) (h2 : ell < n) :
    ∑ k ∈ Finset.range n, (1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n)) *
      (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) =
    -(n : ℝ) * Real.log (2 * n * Real.sin (Real.pi * ell / n)) := by
  have hn : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsin : 0 < Real.sin (Real.pi * ell / n) := sk_pos n ⟨ell - 1, by omega⟩ |> fun h => by
    unfold sk at h; simpa [Nat.sub_add_cancel h1] using h
  let c : ℕ → ℝ := fun k => 1 - Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * ell / n)
  have hcsum : ∑ k ∈ Finset.range n, c k = n := by
    simp only [c]; rw [Finset.sum_sub_distrib, cos_total h1 h2]; simp
  have hypos : ∀ k : ℕ, (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / n := fun k => by positivity
  -- exact finite identity
  have key : ∀ J : ℕ, ∑ k ∈ Finset.range n, c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) =
      n * Real.eulerMascheroniConstant + ∑ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J) + n * Real.log J
      - n * ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1))
      + n * ∑ m ∈ Finset.range (n * J), Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1) := by
    intro J
    have e1 : n * ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1)) - n * ∑ m ∈ Finset.range (n * J), Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * ell / n) / ((m : ℝ) + 1)
        = ∑ k ∈ Finset.range n, c k * ∑ j ∈ Finset.range J, 1 / (((k + 1 : ℕ) : ℝ) / n + j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, block_split, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cos_period hn]
      simp only [c]
      have : (0 : ℝ) < (k : ℝ) + 1 + n * j := by positivity
      push_cast
      field_simp
      ring
    have e2 : ∀ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J) =
        c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n)) + c k * ∑ j ∈ Finset.range J, 1 / (((k + 1 : ℕ) : ℝ) / n + j)
          - c k * (Real.eulerMascheroniConstant + Real.log J) := by
      intro k _
      rw [psi_add_nat (hypos k)]; ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← e1, ← Finset.sum_mul, hcsum]
    ring
  have hnJ : Tendsto (fun J : ℕ => n * J) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have l1 : Tendsto (fun J : ℕ => ∑ k ∈ Finset.range n, c k * (psi (((k + 1 : ℕ) : ℝ) / n + J) - Real.log J)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range n) (fun k _ => (psi_asym (hypos k)).const_mul (c k))
    simpa using this
  have l2 : Tendsto (fun J : ℕ => ∑ m ∈ Finset.range (n * J), (1 / ((m : ℝ) + 1)) - Real.log ((n * J : ℕ) : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    refine (Real.tendsto_harmonic_sub_log.comp hnJ).congr fun J => ?_
    simp only [Function.comp, harmonic]
    push_cast
    simp only [one_div]
  have l3 := (cos_series h1 h2).comp hnJ
  have hlim := (((l1.const_add (n * Real.eulerMascheroniConstant)).sub (l2.const_mul (n : ℝ))).add (l3.const_mul (n : ℝ))).sub_const (n * Real.log n)
  have hconst : Tendsto (fun _ : ℕ => ∑ k ∈ Finset.range n, c k * (Real.eulerMascheroniConstant + psi (((k + 1 : ℕ) : ℝ) / n))) atTop
      (𝓝 _) := tendsto_const_nhds
  have hEq := tendsto_nhds_unique hconst (hlim.congr' (by
    filter_upwards [eventually_ge_atTop 1] with J hJ
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [key J]
    simp only [Function.comp]
    rw [Nat.cast_mul, Real.log_mul hnr.ne' hJ0.ne']; ring))
  refine hEq.trans ?_
  rw [show 2 * (n : ℝ) * Real.sin (Real.pi * ell / n) = n * (2 * Real.sin (Real.pi * ell / n)) by ring,
    Real.log_mul hnr.ne' (by positivity)]
  ring

theorem solution (n ell : ℕ) (hn : 2 ≤ n)
    (hell : 1 ≤ ell ∧ ell < n) (a : Fin (n - ell)) (s : Bool) :
    2 / (n : ℝ) * (∑ k : Fin (n - 1),
      Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
      windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
      QAlgorithms.Papers.Independent.Information100.P37.quadratic (cosineMatrix n (k.val + 1) (n - 1))
        (fun j => (windingBlock n ell a.val s j : ℝ))) =
    -Real.log ((2 * (n : ℝ) * Real.sin (Real.pi * (ell : ℝ) / (n : ℝ))) ^ 2) := by
  obtain ⟨h1, h2⟩ := hell
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let g : Fin (n - 1) → ℝ := fun k => (1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)) *
      (Real.eulerMascheroniConstant + psi (((k.val + 1 : ℕ) : ℝ) / n))
  have hterm : ∀ k : Fin (n - 1), Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
      windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
      quadratic (cosineMatrix n (k.val + 1) (n - 1)) (fun j => (windingBlock n ell a.val s j : ℝ)) =
      (1 / 2) * (g k + g (Fin.revPerm k)) := by
    intro k
    have hk := k.isLt
    have hs := (sk_pos n k).ne'
    unfold sk at hs
    rw [block_quad h1 h2]
    have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
    have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) = n - ((k.val + 1 : ℕ) : ℝ) := by
      rw [hv, Nat.cast_sub (by omega)]
    have e1 : Real.cos (2 * Real.pi * (((Fin.revPerm k).val + 1 : ℕ) : ℝ) * ell / n) =
        Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) := by
      rw [hc, ← Real.cos_neg]
      rw [show -(2 * Real.pi * ((n : ℝ) - ((k.val + 1 : ℕ) : ℝ)) * ell / n) = 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n - (ell : ℝ) * (2 * Real.pi) by
        field_simp; ring]
      exact Real.cos_sub_nat_mul_two_pi _ _
    have e2 : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) / n = 1 - ((k.val + 1 : ℕ) : ℝ) / n := by
      rw [hc]; field_simp
    have e3 : 1 - Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) = 2 * Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)
      have h' := Real.sin_sq_add_cos_sq (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n)
      rw [show 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n = 2 * (Real.pi * ((k.val + 1 : ℕ) : ℝ) * ell / n) by ring, this]
      linarith
    simp only [g]
    rw [e1, e2, e3]
    unfold windingConstant
    change _ * (2 * Real.eulerMascheroniConstant + psi _ + psi _) * _ = _
    field_simp
    ring
  have hsum : ∑ k : Fin (n - 1), g k = -(n : ℝ) * Real.log (2 * n * Real.sin (Real.pi * ell / n)) := by
    rw [← digamma_cos h1 h2]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have : Real.cos (2 * Real.pi * ((d + 1 : ℕ) : ℝ) * ell / ((d + 1 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * ((d + 1 : ℕ) : ℝ) * ell / ((d + 1 : ℕ) : ℝ) = (ell : ℝ) * (2 * Real.pi) by field_simp]
      exact Real.cos_nat_mul_two_pi _
    rw [this, sub_self, zero_mul, add_zero, Finset.sum_range]
    rfl
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.mul_sum, Finset.sum_add_distrib,
    Equiv.sum_comp Fin.revPerm g, hsum, Real.log_pow]
  push_cast
  field_simp
  ring
