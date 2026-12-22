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

theorem sym_half (n : ℕ) (g : ℝ → ℝ) (hg : ∀ y, g (1 - y) = g y) :
    ∑ l : Fin (n - 1), (((l.val + 1 : ℕ) : ℝ) / n) * g (((l.val + 1 : ℕ) : ℝ) / n) =
      (1 / 2) * ∑ l : Fin (n - 1), g (((l.val + 1 : ℕ) : ℝ) / n) := by
  have h : ∑ l : Fin (n - 1), (((l.val + 1 : ℕ) : ℝ) / n) * g (((l.val + 1 : ℕ) : ℝ) / n) =
      ∑ l : Fin (n - 1), (1 - ((l.val + 1 : ℕ) : ℝ) / n) * g (((l.val + 1 : ℕ) : ℝ) / n) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.isLt
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
    have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) / n = 1 - ((k.val + 1 : ℕ) : ℝ) / n := by
      rw [hv, Nat.cast_sub (by omega)]; field_simp
    rw [hc, hg]
  have h2 : ∀ l : Fin (n - 1), (1 - ((l.val + 1 : ℕ) : ℝ) / n) * g (((l.val + 1 : ℕ) : ℝ) / n) =
      g (((l.val + 1 : ℕ) : ℝ) / n) - (((l.val + 1 : ℕ) : ℝ) / n) * g (((l.val + 1 : ℕ) : ℝ) / n) := by
    intro l; ring
  simp_rw [h2] at h
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem arith_geom (x : ℂ) (N : ℕ) :
    (x - 1) * ∑ j ∈ Finset.range N, (j : ℂ) * x ^ j = N * x ^ N - x * ∑ j ∈ Finset.range N, x ^ j := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem arith_geom_root {n : ℕ} (hn : 1 ≤ n) {J : ℤ} (hJ : ¬ (n : ℤ) ∣ J) :
    (ee n J - 1) * ∑ j ∈ Finset.range n, (j : ℂ) * ee n (J * j) = n := by
  have hx : ee n J ≠ 1 := fun h => hJ ((ee_eq_one_iff hn J).1 h)
  simp_rw [ee_mul_nat]
  rw [arith_geom, ee_pow_n' hn, geom_sum_eq hx, ee_pow_n' hn]; simp

theorem sum_id (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℂ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_sq (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℂ) * j = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem csc_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k : Fin (n - 1), 1 / (sk n k) ^ 2 = ((n : ℝ) ^ 2 - 1) / 3 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : ∀ k : Fin (n - 1), ((1 / (sk n k) ^ 2 : ℝ) : ℂ) = (4 / (n : ℂ) ^ 2) *
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℂ) * j * ee n (((i : ℤ) - j) * ((k.val + 1 : ℕ) : ℤ)) := by
    intro k
    have hk := k.isLt
    have hd : ¬ (n : ℤ) ∣ ((k.val + 1 : ℕ) : ℤ) := idx_not_dvd' k
    have hd' : ¬ (n : ℤ) ∣ -((k.val + 1 : ℕ) : ℤ) := by rw [dvd_neg]; exact hd
    have g1 := arith_geom_root hn hd
    have g2 := arith_geom_root hn hd'
    have hs := sk_sq n k
    have hs0 : (sk n k : ℂ) ≠ 0 := by exact_mod_cast (sk_pos n k).ne'
    have e : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℂ) * j * ee n (((i : ℤ) - j) * ((k.val + 1 : ℕ) : ℤ)) =
        (∑ i ∈ Finset.range n, (i : ℂ) * ee n (((k.val + 1 : ℕ) : ℤ) * i)) *
        (∑ j ∈ Finset.range n, (j : ℂ) * ee n (-((k.val + 1 : ℕ) : ℤ) * j)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show ((i : ℤ) - j) * ((k.val + 1 : ℕ) : ℤ) = ((k.val + 1 : ℕ) : ℤ) * i + -((k.val + 1 : ℕ) : ℤ) * j by ring, ee_add]
      ring
    rw [e]
    generalize ∑ i ∈ Finset.range n, (i : ℂ) * ee n (((k.val + 1 : ℕ) : ℤ) * i) = G1 at *
    generalize ∑ j ∈ Finset.range n, (j : ℂ) * ee n (-((k.val + 1 : ℕ) : ℤ) * j) = G2 at *
    push_cast at hs ⊢
    push_cast at g1 g2
    have h3 : 4 * (sk n k : ℂ) ^ 2 * (G1 * G2) = (n : ℂ) ^ 2 := by
      rw [hs]; linear_combination (ee n (-((k.val : ℤ) + 1)) - 1) * G2 * g1 + n * g2
    field_simp
    linear_combination -h3
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ), ← Finset.mul_sum, ee_sum hn]
  have h2 : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (i : ℂ) * j * ((if (n : ℤ) ∣ (i : ℤ) - j then (n : ℂ) else 0) - 1) =
      n * (i * i) - i * ∑ j ∈ Finset.range n, (j : ℂ) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have : ∀ j ∈ Finset.range n, (i : ℂ) * j * ((if (n : ℤ) ∣ (i : ℤ) - j then (n : ℂ) else 0) - 1) =
        (if i = j then (n : ℂ) * (i * j) else 0) - i * j := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      by_cases hij : i = j
      · subst hij; rw [if_pos (by simp), if_pos rfl]; ring
      · rw [if_neg hij, if_neg]
        · ring
        · intro h
          have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
          omega
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos hi, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_id, sum_sq]
  push_cast
  field_simp
  ring

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    replicaP n 1 = ((n : ℝ) ^ 2 - 1) / 6 ∧
    HasDerivAt unitPContinuation (1 / 3) 1 := by
  constructor
  · have h := sym_half n (fun y => 1 / (Real.sin (Real.pi * y)) ^ 2) (fun y => by
      rw [mul_sub, mul_one, Real.sin_pi_sub])
    have h2 : replicaP n 1 = ∑ l : Fin (n - 1), (((l.val + 1 : ℕ) : ℝ) / n) * (fun y => 1 / (Real.sin (Real.pi * y)) ^ 2) (((l.val + 1 : ℕ) : ℝ) / n) := by
      unfold replicaP
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only
      rw [mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h2, h]
    have h3 := csc_sum hn
    unfold sk at h3
    simp only [mul_div_assoc] at h3 ⊢
    rw [h3]; ring
  · have h : HasDerivAt (fun n : ℝ => (n ^ 2 - 1) / 6) ((2 * 1) / 6) 1 := by
      have := ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).div_const 6
      simpa using this
    have e : unitPContinuation = fun n : ℝ => (n ^ 2 - 1) / 6 := rfl
    rw [e]; convert h using 1; norm_num
