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

def Umat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := fun r k =>
  ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ))
def Vmat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ := fun k r =>
  ee n (-(((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)))

/-- unipotent integer matrix of ones on and above the diagonal -/
def Emat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := fun r p => if r ≤ p then 1 else 0

theorem Emat_det (n : ℕ) : (Emat n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [Emat]
  · intro i j hij
    simp only [id] at hij
    simp [Emat, not_le.2 hij]

theorem tail_geom {n : ℕ} (x : ℂ) (hx : x ^ n = 1) (r : Fin (n - 1)) :
    (1 - x) * ∑ p : Fin (n - 1), (if r ≤ p then 1 else 0) * x ^ (p.val + 1) = x ^ (r.val + 1) - 1 := by
  have h : ∀ d : ℕ, ∀ r : ℕ, r < d → (1 - x) * ∑ p ∈ Finset.range d, (if r ≤ p then 1 else 0) * x ^ (p + 1) =
      x ^ (r + 1) - x ^ (d + 1) := by
    intro d
    induction d with
    | zero => intro r hr; omega
    | succ d ih =>
      intro r hr
      rw [Finset.sum_range_succ, mul_add]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | h1
      · rw [ih r h1, if_pos h1.le]; ring
      · subst h1
        rw [Finset.sum_eq_zero, if_pos le_rfl]
        · ring
        · intro p hp; rw [if_neg (by have := Finset.mem_range.1 hp; omega)]; ring
  have h1 := h (n - 1) r.val r.isLt
  rw [show n - 1 + 1 = n from by have := r.isLt; omega, hx, Finset.sum_range] at h1
  rw [← h1]; rfl

theorem Emat_cast (n : ℕ) (r p) : (Emat n).map (Int.cast : ℤ → ℂ) r p = if r ≤ p then 1 else 0 := by
  simp only [Matrix.map_apply, Emat]; split_ifs <;> simp

theorem ee_pow_n {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : ee n j ^ n = 1 := by
  rw [← ee_mul_nat]; exact (ee_eq_one_iff hn _).2 (dvd_mul_left _ _)

theorem idx_dvd {n : ℕ} (i j : Fin (n - 1)) :
    ((n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) ↔ i = j := by
  have hi := i.isLt; have hj := j.isLt
  constructor
  · intro h
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast <;> omega)
    apply Fin.ext; push_cast at this; omega
  · rintro rfl; simp

theorem idx_not_dvd {n : ℕ} (i : Fin (n - 1)) : ¬ ((n : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := by
  have hi := i.isLt
  intro h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast <;> omega)
  push_cast at this; omega

theorem one_sub_ee_ne {n : ℕ} (k : Fin (n - 1)) : (1 - ee n ((k.val + 1 : ℕ) : ℤ)) ≠ 0 := by
  have hk := k.isLt
  intro h
  exact idx_not_dvd k ((ee_eq_one_iff (by omega) _).1 (sub_eq_zero.1 h).symm)

theorem VEU (n : ℕ) : Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)) * Umat n =
    Matrix.diagonal (fun k => (n : ℂ) / (1 - ee n ((k.val + 1 : ℕ) : ℤ))) := by
  ext j k
  have hn : 1 ≤ n := by have := j.isLt; omega
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ r, ((Emat n).map (Int.cast : ℤ → ℂ) * Umat n) r k =
      (ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) - 1) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)) := by
    intro r
    rw [eq_div_iff (one_sub_ee_ne k), Matrix.mul_apply, mul_comm]
    have := tail_geom (ee n ((k.val + 1 : ℕ) : ℤ)) (ee_pow_n hn _) r
    rw [mul_comm ((r.val + 1 : ℕ) : ℤ), ee_mul_nat, ← this]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Emat_cast, Umat, mul_comm ((p.val + 1 : ℕ) : ℤ), ee_mul_nat]
  simp_rw [h1]
  have h2 : ∀ r : Fin (n - 1), Vmat n j r * ((ee n (((r.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) - 1) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)))
      = (ee n ((((k.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) * ((r.val + 1 : ℕ) : ℤ)) -
        ee n ((-((j.val + 1 : ℕ) : ℤ)) * ((r.val + 1 : ℕ) : ℤ))) / (1 - ee n ((k.val + 1 : ℕ) : ℤ)) := by
    intro r
    unfold Vmat
    rw [mul_div_assoc', mul_sub, ← ee_add, mul_one]
    congr 3 <;> ring
  simp_rw [h2]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ee_sum hn, ee_sum hn, Matrix.diagonal_apply]
  rw [if_neg (show ¬ ((n : ℤ) ∣ -((j.val + 1 : ℕ) : ℤ)) by rw [dvd_neg]; exact idx_not_dvd j)]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg (fun h => hjk ((idx_dvd k j).1 h).symm), if_neg hjk]; simp

theorem UVE (n : ℕ) : Umat n * Matrix.diagonal (fun k => 1 - ee n (-((k.val + 1 : ℕ) : ℤ))) * Vmat n *
    ((Emat n).map (Int.cast : ℤ → ℂ)).transpose = (n : ℂ) • 1 := by
  ext r s
  have hn : 1 ≤ n := by have := r.isLt; omega
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have h1 : ∀ k, (1 - ee n (-((k.val + 1 : ℕ) : ℤ))) * (Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)).transpose) k s =
      (ee n (-(((s.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ))) - 1) := by
    intro k
    rw [Matrix.mul_apply]
    have := tail_geom (ee n (-((k.val + 1 : ℕ) : ℤ))) (ee_pow_n hn _) s
    rw [show -(((s.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) = (-((k.val + 1 : ℕ) : ℤ)) * ((s.val + 1 : ℕ) : ℤ) by ring,
      ee_mul_nat, ← this]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.transpose_apply, Emat_cast, Vmat, mul_comm,
      show -(((p.val + 1 : ℕ) : ℤ) * ((k.val + 1 : ℕ) : ℤ)) = (-((k.val + 1 : ℕ) : ℤ)) * ((p.val + 1 : ℕ) : ℤ) by ring,
      ee_mul_nat]
  have h2 : ∀ k : Fin (n - 1), (Umat n * Matrix.diagonal (fun k : Fin (n - 1) => 1 - ee n (-((k.val + 1 : ℕ) : ℤ)))) r k *
      (Vmat n * ((Emat n).map (Int.cast : ℤ → ℂ)).transpose) k s =
      ee n ((((r.val + 1 : ℕ) : ℤ) - ((s.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) -
        ee n ((((r.val + 1 : ℕ) : ℤ)) * ((k.val + 1 : ℕ) : ℤ)) := by
    intro k
    rw [Matrix.mul_diagonal, mul_assoc, h1, mul_sub, mul_one, Umat, ← ee_add]
    congr 2; ring
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ee_sum hn, ee_sum hn, if_neg (idx_not_dvd r), Matrix.smul_apply, Matrix.one_apply]
  by_cases hjk : r = s
  · subst hjk; simp
  · rw [if_neg (fun h => hjk ((idx_dvd r s).1 h)), if_neg hjk]; simp

/-- the symmetric weights -/
def SymW (n : ℕ) (w : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → k < n → w (n - k) = w k

theorem kernel_complex {n : ℕ} {w : ℕ → ℝ} (hw : SymW n w) :
    (periodKernel n (n - 1) w).map (fun x : ℝ => (x : ℂ)) =
      (1 / (n : ℂ)) • (Umat n * Matrix.diagonal (fun k => ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ)) * Vmat n) := by
  ext r s
  have hn : 1 ≤ n := by have := r.isLt; omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  -- phases
  let t : Fin (n - 1) → ℝ := fun k => 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * ((r.val : ℝ) - (s.val : ℝ))
  have h1 : ∀ k, Umat n r k * ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) * Vmat n k s =
      ((2 * sk n k * w (k.val + 1) * Real.cos (t k) : ℝ) : ℂ) +
        ((2 * sk n k * w (k.val + 1) * Real.sin (t k) : ℝ) : ℂ) * Complex.I := by
    intro k
    have : Umat n r k * Vmat n k s = Complex.exp ((t k : ℂ) * Complex.I) := by
      unfold Umat Vmat; rw [← ee_add]; unfold ee; congr 1; simp only [t]; push_cast; field_simp; ring
    rw [mul_right_comm, this, Complex.exp_mul_I]; push_cast; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
  have h2 : ∑ k, 2 * sk n k * w (k.val + 1) * Real.sin (t k) = 0 := by
    have h3 : ∑ k, 2 * sk n k * w (k.val + 1) * Real.sin (t k) = ∑ k, - (2 * sk n k * w (k.val + 1) * Real.sin (t k)) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      have hv : (Fin.revPerm k).val + 1 = n - (k.val + 1) := by simp [Fin.val_rev]; omega
      have hc : (((Fin.revPerm k).val + 1 : ℕ) : ℝ) = n - ((k.val + 1 : ℕ) : ℝ) := by
        rw [hv, Nat.cast_sub (by omega)]
      have e1 : sk n (Fin.revPerm k) = sk n k := by
        unfold sk; rw [hc, ← Real.sin_pi_sub]; congr 1; field_simp; ring
      have e2 : w ((Fin.revPerm k).val + 1) = w (k.val + 1) := by
        rw [hv]; exact hw _ (by omega) (by omega)
      have e3 : Real.sin (t (Fin.revPerm k)) = - Real.sin (t k) := by
        have : t (Fin.revPerm k) = -(t k) + ((r.val : ℤ) - (s.val : ℤ) : ℤ) * (2 * Real.pi) := by
          simp only [t]; rw [hc]; push_cast; field_simp; ring
        rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [e1, e2, e3]; ring
    rw [Finset.sum_neg_distrib] at h3; linarith
  rw [h2]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  rw [show (1 / (n : ℂ)) = ((1 / n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
  congr 1
  unfold periodKernel cosineMatrix sk
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [t]; ring

theorem kernel_quad {n d : ℕ} (w : ℕ → ℝ) (v : Fin d → ℝ) :
    quadratic (periodKernel n d w) v = 2 / (n : ℝ) * ∑ k : Fin (n - 1), sk n k * w (k.val + 1) *
      ((∑ r : Fin d, v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
       (∑ r : Fin d, v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2) := by
  have h1 : ∀ k : Fin (n - 1), (∑ r : Fin d, v r * Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 +
       (∑ r : Fin d, v r * Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) * r.val)) ^ 2 =
       ∑ r : Fin d, ∑ s : Fin d, v r * cosineMatrix n (k.val + 1) d r s * v s := by
    intro k
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold cosineMatrix
    rw [mul_sub, Real.cos_sub]; ring
  simp_rw [h1]
  unfold quadratic periodKernel sk
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- extension by zero -/
def ext0 {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : ℤ := if h : i < N then m ⟨i, h⟩ else 0

theorem ext0_val {N : ℕ} (m : Fin N → ℤ) (i : Fin N) : ext0 m i.val = m i := by simp [ext0]

theorem ext0_sum {N : ℕ} (m : Fin N → ℤ) (j : ℕ) : (∑ r : Fin N, if r.val = j then m r else 0) = ext0 m j := by
  unfold ext0
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin N)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun r _ => if_neg ?_
    have := r.isLt; omega

/-- shifted extension -/
def LL {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : ℤ := if i = 0 then 0 else ext0 m (i - 1)

theorem energy_range {N : ℕ} (hN : 1 ≤ N) (m : Fin (N + 1 - 1) → ℤ) :
    windingEnergy (N + 1) m = ∑ j ∈ Finset.range N, (ext0 m j ^ 2 - ext0 m j * ext0 m (j + 1)) := by
  unfold windingEnergy
  simp_rw [ext0_sum]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (· ^ 2) (ext0_val m j).symm
  · obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have : ext0 m (d + 1) = 0 := by unfold ext0; rw [dif_neg (by omega)]
    rw [this, mul_zero, add_zero, Finset.sum_range]
    rfl

theorem energy_sq {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) :
    2 * windingEnergy n m = ∑ i ∈ Finset.range n, (LL m (i + 1) - LL m i) ^ 2 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [energy_range (by omega), Finset.sum_range_succ']
  have h1 : ∀ i, LL m (i + 1) = ext0 m i := fun i => by simp [LL]
  have h2 : LL m 0 = 0 := by simp [LL]
  simp_rw [h1]
  rw [h2]
  have h3 : ∑ i ∈ Finset.range N, (ext0 m (i + 1) ^ 2 - ext0 m i ^ 2) = 0 - ext0 m 0 ^ 2 := by
    rw [Finset.sum_range_sub (fun i => ext0 m i ^ 2)]
    have : ext0 m N = 0 := by unfold ext0; rw [dif_neg (by omega)]
    rw [this]; ring
  have h4 : ∑ i ∈ Finset.range N, (ext0 m (i + 1) - ext0 m i) ^ 2 =
      2 * ∑ j ∈ Finset.range N, (ext0 m j ^ 2 - ext0 m j * ext0 m (j + 1)) +
      ∑ i ∈ Finset.range N, (ext0 m (i + 1) ^ 2 - ext0 m i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h4, h3]; ring

theorem LL_sum {N : ℕ} (m : Fin N → ℤ) (i : ℕ) : LL m i = ∑ j ∈ Finset.range i, (LL m (j + 1) - LL m j) := by
  rw [Finset.sum_range_sub]; simp [LL]

theorem LL_last {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) : LL m n = 0 := by
  unfold LL ext0; rw [if_neg (by omega), dif_neg (by omega)]

theorem two_jumps {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (hm : m ≠ 0) :
    ∃ a b, a < b ∧ b < n ∧ LL m (a + 1) - LL m a ≠ 0 ∧ LL m (b + 1) - LL m b ≠ 0 := by
  have h1 : ∃ a ∈ Finset.range n, LL m (a + 1) - LL m a ≠ 0 := by
    by_contra h
    push Not at h
    apply hm
    funext r
    have h2 : LL m (r.val + 1) = 0 := by
      rw [LL_sum]
      refine Finset.sum_eq_zero fun j hj => h j ?_
      have := r.isLt; have := Finset.mem_range.1 hj; exact Finset.mem_range.2 (by omega)
    have : LL m (r.val + 1) = m r := by simp [LL, ext0]
    rw [← this, h2]; rfl
  obtain ⟨a, ha, hda⟩ := h1
  have h2 : ∃ b ∈ Finset.range n, b ≠ a ∧ LL m (b + 1) - LL m b ≠ 0 := by
    by_contra h
    push Not at h
    have h3 := LL_sum m n
    rw [LL_last hn, Finset.sum_eq_single a (fun b hb hba => h b hb hba) (fun h' => absurd ha h')] at h3
    exact hda h3.symm
  obtain ⟨b, hb, hba, hdb⟩ := h2
  rw [Finset.mem_range] at ha hb
  rcases lt_or_gt_of_ne hba with h | h
  · exact ⟨b, a, h, ha, hdb, hda⟩
  · exact ⟨a, b, h, hb, hda, hdb⟩

theorem sq_ge_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ z ^ 2 := by
  have := sq_nonneg z; have : z ^ 2 ≠ 0 := pow_ne_zero 2 hz; omega

theorem pair_le {n : ℕ} (d : ℕ → ℤ) {a b : ℕ} (hab : a < b) (hb : b < n) :
    ∑ i ∈ Finset.range n, d i ^ 2 = d a ^ 2 + d b ^ 2 + ∑ i ∈ (Finset.range n \ {a, b}), d i ^ 2 := by
  rw [← Finset.sum_pair (f := fun i => d i ^ 2) hab.ne, add_comm, Finset.sum_sdiff]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [Finset.mem_range]; omega

theorem energy_ge {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (hm : m ≠ 0) : 1 ≤ windingEnergy n m := by
  obtain ⟨a, b, hab, hb, h1, h2⟩ := two_jumps hn m hm
  have h := energy_sq hn m
  rw [pair_le (fun i => LL m (i + 1) - LL m i) hab hb] at h
  have h3 : 0 ≤ ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := sq_ge_one h1; have := sq_ge_one h2
  omega

theorem LL_block {n : ℕ} (ell a : ℕ) (s : Bool) (h1 : a + ell < n) (i : ℕ) :
    LL (windingBlock n ell a s) i = if a < i ∧ i ≤ a + ell then (if s then 1 else -1) else 0 := by
  unfold LL ext0 windingBlock
  by_cases h0 : i = 0
  · rw [if_pos h0, if_neg (by omega)]
  · rw [if_neg h0]
    by_cases h2 : i - 1 < n - 1
    · rw [dif_pos h2]
      simp only
      by_cases h3 : a < i ∧ i ≤ a + ell
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
    · rw [dif_neg h2, if_neg (by omega)]

theorem energy_block {n ell a : ℕ} (hn : 2 ≤ n) (h1 : 1 ≤ ell) (h2 : a + ell < n) (s : Bool) :
    windingEnergy n (windingBlock n ell a s) = 1 := by
  have h := energy_sq hn (windingBlock n ell a s)
  rw [pair_le (fun i => LL (windingBlock n ell a s) (i + 1) - LL (windingBlock n ell a s) i)
    (show a < a + ell by omega) h2] at h
  rw [Finset.sum_eq_zero] at h
  · simp only [LL_block ell a s h2] at h
    have b1 : a < a + 1 ∧ a + 1 ≤ a + ell := by omega
    have b2 : ¬ (a < a ∧ a ≤ a + ell) := by omega
    have b3 : ¬ (a < a + ell + 1 ∧ a + ell + 1 ≤ a + ell) := by omega
    have b4 : a < a + ell ∧ a + ell ≤ a + ell := by omega
    rw [if_pos b1, if_neg b2, if_neg b3, if_pos b4] at h
    cases s
    · norm_num at h; omega
    · norm_num at h; omega
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [LL_block ell a s h2]
    by_cases h3 : a < i ∧ i ≤ a + ell
    · rw [if_pos h3, if_pos (by omega)]; simp
    · rw [if_neg h3, if_neg (by omega)]; simp

theorem energy_one {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) (h : windingEnergy n m = 1) :
    ∃ ell : ℕ, 1 ≤ ell ∧ ell < n ∧ ∃ a : Fin (n - ell), ∃ s : Bool, m = windingBlock n ell a.val s := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp [windingEnergy] at h
  obtain ⟨a, b, hab, hb, h1, h2⟩ := two_jumps hn m hm
  have h0 := energy_sq hn m
  rw [pair_le (fun i => LL m (i + 1) - LL m i) hab hb, h] at h0
  have h3 : 0 ≤ ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 := sq_ge_one h1; have h5 := sq_ge_one h2
  have h6 : ∑ i ∈ (Finset.range n \ {a, b}), (LL m (i + 1) - LL m i) ^ 2 = 0 := by omega
  have ha1 : (LL m (a + 1) - LL m a) ^ 2 = 1 := by omega
  have h7 : ∀ i, i < n → i ≠ a → i ≠ b → LL m (i + 1) - LL m i = 0 := by
    intro i hi hia hib
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h6 i (by
      simp [Finset.mem_sdiff, hi, hia, hib])
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  set da := LL m (a + 1) - LL m a with hda
  set db := LL m (b + 1) - LL m b with hdb
  have h8 : ∀ i, i ≤ n → LL m i = (if a < i then da else 0) + (if b < i then db else 0) := by
    intro i
    induction i with
    | zero => intro _; simp [LL]
    | succ i ih =>
      intro hi
      have h9 := ih (by omega)
      by_cases hia : i = a
      · subst hia
        rw [if_neg (lt_irrefl _), if_neg (by omega)] at h9
        rw [if_pos (by omega), if_neg (by omega)]; omega
      · by_cases hib : i = b
        · subst hib
          rw [if_pos hab, if_neg (lt_irrefl _)] at h9
          rw [if_pos (by omega), if_pos (by omega)]; omega
        · have := h7 i (by omega) hia hib
          have e : LL m (i + 1) = LL m i := by omega
          rw [e, h9]
          congr 1
          · by_cases h' : a < i
            · rw [if_pos h', if_pos (by omega)]
            · rw [if_neg h', if_neg (by omega)]
          · by_cases h' : b < i
            · rw [if_pos h', if_pos (by omega)]
            · rw [if_neg h', if_neg (by omega)]
  have h10 := h8 n le_rfl
  rw [LL_last hn, if_pos (by omega), if_pos hb] at h10
  refine ⟨b - a, by omega, by omega, ⟨a, by omega⟩, decide (da = 1), ?_⟩
  funext r
  have hr := r.isLt
  have e1 : LL m (r.val + 1) = m r := by simp [LL, ext0]
  rw [← e1, h8 _ (by omega)]
  have hda1 : da = 1 ∨ da = -1 := by
    have h' : (da - 1) * (da + 1) = 0 := by linear_combination ha1
    rcases mul_eq_zero.1 h' with h | h
    · left; omega
    · right; omega
  unfold windingBlock
  simp only
  by_cases c1 : a < r.val + 1
  · by_cases c2 : b < r.val + 1
    · rw [if_pos c1, if_pos c2, if_neg (by omega)]; omega
    · rw [if_pos c1, if_neg c2, if_pos (by omega)]
      rcases hda1 with h | h <;> simp [h]
  · rw [if_neg c1, if_neg (by omega), if_neg (by omega)]; rfl

theorem block_inj {n ell : ℕ} (h1 : 1 ≤ ell) :
    Function.Injective (fun p : Fin (n - ell) × Bool => windingBlock n ell p.1.val p.2) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have ha := a.isLt; have hb := b.isLt
  have key : ∀ i, (if a.val < i ∧ i ≤ a.val + ell then (if s then (1 : ℤ) else -1) else 0) =
      if b.val < i ∧ i ≤ b.val + ell then (if t then 1 else -1) else 0 := by
    intro i
    have ca : a.val + ell < n := by omega
    have cb : b.val + ell < n := by omega
    rw [← LL_block ell a.val s ca, ← LL_block ell b.val t cb]
    simp only at h
    rw [h]
  have nz : ∀ u : Bool, (if u then (1 : ℤ) else -1) ≠ 0 := by intro u; cases u <;> simp
  have pa : a.val < a.val + 1 ∧ a.val + 1 ≤ a.val + ell := by omega
  have pb : b.val < b.val + 1 ∧ b.val + 1 ≤ b.val + ell := by omega
  have k1 := key (a.val + 1)
  have k2 := key (b.val + 1)
  have ns := nz s
  have nt := nz t
  have inj : (if s then (1 : ℤ) else -1) = (if t then (1 : ℤ) else -1) → s = t := by
    cases s <;> cases t <;> simp
  generalize (if s then (1 : ℤ) else -1) = σ at *
  generalize (if t then (1 : ℤ) else -1) = τ at *
  rw [if_pos pa] at k1
  rw [if_pos pb] at k2
  have c1 : b.val < a.val + 1 := by
    by_contra h'
    rw [if_neg (fun q => h' q.1)] at k1
    exact ns k1
  have c2 : a.val < b.val + 1 := by
    by_contra h'
    rw [if_neg (fun q => h' q.1)] at k2
    exact nt k2.symm
  have e : a = b := Fin.ext (by omega)
  subst e
  rw [if_pos pa] at k1
  rw [inj k1]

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

theorem fourier_energy {n : ℕ} (hn : 2 ≤ n) (m : Fin (n - 1) → ℤ) : windingFourier n m = (windingEnergy n m : ℝ) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let w : ℕ → ℝ := fun k => Real.sin (Real.pi * (k : ℝ) / n)
  have hw : SymW n w := by
    intro k h1 h2
    simp only [w]
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub h2.le, ← Real.sin_pi_sub]; congr 1; field_simp; ring
  have h1 : windingFourier n m = quadratic (periodKernel n (n - 1) w) (fun r => (m r : ℝ)) := by
    unfold windingFourier quadratic periodKernel
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [w]; ring
  have h2 : ∀ r s, periodKernel n (n - 1) w r s =
      (if r = s then 1 else 0) - (1 / 2) * (if s.val = r.val + 1 then 1 else 0) - (1 / 2) * (if r.val = s.val + 1 then 1 else 0) := by
    intro r s
    have hr := r.isLt; have hs := s.isLt
    have hc := congrFun (congrFun (kernel_complex hw) r) s
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply] at hc
    simp_rw [Matrix.mul_diagonal] at hc
    set R : ℤ := ((r.val + 1 : ℕ) : ℤ) with hR
    set S : ℤ := ((s.val + 1 : ℕ) : ℤ) with hS
    have h3 : ∀ k : Fin (n - 1), Umat n r k * ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) * Vmat n k s =
        (1 / 2) * (2 * ee n ((R - S) * ((k.val + 1 : ℕ) : ℤ)) - ee n ((R - S + 1) * ((k.val + 1 : ℕ) : ℤ))
          - ee n ((R - S - 1) * ((k.val + 1 : ℕ) : ℤ))) := by
      intro k
      have e1 : ((2 * sk n k * w (k.val + 1) : ℝ) : ℂ) = (1 / 2) * (4 * (sk n k : ℂ) ^ 2) := by
        have : w (k.val + 1) = sk n k := rfl
        rw [this]; push_cast; ring
      rw [e1, sk_sq]
      unfold Umat Vmat
      rw [show (R - S) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) by ring,
        show (R - S + 1) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) + ((k.val + 1 : ℕ) : ℤ) by ring,
        show (R - S - 1) * ((k.val + 1 : ℕ) : ℤ) = R * ((k.val + 1 : ℕ) : ℤ) + -(S * ((k.val + 1 : ℕ) : ℤ)) + -((k.val + 1 : ℕ) : ℤ) by ring]
      simp only [ee_add]
      have h4 : ee n ((k.val + 1 : ℕ) : ℤ) * ee n (-((k.val + 1 : ℕ) : ℤ)) = 1 := by
        rw [← ee_add, add_neg_cancel, ee_zero]
      linear_combination (1 / 2) * ee n (R * ((k.val + 1 : ℕ) : ℤ)) * ee n (-(S * ((k.val + 1 : ℕ) : ℤ))) * h4
    simp_rw [h3] at hc
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ee_sum (by omega),
      ee_sum (by omega), ee_sum (by omega)] at hc
    have d1 : ((n : ℤ) ∣ R - S) ↔ r = s := idx_dvd r s
    have aux : ∀ z : ℤ, -(n : ℤ) < z → z < n → ((n : ℤ) ∣ z ↔ z = 0) := by
      intro z h1 h2
      exact ⟨fun h => Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩), fun h => by rw [h]; exact dvd_zero _⟩
    have d2 : ((n : ℤ) ∣ R - S + 1) ↔ s.val = r.val + 1 := by
      rw [aux _ (by omega) (by omega)]; omega
    have d3 : ((n : ℤ) ∣ R - S - 1) ↔ r.val = s.val + 1 := by
      rw [aux _ (by omega) (by omega)]; omega
    simp only [d1, d2, d3] at hc
    apply Complex.ofReal_injective
    rw [hc]
    push_cast
    simp only [smul_eq_mul]
    split_ifs <;> push_cast <;> field_simp <;> ring
  rw [h1]
  have h3 : ∑ j : Fin (n - 2), (∑ r : Fin (n - 1), if r.val = j.val then m r else 0) *
    (∑ s : Fin (n - 1), if s.val = j.val + 1 then m s else 0) =
      ∑ r : Fin (n - 1), ∑ s : Fin (n - 1), m r * m s * (if s.val = r.val + 1 then 1 else 0) := by
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hr := r.isLt; have hs := s.isLt
    by_cases h : s.val = r.val + 1
    · rw [if_pos h, Finset.sum_eq_single (⟨r.val, by omega⟩ : Fin (n - 2))]
      · simp [h]
      · intro j _ hj
        rw [if_neg (fun h' => hj (Fin.ext h'.symm)), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h' : r.val = j.val
      · rw [if_neg (show ¬ s.val = j.val + 1 by omega), mul_zero]
      · rw [if_neg h', zero_mul]
  unfold windingEnergy
  rw [h3]
  push_cast
  unfold quadratic
  simp_rw [h2]
  have h4 : ∀ r s : Fin (n - 1), (m r : ℝ) * ((if r = s then 1 else 0) - (1 / 2) * (if s.val = r.val + 1 then 1 else 0) - (1 / 2) * (if r.val = s.val + 1 then 1 else 0)) * m s =
      (if r = s then (m r : ℝ) * m s else 0) - (1 / 2) * ((m r : ℝ) * m s * (if s.val = r.val + 1 then 1 else 0)) - (1 / 2) * ((m s : ℝ) * m r * (if r.val = s.val + 1 then 1 else 0)) := by
    intro r s; split_ifs <;> ring
  simp_rw [h4, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r s : Fin (n - 1) => (m s : ℝ) * m r * (if r.val = s.val + 1 then 1 else 0))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [sq]
  ring

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    (∀ m : Fin (n - 1) → ℤ, windingFourier n m = (windingEnergy n m : ℝ)) ∧
    (∀ m : Fin (n - 1) → ℤ, m ≠ 0 → 1 ≤ windingEnergy n m) ∧
    (∀ m : Fin (n - 1) → ℤ, windingEnergy n m = 1 ↔
      ∃ ell : ℕ, 1 ≤ ell ∧ ell < n ∧ ∃ a : Fin (n - ell), ∃ s : Bool,
        m = windingBlock n ell a.val s) ∧
    (∀ ell : ℕ, 1 ≤ ell → ell < n →
      {m : Fin (n - 1) → ℤ | ∃ a : Fin (n - ell), ∃ s : Bool,
        m = windingBlock n ell a.val s}.Finite ∧
      {m : Fin (n - 1) → ℤ | ∃ a : Fin (n - ell), ∃ s : Bool,
        m = windingBlock n ell a.val s}.ncard = 2 * (n - ell)) ∧
    (∀ ell : ℕ, 1 ≤ ell → ell < n → ∀ a : Fin (n - ell), ∀ s : Bool,
      ∀ k : Fin (n - 1),
      QAlgorithms.Papers.Independent.Information100.P37.quadratic (cosineMatrix n (k.val + 1) (n - 1))
        (fun j => (windingBlock n ell a.val s j : ℝ)) =
      (Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) * (ell : ℝ) / (n : ℝ)) /
        Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ))) ^ 2) := by
  refine ⟨fourier_energy hn, energy_ge hn, fun m => ⟨energy_one hn m, ?_⟩, fun ell h1 h2 => ?_,
    fun ell h1 h2 a s k => block_quad h1 h2 a s k⟩
  · rintro ⟨ell, h1, h2, a, s, rfl⟩
    exact energy_block hn h1 (by have := a.isLt; omega) s
  · have h : {m : Fin (n - 1) → ℤ | ∃ a : Fin (n - ell), ∃ s : Bool, m = windingBlock n ell a.val s} =
        Set.range (fun p : Fin (n - ell) × Bool => windingBlock n ell p.1.val p.2) := by
      ext m; constructor
      · rintro ⟨a, s, rfl⟩; exact ⟨(a, s), rfl⟩
      · rintro ⟨⟨a, s⟩, rfl⟩; exact ⟨a, s, rfl⟩
    rw [h]
    refine ⟨Set.finite_range _, ?_⟩
    rw [← Set.image_univ, Set.ncard_image_of_injective _ (block_inj h1), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
