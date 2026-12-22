import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

open QAlgorithms.Papers.Independent.Intakenext100.P23
open QAlgorithms.Papers.Independent.Information100.P37 (quadratic)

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

theorem logistic_integral {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    ∫ s : ℝ, Real.exp (u * s) / (1 + Real.exp s) = Real.pi / Real.sin (Real.pi * u) := by
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (u : ℂ)) (t := 1 - (u : ℂ))
    (by simpa using h0) (by simpa using h1)
  rw [Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one, one_mul] at hB
  have hI : Complex.betaIntegral (u : ℂ) (1 - (u : ℂ)) =
      ((∫ s : ℝ, Real.exp (u * s) / (1 + Real.exp s) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← Real.range_sigmoid, ← Set.image_univ,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt) Real.sigmoid_injective.injOn]
    rw [Measure.restrict_univ, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    have hs0 := Real.sigmoid_pos s
    have hs1 : 0 < 1 - Real.sigmoid s := by linarith [Real.sigmoid_lt_one s]
    have e1 : ((Real.sigmoid s : ℝ) : ℂ) ^ ((u : ℂ) - 1) = ((Real.sigmoid s ^ (u - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs0.le]; push_cast; rfl
    have e2 : (1 - ((Real.sigmoid s : ℝ) : ℂ)) ^ (1 - (u : ℂ) - 1) = (((1 - Real.sigmoid s) ^ (1 - u - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs1.le]; push_cast; rfl
    rw [e1, e2, abs_of_pos (mul_pos hs0 hs1), Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hE : 0 < 1 + Real.exp s := by positivity
    have f1 : Real.sigmoid s = Real.exp s / (1 + Real.exp s) := by
      unfold Real.sigmoid; rw [Real.exp_neg]; field_simp; ring
    have f2 : 1 - Real.sigmoid s = 1 / (1 + Real.exp s) := by rw [f1]; field_simp; ring
    have g1 : Real.sigmoid s * Real.sigmoid s ^ (u - 1) = Real.sigmoid s ^ u := by
      rw [Real.rpow_sub_one hs0.ne']; field_simp
    have g2 : (1 - Real.sigmoid s) * (1 - Real.sigmoid s) ^ (1 - u - 1) = (1 - Real.sigmoid s) ^ (1 - u) := by
      rw [Real.rpow_sub_one hs1.ne']; field_simp
    calc _ = (Real.sigmoid s * Real.sigmoid s ^ (u - 1)) * ((1 - Real.sigmoid s) * (1 - Real.sigmoid s) ^ (1 - u - 1)) := by ring
      _ = _ := by
        rw [g1, g2, f2, f1, Real.div_rpow (Real.exp_pos _).le hE.le, Real.div_rpow one_pos.le hE.le, Real.one_rpow,
          div_mul_div_comm, mul_one, ← Real.rpow_add hE, ← Real.exp_mul, add_sub_cancel, Real.rpow_one, mul_comm s u]
  rw [hI] at hB
  apply Complex.ofReal_injective
  rw [← hB]; push_cast; rfl

theorem logistic_integrable {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Integrable (fun s : ℝ => Real.exp (u * s) / (1 + Real.exp s)) := by
  by_contra h
  have h2 := logistic_integral h0 h1
  rw [integral_undef h] at h2
  have : 0 < Real.pi / Real.sin (Real.pi * u) :=
    div_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  linarith

theorem sech_term {n : ℕ} (l : Fin (n - 1)) (t : ℝ) :
    Real.exp (((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t) / Real.cosh (n * t) =
      2 * (Real.exp ((1 - ((l.val + 1 : ℕ) : ℝ) / n) * ((2 * n) * t)) / (1 + Real.exp ((2 * n) * t))) := by
  have hl := l.isLt
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e1 : (1 - ((l.val + 1 : ℕ) : ℝ) / n) * ((2 * n) * t) = ((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t + n * t := by
    field_simp; ring
  have e2 : Real.exp ((2 * n) * t) = Real.exp (n * t) * Real.exp (n * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, Real.exp_add, e2, Real.cosh_eq, Real.exp_neg]
  have := Real.exp_pos (n * t)
  field_simp
  ring

theorem sech_integral {n : ℕ} (l : Fin (n - 1)) :
    Integrable (fun t : ℝ => Real.exp (((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t) / Real.cosh (n * t)) ∧
    ∫ t : ℝ, Real.exp (((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t) / Real.cosh (n * t) =
      Real.pi / (n * Real.sin (Real.pi * (((l.val + 1 : ℕ) : ℝ) / n))) := by
  have hl := l.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl0 : (0 : ℝ) < ((l.val + 1 : ℕ) : ℝ) := by positivity
  have hl1 : ((l.val + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : l.val + 1 < n)
  have hy0 : 0 < ((l.val + 1 : ℕ) : ℝ) / n := by positivity
  have hy1 : ((l.val + 1 : ℕ) : ℝ) / n < 1 := (div_lt_one hn).2 hl1
  simp_rw [sech_term l]
  have hu0 : 0 < 1 - ((l.val + 1 : ℕ) : ℝ) / n := by linarith
  have hu1 : 1 - ((l.val + 1 : ℕ) : ℝ) / n < 1 := by linarith
  constructor
  · exact ((logistic_integrable hu0 hu1).comp_mul_left' (by positivity : (2 * (n : ℝ)) ≠ 0)).const_mul 2
  · rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun s => Real.exp ((1 - ((l.val + 1 : ℕ) : ℝ) / n) * s) / (1 + Real.exp s)) (2 * (n : ℝ)),
      logistic_integral hu0 hu1, mul_sub, mul_one, Real.sin_pi_sub, abs_of_pos (by positivity), smul_eq_mul]
    have : Real.sin (Real.pi * (((l.val + 1 : ℕ) : ℝ) / n)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    field_simp

theorem tele (a t : ℝ) (N : ℕ) :
    (∑ l ∈ Finset.range N, Real.exp ((a - 2 * ((l + 1 : ℕ) : ℝ)) * t)) * (2 * Real.sinh t) =
      Real.exp ((a - 1) * t) - Real.exp ((a - 1 - 2 * N) * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Real.sinh_eq]
    have e1 : Real.exp ((a - 2 * ((N + 1 : ℕ) : ℝ)) * t) * (2 * ((Real.exp t - Real.exp (-t)) / 2)) =
        Real.exp ((a - 1 - 2 * N) * t) - Real.exp ((a - 1 - 2 * ((N + 1 : ℕ) : ℝ)) * t) := by
      have : Real.exp ((a - 2 * ((N + 1 : ℕ) : ℝ)) * t) * (2 * ((Real.exp t - Real.exp (-t)) / 2)) =
        Real.exp ((a - 2 * ((N + 1 : ℕ) : ℝ)) * t) * Real.exp t - Real.exp ((a - 2 * ((N + 1 : ℕ) : ℝ)) * t) * Real.exp (-t) := by ring
      rw [this, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> push_cast <;> ring
    rw [e1]; ring

theorem halfP_even (n t : ℝ) : halfPIntegrand n |t| = halfPIntegrand n t := by
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h]; unfold halfPIntegrand
    rw [mul_neg, Real.cosh_neg, Real.sinh_neg, Real.sinh_neg, Real.cosh_neg, neg_div, div_neg]; ring

theorem halfP_nat {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) : halfPIntegrand n t =
    ∑ l : Fin (n - 1), Real.exp (((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t) / Real.cosh (n * t) := by
  have hs : Real.sinh t ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
  have hc := (Real.cosh_pos (n * t)).ne'
  have h := tele n t (n - 1)
  rw [Finset.sum_range] at h
  rw [← Finset.sum_div, eq_div_iff hc]
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero hs)
  rw [h]
  have e : (n : ℝ) - 1 - 2 * ((n - 1 : ℕ) : ℝ) = -((n : ℝ) - 1) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [e]
  have h2 : Real.sinh (((n : ℝ) - 1) * t) = Real.sinh (n * t) * Real.cosh t - Real.cosh (n * t) * Real.sinh t := by
    rw [sub_mul, one_mul, Real.sinh_sub]
  have h3 : Real.exp (((n : ℝ) - 1) * t) - Real.exp (-((n : ℝ) - 1) * t) = 2 * Real.sinh (((n : ℝ) - 1) * t) := by
    rw [Real.sinh_eq, neg_mul]; ring
  rw [h3, h2]
  unfold halfPIntegrand
  field_simp

theorem halfP_value {n : ℕ} (hn : 1 ≤ n) : halfPContinuation (n : ℝ) = replicaP n (1 / 2) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : 2 * ∫ t in Ioi (0 : ℝ), halfPIntegrand n t =
      ∑ l : Fin (n - 1), Real.pi / (n * Real.sin (Real.pi * (((l.val + 1 : ℕ) : ℝ) / n))) := by
    rw [← integral_comp_abs]
    simp_rw [halfP_even]
    have : (fun t : ℝ => halfPIntegrand n t) =ᵐ[volume] fun t =>
        ∑ l : Fin (n - 1), Real.exp (((n : ℝ) - 2 * ((l.val + 1 : ℕ) : ℝ)) * t) / Real.cosh (n * t) := by
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [h0] with t ht using halfP_nat hn ht
    rw [integral_congr_ae this, integral_finsetSum _ (fun l _ => (sech_integral l).1)]
    exact Finset.sum_congr rfl fun l _ => (sech_integral l).2
  have h2 := sym_half n (fun y => 1 / Real.sin (Real.pi * y)) (fun y => by
      rw [mul_sub, mul_one, Real.sin_pi_sub])
  have h3 : replicaP n (1 / 2) = ∑ l : Fin (n - 1), (((l.val + 1 : ℕ) : ℝ) / n) * (fun y => 1 / Real.sin (Real.pi * y)) (((l.val + 1 : ℕ) : ℝ) / n) := by
    unfold replicaP
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]; ring
  rw [h3, h2]
  unfold halfPContinuation
  have h4 : ∫ t in Ioi (0 : ℝ), halfPIntegrand n t =
      (1 / 2) * ∑ l : Fin (n - 1), Real.pi / (n * Real.sin (Real.pi * (((l.val + 1 : ℕ) : ℝ) / n))) := by linarith
  rw [h4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := Real.pi_pos.ne'
  field_simp

theorem exp_int {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  simpa [neg_mul] using this

theorem halfP_meas (n : ℝ) : AEStronglyMeasurable (halfPIntegrand n) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have hs : Real.sinh t ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact (ne_of_gt ht)
  have hc := (Real.cosh_pos (n * t)).ne'
  apply ContinuousAt.continuousWithinAt
  unfold halfPIntegrand
  exact ((Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt hs).mul
    (ContinuousAt.div (by fun_prop) (by fun_prop) hc)).sub continuousAt_const

theorem halfP_integrable {n : ℝ} (hn : 0 < n) : IntegrableOn (halfPIntegrand n) (Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => 2 * n * Real.exp (-(1 * t)) + Real.exp (-(n * t))) (Ioi 0) :=
    ((exp_int one_pos).const_mul (2 * n)).add (exp_int hn)
  refine Integrable.mono' hb (halfP_meas n) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  have hsp : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht0
  have hst : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht0.le
  have hx : 0 < n * t := mul_pos hn ht0
  have hC := Real.cosh_pos (n * t)
  have hC1 := Real.one_le_cosh (n * t)
  have hS : 0 < Real.sinh (n * t) := Real.sinh_pos_iff.2 hx
  have e1 := Real.cosh_sub_sinh t
  have e2 := Real.cosh_sub_sinh (n * t)
  have eq : halfPIntegrand n t = Real.exp (-t) / Real.sinh t * (Real.sinh (n * t) / Real.cosh (n * t)) -
      Real.exp (-(n * t)) / Real.cosh (n * t) := by
    rw [← e1, ← e2]; unfold halfPIntegrand; field_simp; ring
  have hT : Real.sinh (n * t) / Real.cosh (n * t) ≤ 2 * (n * t) := by
    rw [div_le_iff₀ hC]
    have h1 := Real.add_one_le_exp (-(2 * (n * t)))
    have h2 : Real.sinh (n * t) = Real.exp (n * t) * (1 - Real.exp (-(2 * (n * t)))) / 2 := by
      rw [Real.sinh_eq, mul_sub, ← Real.exp_add, show n * t + -(2 * (n * t)) = -(n * t) by ring, mul_one]
    have h3 : Real.exp (n * t) / 2 ≤ Real.cosh (n * t) := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-(n * t)); linarith
    have h4 := Real.exp_pos (n * t)
    rw [h2]
    calc Real.exp (n * t) * (1 - Real.exp (-(2 * (n * t)))) / 2 ≤ Real.exp (n * t) * (2 * (n * t)) / 2 := by
          gcongr; linarith
      _ = 2 * (n * t) * (Real.exp (n * t) / 2) := by ring
      _ ≤ _ := by gcongr
  have b1 : Real.exp (-t) / Real.sinh t * (Real.sinh (n * t) / Real.cosh (n * t)) ≤ 2 * n * Real.exp (-(1 * t)) := by
    calc _ ≤ Real.exp (-t) / t * (2 * (n * t)) := by gcongr
      _ = _ := by rw [one_mul]; field_simp
  have b2 : Real.exp (-(n * t)) / Real.cosh (n * t) ≤ Real.exp (-(n * t)) :=
    div_le_self (Real.exp_pos _).le hC1
  have c1 : 0 ≤ Real.exp (-t) / Real.sinh t * (Real.sinh (n * t) / Real.cosh (n * t)) := by positivity
  have c2 : 0 ≤ Real.exp (-(n * t)) / Real.cosh (n * t) := by positivity
  rw [Real.norm_eq_abs, eq, abs_le]
  have := Real.exp_pos (-(n * t))
  constructor <;> linarith [mul_pos (mul_pos two_pos hn) (Real.exp_pos (-(1 * t)))]

def dF (n t : ℝ) : ℝ := Real.cosh t / Real.sinh t * (t / Real.cosh (n * t) ^ 2)

theorem dF_deriv (t n : ℝ) : HasDerivAt (fun n => halfPIntegrand n t) (dF n t) n := by
  have hl : HasDerivAt (fun n : ℝ => n * t) t n := by simpa using (hasDerivAt_id n).mul_const t
  have hC := (Real.cosh_pos (n * t)).ne'
  have h := (((hl.sinh).div hl.cosh hC).const_mul (Real.cosh t / Real.sinh t)).sub_const 1
  refine h.congr_deriv ?_
  unfold dF
  congr 2
  have := Real.cosh_sq (n * t)
  linear_combination t * this

theorem dF_bound {t n : ℝ} (ht : 0 < t) (hn : 1 / 2 ≤ n) : ‖dF n t‖ ≤ 8 * Real.exp (-((1 / 2) * t)) := by
  have hsp : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hst : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht.le
  have hC := Real.cosh_pos (n * t)
  have e1 := Real.cosh_sub_sinh t
  have h0 : 0 ≤ dF n t := by unfold dF; have := Real.cosh_pos t; positivity
  rw [Real.norm_of_nonneg h0]
  set E := Real.exp ((1 / 2) * t) with hE
  have hEp : 0 < E := Real.exp_pos _
  have hE1 : (1 / 2) * t + 1 ≤ E := Real.add_one_le_exp _
  have h1 : t * Real.cosh t ≤ (1 + t) * Real.sinh t := by
    have : t * Real.exp (-t) ≤ t := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    nlinarith
  have h2 : E / 2 ≤ Real.cosh (n * t) := by
    have : E ≤ Real.exp (n * t) := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.cosh_eq]; have := Real.exp_pos (-(n * t)); linarith
  have h3 : dF n t = (t * Real.cosh t) / Real.sinh t / Real.cosh (n * t) ^ 2 := by unfold dF; ring
  rw [h3, Real.exp_neg, ← hE]
  calc (t * Real.cosh t) / Real.sinh t / Real.cosh (n * t) ^ 2 ≤ (2 * E) / (E / 2) ^ 2 := by
        have : (t * Real.cosh t) / Real.sinh t ≤ 2 * E := by
          rw [div_le_iff₀ hsp]; nlinarith
        gcongr
    _ = 8 * E⁻¹ := by field_simp; ring

theorem half_deriv : IntegrableOn halfPDerivativeIntegrand (Ioi 0) ∧
    HasDerivAt (fun n => ∫ t in Ioi (0 : ℝ), halfPIntegrand n t) (∫ t in Ioi (0 : ℝ), halfPDerivativeIntegrand t) 1 := by
  have hcongr : ∀ t ∈ Ioi (0 : ℝ), dF 1 t = halfPDerivativeIntegrand t := by
    intro t ht
    have := (Real.sinh_pos_iff.2 (show (0 : ℝ) < t from ht)).ne'
    have := (Real.cosh_pos t).ne'
    unfold dF halfPDerivativeIntegrand
    rw [one_mul]; field_simp
  have hmeas : AEStronglyMeasurable (dF 1) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have hs : Real.sinh t ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact (ne_of_gt ht)
    have hc := pow_ne_zero 2 (Real.cosh_pos (1 * t)).ne'
    apply ContinuousAt.continuousWithinAt
    unfold dF
    exact (Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt hs).mul
      (ContinuousAt.div (by fun_prop) (by fun_prop) hc)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := halfPIntegrand) (F' := dF) (x₀ := (1 : ℝ)) (s := Ioi (1 / 2)) (bound := fun t => 8 * Real.exp (-((1 / 2) * t)))
    (Ioi_mem_nhds (by norm_num)) (Eventually.of_forall fun n => halfP_meas n) (halfP_integrable one_pos) hmeas
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht n hn => dF_bound ht (le_of_lt hn)))
    ((exp_int (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 8)
    (Eventually.of_forall fun t n _ => dF_deriv t n)
  constructor
  · exact (integrableOn_congr_fun hcongr measurableSet_Ioi).1 h.1
  · have := h.2
    rwa [setIntegral_congr_fun measurableSet_Ioi hcongr] at this

theorem int_t_exp {r : ℝ} (hr : 0 < r) : IntegrableOn (fun t : ℝ => t * Real.exp (-(r * t))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-(r * t)) = 1 / r ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hr
  have h2 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(r * t)) = 1 / r ^ 2 := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
    simp only [Real.rpow_one] at h
    rw [h, Real.Gamma_two, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]
  refine ⟨?_, h2⟩
  by_contra h'
  rw [integral_undef h'] at h2
  have : 0 < 1 / r ^ 2 := by positivity
  linarith

theorem odd_sum : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have h1 : HasSum (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 / 4) := by
    refine (h.div_const 4).congr_fun fun k => ?_
    push_cast; rw [mul_pow, div_div, mul_comm]; norm_num
  have h2 : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have h3 := (h1.even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) h2.hasSum).unique h
  have h4 : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 8 := by linarith
  have h5 := h2.hasSum
  rw [h4] at h5
  exact_mod_cast h5

theorem deriv_integral : ∫ t in Ioi (0 : ℝ), halfPDerivativeIntegrand t = Real.pi ^ 2 / 8 := by
  let F : ℕ → ℝ → ℝ := fun k t => 4 * (t * Real.exp (-((4 * k + 2) * t)))
  have hr : ∀ k : ℕ, (0 : ℝ) < 4 * k + 2 := fun k => by positivity
  have hF1 : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := fun k => (int_t_exp (hr k)).1.const_mul 4
  have hF2 : ∀ k, ∫ t in Ioi (0 : ℝ), F k t = 1 / (2 * (k : ℝ) + 1) ^ 2 := by
    intro k
    simp only [F]
    rw [integral_const_mul, (int_t_exp (hr k)).2]
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have e : (4 * (k : ℝ) + 2) = 2 * (2 * k + 1) := by ring
    rw [e]; field_simp; norm_num
  have hF3 : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ = 1 / (2 * (k : ℝ) + 1) ^ 2 := by
    intro k
    rw [← hF2 k]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    exact Real.norm_of_nonneg (by simp only [F]; positivity)
  have h := hasSum_integral_of_summable_integral_norm hF1 (by simp_rw [hF3]; exact odd_sum.summable)
  simp_rw [hF2] at h
  rw [odd_sum.unique h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  set q := Real.exp (-(4 * t)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq]; exact (Real.exp_lt_exp.2 (by linarith : -(4 * t) < 0)).trans_eq Real.exp_zero
  have e1 : ∀ k : ℕ, F k t = 4 * t * Real.exp (-(2 * t)) * q ^ k := by
    intro k
    simp only [F]
    rw [hq, ← Real.exp_nat_mul, mul_assoc (4 * t), ← Real.exp_add, ← mul_assoc]; congr 2; ring
  simp_rw [e1]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
  unfold halfPDerivativeIntegrand
  have e2 : Real.sinh t * Real.cosh t * (4 * Real.exp (-(2 * t))) = 1 - q := by
    rw [Real.sinh_eq, Real.cosh_eq, hq]
    have g1 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    have g2 : Real.exp (-(4 * t)) = Real.exp (-t) * Real.exp (-t) * (Real.exp (-t) * Real.exp (-t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have g3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [g1, g2]
    linear_combination (Real.exp t * Real.exp (-t) + 1) * g3
  have hsp : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht0
  have hC := Real.cosh_pos t
  have hE := Real.exp_pos (-(2 * t))
  rw [← e2]
  field_simp

theorem solution :
    (∀ n : ℝ, 0 < n → IntegrableOn (halfPIntegrand n) (Ioi 0)) ∧
    (∀ n : ℕ, 1 ≤ n → halfPContinuation (n : ℝ) = replicaP n (1 / 2)) ∧
    HasDerivAt halfPContinuation (Real.pi / 8) 1 ∧
    IntegrableOn halfPDerivativeIntegrand (Ioi 0) ∧
    (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), halfPDerivativeIntegrand t) =
      Real.pi / 8 := by
  have hpi := Real.pi_pos.ne'
  refine ⟨fun n hn => halfP_integrable hn, fun n hn => halfP_value hn, ?_, half_deriv.1, ?_⟩
  · have h0 : ∫ t in Ioi (0 : ℝ), halfPIntegrand 1 t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        have := (Real.sinh_pos_iff.2 (show (0 : ℝ) < t from ht)).ne'
        have := (Real.cosh_pos t).ne'
        unfold halfPIntegrand; rw [one_mul]; field_simp; ring
    have h1 : HasDerivAt (fun n : ℝ => n / Real.pi) (1 / Real.pi) 1 := (hasDerivAt_id (1 : ℝ)).div_const _
    have h := h1.mul half_deriv.2
    rw [h0, deriv_integral, mul_zero, zero_add] at h
    refine h.congr_deriv ?_
    field_simp
  · rw [deriv_integral]; field_simp
