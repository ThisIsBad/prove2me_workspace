import Mathlib

open Real MeasureTheory Set Filter Topology

lemma ga9_integral_log_mul_exp_neg :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have h1 := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have h2 : HasDerivAt Complex.Gamma
      (∫ t : ℝ in Ioi 0, (t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ))) 1 := by
    apply h1.congr_of_eventuallyEq
    have : ∀ᶠ s in 𝓝 (1:ℂ), 0 < s.re :=
      (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp)
    filter_upwards [this] with s hs
    exact Complex.Gamma_eq_integral hs
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma
      (∫ t : ℝ in Ioi 0, (t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ))).re 1 := by
    have he : (fun x : ℝ => (Complex.Gamma (x : ℂ)).re) = Real.Gamma := by
      ext x; rw [Complex.Gamma_ofReal]; simp
    rw [he] at h3
    simpa using h3
  have h5 := Real.hasDerivAt_Gamma_one
  have h6 := h4.unique h5
  have h7 : (∫ t : ℝ in Ioi 0, (t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)))
      = ((∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    have : ∀ t : ℝ, (t:ℂ) ^ ((1:ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
        ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by intro t; simp
    simp_rw [this]
    exact integral_ofReal
  rw [h7, Complex.ofReal_re] at h6
  exact h6

lemma ga9_integrableOn_log_mul_exp (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun v => Real.log v * Real.exp (-(δ * v))) (Ioi 0) := by
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hmeas : Measurable (fun v : ℝ => Real.log v * Real.exp (-(δ * v))) := by fun_prop
  apply IntegrableOn.union
  · have hlog : IntegrableOn Real.log (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have : Real.exp (-(δ * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [hv.1]
    have h0 : 0 ≤ |Real.log v| := abs_nonneg _
    nlinarith
  · have hint : IntegrableOn (fun v : ℝ => v * Real.exp (-δ * v)) (Ioi 1) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := δ)
        (by norm_num) (by norm_num) hδ
      simp only [Real.rpow_one] at this
      exact this.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hint.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : (1:ℝ) < v := hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.log_pos hv1)]
    have : Real.log v ≤ v := by
      have := Real.log_le_sub_one_of_pos (show 0 < v by linarith); linarith
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

lemma ga9_integral_exp_scaled (δ : ℝ) (hδ : 0 < δ) :
    ∫ v in Ioi (0:ℝ), Real.exp (-(δ * v)) = 1 / δ := by
  have := integral_exp_mul_Ioi (a := -δ) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  rw [this]; field_simp

lemma ga9_integrableOn_exp_scaled (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun v => Real.exp (-(δ * v))) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 hδ
  simpa [neg_mul] using this

lemma ga9_integral_log_mul_exp_scaled (δ : ℝ) (hδ : 0 < δ) :
    ∫ v in Ioi (0:ℝ), Real.log v * Real.exp (-(δ * v)) =
      (-Real.eulerMascheroniConstant - Real.log δ) / δ := by
  have h1 := integral_comp_mul_left_Ioi (fun u => Real.log u * Real.exp (-u)) 0 hδ
  rw [mul_zero, ga9_integral_log_mul_exp_neg, smul_eq_mul] at h1
  have h2 : ∫ x in Ioi (0:ℝ), Real.log (δ * x) * Real.exp (-(δ*x)) =
      ∫ x in Ioi (0:ℝ), (Real.log δ * Real.exp (-(δ*x)) + Real.log x * Real.exp (-(δ*x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only
    rw [Real.log_mul hδ.ne' (ne_of_gt hx)]; ring
  rw [h2, integral_add, integral_const_mul, ga9_integral_exp_scaled δ hδ] at h1
  · field_simp at h1 ⊢
    linarith
  · exact (ga9_integrableOn_exp_scaled δ hδ).const_mul _
  · exact ga9_integrableOn_log_mul_exp δ hδ

lemma ga9_euler_log (s : ℝ) (hs : 1 < s) :
    riemannZeta (s:ℂ) = ((Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p:ℝ) ^ (-s))) : ℝ) : ℂ) := by
  have h := riemannZeta_eulerProduct_exp_log (s := (s:ℂ)) (by simpa using hs)
  have hterm : ∀ p : Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-(s:ℂ))) =
      ((-Real.log (1 - (p:ℝ) ^ (-s)) : ℝ) : ℂ) := by
    intro p
    have hp : (0:ℝ) ≤ (p:ℝ) := Nat.cast_nonneg _
    have hlt : (p:ℝ) ^ (-s) < 1 := by
      apply Real.rpow_lt_one_of_one_lt_of_neg
      · exact_mod_cast p.prop.one_lt
      · linarith
    have h1 : (0:ℝ) ≤ 1 - (p:ℝ) ^ (-s) := by linarith
    rw [Complex.ofReal_neg, Complex.ofReal_log h1, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow hp, Complex.ofReal_neg, Complex.ofReal_natCast]
  simp_rw [hterm] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  exact h.symm

lemma ga9_zeta_log_limit :
    Tendsto (fun δ : ℝ => (∑' p : Nat.Primes, -Real.log (1 - (p:ℝ) ^ (-(1 + δ)))) + Real.log δ)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right
  have hmap : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [mem_Ioi] at hδ ⊢; linarith
  have h2 := h1.comp hmap
  have hid : Tendsto (fun δ : ℝ => ((δ:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  have h3 := (hid.mul h2).add (tendsto_const_nhds (x := (1:ℂ)))
  rw [zero_mul, zero_add] at h3
  have h5 := (Complex.continuous_re.tendsto _).comp h3
  rw [Complex.one_re] at h5
  have h6 := h5.log one_ne_zero
  rw [Real.log_one] at h6
  apply h6.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [mem_Ioi] at hδ
  simp only [Function.comp_apply]
  have hδ' : (δ:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hδ)
  have hz := ga9_euler_log (1 + δ) (by linarith)
  have hsimp : (δ:ℂ) * (riemannZeta ((1 + δ : ℝ) : ℂ) - 1 / (((1 + δ : ℝ) : ℂ) - 1)) + 1 =
      (δ:ℂ) * riemannZeta ((1 + δ : ℝ) : ℂ) := by
    push_cast
    rw [add_sub_cancel_left, mul_sub, mul_one_div_cancel hδ']
    ring
  rw [hsimp, hz, ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.log_mul (ne_of_gt hδ) (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma ga9_h_bounds (y : ℝ) (_hy0 : 0 ≤ y) (hy : y ≤ 1/2) :
    0 ≤ -Real.log (1 - y) - y ∧ -Real.log (1 - y) - y ≤ 2 * y^2 := by
  have h1 : 0 < 1 - y := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos h1; linarith
  · have h2 : -Real.log (1 - y) = Real.log (1 / (1 - y)) := by
      rw [Real.log_div one_ne_zero h1.ne', Real.log_one]; ring
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1/(1-y) by positivity)
    have h4 : 1/(1-y) ≤ 1 + y + 2*y^2 := by
      rw [div_le_iff₀ h1]
      nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0:ℝ) ≤ 1 - 2*y)]
    linarith

lemma ga9_prime_rpow_le (p : Nat.Primes) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ (p:ℝ) ^ (-(1+δ)) ∧ (p:ℝ) ^ (-(1+δ)) ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/2 := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  refine ⟨Real.rpow_nonneg (by linarith) _, ?_, ?_⟩
  · have := Real.rpow_le_rpow_of_exponent_le (x := (p:ℝ)) (by linarith)
      (show -(1+δ) ≤ -1 by linarith)
    rwa [Real.rpow_neg_one] at this
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2

lemma ga9_h_bound_p (p : Nat.Primes) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ -Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ)) ∧
    -Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ)) ≤ 2 * (p:ℝ) ^ (-2:ℝ) := by
  obtain ⟨h0, h1, h2⟩ := ga9_prime_rpow_le p δ hδ
  obtain ⟨b1, b2⟩ := ga9_h_bounds _ h0 (le_trans h1 h2)
  refine ⟨b1, le_trans b2 ?_⟩
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have : (p:ℝ) ^ (-2:ℝ) = ((p:ℝ)⁻¹) ^ 2 := by
    rw [Real.rpow_neg hp0, inv_pow]; norm_cast
  rw [this]
  have := pow_le_pow_left₀ h0 h1 2
  linarith

lemma ga9_hsum_summable (δ : ℝ) (hδ : 0 ≤ δ) :
    Summable (fun p : Nat.Primes => -Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ))) := by
  refine Summable.of_nonneg_of_le (fun p => (ga9_h_bound_p p δ hδ).1)
    (fun p => (ga9_h_bound_p p δ hδ).2) ?_
  exact (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2

lemma ga9_hsum_tendsto :
    Tendsto (fun δ : ℝ => ∑' p : Nat.Primes, (-Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ))))
      (𝓝[>] 0) (𝓝 (∑' p : Nat.Primes, (-Real.log (1 - (p:ℝ) ^ (-(1+0:ℝ))) -
        (p:ℝ) ^ (-(1+0:ℝ))))) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun p : Nat.Primes => 2 * ((p:ℝ) ^ (-2:ℝ)))
  · exact (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2
  · intro p
    have hp : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt
    have hr : ContinuousAt (fun δ : ℝ => (p:ℝ) ^ (-(1+δ))) 0 :=
      ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl (by linarith))
    have hne : 1 - (p:ℝ) ^ (-(1+0:ℝ)) ≠ 0 := by
      have : (p:ℝ) ^ (-(1+0:ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
      linarith
    have hc : ContinuousAt
        (fun δ : ℝ => -Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ))) 0 :=
      ((continuousAt_const.sub hr).log hne).neg.sub hr
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    intro p
    simp only [mem_Ioi] at hδ
    obtain ⟨b1, b2⟩ := ga9_h_bound_p p δ hδ.le
    rw [Real.norm_eq_abs, abs_of_nonneg b1]
    exact b2

noncomputable def ga9S (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p:ℝ)

noncomputable def ga9A (v : ℝ) : ℝ := ga9S (Real.exp v)

lemma ga9S_nonneg (x : ℝ) : 0 ≤ ga9S x := Finset.sum_nonneg (fun p _ => by positivity)

lemma ga9S_mono {x y : ℝ} (h : x ≤ y) : ga9S x ≤ ga9S y := by
  unfold ga9S
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Nat.primesLE_mono (Nat.floor_le_floor h)
  · intro i _ _; positivity

lemma ga9S_le_log (x : ℝ) (hx : 1 ≤ x) : ga9S x ≤ 1 + Real.log x := by
  unfold ga9S
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hx)
  have hsub : Nat.primesLE N ⊆ Finset.Icc 1 N := by
    intro p hp
    have := Nat.mem_primesLE.mp hp
    simp only [Finset.mem_Icc]; exact ⟨this.2.one_lt.le, this.1⟩
  calc ∑ p ∈ Nat.primesLE N, 1 / (p:ℝ) ≤ ∑ i ∈ Finset.Icc 1 N, 1 / (i:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = (harmonic N : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
    _ ≤ 1 + Real.log x := by
        have : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
        have h0 : (0:ℝ) < N := by exact_mod_cast hN1
        linarith [Real.log_le_log h0 this]

lemma ga9A_measurable : Measurable ga9A := by
  unfold ga9A ga9S
  exact (measurable_from_nat (f := fun n : ℕ => ∑ p ∈ Nat.primesLE n, 1 / (p:ℝ))).comp
    (Nat.measurable_floor.comp Real.measurable_exp)

lemma ga9A_le (v : ℝ) (hv : 0 ≤ v) : ga9A v ≤ 1 + v := by
  unfold ga9A
  have := ga9S_le_log (Real.exp v) (by simpa using Real.one_le_exp hv)
  rwa [Real.log_exp] at this

lemma ga9_integrableOn_id_exp (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun v : ℝ => v * Real.exp (-(δ * v))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := δ)
    (by norm_num) (by norm_num) hδ
  simp only [Real.rpow_one] at this
  refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [neg_mul]

lemma ga9_integrableOn_A_exp (δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun v => ga9A v * (δ * Real.exp (-(δ * v)))) (Ioi 0) := by
  have hb : IntegrableOn (fun v : ℝ => δ * Real.exp (-(δ * v)) + δ * (v * Real.exp (-(δ * v))))
      (Ioi 0) :=
    ((ga9_integrableOn_exp_scaled δ hδ).const_mul δ).add
      ((ga9_integrableOn_id_exp δ hδ).const_mul δ)
  refine hb.mono' ?_ ?_
  · exact (ga9A_measurable.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : (0:ℝ) < v := hv
    have hA0 : 0 ≤ ga9A v := ga9S_nonneg _
    have hA1 := ga9A_le v hv0.le
    have he : 0 < δ * Real.exp (-(δ * v)) := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA0, abs_of_pos he]
    nlinarith

lemma ga9_P_eq_integral (δ : ℝ) (hδ : 0 < δ) :
    ∑' p : Nat.Primes, (p:ℝ) ^ (-(1+δ)) =
      ∫ v in Ioi (0:ℝ), ga9A v * (δ * Real.exp (-(δ * v))) := by
  set F : Nat.Primes → ℝ → ℝ := fun p v =>
    (Ici (Real.log p)).indicator (fun v => (1/(p:ℝ)) * (δ * Real.exp (-(δ * v)))) v with hF
  have hint_exp : IntegrableOn (fun v => δ * Real.exp (-(δ * v))) (Ioi 0) :=
    (ga9_integrableOn_exp_scaled δ hδ).const_mul δ
  have hFint : ∀ p, Integrable (F p) (volume.restrict (Ioi 0)) := by
    intro p
    exact (hint_exp.const_mul (1/(p:ℝ))).indicator measurableSet_Ici
  have hFval : ∀ p : Nat.Primes, ∫ v in Ioi (0:ℝ), F p v = (p:ℝ) ^ (-(1+δ)) := by
    intro p
    have hp1 : (1:ℝ) < p := by exact_mod_cast p.prop.one_lt
    have hp0 : (0:ℝ) < p := by linarith
    have hlogp : 0 < Real.log p := Real.log_pos hp1
    simp only [hF]
    rw [setIntegral_indicator measurableSet_Ici]
    have hsub : Ioi (0:ℝ) ∩ Ici (Real.log p) = Ici (Real.log p) :=
      inter_eq_right.mpr (Ici_subset_Ioi.mpr hlogp)
    rw [hsub, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_const_mul]
    have := integral_exp_mul_Ioi (a := -δ) (by linarith) (Real.log p)
    simp only [neg_mul] at this
    rw [this, Real.rpow_def_of_pos hp0,
      show Real.log p * (-(1+δ)) = -Real.log p + -(δ * Real.log p) by ring, Real.exp_add,
      Real.exp_neg (Real.log p), Real.exp_log hp0]
    field_simp
  have hFnorm : ∀ p : Nat.Primes, ∫ v in Ioi (0:ℝ), ‖F p v‖ = (p:ℝ) ^ (-(1+δ)) := by
    intro p
    rw [← hFval p]
    congr 1; funext v
    rw [Real.norm_eq_abs, abs_of_nonneg]
    simp only [hF]; apply Set.indicator_nonneg; intro v _; positivity
  have hsum : Summable fun p : Nat.Primes => ∫ v in Ioi (0:ℝ), ‖F p v‖ := by
    simp_rw [hFnorm]; exact Nat.Primes.summable_rpow.mpr (by linarith)
  have key := integral_tsum_of_summable_integral_norm hFint hsum
  simp_rw [hFval] at key
  rw [key]
  congr 1; funext v
  set c := δ * Real.exp (-(δ * v)) with hc
  set N := ⌊Real.exp v⌋₊ with hN
  let G : ℕ → ℝ := fun n => if n ∈ Nat.primesLE N then 1 / (n:ℝ) * c else 0
  have hFG : ∀ p : Nat.Primes, F p v = G p := by
    intro p
    have hp0 : (0:ℝ) < p := by exact_mod_cast p.prop.pos
    have hiff : Real.log p ≤ v ↔ (p:ℕ) ≤ N := by
      rw [Real.log_le_iff_le_exp hp0, hN, Nat.le_floor_iff (Real.exp_pos v).le]
    simp only [hF, G, Set.indicator_apply, Set.mem_Ici, Nat.mem_primesLE]
    by_cases h : Real.log p ≤ v
    · rw [if_pos h, if_pos ⟨hiff.mp h, p.prop⟩]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'.1))]
  simp_rw [hFG]
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := fun a b h => Subtype.ext h
  have hsupp : Function.support G ⊆ Set.range (fun p : Nat.Primes => (p : ℕ)) := by
    intro n hn
    simp only [Function.mem_support, G] at hn
    by_cases h : n ∈ Nat.primesLE N
    · exact ⟨⟨n, Nat.prime_of_mem_primesLE h⟩, rfl⟩
    · exact absurd (if_neg h) hn
  have hT : (∑' i : Nat.Primes, G i) = ∑' n : ℕ, G n := hinj.tsum_eq hsupp
  rw [hT, tsum_eq_sum (s := Nat.primesLE N)]
  · unfold ga9A ga9S
    rw [← hN, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [G, if_pos hn]
  · intro n hn
    simp only [G, if_neg hn]

noncomputable def ga9e (L : ℝ) (v : ℝ) : ℝ := ga9A v - Real.log v - L

lemma ga9_integrableOn_e (L V : ℝ) (hV : 0 < V) :
    IntegrableOn (fun v => ga9e L v) (Ioc 0 V) := by
  have hA : IntegrableOn ga9A (Ioc 0 V) := by
    refine (integrableOn_const (C := ga9A V) (s := Ioc (0:ℝ) V) measure_Ioc_lt_top.ne).mono'
      ga9A_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h0 : 0 ≤ ga9A v := ga9S_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact ga9S_mono (Real.exp_le_exp.mpr hv.2)
  have hlog : IntegrableOn Real.log (Ioc 0 V) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hV.le).mp
      intervalIntegral.intervalIntegrable_log'
  have := (hA.sub hlog).sub (integrableOn_const (C := L) (s := Ioc (0:ℝ) V) measure_Ioc_lt_top.ne)
  exact this

lemma ga9_abelian_id (L δ : ℝ) (hδ : 0 < δ) :
    (∑' p : Nat.Primes, (p:ℝ) ^ (-(1+δ))) + Real.log δ =
      (L - Real.eulerMascheroniConstant) +
        ∫ v in Ioi (0:ℝ), ga9e L v * (δ * Real.exp (-(δ * v))) := by
  have h1 := ga9_P_eq_integral δ hδ
  have hAi := ga9_integrableOn_A_exp δ hδ
  have hli : IntegrableOn (fun v => Real.log v * (δ * Real.exp (-(δ * v)))) (Ioi 0) := by
    have : IntegrableOn (fun v => δ * (Real.log v * Real.exp (-(δ * v)))) (Ioi 0) :=
      (ga9_integrableOn_log_mul_exp δ hδ).const_mul δ
    exact this.congr_fun (fun v _ => by ring) measurableSet_Ioi
  have hwi : IntegrableOn (fun v => L * (δ * Real.exp (-(δ * v)))) (Ioi 0) :=
    ((ga9_integrableOn_exp_scaled δ hδ).const_mul δ).const_mul L
  have hsplit : ∫ v in Ioi (0:ℝ), ga9e L v * (δ * Real.exp (-(δ * v))) =
      (∫ v in Ioi (0:ℝ), ga9A v * (δ * Real.exp (-(δ * v)))) -
      (∫ v in Ioi (0:ℝ), Real.log v * (δ * Real.exp (-(δ * v)))) -
      (∫ v in Ioi (0:ℝ), L * (δ * Real.exp (-(δ * v)))) := by
    have hAl : IntegrableOn (fun v => ga9A v * (δ * Real.exp (-(δ * v))) -
        Real.log v * (δ * Real.exp (-(δ * v)))) (Ioi 0) := hAi.sub hli
    rw [← integral_sub hAi hli, ← integral_sub hAl hwi]
    congr 1; funext v; simp only [ga9e]; ring
  have hlogint : ∫ v in Ioi (0:ℝ), Real.log v * (δ * Real.exp (-(δ * v))) =
      -Real.eulerMascheroniConstant - Real.log δ := by
    have : ∫ v in Ioi (0:ℝ), Real.log v * (δ * Real.exp (-(δ * v))) =
        δ * ∫ v in Ioi (0:ℝ), Real.log v * Real.exp (-(δ * v)) := by
      rw [← integral_const_mul]; congr 1; funext v; ring
    rw [this, ga9_integral_log_mul_exp_scaled δ hδ]; field_simp
  have hLint : ∫ v in Ioi (0:ℝ), L * (δ * Real.exp (-(δ * v))) = L := by
    rw [integral_const_mul, integral_const_mul, ga9_integral_exp_scaled δ hδ]; field_simp
  rw [hsplit, ← h1, hlogint, hLint]; ring

lemma ga9_abelian (L : ℝ)
    (hL : Tendsto (fun x => ga9S x - Real.log (Real.log x)) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => (∑' p : Nat.Primes, (p:ℝ) ^ (-(1+δ))) + Real.log δ) (𝓝[>] 0)
      (𝓝 (L - Real.eulerMascheroniConstant)) := by
  have hlim : Tendsto (fun δ : ℝ => ∫ v in Ioi (0:ℝ), ga9e L v * (δ * Real.exp (-(δ * v))))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hL' := hL.comp Real.tendsto_exp_atTop
    have hev : ∀ᶠ v in atTop, |ga9e L v| < ε / 2 := by
      have := (Metric.tendsto_nhds.mp hL') (ε/2) (by linarith)
      filter_upwards [this] with v hv
      simp only [Function.comp_apply, Real.log_exp, Real.dist_eq] at hv
      simp only [ga9e, ga9A]
      exact hv
    obtain ⟨V, hV⟩ := eventually_atTop.mp hev
    have hV₁pos : 0 < max V 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have heint := ga9_integrableOn_e L (max V 1) hV₁pos
    have hK0 : 0 ≤ ∫ v in Ioc 0 (max V 1), |ga9e L v| :=
      setIntegral_nonneg measurableSet_Ioc (fun v _ => abs_nonneg _)
    set K := ∫ v in Ioc 0 (max V 1), |ga9e L v| with hK
    refine ⟨ε / (2 * (K + 1)), by positivity, ?_⟩
    intro δ hδ hdist
    simp only [mem_Ioi] at hδ
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    rw [abs_of_pos hδ] at hdist
    have h1 : Integrable ((Ioc 0 (max V 1)).indicator (fun v => |ga9e L v|)) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr heint.abs
    have hi1 : Integrable (fun v => δ * (Ioc 0 (max V 1)).indicator (fun v => |ga9e L v|) v)
        (volume.restrict (Ioi 0)) := h1.restrict.const_mul δ
    have hi2 : Integrable (fun v => ε / 2 * (δ * Real.exp (-(δ * v))))
        (volume.restrict (Ioi 0)) :=
      ((ga9_integrableOn_exp_scaled δ hδ).const_mul δ).const_mul (ε/2)
    have hgint : Integrable (fun v => δ * (Ioc 0 (max V 1)).indicator (fun v => |ga9e L v|) v +
        ε / 2 * (δ * Real.exp (-(δ * v)))) (volume.restrict (Ioi 0)) := hi1.add hi2
    have hbound : ∀ᵐ v ∂(volume.restrict (Ioi 0)),
        ‖ga9e L v * (δ * Real.exp (-(δ * v)))‖ ≤
          δ * (Ioc 0 (max V 1)).indicator (fun v => |ga9e L v|) v +
            ε / 2 * (δ * Real.exp (-(δ * v))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : (0:ℝ) < v := hv
      have hw0 : 0 < δ * Real.exp (-(δ * v)) := by positivity
      have hw1 : δ * Real.exp (-(δ * v)) ≤ δ := by
        have : Real.exp (-(δ * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw0]
      by_cases hvV : v ≤ max V 1
      · rw [Set.indicator_of_mem (show v ∈ Ioc 0 (max V 1) from ⟨hv0, hvV⟩)]
        have := abs_nonneg (ga9e L v)
        nlinarith
      · push Not at hvV
        rw [Set.indicator_of_notMem (show v ∉ Ioc 0 (max V 1) from fun h => by linarith [h.2])]
        have := hV v (le_trans (le_max_left _ _) hvV.le)
        nlinarith
    have hnorm := norm_integral_le_of_norm_le hgint hbound
    have hgval : ∫ v in Ioi (0:ℝ), (δ * (Ioc 0 (max V 1)).indicator (fun v => |ga9e L v|) v +
        ε / 2 * (δ * Real.exp (-(δ * v)))) = δ * K + ε / 2 := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr Ioc_subset_Ioi_self, integral_const_mul,
        ga9_integral_exp_scaled δ hδ, ← hK]
      field_simp
      try ring
    rw [Real.norm_eq_abs, hgval] at hnorm
    have h3 : δ * K ≤ ε / (2 * (K + 1)) * K := mul_le_mul_of_nonneg_right hdist.le hK0
    have h4 : ε / (2 * (K + 1)) * K < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have := hlim.const_add (L - Real.eulerMascheroniConstant)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (ga9_abelian_id L δ hδ).symm

lemma ga9_identify (L : ℝ)
    (hL : Tendsto (fun x => ga9S x - Real.log (Real.log x)) atTop (𝓝 L)) :
    L = Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hA := ga9_abelian L hL
  have hZ := ga9_zeta_log_limit
  have hH := ga9_hsum_tendsto
  have hsum := hA.add hH
  have hZ' : Tendsto (fun δ : ℝ => ((∑' p : Nat.Primes, (p:ℝ) ^ (-(1+δ))) + Real.log δ) +
      ∑' p : Nat.Primes, (-Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ))))
      (𝓝[>] 0) (𝓝 0) := by
    apply hZ.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [mem_Ioi] at hδ
    have : ∑' p : Nat.Primes, -Real.log (1 - (p:ℝ) ^ (-(1 + δ))) =
        (∑' p : Nat.Primes, (p:ℝ) ^ (-(1+δ))) +
          ∑' p : Nat.Primes, (-Real.log (1 - (p:ℝ) ^ (-(1+δ))) - (p:ℝ) ^ (-(1+δ))) := by
      rw [← Summable.tsum_add (Nat.Primes.summable_rpow.mpr (by linarith))
        (ga9_hsum_summable δ hδ.le)]
      congr 1; funext p; ring
    rw [this]; ring
  have huniq := tendsto_nhds_unique hsum hZ'
  have hH0 : ∑' p : Nat.Primes, (-Real.log (1 - (p:ℝ) ^ (-(1+0:ℝ))) - (p:ℝ) ^ (-(1+0:ℝ))) =
      -∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
    rw [← tsum_neg]; congr 1; funext p
    simp only [add_zero, Real.rpow_neg_one, one_div]; ring
  rw [hH0] at huniq
  linarith

noncomputable def ga9g (t : ℝ) : ℝ := (Real.log t + 1) / (t * Real.log t) ^ 2

lemma ga9_hasDerivAt_f (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (x * Real.log x)⁻¹) (-ga9g t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)
  have h2 := h1.inv (mul_ne_zero ht0 hl)
  refine h2.congr_deriv ?_
  unfold ga9g
  rw [mul_inv_cancel₀ ht0]
  simp only [Pi.mul_apply]
  ring

lemma ga9_g_contOn (a b : ℝ) (ha : 1 < a) : ContinuousOn ga9g (Set.Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  have : (t * Real.log t) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ht0 hl)
  unfold ga9g
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

lemma ga9_abel (b : ℝ) (hb : 2 ≤ b) :
    ga9S b = Chebyshev.theta b / (b * Real.log b) +
      ∫ t in (2:ℝ)..b, Chebyshev.theta t * ga9g t := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
  have hc0 : c 0 = 0 := by simp [c, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hθ : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hderiv : ∀ t ∈ Set.Icc (2:ℝ) b,
      deriv (fun x : ℝ => (x * Real.log x)⁻¹) t = -ga9g t :=
    fun t ht => (ga9_hasDerivAt_f t (by linarith [ht.1])).deriv
  have hgcont := ga9_g_contOn 2 b (by norm_num)
  have key := sum_mul_eq_sub_integral_mul₁ c (f := fun x : ℝ => (x * Real.log x)⁻¹) hc0 hc1 b
    (fun t ht => (ga9_hasDerivAt_f t (by linarith [ht.1])).differentiableAt)
    ((hgcont.neg.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  have hL : ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, (fun x : ℝ => (x * Real.log x)⁻¹) k * c k = ga9S b := by
    unfold ga9S
    rw [Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c]
    split_ifs with h
    · have hk : (1:ℝ) < k := by exact_mod_cast h.one_lt
      have hl : Real.log k ≠ 0 := (Real.log_pos hk).ne'
      have hk0 : (k:ℝ) ≠ 0 := by linarith
      field_simp
    · simp
  rw [hL] at key
  simp_rw [hθ] at key
  rw [key]
  have hint : ∫ t in Set.Ioc 2 b, deriv (fun x : ℝ => (x * Real.log x)⁻¹) t * Chebyshev.theta t =
      -∫ t in (2:ℝ)..b, Chebyshev.theta t * ga9g t := by
    rw [intervalIntegral.integral_of_le hb, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only
    rw [hderiv t ⟨ht.1.le, ht.2⟩]; ring
  rw [hint]
  ring

lemma ga9_tg_int (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => t * ga9g t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_id.mul (ga9_g_contOn a b ha)

lemma ga9_ftc1 (b : ℝ) (hb : 2 ≤ b) :
    ∫ t in (2:ℝ)..b, t * ga9g t =
      (Real.log (Real.log b) - (Real.log b)⁻¹) - (Real.log (Real.log 2) - (Real.log 2)⁻¹) := by
  have hderiv : ∀ t ∈ Set.uIcc (2:ℝ) b,
      HasDerivAt (fun t => Real.log (Real.log t) - (Real.log t)⁻¹) (t * ga9g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 := (Real.hasDerivAt_log ht0).log hl
    have h2 := (Real.hasDerivAt_log ht0).inv hl
    refine (h1.sub h2).congr_deriv ?_
    unfold ga9g
    field_simp
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ga9_tg_int 2 b (by norm_num) hb)

lemma ga9_theta_g_int (b : ℝ) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => Chebyshev.theta t * ga9g t) volume 2 b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
  have := integrableOn_mul_sum_Icc (fun n : ℕ => if n.Prime then Real.log n else 0) (m := 0)
    (by norm_num : (0:ℝ) ≤ 2) (ga9_g_contOn 2 b (by norm_num)).integrableOn_Icc
  refine this.congr_fun (fun t _ => ?_) measurableSet_Icc
  simp only
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, mul_comm]

lemma ga9_Rg_int (b : ℝ) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t => (Chebyshev.theta t - t) * ga9g t) volume 2 b := by
  have := (ga9_theta_g_int b hb).sub (ga9_tg_int 2 b (by norm_num) hb)
  refine this.congr ?_
  intro t _
  simp only; ring

lemma ga9_D_formula (b : ℝ) (hb : 2 ≤ b) :
    ga9S b - Real.log (Real.log b) =
      ((Real.log 2)⁻¹ - Real.log (Real.log 2)) + (Chebyshev.theta b - b) / (b * Real.log b) +
        ∫ t in (2:ℝ)..b, (Chebyshev.theta t - t) * ga9g t := by
  have h1 : ∫ t in (2:ℝ)..b, (Chebyshev.theta t - t) * ga9g t =
      (∫ t in (2:ℝ)..b, Chebyshev.theta t * ga9g t) - ∫ t in (2:ℝ)..b, t * ga9g t := by
    rw [← intervalIntegral.integral_sub (ga9_theta_g_int b hb) (ga9_tg_int 2 b (by norm_num) hb)]
    congr 1; funext t; ring
  rw [h1, ga9_ftc1 b hb, ga9_abel b hb]
  have hb0 : b ≠ 0 := by linarith
  have hl : Real.log b ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp
  ring

lemma ga9_hasDerivAt_H (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun t => -20 * (Real.log t ^ 5)⁻¹ - 25 * (Real.log t ^ 4)⁻¹)
      (100 * (Real.log t + 1) / (t * Real.log t ^ 6)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h5 := ((Real.hasDerivAt_log ht0).pow 5).inv (pow_ne_zero 5 hl)
  have h4 := ((Real.hasDerivAt_log ht0).pow 4).inv (pow_ne_zero 4 hl)
  have := (h5.const_mul (-20)).sub (h4.const_mul 25)
  refine this.congr_deriv ?_
  norm_num
  field_simp
  ring

lemma ga9_int_bound
    (hθ' : ∀ x : ℝ, 10^8 ≤ x → |Chebyshev.theta x - x| < 100 * x / Real.log x ^ 4)
    (x y : ℝ) (hx : 10^8 ≤ x) (hxy : x ≤ y) :
    |∫ t in x..y, (Chebyshev.theta t - t) * ga9g t| ≤
      20 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹ := by
  have hK : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun t => -20 * (Real.log t ^ 5)⁻¹ - 25 * (Real.log t ^ 4)⁻¹)
        (100 * (Real.log t + 1) / (t * Real.log t ^ 6)) t := by
    intro t ht; rw [Set.uIcc_of_le hxy] at ht; exact ga9_hasDerivAt_H t (by linarith [ht.1])
  have hKint : IntervalIntegrable (fun t => 100 * (Real.log t + 1) / (t * Real.log t ^ 6))
      volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have : t * Real.log t ^ 6 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero _ hl)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hK hKint
  have hle := intervalIntegral.norm_integral_le_of_norm_le hxy (μ := volume)
    (f := fun t => (Chebyshev.theta t - t) * ga9g t)
    (g := fun t => 100 * (Real.log t + 1) / (t * Real.log t ^ 6)) ?_ hKint
  · rw [Real.norm_eq_abs, hFTC] at hle
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have : 0 ≤ (Real.log y ^ 5)⁻¹ := by positivity
    have : 0 ≤ (Real.log y ^ 4)⁻¹ := by positivity
    linarith
  · refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht8 : 10^8 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hl : 0 < Real.log t := Real.log_pos (by linarith)
    have hR := hθ' t ht8
    have hg0 : 0 ≤ ga9g t := by unfold ga9g; exact div_nonneg (by linarith) (sq_nonneg _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0]
    have : 100 * t / Real.log t ^ 4 * ga9g t = 100 * (Real.log t + 1) / (t * Real.log t ^ 6) := by
      unfold ga9g; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hR.le hg0

lemma ga9_R_div
    (hθ' : ∀ x : ℝ, 10^8 ≤ x → |Chebyshev.theta x - x| < 100 * x / Real.log x ^ 4)
    (x : ℝ) (hx : 10^8 ≤ x) :
    |(Chebyshev.theta x - x) / (x * Real.log x)| ≤ 100 * (Real.log x ^ 5)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [abs_div, abs_of_pos (mul_pos hx0 hl), div_le_iff₀ (mul_pos hx0 hl)]
  have : 100 * (Real.log x ^ 5)⁻¹ * (x * Real.log x) = 100 * x / Real.log x ^ 4 := by
    field_simp
  rw [this]; exact (hθ' x hx).le

lemma ga9_D_diff
    (hθ' : ∀ x : ℝ, 10^8 ≤ x → |Chebyshev.theta x - x| < 100 * x / Real.log x ^ 4)
    (x y : ℝ) (hx : 10^8 ≤ x) (hxy : x ≤ y) :
    |(ga9S y - Real.log (Real.log y)) - (ga9S x - Real.log (Real.log x))| ≤
      100 * (Real.log y ^ 5)⁻¹ + (120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹) := by
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hy2 : (2:ℝ) ≤ y := by linarith
  rw [ga9_D_formula y hy2, ga9_D_formula x hx2]
  have hsub := intervalIntegral.integral_interval_sub_left (ga9_Rg_int y hy2) (ga9_Rg_int x hx2)
  have hI := ga9_int_bound hθ' x y hx hxy
  have hRy := ga9_R_div hθ' y (by linarith)
  have hRx := ga9_R_div hθ' x hx
  obtain ⟨a1, a2⟩ := abs_le.mp hI
  obtain ⟨b1, b2⟩ := abs_le.mp hRy
  obtain ⟨c1, c2⟩ := abs_le.mp hRx
  rw [abs_le]
  constructor <;> linarith

lemma ga9_tendsto_inv_log_pow (k : ℕ) (hk : k ≠ 0) (c : ℝ) :
    Tendsto (fun x : ℝ => c * (Real.log x ^ k)⁻¹) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop hk).comp Real.tendsto_log_atTop).inv_tendsto_atTop
  have h2 := h.const_mul c
  simpa using h2

lemma ga9_partA
    (hθ' : ∀ x : ℝ, 10^8 ≤ x → |Chebyshev.theta x - x| < 100 * x / Real.log x ^ 4) :
    ∃ L : ℝ, Tendsto (fun x => ga9S x - Real.log (Real.log x)) atTop (𝓝 L) ∧
      ∀ x : ℝ, 10^8 ≤ x → |ga9S x - Real.log (Real.log x) - L| ≤
        120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹ := by
  have hmono : ∀ x y : ℝ, 10^8 ≤ x → x ≤ y →
      100 * (Real.log y ^ 5)⁻¹ ≤ 100 * (Real.log x ^ 5)⁻¹ := by
    intro x y hx hxy
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hll : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
    have : Real.log x ^ 5 ≤ Real.log y ^ 5 := pow_le_pow_left₀ hl.le hll 5
    have := inv_anti₀ (by positivity) this
    linarith
  have hcauchy : CauchySeq (fun n : ℕ => ga9S n - Real.log (Real.log n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hβ : Tendsto (fun x : ℝ => 220 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹)
        atTop (𝓝 0) := by
      simpa using (ga9_tendsto_inv_log_pow 5 (by norm_num) 220).add
        (ga9_tendsto_inv_log_pow 4 (by norm_num) 25)
    have hev : ∀ᶠ n : ℕ in atTop,
        220 * (Real.log n ^ 5)⁻¹ + 25 * (Real.log n ^ 4)⁻¹ < ε ∧ (10^8 : ℝ) ≤ n :=
      ((hβ.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
    obtain ⟨N, hN⟩ := hev.exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := ga9_D_diff hθ' N n hN.2 hnN
    have h2 := hmono N n hN.2 hnN
    have h3 := hN.1
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbound : ∀ x : ℝ, 10^8 ≤ x → |ga9S x - Real.log (Real.log x) - L| ≤
      120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹ := by
    intro x hx
    have h1 : Tendsto (fun n : ℕ => |(ga9S n - Real.log (Real.log n)) -
        (ga9S x - Real.log (Real.log x))|) atTop
        (𝓝 |L - (ga9S x - Real.log (Real.log x))|) := (hL.sub_const _).abs
    have h2 : Tendsto (fun n : ℕ => 100 * (Real.log n ^ 5)⁻¹ +
        (120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹)) atTop
        (𝓝 (0 + (120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹))) :=
      ((ga9_tendsto_inv_log_pow 5 (by norm_num) 100).comp tendsto_natCast_atTop_atTop).add_const _
    have h3 : ∀ᶠ n : ℕ in atTop, |(ga9S n - Real.log (Real.log n)) -
        (ga9S x - Real.log (Real.log x))| ≤ 100 * (Real.log n ^ 5)⁻¹ +
        (120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      exact ga9_D_diff hθ' x n hx hn
    have := le_of_tendsto_of_tendsto h1 h2 h3
    rw [zero_add, abs_sub_comm] at this
    exact this
  refine ⟨L, ?_, hbound⟩
  have hβ0 : Tendsto (fun x : ℝ => 120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹)
      atTop (𝓝 0) := by
    simpa using (ga9_tendsto_inv_log_pow 5 (by norm_num) 120).add
      (ga9_tendsto_inv_log_pow 4 (by norm_num) 25)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun x => norm_nonneg _)) ?_ hβ0
  filter_upwards [eventually_ge_atTop (10^8 : ℝ)] with x hx
  rw [Real.norm_eq_abs]; exact hbound x hx

theorem solution
    (hθ : ∀ x : ℝ, 10 ^ 8 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) - x| < 100 * x / (Real.log x) ^ 4)
    (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) -
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))| ≤
      4 / (Real.log x) ^ 3 := by
  have hθ' : ∀ x : ℝ, 10^8 ≤ x → |Chebyshev.theta x - x| < 100 * x / Real.log x ^ 4 := by
    intro y hy
    rw [Chebyshev.theta_eq_sum_primesLE]
    exact hθ y hy
  obtain ⟨L, hL, hb⟩ := ga9_partA hθ'
  have hLid := ga9_identify L hL
  rw [← hLid]
  have h1 := hb x hx
  have hlog : 10 ≤ Real.log x := by
    have hx0 : 0 < x := by linarith
    rw [Real.le_log_iff_exp_le hx0]
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have hlt : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have : (2.7182818286 : ℝ) ^ 10 ≤ 10 ^ 8 := by norm_num
    linarith
  have key : 120 * (Real.log x ^ 5)⁻¹ + 25 * (Real.log x ^ 4)⁻¹ ≤ 4 / Real.log x ^ 3 := by
    have hu0 : 0 < Real.log x := by linarith
    have e1 : (4:ℝ) / Real.log x ^ 3 = 4 * Real.log x ^ 2 * (Real.log x ^ 5)⁻¹ := by
      first | (field_simp; ring) | field_simp
    have e2 : 25 * (Real.log x ^ 4)⁻¹ = 25 * Real.log x * (Real.log x ^ 5)⁻¹ := by
      first | (field_simp; ring) | field_simp
    rw [e1, e2]
    have hinv : 0 < (Real.log x ^ 5)⁻¹ := by positivity
    have hq : 0 ≤ 4 * Real.log x ^ 2 - 25 * Real.log x - 120 := by nlinarith
    have hm := mul_nonneg hinv.le hq
    nlinarith [hm]
  exact le_trans h1 key
