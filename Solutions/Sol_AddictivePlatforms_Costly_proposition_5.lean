import Mathlib
import Definitions.Def_AddictivePlatforms_Costly_Model

open Set Filter Topology
open scoped ENNReal
open AddictivePlatforms.Costly

namespace Fb26M

noncomputable def vM : ℝ → ℝ := fun x => 2 - Real.exp (-x)
noncomputable def CM : ℝ → ℝ := fun a => a / 2
noncomputable def γM : ℝ → ℝ := fun d => d ^ 2
noncomputable def gM : ℝ → ℝ := fun y => - Real.log y

lemma uOf_eq (a d : ℝ) : uOf vM a d = 2 - Real.exp (d - a) := by
  simp only [uOf, vM, neg_sub]

lemma hasDerivAt_vM (x : ℝ) : HasDerivAt vM (Real.exp (-x)) x := by
  have h : HasDerivAt (fun y => 2 - Real.exp (-y)) (-(Real.exp (-x) * (-1))) x :=
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 2
  have e : -(Real.exp (-x) * (-1)) = Real.exp (-x) := by ring
  rw [e] at h
  exact h

lemma deriv_vM (x : ℝ) : deriv vM x = Real.exp (-x) := (hasDerivAt_vM x).deriv

lemma Cderiv_CM (a : ℝ) (ha : 0 ≤ a) : AddictivePlatforms.Compete.Cderiv CM a = 1 / 2 := by
  have h : HasDerivAt CM (1 / 2) a := by
    unfold CM
    exact (hasDerivAt_id' (x := a)).div_const 2
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 a ha)

lemma Cderiv2_CM (a : ℝ) (ha : 0 ≤ a) : Cderiv2 CM a = 0 := by
  unfold Cderiv2
  have h1 : derivWithin (AddictivePlatforms.Compete.Cderiv CM) (Ici 0) a =
      derivWithin (fun _ : ℝ => (1 / 2 : ℝ)) (Ici 0) a :=
    derivWithin_congr (fun y hy => Cderiv_CM y hy) (Cderiv_CM a ha)
  rw [h1, derivWithin_fun_const]
  rfl

lemma u1_eq (a d : ℝ) (ha : 0 ≤ a) :
    AddictivePlatforms.Compete.u1 (uOf vM) a d = Real.exp (d - a) := by
  unfold AddictivePlatforms.Compete.u1
  have h : HasDerivAt (fun x => uOf vM x d) (Real.exp (-(a - d)) * 1) a := by
    have := (hasDerivAt_vM (a - d)).comp a ((hasDerivAt_id a).sub_const d)
    exact this
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 a ha)]
  rw [mul_one, neg_sub]

lemma derivWithin_γM (d : ℝ) (hd : 0 ≤ d) : derivWithin γM (Ici 0) d = 2 * d := by
  have h : HasDerivAt γM (2 * d) d := by
    unfold γM
    simpa using hasDerivAt_pow 2 d
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 d hd)

lemma strictConcave_u (d : ℝ) : StrictConcaveOn ℝ (Ici 0) (fun a => uOf vM a d) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [uOf_eq, smul_eq_mul]
  have h := strictConvexOn_exp.2 (Set.mem_univ (d - x)) (Set.mem_univ (d - y))
    (by intro h; apply hxy; linarith) ha hb hab
  simp only [smul_eq_mul] at h
  have e : a * (d - x) + b * (d - y) = d - (a * x + b * y) := by linear_combination d * hab
  rw [e] at h
  have e2 : a * (2 - Real.exp (d - x)) + b * (2 - Real.exp (d - y)) =
      2 * (a + b) - (a * Real.exp (d - x) + b * Real.exp (d - y)) := by ring
  rw [e2, hab]
  linarith

lemma uncurry_eq : Function.uncurry (uOf vM) = fun p : ℝ × ℝ => 2 - Real.exp (-(p.1 - p.2)) := by
  funext p
  simp [Function.uncurry, uOf, vM]

lemma contDiff_F : ContDiff ℝ 2 (fun p : ℝ × ℝ => 2 - Real.exp (-(p.1 - p.2))) := by
  fun_prop

lemma assumption1_M : AddictivePlatforms.Compete.Assumption1 (uOf vM) CM where
  differentiableOn := by
    rw [uncurry_eq]
    exact (contDiff_F.differentiable (by norm_num)).differentiableOn
  differentiableOn_fderivWithin := by
    rw [uncurry_eq]
    have hd : Differentiable ℝ (fderiv ℝ (fun p : ℝ × ℝ => 2 - Real.exp (-(p.1 - p.2)))) :=
      (contDiff_F.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    apply hd.differentiableOn.congr
    intro p hp
    have hu : UniqueDiffOn ℝ AddictivePlatforms.Compete.quadrant :=
      (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)
    exact (contDiff_F.differentiable (by norm_num) p).fderivWithin (hu p hp)
  strictMonoOn_a := by
    intro d _ a _ b _ hab
    simp only [uOf_eq]
    have := Real.exp_lt_exp.2 (show d - b < d - a by linarith)
    linarith
  concaveOn_a := fun d _ => (strictConcave_u d).concaveOn
  u_zero_zero_nonneg := by
    rw [uOf_eq]; norm_num
  strictAntiOn_d := by
    intro a _ d _ d' _ hdd
    simp only [uOf_eq]
    have := Real.exp_lt_exp.2 (show d - a < d' - a by linarith)
    linarith
  exists_neg := by
    refine ⟨3, by norm_num, fun a ha => ?_⟩
    rw [uOf_eq]
    simp only [CM]
    have h1 := Real.add_one_le_exp (3 - a)
    have h2 := Real.exp_pos (3 - a)
    by_cases h : a < 4
    · linarith
    · linarith
  strictMonoOn_u1 := by
    intro a ha d _ d' _ hdd
    simp only
    rw [u1_eq a d ha, u1_eq a d' ha]
    exact Real.exp_lt_exp.2 (by linarith)

lemma assumption2_M : AddictivePlatforms.Compete.Assumption2 (uOf vM) CM where
  nonneg := fun a ha => by simp only [CM]; linarith
  strictMonoOn := fun a _ b _ h => by simp only [CM]; linarith
  convexOn := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by
    simp only [CM, smul_eq_mul]; apply le_of_eq; ring⟩
  differentiableOn := by
    have : Differentiable ℝ CM := by unfold CM; fun_prop
    exact this.differentiableOn
  differentiableOn_deriv :=
    (differentiableOn_const (1 / 2 : ℝ)).congr (fun a ha => Cderiv_CM a ha)
  limit_pos := by
    left
    refine ⟨1 / 2, by norm_num, ?_⟩
    have hc : Continuous (fun a : ℝ => Real.exp (0 - a) - 1 / 2) := by fun_prop
    have h : Tendsto (fun a : ℝ => Real.exp (0 - a) - 1 / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      convert this using 2
      norm_num
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [u1_eq a 0 (le_of_lt ha), Cderiv_CM a (le_of_lt ha)]

lemma assumption3_M : Assumption3 vM CM γM gM where
  γ_nonneg := fun d _ => by simp only [γM]; positivity
  γ_monotoneOn := by
    intro a ha b _ hab
    simp only [γM]
    have : 0 ≤ a := ha
    nlinarith
  γ_strictConvexOn := by
    have := strictConvexOn_pow (n := 2) le_rfl
    exact this
  γ_differentiableOn := by
    have : Differentiable ℝ γM := by unfold γM; fun_prop
    exact this.differentiableOn
  γ_deriv_zero := by
    have hc : Continuous (fun d : ℝ => 2 * d) := by fun_prop
    have h : Tendsto (fun d : ℝ => 2 * d) (𝓝[>] 0) (𝓝 0) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [derivWithin_γM d (le_of_lt hd)]
  γ_deriv_atTop := by
    have h : Tendsto (fun d : ℝ => 2 * d) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with d hd
    rw [derivWithin_γM d hd]
  g_leftInv := fun x => by
    rw [deriv_vM]; simp only [gM, Real.log_exp, neg_neg]
  g_rightInv := fun x hx => by
    rw [Cderiv_CM x hx, deriv_vM]
    simp only [gM, neg_neg]
    exact Real.exp_log (by norm_num)
  g_differentiableAt := fun x hx => by
    rw [Cderiv_CM x hx]
    exact (Real.differentiableAt_log (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg
  antitoneOn := by
    intro a ha b hb _
    simp only [Cderiv2_CM a ha, Cderiv2_CM b hb, mul_zero, le_refl]

lemma uncOpt_M (K : ℕ) : AddictivePlatforms.Compete.UncOptExists (uOf vM) CM K := by
  intro d hd J hJ
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨fun k => d k + Real.log 2, fun k _ => by have := hd k; linarith, ?_⟩
  intro a' _
  have hJne : J ≠ ∅ := hJ.ne_empty
  simp only [AddictivePlatforms.Compete.payoff, hJne, if_false]
  have key : ∀ k, uOf vM (a' k) (d k) - a' k / 2 ≤
      uOf vM (d k + Real.log 2) (d k) - (d k + Real.log 2) / 2 := by
    intro k
    rw [uOf_eq, uOf_eq]
    have h1 := Real.add_one_le_exp (d k - a' k + Real.log 2)
    have e1 : Real.exp (d k - a' k + Real.log 2) = Real.exp (d k - a' k) * 2 := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    have e2 : Real.exp (d k - (d k + Real.log 2)) = 1 / 2 := by
      rw [show d k - (d k + Real.log 2) = -Real.log 2 by ring, Real.exp_neg,
        Real.exp_log (by norm_num)]
      norm_num
    rw [e2]
    linarith
  have h1 : ∀ b : Fin K → ℝ, ∑ k ∈ J, uOf vM (b k) (d k) - CM (∑ k ∈ J, b k) =
      ∑ k ∈ J, (uOf vM (b k) (d k) - b k / 2) := by
    intro b
    simp only [CM, Finset.sum_sub_distrib, Finset.sum_div]
  rw [h1 a', h1 (fun k => d k + Real.log 2)]
  exact Finset.sum_le_sum (fun k _ => key k)

lemma standing_M (K : ℕ) : Standing vM CM γM gM K where
  assumption1 := assumption1_M
  assumption2 := assumption2_M
  assumption3 := assumption3_M
  strictConcaveOn_a := fun d _ => strictConcave_u d
  C_zero := by simp [CM]
  uncOptExists := uncOpt_M K

end Fb26M

namespace Fb26M

noncomputable def ADM : ℝ → ℝ := fun D => D + 2 * Real.log 2

lemma isAD_M : IsAD CM gM 2 ADM := by
  intro D hD
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ ADM D := by simp only [ADM]; linarith
  refine ⟨hA, ?_⟩
  rw [Cderiv_CM _ hA]
  simp only [ADM, gM]
  rw [one_div, Real.log_inv]
  push_cast
  ring

noncomputable def AbM : ℝ≥0∞ := ENNReal.ofReal (1 / 10)

lemma le_AbM (A : ℝ) : ENNReal.ofReal A ≤ AbM ↔ A ≤ 1 / 10 :=
  ENNReal.ofReal_le_ofReal_iff (by norm_num)

lemma AbM_pos : 0 < AbM := by
  unfold AbM; exact ENNReal.ofReal_pos.2 (by norm_num)

lemma capMin_M (D : ℝ) (hD : 0 ≤ D) : capMin AbM (ADM D) = 1 / 10 := by
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  unfold capMin AbM
  rw [min_eq_right (ENNReal.ofReal_le_ofReal (by simp only [ADM]; linarith))]
  exact ENNReal.toReal_ofReal (by norm_num)

lemma PiA10_M (κ y d : ℝ) (hy : 0 ≤ y) (hd : 0 ≤ d) :
    PiA10 ADM γM κ AbM 2 y d = (1 / 2) * (1 / 10 - y - d) + y - κ * y ^ 2 := by
  have e : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
  have hD : 0 ≤ y + (((2:ℕ):ℝ) - 1) * d := by rw [e]; linarith
  unfold PiA10
  rw [capMin_M _ hD]
  simp only [γM, e]
  push_cast
  ring

lemma isD1_eq (x : ℝ) (h : IsD1 ADM γM (1 / 2) AbM 2 x) : x = 1 / 2 := by
  obtain ⟨hx, hmax⟩ := h
  have h1 := hmax (1 / 2) (by norm_num)
  rw [PiA10_M _ _ _ (by norm_num) hx, PiA10_M _ _ _ hx hx] at h1
  have h2 : (x - 1 / 2) ^ 2 ≤ 0 := by nlinarith
  have h3 : (x - 1 / 2) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  have h4 : x - 1 / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  linarith

noncomputable def tM : ℝ := Real.exp (-1 / 20)
noncomputable def d2M : ℝ := Real.log 2 - Real.log (2 * tM - tM ^ 2)

lemma tM_pos : 0 < tM := Real.exp_pos _
lemma tM_lt_one : tM < 1 := by
  unfold tM
  have := Real.exp_lt_exp.2 (show (-1 / 20 : ℝ) < 0 by norm_num)
  simpa using this
lemma cM_pos : 0 < 2 * tM - tM ^ 2 := by nlinarith [tM_pos, tM_lt_one]
lemma cM_le_one : 2 * tM - tM ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - tM)]

lemma exp_d2M : Real.exp d2M * (2 * tM - tM ^ 2) = 2 := by
  unfold d2M
  rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log cM_pos]
  exact div_mul_cancel₀ _ cM_pos.ne'

lemma d2M_ge : Real.log 2 ≤ d2M := by
  unfold d2M
  have := Real.log_nonpos cM_pos.le cM_le_one
  linarith

lemma persp2 (d A : ℝ) :
    AddictivePlatforms.Compete.perspObj (uOf vM) CM ((2:ℕ):ℝ) d A =
      2 * (2 - Real.exp (d - A / 2)) - A / 2 := by
  simp only [AddictivePlatforms.Compete.perspObj, uOf_eq, CM, Nat.cast_ofNat]

lemma persp1 (d A : ℝ) :
    AddictivePlatforms.Compete.perspObj (uOf vM) CM (((2:ℕ):ℝ) - 1) d A =
      2 - Real.exp (d - A) - A / 2 := by
  have e : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
  simp only [AddictivePlatforms.Compete.perspObj, uOf_eq, CM, e, div_one, one_mul]

lemma eq3_M : AddictivePlatforms.Compete.Eq3 (uOf vM) CM AbM 2 d2M := by
  have hd : 0 ≤ d2M := le_trans (Real.log_nonneg (by norm_num)) d2M_ge
  refine ⟨1 / 10, 1 / 10, ⟨by norm_num, (le_AbM _).2 le_rfl, ?_⟩,
    ⟨by norm_num, (le_AbM _).2 le_rfl, ?_⟩, ?_⟩
  · intro A' hA' hA'b
    rw [le_AbM] at hA'b
    rw [persp2, persp2]
    have hE : 19 / 20 ≤ Real.exp (d2M - 1 / 10 / 2) := by
      have := Real.add_one_le_exp (d2M - 1 / 10 / 2); linarith
    have hw : 0 ≤ 1 / 20 - A' / 2 := by linarith
    have h1 : Real.exp (d2M - A' / 2) =
        Real.exp (d2M - 1 / 10 / 2) * Real.exp (1 / 20 - A' / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (1 / 20 - A' / 2)
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_trans (by norm_num) hE : (0:ℝ) ≤ _),
      mul_nonneg (sub_nonneg.2 hE) hw]
  · intro A' hA' hA'b
    rw [le_AbM] at hA'b
    rw [persp1, persp1]
    have hE : 9 / 10 ≤ Real.exp (d2M - 1 / 10) := by
      have := Real.add_one_le_exp (d2M - 1 / 10); linarith
    have hw : 0 ≤ 1 / 10 - A' := by linarith
    have h1 : Real.exp (d2M - A') =
        Real.exp (d2M - 1 / 10) * Real.exp (1 / 10 - A') := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (1 / 10 - A')
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_trans (by norm_num) hE : (0:ℝ) ≤ _),
      mul_nonneg (sub_nonneg.2 hE) hw]
  · rw [persp2, persp1]
    have h3 : Real.exp (d2M - 1 / 10 / 2) = Real.exp d2M * tM := by
      unfold tM; rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (d2M - 1 / 10) = Real.exp d2M * tM ^ 2 := by
      unfold tM; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h3, h4]
    linear_combination (-1 : ℝ) * exp_d2M

lemma no_spe_half (σ : AddictivePlatforms.Compete.ConsumerStrategy 2) :
    ¬ IsSPE (uOf vM) CM γM (1 / 2) AbM (fun _ : Fin 2 => (1 / 2 : ℝ)) σ := by
  rintro ⟨hnn, hopt, hdev⟩
  have h := hdev 0 0 le_rfl
  have hnn' : ∀ k, 0 ≤ Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 0 k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Function.update_of_ne hk]; norm_num
  have hf1 := (hopt _ hnn).1
  have hf2 := (hopt _ hnn').1
  have hγ0 : γM 0 = 0 := by simp [γM]
  have hγh : γM (1 / 2) = 1 / 4 := by simp only [γM]; norm_num
  simp only [platformPayoff, Function.update_self, hγ0, hγh] at h
  have hsum : ∑ k ∈ (σ fun _ => (1 / 2 : ℝ)).1, (σ fun _ => (1 / 2 : ℝ)).2 k ≤ 1 / 10 :=
    (le_AbM _).1 hf1.2
  have hA : (if (0 : Fin 2) ∈ (σ fun _ => (1 / 2 : ℝ)).1 then (σ fun _ => (1 / 2 : ℝ)).2 0
      else 0) ≤ 1 / 10 := by
    split_ifs with h0
    · exact le_trans (Finset.single_le_sum (fun k hk => hf1.1 k hk) h0) hsum
    · norm_num
  have hB : 0 ≤ (if (0 : Fin 2) ∈ (σ (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 0)).1
      then (σ (Function.update (fun _ : Fin 2 => (1 / 2 : ℝ)) 0 0)).2 0 else 0) := by
    split_ifs with h0
    · exact hf2.1 0 h0
    · exact le_refl _
  linarith

end Fb26M

namespace Fb26M

lemma sum_fin2 (J : Finset (Fin 2)) (f : Fin 2 → ℝ) (k o : Fin 2) (hko : k ≠ o) :
    ∑ j ∈ J, f j = (if k ∈ J then f k else 0) + (if o ∈ J then f o else 0) := by
  have h1 : ∑ j ∈ J, f j = ∑ j, (if j ∈ J then f j else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fin.sum_univ_two]
  fin_cases k <;> fin_cases o <;> simp at hko ⊢
  ring

lemma payoff_two (d : Fin 2 → ℝ) (y : AddictivePlatforms.Compete.Choice 2) (k o : Fin 2)
    (hko : k ≠ o) :
    AddictivePlatforms.Compete.payoff (uOf vM) CM d y =
      if y.1 = ∅ then 0 else
        ((if k ∈ y.1 then 2 - Real.exp (d k - y.2 k) else 0) +
          (if o ∈ y.1 then 2 - Real.exp (d o - y.2 o) else 0) -
          ((if k ∈ y.1 then y.2 k else 0) + (if o ∈ y.1 then y.2 o else 0)) / 2) := by
  unfold AddictivePlatforms.Compete.payoff
  rw [sum_fin2 y.1 (fun j => uOf vM (y.2 j) (d j)) k o hko, sum_fin2 y.1 y.2 k o hko]
  simp only [uOf_eq, CM]

lemma exp_le_three_halves (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) : Real.exp x ≤ 3 / 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith : x < 1)
  have h3 : 1 / (1 - x) ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - x)]; linarith
  linarith

lemma dev_claim (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) (k o : Fin 2) (hko : k ≠ o)
    (d : Fin 2 → ℝ) (hdk : d k = x + 1 / 10) (hdo : d o = x)
    (y : AddictivePlatforms.Compete.Choice 2)
    (hy : AddictivePlatforms.Compete.ConsumerOpt (uOf vM) CM AbM d y) :
    k ∈ y.1 ∧ y.2 k = 1 / 10 := by
  by_contra hne
  obtain ⟨⟨hnn, hsum⟩, hopt⟩ := hy
  have hz : AddictivePlatforms.Compete.Feasible AbM
      ((Finset.univ, fun j => if j = k then (1 / 10 : ℝ) else 0) :
        AddictivePlatforms.Compete.Choice 2) := by
    refine ⟨fun j _ => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [le_AbM]
    dsimp only
    rw [sum_fin2 _ _ k o hko]
    simp [hko.symm]
  have hpz : AddictivePlatforms.Compete.payoff (uOf vM) CM d
      ((Finset.univ, fun j => if j = k then (1 / 10 : ℝ) else 0) :
        AddictivePlatforms.Compete.Choice 2) = 4 - 2 * Real.exp x - 1 / 20 := by
    rw [payoff_two d _ k o hko, if_neg Finset.univ_nonempty.ne_empty]
    simp only [Finset.mem_univ, if_true, if_pos rfl, if_neg hko.symm, hdk, hdo]
    rw [show x + 1 / 10 - 1 / 10 = x by ring, sub_zero]
    ring
  have hle := hopt _ hz
  rw [hpz, payoff_two d y k o hko] at hle
  have hsum' : (if k ∈ y.1 then y.2 k else 0) + (if o ∈ y.1 then y.2 o else 0) ≤ 1 / 10 := by
    rw [← sum_fin2 y.1 y.2 k o hko]; exact (le_AbM _).1 hsum
  have hex1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hex2 : Real.exp x ≤ 3 / 2 := exp_le_three_halves x hx0 hx
  rw [hdk, hdo] at hle
  by_cases hk : k ∈ y.1 <;> by_cases ho : o ∈ y.1
  · have hbk : y.2 k ≠ 1 / 10 := fun h => hne ⟨hk, h⟩
    simp only [if_neg (Finset.ne_empty_of_mem hk), if_pos hk, if_pos ho] at hle hsum'
    have hk0 := hnn k hk
    have ho0 := hnn o ho
    have hα : 0 < 1 / 10 - y.2 k := by
      rcases lt_or_eq_of_le (show y.2 k ≤ 1 / 10 by linarith) with h | h
      · linarith
      · exact absurd h hbk
    have e1 : Real.exp (x + 1 / 10 - y.2 k) = Real.exp x * Real.exp (1 / 10 - y.2 k) := by
      rw [← Real.exp_add]; congr 1 <;> ring
    have e2 : Real.exp (x - y.2 o) = Real.exp x * Real.exp (-(y.2 o)) := by
      rw [← Real.exp_add]; congr 1 <;> ring
    have h1 := Real.add_one_lt_exp hα.ne'
    have h2 := Real.add_one_le_exp (-(y.2 o))
    rw [e1, e2] at hle
    have hE : 0 ≤ Real.exp (1 / 10 - y.2 k) + Real.exp (-(y.2 o)) - 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hex1 hE]
  · simp only [if_neg (Finset.ne_empty_of_mem hk), if_pos hk, if_neg ho] at hle hsum'
    have hk0 := hnn k hk
    have h1 : Real.exp x ≤ Real.exp (x + 1 / 10 - y.2 k) := Real.exp_le_exp.2 (by linarith)
    linarith
  · simp only [if_neg (Finset.ne_empty_of_mem ho), if_neg hk, if_pos ho] at hle hsum'
    have ho0 := hnn o ho
    have e2 : Real.exp (x - 1 / 10) = Real.exp x * Real.exp (-(1 / 10)) := by
      rw [← Real.exp_add]; congr 1 <;> ring
    have h1 : Real.exp (x - 1 / 10) ≤ Real.exp (x - y.2 o) := Real.exp_le_exp.2 (by linarith)
    have h2 := Real.add_one_le_exp (-(1 / 10 : ℝ))
    have h3 : Real.exp x * (9 / 10) ≤ Real.exp x * Real.exp (-(1 / 10)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    linarith
  · simp only [if_neg hk, if_neg ho] at hle
    have h0 : (if y.1 = ∅ then (0:ℝ) else 0 + 0 - (0 + 0) / 2) = 0 := by split_ifs <;> norm_num
    rw [h0] at hle
    linarith

lemma no_sym_spe (x : ℝ) (hx : 0 < x) (σ : AddictivePlatforms.Compete.ConsumerStrategy 2) :
    ¬ IsSPE (uOf vM) CM γM (1 / 2) AbM (fun _ : Fin 2 => x) σ := by
  rintro ⟨hnn, hopt, hdev⟩
  obtain ⟨⟨hf1, hf2⟩, -⟩ := hopt _ hnn
  have hsum : (if (0 : Fin 2) ∈ (σ fun _ => x).1 then (σ fun _ => x).2 0 else 0) +
      (if (1 : Fin 2) ∈ (σ fun _ => x).1 then (σ fun _ => x).2 1 else 0) ≤ 1 / 10 := by
    rw [← sum_fin2 _ _ 0 1 (by decide)]; exact (le_AbM _).1 hf2
  have hatt : ∀ j : Fin 2, 0 ≤ (if j ∈ (σ fun _ => x).1 then (σ fun _ => x).2 j else 0) := by
    intro j
    split_ifs with h
    · exact hf1 j h
    · exact le_refl _
  obtain ⟨k, o, hko, hk⟩ : ∃ k o : Fin 2, k ≠ o ∧
      (if k ∈ (σ fun _ => x).1 then (σ fun _ => x).2 k else 0) ≤ 1 / 20 := by
    by_cases h0 : (if (0 : Fin 2) ∈ (σ fun _ => x).1 then (σ fun _ => x).2 0 else 0) ≤ 1 / 20
    · exact ⟨0, 1, by decide, h0⟩
    · exact ⟨1, 0, by decide, by linarith⟩
  have hpay : platformPayoff γM (1 / 2) (fun _ : Fin 2 => x) k (σ fun _ => x) ≤
      1 / 20 - 1 / 2 * x ^ 2 := by
    simp only [platformPayoff, γM]; linarith
  by_cases hx2 : 1 / 10 < x ^ 2
  · have h := hdev k 0 le_rfl
    have hnn' : ∀ j, 0 ≤ Function.update (fun _ : Fin 2 => x) k 0 j := by
      intro j
      by_cases hj : j = k
      · rw [hj, Function.update_self]
      · rw [Function.update_of_ne hj]; exact hx.le
    obtain ⟨⟨hg1, -⟩, -⟩ := hopt _ hnn'
    have hlow : 0 ≤ platformPayoff γM (1 / 2) (Function.update (fun _ : Fin 2 => x) k 0) k
        (σ (Function.update (fun _ : Fin 2 => x) k 0)) := by
      simp only [platformPayoff, Function.update_self, γM]
      split_ifs with h0
      · have := hg1 k h0; nlinarith
      · norm_num
    linarith
  · have hx3 : x ≤ 1 / 3 := by nlinarith
    have h := hdev k (x + 1 / 10) (by linarith)
    have hdk : Function.update (fun _ : Fin 2 => x) k (x + 1 / 10) k = x + 1 / 10 :=
      Function.update_self _ _ _
    have hdo : Function.update (fun _ : Fin 2 => x) k (x + 1 / 10) o = x :=
      Function.update_of_ne hko.symm _ _
    have hnn' : ∀ j, 0 ≤ Function.update (fun _ : Fin 2 => x) k (x + 1 / 10) j := by
      intro j
      by_cases hj : j = k
      · rw [hj, hdk]; linarith
      · rw [Function.update_of_ne hj]; exact hx.le
    have hc := dev_claim x hx.le hx3 k o hko _ hdk hdo _ (hopt _ hnn')
    have hdev_val : platformPayoff γM (1 / 2) (Function.update (fun _ : Fin 2 => x) k (x + 1 / 10)) k
        (σ (Function.update (fun _ : Fin 2 => x) k (x + 1 / 10))) =
        1 / 10 - 1 / 2 * (x + 1 / 10) ^ 2 := by
      simp only [platformPayoff, if_pos hc.1, hc.2, γM, hdk]
    rw [hdev_val] at h
    nlinarith

end Fb26M

theorem solution : ¬ (∀ (v C γ g : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K) (hS : Standing v C γ g K),
    (∀ κ : ℝ, 0 < κ → ∀ Abar : ℝ≥0∞, 0 < Abar →
      ∃ x : ℝ, 0 < x ∧
        (∃ σ : AddictivePlatforms.Compete.ConsumerStrategy K, IsSPE (uOf v) C γ κ Abar (fun _ : Fin K => x) σ) ∧
        ∀ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar d σ →
          ∀ k, d k = x) ∧
    (∀ κ : ℝ, 0 < κ → ∀ Abar : ℝ≥0∞, 0 < Abar →
      ∃ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsJPM (uOf v) C γ κ Abar d σ) ∧
    ∀ Abar : ℝ≥0∞, 0 < Abar → ∃ κstar : ℝ, 0 ≤ κstar ∧ ∀ κ : ℝ, 0 < κ →
      ((∀ (dJ : Fin K → ℝ) (σJ : AddictivePlatforms.Compete.ConsumerStrategy K), IsJPM (uOf v) C γ κ Abar dJ σJ →
          ∀ (dE : Fin K → ℝ) (σE : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar dE σE →
            (∀ k, dJ k ≤ dE k) ∧
              AddictivePlatforms.Compete.consumerSurplus (uOf v) C dE σE ≤ AddictivePlatforms.Compete.consumerSurplus (uOf v) C dJ σJ) ↔
        κstar ≤ κ)) := by
  intro H
  obtain ⟨x, hx, ⟨σ, hσ⟩, -⟩ := (H Fb26M.vM Fb26M.CM Fb26M.γM Fb26M.gM 2 le_rfl
    (Fb26M.standing_M 2)).1 (1 / 2) (by norm_num) Fb26M.AbM Fb26M.AbM_pos
  exact Fb26M.no_sym_spe x hx σ hσ
