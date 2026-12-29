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

theorem solution : ¬ (∀ (v C γ g : ℝ → ℝ) (K : ℕ) (hK : 2 ≤ K) (hS : Standing v C γ g K)
    (Abar : ℝ≥0∞) (hAbar : 0 < Abar) (AD : ℝ → ℝ) (hAD : IsAD C g K AD)
    (d2 : ℝ) (hd2 : 0 < d2 ∧ AddictivePlatforms.Compete.Eq3 (uOf v) C Abar K d2),
    ∃ d1 : ℝ → ℝ,
      (∀ κ : ℝ, 0 < κ → IsD1 AD γ κ Abar K (d1 κ) ∧
        ∀ x : ℝ, IsD1 AD γ κ Abar K x → x = d1 κ) ∧
      AntitoneOn d1 (Ioi 0) ∧
      Tendsto d1 (𝓝[>] 0) atTop ∧
      Tendsto d1 atTop (𝓝 0) ∧
      (∀ κ : ℝ, 0 < κ →
        0 < min (d1 κ) d2 ∧
        (∃ σ : AddictivePlatforms.Compete.ConsumerStrategy K,
          IsSPE (uOf v) C γ κ Abar (fun _ : Fin K => min (d1 κ) d2) σ) ∧
        ∀ (d : Fin K → ℝ) (σ : AddictivePlatforms.Compete.ConsumerStrategy K), IsSPE (uOf v) C γ κ Abar d σ →
          ∀ k, d k = min (d1 κ) d2) ∧
      ∃ κE : ℝ, ∀ κ : ℝ, 0 < κ → (min (d1 κ) d2 = d2 ↔ κ ≤ κE)) := by
  intro H
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hd2pos : 0 < Fb26M.d2M := by linarith [Fb26M.d2M_ge]
  obtain ⟨d1, hd1, -, -, -, hspe, -⟩ := H Fb26M.vM Fb26M.CM Fb26M.γM Fb26M.gM 2 le_rfl
    (Fb26M.standing_M 2) Fb26M.AbM Fb26M.AbM_pos Fb26M.ADM Fb26M.isAD_M Fb26M.d2M
    ⟨hd2pos, Fb26M.eq3_M⟩
  have hk : (0:ℝ) < 1 / 2 := by norm_num
  have h12 : d1 (1 / 2) = 1 / 2 := Fb26M.isD1_eq _ (hd1 (1 / 2) hk).1
  obtain ⟨-, ⟨σ, hσ⟩, -⟩ := hspe (1 / 2) hk
  rw [h12, min_eq_left (by linarith [Fb26M.d2M_ge])] at hσ
  exact Fb26M.no_spe_half σ hσ
