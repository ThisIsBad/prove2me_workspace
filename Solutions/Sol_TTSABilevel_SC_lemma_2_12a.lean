import Mathlib
import Definitions.Def_TTSABilevel_SC_Setting

open MeasureTheory Filter Topology
open TTSABilevel.SC

namespace TTSAux

lemma limit_le {A B C : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → A ≤ B + t * C) : A ≤ B := by
  have ht : Tendsto (fun t : ℝ => B + t * C) (𝓝[>] 0) (𝓝 (B + 0 * C)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0)
  rw [zero_mul, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t htt
  exact h t htt.1 htt.2.le

/-! ### Regularity of partial derivatives -/

section Reg
variable {d1 d2 : ℕ} {g : E1 d1 → E2 d2 → ℝ}

lemma hasFDerivAt_fst (h : ContDiff ℝ 1 (Function.uncurry g)) (x : E1 d1) (y : E2 d2) :
    HasFDerivAt (fun x' => g x' y)
      ((fderiv ℝ (Function.uncurry g) (x, y)).comp (ContinuousLinearMap.inl ℝ (E1 d1) (E2 d2))) x := by
  have h1 : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (x, y)) (x, y) :=
    (h.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun e : E1 d1 => (e, y)) (ContinuousLinearMap.inl ℝ (E1 d1) (E2 d2)) x :=
    hasFDerivAt_prodMk_left x y
  exact HasFDerivAt.comp (f := fun e : E1 d1 => (e, y)) x h1 h2

lemma hasFDerivAt_snd (h : ContDiff ℝ 1 (Function.uncurry g)) (x : E1 d1) (y : E2 d2) :
    HasFDerivAt (fun y' => g x y')
      ((fderiv ℝ (Function.uncurry g) (x, y)).comp (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) y := by
  have h1 : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (x, y)) (x, y) :=
    (h.differentiable one_ne_zero _).hasFDerivAt
  exact h1.comp y (hasFDerivAt_prodMk_right x y)

lemma gradX_eq (h : ContDiff ℝ 1 (Function.uncurry g)) :
    (fun p : E1 d1 × E2 d2 => gradX g p.1 p.2) = fun p => (InnerProductSpace.toDual ℝ (E1 d1)).symm
      ((fderiv ℝ (Function.uncurry g) p).comp (ContinuousLinearMap.inl ℝ (E1 d1) (E2 d2))) := by
  funext p
  rw [gradX, gradient, (hasFDerivAt_fst h p.1 p.2).fderiv]

lemma gradY_eq (h : ContDiff ℝ 1 (Function.uncurry g)) :
    (fun p : E1 d1 × E2 d2 => gradY g p.1 p.2) = fun p => (InnerProductSpace.toDual ℝ (E2 d2)).symm
      ((fderiv ℝ (Function.uncurry g) p).comp (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) := by
  funext p
  rw [gradY, gradient, (hasFDerivAt_snd h p.1 p.2).fderiv]

lemma continuous_gradX (h : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (fun p : E1 d1 × E2 d2 => gradX g p.1 p.2) := by
  rw [gradX_eq h]
  have := h.continuous_fderiv one_ne_zero
  exact (LinearIsometryEquiv.continuous _).comp (this.clm_comp continuous_const)

lemma continuous_gradY (h : ContDiff ℝ 1 (Function.uncurry g)) :
    Continuous (fun p : E1 d1 × E2 d2 => gradY g p.1 p.2) := by
  rw [gradY_eq h]
  have := h.continuous_fderiv one_ne_zero
  exact (LinearIsometryEquiv.continuous _).comp (this.clm_comp continuous_const)

lemma contDiff_gradX (h : ContDiff ℝ 2 (Function.uncurry g)) :
    ContDiff ℝ 1 (fun p : E1 d1 × E2 d2 => gradX g p.1 p.2) := by
  rw [gradX_eq (h.of_le one_le_two)]
  have := h.fderiv_right (m := 1) (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (E1 d1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
    (this.clm_comp contDiff_const)

lemma contDiff_gradY (h : ContDiff ℝ 2 (Function.uncurry g)) :
    ContDiff ℝ 1 (fun p : E1 d1 × E2 d2 => gradY g p.1 p.2) := by
  rw [gradY_eq (h.of_le one_le_two)]
  have := h.fderiv_right (m := 1) (by norm_num)
  exact ((InnerProductSpace.toDual ℝ (E2 d2)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
    (this.clm_comp contDiff_const)

lemma hasFDerivAt_gradX (h : ContDiff ℝ 2 (Function.uncurry g)) (x : E1 d1) (y : E2 d2) :
    HasFDerivAt (fun y' => gradX g x y')
      ((fderiv ℝ (fun p : E1 d1 × E2 d2 => gradX g p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) y := by
  have h1 := ((contDiff_gradX h).differentiable one_ne_zero (x, y)).hasFDerivAt
  exact h1.comp y (hasFDerivAt_prodMk_right x y)

lemma hasFDerivAt_gradY (h : ContDiff ℝ 2 (Function.uncurry g)) (x : E1 d1) (y : E2 d2) :
    HasFDerivAt (fun y' => gradY g x y')
      ((fderiv ℝ (fun p : E1 d1 × E2 d2 => gradY g p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) y := by
  have h1 := ((contDiff_gradY h).differentiable one_ne_zero (x, y)).hasFDerivAt
  exact h1.comp y (hasFDerivAt_prodMk_right x y)

lemma continuous_hessXY (h : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : E1 d1 × E2 d2 => hessXY g p.1 p.2) := by
  have e : (fun p : E1 d1 × E2 d2 => hessXY g p.1 p.2) = fun p =>
      ((fderiv ℝ (fun p : E1 d1 × E2 d2 => gradX g p.1 p.2) p).comp
        (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) := by
    funext p; rw [hessXY, (hasFDerivAt_gradX h p.1 p.2).fderiv]
  rw [e]
  exact ((contDiff_gradX h).continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma continuous_hessYY (h : ContDiff ℝ 2 (Function.uncurry g)) :
    Continuous (fun p : E1 d1 × E2 d2 => hessYY g p.1 p.2) := by
  have e : (fun p : E1 d1 × E2 d2 => hessYY g p.1 p.2) = fun p =>
      ((fderiv ℝ (fun p : E1 d1 × E2 d2 => gradY g p.1 p.2) p).comp
        (ContinuousLinearMap.inr ℝ (E1 d1) (E2 d2))) := by
    funext p; rw [hessYY, (hasFDerivAt_gradY h p.1 p.2).fderiv]
  rw [e]
  exact ((contDiff_gradY h).continuous_fderiv one_ne_zero).clm_comp continuous_const

lemma measurable_ringInverse {d : ℕ} :
    Measurable (fun A : E2 d →L[ℝ] E2 d => Ring.inverse A) := by
  classical
  have hopen : IsOpen {A : E2 d →L[ℝ] E2 d | IsUnit A} := Units.isOpen
  refine measurable_of_measurable_union_cover {A | IsUnit A} {A | IsUnit A}ᶜ hopen.measurableSet
    hopen.measurableSet.compl (by simp) ?_ ?_
  · refine Continuous.measurable ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨A, hA⟩
    have : ContinuousAt (fun A : E2 d →L[ℝ] E2 d => Ring.inverse A) A := by
      obtain ⟨u, rfl⟩ := hA
      exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (f := Subtype.val) (g := fun A : E2 d →L[ℝ] E2 d => Ring.inverse A) this continuousAt_subtype_val
  · have : (fun a : ({A : E2 d →L[ℝ] E2 d | IsUnit A}ᶜ : Set _) => Ring.inverse (a : E2 d →L[ℝ] E2 d))
        = fun _ => 0 := by
      funext a; exact Ring.inverse_non_unit _ a.2
    rw [this]; exact measurable_const

lemma measurable_surr {f : E1 d1 → E2 d2 → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (h : ContDiff ℝ 2 (Function.uncurry g)) :
    Measurable (fun p : E1 d1 × E2 d2 => surr f g p.1 p.2) := by
  have m1 := (continuous_gradX hf).measurable
  have m2 := (continuous_gradY hf).measurable
  have m3 := (continuous_hessXY h).measurable
  have m4 := measurable_ringInverse.comp (continuous_hessYY h).measurable
  have ap : Continuous (fun q : (E2 d2 →L[ℝ] E2 d2) × E2 d2 => q.1 q.2) := by fun_prop
  have ap' : Continuous (fun q : (E2 d2 →L[ℝ] E1 d1) × E2 d2 => q.1 q.2) := by fun_prop
  have m5 := ap.measurable.comp (m4.prodMk m2)
  have m6 := ap'.measurable.comp (m3.prodMk m5)
  exact m1.sub m6
end Reg

/-! ### Strong convexity in the inner variable -/

section SC
variable {d1 d2 : ℕ} {g : E1 d1 → E2 d2 → ℝ}

lemma hasDerivAt_line (h : ContDiff ℝ 2 (Function.uncurry g)) (x : E1 d1) (y v : E2 d2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g x (y + s • v)) (inner ℝ (gradY g x (y + t • v)) v) t := by
  have h1 := hasFDerivAt_snd (h.of_le one_le_two) x (y + t • v)
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have h2 := h1.comp_hasDerivAt t hl
  have e : inner ℝ (gradY g x (y + t • v)) v = fderiv ℝ (fun y' => g x y') (y + t • v) v := by
    rw [gradY, gradient, InnerProductSpace.toDual_symm_apply]
  rw [e, h1.fderiv]; exact h2

lemma mono_line (h : ContDiff ℝ 2 (Function.uncurry g)) {μ : ℝ} {x : E1 d1}
    (hs : StrongConvexOn Set.univ μ (g x)) (y v : E2 d2) :
    Monotone (fun t : ℝ => inner ℝ (gradY g x (y + t • v)) v - μ * (inner ℝ y v + t * ‖v‖ ^ 2)) := by
  have hc := strongConvexOn_iff_convex.1 hs
  have hq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ‖y + s • v‖ ^ 2) (2 * (inner ℝ y v + t * ‖v‖ ^ 2)) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have := hl.norm_sq
    rwa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => g x (y + s • v) - μ / 2 * ‖y + s • v‖ ^ 2)
      (inner ℝ (gradY g x (y + t • v)) v - μ * (inner ℝ y v + t * ‖v‖ ^ 2)) t := by
    intro t
    have := (hasDerivAt_line h x y v t).fun_sub ((hq t).const_mul (μ / 2))
    exact this.congr_deriv (by ring)
  have hconv : ConvexOn ℝ Set.univ (fun s : ℝ => g x (y + s • v) - μ / 2 * ‖y + s • v‖ ^ 2) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have := hc.2 (Set.mem_univ (y + s • v)) (Set.mem_univ (y + t • v)) ha hb hab
    have e : a • (y + s • v) + b • (y + t • v) = y + (a • s + b • t) • v := by
      have : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
      calc _ = (a • y + b • y) + (a • s + b • t) • v := by simp only [smul_eq_mul]; module
        _ = _ := by rw [this]
    rw [e] at this
    exact this
  have hm := hconv.monotoneOn_deriv (fun t _ => (hd t).differentiableAt)
  intro s t hst
  have := hm (Set.mem_univ s) (Set.mem_univ t) hst
  rwa [(hd s).deriv, (hd t).deriv] at this

lemma strong_mono (h : ContDiff ℝ 2 (Function.uncurry g)) {μ : ℝ} {x : E1 d1}
    (hs : StrongConvexOn Set.univ μ (g x)) (y y' : E2 d2) :
    μ * ‖y' - y‖ ^ 2 ≤ inner ℝ (gradY g x y' - gradY g x y) (y' - y) := by
  have := mono_line h hs y (y' - y) zero_le_one
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, zero_mul, one_mul] at this
  rw [inner_sub_left]; nlinarith

lemma hess_lower (h : ContDiff ℝ 2 (Function.uncurry g)) {μ : ℝ} {x : E1 d1}
    (hs : StrongConvexOn Set.univ μ (g x)) (y v : E2 d2) :
    μ * ‖v‖ ^ 2 ≤ inner ℝ (hessYY g x y v) v := by
  have h1 := hasFDerivAt_gradY h x (y + (0:ℝ) • v)
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have h2 := h1.comp_hasDerivAt 0 hl
  rw [← h1.fderiv] at h2
  have h3 : HasDerivAt (fun t : ℝ => inner ℝ (gradY g x (y + t • v)) v) (inner ℝ (hessYY g x y v) v) 0 := by
    have := h2.inner ℝ (hasDerivAt_const (0:ℝ) v)
    simpa [hessYY, Function.comp_def] using this
  have h4 : HasDerivAt (fun t : ℝ => inner ℝ (gradY g x (y + t • v)) v - μ * (inner ℝ y v + t * ‖v‖ ^ 2))
      (inner ℝ (hessYY g x y v) v - μ * ‖v‖ ^ 2) 0 := by
    have := h3.fun_sub ((((hasDerivAt_id (0:ℝ)).mul_const (‖v‖ ^ 2)).const_add (inner ℝ y v)).const_mul μ)
    exact this.congr_deriv (by simp)
  have hs' := h4.tendsto_slope_zero_right
  have h5 : 0 ≤ inner ℝ (hessYY g x y v) v - μ * ‖v‖ ^ 2 := by
    refine ge_of_tendsto hs' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ) < t := ht
    have := mono_line h hs y v (by linarith : (0:ℝ) ≤ 0 + t)
    exact smul_nonneg (inv_nonneg.2 ht'.le) (sub_nonneg.2 this)
  linarith

lemma hess_unit (h : ContDiff ℝ 2 (Function.uncurry g)) {μ : ℝ} (hμ : 0 < μ) {x : E1 d1}
    (hs : StrongConvexOn Set.univ μ (g x)) (y : E2 d2) :
    IsUnit (hessYY g x y) ∧ ∀ w, ‖Ring.inverse (hessYY g x y) w‖ ≤ ‖w‖ / μ := by
  have hb : ∀ v, μ * ‖v‖ ≤ ‖hessYY g x y v‖ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 := hess_lower h hs y v
    have h2 := real_inner_le_norm (hessYY g x y v) v
    refine le_of_mul_le_mul_right ?_ hv'
    nlinarith
  have hu : IsUnit (hessYY g x y) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.ker_eq_bot']
    intro v hv
    have := hb v
    rw [show hessYY g x y v = 0 from hv, norm_zero] at this
    have : ‖v‖ ≤ 0 := by by_contra hc; push Not at hc; nlinarith [mul_pos hμ hc]
    exact norm_le_zero_iff.1 this
  refine ⟨hu, fun w => ?_⟩
  have h1 := hb (Ring.inverse (hessYY g x y) w)
  have h2 : hessYY g x y (Ring.inverse (hessYY g x y) w) = w := by
    have := Ring.mul_inverse_cancel _ hu
    exact congrArg (fun A : E2 d2 →L[ℝ] E2 d2 => A w) this
  rw [h2] at h1
  rw [le_div_iff₀ hμ]; linarith
end SC

theorem lemma_part1 {d1 d2 : ℕ} {X : Set (E1 d1)}
    {f g : E1 d1 → E2 d2 → ℝ} {ystar : E1 d1 → E2 d2}
    {Lfx Lfy Lfybar Cfy Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ}
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) (x : E1 d1) (hx : x ∈ X) (y : E2 d2) :
    ‖surr f g x y - gradEll f g ystar x‖ ≤
        Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy * ‖ystar x - y‖ := by
  set z := ystar x with hz
  have hμ := h2.μg_pos
  obtain ⟨u1, b1⟩ := hess_unit h2.smooth hμ (h2.strong_convex x hx) y
  obtain ⟨u2, b2⟩ := hess_unit h2.smooth hμ (h2.strong_convex x hx) z
  set H := hessYY g x y
  set H' := hessYY g x z
  set J := hessXY g x y
  set J' := hessXY g x z
  set p := gradY f x y
  set p' := gradY f x z
  set D := ‖z - y‖
  have hD : 0 ≤ D := norm_nonneg _
  have hC := h2.Cgxy_pos
  have hCf := h1.Cfy_pos
  have e0 : surr f g x y - gradEll f g ystar x = (gradX f x y - gradX f x z)
      - (J (Ring.inverse H (p - p')) + J (Ring.inverse H p' - Ring.inverse H' p')
        + (J - J') (Ring.inverse H' p')) := by
    simp only [surr, gradEll, map_sub, _root_.sub_apply]
    rw [← hz]
    abel
  have dD : ‖y - z‖ = D := norm_sub_rev _ _
  have a1 : ‖gradX f x y - gradX f x z‖ ≤ Lfx * D := by
    have := h1.gradX_lipschitz_y x y z; rwa [dD] at this
  have a2 : ‖J (Ring.inverse H (p - p'))‖ ≤ Cgxy * (Lfy * D / μg) := by
    refine (J.le_opNorm _).trans (mul_le_mul (h2.hessXY_bounded x hx y) ?_ (norm_nonneg _) hC.le)
    refine (b1 _).trans ?_
    have := h1.gradY_lipschitz_y x y z; rw [dD] at this
    gcongr
  have hp' : ‖p'‖ ≤ Cfy := h1.gradY_bounded x hx z
  have hq : ‖Ring.inverse H' p'‖ ≤ Cfy / μg := (b2 _).trans (by gcongr)
  have res : Ring.inverse H p' - Ring.inverse H' p' = Ring.inverse H ((H' - H) (Ring.inverse H' p')) := by
    have c1 : Ring.inverse H (H (Ring.inverse H' p')) = Ring.inverse H' p' :=
      congrArg (fun A : E2 d2 →L[ℝ] E2 d2 => A (Ring.inverse H' p')) (Ring.inverse_mul_cancel _ u1)
    have c2 : H' (Ring.inverse H' p') = p' :=
      congrArg (fun A : E2 d2 →L[ℝ] E2 d2 => A p') (Ring.mul_inverse_cancel _ u2)
    rw [_root_.sub_apply, map_sub, c1, c2]
  have hHH : ‖H' - H‖ ≤ Lgyy * D := h2.hessYY_lipschitz_y x hx z y
  have hJJ : ‖J - J'‖ ≤ Lgxy * D := by
    have := h2.hessXY_lipschitz_y x hx y z; rwa [dD] at this
  have a3 : ‖J (Ring.inverse H p' - Ring.inverse H' p')‖ ≤ Cgxy * (Lgyy * D * (Cfy / μg) / μg) := by
    refine (J.le_opNorm _).trans (mul_le_mul (h2.hessXY_bounded x hx y) ?_ (norm_nonneg _) hC.le)
    rw [res]
    refine (b1 _).trans ?_
    have : ‖(H' - H) (Ring.inverse H' p')‖ ≤ Lgyy * D * (Cfy / μg) :=
      ((H' - H).le_opNorm _).trans (mul_le_mul hHH hq (norm_nonneg _) (by have := h2.Lgyy_pos; positivity))
    gcongr
  have a4 : ‖(J - J') (Ring.inverse H' p')‖ ≤ Lgxy * D * (Cfy / μg) :=
    ((J - J').le_opNorm _).trans (mul_le_mul hJJ hq (norm_nonneg _) (by have := h2.Lgxy_pos; positivity))
  rw [e0]
  refine (norm_sub_le _ _).trans ?_
  have t1 := norm_add_le (J (Ring.inverse H (p - p')) + J (Ring.inverse H p' - Ring.inverse H' p'))
    ((J - J') (Ring.inverse H' p'))
  have t2 := norm_add_le (J (Ring.inverse H (p - p'))) (J (Ring.inverse H p' - Ring.inverse H' p'))
  have e1 : Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy * D = Lfx * D + (Cgxy * (Lfy * D / μg)
      + Cgxy * (Lgyy * D * (Cfy / μg) / μg) + Lgxy * D * (Cfy / μg)) := by
    rw [Lconst]; field_simp; ring
  rw [e1]; linarith

lemma gradX_lip {d1 d2 : ℕ} {X : Set (E1 d1)} {g : E1 d1 → E2 d2 → ℝ}
    {Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ}
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) {x : E1 d1} (hx : x ∈ X) (y y' : E2 d2) :
    ‖gradX g x y' - gradX g x y‖ ≤ Cgxy * ‖y' - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (hasFDerivAt_gradX h2.smooth x z).differentiableAt)
    (fun z _ => h2.hessXY_bounded x hx z) (Set.mem_univ y) (Set.mem_univ y')

lemma gradY_lip_x {d1 d2 : ℕ} {X : Set (E1 d1)} {g : E1 d1 → E2 d2 → ℝ} (hconvex : Convex ℝ X)
    {Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ}
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) {x1 x2 : E1 d1} (hx1 : x1 ∈ X) (hx2 : x2 ∈ X)
    (y v : E2 d2) :
    inner ℝ (gradY g x2 y - gradY g x1 y) v ≤ Cgxy * ‖x2 - x1‖ * ‖v‖ := by
  have hC := h2.Cgxy_pos
  have hS := h2.smooth.of_le one_le_two
  have key : ∀ t : ℝ, 0 ≤ t → (g x2 (y + t • v) - g x1 (y + t • v)) - (g x2 y - g x1 y)
      ≤ t * (Cgxy * ‖x2 - x1‖ * ‖v‖) := by
    intro t ht
    have := hconvex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun x => g x (y + t • v) - g x y) (C := Cgxy * (t * ‖v‖))
      (fun x _ => ((hasFDerivAt_fst hS x (y + t • v)).sub (hasFDerivAt_fst hS x y)).hasFDerivWithinAt)
      (fun x hx => by
        have := gradX_lip h2 hx y (y + t • v)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at this
        refine le_trans (le_of_eq ?_) this
        rw [← (hasFDerivAt_fst hS x (y + t • v)).fderiv, ← (hasFDerivAt_fst hS x y).fderiv]
        simp only [gradX, gradient]
        rw [← map_sub, LinearIsometryEquiv.norm_map]) hx1 hx2
    have := (le_abs_self _).trans this
    linarith
  have hd := (hasDerivAt_line h2.smooth x2 y v 0).sub (hasDerivAt_line h2.smooth x1 y v 0)
  rw [zero_smul, add_zero, ← inner_sub_left] at hd
  have hs := hd.tendsto_slope_zero_right
  refine le_of_tendsto hs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0:ℝ) < t := ht
  have := key t ht'.le
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Pi.sub_apply]
  rw [inv_mul_le_iff₀ ht']
  linarith

lemma gradY_ystar {d1 d2 : ℕ} {X : Set (E1 d1)} {g : E1 d1 → E2 d2 → ℝ} {ystar : E1 d1 → E2 d2}
    (hinner : IsInnerSol g X ystar) {x : E1 d1} (hx : x ∈ X) : gradY g x (ystar x) = 0 := by
  have : IsLocalMin (fun y => g x y) (ystar x) := Filter.Eventually.of_forall (fun y => hinner x hx y)
  rw [gradY, gradient, this.fderiv_eq_zero, map_zero]

theorem lemma_part2 {d1 d2 : ℕ} {X : Set (E1 d1)}
    {g : E1 d1 → E2 d2 → ℝ} {ystar : E1 d1 → E2 d2}
    {Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ} (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar) : ∀ x1 ∈ X, ∀ x2 ∈ X,
      ‖ystar x1 - ystar x2‖ ≤ Lyconst Cgxy μg * ‖x1 - x2‖ := by
  intro x1 hx1 x2 hx2
  have hμ := h2.μg_pos
  have hC := h2.Cgxy_pos
  have m := strong_mono h2.smooth (h2.strong_convex x1 hx1) (ystar x2) (ystar x1)
  have l := gradY_lip_x hconvex h2 hx1 hx2 (ystar x2) (ystar x1 - ystar x2)
  rw [gradY_ystar hinner hx1] at m
  rw [gradY_ystar hinner hx2] at l
  have hl := m.trans l
  rw [norm_sub_rev x2 x1] at hl
  rw [Lyconst, div_mul_eq_mul_div, le_div_iff₀ hμ]
  rcases (norm_nonneg (ystar x1 - ystar x2)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith

--ENDA

end TTSAux

theorem solution {d1 d2 : ℕ} (X : Set (E1 d1))
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (f g : E1 d1 → E2 d2 → ℝ) (ystar : E1 d1 → E2 d2)
    (Lfx Lfy Lfybar Cfy Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy : ℝ)
    (hclosed : IsClosed X) (hconvex : Convex ℝ X)
    (hf1 : ContDiff ℝ 1 (Function.uncurry f))
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar) :
    (∀ x ∈ X, ∀ y,
      ‖surr f g x y - gradEll f g ystar x‖ ≤
        Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy * ‖ystar x - y‖) ∧
    (∀ x1 ∈ X, ∀ x2 ∈ X,
      ‖ystar x1 - ystar x2‖ ≤ Lyconst Cgxy μg * ‖x1 - x2‖) :=
  ⟨TTSAux.lemma_part1 h1 h2, TTSAux.lemma_part2 hconvex h2 hinner⟩
