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

/-! ### Projection -/

lemma proj_vi {d : ℕ} {K : Set (E1 d)} {P : E1 d → E1 d} (hK : Convex ℝ K)
    (hP : SpectralProjGrad.Shared.IsProjOnto K P) (z y : E1 d)
    (hy : y ∈ K) : inner ℝ (z - P z) (y - P z) ≤ 0 := by
  obtain ⟨hPz, hmin⟩ := hP z
  have key : 2 * inner ℝ (z - P z) (y - P z) ≤ 0 := by
    apply limit_le (C := ‖y - P z‖ ^ 2)
    intro t ht0 ht1
    have hmem : P z + t • (y - P z) ∈ K := by
      have := hK hPz hy (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1; module
    have h := hmin _ hmem
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have e : z - (P z + t • (y - P z)) = (z - P z) - t • (y - P z) := by abel
    rw [e, norm_sub_sq_real (z - P z) (t • (y - P z)), norm_smul, real_inner_smul_right,
      Real.norm_eq_abs, abs_of_pos ht0] at hsq
    have : t * (2 * inner ℝ (z - P z) (y - P z)) ≤ t * (0 + t * ‖y - P z‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  linarith

lemma proj_le {d : ℕ} {K : Set (E1 d)} {P : E1 d → E1 d} (hK : Convex ℝ K)
    (hP : SpectralProjGrad.Shared.IsProjOnto K P) (z y : E1 d)
    (hy : y ∈ K) : ‖P z - y‖ ≤ ‖z - y‖ := by
  have h := proj_vi hK hP z y hy
  have e : z - y = (z - P z) - (y - P z) := by abel
  have h2 := norm_sub_sq_real (z - P z) (y - P z)
  rw [← e, norm_sub_rev y (P z)] at h2
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖z - P z‖]) (norm_nonneg _)

lemma proj_lip {d : ℕ} {K : Set (E1 d)} {P : E1 d → E1 d} (hK : Convex ℝ K)
    (hP : SpectralProjGrad.Shared.IsProjOnto K P) (z w : E1 d) : ‖P z - P w‖ ≤ ‖z - w‖ := by
  have h1 := proj_vi hK hP z (P w) (hP w).1
  have h2 := proj_vi hK hP w (P z) (hP z).1
  have h3 : ‖P z - P w‖ ^ 2 ≤ inner ℝ (z - w) (P z - P w) := by
    have e : inner ℝ (z - w) (P z - P w) - ‖P z - P w‖ ^ 2
        = - inner ℝ (z - P z) (P w - P z) - inner ℝ (w - P w) (P z - P w) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← inner_neg_right, neg_sub, ← inner_sub_left]
      congr 1; abel
    linarith
  have h4 := real_inner_le_norm (z - w) (P z - P w)
  rcases (norm_nonneg (P z - P w)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith) h0

/-! ### Conditional second moment -/

lemma ce_sq {d : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {u h M : Ω → E1 d} (hu : AEStronglyMeasurable[m] u P) (hu2 : MemLp u 2 P)
    (hh : MemLp h 2 P) (hM : P[h|m] =ᵐ[P] M) (β : ℝ) :
    P[fun ω => ‖u ω - β • h ω‖ ^ 2|m] =ᵐ[P]
      fun ω => ‖u ω‖ ^ 2 - 2 * β * inner ℝ (u ω) (M ω) + β ^ 2 * (P[fun ω => ‖h ω‖ ^ 2|m]) ω := by
  have i1 : Integrable (fun ω => ‖u ω‖ ^ 2) P := (memLp_two_iff_integrable_sq_norm hu2.1).1 hu2
  have i2 : Integrable (fun ω => ‖h ω‖ ^ 2) P := (memLp_two_iff_integrable_sq_norm hh.1).1 hh
  have i3 : Integrable (fun ω => inner ℝ (u ω) (h ω)) P  := by
    refine (i1.add i2).mono' ((hu2.1.inner hh.1)) (ae_of_all _ fun ω => ?_)
    have := norm_inner_le_norm (𝕜 := ℝ) (u ω) (h ω)
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖u ω‖ - ‖h ω‖), sq_nonneg ‖u ω‖, sq_nonneg ‖h ω‖]
  have e : (fun ω => ‖u ω - β • h ω‖ ^ 2) =
      ((fun ω => ‖u ω‖ ^ 2) - (2 * β) • (fun ω => inner ℝ (u ω) (h ω))) + (β ^ 2) • (fun ω => ‖h ω‖ ^ 2) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hu' : AEStronglyMeasurable[m] (fun ω => ‖u ω‖ ^ 2) P := by
    obtain ⟨u', q1, q2⟩ := hu
    refine ⟨fun ω => ‖u' ω‖ ^ 2, ?_, ?_⟩
    · exact (continuous_norm.pow 2).comp_stronglyMeasurable q1
    · filter_upwards [q2] with ω hω
      rw [hω]
  have c1 : P[fun ω => ‖u ω‖ ^ 2|m] =ᵐ[P] fun ω => ‖u ω‖ ^ 2 :=
    condExp_of_aestronglyMeasurable' hm hu' i1
  have c3 : P[fun ω => inner ℝ (u ω) (h ω)|m] =ᵐ[P] fun ω => inner ℝ (u ω) (P[h|m] ω) :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hu i3 (hh.integrable one_le_two)
  rw [e]
  have a1 := condExp_add (i1.sub (i3.smul (2 * β))) (i2.smul (β ^ 2)) m
  have a2 := condExp_sub i1 (i3.smul (2 * β)) m
  have a3 := condExp_smul (μ := P) (2 * β) (fun ω => inner ℝ (u ω) (h ω)) m
  have a4 := condExp_smul (μ := P) (β ^ 2) (fun ω => ‖h ω‖ ^ 2) m
  filter_upwards [a1, a2, a3, a4, c1, c3, hM] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, h7]
  simp only [smul_eq_mul]

/-- `E[‖h‖²|m] = ‖M‖² + E[‖h-M‖²|m]`. -/
lemma ce_var {d : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {h M : Ω → E1 d} (hM2 : MemLp M 2 P)
    (hh : MemLp h 2 P) (hM : P[h|m] =ᵐ[P] M) :
    P[fun ω => ‖h ω‖ ^ 2|m] =ᵐ[P]
      fun ω => ‖M ω‖ ^ 2 + (P[fun ω => ‖h ω - M ω‖ ^ 2|m]) ω := by
  have hMm : AEStronglyMeasurable[m] M P := stronglyMeasurable_condExp.aestronglyMeasurable.congr hM
  have := ce_sq hm hMm hM2 hh hM 1
  have e : (fun ω => ‖h ω - M ω‖ ^ 2) = fun ω => ‖M ω - (1:ℝ) • h ω‖ ^ 2 := by
    funext ω; rw [one_smul, norm_sub_rev]
  rw [e]
  filter_upwards [this] with ω h1
  rw [h1, real_inner_self_eq_norm_sq]; ring

/-! ### Basic facts about the run -/

section Run
variable {d1 d2 : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Set (E1 d1)} {f g : E1 d1 → E2 d2 → ℝ}
    {ystar : E1 d1 → E2 d2} {proj : E1 d1 → E1 d1}
    {α β : ℕ → ℝ} {x0 : E1 d1} {y0 : E2 d2}
    {x : ℕ → Ω → E1 d1} {y : ℕ → Ω → E2 d2}
    {hg : ℕ → Ω → E2 d2} {hf B : ℕ → Ω → E1 d1}
    {Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy σg σf : ℝ} {b : ℕ → ℝ}

lemma run_mem (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) (ω : Ω) : x k ω ∈ X := by
  cases k with
  | zero => rw [hrun.x_start]; exact hrun.start_mem
  | succ n => rw [hrun.x_step]; exact (hrun.projection _).1

lemma hg_L2 (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) : MemLp (hg k) 2 P :=
  (memLp_two_iff_integrable_sq_norm (hrun.hg_measurable k).aestronglyMeasurable).2
    (hrun.hg_sq_integrable k)

lemma hf_L2 (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) : MemLp (hf k) 2 P :=
  (memLp_two_iff_integrable_sq_norm (hrun.hf_measurable k).aestronglyMeasurable).2
    (hrun.hf_sq_integrable k)

lemma run_y (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) :
    Measurable (y k) ∧ MemLp (y k) 2 P := by
  induction k with
  | zero =>
    have : y 0 = fun _ => y0 := funext hrun.y_start
    rw [this]; exact ⟨measurable_const, memLp_const _⟩
  | succ n ih =>
    have : y (n+1) = fun ω => y n ω - β n • hg n ω := funext (hrun.y_step n)
    rw [this]
    exact ⟨ih.1.sub ((hrun.hg_measurable n).const_smul (β n)), ih.2.sub ((hg_L2 hrun n).const_smul (β n))⟩

lemma run_x (hconvex : Convex ℝ X) (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) :
    Measurable (x k) ∧ MemLp (x k) 2 P := by
  have hl := proj_lip hconvex hrun.projection
  have hc : Continuous proj :=
    (LipschitzWith.of_dist_le_mul (K := 1) (fun z w => by
      rw [dist_eq_norm, dist_eq_norm]; simpa using hl z w)).continuous
  induction k with
  | zero =>
    have : x 0 = fun _ => x0 := funext hrun.x_start
    rw [this]; exact ⟨measurable_const, memLp_const _⟩
  | succ n ih =>
    have : x (n+1) = fun ω => proj (x n ω - α n • hf n ω) := funext (hrun.x_step n)
    rw [this]
    have m1 : Measurable (fun ω => proj (x n ω - α n • hf n ω)) :=
      hc.measurable.comp (ih.1.sub ((hrun.hf_measurable n).const_smul (α n)))
    refine ⟨m1, ?_⟩
    have m2 : MemLp (fun ω => x n ω - α n • hf n ω) 2 P := ih.2.sub ((hf_L2 hrun n).const_smul (α n))
    refine (m2.norm.add (memLp_const (‖proj 0‖))).mono' m1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := hl (x n ω - α n • hf n ω) 0
    rw [sub_zero] at h1
    have h2 := norm_add_le (proj (x n ω - α n • hf n ω) - proj 0) (proj 0)
    rw [sub_add_cancel] at h2
    simp only [Pi.add_apply]; linarith

lemma ystar_meas (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) (hinner : IsInnerSol g X ystar)
    {m : MeasurableSpace Ω} {z : Ω → E1 d1} (hz : Measurable[m] z) (hzX : ∀ ω, z ω ∈ X) :
    Measurable[m] (fun ω => ystar (z ω)) := by
  have hl := lemma_part2 hconvex h2 hinner
  have hL : 0 ≤ Lyconst Cgxy μg := div_nonneg h2.Cgxy_pos.le h2.μg_pos.le
  have hc : Continuous (X.restrict ystar) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨Lyconst Cgxy μg, hL⟩) (fun z w => by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]; exact hl z z.2 w w.2)).continuous
  have h1 : Measurable[m] (fun ω => (⟨z ω, hzX ω⟩ : X)) := hz.subtype_mk
  exact hc.measurable.comp h1

lemma ystar_L2 (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) :
    MemLp (fun ω => ystar (x k ω)) 2 P := by
  have hl := lemma_part2 hconvex h2 hinner
  have hx := run_x hconvex hrun k
  have hd : MemLp (fun ω => x k ω - x0) 2 P := hx.2.sub (memLp_const x0)
  refine ((hd.norm.const_mul (Lyconst Cgxy μg)).add (memLp_const (‖ystar x0‖))).mono'
    (ystar_meas hconvex h2 hinner hx.1 (run_mem hrun k)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have h1 := hl _ (run_mem hrun k ω) _ hrun.start_mem
  have h2 := norm_add_le (ystar (x k ω) - ystar x0) (ystar x0)
  rw [sub_add_cancel] at h2
  simp only [Pi.add_apply]; linarith

lemma err_L2 (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (j k : ℕ) :
    MemLp (fun ω => y j ω - ystar (x k ω)) 2 P :=
  (run_y hrun j).2.sub (ystar_L2 hconvex h2 hinner hrun k)

lemma err_int (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (j k : ℕ) :
    Integrable (fun ω => ‖y j ω - ystar (x k ω)‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (err_L2 hconvex h2 hinner hrun j k).1).1
    (err_L2 hconvex h2 hinner hrun j k)

lemma Fk_x (k : ℕ) : Measurable[Fk x y k] (x k) := by
  have : MeasurableSpace.comap (x k) inferInstance ≤ Fk x y k :=
    le_trans le_sup_left (le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (k+1)) =>
      (MeasurableSpace.comap (x j) inferInstance ⊔ MeasurableSpace.comap (y j) inferInstance))
      k (Finset.self_mem_range_succ k) le_rfl)
  exact measurable_iff_comap_le.2 this

lemma Fk_y (k : ℕ) : Measurable[Fk x y k] (y k) := by
  have : MeasurableSpace.comap (y k) inferInstance ≤ Fk x y k :=
    le_trans le_sup_right (le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (k+1)) =>
      (MeasurableSpace.comap (x j) inferInstance ⊔ MeasurableSpace.comap (y j) inferInstance))
      k (Finset.self_mem_range_succ k) le_rfl)
  exact measurable_iff_comap_le.2 this

lemma Fk_le (hconvex : Convex ℝ X) (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) :
    Fk x y k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ => sup_le (run_x hconvex hrun j).1.comap_le (run_y hrun j).1.comap_le

lemma Fk'_le (hconvex : Convex ℝ X) (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (k : ℕ) :
    Fk' x y k ≤ ‹MeasurableSpace Ω› :=
  sup_le (Fk_le hconvex hrun k) (run_y hrun (k+1)).1.comap_le

lemma Fk'_x (k : ℕ) : Measurable[Fk' x y k] (x k) :=
  (Fk_x k).mono le_sup_left le_rfl

theorem eq50 (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (k : ℕ) (hβ : 0 ≤ β k)
    (hstep : β k * Lg ^ 2 * (1 + σg ^ 2) ≤ μg) :
    P[fun ω => ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2|Fk x y k] ≤ᵐ[P]
      fun ω => (1 - β k * μg) * ‖y k ω - ystar (x k ω)‖ ^ 2 + β k ^ 2 * σg ^ 2 := by
  have hm := Fk_le hconvex hrun k
  have hu : Measurable[Fk x y k] (fun ω => y k ω - ystar (x k ω)) :=
    (Fk_y k).sub (ystar_meas hconvex h2 hinner (Fk_x k) (run_mem hrun k))
  have hu2 := err_L2 hconvex h2 hinner hrun k k
  have hM := h3.hg_mean k
  have bM : ∀ ω, ‖gradY g (x k ω) (y k ω)‖ ≤ Lg * ‖y k ω - ystar (x k ω)‖ := by
    intro ω
    have := h2.gradY_lipschitz_y _ (run_mem hrun k ω) (y k ω) (ystar (x k ω))
    rwa [gradY_ystar hinner (run_mem hrun k ω), sub_zero] at this
  have hMm : AEStronglyMeasurable (fun ω => gradY g (x k ω) (y k ω)) P :=
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable.congr hM
  have hM2 : MemLp (fun ω => gradY g (x k ω) (y k ω)) 2 P :=
    (hu2.norm.const_mul Lg).mono' hMm (ae_of_all _ bM)
  have c1 := ce_sq hm hu.stronglyMeasurable.aestronglyMeasurable hu2 (hg_L2 hrun k) hM (β k)
  have c2 := ce_var hm hM2 (hg_L2 hrun k) hM
  have e : (fun ω => ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2) =
      fun ω => ‖(y k ω - ystar (x k ω)) - β k • hg k ω‖ ^ 2 := by
    funext ω; rw [hrun.y_step]; congr 2; abel
  rw [e]
  filter_upwards [c1, c2, h3.hg_variance k] with ω a1 a2 a3
  rw [a1, a2]
  have s1 := strong_mono h2.smooth (h2.strong_convex _ (run_mem hrun k ω)) (ystar (x k ω)) (y k ω)
  rw [gradY_ystar hinner (run_mem hrun k ω), sub_zero, real_inner_comm] at s1
  have s2 := pow_le_pow_left₀ (norm_nonneg _) (bM ω) 2
  rw [mul_pow] at s2
  set E := ‖y k ω - ystar (x k ω)‖ ^ 2
  set N := ‖gradY g (x k ω) (y k ω)‖ ^ 2
  have hE : 0 ≤ E := by positivity
  have t1 : β k * (μg * E) ≤ β k * inner ℝ (y k ω - ystar (x k ω)) (gradY g (x k ω) (y k ω)) :=
    mul_le_mul_of_nonneg_left s1 hβ
  have t2 : β k ^ 2 * (N + (P[fun ω => ‖hg k ω - gradY g (x k ω) (y k ω)‖ ^ 2|Fk x y k]) ω)
      ≤ β k ^ 2 * (N + σg ^ 2 * (1 + N)) := by gcongr
  have t3 : β k ^ 2 * (1 + σg ^ 2) * N ≤ β k ^ 2 * (1 + σg ^ 2) * (Lg ^ 2 * E) := by gcongr
  have t4 : (β k * E) * (β k * Lg ^ 2 * (1 + σg ^ 2)) ≤ (β k * E) * μg :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  nlinarith

variable {Lfx Lfy Lfybar Cfy : ℝ}

lemma b_nonneg (h3 : Asm3 P f g ystar x y hg hf B σg σf b) (k : ℕ) : 0 ≤ b k := by
  obtain ⟨ω, hω⟩ := (h3.B_bounded k).exists
  exact (norm_nonneg _).trans hω

lemma Lconst_pos (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy) : 0 < Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy := by
  have := h1.Lfx_nonneg; have := h1.Lfy_nonneg; have := h1.Cfy_pos; have := h2.μg_pos
  have := h2.Lgxy_pos; have := h2.Lgyy_pos; have := h2.Cgxy_pos
  unfold Lconst; positivity

lemma three_sq {d : ℕ} (a b c : E1 d) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 := norm_add₃_le (a := a) (b := b) (c := c)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

lemma hf_M_L2 (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X)) (k : ℕ) :
    MemLp (fun ω => surr f g (x k ω) (y (k + 1) ω) + B k ω) 2 P := by
  have hMm : AEStronglyMeasurable (fun ω => surr f g (x k ω) (y (k + 1) ω) + B k ω) P :=
    (stronglyMeasurable_condExp.mono (Fk'_le hconvex hrun k)).aestronglyMeasurable.congr (h3.hf_mean k)
  obtain ⟨S, hS⟩ := hbounded
  have hu2 := err_L2 hconvex h2 hinner hrun (k+1) k
  refine ((hu2.norm.const_mul (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy)).add
    (memLp_const (√S + b k))).mono' hMm ?_
  filter_upwards [h3.B_bounded k] with ω hB
  have hx := run_mem hrun k ω
  have a1 := lemma_part1 (ystar := ystar) h1 h2 (x k ω) hx (y (k+1) ω)
  rw [norm_sub_rev (ystar _)] at a1
  have a2 : ‖gradEll f g ystar (x k ω)‖ ≤ √S := Real.le_sqrt_of_sq_le (hS ⟨_, hx, rfl⟩)
  have a3 := norm_add₃_le (a := surr f g (x k ω) (y (k + 1) ω) - gradEll f g ystar (x k ω))
    (b := gradEll f g ystar (x k ω)) (c := B k ω)
  rw [sub_add_cancel] at a3
  simp only [Pi.add_apply]; linarith

theorem eq14 (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X)) (k : ℕ) :
      P[fun ω => ‖hf k ω‖ ^ 2|Fk' x y k] ≤ᵐ[P]
        fun ω => sigTilde2 σf X f g ystar + 3 * b k ^ 2 +
          3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 *
            ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2 := by
  have c2 := ce_var (Fk'_le hconvex hrun k) (hf_M_L2 hconvex h1 h2 hinner hrun h3 hbounded k)
    (hf_L2 hrun k) (h3.hf_mean k)
  have e : (fun ω => ‖hf k ω - (surr f g (x k ω) (y (k + 1) ω) + B k ω)‖ ^ 2) =
      fun ω => ‖hf k ω - B k ω - surr f g (x k ω) (y (k + 1) ω)‖ ^ 2 := by
    funext ω; congr 2; abel
  rw [e] at c2
  filter_upwards [c2, h3.hf_variance k, h3.B_bounded k] with ω a1 a2 hB
  rw [a1]
  have hx := run_mem hrun k ω
  have b1 := lemma_part1 (ystar := ystar) h1 h2 (x k ω) hx (y (k+1) ω)
  rw [norm_sub_rev (ystar _)] at b1
  have b1' := pow_le_pow_left₀ (norm_nonneg _) b1 2
  rw [mul_pow] at b1'
  have b2 : ‖gradEll f g ystar (x k ω)‖ ^ 2 ≤ sSup ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X) :=
    le_csSup hbounded ⟨_, hx, rfl⟩
  have b3 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have b4 := three_sq (surr f g (x k ω) (y (k + 1) ω) - gradEll f g ystar (x k ω))
    (gradEll f g ystar (x k ω)) (B k ω)
  rw [sub_add_cancel] at b4
  rw [sigTilde2]; linarith

--ENDB

/-! ### Integrated one-step bounds -/

lemma Dy_nonneg (k : ℕ) : 0 ≤ Dy P ystar x y k := integral_nonneg fun _ => by positivity

lemma sSup_nonneg' : 0 ≤ sigTilde2 σf X f g ystar := by
  unfold sigTilde2
  have : 0 ≤ sSup ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, _, rfl⟩
    positivity
  positivity

lemma int_two {F G : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P) (a c r : ℝ) :
    ∫ ω, ((a * F ω + c * G ω) + r) ∂P = a * (∫ ω, F ω ∂P) + c * (∫ ω, G ω ∂P) + r := by
  have e1 := integral_add (μ := P) (f := fun ω => a * F ω + c * G ω) (g := fun _ => r)
    ((hF.const_mul a).add (hG.const_mul c)) (integrable_const r)
  have e2 := integral_add (μ := P) (f := fun ω => a * F ω) (g := fun ω => c * G ω)
    (hF.const_mul a) (hG.const_mul c)
  rw [e1, e2, integral_const_mul, integral_const_mul]
  simp

lemma int_affine {F : Ω → ℝ} (hF : Integrable F P) (a r : ℝ) :
    ∫ ω, (a * F ω + r) ∂P = a * (∫ ω, F ω ∂P) + r := by
  have e1 := integral_add (μ := P) (f := fun ω => a * F ω) (g := fun _ => r)
    (hF.const_mul a) (integrable_const r)
  rw [e1, integral_const_mul]
  simp

lemma y_step_int (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (k : ℕ) (hβ : 0 ≤ β k)
    (hstep : β k * Lg ^ 2 * (1 + σg ^ 2) ≤ μg) :
    Dy P ystar x y (k + 1) ≤
      (1 - β k * μg) * (∫ ω, ‖y k ω - ystar (x k ω)‖ ^ 2 ∂P) + β k ^ 2 * σg ^ 2 := by
  have h := eq50 hconvex h2 hinner hrun h3 k hβ hstep
  have i1 := err_int hconvex h2 hinner hrun k k
  have hI := integral_mono_ae integrable_condExp ((i1.const_mul (1 - β k * μg)).add
    (integrable_const (β k ^ 2 * σg ^ 2))) h
  rw [integral_condExp (Fk_le hconvex hrun k)] at hI
  exact hI.trans (le_of_eq (int_affine i1 _ _))

lemma hf_int (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X)) (k : ℕ) :
    ∫ ω, ‖hf k ω‖ ^ 2 ∂P ≤ sigTilde2 σf X f g ystar + 3 * b k ^ 2 +
          3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * Dy P ystar x y (k + 1) := by
  have h := eq14 hconvex h1 h2 hinner hrun h3 hbounded k
  have i1 := err_int hconvex h2 hinner hrun (k+1) k
  have hI := integral_mono_ae integrable_condExp ((integrable_const _).add (i1.const_mul _)) h
  rw [integral_condExp (Fk'_le hconvex hrun k)] at hI
  have e : ∫ ω, ((sigTilde2 σf X f g ystar + 3 * b k ^ 2) +
        3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2) ∂P =
      (sigTilde2 σf X f g ystar + 3 * b k ^ 2) +
        3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * Dy P ystar x y (k + 1) := by
    calc _ = ∫ ω, (3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2
            + (sigTilde2 σf X f g ystar + 3 * b k ^ 2)) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => add_comm _ _)
      _ = 3 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * (∫ ω, ‖y (k + 1) ω - ystar (x k ω)‖ ^ 2 ∂P)
            + (sigTilde2 σf X f g ystar + 3 * b k ^ 2) := int_affine i1 _ _
      _ = _ := add_comm _ _
  exact hI.trans (le_of_eq e)

lemma drift_int (hconvex : Convex ℝ X)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf) (n : ℕ) (hα : 0 ≤ α n) {c : ℝ} (hc : 0 < c) :
    ∫ ω, ‖y (n+1) ω - ystar (x (n+1) ω)‖ ^ 2 ∂P ≤ (1 + c) * Dy P ystar x y (n + 1) +
      (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ∫ ω, ‖hf n ω‖ ^ 2 ∂P := by
  have i1 := err_int hconvex h2 hinner hrun (n+1) n
  have i2 := hrun.hf_sq_integrable n
  have e : (1 + c) * Dy P ystar x y (n + 1) +
      (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ∫ ω, ‖hf n ω‖ ^ 2 ∂P =
      ∫ ω, ((1 + c) * ‖y (n+1) ω - ystar (x n ω)‖ ^ 2 +
        (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ‖hf n ω‖ ^ 2) ∂P := by
    have e1 := integral_add (μ := P) (f := fun ω => (1 + c) * ‖y (n+1) ω - ystar (x n ω)‖ ^ 2)
      (g := fun ω => (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ‖hf n ω‖ ^ 2)
      (i1.const_mul _) (i2.const_mul _)
    rw [e1, integral_const_mul, integral_const_mul]
    rfl
  rw [e]
  refine integral_mono (err_int hconvex h2 hinner hrun (n+1) (n+1))
    ((i1.const_mul _).add (i2.const_mul _)) fun ω => ?_
  have hxn := run_mem hrun n ω
  have hL : 0 ≤ Lyconst Cgxy μg := div_nonneg h2.Cgxy_pos.le h2.μg_pos.le
  have l1 := lemma_part2 hconvex h2 hinner _ hxn _ (run_mem hrun (n+1) ω)
  have l2 : ‖x n ω - x (n+1) ω‖ ≤ α n * ‖hf n ω‖ := by
    rw [norm_sub_rev, hrun.x_step]
    refine (proj_le hconvex hrun.projection _ _ hxn).trans (le_of_eq ?_)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hα]
  have l3 : ‖ystar (x n ω) - ystar (x (n+1) ω)‖ ≤ Lyconst Cgxy μg * (α n * ‖hf n ω‖) :=
    l1.trans (mul_le_mul_of_nonneg_left l2 hL)
  have l4 := pow_le_pow_left₀ (norm_nonneg _) l3 2
  have l5 : ‖y (n+1) ω - ystar (x (n+1) ω)‖ ≤ ‖y (n+1) ω - ystar (x n ω)‖ +
      ‖ystar (x n ω) - ystar (x (n+1) ω)‖ := by
    have := norm_add_le (y (n+1) ω - ystar (x n ω)) (ystar (x n ω) - ystar (x (n+1) ω))
    rwa [sub_add_sub_cancel] at this
  have l6 := pow_le_pow_left₀ (norm_nonneg _) l5 2
  set p := ‖y (n+1) ω - ystar (x n ω)‖
  set q := ‖ystar (x n ω) - ystar (x (n+1) ω)‖
  have l7 : (p + q) ^ 2 ≤ (1 + c) * p ^ 2 + (1 + 1 / c) * q ^ 2 := by
    have : (1 + c) * p ^ 2 + (1 + 1 / c) * q ^ 2 - (p + q) ^ 2 = (c * p - q) ^ 2 / c := by
      field_simp; ring
    have h0 : 0 ≤ (c * p - q) ^ 2 / c := by positivity
    linarith
  have l8 : (1 + 1 / c) * q ^ 2 ≤ (1 + 1 / c) * (Lyconst Cgxy μg * (α n * ‖hf n ω‖)) ^ 2 :=
    mul_le_mul_of_nonneg_left l4 (by positivity)
  have e2 : (1 + 1 / c) * (Lyconst Cgxy μg * (α n * ‖hf n ω‖)) ^ 2 =
    (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ‖hf n ω‖ ^ 2 := by ring
  show ‖y (n+1) ω - ystar (x (n+1) ω)‖ ^ 2 ≤ (1 + c) * p ^ 2 +
    (1 + 1 / c) * ((Lyconst Cgxy μg) ^ 2 * α n ^ 2) * ‖hf n ω‖ ^ 2
  linarith

set_option maxHeartbeats 1000000 in
/-- Real-number contraction used in the tracking recursion. -/
lemma num_step {a μ β β' c0 α L Ly W S Sn σ D A H : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hβ' : 0 < β')
    (ha : a = β * μ) (ha1 : a ≤ 1) (hr : β' ≤ (1 + a / 8) * β) (hα : α ^ 2 ≤ c0 ^ 2 * β' ^ 3)
    (hb : 48 * (c0 ^ 2 * Ly ^ 2 / μ) * L ^ 2 * β ≤ μ) (hW : 0 ≤ W) (hSn : Sn ≤ S) (hS : 0 ≤ S)
    (h1 : D ≤ (1 - a) * A + β ^ 2 * σ ^ 2)
    (h2 : A ≤ (1 + a / 2) * W + (1 + 1 / (a / 2)) * (Ly ^ 2 * α ^ 2) * H)
    (h3 : H ≤ Sn + 3 * L ^ 2 * W) :
    D ≤ (1 - a / 4) * W + β ^ 2 * (σ ^ 2 + 4 * (c0 ^ 2 * Ly ^ 2 / μ) * S) := by
  have ha0 : 0 < a := by rw [ha]; positivity
  set Q := c0 ^ 2 * Ly ^ 2 / μ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have t1 : β' ^ 3 ≤ 3 / 2 * β ^ 3 := by
    have : β' ≤ 9 / 8 * β := by nlinarith
    have := pow_le_pow_left₀ hβ'.le this 3
    have h0 : 0 < β ^ 3 := by positivity
    nlinarith
  have hH : H ≤ S + 3 * L ^ 2 * W := by linarith
  have hH0 : 0 ≤ S + 3 * L ^ 2 * W := by positivity
  have t2 : (1 + 1 / (a / 2)) * (Ly ^ 2 * α ^ 2) * H ≤
      (1 + 1 / (a / 2)) * (Ly ^ 2 * (c0 ^ 2 * (3 / 2 * β ^ 3))) * (S + 3 * L ^ 2 * W) := by
    have : α ^ 2 ≤ c0 ^ 2 * (3 / 2 * β ^ 3) := hα.trans (by gcongr)
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_
    gcongr
  have t3 : (1 - a) * ((1 + 1 / (a / 2)) * (Ly ^ 2 * (c0 ^ 2 * (3 / 2 * β ^ 3)))) ≤ 3 * Q * β ^ 2 := by
    have e1 : (1 - a) * ((1 + 1 / (a / 2)) * (Ly ^ 2 * (c0 ^ 2 * (3 / 2 * β ^ 3)))) =
        ((1 - a) * (a + 2) / 2) * (3 * Q * β ^ 2) := by
      rw [hQ, ha]; field_simp
    rw [e1]
    have : (1 - a) * (a + 2) / 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (by positivity) this
  have t4 : (1 - a) * A ≤ (1 - a) * ((1 + a / 2) * W) + 3 * Q * β ^ 2 * (S + 3 * L ^ 2 * W) := by
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right t2 _)) (sub_nonneg.2 ha1)
    have h6 := mul_le_mul_of_nonneg_right t3 hH0
    nlinarith
  have t5 : 9 * Q * L ^ 2 * β ^ 2 * W ≤ a / 4 * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW
    have : 48 * Q * L ^ 2 * β * β ≤ μ * β := mul_le_mul_of_nonneg_right hb hβ.le
    rw [ha]; nlinarith [mul_pos hμ hβ]
  have t6 : (1 - a) * ((1 + a / 2) * W) ≤ (1 - a / 2) * W := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hW
  have t7 : 0 ≤ Q * S * β ^ 2 := by positivity
  nlinarith

lemma G1_succ (β : ℕ → ℝ) (μ : ℝ) (k : ℕ) : G1 β μ 0 (k+1) = G1 β μ 0 k * (1 - β (k+1) * μ / 4) := by
  unfold G1; rw [Finset.prod_Icc_succ_top (Nat.zero_le _)]

lemma G2_succ (α : ℕ → ℝ) (μ : ℝ) {m k : ℕ} (h : m ≤ k + 1) :
    G2 α μ m (k+1) = G2 α μ m k * (1 - α (k+1) * μ) := by
  unfold G2; rw [Finset.prod_Icc_succ_top h]

lemma G2_self (α : ℕ → ℝ) (μ : ℝ) (k : ℕ) : G2 α μ (k+1) k = 1 := by
  unfold G2; rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]

lemma sq_bd {α β c0 : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α ≤ c0 * β ^ ((3:ℝ)/2)) :
    α ^ 2 ≤ c0 ^ 2 * β ^ 3 := by
  have := pow_le_pow_left₀ hα.le h 2
  rw [mul_pow] at this
  have e : (β ^ ((3:ℝ)/2)) ^ 2 = β ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_natCast]; norm_num
  rwa [e] at this

set_option maxHeartbeats 1000000 in
theorem eq55 {c0 : ℝ} (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X))
    (hc0 : 0 < c0)
    (hαpos : ∀ k, 0 < α k) (hβpos : ∀ k, 0 < β k)
    (hαβ : ∀ k, α k ≤ c0 * (β k) ^ ((3 : ℝ) / 2))
    (hβratio : ∀ k, 1 ≤ k → β (k - 1) ≤ (1 + β k * μg / 8) * β k)
    (hβmax1 : ∀ k, β k ≤ 1 / μg)
    (hβmax2 : ∀ k, β k ≤ μg / (Lg ^ 2 * (1 + σg ^ 2)))
    (hβmax3 : ∀ k, β k ≤ μg ^ 2 /
      (48 * c0 ^ 2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 *
        (Lyconst Cgxy μg) ^ 2)) (k : ℕ) :
      Dy P ystar x y (k + 1) ≤
        G1 β μg 0 k * Dy P ystar x y 0 +
          Cy1 μg σg c0 Cgxy σf b X f g ystar * β k := by
  have hμ := h2.μg_pos
  have hL := Lconst_pos h1 h2
  have hLy : 0 < Lyconst Cgxy μg := div_pos h2.Cgxy_pos hμ
  have ha1 : ∀ k, β k * μg ≤ 1 := fun k => (le_div_iff₀ hμ).1 (hβmax1 k)
  have hstep : ∀ k, β k * Lg ^ 2 * (1 + σg ^ 2) ≤ μg := by
    intro k
    rcases (by positivity : 0 ≤ Lg ^ 2 * (1 + σg ^ 2)).eq_or_lt with h0 | h0
    · rw [mul_assoc, ← h0, mul_zero]; exact hμ.le
    · rw [mul_assoc]; exact (le_div_iff₀ h0).1 (hβmax2 k)
  have hS : 0 ≤ sigTilde2 σf X f g ystar + 3 * b 0 ^ 2 := by
    have := sSup_nonneg' (σf := σf) (X := X) (f := f) (g := g) (ystar := ystar); positivity
  set S := sigTilde2 σf X f g ystar + 3 * b 0 ^ 2 with hSdef
  set C := σg ^ 2 + 4 * (c0 ^ 2 * Lyconst Cgxy μg ^ 2 / μg) * S with hC
  have hC0 : 0 ≤ C := by positivity
  have hCy : Cy1 μg σg c0 Cgxy σf b X f g ystar = 8 / μg * C := by
    rw [Cy1, hC, hSdef]; ring
  rw [hCy]
  induction k with
  | zero =>
    have h := y_step_int hconvex h2 hinner hrun h3 0 (hβpos 0).le (hstep 0)
    have hD := Dy_nonneg (P := P) (ystar := ystar) (x := x) (y := y) 0
    have e : G1 β μg 0 0 = 1 - β 0 * μg / 4 := by simp [G1]
    rw [e]
    have h' : Dy P ystar x y (0+1) ≤ (1 - β 0 * μg) * Dy P ystar x y 0 + β 0 ^ 2 * σg ^ 2 := h
    have hb0 := hβpos 0
    have t1 : β 0 ^ 2 * σg ^ 2 ≤ β 0 ^ 2 * C := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hC]; have : 0 ≤ 4 * (c0 ^ 2 * Lyconst Cgxy μg ^ 2 / μg) * S := by positivity
      linarith
    have t2 : β 0 ^ 2 * C ≤ 8 / μg * C * β 0 := by
      have : β 0 ≤ 8 / μg := (hβmax1 0).trans (by gcongr; norm_num)
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hC0 hb0.le)
      linarith
    nlinarith [mul_nonneg (mul_pos hb0 hμ).le hD]
  | succ n ih =>
    have hb := hβpos (n+1)
    have ha0 : 0 < β (n+1) * μg := by positivity
    have q1 := y_step_int hconvex h2 hinner hrun h3 (n+1) hb.le (hstep (n+1))
    have q2 := drift_int hconvex h2 hinner hrun n (hαpos n).le (c := β (n+1) * μg / 2) (by positivity)
    have q3 := hf_int hconvex h1 h2 hinner hrun h3 hbounded n
    have hr : β n ≤ (1 + β (n+1) * μg / 8) * β (n+1) := hβratio (n+1) (by omega)
    have hbn : b n ^ 2 ≤ b 0 ^ 2 := pow_le_pow_left₀ (b_nonneg h3 n) (h3.b_antitone (Nat.zero_le n)) 2
    have hb3 : 48 * (c0 ^ 2 * Lyconst Cgxy μg ^ 2 / μg) * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * β (n+1) ≤ μg := by
      have := (le_div_iff₀ (by positivity)).1 (hβmax3 (n+1))
      refine le_of_mul_le_mul_right ?_ hμ
      calc _ = β (n+1) * (48 * c0 ^ 2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 * (Lyconst Cgxy μg) ^ 2) := by
            field_simp
        _ ≤ μg * μg := by rw [← sq]; exact this
    have q := num_step hμ hb (hβpos n) rfl (ha1 (n+1)) hr (sq_bd (hαpos n) (hβpos n) (hαβ n)) hb3
      (Dy_nonneg (P := P) (ystar := ystar) (x := x) (y := y) (n+1)) (by rw [hSdef]; linarith) hS q1 q2 q3
    rw [← hC] at q
    rw [G1_succ]
    set a := β (n+1) * μg with ha
    have h14 : 0 ≤ 1 - a / 4 := by linarith [ha1 (n+1)]
    have r1 := mul_le_mul_of_nonneg_left ih h14
    have r2 : (1 - a / 4) * (8 / μg * C * β n) + β (n+1) ^ 2 * C ≤ 8 / μg * C * β (n+1) := by
      have s1 : (1 - a / 4) * (8 / μg * C * β n) ≤ (1 - a / 4) * (8 / μg * C * ((1 + a / 8) * β (n+1))) := by
        gcongr
      have s2 : 8 / μg * C * β (n+1) - ((1 - a / 4) * (8 / μg * C * ((1 + a / 8) * β (n+1))) + β (n+1) ^ 2 * C)
          = C * β (n+1) / μg * (a ^ 2 / 4) := by
        rw [ha]; field_simp; ring
      have s3 : 0 ≤ C * β (n+1) / μg * (a ^ 2 / 4) := by positivity
      linarith
    calc _ ≤ _ := q
      _ ≤ _ := by linarith

--ENDC

/-! ### Outer iterate recursion -/

set_option maxHeartbeats 1000000 in
lemma x_step_int {μℓ : ℝ} {xstar : E1 d1} (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X))
    (hμℓ : 0 < μℓ)
    (hweak : WeaklyConvexWith X (ell f ystar) (gradEll f g ystar) μℓ)
    (hxstar : xstar ∈ X) (hoptimal : ∀ z ∈ X, ell f ystar xstar ≤ ell f ystar z)
    (k : ℕ) (hα : 0 < α k) :
    Dx P x xstar (k + 1) ≤ (1 - α k * μℓ) * Dx P x xstar k +
      (2 * α k * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 / μℓ +
        3 * α k ^ 2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2) * Dy P ystar x y (k + 1) +
      (2 * α k * b k ^ 2 / μℓ + α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b k ^ 2)) := by
  have hm := Fk'_le hconvex hrun k
  have hx := run_x hconvex hrun k
  set L := Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy with hLdef
  have hu : Measurable[Fk' x y k] (fun ω => x k ω - xstar) := (Fk'_x k).sub measurable_const
  have hu2 : MemLp (fun ω => x k ω - xstar) 2 P := hx.2.sub (memLp_const xstar)
  have c1 := ce_sq hm hu.stronglyMeasurable.aestronglyMeasurable hu2 (hf_L2 hrun k) (h3.hf_mean k) (α k)
  have c2 := eq14 hconvex h1 h2 hinner hrun h3 hbounded k
  have iu : Integrable (fun ω => ‖x k ω - xstar‖ ^ 2) P := (memLp_two_iff_integrable_sq_norm hu2.1).1 hu2
  have ie := err_int hconvex h2 hinner hrun (k+1) k
  have hv2 : MemLp (fun ω => (x k ω - xstar) - α k • hf k ω) 2 P :=
    hu2.sub ((hf_L2 hrun k).const_smul (α k))
  have iv : Integrable (fun ω => ‖(x k ω - xstar) - α k • hf k ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hv2.1).1 hv2
  have hx' : MemLp (fun ω => x (k+1) ω - xstar) 2 P := (run_x hconvex hrun (k+1)).2.sub (memLp_const xstar)
  have ix' : Integrable (fun ω => ‖x (k+1) ω - xstar‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hx'.1).1 hx'
  have s1 : Dx P x xstar (k + 1) ≤ ∫ ω, ‖(x k ω - xstar) - α k • hf k ω‖ ^ 2 ∂P := by
    refine integral_mono ix' iv fun ω => ?_
    have := proj_le hconvex hrun.projection (x k ω - α k • hf k ω) xstar hxstar
    rw [← hrun.x_step, sub_right_comm] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set K := 2 * α k * L ^ 2 / μℓ + 3 * α k ^ 2 * L ^ 2 with hK
  set R := 2 * α k * b k ^ 2 / μℓ + α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b k ^ 2) with hR
  have s2 : P[fun ω => ‖(x k ω - xstar) - α k • hf k ω‖ ^ 2|Fk' x y k] ≤ᵐ[P]
      fun ω => ((1 - α k * μℓ) * ‖x k ω - xstar‖ ^ 2 + K * ‖y (k+1) ω - ystar (x k ω)‖ ^ 2) + R := by
    filter_upwards [c1, c2, h3.B_bounded k] with ω a1 a2 a3
    rw [a1]
    have hxk := run_mem hrun k ω
    have b1 := lemma_part1 (ystar := ystar) h1 h2 (x k ω) hxk (y (k+1) ω)
    rw [norm_sub_rev (ystar _), ← hLdef] at b1
    have w := hweak xstar hxstar (x k ω) hxk
    have o := hoptimal _ hxk
    rw [← neg_sub (x k ω) xstar, inner_neg_right, norm_neg, real_inner_comm] at w
    set u := x k ω - xstar
    set δ := ‖y (k+1) ω - ystar (x k ω)‖
    set D := gradEll f g ystar (x k ω)
    set s := surr f g (x k ω) (y (k+1) ω)
    have e : inner ℝ u (s + B k ω) = inner ℝ u D + inner ℝ u (s - D) + inner ℝ u (B k ω) := by
      rw [← inner_add_right, ← inner_add_right]; congr 1; abel
    have g1 : -(‖u‖ * (L * δ)) ≤ inner ℝ u (s - D) := by
      have h := (abs_le.1 (abs_real_inner_le_norm u (s - D))).1
      have := mul_le_mul_of_nonneg_left b1 (norm_nonneg u)
      linarith
    have g2 : -(‖u‖ * b k) ≤ inner ℝ u (B k ω) := by
      have h := (abs_le.1 (abs_real_inner_le_norm u (B k ω))).1
      have := mul_le_mul_of_nonneg_left a3 (norm_nonneg u)
      linarith
    have g3 : 2 * (‖u‖ * (L * δ)) ≤ μℓ / 2 * ‖u‖ ^ 2 + 2 * L ^ 2 * δ ^ 2 / μℓ := by
      have h : μℓ / 2 * ‖u‖ ^ 2 + 2 * L ^ 2 * δ ^ 2 / μℓ - 2 * (‖u‖ * (L * δ)) =
          (μℓ * ‖u‖ - 2 * (L * δ)) ^ 2 / (2 * μℓ) := by field_simp; ring
      have : 0 ≤ (μℓ * ‖u‖ - 2 * (L * δ)) ^ 2 / (2 * μℓ) := by positivity
      linarith
    have g4 : 2 * (‖u‖ * b k) ≤ μℓ / 2 * ‖u‖ ^ 2 + 2 * b k ^ 2 / μℓ := by
      have h : μℓ / 2 * ‖u‖ ^ 2 + 2 * b k ^ 2 / μℓ - 2 * (‖u‖ * b k) =
          (μℓ * ‖u‖ - 2 * b k) ^ 2 / (2 * μℓ) := by field_simp; ring
      have : 0 ≤ (μℓ * ‖u‖ - 2 * b k) ^ 2 / (2 * μℓ) := by positivity
      linarith
    have g5 : μℓ * ‖u‖ ^ 2 - 2 * L ^ 2 * δ ^ 2 / μℓ - 2 * b k ^ 2 / μℓ ≤ 2 * inner ℝ u (s + B k ω) := by
      rw [e]; linarith
    have g6 := mul_le_mul_of_nonneg_left g5 hα.le
    have g7 := mul_le_mul_of_nonneg_left a2 (sq_nonneg (α k))
    have e2 : K * δ ^ 2 = α k * (2 * L ^ 2 * δ ^ 2 / μℓ) + α k ^ 2 * (3 * L ^ 2 * δ ^ 2) := by
      rw [hK]; ring
    have e3 : R = α k * (2 * b k ^ 2 / μℓ) + α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b k ^ 2) := by
      rw [hR]; ring
    rw [e2, e3]
    nlinarith
  have hI := integral_mono_ae integrable_condExp
    (((iu.const_mul (1 - α k * μℓ)).add (ie.const_mul K)).add (integrable_const R)) s2
  rw [integral_condExp hm] at hI
  exact s1.trans (hI.trans (le_of_eq (int_two iu ie _ _ _)))

lemma sum_step (α : ℕ → ℝ) (μ : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1 + 1), α j * G2 α μ (j + 1) (k + 1) * w j =
      (1 - α (k+1) * μ) * (∑ j ∈ Finset.range (k + 1), α j * G2 α μ (j + 1) k * w j) +
        α (k+1) * w (k+1) := by
  rw [Finset.sum_range_succ, G2_self, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [G2_succ α μ (by have := Finset.mem_range.1 hj; omega)]; ring
  · ring

set_option maxHeartbeats 1000000 in
theorem lem4 {μℓ cb : ℝ} {xstar : E1 d1} (hconvex : Convex ℝ X)
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X))
    (hμℓ : 0 < μℓ)
    (hweak : WeaklyConvexWith X (ell f ystar) (gradEll f g ystar) μℓ)
    (hxstar : xstar ∈ X) (hoptimal : ∀ z ∈ X, ell f ystar xstar ≤ ell f ystar z)
    (hcb : 0 ≤ cb)
    (hαpos : ∀ k, 0 < α k)
    (hαmono : Antitone α)
    (hαratio_half : ∀ k, 1 ≤ k → α (k - 1) ≤ (1 + α k * μℓ / 2) * α k)
    (hαmax : ∀ k, α k ≤ 1 / μℓ)
    (hcbias : ∀ k, b k ^ 2 ≤ cb * α (k + 1)) (k : ℕ) :
      Dx P x xstar (k + 1) ≤
        G2 α μℓ 0 k * Dx P x xstar 0 +
          (4 * cb / μℓ ^ 2 +
            (2 * sigTilde2 σf X f g ystar + 6 * b 0 ^ 2) / μℓ) * α k +
          (2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 / μℓ +
            3 * α 0 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2) *
            (∑ j ∈ Finset.range (k + 1),
              α j * G2 α μℓ (j + 1) k * Dy P ystar x y (j + 1)) := by
  set L := Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy with hLdef
  set K := 2 * L ^ 2 / μℓ + 3 * α 0 * L ^ 2 with hK
  set C := 2 * cb / μℓ + sigTilde2 σf X f g ystar + 3 * b 0 ^ 2 with hC
  have hC0 : 0 ≤ C := by
    have := sSup_nonneg' (σf := σf) (X := X) (f := f) (g := g) (ystar := ystar); positivity
  have eC : 4 * cb / μℓ ^ 2 + (2 * sigTilde2 σf X f g ystar + 6 * b 0 ^ 2) / μℓ = 2 / μℓ * C := by
    rw [hC]; field_simp; ring
  rw [eC]
  have ha1 : ∀ k, α k * μℓ ≤ 1 := fun k => (le_div_iff₀ hμℓ).1 (hαmax k)
  have step : ∀ k, Dx P x xstar (k + 1) ≤ (1 - α k * μℓ) * Dx P x xstar k +
      K * (α k * Dy P ystar x y (k + 1)) + α k ^ 2 * C := by
    intro k
    have h := x_step_int hconvex h1 h2 hinner hrun h3 hbounded hμℓ hweak hxstar hoptimal k (hαpos k)
    rw [← hLdef] at h
    have hD := Dy_nonneg (P := P) (ystar := ystar) (x := x) (y := y) (k+1)
    have ha := hαpos k
    have t1 : (2 * α k * L ^ 2 / μℓ + 3 * α k ^ 2 * L ^ 2) * Dy P ystar x y (k + 1) ≤
        K * (α k * Dy P ystar x y (k + 1)) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hD
      have : α k * α k * L ^ 2 ≤ α 0 * α k * L ^ 2 := by
        have := hαmono (Nat.zero_le k); gcongr
      have e : K * α k = 2 * α k * L ^ 2 / μℓ + 3 * (α 0 * α k * L ^ 2) := by rw [hK]; ring
      rw [e]; nlinarith
    have t2 : 2 * α k * b k ^ 2 / μℓ + α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b k ^ 2) ≤ α k ^ 2 * C := by
      have hbn : b k ^ 2 ≤ b 0 ^ 2 := pow_le_pow_left₀ (b_nonneg h3 k) (h3.b_antitone (Nat.zero_le k)) 2
      have hbk : b k ^ 2 ≤ cb * α k :=
        (hcbias k).trans (mul_le_mul_of_nonneg_left (hαmono (Nat.le_succ k)) hcb)
      have s1 : 2 * α k * b k ^ 2 / μℓ ≤ 2 * α k * (cb * α k) / μℓ := by gcongr
      have s2 : α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b k ^ 2) ≤
        α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b 0 ^ 2) := by gcongr
      have e : α k ^ 2 * C = 2 * α k * (cb * α k) / μℓ +
          α k ^ 2 * (sigTilde2 σf X f g ystar + 3 * b 0 ^ 2) := by rw [hC]; ring
      linarith
    linarith
  induction k with
  | zero =>
    have h := step 0
    have e : G2 α μℓ 0 0 = 1 - α 0 * μℓ := by simp [G2]
    rw [Finset.sum_range_one, G2_self, e, mul_one]
    have ha := hαpos 0
    have : α 0 ^ 2 * C ≤ 2 / μℓ * C * α 0 := by
      have : α 0 ≤ 2 / μℓ := (hαmax 0).trans (by gcongr; norm_num)
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hC0 ha.le)
      linarith
    linarith
  | succ n ih =>
    have h := step (n+1)
    rw [sum_step α μℓ (fun j => Dy P ystar x y (j + 1)), G2_succ α μℓ (Nat.zero_le _)]
    have ha := hαpos (n+1)
    have hr : α n ≤ (1 + α (n+1) * μℓ / 2) * α (n+1) := hαratio_half (n+1) (by omega)
    set a := α (n+1) * μℓ with hadef
    have ha' : 0 < a := by positivity
    have h1a : 0 ≤ 1 - a := by linarith [ha1 (n+1)]
    have r1 := mul_le_mul_of_nonneg_left ih h1a
    have r2 : (1 - a) * (2 / μℓ * C * α n) + α (n+1) ^ 2 * C ≤ 2 / μℓ * C * α (n+1) := by
      have s1 : (1 - a) * (2 / μℓ * C * α n) ≤ (1 - a) * (2 / μℓ * C * ((1 + a / 2) * α (n+1))) := by
        gcongr
      have s2 : 2 / μℓ * C * α (n+1) - ((1 - a) * (2 / μℓ * C * ((1 + a / 2) * α (n+1))) + α (n+1) ^ 2 * C)
          = C * α (n+1) / μℓ * a ^ 2 := by
        rw [hadef]; field_simp; ring
      have s3 : 0 ≤ C * α (n+1) / μℓ * a ^ 2 := by positivity
      linarith
    refine h.trans ?_
    linarith

/-! ### Weighted sums -/

lemma sum_G1 {μg μℓ : ℝ} (hμℓ : 0 < μℓ) (hαpos : ∀ k, 0 < α k)
    (ha1 : ∀ k, β k * μg ≤ 1)
    (hscale : ∀ k, 8 * μℓ * α k ≤ μg * β k) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * G1 β μg 0 j ≤
      (G2 α μℓ 0 k - G1 β μg 0 k) / μℓ := by
  have hG : ∀ k, 0 ≤ G1 β μg 0 k := fun k => Finset.prod_nonneg fun i _ => by linarith [ha1 i]
  have ha8 : ∀ k, α k * μℓ ≤ 1 := fun k => by
    have := mul_pos (hαpos k) hμℓ; linarith [hscale k, ha1 k]
  induction k with
  | zero =>
    have e : G2 α μℓ 0 0 = 1 - α 0 * μℓ := by simp [G2]
    have e' : G1 β μg 0 0 = 1 - β 0 * μg / 4 := by simp [G1]
    rw [Finset.sum_range_one, G2_self, e, e', le_div_iff₀ hμℓ]
    have := mul_pos (hαpos 0) hμℓ
    have h2 := hscale 0
    have h3 := ha1 0
    nlinarith
  | succ n ih =>
    rw [sum_step α μℓ (fun j => G1 β μg 0 j), G2_succ α μℓ (Nat.zero_le _), le_div_iff₀ hμℓ]
    rw [le_div_iff₀ hμℓ] at ih
    have h1a : 0 ≤ 1 - α (n+1) * μℓ := by linarith [ha8 (n+1)]
    have r1 := mul_le_mul_of_nonneg_left ih h1a
    have r2 : (1 + α (n+1) * μℓ) * G1 β μg 0 (n+1) ≤ (1 - α (n+1) * μℓ) * G1 β μg 0 n := by
      rw [G1_succ, ← mul_assoc, mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hG n)
      have := mul_pos (hαpos (n+1)) hμℓ
      have h2 := hscale (n+1)
      nlinarith
    nlinarith

lemma sum_beta {μℓ c1 : ℝ} (hμℓ : 0 < μℓ) (hc1 : 0 < c1) (hαpos : ∀ k, 0 < α k)
    (hβα : ∀ k, β k ≤ c1 * (α k) ^ ((2 : ℝ) / 3))
    (hαratio_half : ∀ k, 1 ≤ k → α (k - 1) ≤ (1 + α k * μℓ / 2) * α k)
    (hαmax : ∀ k, α k ≤ 1 / μℓ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * β j ≤
      2 * c1 / μℓ * (α k) ^ ((2 : ℝ) / 3) := by
  have ha1 : ∀ k, α k * μℓ ≤ 1 := fun k => (le_div_iff₀ hμℓ).1 (hαmax k)
  induction k with
  | zero =>
    rw [Finset.sum_range_one, G2_self, mul_one]
    have ha := hαpos 0
    have hp : 0 < (α 0) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
    calc α 0 * β 0 ≤ α 0 * (c1 * (α 0) ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left (hβα 0) ha.le
      _ ≤ (2 / μℓ) * (c1 * (α 0) ^ ((2 : ℝ) / 3)) := by
          refine mul_le_mul_of_nonneg_right ((hαmax 0).trans (by gcongr; norm_num)) (by positivity)
      _ = _ := by ring
  | succ n ih =>
    rw [sum_step α μℓ (fun j => β j)]
    have ha := hαpos (n+1)
    have hr : α n ≤ (1 + α (n+1) * μℓ / 2) * α (n+1) := hαratio_half (n+1) (by omega)
    have hb := hβα (n+1)
    have ha1' := ha1 (n+1)
    have hp : 0 < (α (n+1)) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
    have hrp : (α n) ^ ((2 : ℝ) / 3) ≤ (1 + α (n+1) * μℓ / 2) * (α (n+1)) ^ ((2 : ℝ) / 3) := by
      refine (Real.rpow_le_rpow (hαpos n).le hr (by norm_num)).trans ?_
      rw [Real.mul_rpow (by positivity) ha.le]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have h1 : 1 ≤ 1 + α (n+1) * μℓ / 2 := by linarith [mul_pos ha hμℓ]
      have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (2:ℝ)/3 ≤ 1)
      rwa [Real.rpow_one] at this
    set r := (α (n+1)) ^ ((2 : ℝ) / 3)
    set a := α (n+1) * μℓ with hadef
    have ha' : 0 < a := by positivity
    have h1a : 0 ≤ 1 - a := by linarith
    have r1 := mul_le_mul_of_nonneg_left ih h1a
    have r2 : (1 - a) * (2 * c1 / μℓ * (α n) ^ ((2 : ℝ) / 3)) ≤ (1 - a) * (2 * c1 / μℓ * ((1 + a / 2) * r)) := by
      gcongr
    have r3 : α (n+1) * β (n+1) ≤ α (n+1) * (c1 * r) := mul_le_mul_of_nonneg_left hb ha.le
    have s2 : 2 * c1 / μℓ * r - ((1 - a) * (2 * c1 / μℓ * ((1 + a / 2) * r)) + α (n+1) * (c1 * r))
        = c1 * r / μℓ * a ^ 2 := by
      rw [hadef]; field_simp; ring
    have s3 : 0 ≤ c1 * r / μℓ * a ^ 2 := by positivity
    linarith

--ENDD
end Run

end TTSAux

theorem solution {d1 d2 : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Set (E1 d1)) (f g : E1 d1 → E2 d2 → ℝ)
    (ystar : E1 d1 → E2 d2) (proj : E1 d1 → E1 d1)
    (α β : ℕ → ℝ) (x0 : E1 d1) (y0 : E2 d2)
    (x : ℕ → Ω → E1 d1) (y : ℕ → Ω → E2 d2)
    (hg : ℕ → Ω → E2 d2) (hf B : ℕ → Ω → E1 d1)
    (Lfx Lfy Lfybar Cfy Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy σg σf : ℝ)
    (b : ℕ → ℝ) (μℓ c0 c1 cb : ℝ) (xstar : E1 d1)
    (hclosed : IsClosed X) (hconvex : Convex ℝ X)
    (hf1 : ContDiff ℝ 1 (Function.uncurry f))
    (h1 : Asm1 f X Lfx Lfy Lfybar Cfy)
    (h2 : Asm2 g X Lg μg Lgxy Lgyy Lgxybar Lgyybar Cgxy)
    (hinner : IsInnerSol g X ystar)
    (hrun : IsTTSARun P X proj α β x0 y0 x y hg hf)
    (h3 : Asm3 P f g ystar x y hg hf B σg σf b)
    (hbounded : BddAbove ((fun z : E1 d1 => ‖gradEll f g ystar z‖ ^ 2) '' X))
    (hμℓ : 0 < μℓ)
    (hweak : WeaklyConvexWith X (ell f ystar) (gradEll f g ystar) μℓ)
    (hxstar : xstar ∈ X) (hoptimal : ∀ z ∈ X, ell f ystar xstar ≤ ell f ystar z)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hcb : 0 ≤ cb)
    (hαpos : ∀ k, 0 < α k) (hβpos : ∀ k, 0 < β k)
    (hαmono : Antitone α) (hβmono : Antitone β)
    (hαβ : ∀ k, α k ≤ c0 * (β k) ^ ((3 : ℝ) / 2))
    (hβα : ∀ k, β k ≤ c1 * (α k) ^ ((2 : ℝ) / 3))
    (hβratio : ∀ k, 1 ≤ k → β (k - 1) ≤ (1 + β k * μg / 8) * β k)
    (hαratio : ∀ k, 1 ≤ k → α (k - 1) ≤ (1 + 3 * α k * μℓ / 4) * α k)
    (hαratio_half : ∀ k, 1 ≤ k → α (k - 1) ≤ (1 + α k * μℓ / 2) * α k)
    (hαmax : ∀ k, α k ≤ 1 / μℓ)
    (hβmax1 : ∀ k, β k ≤ 1 / μg)
    (hβmax2 : ∀ k, β k ≤ μg / (Lg ^ 2 * (1 + σg ^ 2)))
    (hβmax3 : ∀ k, β k ≤ μg ^ 2 /
      (48 * c0 ^ 2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 *
        (Lyconst Cgxy μg) ^ 2))
    (hscale : ∀ k, 8 * μℓ * α k ≤ μg * β k)
    (hcbias : ∀ k, b k ^ 2 ≤ cb * α (k + 1)) :
    ∀ k : ℕ,
      (Dy P ystar x y (k + 1) ≤
        G1 β μg 0 k * Dy P ystar x y 0 +
          Cy1 μg σg c0 Cgxy σf b X f g ystar * β k) ∧
      (Dx P x xstar (k + 1) ≤
        G2 α μℓ 0 k *
          (Dx P x xstar 0 +
            (2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 / μℓ ^ 2 +
              3 * α 0 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 / μℓ) *
              Dy P ystar x y 0) +
        2 / μℓ *
          (2 * cb / μℓ + sigTilde2 σf X f g ystar + 3 * b 0 ^ 2) * α k +
        2 * c1 / μℓ *
          (2 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2 / μℓ +
            3 * α 0 * (Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy) ^ 2) *
          Cy1 μg σg c0 Cgxy σf b X f g ystar * (α k) ^ ((2 : ℝ) / 3)) :=
  by
  intro k
  have e55 := fun k => TTSAux.eq55 hconvex h1 h2 hinner hrun h3 hbounded hc0 hαpos hβpos hαβ hβratio hβmax1 hβmax2 hβmax3 k
  refine ⟨e55 k, ?_⟩
  have l4 := TTSAux.lem4 hconvex h1 h2 hinner hrun h3 hbounded hμℓ hweak hxstar hoptimal hcb
    hαpos hαmono hαratio_half hαmax hcbias k
  have hμ := h2.μg_pos
  have hL := TTSAux.Lconst_pos h1 h2
  have ha1 : ∀ k, β k * μg ≤ 1 := fun k => (le_div_iff₀ hμ).1 (hβmax1 k)
  have ha2 : ∀ k, α k * μℓ ≤ 1 := fun k => (le_div_iff₀ hμℓ).1 (hαmax k)
  have sg := TTSAux.sum_G1 hμℓ hαpos ha1 hscale k
  have sb := TTSAux.sum_beta hμℓ hc1 hαpos hβα hαratio_half hαmax k
  have hD0 := TTSAux.Dy_nonneg (P := P) (ystar := ystar) (x := x) (y := y) 0
  have hG1 : 0 ≤ G1 β μg 0 k := Finset.prod_nonneg fun i _ => by linarith [ha1 i]
  have hG2 : ∀ m, 0 ≤ G2 α μℓ m k := fun m => Finset.prod_nonneg fun i _ => by linarith [ha2 i]
  have hCy : 0 ≤ Cy1 μg σg c0 Cgxy σf b X f g ystar := by
    have := TTSAux.sSup_nonneg' (σf := σf) (X := X) (f := f) (g := g) (ystar := ystar)
    unfold Cy1; positivity
  set L := Lconst Lfx Lfy Cgxy μg Cfy Lgxy Lgyy
  set D0 := Dy P ystar x y 0
  set Cy := Cy1 μg σg c0 Cgxy σf b X f g ystar
  set K := 2 * L ^ 2 / μℓ + 3 * α 0 * L ^ 2 with hK
  have hK0 : 0 ≤ K := by have := hαpos 0; positivity
  set r := (α k) ^ ((2 : ℝ) / 3)
  have hsum : ∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * Dy P ystar x y (j + 1) ≤
      G2 α μℓ 0 k / μℓ * D0 + Cy * (2 * c1 / μℓ * r) := by
    have h : ∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * Dy P ystar x y (j + 1) ≤
        (∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * G1 β μg 0 j) * D0 +
        Cy * ∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * β j := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (e55 j) (mul_nonneg (hαpos j).le (hG2 (j+1)))
      refine this.trans (le_of_eq ?_); ring
    have t1 : (∑ j ∈ Finset.range (k + 1), α j * G2 α μℓ (j + 1) k * G1 β μg 0 j) * D0 ≤
        G2 α μℓ 0 k / μℓ * D0 := by
      refine mul_le_mul_of_nonneg_right (sg.trans ?_) hD0
      gcongr; linarith
    have t2 := mul_le_mul_of_nonneg_left sb hCy
    linarith
  have hfin := mul_le_mul_of_nonneg_left hsum hK0
  have hfin2 := l4.trans (add_le_add_right hfin _)
  refine hfin2.trans (le_of_eq ?_)
  rw [hK]; field_simp; ring
