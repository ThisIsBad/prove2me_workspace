import Mathlib
import Definitions.Def_Arxiv2509_26304_Basic

open Filter Topology MeasureTheory


namespace Fc63
open Set

theorem ode_energy_ineq (k m v w : ℝ) (hk : 0 < k) :
    0 ≤ 2 * m * v * w + (|m| / k) * (w * w + k ^ 2 * (v * v)) := by
  have hk' : 0 < k := hk
  have key : 0 ≤ k * (2 * m * v * w) + |m| * (w * w + k ^ 2 * (v * v)) := by
    rcases le_or_gt 0 m with hm | hm
    · rw [abs_of_nonneg hm]
      nlinarith [mul_nonneg hm (sq_nonneg (w + k * v))]
    · rw [abs_of_neg hm]
      nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hm)) (sq_nonneg (w - k * v))]
  have : 2 * m * v * w + (|m| / k) * (w * w + k ^ 2 * (v * v))
      = (k * (2 * m * v * w) + |m| * (w * w + k ^ 2 * (v * v))) / k := by
    field_simp
  rw [this]
  exact div_nonneg key hk.le

/-- Energy method: a solution of `v'' + (k² - m/r²) v = 0` on `(a, ∞)` that tends to `0`
vanishes identically. -/
theorem ode_decay_zero {k m a : ℝ} (hk : 0 < k) (ha : 0 < a) {v w : ℝ → ℝ}
    (hv : ∀ r, a < r → HasDerivAt v (w r) r)
    (hw : ∀ r, a < r → HasDerivAt w (-(k ^ 2 - m / r ^ 2) * v r) r)
    (hlim : Tendsto v atTop (𝓝 0)) : ∀ r, a < r → v r = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, hr0, hvr0⟩ := hcon
  set E : ℝ → ℝ := fun r => w r * w r + k ^ 2 * (v r * v r) with hE
  set φ : ℝ → ℝ := fun r => -(|m| / k) * r⁻¹ with hφ
  have hpos : ∀ r, a < r → 0 < r := fun r hr => ha.trans hr
  have hderivF : ∀ r, a < r → HasDerivAt (fun r => E r * Real.exp (φ r))
      (((-(k ^ 2 - m / r ^ 2) * v r) * w r + w r * (-(k ^ 2 - m / r ^ 2) * v r)
        + k ^ 2 * (w r * v r + v r * w r)) * Real.exp (φ r)
        + E r * (Real.exp (φ r) * (-(|m| / k) * (-(r ^ 2)⁻¹)))) r := by
    intro r hr
    have h1 : HasDerivAt E ((-(k ^ 2 - m / r ^ 2) * v r) * w r + w r * (-(k ^ 2 - m / r ^ 2) * v r)
        + k ^ 2 * (w r * v r + v r * w r)) r :=
      ((hw r hr).mul (hw r hr)).add (((hv r hr).mul (hv r hr)).const_mul (k ^ 2))
    have h2 : HasDerivAt φ (-(|m| / k) * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_inv (hpos r hr).ne').const_mul _
    exact h1.mul h2.exp
  have hmono : MonotoneOn (fun r => E r * Real.exp (φ r)) (Ioi a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a)
      (f' := fun r => ((-(k ^ 2 - m / r ^ 2) * v r) * w r + w r * (-(k ^ 2 - m / r ^ 2) * v r)
        + k ^ 2 * (w r * v r + v r * w r)) * Real.exp (φ r)
        + E r * (Real.exp (φ r) * (-(|m| / k) * (-(r ^ 2)⁻¹)))) ?_ ?_ ?_
    · intro r hr
      exact (hderivF r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      exact (hderivF r hr).hasDerivWithinAt
    · intro r hr
      rw [interior_Ioi] at hr
      have hrpos := hpos r hr
      have hexp := Real.exp_pos (φ r)
      have key := ode_energy_ineq k m (v r) (w r) hk
      have : (((-(k ^ 2 - m / r ^ 2) * v r) * w r + w r * (-(k ^ 2 - m / r ^ 2) * v r)
        + k ^ 2 * (w r * v r + v r * w r)) * Real.exp (φ r)
        + E r * (Real.exp (φ r) * (-(|m| / k) * (-(r ^ 2)⁻¹))))
          = Real.exp (φ r) * (r ^ 2)⁻¹ *
            (2 * m * v r * w r + (|m| / k) * (w r * w r + k ^ 2 * (v r * v r))) := by
        simp only [hE]
        field_simp
        ring
      rw [this]
      positivity
  -- lower bound on the energy
  set δ := E r0 * Real.exp (φ r0) with hδ
  have hE0 : 0 < E r0 := by
    have : 0 < v r0 * v r0 := mul_self_pos.mpr hvr0
    simp only [hE]; nlinarith [mul_self_nonneg (w r0), sq_nonneg k, pow_pos hk 2]
  have hδpos : 0 < δ := mul_pos hE0 (Real.exp_pos _)
  have hlow : ∀ r, r0 ≤ r → δ ≤ E r := by
    intro r hr
    have h1 : δ ≤ E r * Real.exp (φ r) := hmono hr0 (lt_of_lt_of_le hr0 hr) hr
    have hφ : φ r ≤ 0 := by
      simp only [hφ]
      have : 0 ≤ |m| / k := div_nonneg (abs_nonneg _) hk.le
      have : 0 ≤ r⁻¹ := inv_nonneg.mpr (hpos r (lt_of_lt_of_le hr0 hr)).le
      nlinarith
    have h2 : Real.exp (φ r) ≤ 1 := Real.exp_le_one_iff.mpr hφ
    have h3 : 0 ≤ E r := by simp only [hE]; nlinarith [mul_self_nonneg (w r), mul_self_nonneg (v r)]
    nlinarith
  -- v small eventually
  have hlim2 : Tendsto (fun r => k ^ 2 * (v r * v r)) atTop (𝓝 0) := by
    have := (hlim.mul hlim).const_mul (k ^ 2)
    simpa using this
  have ev1 : ∀ᶠ r in atTop, k ^ 2 * (v r * v r) < δ / 2 :=
    hlim2.eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ r in atTop, |v r| < 1 := by
    have := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with r hr
    simpa [Real.dist_eq] using hr
  obtain ⟨r1, hr1⟩ := (ev1.and (ev2.and (eventually_ge_atTop r0))).exists_forall_of_atTop
  set T : ℝ := 1 + 8 / δ with hT
  have hTpos : 1 ≤ T := by
    have : 0 ≤ 8 / δ := div_nonneg (by norm_num) hδpos.le
    linarith
  have hr1a : a < r1 := lt_of_lt_of_le hr0 (hr1 r1 le_rfl).2.2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v w (show r1 < r1 + T by linarith)
    (by
      intro x hx
      exact (hv x (lt_of_lt_of_le hr1a hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hv x (lt_trans hr1a hx.1))
  have hξ1 : r1 ≤ ξ := hξ.1.le
  have hwξ : δ / 2 < w ξ * w ξ := by
    have := hlow ξ (le_trans (hr1 r1 le_rfl).2.2 hξ1)
    have := (hr1 ξ hξ1).1
    simp only [hE] at *
    linarith
  have hA := (hr1 (r1 + T) (by linarith)).2.1
  have hB := (hr1 r1 le_rfl).2.1
  rw [show r1 + T - r1 = T by ring] at hslope
  have hdiff : v (r1 + T) - v r1 = w ξ * T := by
    rw [hslope]; field_simp
  have hsq : (v (r1 + T) - v r1) ^ 2 < 4 := by
    have h1 : |v (r1 + T) - v r1| < 2 := by
      calc |v (r1 + T) - v r1| ≤ |v (r1 + T)| + |v r1| := abs_sub _ _
        _ < 2 := by linarith
    have h2 : 0 ≤ |v (r1 + T) - v r1| := abs_nonneg _
    have : (v (r1 + T) - v r1) ^ 2 = |v (r1 + T) - v r1| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith
  rw [hdiff] at hsq
  have hT2 : T ≤ T * T := by nlinarith
  have : (w ξ * T) ^ 2 = (w ξ * w ξ) * (T * T) := by ring
  rw [this] at hsq
  have h8 : δ / 2 * T = δ / 2 + 4 := by
    rw [hT]; field_simp; ring
  have : δ / 2 * T ≤ (w ξ * w ξ) * (T * T) := by
    calc δ / 2 * T ≤ δ / 2 * (T * T) := by
          exact mul_le_mul_of_nonneg_left hT2 (by linarith)
      _ ≤ (w ξ * w ξ) * (T * T) := by
          exact mul_le_mul_of_nonneg_right hwξ.le (by nlinarith)
  linarith

end Fc63


namespace Fc63
open Set

theorem hasDerivAt_integral_param {F F' : ℝ → ℝ → ℂ} {R r0 a b : ℝ} (hr0 : R < r0)
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ioi R ×ˢ univ))
    (hF' : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Ioi R ×ˢ univ))
    (hd : ∀ x, R < x → ∀ t, HasDerivAt (fun x => F x t) (F' x t) x) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' r0 t) r0 := by
  set ε := (r0 - R) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hsub : Metric.closedBall r0 ε ⊆ Ioi R := by
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    simp only [mem_Ioi]
    have := (abs_le.mp hx).1
    rw [hε] at this; linarith
  have hK : IsCompact (Metric.closedBall r0 ε ×ˢ uIcc a b) :=
    (isCompact_closedBall r0 ε).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF'.mono (prod_mono hsub (subset_univ _)))
  have hcont : ∀ x, R < x → Continuous (fun t => F x t) := by
    intro x hx
    exact hF.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, trivial⟩)
  have hcont' : ∀ x, R < x → Continuous (fun t => F' x t) := by
    intro x hx
    exact hF'.comp_continuous (continuous_const.prodMk continuous_id) (fun t => ⟨hx, trivial⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball r0 ε) (bound := fun _ => C) (Metric.ball_mem_nhds r0 hεpos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds hr0] with x hx
    exact (hcont x hx).aestronglyMeasurable
  · exact (hcont r0 hr0).intervalIntegrable _ _
  · exact (hcont' r0 hr0).aestronglyMeasurable
  · refine ae_of_all _ (fun t ht x hx => ?_)
    exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · refine ae_of_all _ (fun t ht x hx => ?_)
    exact hd x (hsub (Metric.ball_subset_closedBall hx)) t

theorem fourier_inversion_zero {G : ℝ → ℂ} (hG : Continuous G) (hper : G (-Real.pi) = G Real.pi)
    (h : ∀ n : ℤ, ∫ x in (-Real.pi)..Real.pi, G x * Complex.exp (-(Complex.I * n * x)) = 0) :
    ∀ x ∈ Ioc (-Real.pi) Real.pi, G x = 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hb : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hf : G (-Real.pi) = G (-Real.pi + 2 * Real.pi) := by rw [hb]; exact hper
  let f : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) G,
      AddCircle.liftIoc_continuous hf hG.continuousOn⟩
  have hcoef : ∀ n : ℤ, fourierCoeff f n = 0 := by
    intro n
    have : fourierCoeff f n = fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) G) n := rfl
    rw [this, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
    simp only [fourier_coe_apply, smul_eq_mul]
    rw [hb]
    have e1 : (∫ x in (-Real.pi)..Real.pi,
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(Real.pi - -Real.pi)) * G x)
        = ∫ x in (-Real.pi)..Real.pi, G x * Complex.exp (-(Complex.I * n * x)) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      rw [mul_comm]
      congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [e1, h n, smul_zero]
  have hc0 : fourierCoeff (⇑f) = 0 := funext hcoef
  intro x hx
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := f)
    (by rw [hc0]; exact summable_zero) (x : AddCircle (2 * Real.pi))
  rw [hc0] at hsum
  simp only [Pi.zero_apply, zero_smul] at hsum
  have h0 : f x = 0 := (hasSum_zero.unique hsum).symm
  have : f x = G x := AddCircle.liftIoc_coe_apply (by rw [hb]; exact hx)
  rw [← this, h0]

/-- Complex version of the energy lemma. -/
theorem ode_decay_zero_complex {k m a : ℝ} (hk : 0 < k) (ha : 0 < a) {v w : ℝ → ℂ}
    (hv : ∀ r, a < r → HasDerivAt v (w r) r)
    (hw : ∀ r, a < r → HasDerivAt w (((-(k ^ 2 - m / r ^ 2) : ℝ) : ℂ) * v r) r)
    (hlim : Tendsto v atTop (𝓝 0))
    (ode_decay_zero : ∀ {v w : ℝ → ℝ}, (∀ r, a < r → HasDerivAt v (w r) r) →
      (∀ r, a < r → HasDerivAt w (-(k ^ 2 - m / r ^ 2) * v r) r) →
      Tendsto v atTop (𝓝 0) → ∀ r, a < r → v r = 0) :
    ∀ r, a < r → v r = 0 := by
  have hre := ode_decay_zero (v := fun r => (v r).re) (w := fun r => (w r).re)
    (fun r hr => by
      have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr))
      simp only [Function.comp_def, Complex.reCLM_apply] at this
      exact this)
    (fun r hr => by
      have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hw r hr))
      simp only [Function.comp_def, Complex.reCLM_apply, Complex.re_ofReal_mul] at this
      exact this)
    (by
      have := (Complex.continuous_re.tendsto 0).comp hlim
      simp only [Function.comp_def, Complex.zero_re] at this
      exact this)
  have him := ode_decay_zero (v := fun r => (v r).im) (w := fun r => (w r).im)
    (fun r hr => by
      have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hv r hr))
      simp only [Function.comp_def, Complex.imCLM_apply] at this
      exact this)
    (fun r hr => by
      have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hw r hr))
      simp only [Function.comp_def, Complex.imCLM_apply, Complex.im_ofReal_mul] at this
      exact this)
    (by
      have := (Complex.continuous_im.tendsto 0).comp hlim
      simp only [Function.comp_def, Complex.zero_im] at this
      exact this)
  intro r hr
  exact Complex.ext (hre r hr) (him r hr)

end Fc63


namespace Fc63
open Set
open Arxiv2509_26304

noncomputable section

def Pc (c : ℝ × ℝ) (r θ : ℝ) : ℝ × ℝ := (c.1 + r * Real.cos θ, c.2 + r * Real.sin θ)
def eθ (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
def tθ (r θ : ℝ) : ℝ × ℝ := (-(r * Real.sin θ), r * Real.cos θ)
def nθ (r θ : ℝ) : ℝ × ℝ := (-(r * Real.cos θ), -(r * Real.sin θ))

def gF (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (r θ : ℝ) : ℂ := u (Pc c r θ)
def grF (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (r θ : ℝ) : ℂ := fderiv ℝ u (Pc c r θ) (eθ θ)
def grrF (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ u) (Pc c r θ) (eθ θ) (eθ θ)
def gtF (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (r θ : ℝ) : ℂ := fderiv ℝ u (Pc c r θ) (tθ r θ)
def gttF (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (r θ : ℝ) : ℂ :=
  fderiv ℝ (fderiv ℝ u) (Pc c r θ) (tθ r θ) (tθ r θ) + fderiv ℝ u (Pc c r θ) (nθ r θ)

def ex (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(Complex.I * n * θ))

theorem isOpen_exteriorDisc (c : ℝ × ℝ) (R : ℝ) : IsOpen (exteriorDisc c R) := by
  unfold exteriorDisc
  exact isOpen_lt continuous_const (by fun_prop)

theorem Pc_mem {c : ℝ × ℝ} {R r : ℝ} (hR : 0 < R) (hr : R < r) (θ : ℝ) :
    Pc c r θ ∈ exteriorDisc c R := by
  unfold exteriorDisc Pc
  simp only [mem_setOf_eq, add_sub_cancel_left]
  have := Real.sin_sq_add_cos_sq θ
  have h2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * this
  rw [h2]
  nlinarith

theorem lin1 (L : ℝ × ℝ →L[ℝ] ℂ) (a b : ℝ) :
    L (a, b) = (a : ℂ) * L (1, 0) + (b : ℂ) * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem lin2 (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ) (a b c d : ℝ) :
    B (a, b) (c, d) = (a:ℂ) * c * B (1,0) (1,0) + (a:ℂ) * d * B (1,0) (0,1)
      + (b:ℂ) * c * B (0,1) (1,0) + (b:ℂ) * d * B (0,1) (0,1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, lin1 (B (1,0)) c d,
    lin1 (B (0,1)) c d, Complex.real_smul, Complex.real_smul]
  ring

theorem hasDerivAt_Pc_r (c : ℝ × ℝ) (r θ : ℝ) : HasDerivAt (fun s => Pc c s θ) (eθ θ) r := by
  unfold Pc eθ
  have h1 : HasDerivAt (fun s => c.1 + s * Real.cos θ) (Real.cos θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).const_add c.1
  have h2 : HasDerivAt (fun s => c.2 + s * Real.sin θ) (Real.sin θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.sin θ)).const_add c.2
  exact h1.prodMk h2

theorem hasDerivAt_Pc_t (c : ℝ × ℝ) (r θ : ℝ) : HasDerivAt (fun t => Pc c r t) (tθ r θ) θ := by
  unfold Pc tθ
  have h1 : HasDerivAt (fun t => c.1 + r * Real.cos t) (-(r * Real.sin θ)) θ := by
    simpa using ((Real.hasDerivAt_cos θ).const_mul r).const_add c.1
  have h2 : HasDerivAt (fun t => c.2 + r * Real.sin t) (r * Real.cos θ) θ := by
    simpa using ((Real.hasDerivAt_sin θ).const_mul r).const_add c.2
  exact h1.prodMk h2

theorem hasDerivAt_tθ (r θ : ℝ) : HasDerivAt (fun t => tθ r t) (nθ r θ) θ := by
  unfold tθ nθ
  have h1 : HasDerivAt (fun t => -(r * Real.sin t)) (-(r * Real.cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).neg
  have h2 : HasDerivAt (fun t => r * Real.cos t) (-(r * Real.sin θ)) θ := by
    simpa using (Real.hasDerivAt_cos θ).const_mul r
  exact h1.prodMk h2

theorem hasDerivAt_ex (n : ℤ) (θ : ℝ) : HasDerivAt (ex n) (-(Complex.I * n) * ex n θ) θ := by
  have h0 : HasDerivAt (fun y : ℝ => -(Complex.I * n) * ((id y : ℝ) : ℂ))
      (-(Complex.I * n) * ((1 : ℝ) : ℂ)) θ :=
    ((hasDerivAt_id θ).ofReal_comp).const_mul (-(Complex.I * n))
  have h1 : HasDerivAt (fun θ : ℝ => -(Complex.I * n * (θ:ℂ))) (-(Complex.I * n)) θ := by
    convert h0 using 1
    · funext y; simp only [id]; ring
    · simp
  have := h1.cexp
  unfold ex
  convert this using 1
  ring

theorem continuous_ex (n : ℤ) : Continuous (ex n) := by
  unfold ex; fun_prop

theorem cont_slice {F : ℝ → ℝ → ℂ} {R r : ℝ}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ioi R ×ˢ univ)) (hr : R < r) :
    Continuous (fun θ => F r θ) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, trivial⟩)

section
variable {k R : ℝ} {c : ℝ × ℝ} {u : ℝ × ℝ → ℂ}

theorem hasFDerivAt_u (hu : IsHelmholtzOn k (exteriorDisc c R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc c R) : HasFDerivAt u (fderiv ℝ u p) p := by
  have h := hu.1.contDiffAt ((isOpen_exteriorDisc c R).mem_nhds hp)
  exact (h.differentiableAt (by norm_num)).hasFDerivAt

theorem hasFDerivAt_Du (hu : IsHelmholtzOn k (exteriorDisc c R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc c R) :
    HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p := by
  have h := hu.1.contDiffAt ((isOpen_exteriorDisc c R).mem_nhds hp)
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) p := h.fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasFDerivAt

theorem contOn_u (hu : IsHelmholtzOn k (exteriorDisc c R) u) :
    ContinuousOn u (exteriorDisc c R) := hu.1.continuousOn

theorem contOn_Du (hu : IsHelmholtzOn k (exteriorDisc c R) u) :
    ContinuousOn (fderiv ℝ u) (exteriorDisc c R) :=
  hu.1.continuousOn_fderiv_of_isOpen (isOpen_exteriorDisc c R) (by norm_num)

theorem contOn_D2u (hu : IsHelmholtzOn k (exteriorDisc c R) u) :
    ContinuousOn (fderiv ℝ (fderiv ℝ u)) (exteriorDisc c R) :=
  (hu.1.fderiv_of_isOpen (isOpen_exteriorDisc c R) (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    (isOpen_exteriorDisc c R) le_rfl

theorem partialX_eq (hu : IsHelmholtzOn k (exteriorDisc c R) u) {q : ℝ × ℝ}
    (hq : q ∈ exteriorDisc c R) : partialX u q = fderiv ℝ u q (1, 0) := by
  unfold partialX
  have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have h2 := (hasFDerivAt_u hu hq).comp_hasDerivAt q.1 h1
  exact h2.deriv

theorem partialY_eq (hu : IsHelmholtzOn k (exteriorDisc c R) u) {q : ℝ × ℝ}
    (hq : q ∈ exteriorDisc c R) : partialY u q = fderiv ℝ u q (0, 1) := by
  unfold partialY
  have h1 : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h2 := (hasFDerivAt_u hu hq).comp_hasDerivAt q.2 h1
  exact h2.deriv

theorem laplacian2_eq (hu : IsHelmholtzOn k (exteriorDisc c R) u) {p : ℝ × ℝ}
    (hp : p ∈ exteriorDisc c R) :
    laplacian2 u p = fderiv ℝ (fderiv ℝ u) p (1, 0) (1, 0)
      + fderiv ℝ (fderiv ℝ u) p (0, 1) (0, 1) := by
  obtain ⟨x0, y0⟩ := p
  have hU := (isOpen_exteriorDisc c R).mem_nhds hp
  have hx : deriv (fun x => partialX u (x, y0)) x0
      = fderiv ℝ (fderiv ℝ u) (x0, y0) (1, 0) (1, 0) := by
    have hc : ContinuousAt (fun x : ℝ => (x, y0)) x0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hmem : (fun x : ℝ => (x, y0)) ⁻¹' (exteriorDisc c R) ∈ 𝓝 x0 :=
      hc.preimage_mem_nhds hU
    have hev : (fun x => partialX u (x, y0)) =ᶠ[𝓝 x0] (fun x => fderiv ℝ u (x, y0) (1, 0)) := by
      filter_upwards [hmem] with x hx
      exact partialX_eq hu hx
    have h1 : HasDerivAt (fun x : ℝ => (x, y0)) ((1 : ℝ), (0 : ℝ)) x0 :=
      (hasDerivAt_id x0).prodMk (hasDerivAt_const x0 y0)
    have h2 : HasDerivAt (fun x : ℝ => fderiv ℝ u (x, y0)) (fderiv ℝ (fderiv ℝ u) (x0, y0) (1, 0)) x0 :=
      (hasFDerivAt_Du hu hp).comp_hasDerivAt x0 h1
    have h3 : HasDerivAt (fun x : ℝ => fderiv ℝ u (x, y0) (1, 0))
        (fderiv ℝ (fderiv ℝ u) (x0, y0) (1, 0) (1, 0) + fderiv ℝ u (x0, y0) 0) x0 :=
      h2.clm_apply (hasDerivAt_const x0 ((1:ℝ), (0:ℝ)))
    rw [map_zero, add_zero] at h3
    rw [hev.deriv_eq]
    exact h3.deriv
  have hy : deriv (fun y => partialY u (x0, y)) y0
      = fderiv ℝ (fderiv ℝ u) (x0, y0) (0, 1) (0, 1) := by
    have hc : ContinuousAt (fun y : ℝ => (x0, y)) y0 :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hmem : (fun y : ℝ => (x0, y)) ⁻¹' (exteriorDisc c R) ∈ 𝓝 y0 :=
      hc.preimage_mem_nhds hU
    have hev : (fun y => partialY u (x0, y)) =ᶠ[𝓝 y0] (fun y => fderiv ℝ u (x0, y) (0, 1)) := by
      filter_upwards [hmem] with y hy
      exact partialY_eq hu hy
    have h1 : HasDerivAt (fun y : ℝ => (x0, y)) ((0 : ℝ), (1 : ℝ)) y0 :=
      (hasDerivAt_const y0 x0).prodMk (hasDerivAt_id y0)
    have h2 : HasDerivAt (fun y : ℝ => fderiv ℝ u (x0, y)) (fderiv ℝ (fderiv ℝ u) (x0, y0) (0, 1)) y0 :=
      (hasFDerivAt_Du hu hp).comp_hasDerivAt y0 h1
    have h3 : HasDerivAt (fun y : ℝ => fderiv ℝ u (x0, y) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (x0, y0) (0, 1) (0, 1) + fderiv ℝ u (x0, y0) 0) y0 :=
      h2.clm_apply (hasDerivAt_const y0 ((0:ℝ), (1:ℝ)))
    rw [map_zero, add_zero] at h3
    rw [hev.deriv_eq]
    exact h3.deriv
  show deriv (fun x => partialX u (x, y0)) x0 + deriv (fun y => partialY u (x0, y)) y0 = _
  rw [hx, hy]

theorem polar_identity (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) {r : ℝ}
    (hr : R < r) (θ : ℝ) :
    (r:ℂ) ^ 2 * grrF u c r θ + r * grF u c r θ + gttF u c r θ
      + (k:ℂ) ^ 2 * (r:ℂ) ^ 2 * gF u c r θ = 0 := by
  have hp := Pc_mem (c := c) hR hr θ
  have hl := hu.2 _ hp
  rw [laplacian2_eq hu hp] at hl
  unfold grrF grF gttF gF eθ tθ nθ
  set B := fderiv ℝ (fderiv ℝ u) (Pc c r θ)
  set L := fderiv ℝ u (Pc c r θ)
  rw [lin2 B (Real.cos θ) (Real.sin θ) (Real.cos θ) (Real.sin θ),
    lin2 B (-(r * Real.sin θ)) (r * Real.cos θ) (-(r * Real.sin θ)) (r * Real.cos θ),
    lin1 L (Real.cos θ) (Real.sin θ), lin1 L (-(r * Real.cos θ)) (-(r * Real.sin θ))]
  have hsc := Complex.sin_sq_add_cos_sq (θ : ℂ)
  push_cast
  linear_combination (r:ℂ) ^ 2 * hl + (r:ℂ) ^ 2 * (B (1,0) (1,0) + B (0,1) (0,1)) * hsc

theorem hasDerivAt_g_r (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) {r : ℝ}
    (hr : R < r) (θ : ℝ) : HasDerivAt (fun s => gF u c s θ) (grF u c r θ) r := by
  unfold gF grF
  exact (hasFDerivAt_u hu (Pc_mem hR hr θ)).comp_hasDerivAt r (hasDerivAt_Pc_r c r θ)

theorem hasDerivAt_gr_r (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) {r : ℝ}
    (hr : R < r) (θ : ℝ) : HasDerivAt (fun s => grF u c s θ) (grrF u c r θ) r := by
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ u (Pc c s θ)) (fderiv ℝ (fderiv ℝ u) (Pc c r θ) (eθ θ)) r :=
    (hasFDerivAt_Du hu (Pc_mem hR hr θ)).comp_hasDerivAt r (hasDerivAt_Pc_r c r θ)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ u (Pc c s θ) (eθ θ))
      (fderiv ℝ (fderiv ℝ u) (Pc c r θ) (eθ θ) (eθ θ) + fderiv ℝ u (Pc c r θ) 0) r :=
    h2.clm_apply (hasDerivAt_const r (eθ θ))
  rw [map_zero, add_zero] at h3
  unfold grF grrF
  exact h3

theorem hasDerivAt_g_t (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) {r : ℝ}
    (hr : R < r) (θ : ℝ) : HasDerivAt (fun t => gF u c r t) (gtF u c r θ) θ := by
  unfold gF gtF
  exact (hasFDerivAt_u hu (Pc_mem hR hr θ)).comp_hasDerivAt θ (hasDerivAt_Pc_t c r θ)

theorem hasDerivAt_gt_t (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) {r : ℝ}
    (hr : R < r) (θ : ℝ) : HasDerivAt (fun t => gtF u c r t) (gttF u c r θ) θ := by
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ u (Pc c r t)) (fderiv ℝ (fderiv ℝ u) (Pc c r θ) (tθ r θ)) θ :=
    (hasFDerivAt_Du hu (Pc_mem hR hr θ)).comp_hasDerivAt θ (hasDerivAt_Pc_t c r θ)
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ u (Pc c r t) (tθ r t))
      (fderiv ℝ (fderiv ℝ u) (Pc c r θ) (tθ r θ) (tθ r θ) + fderiv ℝ u (Pc c r θ) (nθ r θ)) θ :=
    h2.clm_apply (hasDerivAt_tθ r θ)
  unfold gtF gttF
  exact h3

theorem cont_Pc (c : ℝ × ℝ) : Continuous (fun q : ℝ × ℝ => Pc c q.1 q.2) := by
  unfold Pc; fun_prop

theorem maps_Pc {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) :
    MapsTo (fun q : ℝ × ℝ => Pc c q.1 q.2) (Ioi R ×ˢ univ) (exteriorDisc c R) :=
  fun q hq => Pc_mem hR hq.1 q.2

theorem cont_gF (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × ℝ => gF u c q.1 q.2) (Ioi R ×ˢ univ) :=
  (contOn_u hu).comp (cont_Pc c).continuousOn (maps_Pc hR)

theorem cont_grF (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × ℝ => grF u c q.1 q.2) (Ioi R ×ˢ univ) := by
  have he : Continuous (fun q : ℝ × ℝ => eθ q.2) := by unfold eθ; fun_prop
  exact ((contOn_Du hu).comp (cont_Pc c).continuousOn (maps_Pc hR)).clm_apply he.continuousOn

theorem cont_grrF (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × ℝ => grrF u c q.1 q.2) (Ioi R ×ˢ univ) := by
  have he : Continuous (fun q : ℝ × ℝ => eθ q.2) := by unfold eθ; fun_prop
  exact (((contOn_D2u hu).comp (cont_Pc c).continuousOn (maps_Pc hR)).clm_apply
    he.continuousOn).clm_apply he.continuousOn

theorem cont_gttF (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × ℝ => gttF u c q.1 q.2) (Ioi R ×ˢ univ) := by
  have ht : Continuous (fun q : ℝ × ℝ => tθ q.1 q.2) := by unfold tθ; fun_prop
  have hn : Continuous (fun q : ℝ × ℝ => nθ q.1 q.2) := by unfold nθ; fun_prop
  exact ((((contOn_D2u hu).comp (cont_Pc c).continuousOn (maps_Pc hR)).clm_apply
    ht.continuousOn).clm_apply ht.continuousOn).add
    (((contOn_Du hu).comp (cont_Pc c).continuousOn (maps_Pc hR)).clm_apply hn.continuousOn)

end

end

end Fc63
namespace Fc63
open Set
open Arxiv2509_26304

noncomputable section

def U0 (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, gF u c r θ * ex n θ
def U1 (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, grF u c r θ * ex n θ
def U2 (u : ℝ × ℝ → ℂ) (c : ℝ × ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, grrF u c r θ * ex n θ

theorem norm_ex (n : ℤ) (θ : ℝ) : ‖ex n θ‖ = 1 := by
  unfold ex
  rw [Complex.norm_exp]
  simp

theorem Pc_neg_pi (c : ℝ × ℝ) (r : ℝ) : Pc c r (-Real.pi) = Pc c r Real.pi := by
  simp [Pc, Real.cos_neg, Real.sin_neg, Real.sin_pi]

theorem tθ_neg_pi (r : ℝ) : tθ r (-Real.pi) = tθ r Real.pi := by
  simp [tθ, Real.cos_neg, Real.sin_neg, Real.sin_pi]

theorem ex_neg_pi (n : ℤ) : ex n (-Real.pi) = ex n Real.pi := by
  unfold ex
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem sqrt_rpow_eq (r : ℝ) (hr : 0 < r) :
    Real.sqrt r * (r / 2) ^ (-(3:ℝ) / 2) = 2 ^ ((3:ℝ) / 2) * r⁻¹ := by
  have h32 : r ^ ((3:ℝ) / 2) = r * r ^ ((1:ℝ) / 2) := by
    rw [show (3:ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]
  have hpos : 0 < r ^ ((1:ℝ) / 2) := Real.rpow_pos_of_pos hr _
  have h2pos : 0 < (2:ℝ) ^ ((3:ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show (-(3:ℝ) / 2) = -((3:ℝ) / 2) by ring, Real.sqrt_eq_rpow,
    Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg hr.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), h32]
  field_simp

section
variable {k R : ℝ} {c : ℝ × ℝ} {u : ℝ × ℝ → ℂ}

theorem hasDerivAt_U0 (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) (n : ℤ) {r : ℝ}
    (hr : R < r) : HasDerivAt (U0 u c n) (U1 u c n r) r := by
  unfold U0 U1
  exact hasDerivAt_integral_param (F := fun r θ => gF u c r θ * ex n θ)
    (F' := fun r θ => grF u c r θ * ex n θ) hr
    ((cont_gF hu hR).mul ((continuous_ex n).comp continuous_snd).continuousOn)
    ((cont_grF hu hR).mul ((continuous_ex n).comp continuous_snd).continuousOn)
    (fun x hx t => (hasDerivAt_g_r hu hR hx t).mul_const (ex n t))

theorem hasDerivAt_U1 (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) (n : ℤ) {r : ℝ}
    (hr : R < r) : HasDerivAt (U1 u c n) (U2 u c n r) r := by
  unfold U1 U2
  exact hasDerivAt_integral_param (F := fun r θ => grF u c r θ * ex n θ)
    (F' := fun r θ => grrF u c r θ * ex n θ) hr
    ((cont_grF hu hR).mul ((continuous_ex n).comp continuous_snd).continuousOn)
    ((cont_grrF hu hR).mul ((continuous_ex n).comp continuous_snd).continuousOn)
    (fun x hx t => (hasDerivAt_gr_r hu hR hx t).mul_const (ex n t))

theorem integral_tt (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) (n : ℤ) {r : ℝ}
    (hr : R < r) :
    ∫ θ in (-Real.pi)..Real.pi, (gttF u c r θ + (n:ℂ) ^ 2 * gF u c r θ) * ex n θ = 0 := by
  have hd : ∀ θ, HasDerivAt (fun θ => gtF u c r θ * ex n θ + Complex.I * n * gF u c r θ * ex n θ)
      ((gttF u c r θ + (n:ℂ) ^ 2 * gF u c r θ) * ex n θ) θ := by
    intro θ
    have h := ((hasDerivAt_gt_t hu hR hr θ).mul (hasDerivAt_ex n θ)).add
      (((hasDerivAt_g_t hu hR hr θ).const_mul (Complex.I * n)).mul (hasDerivAt_ex n θ))
    exact h.congr_deriv (by
      linear_combination (-(n:ℂ) ^ 2 * gF u c r θ * ex n θ) * Complex.I_sq)
  have hcont : Continuous (fun θ => (gttF u c r θ + (n:ℂ) ^ 2 * gF u c r θ) * ex n θ) :=
    ((cont_slice (cont_gttF hu hR) hr).add
      (continuous_const.mul (cont_slice (cont_gF hu hR) hr))).mul (continuous_ex n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hcont.intervalIntegrable _ _)]
  simp only [gtF, gF, Pc_neg_pi, tθ_neg_pi, ex_neg_pi, sub_self]

theorem ode_U0 (hu : IsHelmholtzOn k (exteriorDisc c R) u) (hR : 0 < R) (n : ℤ) {r : ℝ}
    (hr : R < r) :
    (r:ℂ) ^ 2 * U2 u c n r + r * U1 u c n r + ((k:ℂ) ^ 2 * r ^ 2 - n ^ 2) * U0 u c n r = 0 := by
  have c0 := cont_slice (cont_gF hu hR) hr
  have c1 := cont_slice (cont_grF hu hR) hr
  have c2 := cont_slice (cont_grrF hu hR) hr
  have ce := continuous_ex n
  have e : ∫ θ in (-Real.pi)..Real.pi, ((r:ℂ) ^ 2 * (grrF u c r θ * ex n θ)
      + r * (grF u c r θ * ex n θ) + ((k:ℂ) ^ 2 * r ^ 2 - n ^ 2) * (gF u c r θ * ex n θ))
      = (r:ℂ) ^ 2 * U2 u c n r + r * U1 u c n r + ((k:ℂ) ^ 2 * r ^ 2 - n ^ 2) * U0 u c n r := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · rfl
    · exact (continuous_const.mul (c2.mul ce)).intervalIntegrable _ _
    · exact (continuous_const.mul (c1.mul ce)).intervalIntegrable _ _
    · exact ((continuous_const.mul (c2.mul ce)).add
        (continuous_const.mul (c1.mul ce))).intervalIntegrable _ _
    · exact (continuous_const.mul (c0.mul ce)).intervalIntegrable _ _
  rw [← e]
  have hpt : ∀ θ, (r:ℂ) ^ 2 * (grrF u c r θ * ex n θ)
      + r * (grF u c r θ * ex n θ) + ((k:ℂ) ^ 2 * r ^ 2 - n ^ 2) * (gF u c r θ * ex n θ)
      = -((gttF u c r θ + (n:ℂ) ^ 2 * gF u c r θ) * ex n θ) := by
    intro θ
    linear_combination (ex n θ) * polar_identity hu hR hr θ
  simp_rw [hpt]
  rw [intervalIntegral.integral_neg, integral_tt hu hR n hr, neg_zero]

theorem decay_bound (hnr : IsNonradiating k u) :
    ∃ K R₁ : ℝ, 0 < R₁ ∧ ∀ r, R₁ ≤ r → ∀ θ, ‖u (Pc c r θ)‖ ≤ K * (r / 2) ^ (-(3:ℝ) / 2) := by
  obtain ⟨C, R₀, hR₀, hb⟩ := hnr
  set M := |c.1| + |c.2| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨|C|, max (2 * R₀) (4 * M + 1), by positivity, ?_⟩
  intro r hr θ
  have hr1 : 2 * R₀ ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : 4 * M + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : 0 < r := by linarith
  set q := Pc c r θ with hq
  set z : ℂ := ⟨q.1, q.2⟩ with hz
  have hpol : polarPoint ‖z‖ (Complex.arg z) = q := by
    unfold polarPoint
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hnorm2 : ‖z‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have h1 : -|c.1| ≤ c.1 * Real.cos θ := by
    have : |c.1 * Real.cos θ| ≤ |c.1| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [neg_abs_le (c.1 * Real.cos θ)]
  have h2 : -|c.2| ≤ c.2 * Real.sin θ := by
    have : |c.2 * Real.sin θ| ≤ |c.2| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)
    linarith [neg_abs_le (c.2 * Real.sin θ)]
  have hq2 : (r / 2) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
    simp only [hq, Pc]
    have hsc := Real.sin_sq_add_cos_sq θ
    have : (c.1 + r * Real.cos θ) ^ 2 + (c.2 + r * Real.sin θ) ^ 2
        = c.1 ^ 2 + c.2 ^ 2 + 2 * r * (c.1 * Real.cos θ + c.2 * Real.sin θ) + r ^ 2 := by
      linear_combination r ^ 2 * hsc
    rw [this]
    nlinarith [sq_nonneg c.1, sq_nonneg c.2]
  have hρ : r / 2 ≤ ‖z‖ := by
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have hρR : R₀ ≤ ‖z‖ := by linarith
  have hbz := hb ‖z‖ hρR (Complex.arg z)
  rw [hpol] at hbz
  simp only [mul_zero, sub_zero] at hbz
  calc ‖u q‖ ≤ C * ‖z‖ ^ (-(3:ℝ) / 2) := hbz
    _ ≤ |C| * ‖z‖ ^ (-(3:ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ |C| * (r / 2) ^ (-(3:ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hρ (by norm_num))
          (abs_nonneg _)

theorem U0_tendsto (hnr : IsNonradiating k u) (n : ℤ) :
    Tendsto (fun x => ((Real.sqrt x : ℝ) : ℂ) * U0 u c n x) atTop (𝓝 0) := by
  obtain ⟨K, R₁, hR₁, hb⟩ := decay_bound (c := c) hnr
  have hU : ∀ r, R₁ ≤ r → ‖U0 u c n r‖ ≤ K * (r / 2) ^ (-(3:ℝ) / 2) * |Real.pi - -Real.pi| := by
    intro r hr
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => by
      rw [norm_mul, norm_ex, mul_one]; exact hb r hr θ)
  apply squeeze_zero_norm' (a := fun r => Real.sqrt r * (K * (r / 2) ^ (-(3:ℝ) / 2)
    * |Real.pi - -Real.pi|))
  · filter_upwards [eventually_ge_atTop R₁] with r hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hU r hr) (Real.sqrt_nonneg _)
  · have hev : (fun r : ℝ => (2 ^ ((3:ℝ) / 2) * (K * |Real.pi - -Real.pi|)) * r⁻¹)
        =ᶠ[atTop] (fun r => Real.sqrt r * (K * (r / 2) ^ (-(3:ℝ) / 2) * |Real.pi - -Real.pi|)) := by
      filter_upwards [eventually_gt_atTop 0] with r hr
      have := sqrt_rpow_eq r hr
      calc (2 ^ ((3:ℝ) / 2) * (K * |Real.pi - -Real.pi|)) * r⁻¹
          = (2 ^ ((3:ℝ) / 2) * r⁻¹) * (K * |Real.pi - -Real.pi|) := by ring
        _ = (Real.sqrt r * (r / 2) ^ (-(3:ℝ) / 2)) * (K * |Real.pi - -Real.pi|) := by rw [this]
        _ = _ := by ring
    have := (tendsto_inv_atTop_zero.const_mul (2 ^ ((3:ℝ) / 2) * (K * |Real.pi - -Real.pi|)))
    rw [mul_zero] at this
    exact this.congr' hev

end

theorem v_ode_generic {k : ℝ} {n : ℤ} {a : ℝ} (ha : 0 < a) {V0 V1 V2 : ℝ → ℂ}
    (h0 : ∀ r, a < r → HasDerivAt V0 (V1 r) r) (h1 : ∀ r, a < r → HasDerivAt V1 (V2 r) r)
    (hode : ∀ r, a < r → (r:ℂ) ^ 2 * V2 r + r * V1 r + ((k:ℂ) ^ 2 * r ^ 2 - n ^ 2) * V0 r = 0) :
    (∀ r, a < r → HasDerivAt (fun x => ((Real.sqrt x : ℝ) : ℂ) * V0 x)
      ((((2 * Real.sqrt r)⁻¹ : ℝ) : ℂ) * (V0 r + 2 * r * V1 r)) r) ∧
    (∀ r, a < r → HasDerivAt (fun x => (((2 * Real.sqrt x)⁻¹ : ℝ) : ℂ) * (V0 x + 2 * x * V1 x))
      ((((-(k ^ 2 - ((n:ℝ) ^ 2 - 1 / 4) / r ^ 2)) : ℝ) : ℂ) * (((Real.sqrt r : ℝ) : ℂ) * V0 r)) r) := by
  constructor
  · intro r hr
    have hr0 : 0 < r := ha.trans hr
    have hs := (Real.hasDerivAt_sqrt hr0.ne').ofReal_comp
    have h := hs.mul (h0 r hr)
    refine h.congr_deriv ?_
    obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ r = s ^ 2 := ⟨Real.sqrt r, Real.sqrt_pos.2 hr0,
      (Real.sq_sqrt hr0.le).symm⟩
    rw [Real.sqrt_sq hs0.le]
    have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    push_cast
    field_simp
    try ring
  · intro r hr
    have hr0 : 0 < r := ha.trans hr
    have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
    have hinv := (((Real.hasDerivAt_sqrt hr0.ne').const_mul 2).inv
      (by positivity : 2 * Real.sqrt r ≠ 0)).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => V0 x + 2 * (x:ℂ) * V1 x)
        (V1 r + (2 * ((1:ℝ):ℂ) * V1 r + 2 * (r:ℂ) * V2 r)) r :=
      (h0 r hr).add (((hasDerivAt_id r).ofReal_comp.const_mul 2).mul (h1 r hr))
    have h := hinv.mul hlin
    refine h.congr_deriv ?_
    have hode' := hode r hr
    obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ r = s ^ 2 := ⟨Real.sqrt r, hsq,
      (Real.sq_sqrt hr0.le).symm⟩
    simp only [Pi.inv_apply]
    rw [Real.sqrt_sq hs0.le]
    have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have hU2 : V2 (s ^ 2) = -(((s ^ 2 : ℝ) : ℂ) * V1 (s ^ 2)
        + ((k:ℂ) ^ 2 * ((s ^ 2 : ℝ) : ℂ) ^ 2 - n ^ 2) * V0 (s ^ 2)) / ((s ^ 2 : ℝ) : ℂ) ^ 2 := by
      push_cast
      field_simp
      push_cast at hode'
      linear_combination hode'
    rw [hU2]
    push_cast
    field_simp
    ring

end

end Fc63

open Arxiv2509_26304 in
theorem solution (k : ℝ) (hk : 0 < k) (c : ℝ × ℝ) (R : ℝ)
    (hR : 0 < R) (u : ℝ × ℝ → ℂ) (hu : IsHelmholtzOn k (exteriorDisc c R) u)
    (hnr : IsNonradiating k u) :
    ∀ p ∈ exteriorDisc c R, u p = 0 := by
  have hU0 : ∀ n : ℤ, ∀ r, R < r → Fc63.U0 u c n r = 0 := by
    intro n
    obtain ⟨hv, hw⟩ := Fc63.v_ode_generic (k := k) (n := n) hR
      (fun r hr => Fc63.hasDerivAt_U0 hu hR n hr) (fun r hr => Fc63.hasDerivAt_U1 hu hR n hr)
      (fun r hr => Fc63.ode_U0 hu hR n hr)
    have hz := Fc63.ode_decay_zero_complex hk hR hv hw (Fc63.U0_tendsto hnr n)
      (fun hv hw hl => Fc63.ode_decay_zero hk hR hv hw hl)
    intro r hr
    have h1 := hz r hr
    have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hR.trans hr)).ne'
    exact (mul_eq_zero.mp h1).resolve_left hs
  intro p hp
  set z : ℂ := ⟨p.1 - c.1, p.2 - c.2⟩ with hz
  have hzR : R < ‖z‖ := by
    have h2 : ‖z‖ ^ 2 = (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hp' : R ^ 2 < (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := hp
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have hpz : Fc63.Pc c ‖z‖ (Complex.arg z) = p := by
    unfold Fc63.Pc
    rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    ext <;> simp [hz]
  have hG := Fc63.fourier_inversion_zero (G := fun θ => Fc63.gF u c ‖z‖ θ)
    (Fc63.cont_slice (Fc63.cont_gF hu hR) hzR)
    (by simp only [Fc63.gF, Fc63.Pc_neg_pi])
    (fun n => hU0 n ‖z‖ hzR) (Complex.arg z) ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  simpa [Fc63.gF, hpz] using hG
