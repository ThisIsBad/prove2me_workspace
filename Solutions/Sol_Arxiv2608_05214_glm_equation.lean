import Mathlib
import Definitions.Def_Arxiv2608_05214_Basic



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

/-- `R` is continuous: locally it is `g` restricted to a vertical line in the free region. -/
lemma R_continuous (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R) :
    Continuous R := by
  obtain ⟨hgc2, -, hfree, -⟩ := hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hgc2.continuousOn
  rw [continuous_iff_continuousAt]
  intro s0
  set τ0 : ℝ := -|s0| - 2 with hτ0
  have hτneg : τ0 < 0 := by have := abs_nonneg s0; linarith
  set F : ℝ → ℝ := fun s => g (τ0, max (s - τ0) τ0) with hF
  have hFc : Continuous F :=
    hgc.comp_continuous (by fun_prop) (fun s => show τ0 ≤ max (s - τ0) τ0 from le_max_right _ _)
  have hev : F =ᶠ[𝓝 s0] R := by
    have hlt : 2 * τ0 < s0 := by
      have := neg_abs_le s0; linarith
    filter_upwards [lt_mem_nhds hlt] with s hs
    have hmax : max (s - τ0) τ0 = s - τ0 := max_eq_left (by linarith)
    simp only [hF, hmax]
    rw [hfree τ0 (s - τ0) hτneg (by linarith)]
    ring_nf
  exact (hFc.continuousAt).congr hev

lemma R_zero (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R) :
    R 0 = 0 := by
  have hRc := R_continuous q g R hg
  have hR := hg.2.2.2
  have h1 : Tendsto R (𝓝[<] 0) (𝓝 (R 0)) := hRc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto R (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hR x hx).symm
  exact tendsto_nhds_unique h1 h2

lemma R_nonpos (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R) :
    ∀ s : ℝ, s ≤ 0 → R s = 0 := by
  intro s hs
  rcases hs.lt_or_eq with h | h
  · exact hg.2.2.2 s h
  · rw [h]; exact R_zero q g R hg

/-- On the line `τ = 0` the tail equals the reflection response. -/
lemma g_zero_line (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R)
    (t : ℝ) (ht : 0 ≤ t) : g (0, t) = R t := by
  have hRc := R_continuous q g R hg
  obtain ⟨hgc2, -, hfree, -⟩ := hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hgc2.continuousOn
  have hmem : ((0:ℝ), t) ∈ {p : ℝ × ℝ | p.1 ≤ p.2} := ht
  -- approach along `τ ↦ (τ, t)` from the left
  have hpath : Tendsto (fun τ : ℝ => ((τ, t) : ℝ × ℝ)) (𝓝[<] 0)
      (𝓝[{p : ℝ × ℝ | p.1 ≤ p.2}] ((0:ℝ), t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_id.prodMk continuous_const).tendsto' (0:ℝ) ((0:ℝ), t) rfl).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      show τ ≤ t
      have : τ < 0 := hτ
      linarith
  have h1 : Tendsto (fun τ : ℝ => g (τ, t)) (𝓝[<] 0) (𝓝 (g (0, t))) :=
    (hgc _ hmem).tendsto.comp hpath
  have h2 : Tendsto (fun τ : ℝ => g (τ, t)) (𝓝[<] 0) (𝓝 (R t)) := by
    have : Tendsto (fun τ : ℝ => R (t + τ)) (𝓝[<] 0) (𝓝 (R t)) := by
      have hc : Continuous (fun τ : ℝ => R (t + τ)) := hRc.comp (by fun_prop)
      have := hc.tendsto 0
      simp only [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have : τ < 0 := hτ
    exact (hfree τ t this (by linarith)).symm
  exact tendsto_nhds_unique h1 h2

/-- The function `H(τ,t) = R(t+τ) + ∫_{-τ}^{τ} A(τ,s) R(s+t) ds` vanishes for `t ≤ -τ`. -/
lemma H_vanish (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R)
    (A : ℝ × ℝ → ℝ) (τ t : ℝ) (hτ : 0 ≤ τ) (ht : t ≤ -τ) :
    R (t + τ) + (∫ s in (-τ)..τ, A (τ, s) * R (s + t)) = 0 := by
  rw [R_nonpos q g R hg _ (by linarith)]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    simp only
    rw [R_nonpos q g R hg _ (by linarith [hs.2])]
    ring

lemma A_apex (q : ℝ → ℝ) (A : ℝ × ℝ → ℝ) (hA : IsAnnihilatorKernel q A) : A (0, 0) = 0 := by
  have := hA.2.2 0 le_rfl
  simpa using this



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

/-! ## Characteristic coordinates `u = t - τ`, `v = t + τ` -/

/-- `cvL (u, v) = (τ, t) = ((v - u)/2, (u + v)/2)`. -/
def cvL : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := ((x.2 - x.1) / 2, (x.1 + x.2) / 2)
  invFun y := (y.2 - y.1, y.1 + y.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring
  left_inv x := by ext <;> simp <;> ring
  right_inv y := by ext <;> simp <;> ring

lemma cvL_apply (x : ℝ × ℝ) : cvL x = ((x.2 - x.1) / 2, (x.1 + x.2) / 2) := rfl

lemma cvL_sub (x : ℝ × ℝ) : (cvL x).2 - (cvL x).1 = x.1 := by simp [cvL_apply]; ring
lemma cvL_add (x : ℝ × ℝ) : (cvL x).2 + (cvL x).1 = x.2 := by simp [cvL_apply]; ring

lemma integral_comp_cvL_eq_zero (F : ℝ × ℝ → ℝ) (h : ∫ p, F p = 0) : ∫ x, F (cvL x) = 0 := by
  have hdet : LinearMap.det (cvL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' cvL).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ℝ × ℝ))) hdet
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (cvL.toContinuousLinearEquiv).toHomeomorph.toMeasurableEquiv
  have he : (⇑e : ℝ × ℝ → ℝ × ℝ) = ⇑(cvL : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := rfl
  have h1 : ∫ x, F (cvL x) = ∫ x, F (e x) := rfl
  rw [h1, ← integral_map_equiv e F, he, hmap, integral_smul_measure, h, smul_zero]

/-! ## Mollifiers -/

/-- the normalised bump of radius `ε` -/
def rho (ε : ℝ) : ℝ → ℝ :=
  if h : 0 < ε then (⟨ε / 2, ε, half_pos h, half_lt_self h⟩ : ContDiffBump (0:ℝ)).normed volume
  else fun _ => 0

section rho
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma rho_eq : rho ε = (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0:ℝ)).normed volume := by
  simp [rho, hε]

lemma rho_nonneg (x : ℝ) : 0 ≤ rho ε x := by rw [rho_eq hε]; exact ContDiffBump.nonneg_normed _ _

lemma rho_contDiff : ContDiff ℝ ∞ (rho ε) := by rw [rho_eq hε]; exact ContDiffBump.contDiff_normed _

lemma rho_continuous : Continuous (rho ε) := (rho_contDiff hε).continuous

lemma rho_integral : ∫ x, rho ε x = 1 := by rw [rho_eq hε]; exact ContDiffBump.integral_normed _

lemma rho_zero_of {x : ℝ} (hx : ε ≤ |x|) : rho ε x = 0 := by
  rw [rho_eq hε]
  have : x ∉ Function.support
      ((⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0:ℝ)).normed volume) := by
    rw [ContDiffBump.support_normed_eq]
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
    exact hx
  simpa using this

lemma rho_integrable (c : ℝ) : Integrable (fun x => rho ε (x - c)) := by
  have hc : HasCompactSupport (rho ε) := by
    rw [rho_eq hε]; exact ContDiffBump.hasCompactSupport_normed _
  have : Integrable (rho ε) (volume : Measure ℝ) :=
    (rho_continuous hε).integrable_of_hasCompactSupport hc
  exact this.comp_sub_right c

lemma rho_integral_shift (c : ℝ) : ∫ x, rho ε (x - c) = 1 := by
  rw [integral_sub_right_eq_self (fun x => rho ε x) c, rho_integral hε]

end rho

/-- smoothed Heaviside function -/
def Hs (ε : ℝ) (x : ℝ) : ℝ := ∫ y in (-ε)..x, rho ε y

section Hs
variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma Hs_hasDerivAt (x : ℝ) : HasDerivAt (Hs ε) (rho ε x) x :=
  ((rho_continuous hε).integral_hasStrictDerivAt (-ε) x).hasDerivAt

lemma Hs_deriv : deriv (Hs ε) = rho ε := funext fun x => (Hs_hasDerivAt hε x).deriv

lemma Hs_contDiff : ContDiff ℝ ∞ (Hs ε) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x => (Hs_hasDerivAt hε x).differentiableAt, by rw [Hs_deriv hε]; exact rho_contDiff hε⟩

lemma Hs_eq_zero {x : ℝ} (hx : x ≤ -ε) : Hs ε x = 0 := by
  unfold Hs
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro y hy
    rw [Set.uIcc_of_ge hx] at hy
    exact rho_zero_of hε (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])

lemma Hs_full (x : ℝ) (hx : -ε ≤ x) : Hs ε x + ∫ y in x..ε, rho ε y = Hs ε ε := by
  unfold Hs
  exact intervalIntegral.integral_add_adjacent_intervals
    ((rho_continuous hε).intervalIntegrable _ _) ((rho_continuous hε).intervalIntegrable _ _)

lemma Hs_at_eps : Hs ε ε = 1 := by
  unfold Hs
  rw [intervalIntegral.integral_of_le (by linarith)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, rho_integral hε]
  intro y hy
  apply rho_zero_of hε
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hy | hy
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma Hs_eq_one {x : ℝ} (hx : ε ≤ x) : Hs ε x = 1 := by
  have h := Hs_full hε x (by linarith)
  rw [Hs_at_eps hε] at h
  have h2 : ∫ y in x..ε, rho ε y = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro y hy
      rw [Set.uIcc_of_ge hx] at hy
      exact rho_zero_of hε (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
  linarith

lemma Hs_nonneg (x : ℝ) : 0 ≤ Hs ε x := by
  rcases le_or_gt x (-ε) with h | h
  · rw [Hs_eq_zero hε h]
  · unfold Hs
    exact intervalIntegral.integral_nonneg h.le (fun y _ => rho_nonneg hε y)

lemma Hs_le_one (x : ℝ) : Hs ε x ≤ 1 := by
  rcases le_or_gt ε x with h | h
  · rw [Hs_eq_one hε h]
  · rcases le_or_gt x (-ε) with h' | h'
    · rw [Hs_eq_zero hε h']; norm_num
    · have := Hs_full hε x h'.le
      rw [Hs_at_eps hε] at this
      have h3 : 0 ≤ ∫ y in x..ε, rho ε y :=
        intervalIntegral.integral_nonneg h.le (fun y _ => rho_nonneg hε y)
      linarith

end Hs

/-- smoothed indicator of `[a, b]` -/
def phi (ε a b : ℝ) (u : ℝ) : ℝ := Hs ε (u - a) - Hs ε (u - b)

section phi
variable {ε : ℝ} (hε : 0 < ε) (a b : ℝ)
include hε

lemma phi_contDiff : ContDiff ℝ ∞ (phi ε a b) := by
  unfold phi
  exact ((Hs_contDiff hε).comp (contDiff_id.sub contDiff_const)).sub
    ((Hs_contDiff hε).comp (contDiff_id.sub contDiff_const))

lemma phi_deriv (u : ℝ) : deriv (phi ε a b) u = rho ε (u - a) - rho ε (u - b) := by
  have h1 : HasDerivAt (fun u => Hs ε (u - a)) (rho ε (u - a)) u := by
    simpa using (Hs_hasDerivAt hε (u - a)).comp_sub_const u a
  have h2 : HasDerivAt (fun u => Hs ε (u - b)) (rho ε (u - b)) u := by
    simpa using (Hs_hasDerivAt hε (u - b)).comp_sub_const u b
  exact (h1.sub h2).deriv

lemma phi_abs_le (u : ℝ) : |phi ε a b u| ≤ 1 := by
  unfold phi
  have := Hs_nonneg hε (u - a); have := Hs_le_one hε (u - a)
  have := Hs_nonneg hε (u - b); have := Hs_le_one hε (u - b)
  rw [abs_le]; constructor <;> linarith

variable {a b}

lemma phi_eq_zero_left (hab : a ≤ b) {u : ℝ} (hu : u ≤ a - ε) : phi ε a b u = 0 := by
  unfold phi
  rw [Hs_eq_zero hε (by linarith), Hs_eq_zero hε (by linarith)]; ring

lemma phi_eq_zero_right (hab : a ≤ b) {u : ℝ} (hu : b + ε ≤ u) : phi ε a b u = 0 := by
  unfold phi
  rw [Hs_eq_one hε (by linarith), Hs_eq_one hε (by linarith)]; ring

lemma phi_eq_one {u : ℝ} (h1 : a + ε ≤ u) (h2 : u ≤ b - ε) : phi ε a b u = 1 := by
  unfold phi
  rw [Hs_eq_one hε (by linarith), Hs_eq_zero hε (by linarith)]; ring

end phi

/-! ## Approximate identity in two variables -/

lemma ai_limit (Wh : ℝ × ℝ → ℝ) (hm : AEStronglyMeasurable Wh volume) (α β : ℝ)
    (hc : ContinuousAt Wh (α, β)) (k1 k2 : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ),
      Integrable (fun x : ℝ × ℝ => Wh x * (rho ε (x.1 - (α + k1 * ε)) * rho ε (x.2 - (β + k2 * ε))))) ∧
    Tendsto (fun ε : ℝ => ∫ x : ℝ × ℝ,
      Wh x * (rho ε (x.1 - (α + k1 * ε)) * rho ε (x.2 - (β + k2 * ε)))) (𝓝[>] 0) (𝓝 (Wh (α, β))) := by
  set K : ℝ → ℝ × ℝ → ℝ := fun ε x => rho ε (x.1 - (α + k1 * ε)) * rho ε (x.2 - (β + k2 * ε)) with hK
  have hKint : ∀ ε, 0 < ε → Integrable (K ε) := by
    intro ε hε
    have := (rho_integrable hε (α + k1 * ε)).mul_prod (rho_integrable hε (β + k2 * ε))
    rw [Measure.volume_eq_prod]
    exact this
  have hKone : ∀ ε, 0 < ε → ∫ x, K ε x = 1 := by
    intro ε hε
    rw [Measure.volume_eq_prod]
    rw [integral_prod_mul (fun x => rho ε (x - (α + k1 * ε))) (fun y => rho ε (y - (β + k2 * ε)))]
    rw [rho_integral_shift hε, rho_integral_shift hε]; ring
  have hKnn : ∀ ε, 0 < ε → ∀ x, 0 ≤ K ε x := fun ε hε x =>
    mul_nonneg (rho_nonneg hε _) (rho_nonneg hε _)
  -- localisation of the kernel
  set c : ℝ := 1 + |k1| + |k2| with hc_def
  have hcpos : 0 < c := by positivity
  have hloc : ∀ ε, 0 < ε → ∀ x : ℝ × ℝ, K ε x ≠ 0 → dist x (α, β) < c * ε := by
    intro ε hε x hx
    have h1 : rho ε (x.1 - (α + k1 * ε)) ≠ 0 := fun h => hx (by simp [hK, h])
    have h2 : rho ε (x.2 - (β + k2 * ε)) ≠ 0 := fun h => hx (by simp [hK, h])
    have e1 : |x.1 - (α + k1 * ε)| < ε := by
      by_contra h; exact h1 (rho_zero_of hε (not_lt.1 h))
    have e2 : |x.2 - (β + k2 * ε)| < ε := by
      by_contra h; exact h2 (rho_zero_of hε (not_lt.1 h))
    have a1 : |k1 * ε| = |k1| * ε := by rw [abs_mul, abs_of_pos hε]
    have a2 : |k2 * ε| = |k2| * ε := by rw [abs_mul, abs_of_pos hε]
    have f1 : |x.1 - α| < c * ε := by
      calc |x.1 - α| = |(x.1 - (α + k1 * ε)) + k1 * ε| := by ring_nf
        _ ≤ |x.1 - (α + k1 * ε)| + |k1 * ε| := abs_add_le _ _
        _ < c * ε := by rw [a1, hc_def]; nlinarith [abs_nonneg k2, abs_nonneg k1]
    have f2 : |x.2 - β| < c * ε := by
      calc |x.2 - β| = |(x.2 - (β + k2 * ε)) + k2 * ε| := by ring_nf
        _ ≤ |x.2 - (β + k2 * ε)| + |k2 * ε| := abs_add_le _ _
        _ < c * ε := by rw [a2, hc_def]; nlinarith [abs_nonneg k2, abs_nonneg k1]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt f1 f2
  set W0 := Wh (α, β)
  have hKc : ∀ ε, Continuous (K ε) := by
    intro ε
    by_cases hε : 0 < ε
    · have := rho_continuous hε
      simp only [hK]; fun_prop
    · have : rho ε = fun _ => 0 := by simp [rho, hε]
      simp only [hK, this]; exact continuous_const
  -- main estimate
  have key : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Integrable (fun x => Wh x * K ε x) ∧ |(∫ x, Wh x * K ε x) - W0| ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc η hη
    have hpos : 0 < δ / c := div_pos hδ hcpos
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hε0 : 0 < ε := hε.1
    have hcε : c * ε < δ := by
      have := hε.2; rw [lt_div_iff₀ hcpos] at this; linarith
    have hb : ∀ x, ‖(Wh x - W0) * K ε x‖ ≤ η * K ε x := by
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKnn ε hε0 x)]
      by_cases hx : K ε x = 0
      · rw [hx]; simp
      · have hd := hloc ε hε0 x hx
        have := hδc (lt_trans hd hcε)
        rw [Real.dist_eq] at this
        exact mul_le_mul_of_nonneg_right this.le (hKnn ε hε0 x)
    have hi1 : Integrable (fun x => (Wh x - W0) * K ε x) :=
      Integrable.mono' ((hKint ε hε0).const_mul η)
        ((hm.sub aestronglyMeasurable_const).mul (hKc ε).aestronglyMeasurable)
        (Eventually.of_forall hb)
    have hi2 : Integrable (fun x => Wh x * K ε x) := by
      have := hi1.add ((hKint ε hε0).const_mul W0)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]; ring
    refine ⟨hi2, ?_⟩
    have e : (∫ x, Wh x * K ε x) - W0 = ∫ x, (Wh x - W0) * K ε x := by
      calc (∫ x, Wh x * K ε x) - W0 = (∫ x, Wh x * K ε x) - W0 * ∫ x, K ε x := by
            rw [hKone ε hε0]; ring
        _ = (∫ x, Wh x * K ε x) - ∫ x, W0 * K ε x := by rw [integral_const_mul]
        _ = ∫ x, (Wh x * K ε x - W0 * K ε x) :=
            (integral_sub hi2 ((hKint ε hε0).const_mul W0)).symm
        _ = ∫ x, (Wh x - W0) * K ε x := by congr 1; funext x; ring
    rw [e]
    calc |∫ x, (Wh x - W0) * K ε x| = ‖∫ x, (Wh x - W0) * K ε x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, η * K ε x := norm_integral_le_of_norm_le ((hKint ε hε0).const_mul η)
          (Eventually.of_forall hb)
      _ = η := by rw [integral_const_mul, hKone ε hε0]; ring
  refine ⟨(key 1 one_pos).mono fun ε h => h.1, ?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [key (η / 2) (half_pos hη)] with ε hε
  rw [Real.dist_eq]
  linarith [hε.2]



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

lemma op_formula (q : ℝ → ℝ) (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (τ t : ℝ) :
    schrodingerOp q (fun p : ℝ × ℝ => A (p.2 - p.1) * B (p.2 + p.1)) (τ, t)
      = 4 * deriv A (t - τ) * deriv B (t + τ) + q τ * (A (t - τ) * B (t + τ)) := by
  have hA1 : Differentiable ℝ A := hA.differentiable (by simp)
  have hB1 : Differentiable ℝ B := hB.differentiable (by simp)
  have hA' : Differentiable ℝ (deriv A) := (contDiff_infty_iff_deriv.mp hA).2.differentiable (by simp)
  have hB' : Differentiable ℝ (deriv B) := (contDiff_infty_iff_deriv.mp hB).2.differentiable (by simp)
  unfold schrodingerOp
  simp only
  have e1 : (fun t => deriv (fun t => A (t - τ) * B (t + τ)) t)
      = fun t => deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ) := by
    funext t
    have h1 : HasDerivAt (fun t => A (t - τ)) (deriv A (t - τ)) t := by
      simpa using (hA1 (t - τ)).hasDerivAt.comp_sub_const t τ
    have h2 : HasDerivAt (fun t => B (t + τ)) (deriv B (t + τ)) t := by
      simpa using (hB1 (t + τ)).hasDerivAt.comp_add_const t τ
    exact (h1.mul h2).deriv
  have e2 : (fun τ => deriv (fun τ => A (t - τ) * B (t + τ)) τ)
      = fun τ => -deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ) := by
    funext τ
    have h1 : HasDerivAt (fun τ => A (t - τ)) (-deriv A (t - τ)) τ := by
      simpa using (hA1 (t - τ)).hasDerivAt.comp_const_sub t τ
    have h2 : HasDerivAt (fun τ => B (t + τ)) (deriv B (t + τ)) τ := by
      simpa using (hB1 (t + τ)).hasDerivAt.comp_const_add t τ
    exact (h1.mul h2).deriv
  rw [e1, e2]
  have h1 : HasDerivAt (fun t => A (t - τ)) (deriv A (t - τ)) t := by
    simpa using (hA1 (t - τ)).hasDerivAt.comp_sub_const t τ
  have h2 : HasDerivAt (fun t => B (t + τ)) (deriv B (t + τ)) t := by
    simpa using (hB1 (t + τ)).hasDerivAt.comp_add_const t τ
  have h1' : HasDerivAt (fun t => deriv A (t - τ)) (deriv (deriv A) (t - τ)) t := by
    simpa using (hA' (t - τ)).hasDerivAt.comp_sub_const t τ
  have h2' : HasDerivAt (fun t => deriv B (t + τ)) (deriv (deriv B) (t + τ)) t := by
    simpa using (hB' (t + τ)).hasDerivAt.comp_add_const t τ
  have g1 : HasDerivAt (fun τ => A (t - τ)) (-deriv A (t - τ)) τ := by
    simpa using (hA1 (t - τ)).hasDerivAt.comp_const_sub t τ
  have g2 : HasDerivAt (fun τ => B (t + τ)) (deriv B (t + τ)) τ := by
    simpa using (hB1 (t + τ)).hasDerivAt.comp_const_add t τ
  have g1' : HasDerivAt (fun τ => deriv A (t - τ)) (-deriv (deriv A) (t - τ)) τ := by
    simpa using (hA' (t - τ)).hasDerivAt.comp_const_sub t τ
  have g2' : HasDerivAt (fun τ => deriv B (t + τ)) (deriv (deriv B) (t + τ)) τ := by
    simpa using (hB' (t + τ)).hasDerivAt.comp_const_add t τ
  have k1 : deriv (fun t => deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ)) t
      = deriv (deriv A) (t - τ) * B (t + τ) + deriv A (t - τ) * deriv B (t + τ)
        + (deriv A (t - τ) * deriv B (t + τ) + A (t - τ) * deriv (deriv B) (t + τ)) :=
    ((h1'.mul h2).add (h1.mul h2')).deriv
  have g1'' : HasDerivAt (fun τ => -deriv A (t - τ)) (deriv (deriv A) (t - τ)) τ := by
    have := g1'.neg
    rw [neg_neg] at this
    exact this
  have k2 : deriv (fun τ => -deriv A (t - τ) * B (t + τ) + A (t - τ) * deriv B (t + τ)) τ
      = deriv (deriv A) (t - τ) * B (t + τ) + (-deriv A (t - τ)) * deriv B (t + τ)
        + (-deriv A (t - τ) * deriv B (t + τ) + A (t - τ) * deriv (deriv B) (t + τ)) :=
    ((g1''.mul g2).add (g1.mul g2')).deriv
  rw [k1, k2]
  ring

/-- product test function adapted to the characteristic rectangle `(u1,u2) × (v1,v2)` -/
def chiR (ε u1 u2 v1 v2 : ℝ) (p : ℝ × ℝ) : ℝ :=
  phi ε (u1 + 2 * ε) (u2 + (-2) * ε) (p.2 - p.1) * phi ε (v1 + 2 * ε) (v2 + (-2) * ε) (p.2 + p.1)

lemma chiR_ne_zero {ε u1 u2 v1 v2 : ℝ} (hε : 0 < ε) (hu : u1 + 4 * ε ≤ u2) (hv : v1 + 4 * ε ≤ v2)
    {p : ℝ × ℝ} (hp : chiR ε u1 u2 v1 v2 p ≠ 0) :
    u1 + ε < p.2 - p.1 ∧ p.2 - p.1 < u2 - ε ∧ v1 + ε < p.2 + p.1 ∧ p.2 + p.1 < v2 - ε := by
  unfold chiR at hp
  have h1 : phi ε (u1 + 2 * ε) (u2 + (-2) * ε) (p.2 - p.1) ≠ 0 := fun h => hp (by rw [h]; ring)
  have h2 : phi ε (v1 + 2 * ε) (v2 + (-2) * ε) (p.2 + p.1) ≠ 0 := fun h => hp (by rw [h]; ring)
  have hab1 : u1 + 2 * ε ≤ u2 + (-2) * ε := by linarith
  have hab2 : v1 + 2 * ε ≤ v2 + (-2) * ε := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h; exact h1 (phi_eq_zero_left hε hab1 (by linarith))
  · by_contra h; exact h1 (phi_eq_zero_right hε hab1 (by linarith))
  · by_contra h; exact h2 (phi_eq_zero_left hε hab2 (by linarith))
  · by_contra h; exact h2 (phi_eq_zero_right hε hab2 (by linarith))

lemma chiR_test {ε u1 u2 v1 v2 : ℝ} (hε : 0 < ε) (hu : u1 + 4 * ε ≤ u2) (hv : v1 + 4 * ε ≤ v2) :
    IsTestFunction (chiR ε u1 u2 v1 v2) ∧
    tsupport (chiR ε u1 u2 v1 v2) ⊆ {p : ℝ × ℝ | u1 + ε ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ u2 - ε ∧
      v1 + ε ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ v2 - ε} := by
  have hC : IsClosed {p : ℝ × ℝ | u1 + ε ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ u2 - ε ∧
      v1 + ε ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ v2 - ε} := by
    have c1 : Continuous fun p : ℝ × ℝ => p.2 - p.1 := by fun_prop
    have c2 : Continuous fun p : ℝ × ℝ => p.2 + p.1 := by fun_prop
    exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
      ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const)))
  have hsupp : tsupport (chiR ε u1 u2 v1 v2) ⊆ {p : ℝ × ℝ | u1 + ε ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ u2 - ε ∧
      v1 + ε ≤ p.2 + p.1 ∧ p.2 + p.1 ≤ v2 - ε} := by
    apply closure_minimal _ hC
    intro p hp
    obtain ⟨a, b, c, d⟩ := chiR_ne_zero hε hu hv hp
    exact ⟨a.le, b.le, c.le, d.le⟩
  refine ⟨⟨?_, ?_⟩, hsupp⟩
  · unfold chiR
    have c1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - p.1 := by fun_prop
    have c2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 := by fun_prop
    exact ((phi_contDiff hε (u1 + 2 * ε) (u2 + (-2) * ε)).comp c1).mul
      ((phi_contDiff hε (v1 + 2 * ε) (v2 + (-2) * ε)).comp c2)
  · apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc
      (s := Set.Icc ((v1 - u2) / 2) ((v2 - u1) / 2)) (t := Set.Icc ((u1 + v1) / 2) ((u2 + v2) / 2)))
    intro p hp
    by_contra hne
    obtain ⟨a, b, c, d⟩ := chiR_ne_zero hε hu hv hne
    apply hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

lemma int4 {f1 f2 f3 f4 : ℝ × ℝ → ℝ} (i1 : Integrable f1) (i2 : Integrable f2)
    (i3 : Integrable f3) (i4 : Integrable f4) :
    ∫ x, (f1 x - f2 x - f3 x + f4 x) = (∫ x, f1 x) - (∫ x, f2 x) - (∫ x, f3 x) + ∫ x, f4 x := by
  have h1 := integral_add ((i1.sub i2).sub i3) i4
  have h2 := integral_sub (i1.sub i2) i3
  have h3 := integral_sub i1 i2
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
  rw [h1, h2, h3]

lemma rect_identity (q : ℝ → ℝ) (hq : Continuous q) (W : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hweak : ∀ χ, IsTestFunction χ → tsupport χ ⊆ U → ∫ p, W p * schrodingerOp q χ p = 0)
    (u1 u2 v1 v2 : ℝ) (hu : u1 < u2) (hv : v1 < v2)
    (hrect : ∀ p : ℝ × ℝ, u1 < p.2 - p.1 → p.2 - p.1 < u2 → v1 < p.2 + p.1 → p.2 + p.1 < v2 → p ∈ U)
    (hm : AEStronglyMeasurable (fun x => W (cvL x)) volume)
    (M : ℝ) (hM : ∀ x : ℝ × ℝ, x.1 ∈ Set.Icc u1 u2 → x.2 ∈ Set.Icc v1 v2 → |W (cvL x)| ≤ M)
    (h11 : ContinuousAt (fun x => W (cvL x)) (u1, v1))
    (h12 : ContinuousAt (fun x => W (cvL x)) (u1, v2))
    (h21 : ContinuousAt (fun x => W (cvL x)) (u2, v1))
    (h22 : ContinuousAt (fun x => W (cvL x)) (u2, v2)) :
    W (cvL (u2, v2)) - W (cvL (u2, v1)) - W (cvL (u1, v2)) + W (cvL (u1, v1)) =
      -(1 / 4) * ∫ x in Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2, q ((x.2 - x.1) / 2) * W (cvL x) := by
  set Wh : ℝ × ℝ → ℝ := fun x => W (cvL x) with hWh
  set qh : ℝ × ℝ → ℝ := fun x => q ((x.2 - x.1) / 2) with hqh
  have hqhc : Continuous qh := by simp only [hqh]; fun_prop
  set ε0 : ℝ := min ((u2 - u1) / 4) ((v2 - v1) / 4) with hε0
  have hε0pos : 0 < ε0 := lt_min (by linarith) (by linarith)
  -- the four corner limits
  have a11 := ai_limit Wh hm u1 v1 h11 2 2
  have a12 := ai_limit Wh hm u1 v2 h12 2 (-2)
  have a21 := ai_limit Wh hm u2 v1 h21 (-2) 2
  have a22 := ai_limit Wh hm u2 v2 h22 (-2) (-2)
  set D : ℝ → ℝ × ℝ → ℝ := fun ε x =>
    (rho ε (x.1 - (u1 + 2 * ε)) - rho ε (x.1 - (u2 + (-2) * ε))) *
    (rho ε (x.2 - (v1 + 2 * ε)) - rho ε (x.2 - (v2 + (-2) * ε))) with hD
  set P : ℝ → ℝ × ℝ → ℝ := fun ε x =>
    phi ε (u1 + 2 * ε) (u2 + (-2) * ε) x.1 * phi ε (v1 + 2 * ε) (v2 + (-2) * ε) x.2 with hP
  -- the derivative term
  have hT1 : (∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (fun x => Wh x * D ε x)) ∧
      Tendsto (fun ε => ∫ x, Wh x * D ε x) (𝓝[>] 0)
        (𝓝 (Wh (u1, v1) - Wh (u1, v2) - Wh (u2, v1) + Wh (u2, v2))) := by
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (fun x => Wh x * D ε x) ∧
        (∫ x, Wh x * D ε x) =
        (∫ x, Wh x * (rho ε (x.1 - (u1 + 2 * ε)) * rho ε (x.2 - (v1 + 2 * ε))))
        - (∫ x, Wh x * (rho ε (x.1 - (u1 + 2 * ε)) * rho ε (x.2 - (v2 + (-2) * ε))))
        - (∫ x, Wh x * (rho ε (x.1 - (u2 + (-2) * ε)) * rho ε (x.2 - (v1 + 2 * ε))))
        + (∫ x, Wh x * (rho ε (x.1 - (u2 + (-2) * ε)) * rho ε (x.2 - (v2 + (-2) * ε)))) := by
      filter_upwards [a11.1, a12.1, a21.1, a22.1] with ε i1 i2 i3 i4
      have e : (fun x => Wh x * D ε x) = fun x =>
          Wh x * (rho ε (x.1 - (u1 + 2 * ε)) * rho ε (x.2 - (v1 + 2 * ε)))
          - Wh x * (rho ε (x.1 - (u1 + 2 * ε)) * rho ε (x.2 - (v2 + (-2) * ε)))
          - Wh x * (rho ε (x.1 - (u2 + (-2) * ε)) * rho ε (x.2 - (v1 + 2 * ε)))
          + Wh x * (rho ε (x.1 - (u2 + (-2) * ε)) * rho ε (x.2 - (v2 + (-2) * ε))) := by
        funext x; simp only [hD]; ring
      rw [e]
      exact ⟨((i1.sub i2).sub i3).add i4, int4 i1 i2 i3 i4⟩
    refine ⟨hev.mono fun ε h => h.1, ?_⟩
    have hlim := ((a11.2.sub a12.2).sub a21.2).add a22.2
    refine hlim.congr' ?_
    filter_upwards [hev] with ε h
    rw [h.2]
  -- the potential term
  have hT2 : (∀ᶠ ε in 𝓝[>] (0:ℝ), Integrable (fun x => qh x * Wh x * P ε x)) ∧
      Tendsto (fun ε => ∫ x, qh x * Wh x * P ε x) (𝓝[>] 0)
        (𝓝 (∫ x in Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2, qh x * Wh x)) := by
    have hK : IsCompact (Set.Icc u1 u2 ×ˢ Set.Icc v1 v2) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Q, hQ⟩ := hK.exists_bound_of_continuousOn hqhc.continuousOn
    set B : ℝ × ℝ → ℝ := (Set.Icc u1 u2 ×ˢ Set.Icc v1 v2).indicator (fun _ => Q * M) with hB
    have hBi : Integrable B := by
      rw [hB, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      exact integrableOn_const hK.measure_lt_top.ne
    have hPc : ∀ ε, 0 < ε → Continuous (P ε) := by
      intro ε hε
      have := (phi_contDiff hε (u1 + 2 * ε) (u2 + (-2) * ε)).continuous
      have := (phi_contDiff hε (v1 + 2 * ε) (v2 + (-2) * ε)).continuous
      simp only [hP]; fun_prop
    have hmeas : ∀ ε, 0 < ε → AEStronglyMeasurable (fun x => qh x * Wh x * P ε x) volume :=
      fun ε hε => (hqhc.aestronglyMeasurable.mul hm).mul (hPc ε hε).aestronglyMeasurable
    have hzero : ∀ ε, 0 < ε → ε < ε0 → ∀ x : ℝ × ℝ,
        x ∉ Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2 → P ε x = 0 := by
      intro ε hε hεl x hx
      have hab1 : u1 + 2 * ε ≤ u2 + (-2) * ε := by
        have := min_le_left ((u2 - u1) / 4) ((v2 - v1) / 4); linarith
      have hab2 : v1 + 2 * ε ≤ v2 + (-2) * ε := by
        have := min_le_right ((u2 - u1) / 4) ((v2 - v1) / 4); linarith
      simp only [Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hx
      simp only [hP]
      rcases hx with (h | h) | (h | h)
      · rw [phi_eq_zero_left hε hab1 (by linarith)]; ring
      · rw [phi_eq_zero_right hε hab1 (by linarith)]; ring
      · rw [phi_eq_zero_left hε hab2 (by linarith)]; ring
      · rw [phi_eq_zero_right hε hab2 (by linarith)]; ring
    have hbound : ∀ ε, 0 < ε → ε < ε0 → ∀ x, ‖qh x * Wh x * P ε x‖ ≤ B x := by
      intro ε hε hεl x
      by_cases hx : x ∈ Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2
      · have hx' : x ∈ Set.Icc u1 u2 ×ˢ Set.Icc v1 v2 :=
          ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩
        rw [hB, Set.indicator_of_mem hx']
        have e1 : |qh x| ≤ Q := by have := hQ x hx'; rwa [Real.norm_eq_abs] at this
        have e2 : |Wh x| ≤ M := hM x hx'.1 hx'.2
        have e3 : |P ε x| ≤ 1 := by
          simp only [hP]; rw [abs_mul]
          have := phi_abs_le hε (u1 + 2 * ε) (u2 + (-2) * ε) x.1
          have := phi_abs_le hε (v1 + 2 * ε) (v2 + (-2) * ε) x.2
          nlinarith [abs_nonneg (phi ε (u1 + 2 * ε) (u2 + (-2) * ε) x.1),
            abs_nonneg (phi ε (v1 + 2 * ε) (v2 + (-2) * ε) x.2)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) e1
        calc |qh x| * |Wh x| * |P ε x| ≤ Q * M * 1 := by
              apply mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) hQ0) e3 (abs_nonneg _)
              exact mul_nonneg hQ0 (le_trans (abs_nonneg _) e2)
          _ = Q * M := by ring
      · rw [hzero ε hε hεl x hx]; simp only [mul_zero, norm_zero]
        rw [hB]
        by_cases hx2 : x ∈ Set.Icc u1 u2 ×ˢ Set.Icc v1 v2
        · rw [Set.indicator_of_mem hx2]
          have e1 : |qh x| ≤ Q := by have := hQ x hx2; rwa [Real.norm_eq_abs] at this
          have e2 : |Wh x| ≤ M := hM x hx2.1 hx2.2
          exact mul_nonneg (le_trans (abs_nonneg _) e1) (le_trans (abs_nonneg _) e2)
        · rw [Set.indicator_of_notMem hx2]
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < ε0 := Ioo_mem_nhdsGT hε0pos
    refine ⟨hev.mono fun ε h => Integrable.mono' hBi (hmeas ε h.1) (Eventually.of_forall
      (hbound ε h.1 h.2)), ?_⟩
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hBi ?_
    · exact hev.mono fun ε h => hmeas ε h.1
    · exact hev.mono fun ε h => Eventually.of_forall (hbound ε h.1 h.2)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2
      · rw [Set.indicator_of_mem hx]
        apply tendsto_const_nhds.congr'
        have hpos : 0 < min ((x.1 - u1) / 3) ((u2 - x.1) / 3) := lt_min (by linarith [hx.1.1])
          (by linarith [hx.1.2])
        have hpos2 : 0 < min ((x.2 - v1) / 3) ((v2 - x.2) / 3) := lt_min (by linarith [hx.2.1])
          (by linarith [hx.2.2])
        filter_upwards [Ioo_mem_nhdsGT hpos, Ioo_mem_nhdsGT hpos2] with ε he1 he2
        have := min_le_left ((x.1 - u1) / 3) ((u2 - x.1) / 3)
        have := min_le_right ((x.1 - u1) / 3) ((u2 - x.1) / 3)
        have := min_le_left ((x.2 - v1) / 3) ((v2 - x.2) / 3)
        have := min_le_right ((x.2 - v1) / 3) ((v2 - x.2) / 3)
        have e1 : phi ε (u1 + 2 * ε) (u2 + (-2) * ε) x.1 = 1 :=
          phi_eq_one he1.1 (by linarith [he1.2]) (by linarith [he1.2])
        have e2 : phi ε (v1 + 2 * ε) (v2 + (-2) * ε) x.2 = 1 :=
          phi_eq_one he2.1 (by linarith [he2.2]) (by linarith [he2.2])
        simp only [hP, e1, e2]; ring
      · rw [Set.indicator_of_notMem hx]
        apply tendsto_const_nhds.congr'
        filter_upwards [hev] with ε h
        rw [hzero ε h.1 h.2 x hx]; ring
  -- the weak equation
  have hsum : ∀ᶠ ε in 𝓝[>] (0:ℝ), 4 * (∫ x, Wh x * D ε x) + (∫ x, qh x * Wh x * P ε x) = 0 := by
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < ε0 := Ioo_mem_nhdsGT hε0pos
    filter_upwards [hev, hT1.1, hT2.1] with ε hε i1 i2
    obtain ⟨hε, hεl⟩ := hε
    have hu' : u1 + 4 * ε ≤ u2 := by
      have := min_le_left ((u2 - u1) / 4) ((v2 - v1) / 4); linarith
    have hv' : v1 + 4 * ε ≤ v2 := by
      have := min_le_right ((u2 - u1) / 4) ((v2 - v1) / 4); linarith
    obtain ⟨htest, hts⟩ := chiR_test hε hu' hv'
    have hsU : tsupport (chiR ε u1 u2 v1 v2) ⊆ U := by
      intro p hp
      obtain ⟨a, b, c, d⟩ := hts hp
      exact hrect p (by linarith) (by linarith) (by linarith) (by linarith)
    have hw := integral_comp_cvL_eq_zero _ (hweak _ htest hsU)
    have hop : ∀ x : ℝ × ℝ, W (cvL x) * schrodingerOp q (chiR ε u1 u2 v1 v2) (cvL x)
        = 4 * (Wh x * D ε x) + qh x * Wh x * P ε x := by
      intro x
      have h := op_formula q (phi ε (u1 + 2 * ε) (u2 + (-2) * ε)) (phi ε (v1 + 2 * ε) (v2 + (-2) * ε))
        (phi_contDiff hε _ _) (phi_contDiff hε _ _) (cvL x).1 (cvL x).2
      have hc : chiR ε u1 u2 v1 v2 = fun p : ℝ × ℝ => phi ε (u1 + 2 * ε) (u2 + (-2) * ε) (p.2 - p.1) *
          phi ε (v1 + 2 * ε) (v2 + (-2) * ε) (p.2 + p.1) := rfl
      rw [hc, show cvL x = ((cvL x).1, (cvL x).2) from rfl, h, cvL_sub, cvL_add,
        phi_deriv hε, phi_deriv hε]
      simp only [hWh, hqh, hD, hP, cvL_apply]
      ring
    simp_rw [hop] at hw
    rw [integral_add (i1.const_mul 4) i2, integral_const_mul] at hw
    exact hw
  have hlim := (hT1.2.const_mul 4).add hT2.2
  have hlim0 : Tendsto (fun ε => 4 * (∫ x, Wh x * D ε x) + (∫ x, qh x * Wh x * P ε x)) (𝓝[>] 0)
      (𝓝 0) := tendsto_const_nhds.congr' (hsum.mono fun ε h => h.symm)
  have heq := tendsto_nhds_unique hlim hlim0
  have e2 : (∫ x in Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2, q ((x.2 - x.1) / 2) * W (cvL x))
      = ∫ x in Set.Ioo u1 u2 ×ˢ Set.Ioo v1 v2, qh x * Wh x := rfl
  rw [e2]
  simp only [hWh] at heq ⊢
  linarith



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

/-! ## Partial derivatives of test functions -/

/-- partial derivative in `t` (second coordinate) -/
def dT (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => χ (p.1, t)) p.2
/-- partial derivative in `τ` (first coordinate) -/
def dS (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun τ => χ (τ, p.2)) p.1

lemma schrodingerOp_eq (q : ℝ → ℝ) (χ : ℝ × ℝ → ℝ) :
    schrodingerOp q χ = fun p => dT (dT χ) p - dS (dS χ) p + q p.1 * χ p := rfl

lemma hasDerivAt_slice_t {χ : ℝ × ℝ → ℝ} (hχ : Differentiable ℝ χ) (p : ℝ × ℝ) :
    HasDerivAt (fun t => χ (p.1, t)) (fderiv ℝ χ p (0, 1)) p.2 := by
  have h1 : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0:ℝ), (1:ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasFDerivAt χ (fderiv ℝ χ p) (p.1, p.2) := (hχ p).hasFDerivAt
  exact h2.comp_hasDerivAt p.2 h1

lemma hasDerivAt_slice_s {χ : ℝ × ℝ → ℝ} (hχ : Differentiable ℝ χ) (p : ℝ × ℝ) :
    HasDerivAt (fun τ => χ (τ, p.2)) (fderiv ℝ χ p (1, 0)) p.1 := by
  have h1 : HasDerivAt (fun τ : ℝ => ((τ, p.2) : ℝ × ℝ)) ((1:ℝ), (0:ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasFDerivAt χ (fderiv ℝ χ p) (p.1, p.2) := (hχ p).hasFDerivAt
  exact h2.comp_hasDerivAt p.1 h1

lemma dT_eq {χ : ℝ × ℝ → ℝ} (hχ : Differentiable ℝ χ) : dT χ = fun p => fderiv ℝ χ p (0, 1) :=
  funext fun p => (hasDerivAt_slice_t hχ p).deriv

lemma dS_eq {χ : ℝ × ℝ → ℝ} (hχ : Differentiable ℝ χ) : dS χ = fun p => fderiv ℝ χ p (1, 0) :=
  funext fun p => (hasDerivAt_slice_s hχ p).deriv

lemma test_dT {χ : ℝ × ℝ → ℝ} (h : IsTestFunction χ) :
    IsTestFunction (dT χ) ∧ tsupport (dT χ) ⊆ tsupport χ := by
  have hd : Differentiable ℝ χ := h.1.differentiable (by simp)
  rw [dT_eq hd]
  refine ⟨⟨?_, h.2.fderiv_apply (𝕜 := ℝ) ((0:ℝ), (1:ℝ))⟩, tsupport_fderiv_apply_subset ℝ _⟩
  exact (contDiff_infty_iff_fderiv.1 h.1).2.clm_apply contDiff_const

lemma test_dS {χ : ℝ × ℝ → ℝ} (h : IsTestFunction χ) :
    IsTestFunction (dS χ) ∧ tsupport (dS χ) ⊆ tsupport χ := by
  have hd : Differentiable ℝ χ := h.1.differentiable (by simp)
  rw [dS_eq hd]
  refine ⟨⟨?_, h.2.fderiv_apply (𝕜 := ℝ) ((1:ℝ), (0:ℝ))⟩, tsupport_fderiv_apply_subset ℝ _⟩
  exact (contDiff_infty_iff_fderiv.1 h.1).2.clm_apply contDiff_const

lemma op_cont {q : ℝ → ℝ} (hq : Continuous q) {χ : ℝ × ℝ → ℝ} (h : IsTestFunction χ) :
    Continuous (schrodingerOp q χ) ∧ HasCompactSupport (schrodingerOp q χ) := by
  have a1 := (test_dT (test_dT h).1).1
  have a2 := (test_dS (test_dS h).1).1
  rw [schrodingerOp_eq]
  refine ⟨(a1.1.continuous.sub a2.1.continuous).add ((hq.comp continuous_fst).mul h.1.continuous), ?_⟩
  exact (a1.2.sub a2.2).add h.2.mul_left

lemma eventually_zero_dT {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ∀ᶠ p' in 𝓝 p, χ p' = 0) :
    ∀ᶠ p' in 𝓝 p, dT χ p' = 0 := by
  filter_upwards [h.eventually_nhds] with p' hp'
  have hc : Tendsto (fun t : ℝ => ((p'.1, t) : ℝ × ℝ)) (𝓝 p'.2) (𝓝 p') :=
    (continuous_const.prodMk continuous_id).tendsto p'.2
  have : (fun t => χ (p'.1, t)) =ᶠ[𝓝 p'.2] fun _ => (0:ℝ) := hc.eventually hp'
  unfold dT; rw [this.deriv_eq]; simp

lemma eventually_zero_dS {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ∀ᶠ p' in 𝓝 p, χ p' = 0) :
    ∀ᶠ p' in 𝓝 p, dS χ p' = 0 := by
  filter_upwards [h.eventually_nhds] with p' hp'
  have hc : Tendsto (fun τ : ℝ => ((τ, p'.2) : ℝ × ℝ)) (𝓝 p'.1) (𝓝 p') :=
    (continuous_id.prodMk continuous_const).tendsto p'.1
  have : (fun τ => χ (τ, p'.2)) =ᶠ[𝓝 p'.1] fun _ => (0:ℝ) := hc.eventually hp'
  unfold dS; rw [this.deriv_eq]; simp

lemma op_eq_zero_of (q : ℝ → ℝ) {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ∀ᶠ p' in 𝓝 p, χ p' = 0) :
    schrodingerOp q χ p = 0 := by
  rw [schrodingerOp_eq]
  simp only
  rw [(eventually_zero_dT (eventually_zero_dT h)).self_of_nhds,
    (eventually_zero_dS (eventually_zero_dS h)).self_of_nhds, h.self_of_nhds]
  ring

/-- a compactly supported function vanishes outside a square `[-T,T]²` -/
lemma exists_square (φ : ℝ × ℝ → ℝ) (hφ : HasCompactSupport φ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ p : ℝ × ℝ, (T < |p.1| ∨ T < |p.2|) → p ∉ tsupport φ := by
  obtain ⟨T, hT⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max T 0, le_max_right _ _, fun p hp hmem => ?_⟩
  have := hT hmem
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs] at this
  rcases hp with h | h
  · linarith [le_max_left |p.1| |p.2|, le_max_left T 0]
  · linarith [le_max_right |p.1| |p.2|, le_max_left T 0]

/-! ## The partial convolution `∫ R(w) φ(τ, w - s) dw` -/

/-- `convI R φ (τ, s) = ∫ R(w) φ(τ, w - s) dw` -/
def convI (R : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ w, R w * φ (p.1, w - p.2)

lemma convI_integrable {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (p : ℝ × ℝ) : Integrable (fun w => R w * φ (p.1, w - p.2)) := by
  obtain ⟨T, hT0, hT⟩ := exists_square φ hφ.2
  apply Continuous.integrable_of_hasCompactSupport (hR.mul (hφ.1.continuous.comp (by fun_prop)))
  apply HasCompactSupport.intro (isCompact_Icc (a := p.2 - T) (b := p.2 + T))
  intro w hw
  have : T < |w - p.2| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h0 : φ (p.1, w - p.2) = 0 := image_eq_zero_of_notMem_tsupport (hT _ (Or.inr this))
  simp [h0]

lemma convI_hasDerivAt_s {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (τ s : ℝ) : HasDerivAt (fun τ' => convI R φ (τ', s)) (convI R (dS φ) (τ, s)) τ := by
  obtain ⟨T, hT0, hT⟩ := exists_square φ hφ.2
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hdS := test_dS hφ
  obtain ⟨C1, hC1⟩ := hdS.1.1.continuous.bounded_above_of_compact_support hdS.1.2
  obtain ⟨CR, hCR⟩ := (isCompact_Icc (a := s - T) (b := s + T)).exists_bound_of_continuousOn
    hR.continuousOn
  set bound : ℝ → ℝ := (Set.Icc (s - T) (s + T)).indicator (fun _ => CR * C1) with hbound
  have hbi : Integrable bound := by
    rw [hbound, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := τ)
    (F := fun τ' w => R w * φ (τ', w - s)) (F' := fun τ' w => R w * dS φ (τ', w - s))
    (bound := bound) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun τ' => (convI_integrable hR hφ (τ', s)).aestronglyMeasurable)
    (convI_integrable hR hφ (τ, s))
    ((convI_integrable hR hdS.1 (τ, s)).aestronglyMeasurable)
    (Eventually.of_forall fun w τ' _ => by
      by_cases hw : w ∈ Set.Icc (s - T) (s + T)
      · rw [hbound, Set.indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
        have e1 := hCR w hw
        have e2 := hC1 (τ', w - s)
        rw [Real.norm_eq_abs] at e1 e2
        exact mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
      · rw [hbound, Set.indicator_of_notMem hw]
        have : T < |w - s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
          rcases hw with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have h0 : dS φ (τ', w - s) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hT _ (Or.inr this) (hdS.2 hm))
        simp [h0])
    hbi
    (Eventually.of_forall fun w τ' _ => by
      have := (hasDerivAt_slice_s hd (τ', w - s)).const_mul (R w)
      rw [dS_eq hd]
      exact this)
  exact key.2

lemma convI_hasDerivAt_t {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (τ s : ℝ) : HasDerivAt (fun s' => convI R φ (τ, s')) (-convI R (dT φ) (τ, s)) s := by
  obtain ⟨T, hT0, hT⟩ := exists_square φ hφ.2
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hdT := test_dT hφ
  obtain ⟨C1, hC1⟩ := hdT.1.1.continuous.bounded_above_of_compact_support hdT.1.2
  obtain ⟨CR, hCR⟩ := (isCompact_Icc (a := s - 1 - T) (b := s + 1 + T)).exists_bound_of_continuousOn
    hR.continuousOn
  set bound : ℝ → ℝ := (Set.Icc (s - 1 - T) (s + 1 + T)).indicator (fun _ => CR * C1) with hbound
  have hbi : Integrable bound := by
    rw [hbound, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s)
    (F := fun s' w => R w * φ (τ, w - s')) (F' := fun s' w => R w * (-dT φ (τ, w - s')))
    (bound := bound) (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos)
    (Eventually.of_forall fun s' => (convI_integrable hR hφ (τ, s')).aestronglyMeasurable)
    (convI_integrable hR hφ (τ, s))
    ((convI_integrable hR hdT.1 (τ, s)).neg.aestronglyMeasurable.congr
      (Eventually.of_forall fun w => by simp))
    (Eventually.of_forall fun w s' hs' => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      by_cases hw : w ∈ Set.Icc (s - 1 - T) (s + 1 + T)
      · rw [hbound, Set.indicator_of_mem hw, Real.norm_eq_abs, abs_mul, abs_neg]
        have e1 := hCR w hw
        have e2 := hC1 (τ, w - s')
        rw [Real.norm_eq_abs] at e1 e2
        exact mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
      · rw [hbound, Set.indicator_of_notMem hw]
        have : T < |w - s'| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
          rcases hw with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have h0 : dT φ (τ, w - s') = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hT _ (Or.inr this) (hdT.2 hm))
        simp [h0])
    hbi
    (Eventually.of_forall fun w s' _ => by
      have h1 : HasDerivAt (fun s' : ℝ => w - s') (-1) s' := by
        simpa using (hasDerivAt_id s').const_sub w
      have h2 : HasDerivAt (fun t => φ (τ, t)) (fderiv ℝ φ (τ, w - s') (0, 1)) (w - s') :=
        hasDerivAt_slice_t hd (τ, w - s')
      have h3 : HasDerivAt (fun s' => φ (τ, w - s')) (fderiv ℝ φ (τ, w - s') (0, 1) * (-1)) s' :=
        h2.comp s' h1
      have := h3.const_mul (R w)
      have e : dT φ (τ, w - s') = fderiv ℝ φ (τ, w - s') (0, 1) := by rw [dT_eq hd]
      rw [e]
      have e2 : R w * -fderiv ℝ φ (τ, w - s') (0, 1) = R w * (fderiv ℝ φ (τ, w - s') (0, 1) * -1) := by
        ring
      rw [e2]; exact this)
  have e : ∫ w, R w * (-dT φ (τ, w - s)) = -convI R (dT φ) (τ, s) := by
    unfold convI
    rw [← integral_neg]
    congr 1; funext w; ring
  rw [← e]
  exact key.2

lemma convI_dT2 {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (p : ℝ × ℝ) : dT (dT (convI R φ)) p = convI R (dT (dT φ)) p := by
  have h1 : (fun t => dT (convI R φ) (p.1, t)) = fun t => -convI R (dT φ) (p.1, t) := by
    funext t
    exact (convI_hasDerivAt_t hR hφ p.1 t).deriv
  have h2 : HasDerivAt (fun t => -convI R (dT φ) (p.1, t)) (-(-convI R (dT (dT φ)) (p.1, p.2))) p.2 :=
    (convI_hasDerivAt_t hR (test_dT hφ).1 p.1 p.2).neg
  calc dT (dT (convI R φ)) p = deriv (fun t => dT (convI R φ) (p.1, t)) p.2 := rfl
    _ = deriv (fun t => -convI R (dT φ) (p.1, t)) p.2 := by rw [h1]
    _ = convI R (dT (dT φ)) p := by rw [h2.deriv, neg_neg]

lemma convI_dS2 {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ)
    (p : ℝ × ℝ) : dS (dS (convI R φ)) p = convI R (dS (dS φ)) p := by
  have h1 : (fun τ => dS (convI R φ) (τ, p.2)) = fun τ => convI R (dS φ) (τ, p.2) := by
    funext τ
    exact (convI_hasDerivAt_s hR hφ τ p.2).deriv
  have h2 : HasDerivAt (fun τ => convI R (dS φ) (τ, p.2)) (convI R (dS (dS φ)) (p.1, p.2)) p.1 :=
    convI_hasDerivAt_s hR (test_dS hφ).1 p.1 p.2
  calc dS (dS (convI R φ)) p = deriv (fun τ => dS (convI R φ) (τ, p.2)) p.1 := rfl
    _ = deriv (fun τ => convI R (dS φ) (τ, p.2)) p.1 := by rw [h1]
    _ = convI R (dS (dS φ)) p := by rw [h2.deriv]

lemma int3 {f1 f2 f3 : ℝ → ℝ} (i1 : Integrable f1) (i2 : Integrable f2) (i3 : Integrable f3) :
    ∫ x, (f1 x - f2 x + f3 x) = (∫ x, f1 x) - (∫ x, f2 x) + ∫ x, f3 x := by
  have h1 := integral_add (i1.sub i2) i3
  have h2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at h1 h2
  rw [h1, h2]

lemma op_convI {q : ℝ → ℝ} {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ}
    (hφ : IsTestFunction φ) (p : ℝ × ℝ) :
    schrodingerOp q (convI R φ) p = convI R (schrodingerOp q φ) p := by
  have t1 := (test_dT (test_dT hφ).1).1
  have t2 := (test_dS (test_dS hφ).1).1
  have i1 := convI_integrable hR t1 p
  have i2 := convI_integrable hR t2 p
  have i3 := (convI_integrable hR hφ p).const_mul (q p.1)
  have e : convI R (schrodingerOp q φ) p = ∫ w, (R w * dT (dT φ) (p.1, w - p.2)
      - R w * dS (dS φ) (p.1, w - p.2) + q p.1 * (R w * φ (p.1, w - p.2))) := by
    unfold convI; rw [schrodingerOp_eq]; congr 1; funext w; simp only; ring
  have h := int3 i1 i2 i3
  rw [e, h, integral_const_mul, schrodingerOp_eq]
  simp only
  rw [convI_dT2 hR hφ, convI_dS2 hR hφ]
  rfl

lemma convI_contDiff {R : ℝ → ℝ} (hR : Continuous R) {φ : ℝ × ℝ → ℝ} (hφ : IsTestFunction φ) :
    ContDiff ℝ ∞ (convI R φ) := by
  obtain ⟨T, hT0, hT⟩ := exists_square φ hφ.2
  set g : ℝ → ℝ → ℝ := fun τ y => φ (τ, -y) with hg
  have hgc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry g) (Set.univ ×ˢ Set.univ) := by
    have : ContDiff ℝ ∞ (Function.uncurry g) := by
      have : Function.uncurry g = fun p : ℝ × ℝ => φ (p.1, -p.2) := by
        funext p; simp [hg, Function.uncurry]
      rw [this]
      exact hφ.1.comp (by fun_prop)
    exact this.contDiffOn
  have hgs : ∀ p : ℝ, ∀ x : ℝ, p ∈ (Set.univ : Set ℝ) → x ∉ Metric.closedBall (0:ℝ) T → g p x = 0 := by
    intro p x _ hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    show φ (p, -x) = 0
    exact image_eq_zero_of_notMem_tsupport (hT (p, -x) (Or.inr (by simp only [abs_neg]; exact hx)))
  have key := contDiffOn_convolution_right_with_param (μ := volume) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ) isOpen_univ (isCompact_closedBall (0:ℝ) T) hgs
    hR.locallyIntegrable hgc
  rw [Set.univ_prod_univ, contDiffOn_univ] at key
  convert key using 1
  funext p
  unfold convI
  rw [convolution_def]
  congr 1; funext w
  simp [hg, neg_sub]



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

lemma eventuallyEq_dT {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : dT f =ᶠ[𝓝 p] dT g := by
  filter_upwards [h.eventually_nhds] with p' hp'
  have hc : Tendsto (fun t : ℝ => ((p'.1, t) : ℝ × ℝ)) (𝓝 p'.2) (𝓝 p') :=
    (continuous_const.prodMk continuous_id).tendsto p'.2
  have : (fun t => f (p'.1, t)) =ᶠ[𝓝 p'.2] fun t => g (p'.1, t) := hc.eventually hp'
  unfold dT; exact this.deriv_eq

lemma eventuallyEq_dS {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) : dS f =ᶠ[𝓝 p] dS g := by
  filter_upwards [h.eventually_nhds] with p' hp'
  have hc : Tendsto (fun τ : ℝ => ((τ, p'.2) : ℝ × ℝ)) (𝓝 p'.1) (𝓝 p') :=
    (continuous_id.prodMk continuous_const).tendsto p'.1
  have : (fun τ => f (τ, p'.2)) =ᶠ[𝓝 p'.1] fun τ => g (τ, p'.2) := hc.eventually hp'
  unfold dS; exact this.deriv_eq

lemma op_congr (q : ℝ → ℝ) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) :
    schrodingerOp q f p = schrodingerOp q g p := by
  rw [schrodingerOp_eq, schrodingerOp_eq]
  simp only
  rw [(eventuallyEq_dT (eventuallyEq_dT h)).eq_of_nhds, (eventuallyEq_dS (eventuallyEq_dS h)).eq_of_nhds,
    h.eq_of_nhds]

lemma op_zero_off_tsupport (q : ℝ → ℝ) {χ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∉ tsupport χ) :
    schrodingerOp q χ p = 0 :=
  op_eq_zero_of q ((notMem_tsupport_iff_eventuallyEq).1 hp)

lemma convI_eq_zero (R : ℝ → ℝ) {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ∀ w, φ (p.1, w - p.2) = 0) :
    convI R φ p = 0 := by
  unfold convI; simp [h]

/-- continuous extension of a function given on the closed cone `|s| ≤ τ` -/
def Abar (A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  A (max p.1 0, max (-(max p.1 0)) (min p.2 (max p.1 0)))

lemma Abar_continuous {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1}) :
    Continuous (Abar A) := by
  unfold Abar
  refine hA.comp_continuous (by fun_prop) (fun p => ?_)
  show |max (-(max p.1 0)) (min p.2 (max p.1 0))| ≤ max p.1 0
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [le_max_right p.1 0]) (min_le_right _ _)

lemma Abar_eq {A : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : |p.2| ≤ p.1) : Abar A p = A p := by
  have h0 : 0 ≤ p.1 := le_trans (abs_nonneg _) hp
  have h1 : max p.1 0 = p.1 := max_eq_left h0
  have h2 := abs_le.1 hp
  unfold Abar
  rw [h1, min_eq_left h2.2, max_eq_right h2.1]

lemma Abar_bdd {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1}) (τ : ℝ) :
    ∃ C, ∀ s, |Abar A (τ, s)| ≤ C := by
  set m := max τ 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hcont : ContinuousOn (fun y => A (m, y)) (Set.Icc (-m) m) := by
    refine hA.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro y hy
    show |y| ≤ m
    exact abs_le.2 hy
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s => ?_⟩
  have hs : max (-m) (min s m) ∈ Set.Icc (-m) m :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have := hC _ hs
  rw [Real.norm_eq_abs] at this
  exact this

/-- the slice computation (Fubini in `(s,t)` for fixed `τ`) -/
lemma slice_identity {R Ab ψ : ℝ → ℝ} (hR : Continuous R) (hAb : Continuous Ab)
    (hAbb : ∃ C, ∀ s, |Ab s| ≤ C) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∫ s, (Set.Ioo (-τ) τ).indicator (fun s => Ab s * ∫ w, R w * ψ (w - s)) s
      = ∫ t, (∫ s in (-τ)..τ, Ab s * R (s + t)) * ψ t := by
  obtain ⟨CA, hCA⟩ := hAbb
  obtain ⟨T, hT⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hψz : ∀ t, T < |t| → ψ t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hT hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  obtain ⟨Cψ, hCψ⟩ := hψ.bounded_above_of_compact_support hψc
  obtain ⟨CR, hCR⟩ := (isCompact_Icc (a := -τ - |T|) (b := τ + |T|)).exists_bound_of_continuousOn
    hR.continuousOn
  set f : ℝ × ℝ → ℝ := fun x => (Set.Ioo (-τ) τ).indicator Ab x.1 * R (x.2 + x.1) * ψ x.2 with hf
  have hfm : AEStronglyMeasurable f (volume.prod volume) := by
    have h1 : Measurable fun x : ℝ × ℝ => (Set.Ioo (-τ) τ).indicator Ab x.1 :=
      (hAb.measurable.indicator measurableSet_Ioo).comp measurable_fst
    have h2 : Measurable fun x : ℝ × ℝ => R (x.2 + x.1) := hR.measurable.comp (by fun_prop)
    have h3 : Measurable fun x : ℝ × ℝ => ψ x.2 := hψ.measurable.comp measurable_snd
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  set B : ℝ × ℝ → ℝ := fun x => (Set.Icc (-τ) τ).indicator (fun _ => CA * CR) x.1 *
    (Set.Icc (-|T|) |T|).indicator (fun _ => Cψ) x.2 with hB
  have hBi : Integrable B (volume.prod volume) := by
    have i1 : Integrable ((Set.Icc (-τ) τ).indicator (fun _ : ℝ => CA * CR)) := by
      rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const (by simp)
    have i2 : Integrable ((Set.Icc (-|T|) |T|).indicator (fun _ : ℝ => Cψ)) := by
      rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const (by simp)
    exact i1.mul_prod i2
  have hfb : ∀ x, ‖f x‖ ≤ B x := by
    intro x
    simp only [hf, hB, Real.norm_eq_abs]
    by_cases h1 : x.1 ∈ Set.Ioo (-τ) τ
    · by_cases h2 : |x.2| ≤ |T|
      · have hx2 : x.2 ∈ Set.Icc (-|T|) |T| := abs_le.1 h2
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.Ioo_subset_Icc_self h1),
          Set.indicator_of_mem hx2, abs_mul, abs_mul]
        have e1 := hCA x.1
        have hmem : x.2 + x.1 ∈ Set.Icc (-τ - |T|) (τ + |T|) := by
          constructor <;> linarith [h1.1, h1.2, hx2.1, hx2.2]
        have e2 := hCR _ hmem
        have e3 := hCψ x.2
        rw [Real.norm_eq_abs] at e2 e3
        have hCA0 : 0 ≤ CA := le_trans (abs_nonneg _) e1
        have hCR0 : 0 ≤ CR := le_trans (abs_nonneg _) e2
        exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) hCA0) e3 (abs_nonneg _)
          (mul_nonneg hCA0 hCR0)
      · have : ψ x.2 = 0 := hψz _ (by have := le_abs_self T; linarith)
        rw [this, mul_zero, abs_zero]
        apply mul_nonneg
        · by_cases h : x.1 ∈ Set.Icc (-τ) τ
          · rw [Set.indicator_of_mem h]
            exact mul_nonneg (le_trans (abs_nonneg _) (hCA 0)) (le_trans (norm_nonneg _) (hCR (-τ)
              ⟨by linarith [abs_nonneg T], by linarith [abs_nonneg T]⟩))
          · rw [Set.indicator_of_notMem h]
        · by_cases h : x.2 ∈ Set.Icc (-|T|) |T|
          · rw [Set.indicator_of_mem h]; exact le_trans (norm_nonneg _) (hCψ 0)
          · rw [Set.indicator_of_notMem h]
    · rw [Set.indicator_of_notMem h1, zero_mul, zero_mul, abs_zero]
      apply mul_nonneg
      · by_cases h : x.1 ∈ Set.Icc (-τ) τ
        · rw [Set.indicator_of_mem h]
          exact mul_nonneg (le_trans (abs_nonneg _) (hCA 0)) (le_trans (norm_nonneg _) (hCR (-τ)
            ⟨by linarith [abs_nonneg T], by linarith [abs_nonneg T]⟩))
        · rw [Set.indicator_of_notMem h]
      · by_cases h : x.2 ∈ Set.Icc (-|T|) |T|
        · rw [Set.indicator_of_mem h]; exact le_trans (norm_nonneg _) (hCψ 0)
        · rw [Set.indicator_of_notMem h]
  have hfi : Integrable f (volume.prod volume) := Integrable.mono' hBi hfm (Eventually.of_forall hfb)
  have step1 : ∀ s, (Set.Ioo (-τ) τ).indicator (fun s => Ab s * ∫ w, R w * ψ (w - s)) s
      = ∫ t, f (s, t) := by
    intro s
    have e : ∫ w, R w * ψ (w - s) = ∫ t, R (t + s) * ψ t := by
      rw [← integral_add_right_eq_self (fun w => R w * ψ (w - s)) s]
      simp
    rw [Set.indicator_mul_left, e, ← integral_const_mul]
    congr 1; funext t; simp only [hf]; ring
  simp_rw [step1]
  have hswap := integral_integral_swap (f := fun s t => f (s, t)) (μ := volume) (ν := volume) hfi
  rw [hswap]
  congr 1; funext t
  simp only [hf]
  rw [integral_mul_const]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1; funext s
  rw [Set.indicator_mul_left, add_comm s t]



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

/-- `∫_{-τ}^{τ} A(τ,s) R(s+t) ds` with the continuous extension of `A` -/
def Iint (A : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (-p.1)..p.1, Abar A (p.1, s) * R (s + p.2)

/-- `H(τ,t) = R(t+τ) + ∫_{-τ}^{τ} A(τ,s) R(s+t) ds` -/
def Hfun (A : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := R (p.2 + p.1) + Iint A R p

lemma Iint_continuous {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1})
    {R : ℝ → ℝ} (hR : Continuous R) : Continuous (Iint A R) := by
  have hAb := Abar_continuous hA
  have hF : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => Abar A (p.1, s) * R (s + p.2)) := by
    have : Continuous (fun x : (ℝ × ℝ) × ℝ => Abar A (x.1.1, x.2) * R (x.2 + x.1.2)) := by
      fun_prop
    exact this
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF (continuous_fst : Continuous fun p : ℝ × ℝ => p.1)
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF ((continuous_fst.neg) : Continuous fun p : ℝ × ℝ => -p.1)
  have e : Iint A R = fun p => (∫ s in (0:ℝ)..p.1, Abar A (p.1, s) * R (s + p.2))
      - ∫ s in (0:ℝ)..(-p.1), Abar A (p.1, s) * R (s + p.2) := by
    funext p
    unfold Iint
    have hc : Continuous fun s => Abar A (p.1, s) * R (s + p.2) := by fun_prop
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]
  exact h1.sub h2

lemma Hfun_continuous {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1})
    {R : ℝ → ℝ} (hR : Continuous R) : Continuous (Hfun A R) := by
  unfold Hfun
  exact (hR.comp (by fun_prop)).add (Iint_continuous hA hR)

/-- **Duality**: `H` is a weak solution of the homogeneous equation on `τ > 0`. -/
lemma H_weak (q : ℝ → ℝ) (hq : Continuous q) (A : ℝ × ℝ → ℝ)
    (hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1})
    (hAw : IsDeltaFrontSolution q A {p : ℝ × ℝ | |p.2| < p.1} {p : ℝ × ℝ | 0 < p.1})
    (R : ℝ → ℝ) (hR : Continuous R) (χ : ℝ × ℝ → ℝ) (hχ : IsTestFunction χ)
    (hχs : tsupport χ ⊆ {p : ℝ × ℝ | 0 < p.1}) :
    ∫ p, Hfun A R p * schrodingerOp q χ p = 0 := by
  obtain ⟨T, hT0, hT⟩ := exists_square χ hχ.2
  set L := schrodingerOp q χ with hL
  obtain ⟨hLc, hLs⟩ := op_cont hq hχ
  set P1 := Prod.fst '' tsupport χ with hP1
  have hP1c : IsCompact P1 := hχ.2.isCompact.image continuous_fst
  have hP1pos : ∀ τ ∈ P1, 0 < τ := by rintro τ ⟨p, hp, rfl⟩; exact hχs hp
  have hP1T : ∀ τ ∈ P1, |τ| ≤ T := by
    rintro τ ⟨p, hp, rfl⟩; by_contra h; exact hT p (Or.inl (not_le.1 h)) hp
  have hnot : ∀ p : ℝ × ℝ, p.1 ∉ P1 → p ∉ tsupport χ := fun p h hp => h ⟨p, hp, rfl⟩
  let θb : ContDiffBump (0:ℝ) := ⟨T + 2, T + 3, by linarith, by linarith⟩
  set χh : ℝ × ℝ → ℝ := fun p => θb p.2 * convI R χ p with hχh
  have hconv := convI_contDiff hR hχ
  have hχh_zero : ∀ p : ℝ × ℝ, p.1 ∉ P1 → χh p = 0 := by
    intro p hp
    simp only [hχh]
    rw [convI_eq_zero R (fun w => image_eq_zero_of_notMem_tsupport (hnot (p.1, w - p.2) hp)),
      mul_zero]
  have hθz : ∀ x : ℝ, T + 3 ≤ |x| → θb x = 0 := by
    intro x hx
    have : x ∉ Function.support θb := by
      rw [ContDiffBump.support_eq]
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      exact hx
    simpa using this
  have hθ1 : ∀ x : ℝ, |x| ≤ T + 2 → θb x = 1 := by
    intro x hx
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx
  have hKc : IsClosed (P1 ×ˢ Set.Icc (-(T + 3)) (T + 3)) := hP1c.isClosed.prod isClosed_Icc
  have hK : IsCompact (P1 ×ˢ Set.Icc (-(T + 3)) (T + 3)) := hP1c.prod isCompact_Icc
  have hsub : Function.support χh ⊆ P1 ×ˢ Set.Icc (-(T + 3)) (T + 3) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h; exact hp (hχh_zero p h)
    · by_contra h
      apply hp
      simp only [hχh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rw [hθz p.2 ?_, zero_mul]
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  have htest : IsTestFunction χh := by
    refine ⟨(θb.contDiff.comp contDiff_snd).mul hconv, ?_⟩
    exact HasCompactSupport.intro hK (fun p hp => by
      by_contra h; exact hp (hsub h))
  have hts : tsupport χh ⊆ {p : ℝ × ℝ | 0 < p.1} := by
    intro p hp
    exact hP1pos _ ((closure_minimal hsub hKc) hp).1
  have hform : ∀ p : ℝ × ℝ, |p.2| ≤ |p.1| → schrodingerOp q χh p = convI R L p := by
    intro p hp
    by_cases hp1 : p.1 ∈ P1
    · have h2 : |p.2| < T + 2 := by linarith [hP1T _ hp1]
      have hev : χh =ᶠ[𝓝 p] convI R χ := by
        have ho : IsOpen {p' : ℝ × ℝ | |p'.2| < T + 2} :=
          isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
        filter_upwards [ho.mem_nhds h2] with p' hp'
        simp only [hχh]
        rw [hθ1 _ (le_of_lt hp'), one_mul]
      rw [op_congr q hev, op_convI hR hχ]
    · have hev : ∀ᶠ p' in 𝓝 p, χh p' = 0 := by
        have ho : IsOpen {p' : ℝ × ℝ | p'.1 ∉ P1} :=
          hP1c.isClosed.isOpen_compl.preimage continuous_fst
        filter_upwards [ho.mem_nhds hp1] with p' hp'
        exact hχh_zero p' hp'
      rw [op_eq_zero_of q hev,
        convI_eq_zero R (fun w => op_zero_off_tsupport q (hnot (p.1, w - p.2) hp1))]
  have hw := hAw χh htest hts
  -- the delta term
  have hδ : ∫ τ, schrodingerOp q χh (τ, τ) = ∫ p, R (p.2 + p.1) * L p := by
    have e1 : ∀ τ : ℝ, schrodingerOp q χh (τ, τ) = ∫ t, R (t + τ) * L (τ, t) := by
      intro τ
      rw [hform (τ, τ) le_rfl]
      unfold convI
      rw [← integral_add_right_eq_self (fun w => R w * L ((τ, τ).1, w - (τ, τ).2)) τ]
      simp
    simp_rw [e1]
    have hi : Integrable (fun p : ℝ × ℝ => R (p.2 + p.1) * L p) :=
      Continuous.integrable_of_hasCompactSupport ((hR.comp (by fun_prop)).mul hLc) hLs.mul_left
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod _ hi]
  -- the cone term
  have hcone : ∫ p in {p : ℝ × ℝ | |p.2| < p.1}, A p * schrodingerOp q χh p
      = ∫ p, Iint A R p * L p := by
    set C := {p : ℝ × ℝ | |p.2| < p.1} with hC
    have hCm : MeasurableSet C :=
      measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_fst
    have hAb := Abar_continuous hAc
    have e1 : ∫ p in C, A p * schrodingerOp q χh p
        = ∫ p, C.indicator (fun p => Abar A p * convI R L p) p := by
      rw [← integral_indicator hCm]
      congr 1; funext p
      by_cases hp : p ∈ C
      · have hp' : |p.2| < p.1 := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Abar_eq (le_of_lt hp'),
          hform p (le_trans (le_of_lt hp') (le_abs_self _))]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    have hint : Integrable (fun p => C.indicator (fun p => Abar A p * convI R L p) p) := by
      have hc := (op_cont hq htest)
      have hi0 : Integrable (fun p => Abar A p * schrodingerOp q χh p) :=
        Continuous.integrable_of_hasCompactSupport (hAb.mul hc.1) hc.2.mul_left
      refine (hi0.indicator hCm).congr (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ C
      · have hp' : |p.2| < p.1 := hp
        simp only [Set.indicator_of_mem hp]
        rw [hform p (le_trans (le_of_lt hp') (le_abs_self _))]
      · simp only [Set.indicator_of_notMem hp]
    have e2 : ∀ τ : ℝ, ∫ s, C.indicator (fun p => Abar A p * convI R L p) (τ, s)
        = ∫ t, Iint A R (τ, t) * L (τ, t) := by
      intro τ
      by_cases hτ : 0 < τ
      · have e3 : (fun s => C.indicator (fun p => Abar A p * convI R L p) (τ, s))
            = (Set.Ioo (-τ) τ).indicator (fun s => Abar A (τ, s) * ∫ w, R w * L (τ, w - s)) := by
          funext s
          by_cases hs : s ∈ Set.Ioo (-τ) τ
          · have hm : (τ, s) ∈ C := by show |s| < τ; exact abs_lt.2 hs
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs]
            rfl
          · have hm : (τ, s) ∉ C := by
              intro h; exact hs (abs_lt.1 h)
            rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hs]
        rw [e3]
        have hψc : HasCompactSupport (fun t => L (τ, t)) := by
          apply HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T))
          intro t ht
          apply op_zero_off_tsupport
          apply hT
          right
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact slice_identity hR (hAb.comp (continuous_const.prodMk continuous_id)) (Abar_bdd hAc τ)
          (hLc.comp (continuous_const.prodMk continuous_id)) hψc hτ
      · have h1 : (fun s => C.indicator (fun p => Abar A p * convI R L p) (τ, s)) = fun _ => 0 := by
          funext s
          have hm : (τ, s) ∉ C := by
            intro h
            have : |s| < τ := h
            linarith [abs_nonneg s]
          rw [Set.indicator_of_notMem hm]
        have h2 : (fun t => Iint A R (τ, t) * L (τ, t)) = fun _ => 0 := by
          funext t
          have : L (τ, t) = 0 := op_zero_off_tsupport q (fun hm => hτ (hχs hm))
          rw [this, mul_zero]
        rw [h1, h2]
    rw [e1]
    rw [Measure.volume_eq_prod] at hint
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    simp_rw [e2]
    have hi : Integrable (fun p : ℝ × ℝ => Iint A R p * L p) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact Continuous.integrable_of_hasCompactSupport ((Iint_continuous hAc hR).mul hLc)
        hLs.mul_left
    rw [integral_prod _ hi]
  rw [hδ, hcone] at hw
  have i1 : Integrable (fun p : ℝ × ℝ => R (p.2 + p.1) * L p) :=
    Continuous.integrable_of_hasCompactSupport ((hR.comp (by fun_prop)).mul hLc) hLs.mul_left
  have i2 : Integrable (fun p : ℝ × ℝ => Iint A R p * L p) :=
    Continuous.integrable_of_hasCompactSupport ((Iint_continuous hAc hR).mul hLc) hLs.mul_left
  have e : (fun p => Hfun A R p * L p) = fun p => R (p.2 + p.1) * L p + Iint A R p * L p := by
    funext p; unfold Hfun; ring
  rw [e, integral_add i1 i2]
  exact hw



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

/-- the difference field `Ψ = g·1_{τ≤t} − A·1_{|t|<τ} − H` on `τ > 0`, extended by `0`. -/
def Psi (g A : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 0 then 0 else
    ((if p.1 ≤ p.2 then g p else 0) - (if |p.2| < p.1 then A p else 0) - Hfun A R p)

lemma diag_null : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [e, measure_singleton]
  simp [this]

/-- continuous extension of `g` from `{τ ≤ t}` -/
def gbar (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := g (p.1, max p.1 p.2)

lemma gbar_continuous {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2}) :
    Continuous (gbar g) :=
  hg.comp_continuous (by fun_prop) (fun p => show p.1 ≤ max p.1 p.2 from le_max_left _ _)

lemma gbar_eq {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) : gbar g p = g p := by
  unfold gbar; rw [max_eq_right hp]

/-- **Step (b)**: `Ψ` is a weak solution (no source) on `τ > 0`. -/
lemma Psi_weak (q : ℝ → ℝ) (hq : Continuous q) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ)
    (hg : IsImpulseResponseTail q g R) (A : ℝ × ℝ → ℝ) (hA : IsAnnihilatorKernel q A)
    (χ : ℝ × ℝ → ℝ) (hχ : IsTestFunction χ) (hχs : tsupport χ ⊆ {p : ℝ × ℝ | 0 < p.1}) :
    ∫ p, Psi g A R p * schrodingerOp q χ p = 0 := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  set L := schrodingerOp q χ with hL
  obtain ⟨hLc, hLs⟩ := op_cont hq hχ
  have hL0 : ∀ p : ℝ × ℝ, p.1 ≤ 0 → L p = 0 := by
    intro p hp
    exact op_zero_off_tsupport q (fun hm => by have := hχs hm; simp at this; linarith)
  set S1 := {p : ℝ × ℝ | p.1 < p.2} with hS1
  set S2 := {p : ℝ × ℝ | |p.2| < p.1} with hS2
  have hS1m : MeasurableSet S1 := measurableSet_lt measurable_fst measurable_snd
  have hS2m : MeasurableSet S2 :=
    measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_fst
  -- the three pieces
  have i1 : Integrable (S1.indicator (fun p => g p * L p)) := by
    have h0 : Integrable (fun p => gbar g p * L p) :=
      Continuous.integrable_of_hasCompactSupport ((gbar_continuous hgc).mul hLc) hLs.mul_left
    refine (h0.indicator hS1m).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S1
    · simp only [Set.indicator_of_mem hp]
      rw [gbar_eq (le_of_lt (show p.1 < p.2 from hp))]
    · simp only [Set.indicator_of_notMem hp]
  have i2 : Integrable (S2.indicator (fun p => A p * L p)) := by
    have h0 : Integrable (fun p => Abar A p * L p) :=
      Continuous.integrable_of_hasCompactSupport ((Abar_continuous hAc).mul hLc) hLs.mul_left
    refine (h0.indicator hS2m).congr (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ S2
    · simp only [Set.indicator_of_mem hp]
      rw [Abar_eq (le_of_lt (show |p.2| < p.1 from hp))]
    · simp only [Set.indicator_of_notMem hp]
  have i3 : Integrable (fun p => Hfun A R p * L p) :=
    Continuous.integrable_of_hasCompactSupport ((Hfun_continuous hAc hR).mul hLc) hLs.mul_left
  have hae : (fun p => Psi g A R p * L p) =ᵐ[volume]
      fun p => S1.indicator (fun p => g p * L p) p - S2.indicator (fun p => A p * L p) p
        - Hfun A R p * L p := by
    have hnull : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa using diag_null
    filter_upwards [hnull] with p hp
    unfold Psi
    by_cases h0 : p.1 ≤ 0
    · rw [if_pos h0]
      have := hL0 p h0
      simp [Set.indicator_apply, this]
    · rw [if_neg h0]
      have e1 : (p.1 ≤ p.2) ↔ p ∈ S1 := by
        show p.1 ≤ p.2 ↔ p.1 < p.2
        constructor
        · intro h; exact lt_of_le_of_ne h hp
        · exact le_of_lt
      by_cases h1 : p ∈ S1
      · rw [if_pos (e1.2 h1), Set.indicator_of_mem h1]
        by_cases h2 : p ∈ S2
        · rw [if_pos (show |p.2| < p.1 from h2), Set.indicator_of_mem h2]; ring
        · rw [if_neg (show ¬ |p.2| < p.1 from h2), Set.indicator_of_notMem h2]; ring
      · rw [if_neg (fun h => h1 (e1.1 h)), Set.indicator_of_notMem h1]
        by_cases h2 : p ∈ S2
        · rw [if_pos (show |p.2| < p.1 from h2), Set.indicator_of_mem h2]; ring
        · rw [if_neg (show ¬ |p.2| < p.1 from h2), Set.indicator_of_notMem h2]; ring
  have h1 := integral_sub (i1.sub i2) i3
  have h2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at h1 h2
  rw [integral_congr_ae hae, h1, h2, integral_indicator hS1m, integral_indicator hS2m]
  have w1 := hg.2.1 χ hχ (Set.subset_univ _)
  have w2 := hA.2.1 χ hχ hχs
  have w3 := H_weak q hq A hAc hA.2.1 R hR χ hχ hχs
  rw [w3]
  linarith



open MeasureTheory Filter Topology

set_option autoImplicit false

noncomputable section

lemma inner_poly (n : ℕ) (w v : ℝ) :
    ∫ v' in w..v, (v' - w) ^ (2 * n) = (v - w) ^ (2 * n + 1) / (2 * n + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (2 * n)) w, integral_pow]
  simp

lemma outer_poly (n : ℕ) (u v : ℝ) :
    ∫ w in u..v, (v - w) ^ (2 * n + 1) = (v - u) ^ (2 * n + 2) / (2 * n + 2) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (2 * n + 1)) v, integral_pow]
  simp
  ring

/-- **Gronwall-type uniqueness** for the triangle Volterra inequality. -/
lemma gronwall_tri (F : ℝ × ℝ → ℝ) (hF : Continuous F) (a b c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |F (u, v)| ≤ c * ∫ w in u..v, ∫ v' in w..v, |F (w, v')|) :
    ∀ u v, a ≤ u → u ≤ v → v ≤ b → F (u, v) = 0 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc a b ×ˢ Set.Icc a b)).exists_bound_of_continuousOn
    hF.continuousOn
  have hB' : ∀ u v, a ≤ u → u ≤ v → v ≤ b → |F (u, v)| ≤ B := by
    intro u v h1 h2 h3
    have := hB (u, v) ⟨⟨h1, by linarith⟩, ⟨by linarith, h3⟩⟩
    rwa [Real.norm_eq_abs] at this
  have key : ∀ n : ℕ, ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |F (u, v)| ≤ B * c ^ n * (v - u) ^ (2 * n) / (2 * n).factorial := by
    intro n
    induction n with
    | zero => intro u v h1 h2 h3; simpa using hB' u v h1 h2 h3
    | succ n ih =>
      intro u v h1 h2 h3
      have hfac : (0:ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
      set K : ℝ := B * c ^ n / (2 * n).factorial with hK
      -- inner bound
      have hin : ∀ w ∈ Set.Ioc u v, ‖∫ v' in w..v, |F (w, v')|‖ ≤ K * ((v - w) ^ (2 * n + 1) / (2 * n + 1)) := by
        intro w hw
        have hle : w ≤ v := hw.2
        calc ‖∫ v' in w..v, |F (w, v')|‖ ≤ ∫ v' in w..v, K * (v' - w) ^ (2 * n) := by
              apply intervalIntegral.norm_integral_le_of_norm_le hle
              · refine Eventually.of_forall fun v' hv' => ?_
                rw [Real.norm_eq_abs, abs_abs]
                rw [hK]
                calc |F (w, v')| ≤ B * c ^ n * (v' - w) ^ (2 * n) / (2 * n).factorial :=
                      ih w v' (by linarith [hw.1]) hv'.1.le (by linarith [hv'.2])
                  _ = B * c ^ n / (2 * n).factorial * (v' - w) ^ (2 * n) := by ring
              · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow _)).intervalIntegrable _ _
          _ = K * ((v - w) ^ (2 * n + 1) / (2 * n + 1)) := by
              rw [intervalIntegral.integral_const_mul, inner_poly]
      have hout : ‖∫ w in u..v, ∫ v' in w..v, |F (w, v')|‖ ≤
          ∫ w in u..v, K * ((v - w) ^ (2 * n + 1) / (2 * n + 1)) :=
        intervalIntegral.norm_integral_le_of_norm_le h2 (Eventually.of_forall hin)
          ((continuous_const.mul (((continuous_const.sub continuous_id).pow _).div_const _)).intervalIntegrable _ _)
      have hval : ∫ w in u..v, K * ((v - w) ^ (2 * n + 1) / (2 * n + 1))
          = K * ((v - u) ^ (2 * n + 2) / ((2 * n + 1) * (2 * n + 2))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, outer_poly]
        field_simp
      have hmain := h u v h1 h2 h3
      have hI : ∫ w in u..v, ∫ v' in w..v, |F (w, v')| ≤ ‖∫ w in u..v, ∫ v' in w..v, |F (w, v')|‖ :=
        le_trans (le_abs_self _) (le_of_eq (Real.norm_eq_abs _).symm)
      calc |F (u, v)| ≤ c * ∫ w in u..v, ∫ v' in w..v, |F (w, v')| := hmain
        _ ≤ c * (K * ((v - u) ^ (2 * n + 2) / ((2 * n + 1) * (2 * n + 2)))) := by
            apply mul_le_mul_of_nonneg_left _ hc
            rw [← hval]; exact hI.trans hout
        _ = B * c ^ (n + 1) * (v - u) ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
            rw [hK]
            have e1 : 2 * (n + 1) = 2 * n + 2 := by ring
            rw [e1, Nat.factorial_succ, Nat.factorial_succ]
            push_cast
            field_simp
            ring
  intro u v h1 h2 h3
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB' u v h1 h2 h3)
  set y : ℝ := c * (v - u) ^ 2 with hy
  have hy0 : 0 ≤ y := mul_nonneg hc (sq_nonneg _)
  have hbd : ∀ n : ℕ, |F (u, v)| ≤ B * (y ^ n / n.factorial) := by
    intro n
    have h := key n u v h1 h2 h3
    have hfac : (n.factorial : ℝ) ≤ (2 * n).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac0 : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
    have e : B * c ^ n * (v - u) ^ (2 * n) = B * y ^ n := by
      rw [hy, mul_pow, ← pow_mul]; ring
    rw [e] at h
    calc |F (u, v)| ≤ B * y ^ n / (2 * n).factorial := h
      _ ≤ B * y ^ n / n.factorial := by
          apply div_le_div_of_nonneg_left (mul_nonneg hB0 (pow_nonneg hy0 _)) hfac0 hfac
      _ = B * (y ^ n / n.factorial) := by ring
  have hlim : Tendsto (fun n : ℕ => B * (y ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop y).const_mul B
  have : |F (u, v)| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hbd)
  exact abs_nonpos_iff.1 this



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

section
variable {q : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {R : ℝ → ℝ} {A : ℝ × ℝ → ℝ}

lemma Psi_eq_bar (p : ℝ × ℝ) : Psi g A R p =
    if p.1 ≤ 0 then 0 else
      ((if p.1 ≤ p.2 then gbar g p else 0) - (if |p.2| < p.1 then Abar A p else 0) - Hfun A R p) := by
  unfold Psi
  by_cases h0 : p.1 ≤ 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : p.1 ≤ p.2
    · rw [if_pos h1, if_pos h1, gbar_eq h1]
      by_cases h2 : |p.2| < p.1
      · rw [if_pos h2, if_pos h2, Abar_eq h2.le]
      · rw [if_neg h2, if_neg h2]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : |p.2| < p.1
      · rw [if_pos h2, if_pos h2, Abar_eq h2.le]
      · rw [if_neg h2, if_neg h2]

lemma Psi_measurable (hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2})
    (hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1}) (hR : Continuous R) :
    Measurable (Psi g A R) := by
  have e : Psi g A R = fun p => if p.1 ≤ 0 then 0 else
      ((if p.1 ≤ p.2 then gbar g p else 0) - (if |p.2| < p.1 then Abar A p else 0) - Hfun A R p) := by
    funext p; exact Psi_eq_bar p
  rw [e]
  have m1 : Measurable (gbar g) := (gbar_continuous hgc).measurable
  have m2 : Measurable (Abar A) := (Abar_continuous hAc).measurable
  have m3 : Measurable (Hfun A R) := (Hfun_continuous hAc hR).measurable
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const ?_
  refine ((Measurable.ite (measurableSet_le measurable_fst measurable_snd) m1 measurable_const).sub
    (Measurable.ite (measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_fst)
      m2 measurable_const)).sub m3

lemma Psi_bound (hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2})
    (hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1}) (hR : Continuous R) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) : ∃ M, ∀ p ∈ K, |Psi g A R p| ≤ M := by
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn (gbar_continuous hgc).continuousOn
  obtain ⟨M2, h2⟩ := hK.exists_bound_of_continuousOn (Abar_continuous hAc).continuousOn
  obtain ⟨M3, h3⟩ := hK.exists_bound_of_continuousOn (Hfun_continuous hAc hR).continuousOn
  refine ⟨M1 + M2 + M3, fun p hp => ?_⟩
  have b1 := h1 p hp; have b2 := h2 p hp; have b3 := h3 p hp
  rw [Real.norm_eq_abs] at b1 b2 b3
  rw [Psi_eq_bar]
  have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) b1
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) b2
  have hM3 : 0 ≤ M3 := le_trans (abs_nonneg _) b3
  split_ifs <;>
  · first
    | (simp only [abs_zero]; linarith)
    | (refine (abs_sub _ _).trans ?_; refine add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) b3 <;>
        simp_all)
    | (simp only [sub_zero, zero_sub]
       first
       | (refine (abs_sub _ _).trans ?_; linarith)
       | (rw [abs_neg]; linarith)
       | (refine (abs_sub _ _).trans ?_; rw [abs_neg]; linarith)
       | linarith)

lemma Psi_bound_rect (hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2})
    (hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1}) (hR : Continuous R) (u1 u2 v1 v2 : ℝ) :
    ∃ M, ∀ x : ℝ × ℝ, x.1 ∈ Set.Icc u1 u2 → x.2 ∈ Set.Icc v1 v2 → |Psi g A R (cvL x)| ≤ M := by
  have hK : IsCompact (cvL.toContinuousLinearEquiv '' (Set.Icc u1 u2 ×ˢ Set.Icc v1 v2)) :=
    (isCompact_Icc.prod isCompact_Icc).image cvL.toContinuousLinearEquiv.continuous
  obtain ⟨M, hM⟩ := Psi_bound hgc hAc hR _ hK
  exact ⟨M, fun x h1 h2 => hM _ ⟨x, ⟨h1, h2⟩, rfl⟩⟩

lemma Psi_near_g {p : ℝ × ℝ} (h0 : 0 < p.1) (h1 : p.1 < p.2) :
    Psi g A R =ᶠ[𝓝 p] fun p => gbar g p - Hfun A R p := by
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  filter_upwards [ho.mem_nhds ⟨h0, h1⟩] with p' hp'
  rw [Psi_eq_bar, if_neg (not_le.2 hp'.1), if_pos hp'.2.le,
    if_neg (fun h => by have := le_abs_self p'.2; linarith [hp'.2])]
  ring

lemma Psi_near_A {p : ℝ × ℝ} (h1 : |p.2| < p.1) :
    Psi g A R =ᶠ[𝓝 p] fun p => -Abar A p - Hfun A R p := by
  have ho : IsOpen {p : ℝ × ℝ | |p.2| < p.1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst
  filter_upwards [ho.mem_nhds h1] with p' hp'
  have h0 : 0 < p'.1 := lt_of_le_of_lt (abs_nonneg _) hp'
  rw [Psi_eq_bar, if_neg (not_le.2 h0), if_pos hp',
    if_neg (fun h => by have := le_abs_self p'.2; linarith)]
  ring

/-- the jump of `g + A` along the diagonal is constant -/
lemma jump_const (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (v1 v2 : ℝ) (hv1 : 0 < v1) (hv : v1 < v2) :
    g (cvL (0, v2)) + A (cvL (0, v2)) = g (cvL (0, v1)) + A (cvL (0, v1)) := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  have hgb := gbar_continuous hgc
  have hAb := Abar_continuous hAc
  have hHf := Hfun_continuous hAc hR
  have hcv : Continuous (cvL : ℝ × ℝ → ℝ × ℝ) := cvL.toContinuousLinearEquiv.continuous
  -- the continuous model of the corner combination
  set G : ℝ → ℝ := fun a =>
    (gbar g (cvL (a, v2)) - Hfun A R (cvL (a, v2))) - (gbar g (cvL (a, v1)) - Hfun A R (cvL (a, v1)))
    - (-Abar A (cvL (-a, v2)) - Hfun A R (cvL (-a, v2)))
    + (-Abar A (cvL (-a, v1)) - Hfun A R (cvL (-a, v1))) with hG
  have hGc : Continuous G := by
    simp only [hG]
    have c1 : Continuous fun a : ℝ => cvL (a, v2) := hcv.comp (by fun_prop)
    have c2 : Continuous fun a : ℝ => cvL (a, v1) := hcv.comp (by fun_prop)
    have c3 : Continuous fun a : ℝ => cvL (-a, v2) := hcv.comp (by fun_prop)
    have c4 : Continuous fun a : ℝ => cvL (-a, v1) := hcv.comp (by fun_prop)
    exact ((((hgb.comp c1).sub (hHf.comp c1)).sub ((hgb.comp c2).sub (hHf.comp c2))).sub
      (((hAb.comp c3).neg).sub (hHf.comp c3))).add (((hAb.comp c4).neg).sub (hHf.comp c4))
  have hdiag : ∀ v : ℝ, 0 < v → gbar g (cvL (0, v)) = g (cvL (0, v)) ∧
      Abar A (cvL (0, v)) = A (cvL (0, v)) := by
    intro v hv0
    rw [cvL_apply]
    refine ⟨gbar_eq (by simp), Abar_eq ?_⟩
    simp only [sub_zero, zero_add]
    rw [abs_of_pos (by linarith)]
  have hG0 : G 0 = (g (cvL (0, v2)) + A (cvL (0, v2))) - (g (cvL (0, v1)) + A (cvL (0, v1))) := by
    simp only [hG, neg_zero]
    rw [(hdiag v2 (by linarith)).1, (hdiag v2 (by linarith)).2, (hdiag v1 hv1).1, (hdiag v1 hv1).2]
    ring
  -- bound
  obtain ⟨M, hM⟩ := Psi_bound_rect hgc hAc hR (-v1) v1 v1 v2
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := -v2) (b := v2)).exists_bound_of_continuousOn
    hq.continuousOn
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) (hQ 0 ⟨by linarith, by linarith⟩)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (0, v1) ⟨by linarith, by linarith⟩ ⟨le_rfl, hv.le⟩)
  have hbd : ∀ a : ℝ, 0 < a → a < v1 → |G a| ≤ (1 / 4) * (Q * M) * (2 * a * (v2 - v1)) := by
    intro a ha0 ha1
    have hrect := rect_identity q hq (Psi g A R) {p : ℝ × ℝ | 0 < p.1}
      (fun χ hχ hs => Psi_weak q hq g R hg A hA χ hχ hs) (-a) a v1 v2 (by linarith) hv
      (fun p h1 h2 h3 h4 => by show 0 < p.1; linarith)
      ((Psi_measurable hgc hAc hR).comp cvL.toContinuousLinearEquiv.continuous.measurable).aestronglyMeasurable
      M (fun x h1 h2 => hM x ⟨by linarith [h1.1], by linarith [h1.2]⟩ h2)
      ?_ ?_ ?_ ?_
    rotate_left
    · -- (−a, v1)
      apply ContinuousAt.comp (g := Psi g A R) _ hcv.continuousAt
      refine ((hAb.neg.sub hHf).continuousAt).congr (Psi_near_A ?_).symm
      rw [cvL_apply]; simp only
      rw [abs_lt]; constructor <;> linarith
    · apply ContinuousAt.comp (g := Psi g A R) _ hcv.continuousAt
      refine ((hAb.neg.sub hHf).continuousAt).congr (Psi_near_A ?_).symm
      rw [cvL_apply]; simp only
      rw [abs_lt]; constructor <;> linarith
    · apply ContinuousAt.comp (g := Psi g A R) _ hcv.continuousAt
      refine ((hgb.sub hHf).continuousAt).congr (Psi_near_g ?_ ?_).symm <;>
      · rw [cvL_apply]; simp only; linarith
    · apply ContinuousAt.comp (g := Psi g A R) _ hcv.continuousAt
      refine ((hgb.sub hHf).continuousAt).congr (Psi_near_g ?_ ?_).symm <;>
      · rw [cvL_apply]; simp only; linarith
    have eG : G a = Psi g A R (cvL (a, v2)) - Psi g A R (cvL (a, v1)) - Psi g A R (cvL (-a, v2))
        + Psi g A R (cvL (-a, v1)) := by
      have p1 : Psi g A R (cvL (a, v2)) = gbar g (cvL (a, v2)) - Hfun A R (cvL (a, v2)) :=
        (Psi_near_g (by rw [cvL_apply]; simp only; linarith) (by rw [cvL_apply]; simp only; linarith)).eq_of_nhds
      have p2 : Psi g A R (cvL (a, v1)) = gbar g (cvL (a, v1)) - Hfun A R (cvL (a, v1)) :=
        (Psi_near_g (by rw [cvL_apply]; simp only; linarith) (by rw [cvL_apply]; simp only; linarith)).eq_of_nhds
      have p3 : Psi g A R (cvL (-a, v2)) = -Abar A (cvL (-a, v2)) - Hfun A R (cvL (-a, v2)) :=
        (Psi_near_A (by rw [cvL_apply]; simp only; rw [abs_lt]; constructor <;> linarith)).eq_of_nhds
      have p4 : Psi g A R (cvL (-a, v1)) = -Abar A (cvL (-a, v1)) - Hfun A R (cvL (-a, v1)) :=
        (Psi_near_A (by rw [cvL_apply]; simp only; rw [abs_lt]; constructor <;> linarith)).eq_of_nhds
      rw [p1, p2, p3, p4]
    rw [eG, hrect, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 4)
    rw [← Real.norm_eq_abs]
    have hfin : (volume : Measure (ℝ × ℝ)) (Set.Ioo (-a) a ×ˢ Set.Ioo v1 v2) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Ioo, ENNReal.mul_lt_top]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := Q * M) ?_).trans (le_of_eq ?_)
    · intro x hx
      rw [norm_mul, Real.norm_eq_abs (Psi g A R (cvL x))]
      apply mul_le_mul (hQ _ ⟨?_, ?_⟩) (hM x ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
        ⟨hx.2.1.le, hx.2.2.le⟩) (abs_nonneg _) hQ0
      · have := hx.1.2; have := hx.2.1; have := hx.2.2; linarith
      · have := hx.1.1; have := hx.2.2; linarith
    · congr 1
      rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
      ring
  -- conclude G 0 = 0
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun a => |G a| - (1 / 4) * (Q * M) * (2 * a * (v2 - v1))) (𝓝[>] 0)
      (𝓝 (|G 0| - (1 / 4) * (Q * M) * (2 * 0 * (v2 - v1)))) := by
    apply hlim.abs.sub
    exact ((continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ a in 𝓝[>] (0:ℝ), |G a| - (1 / 4) * (Q * M) * (2 * a * (v2 - v1)) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hv1] with a ha
    linarith [hbd a ha.1 ha.2]
  have := le_of_tendsto hlim2 hev
  simp only [mul_zero, zero_mul, sub_zero] at this
  have h0 : G 0 = 0 := abs_nonpos_iff.1 this
  rw [hG0] at h0
  linarith

/-- **Step (d)**: the jump vanishes: `g(τ,τ) = -A(τ,τ)` for `τ > 0`. -/
lemma jump_zero (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (τ : ℝ) (hτ : 0 < τ) : g (τ, τ) + A (τ, τ) = 0 := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  set J : ℝ → ℝ := fun v => gbar g (cvL (0, v)) + Abar A (cvL (0, v)) with hJ
  have hJc : Continuous J := by
    simp only [hJ]
    have c : Continuous fun v : ℝ => cvL (0, v) :=
      cvL.toContinuousLinearEquiv.continuous.comp (by fun_prop)
    exact ((gbar_continuous hgc).comp c).add ((Abar_continuous hAc).comp c)
  have hJeq : ∀ v : ℝ, 0 < v → J v = g (cvL (0, v)) + A (cvL (0, v)) := by
    intro v hv
    simp only [hJ]
    rw [cvL_apply]
    simp only [sub_zero, zero_add]
    rw [gbar_eq le_rfl, Abar_eq (by rw [abs_of_pos (by linarith)])]
  have hJ0 : J 0 = 0 := by
    simp only [hJ]
    rw [cvL_apply]
    simp only [sub_zero, zero_add, zero_div]
    rw [gbar_eq le_rfl, Abar_eq (by simp), g_zero_line q g R hg 0 le_rfl, R_zero q g R hg,
      A_apex q A hA]
    ring
  have hv : (2 * τ) > 0 := by linarith
  have hconst : ∀ w : ℝ, 0 < w → w < 2 * τ → J w = J (2 * τ) := by
    intro w hw0 hw1
    rw [hJeq w hw0, hJeq (2 * τ) hv]
    exact (jump_const hq hg hA w (2 * τ) hw0 hw1).symm
  have hlim : Tendsto J (𝓝[>] 0) (𝓝 (J (2 * τ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hv] with w hw
    exact (hconst w hw.1 hw.2).symm
  have hlim0 : Tendsto J (𝓝[>] 0) (𝓝 (J 0)) := hJc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hlim hlim0
  rw [hJ0, hJeq (2 * τ) hv] at this
  have e : cvL (0, 2 * τ) = (τ, τ) := by rw [cvL_apply]; ext <;> simp
  rw [e] at this
  exact this

end



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

section
variable {q : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {R : ℝ → ℝ} {A : ℝ × ℝ → ℝ}

lemma Abar_anti (hA : IsAnnihilatorKernel q A) (τ : ℝ) : Abar A (τ, -τ) = 0 := by
  unfold Abar
  simp only
  have hm : min (-τ) (max τ 0) = -(max τ 0) := by
    rcases le_or_gt 0 τ with h | h
    · rw [max_eq_left h, min_eq_left (by linarith)]
    · rw [max_eq_right h.le, min_eq_right (by linarith), neg_zero]
  rw [hm, max_self]
  exact hA.2.2 _ (le_max_right _ _)

lemma g_diag_nonpos (hg : IsImpulseResponseTail q g R) (τ : ℝ) (hτ : τ ≤ 0) : g (τ, τ) = 0 := by
  rcases lt_or_eq_of_le hτ with h | h
  · rw [hg.2.2.1 τ τ h le_rfl, R_nonpos q g R hg _ (by linarith)]
  · rw [h, g_zero_line q g R hg 0 le_rfl, R_zero q g R hg]

lemma Hfun_zero_line (p : ℝ × ℝ) (h : p.1 = 0) : Hfun A R p = R p.2 := by
  unfold Hfun Iint
  rw [h]; simp

/-- **Step (e)**: `Ψ` is continuous on the whole plane. -/
lemma Psi_continuous' (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) : Continuous (Psi g A R) := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  have hgb := gbar_continuous hgc
  have hAb := Abar_continuous hAc
  have hHf := Hfun_continuous hAc hR
  set F2 : ℝ × ℝ → ℝ := fun p => if p.2 ≤ -p.1 then -Hfun A R p else -Abar A p - Hfun A R p
    with hF2
  have hF2c : Continuous F2 := by
    apply Continuous.if_le hHf.neg (hAb.neg.sub hHf) continuous_snd continuous_fst.neg
    intro p hp
    have e : p = (p.1, -p.1) := by ext <;> simp [hp]
    simp only [Pi.neg_apply, Pi.sub_apply]
    rw [e, Abar_anti hA]; ring
  set F1 : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then gbar g p - Hfun A R p else F2 p with hF1
  have hF1c : Continuous F1 := by
    apply Continuous.if_le (hgb.sub hHf) hF2c continuous_fst continuous_snd
    intro p hp
    have e : p = (p.1, p.1) := by ext <;> simp [hp]
    rw [e]
    simp only [hF2, Pi.neg_apply, Pi.sub_apply]
    rw [gbar_eq (p := (p.1, p.1)) le_rfl]
    by_cases h : p.1 ≤ -p.1
    · rw [if_pos h, g_diag_nonpos hg _ (by linarith)]; ring
    · rw [if_neg h]
      have := jump_zero hq hg hA p.1 (by linarith)
      rw [Abar_eq (by rw [abs_of_pos (by linarith)])]
      linarith
  set F0 : ℝ × ℝ → ℝ := fun p => if p.1 ≤ 0 then 0 else F1 p with hF0
  have hF0c : Continuous F0 := by
    apply Continuous.if_le continuous_const hF1c continuous_fst continuous_const
    intro p hp
    simp only [hF1, hF2]
    rw [Hfun_zero_line p hp]
    by_cases h : p.1 ≤ p.2
    · rw [if_pos h]
      unfold gbar
      rw [max_eq_right h]
      have e : (p.1, p.2) = (0, p.2) := by rw [hp]
      rw [e, g_zero_line q g R hg _ (by linarith)]; ring
    · rw [if_neg h, if_pos (by linarith), R_nonpos q g R hg _ (by linarith)]; ring
  have heq : Psi g A R = F0 := by
    funext p
    rw [Psi_eq_bar]
    simp only [hF0, hF1, hF2]
    by_cases h0 : p.1 ≤ 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      have h0' : 0 < p.1 := lt_of_not_ge h0
      by_cases h1 : p.1 ≤ p.2
      · rw [if_pos h1, if_pos h1, if_neg (by rw [abs_of_pos (by linarith)]; linarith)]; ring
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : p.2 ≤ -p.1
        · rw [if_pos h2, if_neg (by
            intro h; have := neg_abs_le p.2; linarith)]; ring
        · rw [if_neg h2, if_pos (by rw [abs_lt]; constructor <;> linarith)]; ring
  rw [heq]; exact hF0c

end



open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

lemma param_cont (F : ℝ × ℝ → ℝ) (hF : Continuous F) {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun w => ∫ v' in a w..b w, F (w, v') := by
  have hF2 : Continuous (Function.uncurry fun (w v' : ℝ) => F (w, v')) :=
    hF.comp (continuous_fst.prodMk continuous_snd)
  have e : (fun w => ∫ v' in a w..b w, F (w, v')) = fun w =>
      (∫ v' in (0:ℝ)..b w, F (w, v')) - ∫ v' in (0:ℝ)..a w, F (w, v') := by
    funext w
    have hcw : Continuous fun v' => F (w, v') := hF.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_interval_sub_left (hcw.intervalIntegrable _ _)
      (hcw.intervalIntegrable _ _)]
  rw [e]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF2 hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) hF2 ha)

lemma rect_iter (F : ℝ × ℝ → ℝ) (hF : Continuous F) {u s v : ℝ} (hus : u ≤ s) (hsv : s ≤ v) :
    ∫ x in Set.Ioo u s ×ˢ Set.Ioo s v, F x = ∫ w in u..s, ∫ v' in s..v, F (w, v') := by
  have hint : IntegrableOn F (Set.Ioo u s ×ˢ Set.Ioo s v) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod F hint, intervalIntegral.integral_of_le hus,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun w _ => ?_)
  rw [intervalIntegral.integral_of_le hsv, integral_Ioc_eq_integral_Ioo]

/-- iterated triangle integral -/
def Tri (F : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := ∫ w in u..v, ∫ v' in w..v, F (w, v')

lemma Tri_add (F : ℝ × ℝ → ℝ) (hF : Continuous F) (u s v : ℝ) :
    Tri F u v = Tri F u s + Tri F s v + ∫ w in u..s, ∫ v' in s..v, F (w, v') := by
  unfold Tri
  have hG : Continuous fun w => ∫ v' in w..v, F (w, v') := param_cont F hF continuous_id continuous_const
  have hG1 : Continuous fun w => ∫ v' in w..s, F (w, v') := param_cont F hF continuous_id continuous_const
  have hG2 : Continuous fun w => ∫ v' in s..v, F (w, v') :=
    param_cont F hF continuous_const continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable u s)
    (hG.intervalIntegrable s v)]
  have e : ∀ w, (∫ v' in w..v, F (w, v')) = (∫ v' in w..s, F (w, v')) + ∫ v' in s..v, F (w, v') := by
    intro w
    have hcw : Continuous fun v' => F (w, v') := hF.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_add_adjacent_intervals (hcw.intervalIntegrable _ _)
      (hcw.intervalIntegrable _ _)]
  simp_rw [e]
  rw [intervalIntegral.integral_add (hG1.intervalIntegrable u s) (hG2.intervalIntegrable u s)]
  ring

section
variable {q : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {R : ℝ → ℝ} {A : ℝ × ℝ → ℝ}

/-- the integrand `q̂ Ψ̂` -/
def fq (q : ℝ → ℝ) (g A : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  q ((x.2 - x.1) / 2) * Psi g A R (cvL x)

/-- the defect of the triangle identity -/
def Dd (q : ℝ → ℝ) (g A : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (u v : ℝ) : ℝ :=
  Psi g A R (cvL (u, v)) - (1 / 4) * Tri (fq q g A R) u v

lemma Psi_cvL_diag (s : ℝ) : Psi g A R (cvL (s, s)) = 0 := by
  unfold Psi
  rw [if_pos (by rw [cvL_apply]; simp)]

lemma fq_continuous (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) : Continuous (fq q g A R) := by
  unfold fq
  exact (hq.comp (by fun_prop)).mul
    ((Psi_continuous' hq hg hA).comp cvL.toContinuousLinearEquiv.continuous)

lemma diag_rect (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) {u s v : ℝ} (hus : u < s) (hsv : s < v) :
    Psi g A R (cvL (u, v)) = Psi g A R (cvL (u, s)) + Psi g A R (cvL (s, v))
      + (1 / 4) * ∫ w in u..s, ∫ v' in s..v, fq q g A R (w, v') := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  have hPc : Continuous fun x => Psi g A R (cvL x) :=
    (Psi_continuous' hq hg hA).comp cvL.toContinuousLinearEquiv.continuous
  obtain ⟨M, hM⟩ := Psi_bound_rect hgc hAc hR u s s v
  have hrect := rect_identity q hq (Psi g A R) {p : ℝ × ℝ | 0 < p.1}
    (fun χ hχ hs => Psi_weak q hq g R hg A hA χ hχ hs) u s s v hus hsv
    (fun p h1 h2 h3 h4 => by show 0 < p.1; linarith)
    hPc.aestronglyMeasurable M hM hPc.continuousAt hPc.continuousAt hPc.continuousAt
    hPc.continuousAt
  rw [Psi_cvL_diag] at hrect
  have e := rect_iter (fq q g A R) (fq_continuous hq hg hA) hus.le hsv.le
  unfold fq at e
  rw [e] at hrect
  unfold fq
  linarith

lemma Dd_self (u : ℝ) : Dd q g A R u u = 0 := by
  unfold Dd Tri
  rw [Psi_cvL_diag, intervalIntegral.integral_same]; ring

lemma Dd_add (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) {u s v : ℝ} (hus : u ≤ s) (hsv : s ≤ v) :
    Dd q g A R u v = Dd q g A R u s + Dd q g A R s v := by
  rcases eq_or_lt_of_le hus with h1 | h1
  · rw [h1, Dd_self]; ring
  rcases eq_or_lt_of_le hsv with h2 | h2
  · rw [h2, Dd_self]; ring
  unfold Dd
  rw [diag_rect hq hg hA h1 h2, Tri_add (fq q g A R) (fq_continuous hq hg hA) u s v]
  ring

lemma Dd_sum (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (a h : ℝ) (hh : 0 ≤ h) : ∀ m : ℕ,
    Dd q g A R a (a + m * h) = ∑ k ∈ Finset.range m, Dd q g A R (a + k * h) (a + (k + 1) * h)
  | 0 => by simp [Dd_self]
  | m + 1 => by
    rw [Finset.sum_range_succ, ← Dd_sum hq hg hA a h hh m]
    push_cast
    exact Dd_add hq hg hA (by nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (by nlinarith)

lemma gbar_weak (hg : IsImpulseResponseTail q g R) (χ : ℝ × ℝ → ℝ) (hχ : IsTestFunction χ)
    (hs : tsupport χ ⊆ {p : ℝ × ℝ | p.1 < p.2}) :
    ∫ p, gbar g p * schrodingerOp q χ p = 0 := by
  have w := hg.2.1 χ hχ (Set.subset_univ _)
  have h1 : ∀ τ : ℝ, schrodingerOp q χ (τ, τ) = 0 := fun τ =>
    op_zero_off_tsupport q (fun hm => by have := hs hm; simp at this)
  simp only [h1, integral_zero, zero_add] at w
  have hSm : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {p : ℝ × ℝ | p.1 < p.2})]
  · rw [← w]
    refine setIntegral_congr_fun hSm (fun p hp => ?_)
    rw [gbar_eq (le_of_lt hp)]
  · intro p hp
    rw [op_zero_off_tsupport q (fun hm => hp (hs hm)), mul_zero]

lemma gbar_low (hg : IsImpulseResponseTail q g R) (x : ℝ × ℝ) (h0 : 0 ≤ x.1) (h1 : x.2 ≤ x.1) :
    gbar g (cvL x) = R x.2 := by
  rw [cvL_apply]
  unfold gbar
  simp only
  rw [max_eq_right (by linarith)]
  rcases lt_or_eq_of_le h1 with h | h
  · rw [hg.2.2.1 _ _ (by linarith) (by linarith)]
    congr 1; ring
  · have e : ((x.2 - x.1) / 2, (x.1 + x.2) / 2) = (0, x.2) := by
      rw [h]; ext <;> simp
    rw [e, g_zero_line q g R hg _ (by linarith)]

/-- the `g`-part on the diagonal is `O(h²)` -/
lemma g_square (hq : Continuous q) (hg : IsImpulseResponseTail q g R) {a h : ℝ} (ha : 0 ≤ a)
    (hh : 0 < h) : gbar g (cvL (a, a + h)) - R (a + h) =
      (1 / 4) * ∫ x in Set.Ioo a (a + h) ×ˢ Set.Ioo a (a + h), q ((x.2 - x.1) / 2) * gbar g (cvL x) := by
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hc : Continuous fun x => gbar g (cvL x) :=
    (gbar_continuous hgc).comp cvL.toContinuousLinearEquiv.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc a (a + h) ×ˢ Set.Icc a (a + h))).exists_bound_of_continuousOn hc.continuousOn
  have hrect := rect_identity q hq (gbar g) {p : ℝ × ℝ | p.1 < p.2}
    (fun χ hχ hs => gbar_weak hg χ hχ hs) a (a + h) a (a + h) (by linarith) (by linarith)
    (fun p h1 h2 h3 h4 => by show p.1 < p.2; linarith)
    hc.aestronglyMeasurable M (fun x h1 h2 => by
      have := hM x ⟨h1, h2⟩; rwa [Real.norm_eq_abs] at this)
    hc.continuousAt hc.continuousAt hc.continuousAt hc.continuousAt
  rw [gbar_low hg (a + h, a + h) (by simp; linarith) le_rfl,
    gbar_low hg (a + h, a) (by simp; linarith) (by simp; linarith),
    gbar_low hg (a, a) ha le_rfl] at hrect
  simp only at hrect
  linarith

/-- uniform smallness of the defect on short diagonal intervals -/
lemma Dd_small (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (V : ℝ) (hV : 0 < V) :
    ∃ C, ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V → b - a < δ →
      |Dd q g A R a b| ≤ C * (b - a) ^ 2 + ε * (b - a) := by
  have hR := R_continuous q g R hg
  have hgc : ContinuousOn g {p : ℝ × ℝ | p.1 ≤ p.2} := hg.1.continuousOn
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.2| ≤ p.1} := hA.1.continuousOn
  have hAb := Abar_continuous hAc
  have hcv := cvL.toContinuousLinearEquiv.continuous
  have hgcv : Continuous fun x => gbar g (cvL x) := (gbar_continuous hgc).comp hcv
  have hPc : Continuous fun x => Psi g A R (cvL x) := (Psi_continuous' hq hg hA).comp hcv
  have hK : IsCompact (Set.Icc 0 V ×ˢ Set.Icc 0 V) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hgcv.continuousOn
  obtain ⟨MP, hMP⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := -V) (b := V)).exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨MR, hMR⟩ := (isCompact_Icc (a := 0) (b := V)).exists_bound_of_continuousOn hR.continuousOn
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) (hQ 0 ⟨by linarith, by linarith⟩)
  have hMR0 : 0 ≤ MR := le_trans (norm_nonneg _) (hMR 0 ⟨le_rfl, hV.le⟩)
  have hMP0 : 0 ≤ MP := le_trans (norm_nonneg _) (hMP (0, 0) ⟨⟨le_rfl, hV.le⟩, ⟨le_rfl, hV.le⟩⟩)
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg (0, 0) ⟨⟨le_rfl, hV.le⟩, ⟨le_rfl, hV.le⟩⟩)
  refine ⟨(1 / 4) * Q * Mg + (1 / 4) * Q * MP, fun ε hε => ?_⟩
  set ε' := ε / (MR + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by linarith)
  have hAb0 : Abar A (0, 0) = 0 := by
    rw [Abar_eq (by simp)]; exact A_apex q A hA
  obtain ⟨δ, hδ, hδA⟩ := Metric.continuousAt_iff.1 (hAb.continuousAt (x := ((0:ℝ), (0:ℝ)))) ε' hε'0
  refine ⟨δ, hδ, fun a b ha hab hbV hbd => ?_⟩
  set h := b - a with hh
  have hh0 : 0 < h := by simp only [hh]; linarith
  have hb : b = a + h := by simp only [hh]; ring
  -- the point
  have hp : cvL (a, b) = (h / 2, a + h / 2) := by
    rw [cvL_apply]; ext <;> simp only <;> rw [hb] <;> ring
  have hPsi : Psi g A R (cvL (a, b)) = gbar g (cvL (a, b)) - Hfun A R (cvL (a, b)) := by
    rw [Psi_eq_bar, hp]
    simp only
    rw [if_neg (by linarith), if_pos (by linarith),
      if_neg (by rw [abs_of_nonneg (by linarith)]; linarith)]
    ring
  have hH : Hfun A R (cvL (a, b)) = R b + Iint A R (h / 2, a + h / 2) := by
    unfold Hfun; rw [hp]; simp only; congr 1; rw [hb]; congr 1; ring
  -- g part
  have hgsq := g_square hq hg ha hh0
  rw [← hb] at hgsq
  have hgsq_bd : |gbar g (cvL (a, b)) - R b| ≤ (1 / 4) * Q * Mg * h ^ 2 := by
    rw [hgsq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4), mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.norm_eq_abs]
    have hfin : (volume : Measure (ℝ × ℝ)) (Set.Ioo a b ×ˢ Set.Ioo a b) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp [Real.volume_Ioo, ENNReal.mul_lt_top]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := Q * Mg) ?_).trans (le_of_eq ?_)
    · intro x hx
      rw [norm_mul]
      apply mul_le_mul (hQ _ ⟨?_, ?_⟩) (hMg x ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩) (norm_nonneg _) hQ0
      · have := hx.1.2; have := hx.2.1; linarith
      · have := hx.1.1; have := hx.2.2; linarith
    · rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
      simp only [hh]; ring
  -- H part
  have hI_bd : |Iint A R (h / 2, a + h / 2)| ≤ ε * h := by
    unfold Iint
    simp only
    rw [← Real.norm_eq_abs]
    have hbd2 : ∀ s ∈ Set.uIoc (-(h / 2)) (h / 2), ‖Abar A (h / 2, s) * R (s + (a + h / 2))‖ ≤ ε' * MR := by
      intro s hs
      rw [Set.uIoc_of_le (by linarith)] at hs
      rw [norm_mul]
      apply mul_le_mul _ (hMR _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (norm_nonneg _) hε'0.le
      have hd : dist ((h / 2, s) : ℝ × ℝ) (0, 0) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        constructor
        · rw [sub_zero, abs_of_pos (by linarith)]; linarith
        · rw [sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      have := hδA hd
      rw [hAb0, Real.dist_eq, sub_zero] at this
      rw [Real.norm_eq_abs]; exact this.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd2).trans ?_
    rw [show h / 2 - -(h / 2) = h by ring, abs_of_pos hh0]
    have : ε' * MR ≤ ε := by
      rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- triangle part
  have hT_bd : |Tri (fq q g A R) a b| ≤ Q * MP * h ^ 2 := by
    unfold Tri
    rw [← Real.norm_eq_abs]
    have hin : ∀ w ∈ Set.uIoc a b, ‖∫ v' in w..b, fq q g A R (w, v')‖ ≤ Q * MP * h := by
      intro w hw
      rw [Set.uIoc_of_le hab.le] at hw
      have hbd3 : ∀ v' ∈ Set.uIoc w b, ‖fq q g A R (w, v')‖ ≤ Q * MP := by
        intro v' hv'
        rw [Set.uIoc_of_le hw.2] at hv'
        unfold fq
        rw [norm_mul]
        apply mul_le_mul (hQ _ ⟨?_, ?_⟩) (hMP (w, v') ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩,
          ⟨by linarith [hv'.1, hw.1], by linarith [hv'.2]⟩⟩) (norm_nonneg _) hQ0
        · simp only; linarith [hv'.1]
        · simp only; linarith [hv'.2, hw.1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd3).trans ?_
      rw [abs_of_nonneg (by linarith [hw.2])]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ0 hMP0)
      simp only [hh]; linarith [hw.1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hin).trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith)]
    simp only [hh]; ring
  unfold Dd
  rw [hPsi, hH]
  have e : gbar g (cvL (a, b)) - (R b + Iint A R (h / 2, a + h / 2)) - 1 / 4 * Tri (fq q g A R) a b
      = (gbar g (cvL (a, b)) - R b) - Iint A R (h / 2, a + h / 2) - 1 / 4 * Tri (fq q g A R) a b := by
    ring
  rw [e]
  calc |(gbar g (cvL (a, b)) - R b) - Iint A R (h / 2, a + h / 2) - 1 / 4 * Tri (fq q g A R) a b|
      ≤ |gbar g (cvL (a, b)) - R b| + |Iint A R (h / 2, a + h / 2)|
        + |1 / 4 * Tri (fq q g A R) a b| := by
        have t1 := abs_sub ((gbar g (cvL (a, b)) - R b) - Iint A R (h / 2, a + h / 2))
          (1 / 4 * Tri (fq q g A R) a b)
        have t2 := abs_sub (gbar g (cvL (a, b)) - R b) (Iint A R (h / 2, a + h / 2))
        linarith
    _ ≤ (1 / 4) * Q * Mg * h ^ 2 + ε * h + (1 / 4) * (Q * MP * h ^ 2) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
        have := mul_le_mul_of_nonneg_left hT_bd (by norm_num : (0:ℝ) ≤ 1 / 4)
        linarith
    _ = ((1 / 4) * Q * Mg + (1 / 4) * Q * MP) * h ^ 2 + ε * h := by ring

lemma Dd_zero_pos (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : Dd q g A R a b = 0 := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C, hC⟩ := Dd_small hq hg hA b hb0
  set L := b - a with hL
  have hL0 : 0 < L := by simp only [hL]; linarith
  have key : ∀ η > 0, |Dd q g A R a b| ≤ η := by
    intro η hη
    set ε := η / (2 * L) with hε
    have hε0 : 0 < ε := div_pos hη (by linarith)
    obtain ⟨δ, hδ, hδb⟩ := hC ε hε0
    obtain ⟨n, hn⟩ := exists_nat_gt (L / δ + 2 * |C| * L ^ 2 / η)
    have hn0 : (0:ℝ) < n := by
      have : 0 ≤ L / δ + 2 * |C| * L ^ 2 / η := by positivity
      linarith
    set h := L / n with hh
    have hh0 : 0 < h := div_pos hL0 hn0
    have hnh : (n : ℝ) * h = L := by simp only [hh]; field_simp
    have hhd : h < δ := by
      simp only [hh]
      rw [div_lt_iff₀ hn0]
      have : L / δ < n := by
        have : 0 ≤ 2 * |C| * L ^ 2 / η := by positivity
        linarith
      rw [div_lt_iff₀ hδ] at this; linarith
    have hsum := Dd_sum hq hg hA a h hh0.le n
    rw [hnh, show a + L = b by simp only [hL]; ring] at hsum
    rw [hsum]
    have hterm : ∀ k ∈ Finset.range n, |Dd q g A R (a + k * h) (a + (k + 1) * h)| ≤ |C| * h ^ 2 + ε * h := by
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      have hd : a + (k + 1) * h - (a + k * h) = h := by ring
      have := hδb (a + k * h) (a + (k + 1) * h) (by positivity) (by nlinarith)
        (by nlinarith) (by rw [hd]; exact hhd)
      rw [hd] at this
      exact this.trans (by nlinarith [le_abs_self C, sq_nonneg h])
    calc |∑ k ∈ Finset.range n, Dd q g A R (a + k * h) (a + (k + 1) * h)|
        ≤ ∑ k ∈ Finset.range n, |Dd q g A R (a + k * h) (a + (k + 1) * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (|C| * h ^ 2 + ε * h) := Finset.sum_le_sum hterm
      _ = n * (|C| * h ^ 2 + ε * h) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = |C| * L * h + ε * L := by rw [← hnh]; ring
      _ ≤ η / 2 + η / 2 := by
          apply add_le_add
          · -- |C| L h ≤ η/2  since n > 2|C|L²/η
            have h1 : 2 * |C| * L ^ 2 / η < n := by
              have : 0 ≤ L / δ := by positivity
              linarith
            rw [div_lt_iff₀ hη] at h1
            have e2 : |C| * L * h = |C| * L ^ 2 / n := by simp only [hh]; field_simp
            rw [e2, div_le_iff₀ hn0]
            nlinarith
          · simp only [hε]; field_simp; linarith
      _ = η := by ring
  by_contra hne
  have hpos : 0 < |Dd q g A R a b| := abs_pos.2 hne
  have := key (|Dd q g A R a b| / 2) (by linarith)
  linarith

lemma Psi_zero_low (q : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ) (hg : IsImpulseResponseTail q g R)
    (A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (hp : p.2 + p.1 ≤ 0) : Psi g A R p = 0 := by
  unfold Psi
  by_cases h0 : p.1 ≤ 0
  · rw [if_pos h0]
  · rw [if_neg h0]
    have h0' : 0 < p.1 := lt_of_not_ge h0
    have e1 : ¬ p.1 ≤ p.2 := by intro h; linarith
    have e2 : ¬ |p.2| < p.1 := by
      intro h; have := neg_abs_le p.2; linarith
    rw [if_neg e1, if_neg e2]
    unfold Hfun Iint
    rw [R_nonpos q g R hg _ (by linarith)]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      simp only
      rw [R_nonpos q g R hg _ (by linarith [hs.2])]
      ring

lemma Dd_nonpos (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (A : ℝ × ℝ → ℝ) (u : ℝ) (hu : u ≤ 0) : Dd q g A R u 0 = 0 := by
  unfold Dd Tri
  rw [Psi_zero_low q g R hg A _ (by rw [cvL_add]), intervalIntegral.integral_congr
    (g := fun _ => (0:ℝ))]
  · simp
  · intro w hw
    rw [Set.uIcc_of_le hu] at hw
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro v' hv'
      rw [Set.uIcc_of_le hw.2] at hv'
      simp only
      unfold fq
      rw [Psi_zero_low q g R hg A _ (by rw [cvL_add]; simp only; linarith [hv'.2]), mul_zero]

/-- **Step (f)**: the triangle Volterra identity. -/
lemma Psi_triangle' (hq : Continuous q) (hg : IsImpulseResponseTail q g R)
    (hA : IsAnnihilatorKernel q A) (u v : ℝ) (huv : u ≤ v) (hv : 0 < v) :
    Psi g A R (cvL (u, v)) =
      (1 / 4) * ∫ w in u..v, ∫ v' in w..v, q ((v' - w) / 2) * Psi g A R (cvL (w, v')) := by
  have hD : Dd q g A R u v = 0 := by
    rcases lt_or_ge u 0 with h | h
    · rw [Dd_add hq hg hA h.le hv.le, Dd_nonpos hq hg A u h.le, Dd_zero_pos hq hg hA 0 v le_rfl hv]
      ring
    · rcases eq_or_lt_of_le huv with h' | h'
      · rw [h', Dd_self]
      · exact Dd_zero_pos hq hg hA u v h h'
  unfold Dd Tri fq at hD
  linarith

end




open MeasureTheory Filter Topology
open scoped ContDiff
open Arxiv2608_05214

set_option autoImplicit false

noncomputable section

lemma Psi_continuous (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (τmax : ℝ)
    (hsupp : Function.support q ⊆ Set.Icc 0 τmax) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ)
    (hg : IsImpulseResponseTail q g R) (A : ℝ × ℝ → ℝ) (hA : IsAnnihilatorKernel q A) :
    Continuous (Psi g A R) :=
  Psi_continuous' hq.continuous hg hA

lemma Psi_triangle (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (τmax : ℝ)
    (hsupp : Function.support q ⊆ Set.Icc 0 τmax) (g : ℝ × ℝ → ℝ) (R : ℝ → ℝ)
    (hg : IsImpulseResponseTail q g R) (A : ℝ × ℝ → ℝ) (hA : IsAnnihilatorKernel q A) :
    ∀ u v : ℝ, u ≤ v → 0 < v → Psi g A R (cvL (u, v)) =
      (1 / 4) * ∫ w in u..v, ∫ v' in w..v, q ((v' - w) / 2) * Psi g A R (cvL (w, v')) :=
  fun u v huv hv => Psi_triangle' hq.continuous hg hA u v huv hv

theorem solution (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (τmax : ℝ)
    (hsupp : Function.support q ⊆ Set.Icc 0 τmax)
    (R : ℝ → ℝ) (hR : IsReflectionResponse q R)
    (A : ℝ × ℝ → ℝ) (hA : IsAnnihilatorKernel q A) :
    ∀ τ t : ℝ, 0 < τ → |t| < τ →
      A (τ, t) + R (t + τ) + (∫ s in (-τ)..τ, A (τ, s) * R (s + t)) = 0 := by
  obtain ⟨g, hg⟩ := hR
  have hqc : Continuous q := hq.continuous
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ x, |q x| ≤ Q := by
    have hcs : HasCompactSupport q := by
      apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := τmax))
      intro x hx
      by_contra h
      exact hx (hsupp h)
    obtain ⟨C, hC⟩ := hqc.bounded_above_of_compact_support hcs
    exact ⟨C, fun x => by have := hC x; rwa [Real.norm_eq_abs] at this⟩
  have hQ0 : 0 ≤ Q := le_trans (abs_nonneg _) (hQ 0)
  set F : ℝ × ℝ → ℝ := fun x => Psi g A R (cvL x) with hF
  have hFc : Continuous F :=
    (Psi_continuous q hq τmax hsupp g R hg A hA).comp cvL.toContinuousLinearEquiv.continuous
  have hvol : ∀ a b : ℝ, ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |F (u, v)| ≤ (Q / 4) * ∫ w in u..v, ∫ v' in w..v, |F (w, v')| := by
    intro a b u v _ huv _
    by_cases hv : 0 < v
    · have htri := Psi_triangle q hq τmax hsupp g R hg A hA u v huv hv
      simp only [hF]
      rw [htri, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
      have h1 : |∫ w in u..v, ∫ v' in w..v, q ((v' - w) / 2) * Psi g A R (cvL (w, v'))|
          ≤ ∫ w in u..v, Q * ∫ v' in w..v, |Psi g A R (cvL (w, v'))| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le huv
        · refine Eventually.of_forall fun w hw => ?_
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.norm_integral_le_of_norm_le hw.2
          · refine Eventually.of_forall fun v' _ => ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hQ _) (abs_nonneg _)
          · have hc : Continuous fun v' => |Psi g A R (cvL (w, v'))| :=
              ((hFc.comp (continuous_const.prodMk continuous_id)).abs)
            exact (hc.const_mul Q).intervalIntegrable _ _
        · -- integrability of the outer bound
          have hc : Continuous fun w => ∫ v' in w..v, |Psi g A R (cvL (w, v'))| := by
            have hF2 : Continuous (Function.uncurry fun (w v' : ℝ) => |Psi g A R (cvL (w, v'))|) :=
              (hFc.comp continuous_id).abs
            have e : (fun w => ∫ v' in w..v, |Psi g A R (cvL (w, v'))|) =
                fun w => (∫ v' in (0:ℝ)..v, |Psi g A R (cvL (w, v'))|)
                  - ∫ v' in (0:ℝ)..w, |Psi g A R (cvL (w, v'))| := by
              funext w
              have hcw : Continuous fun v' => |Psi g A R (cvL (w, v'))| :=
                (hFc.comp (continuous_const.prodMk continuous_id)).abs
              rw [intervalIntegral.integral_interval_sub_left (hcw.intervalIntegrable _ _)
                (hcw.intervalIntegrable _ _)]
            rw [e]
            exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
              (μ := volume) (a₀ := 0) hF2 continuous_const).sub
              (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
              (μ := volume) (a₀ := 0) hF2 continuous_id)
          exact (hc.const_mul Q).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul] at h1
      calc 1 / 4 * |∫ w in u..v, ∫ v' in w..v, q ((v' - w) / 2) * Psi g A R (cvL (w, v'))|
          ≤ 1 / 4 * (Q * ∫ w in u..v, ∫ v' in w..v, |Psi g A R (cvL (w, v'))|) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = Q / 4 * ∫ w in u..v, ∫ v' in w..v, |Psi g A R (cvL (w, v'))| := by ring
    · have : F (u, v) = 0 := by
        simp only [hF]
        apply Psi_zero_low q g R hg A
        rw [cvL_add]; simpa using hv
      rw [this, abs_zero]
      apply mul_nonneg (by linarith)
      apply intervalIntegral.integral_nonneg huv
      intro w hw
      exact intervalIntegral.integral_nonneg hw.2 (fun _ _ => abs_nonneg _)
  intro τ t hτ ht
  have hut : t - τ ≤ t + τ := by linarith
  have h0 := gronwall_tri F hFc (t - τ) (t + τ) (Q / 4) (by positivity)
    (fun u v h1 h2 h3 => hvol (t - τ) (t + τ) u v h1 h2 h3) (t - τ) (t + τ) le_rfl hut le_rfl
  have hcv : cvL (t - τ, t + τ) = (τ, t) := by
    rw [cvL_apply]; ext <;> simp <;> ring
  simp only [hF, hcv] at h0
  unfold Psi at h0
  rw [if_neg (not_le.2 hτ), if_neg (by intro h; have := le_abs_self t; linarith),
    if_pos ht] at h0
  unfold Hfun Iint at h0
  simp only at h0
  have hI : ∫ s in (-τ)..τ, Abar A (τ, s) * R (s + t) = ∫ s in (-τ)..τ, A (τ, s) * R (s + t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    simp only
    rw [Abar_eq (show |s| ≤ τ from abs_le.2 hs)]
  rw [hI] at h0
  linarith

