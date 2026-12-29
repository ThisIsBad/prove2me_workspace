import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_MFGLiquidation_Penalized_Setting
import Definitions.Def_MFGLiquidation_Penalized_Decoupled
open MeasureTheory ProbabilityTheory Filter Topology Peng1990.SMP
open scoped ENNReal NNReal

namespace Gb13

open Set


lemma exp_dist_le {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    dist (Real.exp x) (Real.exp y) ≤ Real.exp M * dist x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]; exact this hy hx (le_of_not_ge hxy)
  have hexy : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 hxy
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  have h1 := Real.add_one_le_exp (x - y)
  have h2 : Real.exp x = Real.exp y * Real.exp (x - y) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp y ≤ Real.exp M := Real.exp_le_exp.2 hy
  have h4 : 0 ≤ y - x := by linarith
  calc -(Real.exp x - Real.exp y) = Real.exp y * (1 - Real.exp (x - y)) := by rw [h2]; ring
    _ ≤ Real.exp y * (y - x) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos y).le; linarith
    _ ≤ Real.exp M * (y - x) := mul_le_mul_of_nonneg_right h3 h4
    _ = Real.exp M * -(x - y) := by ring

lemma ac_exp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hM' : ∀ x ∈ uIcc a b, f x ≤ M := fun x hx =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM x hx)
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  have hpos : 0 < Real.exp M + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hf (ε / (Real.exp M + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have h1 := h E hE hlen
  calc ∑ i ∈ Finset.range E.1, dist (Real.exp (f (E.2 i).1)) (Real.exp (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, Real.exp M * dist (f (E.2 i).1) (f (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact exp_dist_le (hM' _ (hE.1 i hi).1) (hM' _ (hE.1 i hi).2)
    _ = Real.exp M * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp M * (ε / (Real.exp M + 1)) := by
        apply mul_le_mul_of_nonneg_left h1.le (Real.exp_pos M).le
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]; nlinarith [Real.exp_pos M]

theorem path_main {T x0 C K γ t : ℝ} (hT : 0 < T) (hγ : 0 < γ) (hK : 0 ≤ K)
    {a b g x : ℝ → ℝ}
    (hg : ∀ s, g s = a s * x s + b s)
    (hx : ∀ s, 0 ≤ s → s ≤ T → IntegrableOn g (Icc 0 s) ∧ x s = x0 - ∫ u in Icc 0 s, g u)
    (ha : IntegrableOn a (Icc 0 t))
    (hC : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s < T →
      Real.exp (-∫ u in Icc r s, a u) ≤ C * ((T - s) / (T - r)))
    (hb : ∀ᵐ s, 0 ≤ s → s < T → |b s| ≤ K * (T - s) ^ γ)
    (ht0 : 0 ≤ t) (htT : t < T) :
    |x t| ≤ (T - t) * (C * |x0| / T + C * K * T ^ γ / γ) := by
  have hIcc : ∀ (f : ℝ → ℝ) (r s : ℝ), r ≤ s → ∫ u in Icc r s, f u = ∫ u in r..s, f u := by
    intro f r s hrs
    rw [intervalIntegral.integral_of_le hrs, integral_Icc_eq_integral_Ioc]
  have haI : IntervalIntegrable a volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 ha
  have hgI : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 (hx t ht0 htT.le).1
  set F : ℝ → ℝ := fun u => ∫ v in (0:ℝ)..u, a v with hF
  set G : ℝ → ℝ := fun u => ∫ v in (0:ℝ)..u, g v with hG
  have hxG : ∀ s, 0 ≤ s → s ≤ T → x s = x0 - G s := by
    intro s hs0 hsT
    rw [(hx s hs0 hsT).2, hIcc g 0 s hs0]
  have hmem0 : (0:ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hFac : AbsolutelyContinuousOnInterval F 0 t :=
    haI.absolutelyContinuousOnInterval_intervalIntegral hmem0
  have hGac : AbsolutelyContinuousOnInterval G 0 t :=
    hgI.absolutelyContinuousOnInterval_intervalIntegral hmem0
  have hEac : AbsolutelyContinuousOnInterval (fun u => Real.exp (F u)) 0 t := ac_exp hFac
  have hcac : AbsolutelyContinuousOnInterval (fun _ : ℝ => x0) 0 t :=
    (LipschitzWith.const x0).lipschitzOnWith.absolutelyContinuousOnInterval
  have hXac : AbsolutelyContinuousOnInterval (fun u => x0 - G u) 0 t := hcac.sub hGac
  have hUac : AbsolutelyContinuousOnInterval (fun u => Real.exp (F u) * (x0 - G u)) 0 t :=
    hEac.fun_mul hXac
  have hFTC := hUac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ s, s ∈ Set.uIoc (0:ℝ) t →
      deriv (fun u => Real.exp (F u) * (x0 - G u)) s = -(Real.exp (F s) * b s) := by
    filter_upwards [haI.ae_hasDerivAt_integral, hgI.ae_hasDerivAt_integral] with s h1 h2 hs
    have hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
    have hdF : HasDerivAt F (a s) s := h1 hs' 0 hmem0
    have hdG : HasDerivAt G (g s) s := h2 hs' 0 hmem0
    have hd : HasDerivAt (fun u => Real.exp (F u) * (x0 - G u))
        (Real.exp (F s) * a s * (x0 - G s) + Real.exp (F s) * (0 - g s)) s :=
      (hdF.exp).mul ((hasDerivAt_const s x0).sub hdG)
    rw [hd.deriv]
    rw [uIcc_of_le ht0] at hs'
    have hxs := hxG s hs'.1 (hs'.2.trans htT.le)
    rw [hg s, ← hxs]; ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_neg] at hFTC
  have hF0 : F 0 = 0 := by simp [hF]
  have hG0 : G 0 = 0 := by simp [hG]
  rw [hF0, hG0, Real.exp_zero, sub_zero, one_mul, ← hxG t ht0 htT.le] at hFTC
  -- hFTC : -∫ s in 0..t, exp (F s) * b s = exp (F t) * x t - x0
  set E := Real.exp (F t) with hE
  have hEpos : 0 < E := Real.exp_pos _
  set I := ∫ s in (0:ℝ)..t, Real.exp (F s) * b s with hI
  -- bound on exp (F s)
  have hexpF : ∀ s, 0 ≤ s → s ≤ t → Real.exp (F s) ≤ E * (C * ((T - t) / (T - s))) := by
    intro s hs0 hst
    have h1 := hC s t hs0 hst htT
    have hsI : IntervalIntegrable a volume 0 s :=
      haI.mono_set (by rw [uIcc_of_le hs0, uIcc_of_le ht0]; exact Icc_subset_Icc le_rfl hst)
    have h2 : ∫ u in Icc s t, a u = F t - F s := by
      rw [hIcc a s t hst, hF]
      exact (intervalIntegral.integral_interval_sub_left haI hsI).symm
    rw [h2] at h1
    have h3 : Real.exp (F s) = E * Real.exp (-(F t - F s)) := by
      rw [hE, ← Real.exp_add]; ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_left h1 hEpos.le
  -- integral of (T - s)^(γ - 1)
  have hcont : ContinuousOn (fun s : ℝ => (T - s) ^ (γ - 1)) (Icc 0 t) := by
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro s hs; left; exact (show (0:ℝ) < T - s by linarith [hs.2]).ne'
  have hint : IntegrableOn (fun s : ℝ => (T - s) ^ (γ - 1)) (Ioc 0 t) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hval : ∫ s in Ioc 0 t, (T - s) ^ (γ - 1) ≤ T ^ γ / γ := by
    rw [← intervalIntegral.integral_of_le ht0]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun u : ℝ => u ^ (γ - 1)) T
    rw [this, integral_rpow (Or.inl (by linarith)), sub_add_cancel, sub_zero]
    apply div_le_div_of_nonneg_right _ hγ.le
    have : 0 ≤ (T - t) ^ γ := Real.rpow_nonneg (by linarith) _
    linarith
  have hIbound : |I| ≤ E * C * (T - t) * K * (T ^ γ / γ) := by
    rw [hI, intervalIntegral.integral_of_le ht0]
    calc |∫ s in Ioc 0 t, Real.exp (F s) * b s|
        ≤ ∫ s in Ioc 0 t, |Real.exp (F s) * b s| := by
          have := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t))
            (fun s => Real.exp (F s) * b s)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∫ s in Ioc 0 t, E * C * (T - t) * K * (T - s) ^ (γ - 1) := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun _ => abs_nonneg _)
          · exact hint.const_mul _
          · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            filter_upwards [hb] with s hbs hs
            have hs0 : 0 ≤ s := hs.1.le
            have hsT : s < T := lt_of_le_of_lt hs.2 htT
            have hb' := hbs hs0 hsT
            have he := hexpF s hs0 hs.2
            have hTs : 0 < T - s := by linarith
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (F s) * |b s| ≤ (E * (C * ((T - t) / (T - s)))) * (K * (T - s) ^ γ) :=
                  mul_le_mul he hb' (abs_nonneg _) ((Real.exp_pos _).le.trans he)
              _ = E * C * (T - t) * K * (T - s) ^ (γ - 1) := by
                  rw [Real.rpow_sub_one hTs.ne']
                  field_simp
      _ = E * C * (T - t) * K * ∫ s in Ioc 0 t, (T - s) ^ (γ - 1) := by
          rw [integral_const_mul]
      _ ≤ E * C * (T - t) * K * (T ^ γ / γ) := by
          have hC0 : 0 ≤ C := by
            have := hC 0 0 le_rfl le_rfl hT
            have hh : (T - 0) / (T - 0) = 1 := div_self (by linarith)
            rw [hh, mul_one] at this
            linarith [Real.exp_pos (-∫ u in Icc (0:ℝ) 0, a u)]
          apply mul_le_mul_of_nonneg_left hval
          have : 0 ≤ T - t := by linarith
          positivity
  have hx0 : |x0| ≤ |x0| * (E * (C * ((T - t) / T))) := by
    have h1 := hC 0 t le_rfl ht0 htT
    rw [hIcc a 0 t ht0, sub_zero] at h1
    have h2 : 1 ≤ E * (C * ((T - t) / T)) := by
      have h3 : Real.exp (-F t) * E = 1 := by rw [hE, ← Real.exp_add]; simp
      have h4 : Real.exp (-F t) * E ≤ C * ((T - t) / T) * E :=
        mul_le_mul_of_nonneg_right h1 hEpos.le
      linarith
    nlinarith [abs_nonneg x0]
  have hmain : E * |x t| ≤ E * ((T - t) * (C * |x0| / T + C * K * T ^ γ / γ)) := by
    have h1 : E * x t = x0 - I := by linarith
    have h2 : E * |x t| = |x0 - I| := by
      rw [← h1, abs_mul, abs_of_pos hEpos]
    rw [h2]
    calc |x0 - I| ≤ |x0| + |I| := abs_sub _ _
      _ ≤ |x0| * (E * (C * ((T - t) / T))) + E * C * (T - t) * K * (T ^ γ / γ) :=
          add_le_add hx0 hIbound
      _ = E * ((T - t) * (C * |x0| / T + C * K * T ^ γ / γ)) := by ring
  exact le_of_mul_le_mul_left hmain hEpos


section Meas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma prog_section_meas {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (τ : ℝ≥0) (ω : Ω) :
    StronglyMeasurable (fun s : ℝ => u (min s.toNNReal τ) ω) := by
  have hm : @Measurable ℝ (Set.Iic τ × Ω) _ (Subtype.instMeasurableSpace.prod (𝓕 τ))
      (fun s => ((⟨min s.toNNReal τ, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic τ), ω)) := by
    refine Measurable.prodMk ?_ measurable_const
    exact (measurable_real_toNNReal.min measurable_const).subtype_mk
  exact (hu τ).comp_measurable hm

lemma prog_joint_meas {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (τ : ℝ≥0) :
    StronglyMeasurable (fun p : Ω × ℝ => u (min p.2.toNNReal τ) p.1) := by
  have hm : @Measurable (Ω × ℝ) (Set.Iic τ × Ω) _ (Subtype.instMeasurableSpace.prod (𝓕 τ))
      (fun p => ((⟨min p.2.toNNReal τ, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic τ), p.1)) := by
    refine Measurable.prodMk ?_ ?_
    · exact ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk
    · exact measurable_fst.mono le_rfl (𝓕.le τ)
  exact (hu τ).comp_measurable hm

lemma ae_sq_int {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (τ : ℝ≥0)
    (h : ∫⁻ ω, ⨆ t ∈ Set.Iic τ, ‖u t ω‖ₑ ^ 2 ∂P < ⊤) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => u (min s.toNNReal τ) ω) (Icc 0 (τ:ℝ)) := by
  set f : Ω × ℝ → ℝ≥0∞ := fun p => ‖u (min p.2.toNNReal τ) p.1‖ₑ ^ 2 with hf
  have hfm : Measurable f := ((prog_joint_meas hu τ).measurable.enorm).pow_const 2
  have hmeas : Measurable (fun ω => ∫⁻ s in Icc 0 (τ:ℝ), f (ω, s)) :=
    hfm.lintegral_prod_right'
  have hle : ∀ ω, ∫⁻ s in Icc 0 (τ:ℝ), f (ω, s)
      ≤ (⨆ t ∈ Set.Iic τ, ‖u t ω‖ₑ ^ 2) * ENNReal.ofReal τ := by
    intro ω
    calc ∫⁻ s in Icc 0 (τ:ℝ), f (ω, s)
        ≤ ∫⁻ s in Icc 0 (τ:ℝ), (⨆ t ∈ Set.Iic τ, ‖u t ω‖ₑ ^ 2) := by
          apply lintegral_mono; intro s
          exact le_iSup₂ (f := fun t (_ : t ∈ Set.Iic τ) => ‖u t ω‖ₑ ^ 2)
            (min s.toNNReal τ) (Set.mem_Iic.2 (min_le_right _ _))
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hfin : ∫⁻ ω, (∫⁻ s in Icc 0 (τ:ℝ), f (ω, s)) ∂P < ⊤ := by
    calc _ ≤ ∫⁻ ω, (⨆ t ∈ Set.Iic τ, ‖u t ω‖ₑ ^ 2) * ENNReal.ofReal τ ∂P := lintegral_mono hle
      _ = (∫⁻ ω, ⨆ t ∈ Set.Iic τ, ‖u t ω‖ₑ ^ 2 ∂P) * ENNReal.ofReal τ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top h ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  have hsm := prog_section_meas hu τ ω
  have hmem : MemLp (fun s : ℝ => u (min s.toNNReal τ) ω) 2 (volume.restrict (Icc 0 (τ:ℝ))) := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simpa [f, ENNReal.rpow_two] using hω
  exact hmem.integrable one_le_two

lemma ae_swap_section {μ : Measure ℝ} [SFinite μ] {P : Measure Ω} [SFinite P]
    {Q : ℝ × Ω → Prop} (h : ∀ᵐ p ∂(μ.prod P), Q p) : ∀ᵐ ω ∂P, ∀ᵐ s ∂μ, Q (s, ω) := by
  have h2 : ∀ᵐ p ∂(P.prod μ), Q p.swap :=
    (Measure.measurePreserving_swap.quasiMeasurePreserving).ae h
  exact Measure.ae_ae_of_ae_prod h2

end Meas

lemma add_sq_le_four (u v : ℝ≥0∞) : (u + v) ^ 2 ≤ 4 * u ^ 2 + 4 * v ^ 2 := by
  rcases le_total u v with h | h
  · calc (u + v) ^ 2 ≤ (v + v) ^ 2 := by gcongr
      _ = 4 * v ^ 2 := by ring
      _ ≤ 4 * u ^ 2 + 4 * v ^ 2 := le_add_self
  · calc (u + v) ^ 2 ≤ (u + u) ^ 2 := by gcongr
      _ = 4 * u ^ 2 := by ring
      _ ≤ 4 * u ^ 2 + 4 * v ^ 2 := le_self_add

end Gb13

open MFGLiquidation.Penalized

theorem solution {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Data Ω k} (hD : D.Standing P) (hA : D.Assumption23 P hD)
    (A : ℝ≥0 → Ω → ℝ) (ZA : Fin (k + 1) → ℝ≥0 → Ω → ℝ) (hRic : IsSingularRiccati hD A ZA)
    (h41 : Assumption41 hD A) (γ : ℝ) (hγ : 0 < γ ∧ γ < min (D.alpha P) (1 / 2))
    (X B Y : ℝ≥0 → Ω → ℝ) (ZB ZY : Fin (k + 1) → ℝ≥0 → Ω → ℝ)
    (h23 : SolvesFBSDE23 hD X Y ZY) (h210 : SolvesFBSDE210 hD A X B ZB)
    (hrel : ∀ t < D.T, Y t =ᵐ[P] fun ω => A t ω * X t ω + B t ω)
    (hcls : ClassFBSDE211 hD γ X B Y ZB ZY) :
    MemH (filtF hD) P D.T 1 X := by
  classical
  have hT : (0:ℝ) < D.T := NNReal.coe_pos.2 hD.T_pos
  set T : ℝ := (D.T : ℝ) with hTdef
  obtain ⟨C0, hC0⟩ := h41
  set C : ℝ := max C0 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC : ∀ᵐ ω ∂P, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s < T →
      Real.exp (-∫ u in Set.Icc r s, A u.toNNReal ω / (2 * D.η u.toNNReal ω))
        ≤ C * ((T - s) / (T - r)) := by
    filter_upwards [hC0] with ω hω r s hr hrs hsT
    refine (hω r s hr hrs hsT).trans ?_
    apply mul_le_mul_of_nonneg_right (le_max_left _ _)
    apply div_nonneg <;> linarith
  obtain ⟨c, hc, hηc⟩ := hA.low_η
  have hηc' : ∀ᵐ p ∂((volume.restrict (Set.Icc (0:ℝ) T)).prod P),
      c ≤ D.η p.1.toNNReal p.2 := hηc
  have hηae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0:ℝ) T)), c ≤ D.η s.toNNReal ω :=
    Gb13.ae_swap_section (Q := fun p : ℝ × Ω => c ≤ D.η p.1.toNNReal p.2) hηc'
  -- truncation times
  let τ : ℕ → ℝ≥0 := fun m => (T - T / ((m : ℝ) + 2)).toNNReal
  have hτval : ∀ m, ((τ m : ℝ≥0) : ℝ) = T - T / ((m : ℝ) + 2) := by
    intro m
    apply Real.coe_toNNReal
    have : T / ((m : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith
  have hτT : ∀ m, τ m < D.T := by
    intro m
    rw [← NNReal.coe_lt_coe, hτval]
    have : 0 < T / ((m : ℝ) + 2) := by positivity
    linarith
  have hAint : ∀ᵐ ω ∂P, ∀ m, IntegrableOn (fun s : ℝ => A (min s.toNNReal (τ m)) ω)
      (Set.Icc 0 ((τ m : ℝ))) := by
    rw [ae_all_iff]; intro m
    exact Gb13.ae_sq_int hRic.1.1 (τ m) (hRic.1.2 (τ m) (hτT m))
  -- the B-supremum
  set S : Ω → ℝ≥0∞ := fun ω =>
    ⨆ t ∈ Set.Iic D.T, ENNReal.ofReal (T - t) ^ (-γ) * ‖B t ω‖ₑ with hSdef
  have hSint : ∫⁻ ω, S ω ^ 2 ∂P < ⊤ := hcls.2.1.2
  set c1 : ℝ := C / T with hc1
  set c2 : ℝ := C * T ^ γ / (2 * c * γ) with hc2
  have hc1pos : 0 < c1 := by positivity
  have hc2pos : 0 < c2 := by
    have : 0 < T ^ γ := Real.rpow_pos_of_pos hT γ
    have := hγ.1
    positivity
  have key : ∀ᵐ ω ∂P, (⨆ t ∈ Set.Iic D.T, ENNReal.ofReal (T - t) ^ (-(1:ℝ)) * ‖X t ω‖ₑ)
      ≤ ENNReal.ofReal c1 * ‖D.𝒳 ω‖ₑ + ENNReal.ofReal c2 * S ω := by
    filter_upwards [h210.1, h23.2.1, hC, hηae, hAint] with ω hX hXT hCω hηω hAω
    by_cases hStop : S ω = ⊤
    · have : ENNReal.ofReal c2 * S ω = ⊤ := by
        rw [hStop]; exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hc2pos).ne'
      rw [this, add_top]; exact le_top
    set K : ℝ := (S ω).toReal / (2 * c) with hK
    have hK0 : 0 ≤ K := by positivity
    let a : ℝ → ℝ := fun s => A s.toNNReal ω / (2 * D.η s.toNNReal ω)
    let b : ℝ → ℝ := fun s => B s.toNNReal ω / (2 * D.η s.toNNReal ω)
    let x : ℝ → ℝ := fun s => X s.toNNReal ω
    let g : ℝ → ℝ := fun s =>
      (A s.toNNReal ω * X s.toNNReal ω + B s.toNNReal ω) / (2 * D.η s.toNNReal ω)
    have hg : ∀ s, g s = a s * x s + b s := by
      intro s; simp only [g, a, b, x]; rw [add_div, mul_div_right_comm]
    have hx : ∀ s, 0 ≤ s → s ≤ T →
        IntegrableOn g (Set.Icc 0 s) ∧ x s = D.𝒳 ω - ∫ u in Set.Icc 0 s, g u := by
      intro s hs0 hsT
      have hle : s.toNNReal ≤ D.T := Real.toNNReal_le_iff_le_coe.2 hsT
      have := hX s.toNNReal hle
      rw [Real.coe_toNNReal _ hs0] at this
      exact this
    have ha : ∀ t, 0 ≤ t → t < T → IntegrableOn a (Set.Icc 0 t) := by
      intro t ht0 htT
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t ≤ (τ m : ℝ) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (T / (T - t))
        refine ⟨m, ?_⟩
        rw [hτval]
        have h1 : 0 < T - t := by linarith
        have h2 : T < ((m : ℝ) + 2) * (T - t) := by
          have := (div_lt_iff₀ h1).1 (show T / (T - t) < (m : ℝ) + 2 by linarith)
          linarith
        have h3 : T / ((m : ℝ) + 2) < T - t := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 (τ m : ℝ) := Set.Icc_subset_Icc le_rfl hm
      refine IntegrableOn.mono_set ?_ hsub
      have hAm := hAω m
      have hτle : (τ m : ℝ) ≤ T := (NNReal.coe_lt_coe.2 (hτT m)).le
      have hηm : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (τ m : ℝ))), c ≤ D.η s.toNNReal ω :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl hτle) hηω
      refine Integrable.mono' (hAm.norm.const_mul (1 / (2 * c))) ?_ ?_
      · have h1 := Gb13.prog_section_meas hRic.1.1 (τ m) ω
        have h2 := Gb13.prog_section_meas hA.prog_η (τ m) ω
        have h3 : AEStronglyMeasurable (fun s : ℝ => A (min s.toNNReal (τ m)) ω /
            (2 * D.η (min s.toNNReal (τ m)) ω)) (volume.restrict (Set.Icc 0 (τ m : ℝ))) :=
          (h1.measurable.div (h2.measurable.const_mul 2)).aestronglyMeasurable
        refine h3.congr ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall (fun s hs => ?_)
        have : min s.toNNReal (τ m) = s.toNNReal :=
          min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)
        simp only [a, this]
      · have hmin : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (τ m : ℝ))), s ∈ Set.Icc 0 (τ m : ℝ) :=
          ae_restrict_mem measurableSet_Icc
        filter_upwards [hηm, hmin] with s hs hsm
        have : min s.toNNReal (τ m) = s.toNNReal :=
          min_eq_left (Real.toNNReal_le_iff_le_coe.2 hsm.2)
        rw [this]
        simp only [a, Real.norm_eq_abs]
        have h2η : 0 < 2 * D.η s.toNNReal ω := by linarith
        calc |A s.toNNReal ω / (2 * D.η s.toNNReal ω)|
            = |A s.toNNReal ω| / (2 * D.η s.toNNReal ω) := by rw [abs_div, abs_of_pos h2η]
          _ ≤ |A s.toNNReal ω| / (2 * c) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
          _ = 1 / (2 * c) * |A s.toNNReal ω| := by ring
    have hb : ∀ᵐ s, 0 ≤ s → s < T → |b s| ≤ K * (T - s) ^ γ := by
      have hη2 := (ae_restrict_iff' measurableSet_Icc).1 hηω
      filter_upwards [hη2] with s hs hs0 hsT
      have hη := hs ⟨hs0, hsT.le⟩
      have hmem : s.toNNReal ∈ Set.Iic D.T := Real.toNNReal_le_iff_le_coe.2 hsT.le
      have hBle : ENNReal.ofReal (T - (s.toNNReal : ℝ)) ^ (-γ) * ‖B s.toNNReal ω‖ₑ ≤ S ω :=
        le_iSup₂ (f := fun t (_ : t ∈ Set.Iic D.T) =>
          ENNReal.ofReal (T - t) ^ (-γ) * ‖B t ω‖ₑ) s.toNNReal hmem
      rw [Real.coe_toNNReal _ hs0] at hBle
      have hTs : 0 < T - s := by linarith
      rw [ENNReal.ofReal_rpow_of_pos hTs, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hTs.le _)] at hBle
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hStop).1 hBle
      have hpos : 0 < (T - s) ^ γ := Real.rpow_pos_of_pos hTs γ
      rw [Real.rpow_neg hTs.le] at h1
      have h2 := (inv_mul_le_iff₀ hpos).1 h1
      have h2η : 0 < 2 * D.η s.toNNReal ω := by linarith
      calc |b s| = |B s.toNNReal ω| / (2 * D.η s.toNNReal ω) := by
            simp only [b]; rw [abs_div, abs_of_pos h2η]
        _ ≤ |B s.toNNReal ω| / (2 * c) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
        _ ≤ ((T - s) ^ γ * (S ω).toReal) / (2 * c) := by gcongr
        _ = K * (T - s) ^ γ := by simp only [hK]; ring
    refine iSup₂_le fun t ht => ?_
    rcases eq_or_lt_of_le (show t ≤ D.T from ht) with hteq | htlt
    · rw [hteq, hXT]; simp
    have htT : (t:ℝ) < T := NNReal.coe_lt_coe.2 htlt
    have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
    have hbnd := Gb13.path_main (a := a) (b := b) (g := g) (x := x) hT hγ.1 hK0 hg hx
      (ha t ht0 htT) hCω hb ht0 htT
    have hxt : x t = X t ω := by simp only [x, Real.toNNReal_coe]
    rw [hxt] at hbnd
    have hTt : 0 < T - t := by linarith
    have hineq : (T - t)⁻¹ * |X t ω| ≤ c1 * |D.𝒳 ω| + c2 * (S ω).toReal := by
      have h1 : (T - t)⁻¹ * |X t ω|
          ≤ (T - t)⁻¹ * ((T - t) * (C * |D.𝒳 ω| / T + C * K * T ^ γ / γ)) :=
        mul_le_mul_of_nonneg_left hbnd (by positivity)
      have h2 : (T - t)⁻¹ * ((T - t) * (C * |D.𝒳 ω| / T + C * K * T ^ γ / γ))
          = c1 * |D.𝒳 ω| + c2 * (S ω).toReal := by
        simp only [hc1, hc2, hK]
        have := hγ.1
        field_simp
      linarith
    calc ENNReal.ofReal (T - t) ^ (-(1:ℝ)) * ‖X t ω‖ₑ
        = ENNReal.ofReal ((T - t)⁻¹ * |X t ω|) := by
          rw [ENNReal.ofReal_rpow_of_pos hTt, Real.rpow_neg_one, Real.enorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (c1 * |D.𝒳 ω| + c2 * (S ω).toReal) := ENNReal.ofReal_le_ofReal hineq
      _ = ENNReal.ofReal c1 * ‖D.𝒳 ω‖ₑ + ENNReal.ofReal c2 * S ω := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hc1pos.le, ENNReal.ofReal_mul hc2pos.le,
            ENNReal.ofReal_toReal hStop, Real.enorm_eq_ofReal_abs]
  refine ⟨h210.2.1, ?_⟩
  have hX2 : ∫⁻ ω, ‖D.𝒳 ω‖ₑ ^ 2 ∂P < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num)
      (by norm_num)).1 hA.init_L2.2
    simpa [ENNReal.rpow_two] using this
  have hmeas : Measurable fun ω => 4 * (ENNReal.ofReal c1 ^ 2 * ‖D.𝒳 ω‖ₑ ^ 2) := by
    have := hD.init_meas
    fun_prop
  show ∫⁻ ω, (⨆ t ∈ Set.Iic D.T, ENNReal.ofReal (T - t) ^ (-(1:ℝ)) * ‖X t ω‖ₑ) ^ 2 ∂P < ⊤
  calc ∫⁻ ω, (⨆ t ∈ Set.Iic D.T, ENNReal.ofReal (T - t) ^ (-(1:ℝ)) * ‖X t ω‖ₑ) ^ 2 ∂P
      ≤ ∫⁻ ω, (4 * (ENNReal.ofReal c1 ^ 2 * ‖D.𝒳 ω‖ₑ ^ 2)
          + 4 * (ENNReal.ofReal c2 ^ 2 * S ω ^ 2)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [key] with ω hω
        calc _ ≤ (ENNReal.ofReal c1 * ‖D.𝒳 ω‖ₑ + ENNReal.ofReal c2 * S ω) ^ 2 := by gcongr
          _ ≤ _ := by
            have := Gb13.add_sq_le_four (ENNReal.ofReal c1 * ‖D.𝒳 ω‖ₑ) (ENNReal.ofReal c2 * S ω)
            rwa [mul_pow, mul_pow] at this
    _ = ∫⁻ ω, 4 * (ENNReal.ofReal c1 ^ 2 * ‖D.𝒳 ω‖ₑ ^ 2) ∂P
          + ∫⁻ ω, 4 * (ENNReal.ofReal c2 ^ 2 * S ω ^ 2) ∂P := lintegral_add_left hmeas _
    _ < ⊤ := by
        apply ENNReal.add_lt_top.2; constructor
        · rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by finiteness)]
          exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by finiteness) hX2)
        · rw [lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by finiteness)]
          exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by finiteness) hSint)
