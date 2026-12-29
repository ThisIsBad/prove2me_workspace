import Definitions.Def_NobaMAP2020_LocalModel
import Definitions.Def_NobaMAP2020_ScaleCandidates
import Theorems.Thm_PerezBailout2018_main_results
import Theorems.Thm_NobaMAP2020_Local_weightedCausalSliceContinuous
import Theorems.Thm_NobaMAP2020_Local_continuousShiftedCausalConvolution
import Theorems.Thm_NobaMAP2020_Local_terminalSlopeClosedBounds
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical PerezRefracted2018
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

namespace NobaMAP2020.Local.H43

lemma mono_of_causal (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (hn : ∀ y ≥ 0, 0 ≤ V y)
    (hm : MonotoneOn V (Ici 0)) : Monotone V := by
  intro a c hac
  rcases lt_or_ge c 0 with hc | hc
  · rw [h0 a (lt_of_le_of_lt hac hc), h0 c hc]
  · rcases lt_or_ge a 0 with ha | ha
    · rw [h0 a ha]; exact hn c hc
    · exact hm (mem_Ici.2 ha) (mem_Ici.2 hc) hac

lemma nonneg_of_causal (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (hn : ∀ y ≥ 0, 0 ≤ V y)
    (y : ℝ) : 0 ≤ V y := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [h0 y hy]
  · exact hn y hy

lemma wbar_nonpos (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (y : ℝ) (hy : y ≤ 0) :
    Wbar V y = 0 := by
  unfold Wbar
  rw [intervalIntegral.integral_of_ge hy, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => h0 x hx.2), neg_zero]

lemma wbar_mono (V : ℝ → ℝ) (hm : Monotone V) (hn : ∀ y, 0 ≤ V y) : Monotone (Wbar V) := by
  intro a c hac
  unfold Wbar
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := volume) (a := 0) (b := a))
    (hm.intervalIntegrable (μ := volume) (a := a) (b := c))
  have hnn : 0 ≤ ∫ x in a..c, V x := intervalIntegral.integral_nonneg hac (fun x _ => hn x)
  linarith

lemma wbar_cont (V : ℝ → ℝ) (hm : Monotone V) : Continuous (Wbar V) :=
  intervalIntegral.continuous_primitive (fun _ _ => hm.intervalIntegrable) 0

lemma wbar_nonneg (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (hm : Monotone V) (hn : ∀ y, 0 ≤ V y)
    (y : ℝ) : 0 ≤ Wbar V y := by
  rcases le_total y 0 with hy | hy
  · rw [wbar_nonpos V h0 y hy]
  · have h := wbar_mono V hm hn hy
    rwa [wbar_nonpos V h0 0 le_rfl] at h

lemma wbar_hasDeriv_zero (V : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (hm : Monotone V)
    (hc : ContinuousOn V (Ici 0)) (hV0 : V 0 = 0) : HasDerivAt (Wbar V) 0 0 := by
  have hcont : ContinuousAt V 0 := by
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, hc.continuousWithinAt self_mem_Ici⟩
    refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Iic 0) 0).congr
      (fun y hy => ?_) hV0
    rcases (mem_Iic.1 hy).lt_or_eq with h | h
    · exact h0 y h
    · rw [h, hV0]
  have h := intervalIntegral.integral_hasDerivAt_right (f := V) (a := 0) (b := 0)
    hm.intervalIntegrable hm.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  rw [hV0] at h
  exact h

lemma conv_zero_of_le (V g : ℝ → ℝ) (h0 : ∀ y < 0, V y = 0) (b x : ℝ) (hx : x ≤ b) :
    (∫ y in b..x, V (x-y) * g y) = 0 := by
  rw [intervalIntegral.integral_of_ge hx, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  intro y hy
  rw [h0 (x - y) (by linarith [hy.1]), zero_mul]

/-- The terminal-payoff part of the candidate value (4.5). -/
def Tterm (W WY : ScaleFamily) (δ b α φ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
    w 0 / α +
    (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z *
      (shiftedTail (W α) φ b z / (α*barrierTail (W α) φ b) * occupationFactor W WY α δ b x -
        (Wbar (W α) (x-z) + δ * ∫ y in b..x, WY α (x-y)*W α (y-z)))) +
    (∫ z in Ioi b, candidateRightSlope w z *
      (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ b) * occupationFactor W WY α δ b x -
        Wbar (WY α) (x-z)))

lemma cv_eq (W WY : ScaleFamily) (δ β b α φ μ r : ℝ) (w : ℝ → ℝ) :
    candidateValue W WY δ β b α φ μ r w = fun x =>
      PerezBailout2018.candidateValue W WY δ β b α φ μ x + r * Tterm W WY δ b α φ w x := rfl

def Aterm (W : ScaleFamily) (α φ b z : ℝ) : ℝ :=
  shiftedTail (W α) φ b z / (α*barrierTail (W α) φ b)

def K2term (W : ScaleFamily) (δ α φ b : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ z in Ioi b, candidateRightSlope w z * (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ b))

def Gterm (W : ScaleFamily) (α b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in Ioo (0:ℝ) b, candidateRightSlope w z * Wbar (W α) (x - z)

lemma T_le (W WY : ScaleFamily) (δ b α φ : ℝ) (w : ℝ → ℝ)
    (hY0 : ∀ y < 0, WY α y = 0) (x : ℝ) (hx : x ≤ b) :
    Tterm W WY δ b α φ w x = w 0 / α +
      (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z *
        (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z))) +
      Z W α x * K2term W δ α φ b w := by
  have hO : occupationFactor W WY α δ b x = Z W α x := by
    unfold occupationFactor
    rw [conv_zero_of_le (WY α) (W α) hY0 b x hx, mul_zero, add_zero]
  have hI : ∀ z, (∫ y in b..x, WY α (x-y) * W α (y-z)) = 0 :=
    fun z => conv_zero_of_le (WY α) (fun y => W α (y-z)) hY0 b x hx
  unfold Tterm Aterm K2term
  rw [hO]
  simp only [hI, mul_zero, add_zero]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
  beta_reduce
  rw [wbar_nonpos (WY α) hY0 (x - z) (by linarith [mem_Ioi.1 hz])]
  ring

lemma T_struct (W WY : ScaleFamily) (δ β b α φ : ℝ) (w : ℝ → ℝ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hW0 : ∀ y < 0, W α y = 0) (hWn : ∀ y ≥ 0, 0 ≤ W α y) (hWm : MonotoneOn (W α) (Ici 0))
    (hY0 : ∀ y < 0, WY α y = 0)
    (hs : ∀ z ≥ 0, candidateRightSlope w z ∈ Icc 0 β) (hb : 0 < b) :
    ∃ C : ℝ, ∃ G : ℝ → ℝ, (∀ x ≤ b, Tterm W WY δ b α φ w x = w 0 / α + Z W α x * C - G x) ∧
      ∀ x, |G x| ≤ β * b * Wbar (W α) x := by
  have hWmono : Monotone (W α) := mono_of_causal (W α) hW0 hWn hWm
  have hWnn : ∀ y, 0 ≤ W α y := nonneg_of_causal (W α) hW0 hWn
  have hWbc : Continuous (Wbar (W α)) := wbar_cont (W α) hWmono
  have hWbmono : Monotone (Wbar (W α)) := wbar_mono (W α) hWmono hWnn
  have hWbnn : ∀ y, 0 ≤ Wbar (W α) y := wbar_nonneg (W α) hW0 hWmono hWnn
  have hsm : Measurable (candidateRightSlope w) := measurable_derivWithin_Ioi w
  have hbound : ∀ x, ∀ z ∈ Ioo (0:ℝ) b,
      ‖candidateRightSlope w z * Wbar (W α) (x - z)‖ ≤ β * Wbar (W α) x := by
    intro x z hz
    have h1 := hs z (le_of_lt hz.1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (hWbnn _)]
    exact mul_le_mul h1.2 (hWbmono (by linarith [hz.1])) (hWbnn _) hβ
  have hgi : ∀ x, IntegrableOn (fun z => candidateRightSlope w z * Wbar (W α) (x - z))
      (Ioo (0:ℝ) b) := by
    intro x
    have hm2 : Measurable (fun z => Wbar (W α) (x - z)) :=
      (hWbc.comp (continuous_sub_left x)).measurable
    exact Measure.integrableOn_of_bounded (M := β * Wbar (W α) x) measure_Ioo_lt_top.ne
      (hsm.mul hm2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo (hbound x))
  have hGb : ∀ x, |Gterm W α b w x| ≤ β * b * Wbar (W α) x := by
    intro x
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top (hbound x)
    rw [Real.volume_real_Ioo_of_le hb.le, sub_zero, Real.norm_eq_abs] at h
    unfold Gterm
    exact h.trans_eq (by ring)
  by_cases hint : IntegrableOn (fun z => candidateRightSlope w z * Aterm W α φ b z)
      (Ioo (0:ℝ) b)
  · refine ⟨(∫ z in Ioo (0:ℝ) b, candidateRightSlope w z * Aterm W α φ b z) +
      K2term W δ α φ b w, Gterm W α b w, fun x hx => ?_, hGb⟩
    rw [T_le W WY δ b α φ w hY0 x hx]
    have key : (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z *
        (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z))) =
        Z W α x * (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z * Aterm W α φ b z) -
          Gterm W α b w x := by
      unfold Gterm
      rw [← integral_const_mul, ← integral_sub (Integrable.const_mul hint _) (hgi x)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun z _ => ?_)
      beta_reduce
      ring
    rw [key]
    ring
  · refine ⟨K2term W δ α φ b w, fun _ => 0, fun x hx => ?_, fun x => ?_⟩
    · rw [T_le W WY δ b α φ w hY0 x hx]
      have key : (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z *
          (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z))) = 0 := by
        apply integral_undef
        intro hI
        apply hint
        have hZ : Z W α x ≠ 0 := by
          have h1 := mul_nonneg hα.le (hWbnn x)
          show 1 + α * Wbar (W α) x ≠ 0
          exact ne_of_gt (by linarith)
        have h3 : IntegrableOn (fun z => candidateRightSlope w z *
            (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z)) +
            candidateRightSlope w z * Wbar (W α) (x - z)) (Ioo (0:ℝ) b) := hI.add (hgi x)
        have h4 : IntegrableOn (fun z => (Z W α x)⁻¹ * (candidateRightSlope w z *
            (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z)) +
            candidateRightSlope w z * Wbar (W α) (x - z))) (Ioo (0:ℝ) b) :=
          Integrable.const_mul h3 _
        refine h4.congr_fun (fun z _ => ?_) measurableSet_Ioo
        beta_reduce
        have e : candidateRightSlope w z * (Aterm W α φ b z * Z W α x - Wbar (W α) (x-z)) +
            candidateRightSlope w z * Wbar (W α) (x - z) =
            Z W α x * (candidateRightSlope w z * Aterm W α φ b z) := by ring
        rw [e, inv_mul_cancel_left₀ hZ]
      rw [key]
      ring
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg hβ hb.le) (hWbnn x)

lemma T_zero (W WY : ScaleFamily) (δ β α φ : ℝ) (w : ℝ → ℝ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hφ : 0 < φ)
    (hW0 : ∀ y < 0, W α y = 0) (hWn : ∀ y ≥ 0, 0 ≤ W α y) (hWm : MonotoneOn (W α) (Ici 0))
    (hY0 : ∀ y < 0, WY α y = 0) (hYn : ∀ y ≥ 0, 0 ≤ WY α y) (hYm : MonotoneOn (WY α) (Ici 0))
    (hYc : ContinuousOn (WY α) (Ici 0))
    (hs : ∀ z ≥ 0, candidateRightSlope w z ∈ Icc 0 β) :
    ContinuousAt (Tterm W WY δ 0 α φ w) 0 := by
  have hWmono : Monotone (W α) := mono_of_causal (W α) hW0 hWn hWm
  have hYmono : Monotone (WY α) := mono_of_causal (WY α) hY0 hYn hYm
  have hYnn : ∀ y, 0 ≤ WY α y := nonneg_of_causal (WY α) hY0 hYn
  have hWbc : Continuous (Wbar (W α)) := wbar_cont (W α) hWmono
  have hYbc : Continuous (Wbar (WY α)) := wbar_cont (WY α) hYmono
  have hYbmono : Monotone (Wbar (WY α)) := wbar_mono (WY α) hYmono hYnn
  have hYbnn : ∀ y, 0 ≤ Wbar (WY α) y := wbar_nonneg (WY α) hY0 hYmono hYnn
  have hsm : Measurable (candidateRightSlope w) := measurable_derivWithin_Ioi w
  have hsB : IntegrableOn (fun z => candidateRightSlope w z *
      (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ 0))) (Ioi 0) := by
    have he : IntegrableOn (fun z : ℝ => Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ 0))
        (Ioi 0) := Integrable.div_const (exp_neg_integrableOn_Ioi 0 hφ) _
    exact Integrable.bdd_mul (c := β) he hsm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun z hz => by
        have h1 := hs z (le_of_lt hz)
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        exact h1.2))
  have hFi : ∀ x, IntegrableOn (fun z => candidateRightSlope w z * Wbar (WY α) (x - z))
      (Ioi 0) := by
    intro x
    have hsplit : Ioi (0:ℝ) = Ioc 0 (max x 0) ∪ Ioi (max x 0) :=
      (Ioc_union_Ioi_eq_Ioi (le_max_right x 0)).symm
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hm2 : Measurable (fun z => Wbar (WY α) (x - z)) :=
        (hYbc.comp (continuous_sub_left x)).measurable
      refine Measure.integrableOn_of_bounded (M := β * Wbar (WY α) x) measure_Ioc_lt_top.ne
        (hsm.mul hm2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun z hz => ?_))
      have h1 := hs z (le_of_lt hz.1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (hYbnn _)]
      exact mul_le_mul h1.2 (hYbmono (by linarith [hz.1])) (hYbnn _) hβ
    · refine (integrableOn_zero (μ := volume)).congr_fun (fun z hz => ?_) measurableSet_Ioi
      have hz' : x - z ≤ 0 := by linarith [le_max_left x 0, mem_Ioi.1 hz]
      show (0:ℝ) = candidateRightSlope w z * Wbar (WY α) (x - z)
      rw [wbar_nonpos (WY α) hY0 _ hz', mul_zero]
  have hO : Continuous (fun x => occupationFactor W WY α δ 0 x) := by
    have hconv : Continuous (fun x => ∫ y in (0:ℝ)..x, WY α (x-y) * W α y) :=
      continuousShiftedCausalConvolution (WY α) (W α) hY0 hYmono hYnn hYc 0 (fun M _ => by
        have h := MonotoneOn.integrableOn_isCompact (μ := volume) isCompact_Icc
          (hWmono.monotoneOn (Icc 0 M))
        simp only [zero_add]
        exact h.mono_set Ioc_subset_Icc_self)
    show Continuous (fun x => (1 + α * Wbar (W α) x) + α*δ * ∫ y in (0:ℝ)..x, WY α (x-y)*W α y)
    exact (continuous_const.add (continuous_const.mul hWbc)).add (continuous_const.mul hconv)
  have hF : ContinuousAt
      (fun x => ∫ z in Ioi (0:ℝ), candidateRightSlope w z * Wbar (WY α) (x - z)) 0 := by
    have hon := weightedCausalSliceContinuous (Wbar (WY α)) (candidateRightSlope w)
      (fun y hy => wbar_nonpos (WY α) hY0 y hy.le) hYbc.measurable hYbc.continuousOn hsm β hβ
      (fun y hy => by
        have h1 := hs y hy
        rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
        exact h1.2)
      (Ioi 0) measurableSet_Ioi subset_rfl
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, hon.continuousWithinAt self_mem_Ici⟩
    have hzero : ∀ x ≤ (0:ℝ),
        (∫ z in Ioi (0:ℝ), candidateRightSlope w z * Wbar (WY α) (x - z)) = 0 := by
      intro x hx
      refine setIntegral_eq_zero_of_forall_eq_zero (fun z hz => ?_)
      beta_reduce
      rw [wbar_nonpos (WY α) hY0 _ (by linarith [mem_Ioi.1 hz]), mul_zero]
    exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Iic 0) 0).congr
      (fun y hy => hzero y hy) (hzero 0 le_rfl)
  have hT : ∀ x, Tterm W WY δ 0 α φ w x = w 0 / α +
      (occupationFactor W WY α δ 0 x * (∫ z in Ioi (0:ℝ), candidateRightSlope w z *
        (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ 0))) -
       ∫ z in Ioi (0:ℝ), candidateRightSlope w z * Wbar (WY α) (x - z)) := by
    intro x
    unfold Tterm
    rw [Ioo_self, Measure.restrict_empty, integral_zero_measure, add_zero,
      ← integral_const_mul, ← integral_sub (Integrable.const_mul hsB _) (hFi x)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun z _ => ?_)
    beta_reduce
    ring
  have hfun : Tterm W WY δ 0 α φ w = fun x => w 0 / α +
      (occupationFactor W WY α δ 0 x * (∫ z in Ioi (0:ℝ), candidateRightSlope w z *
        (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ 0))) -
       ∫ z in Ioi (0:ℝ), candidateRightSlope w z * Wbar (WY α) (x - z)) := funext hT
  rw [hfun]
  exact continuousAt_const.add ((hO.continuousAt.mul continuousAt_const).sub hF)

theorem main' {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (δ α r β b : ℝ)
    (hX : PerezBailout2018.Standing X δ) (hα : 0 < α) (hβ : 1 < β) (hb : 0 ≤ b)
    (w : ℝ → ℝ) (hw : TerminalPayoff β w) (W WY : ScaleFamily) (hW : IsScalePair X δ W WY) :
    ContinuousAt (candidateValue W WY δ β b α (phiY X δ α) (PerezYamazaki2018.mean X) r w) 0 ∧
    (¬ X.BoundedVariation → 0 < b →
      HasDerivAt (candidateValue W WY δ β b α (phiY X δ α) (PerezYamazaki2018.mean X) r w)
        β 0) := by
  obtain ⟨-, -, -, -, h5, -, h7, -, -, -, -, -, h13, -⟩ :=
    PerezBailout2018.main_results (P := P) (F := F)
  obtain ⟨hPBc, -, hPBd⟩ := h13 X δ β b α hX hβ hα hb W WY hW
  obtain ⟨hW0, hWn, hWc, hWm, -⟩ := hW.1 α hα.le
  obtain ⟨hY0, hYn, hYc, hYm, -⟩ := hW.2 α hα.le
  have hs : ∀ z ≥ 0, candidateRightSlope w z ∈ Icc 0 β :=
    fun z hz => (terminalSlopeClosedBounds β w hw).1 z hz
  have hβ0 : 0 ≤ β := by linarith
  have hWmono : Monotone (W α) := mono_of_causal (W α) hW0 hWn hWm
  have hWbc : Continuous (Wbar (W α)) := wbar_cont (W α) hWmono
  have hwb0 : Wbar (W α) 0 = 0 := wbar_nonpos (W α) hW0 0 le_rfl
  have hWbnn : ∀ y, 0 ≤ Wbar (W α) y :=
    wbar_nonneg (W α) hW0 hWmono (nonneg_of_causal (W α) hW0 hWn)
  have hZc : Continuous (fun x => Z W α x) := by
    show Continuous (fun x => 1 + α * Wbar (W α) x)
    exact continuous_const.add (continuous_const.mul hWbc)
  rw [cv_eq]
  have hTc : ContinuousAt (Tterm W WY δ b α (phiY X δ α) w) 0 := by
    rcases hb.lt_or_eq with hbpos | hb0
    · obtain ⟨C, G, hTeq, hGb⟩ :=
        T_struct W WY δ β b α (phiY X δ α) w hα hβ0 hW0 hWn hWm hY0 hs hbpos
      have hev : Tterm W WY δ b α (phiY X δ α) w =ᶠ[𝓝 0]
          fun x => w 0 / α + Z W α x * C - G x := by
        filter_upwards [Iic_mem_nhds hbpos] with x hx using hTeq x hx
      have hG0 : G 0 = 0 := by
        have h := hGb 0
        rw [hwb0, mul_zero] at h
        exact abs_nonpos_iff.1 h
      have hGt : Tendsto G (𝓝 0) (𝓝 0) := by
        have h := (hWbc.tendsto 0).const_mul (β * b)
        rw [hwb0, mul_zero] at h
        exact squeeze_zero_norm (fun x => by rw [Real.norm_eq_abs]; exact hGb x) h
      have hGc : ContinuousAt G 0 := by
        rw [ContinuousAt, hG0]; exact hGt
      exact (continuousAt_congr hev).2
        ((continuousAt_const.add (hZc.continuousAt.mul continuousAt_const)).sub hGc)
    · subst hb0
      exact T_zero W WY δ β α (phiY X δ α) w hα hβ0 (h5 X δ α 0 hX hα le_rfl W WY hW).1
        hW0 hWn hWm hY0 hYn hYm hYc hs
  refine ⟨hPBc.add (continuousAt_const.mul hTc), fun hBV hbpos => ?_⟩
  obtain ⟨hPBd', -⟩ := hPBd hbpos hBV
  have hWa0 : W α 0 = 0 := ((h7 X δ α hX hα.le W WY hW).2.2.1 hBV).1
  obtain ⟨C, G, hTeq, hGb⟩ :=
    T_struct W WY δ β b α (phiY X δ α) w hα hβ0 hW0 hWn hWm hY0 hs hbpos
  have hev : Tterm W WY δ b α (phiY X δ α) w =ᶠ[𝓝 0]
      fun x => w 0 / α + Z W α x * C - G x := by
    filter_upwards [Iic_mem_nhds hbpos] with x hx using hTeq x hx
  have hG0 : G 0 = 0 := by
    have h := hGb 0
    rw [hwb0, mul_zero] at h
    exact abs_nonpos_iff.1 h
  have hWbd : HasDerivAt (Wbar (W α)) 0 0 := wbar_hasDeriv_zero (W α) hW0 hWmono hWc hWa0
  have hZd : HasDerivAt (fun x => Z W α x) 0 0 := by
    have h := (hWbd.const_mul α).const_add 1
    rw [mul_zero] at h
    exact h
  have hGd : HasDerivAt G 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO
      (Asymptotics.IsBigO.of_bound (β * b) (Eventually.of_forall fun x => ?_)) hWbd.isLittleO
    simp only [hG0, hwb0, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (hWbnn x)]
    exact hGb x
  have h1 := ((hZd.mul_const C).const_add (w 0 / α)).sub hGd
  simp only [zero_mul, sub_zero] at h1
  have hTd : HasDerivAt (Tterm W WY δ b α (phiY X δ α) w) 0 0 := h1.congr_of_eventuallyEq hev
  have h2 := hPBd'.add (hTd.const_mul r)
  rw [mul_zero, add_zero] at h2
  exact h2

end NobaMAP2020.Local.H43

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P F) (δ q r β b : ℝ)
    (hX : NobaMAP2020.Local.Standing X δ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (hb : 0 ≤ b)
    (w : ℝ→ℝ) (hw : NobaMAP2020.Local.TerminalPayoff β w) (W WY : ScaleFamily)
    (hW : IsScalePair X δ W WY) :
    let v := NobaMAP2020.Local.candidateValue W WY δ β b (q+r) (phiY X δ (q+r))
      (PerezYamazaki2018.mean X) r w
    ContinuousAt v 0 ∧ (¬ X.BoundedVariation → 0 < b → HasDerivAt v β 0) := by
  intro v
  exact NobaMAP2020.Local.H43.main' X δ (q+r) r β b hX (by linarith) hβ hb w hw W WY hW
