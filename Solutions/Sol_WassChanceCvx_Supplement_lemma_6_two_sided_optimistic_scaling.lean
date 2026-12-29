import Mathlib
import Definitions.Def_JointMixND_QuadOT_Supplement_Elliptical
import Definitions.Def_WassChanceCvx_Supplement_twoSidedOptimisticSet
import Definitions.Def_WassChanceCvx_Supplement_primitiveOptimisticSet
import Definitions.Def_WassChanceCvx_Supplement_ellipDualNorm
import Definitions.Def_WassChanceCvx_Supplement_refLaw0
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace Gb4L6

theorem integrable_of_bdd {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (f : E → ℝ) (hf : Measurable f) (C : ℝ) (h0 : ∀ x, 0 ≤ f x) (hC : ∀ x, f x ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact hC x)

theorem exists_level {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (D : E → ℝ) (q : ℝ) (hq : q < 1) :
    ∃ R : ℝ, 0 ≤ R ∧ q ≤ P.real {ζ | D ζ ≤ R} := by
  have hmono : Monotone (fun n : ℕ => {ζ | D ζ ≤ (n : ℝ)}) := by
    intro m n hmn ζ hζ
    simp only [Set.mem_ofPred_eq] at hζ ⊢
    exact hζ.trans (by exact_mod_cast hmn)
  have hU : (⋃ n : ℕ, {ζ | D ζ ≤ (n : ℝ)}) = Set.univ := by
    ext ζ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (D ζ)
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU, measure_univ] at ht
  have hq' : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hq
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hq')).exists
  refine ⟨n, n.cast_nonneg, ?_⟩
  show q ≤ (P {ζ | D ζ ≤ (n : ℝ)}).toReal
  calc q ≤ max q 0 := le_max_left _ _
    _ = (ENNReal.ofReal q).toReal := ENNReal.toReal_ofReal'.symm
    _ ≤ (P {ζ | D ζ ≤ (n : ℝ)}).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hn.le

theorem bdd {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (D : E → ℝ) (hD : Measurable D) (hD0 : ∀ ζ, 0 ≤ D ζ) (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    BddBelow (Set.range fun γ : ℝ => γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) := by
  obtain ⟨R, hR0, hR⟩ := exists_level P D ϵ hϵ1
  refine ⟨-R, ?_⟩
  rintro _ ⟨γ, rfl⟩
  have hint : Integrable (fun ζ => max (-D ζ - γ) 0) P :=
    integrable_of_bdd P _ ((hD.neg.sub_const γ).max measurable_const) (max (-γ) 0)
      (fun ζ => le_max_right _ _) (fun ζ => max_le_max (by linarith [hD0 ζ]) le_rfl)
  have hG0 : 0 ≤ ∫ ζ, max (-D ζ - γ) 0 ∂P := integral_nonneg fun ζ => le_max_right _ _
  by_cases hγ : -R ≤ γ
  · have : 0 ≤ (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P := mul_nonneg (by positivity) hG0
    show -R ≤ γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P
    linarith
  · push_neg at hγ
    have hmeasS : MeasurableSet {ζ | D ζ ≤ R} := measurableSet_le hD measurable_const
    have hle : ∫ ζ, ({ζ | D ζ ≤ R} : Set E).indicator (fun _ => -R - γ) ζ ∂P ≤
        ∫ ζ, max (-D ζ - γ) 0 ∂P := by
      apply integral_mono ((integrable_const _).indicator hmeasS) hint
      intro ζ
      by_cases hζ : ζ ∈ {ζ | D ζ ≤ R}
      · rw [Set.indicator_of_mem hζ]
        simp only [Set.mem_ofPred_eq] at hζ
        exact le_max_of_le_left (by linarith)
      · rw [Set.indicator_of_notMem hζ]; exact le_max_right _ _
    rw [integral_indicator_const _ hmeasS, smul_eq_mul] at hle
    have h1 : ϵ * (-R - γ) ≤ P.real {ζ | D ζ ≤ R} * (-R - γ) :=
      mul_le_mul_of_nonneg_right hR (by linarith)
    have h2 : (1 / ϵ) * (ϵ * (-R - γ)) = -R - γ := by field_simp
    have h3 : (1 / ϵ) * (ϵ * (-R - γ)) ≤ (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P :=
      mul_le_mul_of_nonneg_left (h1.trans hle) (by positivity)
    show -R ≤ γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P
    linarith

theorem cvar_eq {E : Type*} [MeasurableSpace E] (P : Measure E) (D : E → ℝ) (hD : Measurable D)
    (ϵ : ℝ) :
    WassChanceCvx.CVaR (1 - ϵ) (P.map (fun ζ => -D ζ)) =
      ⨅ γ : ℝ, (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) := by
  unfold WassChanceCvx.CVaR
  congr 1
  ext γ
  have hφ : AEMeasurable (fun ζ => -D ζ) P := hD.neg.aemeasurable
  have hf : AEStronglyMeasurable (fun y : ℝ => max (y - γ) 0) (P.map fun ζ => -D ζ) :=
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  rw [integral_map hφ hf, sub_sub_cancel]

theorem exists_meas_sel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (U : Set E) (hU : U.Nonempty)
    (η : ℝ) (hη : 0 < η) :
    ∃ T : E → E, Measurable T ∧ ∀ ζ, T ζ ∈ U ∧
      ‖T ζ - ζ‖ ≤ (Metric.infEDist ζ U).toReal + η := by
  classical
  haveI : Nonempty U := hU.to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq U
  have hsub : U ⊆ closure (Set.range (fun j => (u j : E))) := by
    intro y hy
    have h1 : (⟨y, hy⟩ : U) ∈ closure (Set.range u) := by rw [hu.closure_range]; trivial
    have h2 := image_closure_subset_closure_image (f := (Subtype.val : U → E))
      continuous_subtype_val ⟨_, h1, rfl⟩
    rw [← Set.range_comp] at h2
    exact h2
  have hex : ∀ ζ, ∃ j, edist ζ (u j : E) < Metric.infEDist ζ U + ENNReal.ofReal η := by
    intro ζ
    have hlt : Metric.infEDist ζ U < Metric.infEDist ζ U + ENNReal.ofReal η :=
      ENNReal.lt_add_right (Metric.infEDist_ne_top hU) (ENNReal.ofReal_pos.2 hη).ne'
    have hle : Metric.infEDist ζ (Set.range (fun j => (u j : E))) ≤ Metric.infEDist ζ U := by
      rw [← Metric.infEDist_closure]; exact Metric.infEDist_anti hsub
    obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Metric.infEDist_lt_iff.1 (lt_of_le_of_lt hle hlt)
    exact ⟨j, hy⟩
  have hmeas : ∀ j, MeasurableSet
      {ζ : E | edist ζ (u j : E) < Metric.infEDist ζ U + ENNReal.ofReal η} := by
    intro j
    exact measurableSet_lt (continuous_id.edist continuous_const).measurable
      ((Metric.continuous_infEDist).measurable.add_const _)
  refine ⟨fun ζ => (u (Nat.find (hex ζ)) : E), ?_, ?_⟩
  · exact (measurable_subtype_coe.comp measurable_from_nat).comp (measurable_find hex hmeas)
  · intro ζ
    refine ⟨(u _).2, ?_⟩
    have hs := Nat.find_spec (hex ζ)
    have hne : Metric.infEDist ζ U + ENNReal.ofReal η ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨Metric.infEDist_ne_top hU, ENNReal.ofReal_ne_top⟩
    rw [← dist_eq_norm, dist_comm, dist_edist]
    calc (edist ζ (u (Nat.find (hex ζ)) : E)).toReal
        ≤ (Metric.infEDist ζ U + ENNReal.ofReal η).toReal := ENNReal.toReal_mono hne hs.le
      _ = (Metric.infEDist ζ U).toReal + η := by
          rw [ENNReal.toReal_add (Metric.infEDist_ne_top hU) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hη.le]

theorem cost_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable fun p : E × E => ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) := by
  apply ENNReal.measurable_ofReal.comp
  exact ((continuous_fst.sub continuous_snd).norm.rpow_const
    (fun _ => Or.inr zero_le_one)).measurable

theorem weak_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P Q : Measure E) (π : Measure (E × E))
    (hπ : π ∈ WassersteinDRO.StrongDuality.couplings Q P) (U : Set E) (hUm : MeasurableSet U)
    (D : E → ℝ) (hDm : Measurable D) (hDle : ∀ ζ y, y ∈ U → D ζ ≤ ‖y - ζ‖)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Q U ≤ ENNReal.ofReal lam * ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π +
      ∫⁻ ζ, ENNReal.ofReal (max (1 - lam * D ζ) 0) ∂P := by
  obtain ⟨_, h1, h2⟩ := hπ
  have hU' : MeasurableSet (Prod.fst ⁻¹' U : Set (E × E)) := measurable_fst hUm
  have hm1 := cost_meas (E := E)
  have hm2 : Measurable fun ζ : E => ENNReal.ofReal (max (1 - lam * D ζ) 0) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub (hDm.const_mul lam)).max measurable_const)
  calc Q U = π (Prod.fst ⁻¹' U) := by rw [← h1, Measure.map_apply measurable_fst hUm]
    _ = ∫⁻ p, (Prod.fst ⁻¹' U).indicator 1 p ∂π := (lintegral_indicator_one hU').symm
    _ ≤ ∫⁻ p, (ENNReal.ofReal lam * ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) +
          ENNReal.ofReal (max (1 - lam * D p.2) 0)) ∂π := by
        apply lintegral_mono
        intro p
        by_cases hp : p.1 ∈ U
        · rw [Set.indicator_of_mem (show p ∈ Prod.fst ⁻¹' U from hp), Pi.one_apply]
          dsimp only
          have hd : D p.2 ≤ ‖p.1 - p.2‖ := hDle p.2 p.1 hp
          rw [Real.rpow_one, ← ENNReal.ofReal_mul hlam,
            ← ENNReal.ofReal_add (mul_nonneg hlam (norm_nonneg _)) (le_max_right _ _),
            ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hd hlam
          have := le_max_left (1 - lam * D p.2) 0
          linarith
        · rw [Set.indicator_of_notMem (show p ∉ Prod.fst ⁻¹' U from hp)]; exact zero_le
    _ = ENNReal.ofReal lam * ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π +
          ∫⁻ p, ENNReal.ofReal (max (1 - lam * D p.2) 0) ∂π := by
        rw [lintegral_add_left (hm1.const_mul (ENNReal.ofReal lam)), lintegral_const_mul _ hm1]
    _ = _ := by
        congr 1
        rw [← h2, lintegral_map hm2 measurable_snd]

theorem wass_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (Q P : Measure E) :
    WassersteinDRO.StrongDuality.wasserstein 1 Q P =
      ⨅ π ∈ WassersteinDRO.StrongDuality.couplings Q P,
        ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π := by
  simp only [WassersteinDRO.StrongDuality.wasserstein, one_div_one, ENNReal.rpow_one]

/-- soft threshold weight -/
noncomputable def wfun {E : Type*} (D : E → ℝ) (h s : ℝ) (ζ : E) : ℝ :=
  min 1 (max (s - D ζ) 0 / h)

theorem wfun_nonneg {E : Type*} (D : E → ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ) (ζ : E) :
    0 ≤ wfun D h s ζ :=
  le_min zero_le_one (div_nonneg (le_max_right _ _) hh.le)

theorem wfun_le_one {E : Type*} (D : E → ℝ) (h s : ℝ) (ζ : E) : wfun D h s ζ ≤ 1 :=
  min_le_left _ _

theorem wfun_meas {E : Type*} [MeasurableSpace E] (D : E → ℝ) (hD : Measurable D) (h s : ℝ) :
    Measurable (wfun D h s) := by
  show Measurable fun ζ => min 1 (max (s - D ζ) 0 / h)
  exact measurable_const.min (((measurable_const.sub hD).max measurable_const).div_const h)

theorem wfun_cont {E : Type*} (D : E → ℝ) (h : ℝ) (ζ : E) :
    Continuous fun s => wfun D h s ζ := by
  show Continuous fun s => min 1 (max (s - D ζ) 0 / h)
  exact continuous_const.min (((continuous_id.sub continuous_const).max continuous_const).div_const h)

theorem pt_ineq (d s h η : ℝ) (hd : 0 ≤ d) (hh : 0 < h) :
    min 1 (max (s - d) 0 / h) * (d + η) ≤
      (s - h) * min 1 (max (s - d) 0 / h) - max (-d - (h - s)) 0 +
        (h + η) * min 1 (max (s - d) 0 / h) := by
  have hw0 : 0 ≤ min 1 (max (s - d) 0 / h) :=
    le_min zero_le_one (div_nonneg (le_max_right _ _) hh.le)
  rcases le_or_gt d (s - h) with h1 | h1
  · have hw : min 1 (max (s - d) 0 / h) = 1 := by
      apply min_eq_left; rw [le_div_iff₀ hh, one_mul]; exact le_max_of_le_left (by linarith)
    rw [hw, max_eq_left (by linarith)]; linarith
  · rcases lt_or_ge d s with h2 | h2
    · rw [max_eq_right (show -d - (h - s) ≤ 0 by linarith)]
      nlinarith [mul_nonneg hw0 (le_of_lt (sub_pos.2 h2))]
    · have hw : min 1 (max (s - d) 0 / h) = 0 := by
        rw [max_eq_right (by linarith), zero_div, min_eq_right zero_le_one]
      rw [hw, max_eq_right (show -d - (h - s) ≤ 0 by linarith)]; simp


theorem cvar_eq5 {E : Type*} [MeasurableSpace E] (P : Measure E) (D : E → ℝ) (hD : Measurable D)
    (ϵ : ℝ) :
    WassChanceCvx.CVaR ϵ (P.map (fun ζ => -D ζ)) =
      ⨅ γ : ℝ, (γ + (1 / (1 - ϵ)) * ∫ ζ, max (-D ζ - γ) 0 ∂P) := by
  unfold WassChanceCvx.CVaR
  congr 1
  ext γ
  have hφ : AEMeasurable (fun ζ => -D ζ) P := hD.neg.aemeasurable
  have hf : AEStronglyMeasurable (fun y : ℝ => max (y - γ) 0) (P.map fun ζ => -D ζ) :=
    ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
  rw [integral_map hφ hf]

theorem opt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hUm : MeasurableSet U)
    (D : E → ℝ) (hDm : Measurable D) (hD0 : ∀ ζ, 0 ≤ D ζ) (hDle : ∀ ζ y, y ∈ U → D ζ ≤ ‖y - ζ‖)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (hx : ENNReal.ofReal (1 - ϵ) ≤
      ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q U) (γ : ℝ) :
    -δ ≤ (1 - ϵ) * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by
  have hG0 : 0 ≤ ∫ ζ, max (-D ζ - γ) 0 ∂P := integral_nonneg fun ζ => le_max_right _ _
  rcases le_or_gt 0 γ with hγ | hγ
  · have : 0 ≤ (1 - ϵ) * γ := mul_nonneg (by linarith) hγ
    linarith
  have hγpos : 0 < -γ := by linarith
  have hγne' : γ ≠ 0 := hγ.ne
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 / (-γ) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hint : Integrable (fun ζ => max (1 - lam * D ζ) 0) P :=
    integrable_of_bdd P _ ((measurable_const.sub (hDm.const_mul lam)).max measurable_const) 1
      (fun ζ => le_max_right _ _) (fun ζ => max_le (by nlinarith [hD0 ζ]) zero_le_one)
  have hI0 : 0 ≤ ∫ ζ, max (1 - lam * D ζ) 0 ∂P := integral_nonneg fun ζ => le_max_right _ _
  have hQbound : ∀ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ,
      Q U ≤ ENNReal.ofReal (lam * δ + ∫ ζ, max (1 - lam * D ζ) 0 ∂P) := by
    intro Q hQ
    obtain ⟨hQp, -, hW⟩ := hQ
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    have he' : (0:ℝ) < e := he
    obtain ⟨η2, hη2pos, hη2⟩ : ∃ η2 : ℝ, 0 < η2 ∧ lam * η2 ≤ e := by
      refine ⟨e / (lam + 1), div_pos he' (by linarith), ?_⟩
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have hWinf : (⨅ π ∈ WassersteinDRO.StrongDuality.couplings Q P,
        ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π) < ENNReal.ofReal (δ + η2) := by
      rw [← wass_eq]
      exact lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    simp only [iInf_lt_iff] at hWinf
    obtain ⟨π, hπ, hπc⟩ := hWinf
    have hwb := weak_bound P Q π hπ U hUm D hDm hDle lam hlam0
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ζ => le_max_right _ _)] at hwb
    calc Q U ≤ ENNReal.ofReal lam * ENNReal.ofReal (δ + η2) +
          ENNReal.ofReal (∫ ζ, max (1 - lam * D ζ) 0 ∂P) :=
          hwb.trans (by have := hπc.le; gcongr)
      _ = ENNReal.ofReal (lam * (δ + η2) + ∫ ζ, max (1 - lam * D ζ) 0 ∂P) := by
          rw [← ENNReal.ofReal_mul hlam0]
          exact (ENNReal.ofReal_add (mul_nonneg hlam0 (by linarith)) hI0).symm
      _ ≤ ENNReal.ofReal (lam * δ + ∫ ζ, max (1 - lam * D ζ) 0 ∂P + e) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = ENNReal.ofReal (lam * δ + ∫ ζ, max (1 - lam * D ζ) 0 ∂P) + e := by
          rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hlam0 hδ.le) hI0) e.coe_nonneg,
            ENNReal.ofReal_coe_nnreal]
  have hsup : ENNReal.ofReal (1 - ϵ) ≤
      ENNReal.ofReal (lam * δ + ∫ ζ, max (1 - lam * D ζ) 0 ∂P) :=
    hx.trans (iSup₂_le hQbound)
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hlam0 hδ.le) hI0)] at hsup
  have hint_eq : ∫ ζ, max (1 - lam * D ζ) 0 ∂P = lam * ∫ ζ, max (-D ζ - γ) 0 ∂P := by
    rw [← integral_const_mul]
    congr 1; ext ζ
    rw [mul_max_of_nonneg _ _ hlam0, mul_zero]
    congr 1
    rw [hlam]
    field_simp
    try ring
  rw [hint_eq] at hsup
  have e2 : (-γ) * (lam * δ + lam * ∫ ζ, max (-D ζ - γ) 0 ∂P) =
      δ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by
    rw [hlam]; field_simp; try ring
  have h3 := mul_le_mul_of_nonneg_left hsup hγpos.le
  rw [e2] at h3
  nlinarith

theorem opt_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hUm : MeasurableSet U) (D : E → ℝ) (hDm : Measurable D) (hD0 : ∀ ζ, 0 ≤ D ζ)
    (hsel : ∀ η : ℝ, 0 < η → ∃ T : E → E, Measurable T ∧ ∀ ζ, T ζ ∈ U ∧ ‖T ζ - ζ‖ ≤ D ζ + η)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (hφ : ∀ γ : ℝ, -δ ≤ (1 - ϵ) * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P) :
    ENNReal.ofReal (1 - ϵ) ≤
      ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q U := by
  have key : ∀ κ : ℝ, 0 < κ → κ ≤ (1 - ϵ) / 2 → ENNReal.ofReal (1 - ϵ - κ) ≤
      ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q U := by
    intro κ hκpos hκ1
    obtain ⟨R, hR0, hR⟩ := exists_level P D (1 - ϵ) (by linarith)
    obtain ⟨h, hhpos, hh2⟩ : ∃ h : ℝ, 0 < h ∧ h = κ * δ / 8 := ⟨_, by positivity, rfl⟩
    obtain ⟨η, hηpos, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η = κ * δ / 8 := ⟨_, by positivity, rfl⟩
    have hw0 := fun s ζ => wfun_nonneg D hhpos s ζ
    have hw1 := fun s ζ => wfun_le_one D h s ζ
    have hwm := fun s => wfun_meas D hDm h s
    have hwi : ∀ s, Integrable (wfun D h s) P :=
      fun s => integrable_of_bdd P _ (hwm s) 1 (hw0 s) (hw1 s)
    have hmc : Continuous fun s => ∫ ζ, wfun D h s ζ ∂P := by
      apply continuous_of_dominated (bound := fun _ => (1:ℝ))
      · exact fun s => (hwm s).aestronglyMeasurable
      · intro s; refine Filter.Eventually.of_forall fun ζ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 s ζ)]; exact hw1 s ζ
      · exact integrable_const _
      · exact Filter.Eventually.of_forall fun ζ => wfun_cont D h ζ
    have hm0 : ∫ ζ, wfun D h 0 ζ ∂P = 0 := by
      have : ∀ ζ, wfun D h 0 ζ = 0 := by
        intro ζ
        show min 1 (max (0 - D ζ) 0 / h) = 0
        rw [max_eq_right (by linarith [hD0 ζ]), zero_div, min_eq_right zero_le_one]
      simp only [this, integral_zero]
    have hmR : 1 - ϵ ≤ ∫ ζ, wfun D h (R + h) ζ ∂P := by
      have hmeasS : MeasurableSet {ζ | D ζ ≤ R} := measurableSet_le hDm measurable_const
      refine hR.trans ?_
      rw [← integral_indicator_one hmeasS]
      apply integral_mono ((integrable_const (1:ℝ)).indicator hmeasS) (hwi _)
      intro ζ
      by_cases hζ : ζ ∈ {ζ | D ζ ≤ R}
      · rw [Set.indicator_of_mem hζ]
        have hζ' : D ζ ≤ R := hζ
        show 1 ≤ min 1 (max (R + h - D ζ) 0 / h)
        apply le_min le_rfl
        rw [le_div_iff₀ hhpos, one_mul]
        exact le_max_of_le_left (by linarith)
      · rw [Set.indicator_of_notMem hζ]; exact hw0 _ _
    obtain ⟨s, hs, hms⟩ : ∃ s ∈ Set.Icc 0 (R + h), ∫ ζ, wfun D h s ζ ∂P = 1 - ϵ - κ := by
      have hsub := intermediate_value_Icc (show (0:ℝ) ≤ R + h by linarith) hmc.continuousOn
      have hmem : 1 - ϵ - κ ∈ Set.Icc (∫ ζ, wfun D h 0 ζ ∂P) (∫ ζ, wfun D h (R + h) ζ ∂P) :=
        ⟨by rw [hm0]; linarith, by linarith⟩
      exact hsub hmem
    obtain ⟨T, hTm, hT⟩ := hsel η hηpos
    obtain ⟨W, hWdef⟩ : ∃ W : E → ℝ, W = wfun D h s := ⟨_, rfl⟩
    have hW0 : ∀ ζ, 0 ≤ W ζ := by rw [hWdef]; exact hw0 s
    have hW1 : ∀ ζ, W ζ ≤ 1 := by rw [hWdef]; exact hw1 s
    have hWm : Measurable W := by rw [hWdef]; exact hwm s
    have hWi : Integrable W P := by rw [hWdef]; exact hwi s
    have hms' : ∫ ζ, W ζ ∂P = 1 - ϵ - κ := by rw [hWdef]; exact hms
    have hpt : ∀ ζ, W ζ * (D ζ + η) ≤
        (s - h) * W ζ - max (-D ζ - (h - s)) 0 + (h + η) * W ζ := by
      intro ζ; rw [hWdef]; exact pt_ineq (D ζ) s h η (hD0 ζ) hhpos
    have hWzero : ∀ ζ, s ≤ D ζ → W ζ = 0 := by
      intro ζ hζ; rw [hWdef]
      show min 1 (max (s - D ζ) 0 / h) = 0
      rw [max_eq_right (by linarith), zero_div, min_eq_right zero_le_one]
    have hWb : ∀ ζ, W ζ * (D ζ + η) ≤ s + η := by
      intro ζ
      by_cases hζ : D ζ < s
      · calc W ζ * (D ζ + η) ≤ 1 * (D ζ + η) :=
            mul_le_mul_of_nonneg_right (hW1 ζ) (by linarith [hD0 ζ])
          _ ≤ s + η := by linarith
      · rw [hWzero ζ (not_lt.1 hζ), zero_mul]; linarith [hs.1]
    have hfν : Measurable fun ζ => ENNReal.ofReal (W ζ) := ENNReal.measurable_ofReal.comp hWm
    have hfρ : Measurable fun ζ => ENNReal.ofReal (1 - W ζ) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hWm)
    obtain ⟨ν, hν⟩ : ∃ ν : Measure E, ν = P.withDensity (fun ζ => ENNReal.ofReal (W ζ)) :=
      ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure E, ρ = P.withDensity (fun ζ => ENNReal.ofReal (1 - W ζ)) :=
      ⟨_, rfl⟩
    have hρν : ρ + ν = P := by
      rw [hρ, hν, ← withDensity_add_left hfρ]
      have : ((fun ζ => ENNReal.ofReal (1 - W ζ)) + fun ζ => ENNReal.ofReal (W ζ)) = 1 := by
        ext ζ
        simp only [Pi.add_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_add (by linarith [hW1 ζ]) (hW0 ζ), sub_add_cancel,
          ENNReal.ofReal_one]
      rw [this, withDensity_one]
    have hdiag : Measurable fun ζ : E => (ζ, ζ) := measurable_id.prodMk measurable_id
    have hTpair : Measurable fun ζ : E => (T ζ, ζ) := hTm.prodMk measurable_id
    obtain ⟨Q, hQ⟩ : ∃ Q : Measure E, Q = ρ + ν.map T := ⟨_, rfl⟩
    obtain ⟨π, hπ⟩ : ∃ π : Measure (E × E),
        π = ρ.map (fun ζ => (ζ, ζ)) + ν.map (fun ζ => (T ζ, ζ)) := ⟨_, rfl⟩
    have hπ1 : π.map Prod.fst = Q := by
      rw [hπ, hQ, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hdiag,
        Measure.map_map measurable_fst hTpair,
        show (Prod.fst ∘ fun ζ : E => (ζ, ζ)) = id from rfl,
        show (Prod.fst ∘ fun ζ : E => (T ζ, ζ)) = T from rfl, Measure.map_id]
    have hπ2 : π.map Prod.snd = P := by
      rw [hπ, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hdiag,
        Measure.map_map measurable_snd hTpair,
        show (Prod.snd ∘ fun ζ : E => (ζ, ζ)) = id from rfl,
        show (Prod.snd ∘ fun ζ : E => (T ζ, ζ)) = id from rfl, Measure.map_id, Measure.map_id,
        hρν]
    have hQuniv : Q Set.univ = 1 := by
      rw [hQ, Measure.add_apply, Measure.map_apply hTm MeasurableSet.univ, Set.preimage_univ,
        ← Measure.add_apply, hρν, measure_univ]
    have hQp : IsProbabilityMeasure Q := ⟨hQuniv⟩
    have hπp : IsProbabilityMeasure π := by
      constructor
      rw [← Set.preimage_univ (f := Prod.fst),
        ← Measure.map_apply measurable_fst MeasurableSet.univ, hπ1, hQuniv]
    have hintW : Integrable (fun ζ => W ζ * (D ζ + η)) P := by
      apply integrable_of_bdd P (fun ζ => W ζ * (D ζ + η)) (hWm.mul (hDm.add_const η)) (s + η)
      · intro ζ; exact mul_nonneg (hW0 ζ) (by linarith [hD0 ζ])
      · exact hWb
    have hGi : Integrable (fun ζ => max (-D ζ - (h - s)) 0) P :=
      integrable_of_bdd P _ ((hDm.neg.sub_const _).max measurable_const) (max (-(h - s)) 0)
        (fun ζ => le_max_right _ _) (fun ζ => max_le_max (by linarith [hD0 ζ]) le_rfl)
    have hreal : ∫ ζ, W ζ * (D ζ + η) ∂P ≤ δ := by
      by_cases hsδ : s ≤ δ / 2
      · have h1 : ∫ ζ, W ζ * (D ζ + η) ∂P ≤ ∫ ζ, (s + η) ∂P :=
          integral_mono hintW (integrable_const _) hWb
        have hc : ∫ ζ, (s + η) ∂P = s + η := by simp
        rw [hc] at h1
        have : η ≤ δ / 2 := by rw [hη2]; nlinarith
        linarith
      · push_neg at hsδ
        have hI1 : Integrable (fun ζ => (s - h) * W ζ) P := hWi.const_mul _
        have hI2 : Integrable (fun ζ => (s - h) * W ζ - max (-D ζ - (h - s)) 0) P := hI1.sub hGi
        have hI3 : Integrable (fun ζ => (h + η) * W ζ) P := hWi.const_mul _
        have h1 : ∫ ζ, W ζ * (D ζ + η) ∂P ≤
            ∫ ζ, ((s - h) * W ζ - max (-D ζ - (h - s)) 0 + (h + η) * W ζ) ∂P :=
          integral_mono hintW (hI2.add hI3) hpt
        rw [integral_add hI2 hI3, integral_sub hI1 hGi, integral_const_mul, integral_const_mul,
          hms'] at h1
        have h2 := hφ (h - s)
        have hhle : h ≤ δ / 4 := by rw [hh2]; nlinarith
        have h3 : κ * (δ / 4) ≤ κ * (s - h) :=
          mul_le_mul_of_nonneg_left (by linarith) hκpos.le
        have h4 : (h + η) * (1 - ϵ - κ) ≤ (h + η) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h5 : h + η = κ * δ / 4 := by rw [hh2, hη2]; ring
        linarith
    have hTpre : T ⁻¹' U = Set.univ := by
      ext ζ
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact (hT ζ).1
    have hνuniv : ν Set.univ = ENNReal.ofReal (1 - ϵ - κ) := by
      rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hWi (Filter.Eventually.of_forall hW0), hms']
    have hQU : ENNReal.ofReal (1 - ϵ - κ) ≤ Q U := by
      rw [hQ, Measure.add_apply, Measure.map_apply hTm hUm, hTpre, hνuniv]
      exact le_add_self
    have hg : Measurable fun ζ => ENNReal.ofReal (D ζ + η) :=
      ENNReal.measurable_ofReal.comp (hDm.add_const η)
    have hcost : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π ≤ ENNReal.ofReal δ := by
      rw [hπ, lintegral_add_measure, lintegral_map cost_meas hdiag,
        lintegral_map cost_meas hTpair]
      simp only [sub_self, norm_zero, Real.zero_rpow one_ne_zero, ENNReal.ofReal_zero,
        lintegral_zero, zero_add, Real.rpow_one]
      calc ∫⁻ ζ, ENNReal.ofReal ‖T ζ - ζ‖ ∂ν ≤ ∫⁻ ζ, ENNReal.ofReal (D ζ + η) ∂ν :=
            lintegral_mono fun ζ => ENNReal.ofReal_le_ofReal (hT ζ).2
        _ = ∫⁻ ζ, ENNReal.ofReal (W ζ * (D ζ + η)) ∂P := by
            rw [hν, lintegral_withDensity_eq_lintegral_mul _ hfν hg]
            congr 1; ext ζ
            simp only [Pi.mul_apply]
            rw [← ENNReal.ofReal_mul (hW0 ζ)]
        _ = ENNReal.ofReal (∫ ζ, W ζ * (D ζ + η) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hintW (Filter.Eventually.of_forall fun ζ =>
              mul_nonneg (hW0 ζ) (by linarith [hD0 ζ]))).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal
    have hQball : Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ := by
      refine ⟨hQp, by simp, ?_⟩
      rw [wass_eq]
      exact (iInf₂_le π ⟨hπp, hπ1, hπ2⟩).trans hcost
    exact hQU.trans (le_iSup₂_of_le Q hQball le_rfl)
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0:ℝ) < e := he
  obtain ⟨κ, hκpos, hκe, hκ1⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ e ∧ κ ≤ (1 - ϵ) / 2 :=
    ⟨min (e : ℝ) ((1 - ϵ) / 2), lt_min he' (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hk := key κ hκpos hκ1
  calc ENNReal.ofReal (1 - ϵ) = ENNReal.ofReal ((1 - ϵ - κ) + κ) := by rw [sub_add_cancel]
    _ ≤ ENNReal.ofReal (1 - ϵ - κ) + ENNReal.ofReal κ := ENNReal.ofReal_add_le
    _ ≤ (⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q U) + e := by
        refine add_le_add hk ?_
        calc ENNReal.ofReal κ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal hκe
          _ = e := ENNReal.ofReal_coe_nnreal

theorem main5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hU : U.Nonempty) (hUm : MeasurableSet U) (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ)
    (hϵ1 : ϵ < 1) (D : E → ℝ) (hD : D = fun ζ => (Metric.infEDist ζ U).toReal) :
    ENNReal.ofReal (1 - ϵ) ≤
      ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q U ↔
      0 ≤ WassChanceCvx.CVaR ϵ (P.map (fun ζ => -D ζ)) + δ / (1 - ϵ) := by
  have hDm : Measurable D := by
    rw [hD]; exact Metric.continuous_infEDist.measurable.ennreal_toReal
  have hD0 : ∀ ζ : E, 0 ≤ D ζ := fun ζ => by rw [hD]; exact ENNReal.toReal_nonneg
  have hDle : ∀ ζ y : E, y ∈ U → D ζ ≤ ‖y - ζ‖ := by
    intro ζ y hy
    rw [hD]
    have h1 := Metric.infEDist_le_edist_of_mem (x := ζ) hy
    rw [edist_dist] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal dist_nonneg, dist_comm, dist_eq_norm] at h2
  have hsel : ∀ η : ℝ, 0 < η → ∃ T : E → E, Measurable T ∧ ∀ ζ, T ζ ∈ U ∧ ‖T ζ - ζ‖ ≤ D ζ + η := by
    intro η hη
    obtain ⟨T, hT1, hT2⟩ := exists_meas_sel U hU η hη
    exact ⟨T, hT1, fun ζ => by rw [hD]; exact hT2 ζ⟩
  rw [cvar_eq5 P D hDm ϵ]
  have h1ϵ : 0 < 1 - ϵ := by linarith
  constructor
  · intro hx
    have hle : -(δ / (1 - ϵ)) ≤ ⨅ γ : ℝ, (γ + (1 / (1 - ϵ)) * ∫ ζ, max (-D ζ - γ) 0 ∂P) := by
      apply le_ciInf
      intro γ
      have h0 := opt_le P U hUm D hDm hD0 hDle δ ϵ hδ hϵ0 hϵ1 hx γ
      refine le_of_mul_le_mul_left ?_ h1ϵ
      have e1 : (1 - ϵ) * (γ + 1 / (1 - ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) =
          (1 - ϵ) * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by field_simp
      have e2 : (1 - ϵ) * (-(δ / (1 - ϵ))) = -δ := by field_simp
      rw [e1, e2]
      exact h0
    linarith
  · intro hc
    have hb := bdd P D hDm hD0 (1 - ϵ) h1ϵ (by linarith)
    apply opt_ge P U hUm D hDm hD0 hsel δ ϵ hδ hϵ0 hϵ1
    intro γ
    have h1 : (⨅ γ : ℝ, (γ + (1 / (1 - ϵ)) * ∫ ζ, max (-D ζ - γ) 0 ∂P)) ≤
        γ + (1 / (1 - ϵ)) * ∫ ζ, max (-D ζ - γ) 0 ∂P := ciInf_le hb γ
    have h2 := mul_le_mul_of_nonneg_left
      (show -(δ / (1 - ϵ)) ≤ γ + 1 / (1 - ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P by linarith) h1ϵ.le
    have e1 : (1 - ϵ) * (γ + 1 / (1 - ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) =
        (1 - ϵ) * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by field_simp
    have e2 : (1 - ϵ) * (-(δ / (1 - ϵ))) = -δ := by field_simp
    linarith


theorem slab_dist {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (w : Y) (hw : w ≠ 0)
    (a c : ℝ) (hac : a ≤ c) (η : Y) :
    Metric.infEDist η {η' | a ≤ inner ℝ w η' ∧ inner ℝ w η' ≤ c} =
      ENNReal.ofReal (max (a - inner ℝ w η) (max (inner ℝ w η - c) 0) / ‖w‖) := by
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨t, ht⟩ : ∃ t, t = inner ℝ w η := ⟨_, rfl⟩
  rw [← ht]
  apply le_antisymm
  · obtain ⟨t', ht'⟩ : ∃ t', t' = max a (min t c) := ⟨_, rfl⟩
    have hin : inner ℝ w (η + ((t' - t) / ‖w‖ ^ 2) • w) = t' := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← ht]
      field_simp
      ring
    have hmem : η + ((t' - t) / ‖w‖ ^ 2) • w ∈ {η' | a ≤ inner ℝ w η' ∧ inner ℝ w η' ≤ c} := by
      show a ≤ inner ℝ w (η + ((t' - t) / ‖w‖ ^ 2) • w) ∧
        inner ℝ w (η + ((t' - t) / ‖w‖ ^ 2) • w) ≤ c
      rw [hin, ht']
      exact ⟨le_max_left _ _, max_le hac (min_le_right _ _)⟩
    refine (Metric.infEDist_le_edist_of_mem hmem).trans (le_of_eq ?_)
    rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖w‖ ^ 2)]
    have habs : |t' - t| = max (a - t) (max (t - c) 0) := by
      rcases le_total t a with h1 | h1
      · have hm : min t c = t := min_eq_left (h1.trans hac)
        rw [ht', hm, max_eq_left h1, abs_of_nonneg (by linarith),
          max_eq_right (show t - c ≤ 0 by linarith), max_eq_left (show 0 ≤ a - t by linarith)]
      · rcases le_total t c with h2 | h2
        · rw [ht', min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
            max_eq_right (show t - c ≤ 0 by linarith), max_eq_right (show a - t ≤ 0 by linarith)]
        · rw [ht', min_eq_right h2, max_eq_right hac, abs_of_nonpos (by linarith), neg_sub,
            max_eq_left (show 0 ≤ t - c by linarith), max_eq_right (show a - t ≤ t - c by linarith)]
    rw [habs]
    congr 1
    field_simp
  · rw [Metric.le_infEDist]
    intro ξ hξ
    have hξ' : a ≤ inner ℝ w ξ ∧ inner ℝ w ξ ≤ c := hξ
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hs, dist_eq_norm]
    have h1 : |inner ℝ w (η - ξ)| ≤ ‖w‖ * ‖η - ξ‖ := abs_real_inner_le_norm _ _
    rw [inner_sub_right, ← ht] at h1
    have h2 := le_abs_self (t - inner ℝ w ξ)
    have h3 := neg_abs_le (t - inner ℝ w ξ)
    have h4 : 0 ≤ ‖η - ξ‖ * ‖w‖ := by positivity
    apply max_le
    · nlinarith
    · apply max_le
      · nlinarith
      · exact h4

theorem coupling_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y)
    (hf : Measurable f) (Q P : Measure X) (π : Measure (X × X))
    (hπ : π ∈ WassersteinDRO.StrongDuality.couplings Q P) :
    π.map (Prod.map f f) ∈ WassersteinDRO.StrongDuality.couplings (Q.map f) (P.map f) := by
  obtain ⟨h1, h2, h3⟩ := hπ
  have hm : Measurable (Prod.map f f) := hf.prodMap hf
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← h2, Measure.map_map hf measurable_fst]; rfl
  · rw [Measure.map_map measurable_snd hm, ← h3, Measure.map_map hf measurable_snd]; rfl

end Gb4L6

open WassChanceCvx.Supplement
open scoped MatrixOrder
open Matrix

theorem solution
    {n : ℕ} [NeZero n] (Sig : Matrix (Fin n) (Fin n) ℝ) (hSig : Sig.PosDef) (ψ : ℝ → ℝ)
    (P : Measure (Fin n → ℝ)) (hell : JointMixND.QuadOT.Supplement.IsElliptical ψ 0 Sig P)
    (ϵ δ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1 / 2) (hδ : 0 < δ)
    (x : Fin n → ℝ) (hx : x ≠ 0) (ℓ u : ℝ) :
    (x, ℓ, u) ∈ twoSidedOptimisticSet Sig P δ ϵ ↔
      (ℓ / ellipDualNorm Sig x, u / ellipDualNorm Sig x) ∈
        primitiveOptimisticSet (refLaw0 Sig P) δ ϵ := by
  have hPp : IsProbabilityMeasure P := hell.1
  have hϵ1' : ϵ < 1 := by linarith
  -- matrix facts
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin n) (Fin n) ℝ, R = CFC.sqrt Sig := ⟨_, rfl⟩
  have hRR : R * R = Sig := by rw [hR]; exact CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg
  have hRpsd : R.PosSemidef := by rw [hR]; exact Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sig)
  have hRT : R.transpose = R := by
    have := hRpsd.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hdet : IsUnit R.det := by
    have h1 : R.det * R.det = Sig.det := by rw [← Matrix.det_mul, hRR]
    have h2 := hSig.det_pos
    apply isUnit_iff_ne_zero.2
    intro h0
    rw [h0, zero_mul] at h1
    linarith
  have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hdet
  have hinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hRiT : R⁻¹.transpose = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRT]
  have hsym : ∀ i j, R⁻¹ i j = R⁻¹ j i := fun i j => by
    rw [← Matrix.transpose_apply R⁻¹ j i, hRiT]
  -- maps
  obtain ⟨L, hL⟩ : ∃ L : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n),
      L = fun ξ => WithLp.toLp 2 (R⁻¹ *ᵥ ξ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ),
      M = fun η => R *ᵥ (WithLp.ofLp η) := ⟨_, rfl⟩
  have hML : ∀ ξ, M (L ξ) = ξ := fun ξ => by
    rw [hM, hL]; simp only [WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, hRinv, Matrix.one_mulVec]
  have hLM : ∀ η, L (M η) = η := fun η => by
    rw [hM, hL]; simp only []
    rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hLc : Continuous L := by
    rw [hL]; exact (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)
  have hMc : Continuous M := by
    rw [hM]; exact continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _)
  have hLm : Measurable L := hLc.measurable
  have hMm : Measurable M := hMc.measurable
  have hLnorm : ∀ a c : Fin n → ℝ, ellipNorm Sig (a - c) = ‖L a - L c‖ := fun a c => by
    unfold ellipNorm
    rw [← hR, hL]
    simp only []
    rw [Matrix.mulVec_sub, WithLp.toLp_sub]
  -- the vector w
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w = WithLp.toLp 2 (R *ᵥ x) := ⟨_, rfl⟩
  have hsw : ellipDualNorm Sig x = ‖w‖ := by unfold ellipDualNorm; rw [← hR, hw]
  have hφ : ∀ η, inner ℝ w η = x ⬝ᵥ M η := fun η => by
    have hv : Matrix.vecMul x R = R *ᵥ x := by
      conv_lhs => rw [← hRT]
      exact Matrix.vecMul_transpose R x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hM]
    simp only []
    rw [Matrix.dotProduct_mulVec, hv, dotProduct_comm, hw, WithLp.ofLp_toLp]
  have hw0 : w ≠ 0 := by
    intro h0
    have h1 : R *ᵥ x = 0 := by
      have := congrArg WithLp.ofLp h0
      rw [hw, WithLp.ofLp_toLp, WithLp.ofLp_zero] at this
      exact this
    apply hx
    have h2 : R⁻¹ *ᵥ (R *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
    rw [← h2, h1, Matrix.mulVec_zero]
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hs2 : ‖w‖ ^ 2 = x ⬝ᵥ (Sig *ᵥ x) := by
    rw [← real_inner_self_eq_norm_sq, hφ, hM]
    simp only []
    rw [hw, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hRR]
  rw [hsw]
  -- the elliptical identity
  have hZm : Measurable fun ξ : Fin n → ℝ => (R⁻¹ *ᵥ ξ) 0 :=
    ((continuous_apply 0).comp (continuous_const.matrix_mulVec continuous_id)).measurable
  have hdotc : Continuous fun ξ : Fin n → ℝ => x ⬝ᵥ ξ := by
    have : (fun ξ : Fin n → ℝ => x ⬝ᵥ ξ) = fun ξ => inner ℝ w (L ξ) := by
      funext ξ; rw [hφ, hML]
    rw [this]; exact continuous_const.inner hLc
  have hg1m : Measurable fun ξ : Fin n → ℝ => (x ⬝ᵥ ξ) / ‖w‖ :=
    (hdotc.div_const _).measurable
  have hchar : ∀ v : Fin n → ℝ, ∫ ξ, Complex.exp (((∑ j, v j * ξ j : ℝ) : ℂ) * Complex.I) ∂P =
      ((ψ (v ⬝ᵥ (Sig *ᵥ v)) : ℝ) : ℂ) := by
    intro v; rw [hell.2.2 v]; simp
  have hE : P.map (fun ξ => (x ⬝ᵥ ξ) / ‖w‖) = P.map (fun ξ => (R⁻¹ *ᵥ ξ) 0) := by
    haveI : IsProbabilityMeasure (P.map (fun ξ => (x ⬝ᵥ ξ) / ‖w‖)) :=
      Measure.isProbabilityMeasure_map hg1m.aemeasurable
    haveI : IsProbabilityMeasure (P.map (fun ξ => (R⁻¹ *ᵥ ξ) 0)) :=
      Measure.isProbabilityMeasure_map hZm.aemeasurable
    apply Measure.ext_of_charFun
    funext t
    have hcont : Continuous fun y : ℝ => Complex.exp (↑t * ↑y * Complex.I) := by fun_prop
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hg1m.aemeasurable hcont.aestronglyMeasurable,
      integral_map hZm.aemeasurable hcont.aestronglyMeasurable]
    have e1 : ∀ ξ : Fin n → ℝ, t * ((x ⬝ᵥ ξ) / ‖w‖) = ∑ j, (t / ‖w‖ * x j) * ξ j := by
      intro ξ
      simp only [dotProduct]
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      congr 1; ext j; ring
    have e2 : ∀ ξ : Fin n → ℝ, t * (R⁻¹ *ᵥ ξ) 0 = ∑ j, (t * R⁻¹ 0 j) * ξ j := by
      intro ξ
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      congr 1; ext j; ring
    have i1 : ∫ ξ, Complex.exp (↑t * ↑((x ⬝ᵥ ξ) / ‖w‖) * Complex.I) ∂P =
        ∫ ξ, Complex.exp (((∑ j, (t / ‖w‖ * x j) * ξ j : ℝ) : ℂ) * Complex.I) ∂P := by
      congr 1; funext ξ; rw [← e1 ξ, Complex.ofReal_mul]
    have i2 : ∫ ξ, Complex.exp (↑t * ↑((R⁻¹ *ᵥ ξ) 0) * Complex.I) ∂P =
        ∫ ξ, Complex.exp (((∑ j, (t * R⁻¹ 0 j) * ξ j : ℝ) : ℂ) * Complex.I) ∂P := by
      congr 1; funext ξ; rw [← e2 ξ, Complex.ofReal_mul]
    rw [i1, i2, hchar, hchar]
    have q1 : (fun j => t / ‖w‖ * x j) = (t / ‖w‖) • x := by
      funext j; simp [smul_eq_mul]
    have q2 : (fun j => t * R⁻¹ 0 j) = t • (fun j => R⁻¹ 0 j) := by
      funext j; simp [smul_eq_mul]
    have hr0R : Matrix.vecMul (fun j => R⁻¹ 0 j) R = fun j => (1 : Matrix (Fin n) (Fin n) ℝ) 0 j := by
      funext j
      rw [← hinvR, Matrix.mul_apply]
      rfl
    have hRr0 : R *ᵥ (fun j => R⁻¹ 0 j) = fun i => (1 : Matrix (Fin n) (Fin n) ℝ) i 0 := by
      funext i
      rw [← hRinv, Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct]
      congr 1; funext j; rw [hsym 0 j]
    have hq : (fun j => R⁻¹ 0 j) ⬝ᵥ (Sig *ᵥ fun j => R⁻¹ 0 j) = 1 := by
      rw [← hRR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hr0R, hRr0]
      simp [dotProduct, Matrix.one_apply]
    have a1 : (fun j => t / ‖w‖ * x j) ⬝ᵥ (Sig *ᵥ fun j => t / ‖w‖ * x j) = t ^ 2 := by
      rw [q1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, ← hs2]
      simp only [smul_eq_mul]
      field_simp
    have a2 : (fun j => t * R⁻¹ 0 j) ⬝ᵥ (Sig *ᵥ fun j => t * R⁻¹ 0 j) = t ^ 2 := by
      rw [q2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hq]
      simp only [smul_eq_mul]
      ring
    rw [a1, a2]
  -- distance functions
  have hD0 : ∀ a c : ℝ, a ≤ c → ∀ z : ℝ, Metric.infEDist z (Set.Icc a c) =
      ENNReal.ofReal (max (a - z) (max (z - c) 0)) := by
    intro a c hac z
    have h1 := Gb4L6.slab_dist (1:ℝ) one_ne_zero a c hac z
    have h2 : {η' : ℝ | a ≤ inner ℝ (1:ℝ) η' ∧ inner ℝ (1:ℝ) η' ≤ c} = Set.Icc a c := by
      ext η'; simp
    rw [h2] at h1
    rw [h1]
    simp
  -- sets
  obtain ⟨U', hU'⟩ : ∃ U' : Set (EuclideanSpace ℝ (Fin n)),
      U' = {η | ℓ ≤ inner ℝ w η ∧ inner ℝ w η ≤ u} := ⟨_, rfl⟩
  have hU'c : IsClosed U' := by
    have hic : Continuous fun η : EuclideanSpace ℝ (Fin n) => inner ℝ w η :=
      continuous_const.inner continuous_id
    rw [hU']
    exact (isClosed_le continuous_const hic).inter (isClosed_le hic continuous_const)
  have hUeq : {ξ : Fin n → ℝ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u} = L ⁻¹' U' := by
    ext ξ; rw [hU']; simp only [Set.mem_setOf_eq, Set.mem_preimage, hφ, hML]
  have hU'eq : U' = M ⁻¹' {ξ : Fin n → ℝ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u} := by
    ext η; rw [hU']; simp only [Set.mem_setOf_eq, Set.mem_preimage, hφ]
  have hUm : MeasurableSet {ξ : Fin n → ℝ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u} := by
    rw [hUeq]; exact hLm hU'c.measurableSet
  -- transfer of balls
  have hPML : (P.map L).map M = P := by
    rw [Measure.map_map hMm hLm]
    have : M ∘ L = id := funext hML
    rw [this, Measure.map_id]
  have hball1 : ∀ Q ∈ ellipBall Sig δ P,
      Q.map L ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 (P.map L) Set.univ := by
    intro Q hQ
    obtain ⟨hQp, hQc⟩ := hQ
    haveI := hQp
    refine ⟨Measure.isProbabilityMeasure_map hLm.aemeasurable, by simp, ?_⟩
    rw [Gb4L6.wass_eq]
    refine le_trans ?_ hQc
    refine le_iInf₂ fun π hπ => ?_
    refine (iInf₂_le _ (Gb4L6.coupling_map L hLm Q P π hπ)).trans (le_of_eq ?_)
    rw [lintegral_map Gb4L6.cost_meas (hLm.prodMap hLm)]
    congr 1
    funext z
    rw [hLnorm, Real.rpow_one]
    rfl
  have hball2 : ∀ Q' ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 (P.map L) Set.univ,
      Q'.map M ∈ ellipBall Sig δ P := by
    intro Q' hQ'
    obtain ⟨hQ'p, -, hW⟩ := hQ'
    haveI := hQ'p
    refine ⟨Measure.isProbabilityMeasure_map hMm.aemeasurable, ?_⟩
    rw [Gb4L6.wass_eq] at hW
    refine le_trans ?_ hW
    refine le_iInf₂ fun π' hπ' => ?_
    have hc := Gb4L6.coupling_map M hMm Q' (P.map L) π' hπ'
    rw [hPML] at hc
    refine (iInf₂_le _ hc).trans (le_of_eq ?_)
    have hmeas : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ENNReal.ofReal (ellipNorm Sig (z.1 - z.2)) := by
      have : (fun z : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (ellipNorm Sig (z.1 - z.2))) =
          fun z => ENNReal.ofReal ‖L z.1 - L z.2‖ := by
        funext z; rw [hLnorm]
      rw [this]
      exact ENNReal.measurable_ofReal.comp
        (((hLc.comp continuous_fst).sub (hLc.comp continuous_snd)).norm.measurable)
    rw [lintegral_map hmeas (hMm.prodMap hMm)]
    congr 1
    funext z
    simp only [Prod.map_fst, Prod.map_snd, hLnorm, hLM, Real.rpow_one]
  have hsup : (⨆ Q ∈ ellipBall Sig δ P, Q {ξ : Fin n → ℝ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u}) =
      ⨆ Q' ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 (P.map L) Set.univ, Q' U' := by
    apply le_antisymm
    · refine iSup₂_le fun Q hQ => ?_
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (Q.map L) (hball1 Q hQ) le_rfl)
      rw [Measure.map_apply hLm hU'c.measurableSet, hUeq]
    · refine iSup₂_le fun Q' hQ' => ?_
      refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (Q'.map M) (hball2 Q' hQ') le_rfl)
      rw [Measure.map_apply hMm hUm, ← hU'eq]
  have hmx : ∀ a b c : ℝ, max (a - c) (max (c - b) 0) / ‖w‖ =
      max (a / ‖w‖ - c / ‖w‖) (max (c / ‖w‖ - b / ‖w‖) 0) := by
    intro a b c
    rw [← sub_div, ← sub_div, ← max_div_div_right hs.le, ← max_div_div_right hs.le, zero_div]
  have key : ℓ ≤ 0 → 0 ≤ u →
      (ENNReal.ofReal (1 - ϵ) ≤
          ⨆ Q ∈ ellipBall Sig δ P, Q {ξ : Fin n → ℝ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u} ↔
        ENNReal.ofReal (1 - ϵ) ≤
          ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 (refLaw0 Sig P) Set.univ,
            Q (Set.Icc (ℓ / ‖w‖) (u / ‖w‖))) := by
    intro hl hu
    have hlu : ℓ ≤ u := hl.trans hu
    have hlu' : ℓ / ‖w‖ ≤ u / ‖w‖ := div_le_div_of_nonneg_right hlu hs.le
    haveI : IsProbabilityMeasure (P.map L) := Measure.isProbabilityMeasure_map hLm.aemeasurable
    have hrl : refLaw0 Sig P = P.map (fun ξ => (x ⬝ᵥ ξ) / ‖w‖) := by
      rw [hE]; unfold refLaw0; rw [← hR]
    haveI : IsProbabilityMeasure (refLaw0 Sig P) := by
      rw [hrl]; exact Measure.isProbabilityMeasure_map hg1m.aemeasurable
    have hU'ne : U'.Nonempty := ⟨0, by rw [hU']; simp [hl, hu]⟩
    have hIne : (Set.Icc (ℓ / ‖w‖) (u / ‖w‖)).Nonempty := Set.nonempty_Icc.2 hlu'
    rw [hsup, Gb4L6.main5 (P.map L) U' hU'ne hU'c.measurableSet δ ϵ hδ hϵ0 hϵ1' _ rfl,
      Gb4L6.main5 (refLaw0 Sig P) _ hIne measurableSet_Icc δ ϵ hδ hϵ0 hϵ1' _ rfl]
    have hc1 : Measurable fun η : EuclideanSpace ℝ (Fin n) => -(Metric.infEDist η U').toReal :=
      (Metric.continuous_infEDist.measurable.ennreal_toReal).neg
    have hc2 : Measurable fun z : ℝ =>
        -(Metric.infEDist z (Set.Icc (ℓ / ‖w‖) (u / ‖w‖))).toReal :=
      (Metric.continuous_infEDist.measurable.ennreal_toReal).neg
    have hmeq : (P.map L).map (fun η => -(Metric.infEDist η U').toReal) =
        (refLaw0 Sig P).map
          (fun z => -(Metric.infEDist z (Set.Icc (ℓ / ‖w‖) (u / ‖w‖))).toReal) := by
      rw [hrl, Measure.map_map hc1 hLm, Measure.map_map hc2 hg1m]
      congr 1
      funext ξ
      simp only [Function.comp]
      rw [hU', Gb4L6.slab_dist w hw0 ℓ u hlu, hD0 _ _ hlu', hφ, hML, hmx]
    rw [hmeq]
  have hlq : ℓ / ‖w‖ ≤ 0 ↔ ℓ ≤ 0 := by
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      have := div_pos h' hs
      linarith
    · intro h; exact div_nonpos_of_nonpos_of_nonneg h hs.le
  have huq : 0 ≤ u / ‖w‖ ↔ 0 ≤ u := by
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      have := div_neg_of_neg_of_pos h' hs
      linarith
    · intro h; exact div_nonneg h hs.le
  show (ℓ ≤ 0 ∧ 0 ≤ u ∧ ENNReal.ofReal (1 - ϵ) ≤
      ⨆ Q ∈ ellipBall Sig δ P, Q {ξ | ℓ ≤ x ⬝ᵥ ξ ∧ x ⬝ᵥ ξ ≤ u}) ↔
    (ℓ / ‖w‖ ≤ 0 ∧ 0 ≤ u / ‖w‖ ∧ ENNReal.ofReal (1 - ϵ) ≤
      ⨆ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 (refLaw0 Sig P) Set.univ,
        Q (Set.Icc (ℓ / ‖w‖) (u / ‖w‖)))
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hlq.2 h1, huq.2 h2, (key h1 h2).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hlq.1 h1, huq.1 h2, (key (hlq.1 h1) (huq.1 h2)).2 h3⟩
