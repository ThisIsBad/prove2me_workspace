import Mathlib
import Definitions.Def_WassChanceCvx_IsAlphaConcaveMeasure
import Definitions.Def_WassChanceCvx_pessimisticSet
import Definitions.Def_WassChanceCvx_unsafeDist
import Definitions.Def_WassChanceCvx_slack
import Definitions.Def_WassChanceCvx_VaR
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace Gb4P2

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

theorem dir_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hUm : MeasurableSet U)
    (D : E → ℝ) (hDm : Measurable D) (hD0 : ∀ ζ, 0 ≤ D ζ) (hDle : ∀ ζ y, y ∈ U → D ζ ≤ ‖y - ζ‖)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (h : δ / ϵ + ⨅ γ : ℝ, (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) ≤ 0) :
    ENNReal.ofReal (1 - ϵ) ≤
      ⨅ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q Uᶜ := by
  have claim : ∀ η : ℝ, 0 < η → ∃ lam : ℝ, 0 ≤ lam ∧
      lam * δ + ∫ ζ, max (1 - lam * D ζ) 0 ∂P ≤ ϵ + η := by
    intro η hη
    obtain ⟨η1, hη1pos, hη1a, hη1b⟩ : ∃ η1 : ℝ, 0 < η1 ∧ η1 ≤ δ / (2 * ϵ) ∧
        η1 ≤ η * δ / (2 * ϵ ^ 2) :=
      ⟨min (δ / (2 * ϵ)) (η * δ / (2 * ϵ ^ 2)), lt_min (by positivity) (by positivity),
        min_le_left _ _, min_le_right _ _⟩
    have hlt : (⨅ γ : ℝ, (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P)) < -(δ / ϵ) + η1 := by
      linarith
    obtain ⟨γ, hγ⟩ := exists_lt_of_ciInf_lt hlt
    have hG0 : 0 ≤ ∫ ζ, max (-D ζ - γ) 0 ∂P := integral_nonneg fun ζ => le_max_right _ _
    have hγ' : ϵ * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P < -δ + ϵ * η1 := by
      have h0 := mul_lt_mul_of_pos_left hγ hϵ0
      have e1 : ϵ * (γ + 1 / ϵ * ∫ ζ, max (-D ζ - γ) 0 ∂P) =
          ϵ * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by field_simp
      have e2 : ϵ * (-(δ / ϵ) + η1) = -δ + ϵ * η1 := by field_simp
      linarith
    have h2 : ϵ * η1 ≤ δ / 2 := by
      calc ϵ * η1 ≤ ϵ * (δ / (2 * ϵ)) := mul_le_mul_of_nonneg_left hη1a hϵ0.le
        _ = δ / 2 := by field_simp
    have hγneg : δ / (2 * ϵ) ≤ -γ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hγpos : 0 < -γ := lt_of_lt_of_le (by positivity) hγneg
    have hγne : -γ ≠ 0 := hγpos.ne'
    refine ⟨1 / (-γ), by positivity, ?_⟩
    have hint_eq : ∫ ζ, max (1 - 1 / (-γ) * D ζ) 0 ∂P =
        1 / (-γ) * ∫ ζ, max (-D ζ - γ) 0 ∂P := by
      rw [← integral_const_mul]
      congr 1; ext ζ
      rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 1 / (-γ)), mul_zero]
      congr 1
      have hγne' : γ ≠ 0 := fun h0 => hγne (by rw [h0, neg_zero])
      field_simp
      try ring
    rw [hint_eq]
    have h3 : ϵ * η1 ≤ η * (-γ) := by
      calc ϵ * η1 ≤ ϵ * (η * δ / (2 * ϵ ^ 2)) := mul_le_mul_of_nonneg_left hη1b hϵ0.le
        _ = η * (δ / (2 * ϵ)) := by field_simp; try ring
        _ ≤ η * (-γ) := mul_le_mul_of_nonneg_left hγneg hη.le
    have e3 : 1 / (-γ) * δ + 1 / (-γ) * ∫ ζ, max (-D ζ - γ) 0 ∂P =
        (δ + ∫ ζ, max (-D ζ - γ) 0 ∂P) / (-γ) := by ring
    rw [e3, div_le_iff₀ hγpos]
    nlinarith
  refine le_iInf₂ fun Q hQ => ?_
  obtain ⟨hQp, -, hW⟩ := hQ
  haveI := hQp
  have hQU : Q U ≤ ENNReal.ofReal ϵ := by
    refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
    have he' : (0:ℝ) < e := he
    obtain ⟨lam, hlam0, hlam⟩ := claim (e / 2) (by positivity)
    obtain ⟨η2, hη2pos, hη2⟩ : ∃ η2 : ℝ, 0 < η2 ∧ lam * η2 ≤ e / 2 := by
      refine ⟨e / (2 * (lam + 1)), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hWinf : (⨅ π ∈ WassersteinDRO.StrongDuality.couplings Q P,
        ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π) < ENNReal.ofReal (δ + η2) := by
      rw [← wass_eq]
      exact lt_of_le_of_lt hW ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    simp only [iInf_lt_iff] at hWinf
    obtain ⟨π, hπ, hπc⟩ := hWinf
    have hwb := weak_bound P Q π hπ U hUm D hDm hDle lam hlam0
    have hint : Integrable (fun ζ => max (1 - lam * D ζ) 0) P :=
      integrable_of_bdd P _ ((measurable_const.sub (hDm.const_mul lam)).max measurable_const) 1
        (fun ζ => le_max_right _ _)
        (fun ζ => max_le (by nlinarith [hD0 ζ]) zero_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ζ => le_max_right _ _)] at hwb
    calc Q U ≤ ENNReal.ofReal lam * ENNReal.ofReal (δ + η2) +
          ENNReal.ofReal (∫ ζ, max (1 - lam * D ζ) 0 ∂P) :=
          hwb.trans (by have := hπc.le; gcongr)
      _ = ENNReal.ofReal (lam * (δ + η2) + ∫ ζ, max (1 - lam * D ζ) 0 ∂P) := by
          rw [← ENNReal.ofReal_mul hlam0]
          exact (ENNReal.ofReal_add (mul_nonneg hlam0 (by linarith))
            (integral_nonneg fun ζ => le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (ϵ + e) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = ENNReal.ofReal ϵ + e := by
          rw [ENNReal.ofReal_add hϵ0.le e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [prob_compl_eq_one_sub hUm, ENNReal.ofReal_sub _ hϵ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hQU 1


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

theorem dir_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hUm : MeasurableSet U) (D : E → ℝ) (hDm : Measurable D) (hD0 : ∀ ζ, 0 ≤ D ζ)
    (hsel : ∀ η : ℝ, 0 < η → ∃ T : E → E, Measurable T ∧ ∀ ζ, T ζ ∈ U ∧ ‖T ζ - ζ‖ ≤ D ζ + η)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (hx : ENNReal.ofReal (1 - ϵ) ≤
      ⨅ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q Uᶜ) :
    δ / ϵ + ⨅ γ : ℝ, (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) ≤ 0 := by
  by_contra hcon
  have hb := bdd P D hDm hD0 ϵ hϵ0 hϵ1
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ⨅ γ : ℝ, (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) := ⟨_, rfl⟩
  rw [← hI] at hcon
  have hcon' : 0 < δ / ϵ + I := lt_of_not_ge hcon
  obtain ⟨θ, hθpos, hφ⟩ : ∃ θ : ℝ, 0 < θ ∧
      ∀ γ : ℝ, θ ≤ δ + ϵ * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by
    refine ⟨ϵ * (δ / ϵ + I), mul_pos hϵ0 hcon', ?_⟩
    intro γ
    have h1 : I ≤ γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P := hI ▸ ciInf_le hb γ
    have h2 := mul_le_mul_of_nonneg_left h1 hϵ0.le
    have e1 : ϵ * (γ + (1 / ϵ) * ∫ ζ, max (-D ζ - γ) 0 ∂P) =
        ϵ * γ + ∫ ζ, max (-D ζ - γ) 0 ∂P := by field_simp
    have e2 : ϵ * (δ / ϵ + I) = δ + ϵ * I := by field_simp
    linarith
  obtain ⟨R, hR0, hR⟩ := exists_level P D ((1 + ϵ) / 2) (by linarith)
  obtain ⟨κ, hκpos, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ (1 - ϵ) / 2 ∧ κ * (R + 1) ≤ θ / 4 := by
    refine ⟨min ((1 - ϵ) / 2) (θ / (4 * (R + 1))), lt_min (by linarith)
      (div_pos hθpos (by linarith)), min_le_left _ _, ?_⟩
    have := min_le_right ((1 - ϵ) / 2) (θ / (4 * (R + 1)))
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨h, hhpos, hh2⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ θ / 4 := ⟨θ / 4, by linarith, le_rfl⟩
  obtain ⟨η, hηpos, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ θ / 4 := ⟨θ / 4, by linarith, le_rfl⟩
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
  have hmR : (1 + ϵ) / 2 ≤ ∫ ζ, wfun D h (R + h) ζ ∂P := by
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
  obtain ⟨s, hs, hms⟩ : ∃ s ∈ Set.Icc 0 (R + h), ∫ ζ, wfun D h s ζ ∂P = ϵ + κ := by
    have hsub := intermediate_value_Icc (show (0:ℝ) ≤ R + h by linarith) hmc.continuousOn
    have hmem : ϵ + κ ∈ Set.Icc (∫ ζ, wfun D h 0 ζ ∂P) (∫ ζ, wfun D h (R + h) ζ ∂P) :=
      ⟨by rw [hm0]; linarith, by linarith⟩
    exact hsub hmem
  obtain ⟨T, hTm, hT⟩ := hsel η hηpos
  obtain ⟨W, hWdef⟩ : ∃ W : E → ℝ, W = wfun D h s := ⟨_, rfl⟩
  have hW0 : ∀ ζ, 0 ≤ W ζ := by rw [hWdef]; exact hw0 s
  have hW1 : ∀ ζ, W ζ ≤ 1 := by rw [hWdef]; exact hw1 s
  have hWm : Measurable W := by rw [hWdef]; exact hwm s
  have hWi : Integrable W P := by rw [hWdef]; exact hwi s
  have hms' : ∫ ζ, W ζ ∂P = ϵ + κ := by rw [hWdef]; exact hms
  have hpt : ∀ ζ, W ζ * (D ζ + η) ≤
      (s - h) * W ζ - max (-D ζ - (h - s)) 0 + (h + η) * W ζ := by
    intro ζ; rw [hWdef]; exact pt_ineq (D ζ) s h η (hD0 ζ) hhpos
  have hWzero : ∀ ζ, s ≤ D ζ → W ζ = 0 := by
    intro ζ hζ; rw [hWdef]
    show min 1 (max (s - D ζ) 0 / h) = 0
    rw [max_eq_right (by linarith), zero_div, min_eq_right zero_le_one]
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
      rw [← ENNReal.ofReal_add (by linarith [hW1 ζ]) (hW0 ζ), sub_add_cancel, ENNReal.ofReal_one]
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
      show (Prod.snd ∘ fun ζ : E => (T ζ, ζ)) = id from rfl, Measure.map_id, Measure.map_id, hρν]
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
    · intro ζ
      by_cases hζ : D ζ < s
      · calc W ζ * (D ζ + η) ≤ 1 * (D ζ + η) :=
            mul_le_mul_of_nonneg_right (hW1 ζ) (by linarith [hD0 ζ])
          _ ≤ s + η := by linarith
      · rw [hWzero ζ (not_lt.1 hζ), zero_mul]; linarith [hs.1]
  have hGi : Integrable (fun ζ => max (-D ζ - (h - s)) 0) P :=
    integrable_of_bdd P _ ((hDm.neg.sub_const _).max measurable_const) (max (-(h - s)) 0)
      (fun ζ => le_max_right _ _) (fun ζ => max_le_max (by linarith [hD0 ζ]) le_rfl)
  have hreal : ∫ ζ, W ζ * (D ζ + η) ∂P ≤ δ := by
    have hI1 : Integrable (fun ζ => (s - h) * W ζ) P := hWi.const_mul _
    have hI2 : Integrable (fun ζ => (s - h) * W ζ - max (-D ζ - (h - s)) 0) P := hI1.sub hGi
    have hI3 : Integrable (fun ζ => (h + η) * W ζ) P := hWi.const_mul _
    have h1 : ∫ ζ, W ζ * (D ζ + η) ∂P ≤
        ∫ ζ, ((s - h) * W ζ - max (-D ζ - (h - s)) 0 + (h + η) * W ζ) ∂P :=
      integral_mono hintW (hI2.add hI3) hpt
    rw [integral_add hI2 hI3, integral_sub hI1 hGi, integral_const_mul, integral_const_mul,
      hms'] at h1
    have h2 := hφ (h - s)
    have h3 : κ * (s - h) ≤ κ * (R + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hκpos.le
    have h4 : (h + η) * (ϵ + κ) ≤ (h + η) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hTpre : T ⁻¹' Uᶜ = ∅ := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact (hT ζ).1
  have hρuniv : ρ Set.univ = ENNReal.ofReal (1 - (ϵ + κ)) := by
    rw [hρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun ζ => 1 - W ζ) ((integrable_const 1).sub hWi)
        (Filter.Eventually.of_forall fun ζ => (sub_nonneg.2 (hW1 ζ) : (0:ℝ) ≤ 1 - W ζ)),
      integral_sub (integrable_const 1) hWi, hms']
    simp
  have hQU : Q Uᶜ < ENNReal.ofReal (1 - ϵ) := by
    rw [hQ, Measure.add_apply, Measure.map_apply hTm hUm.compl, hTpre, measure_empty, add_zero]
    calc ρ Uᶜ ≤ ρ Set.univ := measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (1 - (ϵ + κ)) := hρuniv
      _ < ENNReal.ofReal (1 - ϵ) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hg : Measurable fun ζ => ENNReal.ofReal (D ζ + η) :=
    ENNReal.measurable_ofReal.comp (hDm.add_const η)
  have hcost : ∫⁻ p, ENNReal.ofReal (‖p.1 - p.2‖ ^ (1:ℝ)) ∂π ≤ ENNReal.ofReal δ := by
    rw [hπ, lintegral_add_measure, lintegral_map cost_meas hdiag, lintegral_map cost_meas hTpair]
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
  have hle : (⨅ Q' ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q' Uᶜ) ≤ Q Uᶜ :=
    iInf₂_le Q hQball
  have hlt := hle.trans_lt hQU
  exact lt_irrefl _ (hx.trans_lt hlt)

theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (U : Set E) (hU : U.Nonempty) (hUm : MeasurableSet U) (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ)
    (hϵ1 : ϵ < 1) (D : E → ℝ) (hD : D = fun ζ => (Metric.infEDist ζ U).toReal) :
    ENNReal.ofReal (1 - ϵ) ≤
      ⨅ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ, Q Uᶜ ↔
      δ / ϵ + WassChanceCvx.CVaR (1 - ϵ) (P.map (fun ζ => -D ζ)) ≤ 0 := by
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
  rw [cvar_eq P D hDm ϵ]
  constructor
  · intro hx
    exact dir_ge P U hUm D hDm hD0 hsel δ ϵ hδ hϵ0 hϵ1 hx
  · intro h
    exact dir_le P U hUm D hDm hD0 hDle δ ϵ hδ hϵ0 hϵ1 h

theorem prop1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (x : Fin n → ℝ) (hx : (WassChanceCvx.safeSet (A x) (b x))ᶜ.Nonempty) :
    x ∈ WassChanceCvx.pessimisticSet A b P δ ϵ ↔
      δ / ϵ + WassChanceCvx.CVaR (1 - ϵ) (P.map (fun ζ => -(WassChanceCvx.unsafeDist (A x) (b x) ζ).toReal)) ≤ 0 := by
  have hcl : IsClosed (WassChanceCvx.safeSet (A x) (b x)) := by
    have : WassChanceCvx.safeSet (A x) (b x) = ⋂ i, {ξ : E | A x i ξ ≤ b x i} := by
      ext ξ; simp [WassChanceCvx.safeSet]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (A x i).continuous continuous_const
  have key := main P _ hx hcl.isOpen_compl.measurableSet δ ϵ hδ hϵ0 hϵ1 _ rfl
  rw [compl_compl] at key
  exact key


theorem halfspace_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : StrongDual ℝ E) (hc : c ≠ 0) (β : ℝ) (ζ : E) :
    Metric.infEDist ζ {ξ | β < c ξ} = ENNReal.ofReal ((β - c ζ) / ‖c‖) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (β - c ζ) 0 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact le_max_right _ _
  have hMge : β - c ζ ≤ M := by rw [hM]; exact le_max_left _ _
  have hofM : ENNReal.ofReal ((β - c ζ) / ‖c‖) = ENNReal.ofReal (M / ‖c‖) := by
    rcases le_total 0 (β - c ζ) with h | h
    · rw [hM, max_eq_left h]
    · have h1 : (β - c ζ) / ‖c‖ ≤ 0 := by rw [div_le_iff₀ hcpos]; linarith
      rw [ENNReal.ofReal_of_nonpos h1, hM, max_eq_right h, zero_div, ENNReal.ofReal_zero]
  apply le_antisymm
  · rw [hofM]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0:ℝ) < ε := hε
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε * ‖c‖ / 2 := ⟨_, rfl⟩
    have hηpos : 0 < η := by rw [hη]; positivity
    have hden : 0 < M / ‖c‖ + ε := add_pos_of_nonneg_of_pos (div_nonneg hM0 hcpos.le) hε'
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (M + η) / (M / ‖c‖ + ε) := ⟨_, rfl⟩
    have hrpos : 0 < r := by rw [hr]; exact div_pos (by linarith) hden
    have hrlt : r < ‖c‖ := by
      rw [hr, div_lt_iff₀ hden]
      have : ‖c‖ * (M / ‖c‖ + ε) = M + ‖c‖ * ε := by field_simp
      rw [this, hη]; nlinarith
    obtain ⟨x0, hx0n, hx0r⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm c hrlt
    obtain ⟨u, hun, hur⟩ : ∃ u : E, ‖u‖ < 1 ∧ r < c u := by
      rcases le_total 0 (c x0) with h | h
      · exact ⟨x0, hx0n, by rwa [Real.norm_eq_abs, abs_of_nonneg h] at hx0r⟩
      · refine ⟨-x0, by rwa [norm_neg], ?_⟩
        rw [map_neg]; rwa [Real.norm_eq_abs, abs_of_nonpos h] at hx0r
    have hcu : 0 < c u := hrpos.trans hur
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (M + η) / c u := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; exact div_pos (by linarith) hcu
    have hmem : ζ + t • u ∈ {ξ | β < c ξ} := by
      show β < c (ζ + t • u)
      rw [map_add, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hcu.ne']
      linarith
    calc Metric.infEDist ζ {ξ | β < c ξ} ≤ edist ζ (ζ + t • u) :=
          Metric.infEDist_le_edist_of_mem hmem
      _ = ENNReal.ofReal (‖t • u‖) := by
          rw [edist_dist, dist_comm, dist_eq_norm, add_sub_cancel_left]
      _ ≤ ENNReal.ofReal (M / ‖c‖ + ε) := by
          apply ENNReal.ofReal_le_ofReal
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
          calc t * ‖u‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hun.le htpos.le
            _ = t := mul_one t
            _ ≤ (M + η) / r := by
                rw [ht]; exact div_le_div_of_nonneg_left (by linarith) hrpos hur.le
            _ = M / ‖c‖ + ε := by rw [hr]; field_simp
      _ = ENNReal.ofReal (M / ‖c‖) + ε := by
          rw [ENNReal.ofReal_add (div_nonneg hM0 hcpos.le) hε'.le, ENNReal.ofReal_coe_nnreal]
  · rw [Metric.le_infEDist]
    intro ξ hξ
    have hξ' : β < c ξ := hξ
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hcpos, dist_eq_norm]
    have h1 : c (ξ - ζ) ≤ ‖c‖ * ‖ξ - ζ‖ :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm c _)
    rw [map_sub, norm_sub_rev] at h1
    nlinarith

theorem unsafe_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) (ha : ∃ i, a i ≠ 0)
    (himp : ∀ i, a i = 0 → 0 ≤ β i) (ζ : E) :
    WassChanceCvx.unsafeDist a β ζ = ENNReal.ofReal (WassChanceCvx.slack a β ζ) := by
  have hU : (WassChanceCvx.safeSet a β)ᶜ = ⋃ i : {i : Fin k // a i ≠ 0}, {ξ | β i < a i ξ} := by
    ext ξ
    simp only [WassChanceCvx.safeSet, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le,
      Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : a i = 0
      · exfalso
        have h1 := himp i h0
        rw [h0] at hi
        simp only [ContinuousLinearMap.zero_apply] at hi
        linarith
      · exact ⟨⟨i, h0⟩, hi⟩
    · rintro ⟨⟨i, _⟩, hi⟩; exact ⟨i, hi⟩
  obtain ⟨i0, hi0⟩ := ha
  haveI : Nonempty {i : Fin k // a i ≠ 0} := ⟨⟨i0, hi0⟩⟩
  unfold WassChanceCvx.unsafeDist WassChanceCvx.slack
  rw [hU, Metric.infEDist_iUnion, ENNReal.ofReal_iInf]
  congr 1; ext i
  exact halfspace_dist (a i) i.2 (β i) ζ

theorem slack_meas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {k : ℕ} (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) :
    Measurable (WassChanceCvx.slack a β) := by
  show Measurable fun ζ => ⨅ i : {i : Fin k // a i ≠ 0}, (β i - a i ζ) / ‖a i‖
  exact Measurable.iInf fun i => ((continuous_const.sub (a i).continuous).div_const _).measurable

theorem slack_nonneg_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (a : Fin k → StrongDual ℝ E) (β : Fin k → ℝ) [Nonempty {i : Fin k // a i ≠ 0}] {ξ : E}
    (hξ : ξ ∈ WassChanceCvx.safeSet a β) : 0 ≤ WassChanceCvx.slack a β ξ :=
  le_ciInf fun i => div_nonneg (sub_nonneg.2 (hξ i)) (norm_nonneg _)

theorem self_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsProbabilityMeasure P] (δ : ℝ) :
    P ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ := by
  have hdiag : Measurable fun ζ : E => (ζ, ζ) := measurable_id.prodMk measurable_id
  have hcpl : P.map (fun ζ => (ζ, ζ)) ∈ WassersteinDRO.StrongDuality.couplings P P :=
    ⟨Measure.isProbabilityMeasure_map hdiag.aemeasurable,
      by rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
      by rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  refine ⟨inferInstance, by simp, ?_⟩
  rw [wass_eq]
  refine (iInf₂_le _ hcpl).trans ?_
  rw [lintegral_map cost_meas hdiag]
  simp


theorem layer {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (f : E → ℝ) (hfm : Measurable f) (ϵ t : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, ((P {ζ | s ≤ f ζ}).toReal - (1 - ϵ)) =
      ϵ * t - ∫ ζ, max (t - max (f ζ) 0) 0 ∂P := by
  have hmono : Antitone fun s : ℝ => (P {ζ | s ≤ f ζ}).toReal := by
    intro a c hac
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ζ hζ => le_trans hac hζ)
  have hii : IntervalIntegrable (fun s : ℝ => (P {ζ | s ≤ f ζ}).toReal) volume 0 t :=
    hmono.intervalIntegrable
  rw [intervalIntegral.integral_sub hii intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  have hkm : Measurable fun ζ => min (max (f ζ) 0) t :=
    (hfm.max measurable_const).min measurable_const
  have hk0 : ∀ ζ, 0 ≤ min (max (f ζ) 0) t := fun ζ => le_min (le_max_right _ _) ht
  have hkt : ∀ ζ, min (max (f ζ) 0) t ≤ t := fun ζ => min_le_right _ _
  have hkint : Integrable (fun ζ => min (max (f ζ) 0) t) P := integrable_of_bdd P _ hkm t hk0 hkt
  have hlc := hkint.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall hk0)
    (Filter.Eventually.of_forall hkt)
  have hset : ∫ s in Set.Ioc 0 t, P.real {a | s ≤ min (max (f a) 0) t} =
      ∫ s in Set.Ioc 0 t, (P {ζ | s ≤ f ζ}).toReal := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    show P.real {a | s ≤ min (max (f a) 0) t} = (P {ζ | s ≤ f ζ}).toReal
    rw [measureReal_def]
    congr 2
    ext a
    simp only [Set.mem_setOf_eq, le_min_iff, le_max_iff]
    constructor
    · rintro ⟨h1 | h1, -⟩
      · exact h1
      · exact absurd h1 (not_le.2 hs.1)
    · intro h; exact ⟨Or.inl h, hs.2⟩
  have hmaxeq : (fun ζ => max (t - max (f ζ) 0) 0) = fun ζ => t - min (max (f ζ) 0) t := by
    funext ζ
    rcases le_total (max (f ζ) 0) t with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith), sub_self]
  rw [hmaxeq, integral_sub (integrable_const t) hkint, integral_const, hlc, hset, ← intervalIntegral.integral_of_le ht,
    probReal_univ, one_smul]
  ring

theorem var_props {E : Type*} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    (f : E → ℝ) (hfm : Measurable f) (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    (∀ s, s < WassChanceCvx.VaR ϵ (P.map (fun ζ => f ζ)) →
        0 ≤ (P {ζ | s ≤ f ζ}).toReal - (1 - ϵ)) ∧
    (∀ s, WassChanceCvx.VaR ϵ (P.map (fun ζ => f ζ)) < s →
        (P {ζ | s ≤ f ζ}).toReal - (1 - ϵ) ≤ 0) := by
  have hmapI : ∀ y, (P.map (fun ζ => f ζ)) (Set.Iic y) = P {ζ | f ζ ≤ y} := fun y =>
    Measure.map_apply (show Measurable fun ζ => f ζ from hfm) measurableSet_Iic
  have hVdef : WassChanceCvx.VaR ϵ (P.map (fun ζ => f ζ)) =
      sInf {y : ℝ | ENNReal.ofReal ϵ ≤ (P.map (fun ζ => f ζ)) (Set.Iic y)} := rfl
  have hbdd : BddBelow {y : ℝ | ENNReal.ofReal ϵ ≤ (P.map (fun ζ => f ζ)) (Set.Iic y)} := by
    obtain ⟨R, -, hR⟩ := exists_level P (fun ζ => -f ζ) (1 - ϵ / 2) (by linarith)
    refine ⟨-R, fun y hy => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hy' : ENNReal.ofReal ϵ ≤ P {ζ | f ζ ≤ y} := by rw [← hmapI]; exact hy
    have hsub : {ζ | f ζ ≤ y} ⊆ {ζ | -f ζ ≤ R}ᶜ := by
      intro ζ hζ hc
      have h1 : f ζ ≤ y := hζ
      have h2 : -f ζ ≤ R := hc
      linarith
    have hmeas : MeasurableSet {ζ | -f ζ ≤ R} := measurableSet_le hfm.neg measurable_const
    have h3 : P.real {ζ | f ζ ≤ y} ≤ P.real {ζ | -f ζ ≤ R}ᶜ := measureReal_mono hsub
    rw [probReal_compl_eq_one_sub hmeas] at h3
    have h4 : ϵ ≤ P.real {ζ | f ζ ≤ y} := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) hy'
      rwa [ENNReal.toReal_ofReal hϵ0.le] at this
    linarith
  have hne : ({y : ℝ | ENNReal.ofReal ϵ ≤ (P.map (fun ζ => f ζ)) (Set.Iic y)}).Nonempty := by
    obtain ⟨R, -, hR⟩ := exists_level P f ϵ hϵ1
    refine ⟨R, ?_⟩
    show ENNReal.ofReal ϵ ≤ (P.map (fun ζ => f ζ)) (Set.Iic R)
    rw [hmapI]
    calc ENNReal.ofReal ϵ ≤ ENNReal.ofReal (P.real {ζ | f ζ ≤ R}) := ENNReal.ofReal_le_ofReal hR
      _ = P {ζ | f ζ ≤ R} := ENNReal.ofReal_toReal (measure_ne_top _ _)
  constructor
  · intro s hs
    rw [hVdef] at hs
    have hsV : s ∉ {y : ℝ | ENNReal.ofReal ϵ ≤ (P.map (fun ζ => f ζ)) (Set.Iic y)} :=
      fun h => absurd (csInf_le hbdd h) (not_le.2 hs)
    have h1 : P {ζ | f ζ ≤ s} < ENNReal.ofReal ϵ := by
      rw [← hmapI]; exact not_le.1 hsV
    have h2 : P.real {ζ | f ζ ≤ s} < ϵ := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h1
      rwa [ENNReal.toReal_ofReal hϵ0.le] at this
    have hmeas : MeasurableSet {ζ | f ζ ≤ s} := measurableSet_le hfm measurable_const
    have h3 : P.real {ζ | f ζ ≤ s}ᶜ ≤ P.real {ζ | s ≤ f ζ} := measureReal_mono fun ζ hζ => by
      have h5 : ¬ f ζ ≤ s := hζ
      show s ≤ f ζ
      linarith [not_le.1 h5]
    rw [probReal_compl_eq_one_sub hmeas] at h3
    show 0 ≤ P.real {ζ | s ≤ f ζ} - (1 - ϵ)
    linarith
  · intro s hs
    rw [hVdef] at hs
    obtain ⟨y, hyV, hys⟩ := exists_lt_of_csInf_lt hne hs
    have h1 : ENNReal.ofReal ϵ ≤ P {ζ | f ζ ≤ y} := by rw [← hmapI]; exact hyV
    have h2 : ϵ ≤ P.real {ζ | f ζ ≤ y} := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) h1
      rwa [ENNReal.toReal_ofReal hϵ0.le] at this
    have hmeas : MeasurableSet {ζ | s ≤ f ζ} := measurableSet_le measurable_const hfm
    have h3 : P.real {ζ | f ζ ≤ y} ≤ P.real {ζ | s ≤ f ζ}ᶜ := measureReal_mono fun ζ hζ => by
      have h5 : f ζ ≤ y := hζ
      show ¬ s ≤ f ζ
      intro h6
      linarith
    rw [probReal_compl_eq_one_sub hmeas] at h3
    show P.real {ζ | s ≤ f ζ} - (1 - ϵ) ≤ 0
    linarith

theorem psi_le (g : ℝ → ℝ) (hg : ∀ a c, IntervalIntegrable g volume a c) (v : ℝ)
    (h1 : ∀ s, s < v → 0 ≤ g s) (h2 : ∀ s, v < s → g s ≤ 0) (t : ℝ) :
    ∫ s in (0:ℝ)..t, g s ≤ ∫ s in (0:ℝ)..v, g s := by
  have key := intervalIntegral.integral_interval_sub_left (hg 0 v) (hg 0 t)
  have hnn : 0 ≤ ∫ s in t..v, g s := by
    rcases le_total t v with htv | htv
    · have := intervalIntegral.integral_mono_on_of_le_Ioo htv (intervalIntegrable_const (c := (0:ℝ)))
        (hg t v) (fun s hs => h1 s hs.2)
      simpa using this
    · rw [intervalIntegral.integral_symm]
      have := intervalIntegral.integral_mono_on_of_le_Ioo htv (hg v t)
        (intervalIntegrable_const (c := (0:ℝ))) (fun s hs => h2 s hs.1)
      simp only [intervalIntegral.integral_zero] at this
      linarith
  linarith

end Gb4P2

open WassChanceCvx

theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (α : EReal) (hP : IsAlphaConcaveMeasure α P)
    (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (x : Fin n → ℝ) (hA : A x ≠ 0) :
    x ∈ pessimisticSet A b P δ ϵ ↔
      (δ ≤ ∫ t in (0 : ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | t ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) ∧
        ENNReal.ofReal (1 - ϵ) ≤ P (safeSet (A x) (b x)) := by
  obtain ⟨i0, hi0⟩ : ∃ i, A x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hA (funext h)
  have hex : ∃ i, A x i ≠ 0 := ⟨i0, hi0⟩
  haveI hne : Nonempty {i : Fin k // A x i ≠ 0} := ⟨⟨i0, hi0⟩⟩
  have hball : x ∈ pessimisticSet A b P δ ϵ →
      ENNReal.ofReal (1 - ϵ) ≤ P (safeSet (A x) (b x)) := by
    intro hmem
    have hmem' : ENNReal.ofReal (1 - ϵ) ≤
        ⨅ Q ∈ WassersteinDRO.StrongDuality.ambiguityBall δ 1 P Set.univ,
          Q (safeSet (A x) (b x)) := hmem
    exact hmem'.trans (iInf₂_le P (Gb4P2.self_mem_ball P δ))
  by_cases himp : ∀ i, A x i = 0 → 0 ≤ b x i
  swap
  · push_neg at himp
    obtain ⟨j, hj0, hjb⟩ := himp
    have hS : safeSet (A x) (b x) = ∅ := by
      ext ξ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      have h1 : A x j ξ ≤ b x j := h j
      rw [hj0] at h1
      simp only [ContinuousLinearMap.zero_apply] at h1
      linarith
    have hpos : ¬ ENNReal.ofReal (1 - ϵ) ≤ P (safeSet (A x) (b x)) := by
      rw [hS, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
      linarith
    constructor
    · intro hmem; exact absurd (hball hmem) hpos
    · rintro ⟨-, h⟩; exact absurd h hpos
  have hfm : Measurable (slack (A x) (b x)) := Gb4P2.slack_meas _ _
  obtain ⟨Dp, hDp⟩ : ∃ Dp : E → ℝ, Dp = fun ζ => max (slack (A x) (b x) ζ) 0 := ⟨_, rfl⟩
  have hDpt : ∀ ζ, Dp ζ = max (slack (A x) (b x) ζ) 0 := fun ζ => by rw [hDp]
  have hDpm : Measurable Dp := by rw [hDp]; exact hfm.max measurable_const
  have hDp0 : ∀ ζ, 0 ≤ Dp ζ := fun ζ => by rw [hDpt ζ]; exact le_max_right _ _
  have hfun : (fun ζ => -(unsafeDist (A x) (b x) ζ).toReal) = fun ζ => -Dp ζ := by
    funext ζ
    rw [Gb4P2.unsafe_eq _ _ hex himp ζ, ENNReal.toReal_ofReal', hDpt ζ]
  have hSc : (safeSet (A x) (b x))ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := Gb4P2.unsafe_eq _ _ hex himp (0 : E)
    unfold unsafeDist at h1
    rw [h, Metric.infEDist_empty] at h1
    exact ENNReal.ofReal_ne_top h1.symm
  have hP1 := Gb4P2.prop1 A b P δ ϵ hδ hϵ0 hϵ1 x hSc
  rw [hfun, Gb4P2.cvar_eq P Dp hDpm ϵ] at hP1
  obtain ⟨hpos, hneg⟩ := Gb4P2.var_props P _ hfm ϵ hϵ0 hϵ1
  have hmono : Antitone fun s : ℝ => (P {ζ | s ≤ slack (A x) (b x) ζ}).toReal := by
    intro a c hac
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ζ hζ => le_trans hac hζ)
  have hgi : ∀ a c, IntervalIntegrable
      (fun s : ℝ => (P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ)) volume a c :=
    fun a c => hmono.intervalIntegrable.sub intervalIntegrable_const
  have hψ := Gb4P2.psi_le _ hgi _ hpos hneg
  have hlay := fun t ht => Gb4P2.layer P (slack (A x) (b x)) hfm ϵ t ht
  have hbd := Gb4P2.bdd P Dp hDpm hDp0 ϵ hϵ0 hϵ1
  constructor
  · intro hmem
    refine ⟨?_, hball hmem⟩
    have hC := hP1.1 hmem
    have h00 := hψ 0
    rw [intervalIntegral.integral_same] at h00
    have hG : ∀ γ : ℝ, -((∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
        ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ) ≤
        γ + (1 / ϵ) * ∫ ζ, max (-Dp ζ - γ) 0 ∂P := by
      intro γ
      have hint0 : 0 ≤ ∫ ζ, max (-Dp ζ - γ) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
      rcases le_total 0 (-γ) with ht | ht
      · have h1 := hlay (-γ) ht
        have h2 := hψ (-γ)
        have e : ∫ ζ, max (-Dp ζ - γ) 0 ∂P =
            ∫ ζ, max (-γ - max (slack (A x) (b x) ζ) 0) 0 ∂P := by
          congr 1; funext ζ; rw [hDpt ζ]; congr 1; ring
        rw [e]
        rw [e] at hint0
        rw [h1] at h2
        have h3 : (1 / ϵ) * (-ϵ * γ - ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
            ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) ≤
            (1 / ϵ) * ∫ ζ, max (-γ - max (slack (A x) (b x) ζ) 0) 0 ∂P :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : (1 / ϵ) * (-ϵ * γ - ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
            ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) =
            -γ - (∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
            ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ := by
          field_simp
        linarith
      · have h3 : 0 ≤ (1 / ϵ) * ∫ ζ, max (-Dp ζ - γ) 0 ∂P := mul_nonneg (by positivity) hint0
        have h4 : 0 ≤ (∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
            ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ := div_nonneg h00 hϵ0.le
        linarith
    have hle := le_ciInf hG
    have e3 : δ / ϵ - (∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
        ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ =
        (δ - ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
        ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ := by ring
    have h5 : (δ - ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
        ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ ≤ 0 := by linarith
    have h6 := (div_nonpos_iff.1 h5)
    rcases h6 with ⟨-, h7⟩ | ⟨h7, -⟩
    · linarith
    · linarith
  · rintro ⟨hδv, hS⟩
    apply hP1.2
    have hv0 : 0 ≤ VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) := by
      by_contra hneg'
      push_neg at hneg'
      have hge : 0 ≤ ∫ s in (VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)))..(0:ℝ),
          ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ)) := by
        apply intervalIntegral.integral_nonneg hneg'.le
        intro s hs
        have hsub : safeSet (A x) (b x) ⊆ {ζ | s ≤ slack (A x) (b x) ζ} := fun ζ hζ => by
          have := Gb4P2.slack_nonneg_of_mem (A x) (b x) hζ
          show s ≤ slack (A x) (b x) ζ
          linarith [hs.2]
        have h1 := hS.trans (measure_mono hsub)
        have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
        rw [ENNReal.toReal_ofReal (by linarith)] at h2
        linarith
      rw [intervalIntegral.integral_symm] at hδv
      linarith
    have h1 := ciInf_le hbd (-VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)))
    have h2 := hlay _ hv0
    have e : ∫ ζ, max (-Dp ζ - -VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ))) 0 ∂P =
        ∫ ζ, max (VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) -
          max (slack (A x) (b x) ζ) 0) 0 ∂P := by
      congr 1; funext ζ; rw [hDpt ζ]; congr 1; ring
    rw [e] at h1
    have e2 : (1 / ϵ) * ∫ ζ, max (VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) -
          max (slack (A x) (b x) ζ) 0) 0 ∂P =
        (1 / ϵ) * (ϵ * VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) -
          ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) := by
      rw [h2]; ring
    rw [e2] at h1
    have e3 : (1 / ϵ) * (ϵ * VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) -
          ∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) =
        VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)) -
          (∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ := by
      field_simp
    have h4 : δ / ϵ ≤ (∫ s in (0:ℝ)..VaR ϵ (P.map (fun ζ => slack (A x) (b x) ζ)),
          ((P {ζ | s ≤ slack (A x) (b x) ζ}).toReal - (1 - ϵ))) / ϵ :=
      div_le_div_of_nonneg_right hδv hϵ0.le
    linarith
