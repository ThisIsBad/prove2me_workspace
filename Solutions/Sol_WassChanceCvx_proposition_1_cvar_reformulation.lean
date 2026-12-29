import Mathlib
import Definitions.Def_WassChanceCvx_pessimisticSet
import Definitions.Def_WassChanceCvx_unsafeDist
import Definitions.Def_WassChanceCvx_CVaR

open MeasureTheory

namespace Gb4P1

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

end Gb4P1

open WassChanceCvx

theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → StrongDual ℝ E)) (b : (Fin n → ℝ) →ᵃ[ℝ] (Fin k → ℝ))
    (P : Measure E) [IsProbabilityMeasure P] (δ ϵ : ℝ) (hδ : 0 < δ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1)
    (x : Fin n → ℝ) (hx : (safeSet (A x) (b x))ᶜ.Nonempty) :
    x ∈ pessimisticSet A b P δ ϵ ↔
      δ / ϵ + CVaR (1 - ϵ) (P.map (fun ζ => -(unsafeDist (A x) (b x) ζ).toReal)) ≤ 0 := by
  have hcl : IsClosed (safeSet (A x) (b x)) := by
    have : safeSet (A x) (b x) = ⋂ i, {ξ : E | A x i ξ ≤ b x i} := by
      ext ξ; simp [safeSet]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (A x i).continuous continuous_const
  have key := Gb4P1.main P _ hx hcl.isOpen_compl.measurableSet δ ϵ hδ hϵ0 hϵ1 _ rfl
  rw [compl_compl] at key
  exact key
