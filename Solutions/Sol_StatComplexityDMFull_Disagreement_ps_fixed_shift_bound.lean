import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_MeanModel
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient
import Theorems.Thm_StatComplexityDMFull_Disagreement_decoupling_disagreement

set_option autoImplicit false

open MeasureTheory

lemma aux_dms (M : Type*) [TopologicalSpace M] [DiscreteTopology M]
    [MeasurableSpace M] [BorelSpace M] : DiscreteMeasurableSpace M :=
  ⟨fun s => (isOpen_discrete s).measurableSet⟩

open StatComplexityDMFull.Disagreement in
lemma aux_countable {M : Type*} [TopologicalSpace M] [DiscreteTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : RadonLaw M) :
    ∃ S : Set M, S.Countable ∧ μ.val Sᶜ = 0 := by
  have := aux_dms M
  have hr := μ.radon
  have h : ∀ k : ℕ, ∃ K : Set M, IsCompact K ∧ 1 - ((k:ENNReal)+1)⁻¹ < μ.val K := by
    intro k
    have h1 : 1 - ((k:ENNReal)+1)⁻¹ < μ.val Set.univ := by
      rw [measure_univ]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
    obtain ⟨K, _, hK, h2⟩ := hr.innerRegular MeasurableSet.univ _ h1
    exact ⟨K, hK, h2⟩
  choose K hK hKm using h
  refine ⟨⋃ k, K k, Set.countable_iUnion fun k => (hK k).finite_of_discrete.countable, ?_⟩
  rw [measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ]
  apply tsub_eq_zero_of_le
  have ht : Filter.Tendsto (fun k : ℕ => (1:ENNReal) - ((k:ENNReal)+1)⁻¹) Filter.atTop (nhds (1 - 0)) := by
    apply ENNReal.Tendsto.sub tendsto_const_nhds _ (Or.inl ENNReal.one_ne_top)
    have := (Filter.tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  rw [tsub_zero] at ht
  exact le_of_tendsto' ht fun k => (hKm k).le.trans (measure_mono (Set.subset_iUnion K k))

/-- Joint measurability, for a law carried by a countable set. -/
lemma aux_joint {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] {S : Set M} (hS : S.Countable) (hS0 : μ Sᶜ = 0)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : M → X → ℝ) (hf : ∀ m, Measurable (f m)) :
    AEStronglyMeasurable (fun p : M × X => f p.1 p.2) (μ.prod ν) := by
  classical
  have h1 : Measurable (fun p : M × X => S.indicator (fun m => f m p.2) p.1) := by
    intro B hB
    have : (fun p : M × X => S.indicator (fun m => f m p.2) p.1) ⁻¹' B =
        (⋃ m ∈ S, ({m} : Set M) ×ˢ (f m ⁻¹' B)) ∪ (Sᶜ ×ˢ {x | (0:ℝ) ∈ B}) := by
      ext ⟨m, x⟩
      by_cases hm : m ∈ S <;> simp [hm]
    rw [this]
    refine (MeasurableSet.biUnion hS fun m _ =>
      (MeasurableSet.of_discrete).prod (hf m hB)).union (MeasurableSet.of_discrete.prod ?_)
    exact MeasurableSet.const _
  refine ⟨_, h1.stronglyMeasurable, ?_⟩
  have h2 : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ S := by
    have : ∀ᵐ m ∂μ, m ∈ S := hS0
    exact Measure.quasiMeasurePreserving_fst.ae this
  filter_upwards [h2] with p hp
  simp [hp]

lemma aux_integrable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) (C : ℝ) (h : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf C (Filter.Eventually.of_forall h)

open StatComplexityDMFull.Disagreement in
lemma coeff_anti {Z A : Type*} [MeasurableSpace Z] (μ : Measure Z) (a : Z → A)
    (F : Set (A → ℝ)) (d e e' : ℝ) (h : e ≤ e') :
    disagreementCoeff μ a F d e' ≤ disagreementCoeff μ a F d e := by
  apply max_le_max le_rfl
  apply sSup_le_sSup
  rintro x ⟨D, s, h1, h2, h3⟩
  exact ⟨D, s, h1, h.trans h2, h3⟩

lemma abs_sub_le_one' {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : |x - y| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma sq_sub_le_one' {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |(x - y) ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_sub_le_one' hx hy)

open StatComplexityDMFull.Disagreement in
theorem fixed_shift {M A : Type*} [TopologicalSpace M] [DiscreteTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace A]
    (μ : RadonLaw M) (D : MeanModel M A) (n : M)
    (γ : ℝ) (hγ : Real.exp 1 ≤ γ) :
    ((∫ m, D.mean m (D.optimal m) - D.mean n (D.optimal m) ∂μ.val : ℝ) : EReal) ≤
      (⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((24 * Real.log (max γ (Real.exp 1)) ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val D.optimal (shiftClass (meanClass D) (D.mean n)) Δ.val γ⁻¹) +
      ((γ / 4 * (∫ a, (∫ m, (D.mean m a - D.mean n a) ^ 2 ∂μ.val)
        ∂(posteriorLaw μ.val D.optimal)) : ℝ) : EReal) := by
  have hγ0 : 0 < γ := (Real.exp_pos 1).trans_le hγ
  have := aux_dms M
  obtain ⟨S, hS, hS0⟩ := aux_countable μ
  have hopt : Measurable D.optimal := Measurable.of_discrete
  have hcr : AEStronglyMeasurable
      (fun p : M × M => (D.mean p.1 (D.optimal p.2) - D.mean n (D.optimal p.2)) ^ 2)
      (μ.val.prod μ.val) :=
    aux_joint μ.val hS hS0 μ.val
      (fun m m' => (D.mean m (D.optimal m') - D.mean n (D.optimal m')) ^ 2)
      (fun _ => Measurable.of_discrete)
  have key := decoupling_disagreement μ (shiftClass (meanClass D) (D.mean n)) 1 zero_le_one
    (by
      rintro f ⟨_, ⟨m, rfl⟩, rfl⟩ a
      exact abs_sub_le_one' (D.range _ _) (D.range _ _))
    (fun m a => D.mean m a - D.mean n a) (fun m => ⟨D.mean m, ⟨m, rfl⟩, rfl⟩) D.optimal hopt
    (fun f _ => (Measurable.of_discrete).aestronglyMeasurable)
    ((Measurable.of_discrete).aestronglyMeasurable) hcr
    (fun d s _ _ => (MeasurableSet.of_discrete).nullMeasurableSet) (γ / 4) (by positivity)
  have hbd : ∀ m a, |D.mean m a - D.mean n a| ≤ 1 := fun m a =>
    abs_sub_le_one' (D.range _ _) (D.range _ _)
  have hL : (∫ m, D.mean m (D.optimal m) - D.mean n (D.optimal m) ∂μ.val) ≤
      ∫ z, |(fun m a => D.mean m a - D.mean n a) z (D.optimal z)| ∂μ.val := by
    apply integral_mono
    · exact aux_integrable _ (Measurable.of_discrete).aestronglyMeasurable 1 fun m => hbd _ _
    · refine aux_integrable _ (Measurable.of_discrete).aestronglyMeasurable 1 fun m => ?_
      rw [abs_abs]; exact hbd _ _
    · intro m; exact le_abs_self _
  refine (EReal.coe_le_coe_iff.2 hL).trans (key.trans ?_)
  have hpr : IsProbabilityMeasure (posteriorLaw μ.val D.optimal) :=
    Measure.isProbabilityMeasure_map hopt.aemeasurable
  have hj := aux_joint μ.val hS hS0 (posteriorLaw μ.val D.optimal)
      (fun m a => (D.mean m a - D.mean n a) ^ 2)
      (fun m => ((D.measurable m).sub (D.measurable n)).pow_const 2)
  have hE : (∫ z, (∫ z', ((fun m a => D.mean m a - D.mean n a) z (D.optimal z')) ^ 2 ∂μ.val) ∂μ.val)
      = ∫ a, (∫ m, (D.mean m a - D.mean n a) ^ 2 ∂μ.val) ∂(posteriorLaw μ.val D.optimal) := by
    have hsw := integral_integral_swap (μ := μ.val) (ν := posteriorLaw μ.val D.optimal)
      (f := fun m a => (D.mean m a - D.mean n a) ^ 2)
      (aux_integrable _ hj 1 fun p => sq_sub_le_one' (D.range _ _) (D.range _ _))
    rw [← hsw]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun m => ?_
    show _ = ∫ y, (D.mean m y - D.mean n y) ^ 2 ∂(Measure.map D.optimal μ.val)
    have hms : Measurable (fun y => (D.mean m y - D.mean n y) ^ 2) :=
      ((D.measurable m).sub (D.measurable n)).pow_const 2
    exact (integral_map hopt.aemeasurable hms.aestronglyMeasurable).symm
  rw [hE]
  apply add_le_add_left
  apply iInf_mono
  intro Δ
  apply add_le_add_right
  have hmx : (1:ℝ) ≤ Real.log (max (1 * (γ / 4)) (Real.exp 1)) := by
    rw [Real.le_log_iff_exp_le (lt_max_of_lt_right (Real.exp_pos 1))]
    exact le_max_right _ _
  have hlog : Real.log (max (1 * (γ / 4)) (Real.exp 1)) ≤ Real.log (max γ (Real.exp 1)) := by
    apply Real.log_le_log (lt_max_of_lt_right (Real.exp_pos 1))
    apply max_le_max _ le_rfl
    linarith
  have hc : 6 * Real.log (max (1 * (γ / 4)) (Real.exp 1)) ^ 2 / (γ / 4) ≤
      24 * Real.log (max γ (Real.exp 1)) ^ 2 / γ := by
    have : 6 * Real.log (max (1 * (γ / 4)) (Real.exp 1)) ^ 2 / (γ / 4) =
      24 * Real.log (max (1 * (γ / 4)) (Real.exp 1)) ^ 2 / γ := by field_simp; ring
    rw [this]
    gcongr
  apply mul_le_mul (EReal.coe_le_coe_iff.2 hc)
  · apply coeff_anti
    apply inv_anti₀ (by positivity); linarith
  · exact le_trans zero_le_one (le_max_left _ _)
  · exact EReal.coe_nonneg.2 (by positivity)

open StatComplexityDMFull.Disagreement in
/-- Section E.2.2, final display, p. 106. The comparison model is fixed, outside all integrals. -/
theorem solution {M A : Type*} [TopologicalSpace M] [DiscreteTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace A]
    (μ : RadonLaw M) (D : MeanModel M A) (n : M)
    (γ : ℝ) (hγ : Real.exp 1 ≤ γ) :
    ((∫ m, D.mean m (D.optimal m) - D.mean n (D.optimal m) ∂μ.val : ℝ) : EReal) ≤
      (⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((24 * Real.log (max γ (Real.exp 1)) ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val D.optimal (shiftClass (meanClass D) (D.mean n)) Δ.val γ⁻¹) +
      ((γ / 4 * (∫ a, (∫ m, (D.mean m a - D.mean n a) ^ 2 ∂μ.val)
        ∂(posteriorLaw μ.val D.optimal)) : ℝ) : EReal) :=
  fixed_shift μ D n γ hγ
