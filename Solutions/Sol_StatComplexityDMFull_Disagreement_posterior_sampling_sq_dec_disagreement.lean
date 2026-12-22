import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_MeanModel
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient
import Definitions.Def_StatComplexityDMFull_Disagreement_Objective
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

lemma int_sub3 {X : Type*} [MeasurableSpace X] (ν : Measure X) (f h k : X → ℝ) (c : ℝ)
    (hf : Integrable f ν) (hh : Integrable h ν) (hk : Integrable k ν) :
    ∫ x, f x - h x - c * k x ∂ν = ∫ x, f x ∂ν - ∫ x, h x ∂ν - c * ∫ x, k x ∂ν := by
  have h1 : ∫ x, f x - h x - c * k x ∂ν = ∫ x, f x - h x ∂ν - ∫ x, c * k x ∂ν :=
    integral_sub (hf.sub hh) (hk.const_mul c)
  rw [h1, integral_sub hf hh, integral_const_mul]

lemma int_affine {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (k : X → ℝ) (b c : ℝ) (hk : Integrable k ν) :
    ∫ x, b + c * k x ∂ν = b + c * ∫ x, k x ∂ν := by
  have h1 : ∫ x, b + c * k x ∂ν = ∫ _, b ∂ν + ∫ x, c * k x ∂ν :=
    integral_add (integrable_const b) (hk.const_mul c)
  rw [h1, integral_const_mul]; simp

open StatComplexityDMFull.Disagreement in
/-- Theorem 6.2 (72), p. 45, with the posterior-sampling certificate and the defined DEC.
The external reference mean need not be in the model class or its convex hull. -/
theorem solution {M A : Type*}
    [TopologicalSpace M] [DiscreteTopology M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : RadonLaw M) (D : MeanModel M A) (g : A → ℝ)
    (hg : Measurable g) (hgrange : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (γ : ℝ) (hγ : Real.exp 1 ≤ γ) :
    MeasureTheory.IsProbabilityMeasure (posteriorLaw μ.val D.optimal) ∧
    MeasureTheory.Measure.InnerRegular (posteriorLaw μ.val D.optimal) ∧
    sqDEC μ.val D g γ ≤ (sqDecObjective μ.val D g γ (posteriorLaw μ.val D.optimal) : EReal) ∧
    (sqDecObjective μ.val D g γ (posteriorLaw μ.val D.optimal) : EReal) ≤
      posteriorBound μ.val D γ := by
  have hγ0 : 0 < γ := (Real.exp_pos 1).trans_le hγ
  have := aux_dms M
  obtain ⟨S, hS, hS0⟩ := aux_countable μ
  have hopt : Measurable D.optimal := Measurable.of_discrete
  have hpr : IsProbabilityMeasure (posteriorLaw μ.val D.optimal) :=
    Measure.isProbabilityMeasure_map hopt.aemeasurable
  have hir : Measure.InnerRegular (posteriorLaw μ.val D.optimal) := by
    constructor
    intro U hU r hr
    have hr' : r < μ.val (D.optimal ⁻¹' U) := by
      rwa [posteriorLaw, Measure.map_apply hopt hU] at hr
    obtain ⟨K, hKU, hK, h2⟩ := μ.radon.innerRegular (hopt hU) r hr'
    refine ⟨D.optimal '' K, Set.image_subset_iff.2 hKU, hK.image continuous_of_discreteTopology,
      h2.trans_le ?_⟩
    exact (measure_mono (Set.subset_preimage_image _ _)).trans
      (Measure.le_map_apply hopt.aemeasurable _)
  refine ⟨hpr, hir, sInf_le ⟨⟨_, hpr, hir⟩, rfl⟩, ?_⟩
  set p := posteriorLaw μ.val D.optimal with hp
  -- joint measurability and integrability
  have jm : ∀ (f : M → A → ℝ), (∀ m, Measurable (f m)) → (∃ C, ∀ m a, |f m a| ≤ C) →
      Integrable (fun q : M × A => f q.1 q.2) (μ.val.prod p) := by
    rintro f hf ⟨C, hC⟩
    exact aux_integrable _ (aux_joint μ.val hS hS0 p f hf) C fun q => hC _ _
  have hsqm : ∀ m, Measurable (fun a => (D.mean m a - g a) ^ 2) := fun m =>
    ((D.measurable m).sub hg).pow_const 2
  have I1 : Integrable (fun q : M × A => D.mean q.1 q.2) (μ.val.prod p) :=
    jm _ D.measurable ⟨1, fun m a => abs_le.2 ⟨by linarith [(D.range m a).1], (D.range m a).2⟩⟩
  have I2 : Integrable (fun q : M × A => (D.mean q.1 q.2 - g q.2) ^ 2) (μ.val.prod p) :=
    jm (fun m a => (D.mean m a - g a) ^ 2) hsqm
      ⟨1, fun m a => sq_sub_le_one' (D.range _ _) (hgrange _)⟩
  have I0 : ∀ f : M → ℝ, (∀ m, |f m| ≤ 1) → Integrable f μ.val := fun f hf =>
    aux_integrable _ (Measurable.of_discrete).aestronglyMeasurable 1 hf
  have J1 : ∀ m, Integrable (D.mean m) p := fun m =>
    aux_integrable _ (D.measurable m).aestronglyMeasurable 1
      fun a => abs_le.2 ⟨by linarith [(D.range m a).1], (D.range m a).2⟩
  have J2 : ∀ m, Integrable (fun a => (D.mean m a - g a) ^ 2) p := fun m =>
    aux_integrable _ (hsqm m).aestronglyMeasurable 1
      fun a => sq_sub_le_one' (D.range _ _) (hgrange _)
  set V : ℝ := ∫ m, D.mean m (D.optimal m) ∂μ.val with hV
  set W : ℝ := ∫ m, ∫ a, D.mean m a ∂p ∂μ.val with hW
  set Q : ℝ := ∫ m, ∫ a, (D.mean m a - g a) ^ 2 ∂p ∂μ.val with hQ
  have IV : Integrable (fun m => D.mean m (D.optimal m)) μ.val := I0 _
    fun m => abs_le.2 ⟨by linarith [(D.range m (D.optimal m)).1], (D.range _ _).2⟩
  have K1 : Integrable (fun m => ∫ a, D.mean m a ∂p) μ.val := I1.integral_prod_left
  have K2 : Integrable (fun m => ∫ a, (D.mean m a - g a) ^ 2 ∂p) μ.val := I2.integral_prod_left
  have hobj : sqDecObjective μ.val D g γ p = V - W - γ * Q := by
    unfold sqDecObjective
    have : ∀ m, (∫ a, D.mean m (D.optimal m) - D.mean m a - γ * (D.mean m a - g a) ^ 2 ∂p) =
        D.mean m (D.optimal m) - (∫ a, D.mean m a ∂p) - γ * ∫ a, (D.mean m a - g a) ^ 2 ∂p := by
      intro m
      rw [int_sub3 p (fun _ => D.mean m (D.optimal m)) (D.mean m) (fun a => (D.mean m a - g a) ^ 2)
        γ (integrable_const _) (J1 m) (J2 m)]
      simp
    simp_rw [this]
    exact int_sub3 μ.val _ _ _ γ IV K1 K2
  -- the pointwise bound
  have hB : ∀ n, (((V - ∫ a, D.mean n a ∂p : ℝ)) : EReal) ≤ posteriorBound μ.val D γ +
      ((γ / 4 * (2 * Q + 2 * ∫ a, (D.mean n a - g a) ^ 2 ∂p) : ℝ) : EReal) := by
    intro n
    have h1 := fixed_shift μ D n γ hγ
    have e1 : (∫ m, D.mean m (D.optimal m) - D.mean n (D.optimal m) ∂μ.val) =
        V - ∫ a, D.mean n a ∂p := by
      rw [integral_sub IV (I0 _ fun m => abs_le.2
        ⟨by linarith [(D.range n (D.optimal m)).1], (D.range _ _).2⟩)]
      congr 1
      rw [hp, posteriorLaw, integral_map hopt.aemeasurable (D.measurable n).aestronglyMeasurable]
    rw [e1] at h1
    refine h1.trans (add_le_add ?_ (EReal.coe_le_coe_iff.2 ?_))
    · unfold posteriorBound
      rw [max_eq_left hγ]
      apply iInf_mono
      intro Δ
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.2 (by positivity))
      exact le_iSup (fun m : M => disagreementCoeff μ.val D.optimal
        (shiftClass (meanClass D) (D.mean m)) Δ.val γ⁻¹) n
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have I3 : Integrable (fun q : M × A => (D.mean q.1 q.2 - D.mean n q.2) ^ 2)
          (μ.val.prod p) :=
        jm (fun m a => (D.mean m a - D.mean n a) ^ 2)
          (fun m => ((D.measurable m).sub (D.measurable n)).pow_const 2)
          ⟨1, fun m a => sq_sub_le_one' (D.range _ _) (D.range _ _)⟩
      rw [← hp, ← integral_integral_swap I3]
      have : ∀ m, (∫ a, (D.mean m a - D.mean n a) ^ 2 ∂p) ≤
          2 * (∫ a, (D.mean n a - g a) ^ 2 ∂p) + 2 * ∫ a, (D.mean m a - g a) ^ 2 ∂p := by
        intro m
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((J2 n).const_mul 2) ((J2 m).const_mul 2)]
        apply integral_mono
        · exact aux_integrable _
            (((D.measurable m).sub (D.measurable n)).pow_const 2).aestronglyMeasurable 1
            fun a => sq_sub_le_one' (D.range _ _) (D.range _ _)
        · exact ((J2 n).const_mul 2).add ((J2 m).const_mul 2)
        · intro a
          show (D.mean m a - D.mean n a) ^ 2 ≤
            2 * (D.mean n a - g a) ^ 2 + 2 * (D.mean m a - g a) ^ 2
          nlinarith [sq_nonneg ((D.mean m a - g a) + (D.mean n a - g a))]
      refine (integral_mono I3.integral_prod_left
        ((integrable_const _).add (K2.const_mul 2)) this).trans ?_
      apply le_of_eq
      refine (int_affine μ.val _ _ _ K2).trans ?_
      ring
  -- average over the comparison model
  rw [hobj]
  have hne : Nonempty M := μ.val.nonempty_of_neZero
  generalize posteriorBound μ.val D γ = B at hB ⊢
  induction B using EReal.rec with
  | bot =>
    have := hB hne.some
    rw [EReal.bot_add] at this
    exact absurd (le_bot_iff.1 this) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe b =>
    have hB' : ∀ n, V - (∫ a, D.mean n a ∂p) ≤
        b + γ / 4 * (2 * Q + 2 * ∫ a, (D.mean n a - g a) ^ 2 ∂p) := by
      intro n
      have := hB n
      rw [← EReal.coe_add] at this
      exact EReal.coe_le_coe_iff.1 this
    have hK : Integrable (fun n => (b + γ / 2 * Q) + γ / 2 * ∫ a, (D.mean n a - g a) ^ 2 ∂p)
        μ.val := (integrable_const _).add (K2.const_mul _)
    have h : ∫ n, V - (∫ a, D.mean n a ∂p) ∂μ.val ≤
        ∫ n, (b + γ / 2 * Q) + γ / 2 * ∫ a, (D.mean n a - g a) ^ 2 ∂p ∂μ.val := by
      refine integral_mono ((integrable_const V).sub K1) hK (fun n => ?_)
      have := hB' n
      show V - (∫ a, D.mean n a ∂p) ≤
        (b + γ / 2 * Q) + γ / 2 * ∫ a, (D.mean n a - g a) ^ 2 ∂p
      linarith
    rw [integral_sub (integrable_const _) K1, int_affine μ.val _ _ _ K2] at h
    simp only [integral_const, probReal_univ, one_smul] at h
    apply EReal.coe_le_coe_iff.2
    change V - W ≤ b + γ / 2 * Q + γ / 2 * Q at h
    linarith
