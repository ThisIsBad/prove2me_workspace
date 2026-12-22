import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_FixedPoint
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_UHC

set_option linter.all false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace MFGLib

section Help

variable {α : Type*} {m : MeasurableSpace α}

theorem imul {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

theorem iadd {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

theorem isub {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

theorem asub {μ : Measure α} {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (fun x => f x - g x) μ := hf.sub hg

theorem msle {f : α → ℝ≥0} (hf : Measurable f) (c : ℝ≥0) : MeasurableSet {a | f a ≤ c} :=
  measurableSet_le hf measurable_const

theorem clip_sm {f : α → ℝ} (hf : StronglyMeasurable f) (c : ℝ) :
    StronglyMeasurable (fun x => max (-c) (min (f x) c)) :=
  stronglyMeasurable_const.sup (hf.inf stronglyMeasurable_const)

theorem mpi {ι : Type*} {f : α → ι → ℝ} (h : ∀ j, Measurable (fun x => f x j)) : Measurable f :=
  measurable_pi_iff.2 h

theorem mpair {β γ : Type*} {mb : MeasurableSpace β} {mc : MeasurableSpace γ} {f : α → β}
    {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable[m, mb.prod mc] (fun x => (f x, g x)) := hf.prodMk hg

theorem ind_meas {S : Set α} (hS : MeasurableSet S) : Measurable (S.indicator (1 : α → ℝ≥0∞)) :=
  measurable_one.indicator hS

end Help


open WeakMFG.Existence

section Indep
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem indep_sup_assoc {m1 m2 m3 : MeasurableSpace Ω} [IsProbabilityMeasure P] (h1 : m1 ≤ mΩ)
    (h2 : m2 ≤ mΩ) (h3 : m3 ≤ mΩ) (h12 : Indep m1 m2 P) (h123 : Indep (m1 ⊔ m2) m3 P) :
    Indep m1 (m2 ⊔ m3) P := by
  have hgen : m2 ⊔ m3 = MeasurableSpace.generateFrom
      {s | ∃ a, MeasurableSet[m2] a ∧ ∃ b, MeasurableSet[m3] b ∧ s = a ∩ b} := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨s, hs, Set.univ, @MeasurableSet.univ _ m3, by simp⟩
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, @MeasurableSet.univ _ m2, s, hs, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, ha, b, hb, rfl⟩
      exact @MeasurableSet.inter _ (m2 ⊔ m3) _ _ ((le_sup_left : m2 ≤ m2 ⊔ m3) _ ha)
        ((le_sup_right : m3 ≤ m2 ⊔ m3) _ hb)
  refine IndepSets.indep h1 (sup_le h2 h3) (p1 := {s | MeasurableSet[m1] s})
    (p2 := {s | ∃ a, MeasurableSet[m2] a ∧ ∃ b, MeasurableSet[m3] b ∧ s = a ∩ b})
    (@MeasurableSpace.isPiSystem_measurableSet Ω m1) ?_
    (@MeasurableSpace.generateFrom_measurableSet Ω m1).symm hgen ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ _
    exact ⟨a ∩ a', @MeasurableSet.inter _ m2 _ _ ha ha', b ∩ b', @MeasurableSet.inter _ m3 _ _ hb hb',
      by ext; simp; tauto⟩
  · rw [IndepSets_iff]
    rintro t _ ht ⟨a, ha, b, hb, rfl⟩
    rw [Indep_iff] at h12 h123
    have ht' : MeasurableSet[m1 ⊔ m2] t := (le_sup_left : m1 ≤ m1 ⊔ m2) _ ht
    have ha' : MeasurableSet[m1 ⊔ m2] a := (le_sup_right : m2 ≤ m1 ⊔ m2) _ ha
    rw [← Set.inter_assoc, h123 _ _ (@MeasurableSet.inter _ (m1 ⊔ m2) _ _ ht' ha') hb,
      h123 _ _ ha' hb, h12 _ _ ht ha, mul_assoc]

theorem nullSigma_zero_one [IsProbabilityMeasure P] (s : Set Ω) (hs : MeasurableSet[nullSigma P] s) :
    P s = 0 ∨ P sᶜ = 0 := by
  induction s, hs using MeasurableSpace.generateFrom_induction with
  | hC t ht _ => exact Or.inl ht.2
  | empty => simp
  | compl t ht h => rw [compl_compl]; exact h.symm
  | iUnion s hs h =>
    by_cases hall : ∀ n, P (s n) = 0
    · exact Or.inl (measure_iUnion_null hall)
    · push Not at hall
      obtain ⟨n, hn⟩ := hall
      right
      refine measure_mono_null (Set.compl_subset_compl.2 (Set.subset_iUnion s n)) ?_
      exact (h n).resolve_left hn

theorem nullSigma_le : nullSigma P ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1

theorem null_inter [IsProbabilityMeasure P] (t s : Set Ω) (hs : MeasurableSet[nullSigma P] s) :
    P (t ∩ s) = P t * P s := by
  rcases nullSigma_zero_one s hs with h | h
  · rw [h, mul_zero]
    exact measure_mono_null Set.inter_subset_right h
  · have hs1 : P s = 1 := by
      have := prob_compl_eq_zero_iff (μ := P) (nullSigma_le s hs)
      exact this.1 h
    rw [hs1, mul_one]
    refine measure_congr ?_
    have : ∀ᵐ ω ∂P, ω ∈ s := by rw [ae_iff]; exact h
    filter_upwards [this] with ω hω
    exact propext ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩

theorem indep_nullSigma [IsProbabilityMeasure P] (m1 : MeasurableSpace Ω) :
    @Indep Ω m1 (@nullSigma Ω mΩ P) mΩ P := by
  rw [Indep_iff]
  intro t s _ hs
  exact @null_inter Ω mΩ P _ t s hs

theorem W_incr_indep {d : ℕ} {W : ℝ≥0 → Ω → Fin d → ℝ} [IsProbabilityMeasure P]
    (hW : Peng1990.SMP.IsStdBrownian P W) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω j => W t ω j - W s ω j) (fun ω (j : Fin d) (r : Set.Iic s) => W r ω j) P := by
  have hm : ∀ r j, Measurable (fun ω => W r ω j) := fun r j => (measurable_pi_iff.1 (hW.meas r)) j
  set V : Fin d → Ω → ℝ := fun j ω => W t ω j - W s ω j with hV
  set U : Fin d → Ω → (Set.Iic s → ℝ) := fun j ω r => W r ω j with hU
  have hVm : ∀ j, Measurable (V j) := fun j => (hm t j).sub (hm s j)
  have hUm : ∀ j, Measurable (U j) := fun j => measurable_pi_iff.2 fun r => hm r j
  have hUV : ∀ j, IndepFun (V j) (U j) P := by
    intro j
    have h := (hW.brownian j).toIsPreBrownianReal.indepFun_shift s
    have h2 := h.comp (φ := fun p : ℝ≥0 → ℝ => p (t - s)) (ψ := id)
      (show Measurable (fun p : ℝ≥0 → ℝ => p (t - s)) from measurable_pi_apply (t - s))
      measurable_id
    have h3 : (fun p : ℝ≥0 → ℝ => p (t - s)) ∘ (fun ω r => W (s + r) ω j - W s ω j) = V j := by
      funext ω
      simp [hV, add_tsub_cancel_of_le hst]
    rw [h3] at h2
    exact h2
  have hjoint : iIndepFun (fun j ω => (V j ω, U j ω)) P :=
    hW.indep.comp (fun j (p : ℝ≥0 → ℝ) => (p t - p s, fun r : Set.Iic s => p r)) (fun j => by
      fun_prop)
  have hVm' : Measurable (fun ω j => V j ω) := measurable_pi_iff.2 hVm
  have hUm' : Measurable (fun ω j => U j ω) := measurable_pi_iff.2 hUm
  refine IndepSets.indep hVm'.comap_le hUm'.comap_le (IsPiSystem.comap (isPiSystem_pi (α := fun _ : Fin d => ℝ)) (fun ω j => V j ω))
    (IsPiSystem.comap (isPiSystem_pi (α := fun _ : Fin d => (Set.Iic s → ℝ))) (fun ω j => U j ω))
    ?_ ?_ ?_
  · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]; rfl
  · rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]; rfl
  · rw [IndepSets_iff]
    rintro _ _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    have hA' : ∀ j, MeasurableSet (A j) := fun j => hA j (Set.mem_univ j)
    have hB' : ∀ j, MeasurableSet (B j) := fun j => hB j (Set.mem_univ j)
    have e1 : ((fun ω j => V j ω) ⁻¹' Set.pi Set.univ A) ∩ ((fun ω j => U j ω) ⁻¹' Set.pi Set.univ B)
        = ⋂ j ∈ (Finset.univ : Finset (Fin d)), (fun ω => (V j ω, U j ω)) ⁻¹' (A j ×ˢ B j) := by
      ext ω; simp [Set.mem_pi, forall_and]
    have e2 : ((fun ω j => V j ω) ⁻¹' Set.pi Set.univ A)
        = ⋂ j ∈ (Finset.univ : Finset (Fin d)), (fun ω => (V j ω, U j ω)) ⁻¹' (A j ×ˢ Set.univ) := by
      ext ω; simp [Set.mem_pi]
    have e3 : ((fun ω j => U j ω) ⁻¹' Set.pi Set.univ B)
        = ⋂ j ∈ (Finset.univ : Finset (Fin d)), (fun ω => (V j ω, U j ω)) ⁻¹' (Set.univ ×ˢ B j) := by
      ext ω; simp [Set.mem_pi]
    rw [e1, e2, e3, hjoint.measure_inter_preimage_eq_mul Finset.univ (fun j _ => (hA' j).prod (hB' j)),
      hjoint.measure_inter_preimage_eq_mul Finset.univ (fun j _ => (hA' j).prod MeasurableSet.univ),
      hjoint.measure_inter_preimage_eq_mul Finset.univ (fun j _ => MeasurableSet.univ.prod (hB' j)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := (hUV j).measure_inter_preimage_eq_mul _ _ (hA' j) (hB' j)
    have f1 : (fun ω => (V j ω, U j ω)) ⁻¹' (A j ×ˢ B j) = V j ⁻¹' A j ∩ U j ⁻¹' B j := rfl
    have f2 : (fun ω => (V j ω, U j ω)) ⁻¹' (A j ×ˢ Set.univ) = V j ⁻¹' A j := by ext; simp
    have f3 : (fun ω => (V j ω, U j ω)) ⁻¹' (Set.univ ×ˢ B j) = U j ⁻¹' B j := by ext; simp
    rw [f1, f2, f3, h]

theorem incr_law {d : ℕ} {W : ℝ≥0 → Ω → Fin d → ℝ} [IsProbabilityMeasure P]
    (hW : Peng1990.SMP.IsStdBrownian P W) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω j => W t ω j - W s ω j) = Measure.pi (fun _ : Fin d => gaussianReal 0 (t - s)) := by
  have hm : ∀ r j, Measurable (fun ω => W r ω j) := fun r j => (measurable_pi_iff.1 (hW.meas r)) j
  have hind : iIndepFun (fun j ω => W t ω j - W s ω j) P :=
    hW.indep.comp (fun j (p : ℝ≥0 → ℝ) => p t - p s) (fun j => by fun_prop)
  refine ((iIndepFun_iff_map_fun_eq_pi_map (f := fun j ω => W t ω j - W s ω j)
    (fun j => ((hm t j).sub (hm s j)).aemeasurable)).1 hind).trans ?_
  congr 1
  funext j
  have h := ((hW.brownian j).toIsPreBrownianReal.shift s).hasLaw_eval (t - s)
  have h2 := h.map_eq
  simpa only [add_tsub_cancel_of_le hst] using h2

end Indep

section Filt
variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]

instance instProbB (B : Base d T Ω) : IsProbabilityMeasure B.P := B.isProb

/-- The increment process. -/
def dW (B : Base d T Ω) (s t : ℝ≥0) (ω : Ω) : Fin d → ℝ := fun j => B.W t ω j - B.W s ω j

theorem meas_Wj (B : Base d T Ω) (r : ℝ≥0) (j : Fin d) : Measurable (fun ω => B.W r ω j) :=
  (measurable_pi_iff.1 (B.hW.meas r)) j

theorem meas_dW (B : Base d T Ω) (s t : ℝ≥0) : Measurable (dW B s t) :=
  measurable_pi_iff.2 fun j => (meas_Wj B t j).sub (meas_Wj B s j)

theorem dW_indep_filt (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (dW B s t) inferInstance) (B.filt s) B.P := by
  set U : Ω → Fin d → Set.Iic s → ℝ := fun ω j r => B.W r ω j with hU
  have hUm : Measurable U := measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun r => meas_Wj B r j
  have hV := meas_dW B s t
  have h1 : Indep (MeasurableSpace.comap (dW B s t) inferInstance)
      (MeasurableSpace.comap U inferInstance) B.P := W_incr_indep B.hW hst
  have hall : Measurable (fun ω (t : ℝ≥0) => B.W t ω) := measurable_pi_iff.2 fun t => B.hW.meas t
  have h2 : Indep (MeasurableSpace.comap (dW B s t) inferInstance ⊔
      MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap B.ξ inferInstance) B.P := by
    refine indep_of_indep_of_le_left (B.indep.symm :
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) => B.W t ω) inferInstance)
        (MeasurableSpace.comap B.ξ inferInstance) B.P) (sup_le ?_ ?_)
    · have : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) => B.W t ω) inferInstance]
          (dW B s t) := by
        have hg : Measurable (fun (p : ℝ≥0 → Fin d → ℝ) (j : Fin d) => p t j - p s j) := by
          fun_prop
        exact hg.comp (comap_measurable _)
      exact this.comap_le
    · have : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) => B.W t ω) inferInstance] U := by
        have hg : Measurable (fun (p : ℝ≥0 → Fin d → ℝ) (j : Fin d) (r : Set.Iic s) => p r j) := by
          fun_prop
        exact hg.comp (comap_measurable _)
      exact this.comap_le
  have h3 := indep_sup_assoc hV.comap_le hUm.comap_le B.meas_ξ.comap_le h1 h2
  have h4 := indep_sup_assoc hV.comap_le (sup_le hUm.comap_le B.meas_ξ.comap_le) nullSigma_le h3
    (indep_nullSigma (P := B.P) _)
  refine indep_of_indep_of_le_right h4 ?_
  refine sup_le (sup_le ?_ ?_) le_sup_right
  · exact le_sup_of_le_left le_sup_right
  · refine le_sup_of_le_left (le_sup_of_le_left ?_)
    refine iSup₂_le fun r hr => ?_
    have : Measurable[MeasurableSpace.comap U inferInstance] (B.W r) := by
      have hg : Measurable (fun (p : Fin d → Set.Iic s → ℝ) (j : Fin d) => p j ⟨r, hr⟩) := by
        fun_prop
      exact hg.comp (comap_measurable U)
    exact this.comap_le

theorem indepFun_dW (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) {β : Type*} [MeasurableSpace β]
    {X : Ω → β} (hX : Measurable[B.filt s] X) : IndepFun X (dW B s t) B.P :=
  (indep_of_indep_of_le_right (dW_indep_filt B hst) hX.comap_le).symm

theorem gauss_exp (δ : ℝ≥0) (a : Fin d → ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (∑ j, a j * w j - 1 / 2 * (∑ j, a j ^ 2) * δ))
      ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 δ)) = 1 := by
  have h1 : ∀ w : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (∑ j, a j * w j - 1 / 2 * (∑ j, a j ^ 2) * δ)) =
      ∏ j, ENNReal.ofReal (Real.exp (a j * w j - 1 / 2 * a j ^ 2 * δ)) := by
    intro w
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  simp_rw [h1]
  have hi : iIndepFun (fun (j : Fin d) (w : Fin d → ℝ) =>
      ENNReal.ofReal (Real.exp (a j * w j - 1 / 2 * a j ^ 2 * δ)))
      (Measure.pi (fun _ : Fin d => gaussianReal 0 δ)) :=
    iIndepFun_pi (X := fun (j : Fin d) (x : ℝ) =>
      ENNReal.ofReal (Real.exp (a j * x - 1 / 2 * a j ^ 2 * δ))) (fun j => by fun_prop)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi (fun j => by fun_prop)]
  refine Finset.prod_eq_one fun j _ => ?_
  have h2 := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 δ) j).lintegral_comp
    (f := fun x => ENNReal.ofReal (Real.exp (a j * x - 1 / 2 * a j ^ 2 * δ))) (by fun_prop)
  refine h2.trans ?_
  have hint : Integrable (fun x => Real.exp (a j * x - 1 / 2 * a j ^ 2 * δ)) (gaussianReal 0 δ) := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (a j)).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have h3 : ∫ x, Real.exp (a j * x - 1 / 2 * a j ^ 2 * δ) ∂(gaussianReal 0 δ) = 1 := by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    rw [integral_mul_const]
    have h4 : ∫ x, Real.exp (a j * x) ∂(gaussianReal 0 δ) = Real.exp (0 * a j + δ * a j ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := δ)) (a j)
      simpa [mgf] using this
    rw [h4, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]; ring
  rw [h3, ENNReal.ofReal_one]

/-- One step of the exponential martingale. -/
theorem exp_step (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (M : Ω → ℝ≥0∞)
    (hM : Measurable[B.filt s] M) (a : Ω → Fin d → ℝ) (ha : Measurable[B.filt s] a) :
    ∫⁻ ω, M ω * ENNReal.ofReal (Real.exp (∑ j, a ω j * dW B s t ω j
        - 1 / 2 * (∑ j, a ω j ^ 2) * ((t - s : ℝ≥0) : ℝ))) ∂B.P = ∫⁻ ω, M ω ∂B.P := by
  set F : (ℝ≥0∞ × (Fin d → ℝ)) × (Fin d → ℝ) → ℝ≥0∞ := fun p =>
    p.1.1 * ENNReal.ofReal (Real.exp (∑ j, p.1.2 j * p.2 j
        - 1 / 2 * (∑ j, p.1.2 j ^ 2) * ((t - s : ℝ≥0) : ℝ))) with hF
  have hFm : Measurable F := by fun_prop
  have hXs : Measurable[B.filt s] (fun ω => (M ω, a ω)) := hM.prodMk ha
  have hX : Measurable (fun ω => (M ω, a ω)) := hXs.mono (B.filt.le s) le_rfl
  have hY := meas_dW B s t
  have hind := indepFun_dW B hst hXs
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind
  have hlaw : B.P.map (dW B s t) = Measure.pi (fun _ : Fin d => gaussianReal 0 (t - s)) :=
    incr_law B.hW hst
  calc ∫⁻ ω, F ((M ω, a ω), dW B s t ω) ∂B.P
      = ∫⁻ p, F p ∂(B.P.map (fun ω => ((M ω, a ω), dW B s t ω))) :=
        (lintegral_map hFm (hX.prodMk hY)).symm
    _ = ∫⁻ x, ∫⁻ w, F (x, w) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 (t - s)))
          ∂(B.P.map (fun ω => (M ω, a ω))) := by
        rw [hmap, hlaw, lintegral_prod _ hFm.aemeasurable]
    _ = ∫⁻ x, x.1 ∂(B.P.map (fun ω => (M ω, a ω))) := by
        refine lintegral_congr fun x => ?_
        simp only [hF]
        rw [lintegral_const_mul _ (by fun_prop), gauss_exp, mul_one]
    _ = ∫⁻ ω, M ω ∂B.P := lintegral_map measurable_fst hX

theorem integral_dW (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) :
    ∫ ω, dW B s t ω j ∂B.P = 0 := by
  have h1 := (B.hW.brownian j).toIsPreBrownianReal
  have := integral_sub (h1.integrable_eval t) (h1.integrable_eval s)
  have h2 := h1.integral_eval t
  have h3 := h1.integral_eval s
  simp only [dW]
  rw [this]
  simp only [h2, h3, sub_zero]

theorem memLp_dW (B : Base d T Ω) (s t : ℝ≥0) (j : Fin d) :
    MemLp (fun ω => dW B s t ω j) 2 B.P := by
  have h1 := (B.hW.brownian j).toIsPreBrownianReal.isGaussianProcess
  exact (h1.hasGaussianLaw_eval t).memLp_two.sub (h1.hasGaussianLaw_eval s).memLp_two

theorem integral_dW_mul (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :
    ∫ ω, dW B s t ω i * dW B s t ω j ∂B.P = if i = j then (t : ℝ) - s else 0 := by
  split_ifs with h
  · subst h
    have h1 := ((B.hW.brownian i).toIsPreBrownianReal.shift s).hasLaw_eval (t - s)
    simp only [add_tsub_cancel_of_le hst] at h1
    have hv := h1.variance_eq
    rw [variance_id_gaussianReal, variance_eq_integral h1.aemeasurable] at hv
    have h0 := integral_dW B hst i
    simp only [dW] at h0 ⊢
    rw [h0] at hv
    simp only [sub_zero] at hv
    rw [← NNReal.coe_sub hst, ← hv]
    congr 1; funext ω; ring
  · have hind : iIndepFun (fun j ω => dW B s t ω j) B.P :=
      B.hW.indep.comp (fun j (p : ℝ≥0 → ℝ) => p t - p s) (fun j => by fun_prop)
    have hij := hind.indepFun h
    rw [hij.integral_fun_mul_eq_mul_integral (memLp_dW B s t i).1 (memLp_dW B s t j).1]
    simp [integral_dW B hst]

theorem integral_mul_dW (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {X : Ω → ℝ}
    (hX : StronglyMeasurable[B.filt s] X) : ∫ ω, X ω * dW B s t ω j ∂B.P = 0 := by
  have hind : IndepFun X (fun ω => dW B s t ω j) B.P :=
    (indepFun_dW B hst hX.measurable).comp measurable_id (measurable_pi_apply j)
  rw [hind.integral_fun_mul_eq_mul_integral (hX.mono (B.filt.le s)).aestronglyMeasurable
    (memLp_dW B s t j).1, integral_dW B hst, mul_zero]

theorem integral_mul_dW_dW (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) {X : Ω → ℝ}
    (hX : StronglyMeasurable[B.filt s] X) :
    ∫ ω, X ω * (dW B s t ω i * dW B s t ω j) ∂B.P =
      (∫ ω, X ω ∂B.P) * if i = j then (t : ℝ) - s else 0 := by
  have hind : IndepFun X (fun ω => dW B s t ω i * dW B s t ω j) B.P :=
    (indepFun_dW B hst hX.measurable).comp measurable_id
      ((measurable_pi_apply i).mul (measurable_pi_apply j))
  rw [hind.integral_fun_mul_eq_mul_integral (hX.mono (B.filt.le s)).aestronglyMeasurable
    ((memLp_dW B s t i).1.mul (memLp_dW B s t j).1), integral_dW_mul B hst]

theorem memLp_mul_dW (B : Base d T Ω) {s t : ℝ≥0} (hst : s ≤ t) (j : Fin d) {X : Ω → ℝ}
    (hX : StronglyMeasurable[B.filt s] X) (hX2 : MemLp X 2 B.P) :
    MemLp (fun ω => X ω * dW B s t ω j) 2 B.P := by
  have hind : IndepFun (fun ω => X ω ^ 2) (fun ω => dW B s t ω j ^ 2) B.P :=
    (indepFun_dW B hst hX.measurable).comp (measurable_id.pow_const 2)
      ((measurable_pi_apply j).pow_const 2)
  refine (memLp_two_iff_integrable_sq (f := fun ω => X ω * dW B s t ω j)
    (hX2.1.mul (memLp_dW B s t j).1)).2 ?_
  have := hind.integrable_mul hX2.integrable_sq (memLp_dW B s t j).integrable_sq
  refine this.congr (ae_of_all _ fun ω => ?_)
  simp [mul_pow]

end Filt

end MFGLib

namespace MFGLib

open WeakMFG.Existence Peng1990.SMP

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem meas_W_filt (B : Base d T Ω) {r s : ℝ≥0} (hrs : r ≤ s) (j : Fin d) :
    Measurable[B.filt s] (fun ω => B.W r ω j) := by
  have h1 : Measurable[B.filt s] (B.W r) := by
    refine Measurable.mono (comap_measurable (B.W r)) ?_ le_rfl
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    exact le_iSup₂_of_le r hrs le_rfl
  exact (measurable_pi_apply j).comp h1

theorem meas_dW_filt (B : Base d T Ω) {q r s : ℝ≥0} (hq : q ≤ s) (hr : r ≤ s) (j : Fin d) :
    Measurable[B.filt s] (fun ω => dW B q r ω j) :=
  (meas_W_filt B hr j).sub (meas_W_filt B hq j)

/-- The exponential martingale along a partition. -/
theorem exp_iter (B : Base d T Ω) (t : ℕ → ℝ≥0) (ht : Monotone t) (a : ℕ → Ω → Fin d → ℝ)
    (ha : ∀ n, Measurable[B.filt (t n)] (a n)) (M : Ω → ℝ≥0∞) (hM : Measurable[B.filt (t 0)] M)
    (n : ℕ) :
    ∫⁻ ω, M ω * ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n,
      (∑ j, a i ω j * dW B (t i) (t (i + 1)) ω j
        - 1 / 2 * (∑ j, a i ω j ^ 2) * ((t (i + 1) - t i : ℝ≥0) : ℝ)))) ∂B.P = ∫⁻ ω, M ω ∂B.P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have hMn : Measurable[B.filt (t n)] (fun ω => M ω * ENNReal.ofReal (Real.exp
        (∑ i ∈ Finset.range n, (∑ j, a i ω j * dW B (t i) (t (i + 1)) ω j
        - 1 / 2 * (∑ j, a i ω j ^ 2) * ((t (i + 1) - t i : ℝ≥0) : ℝ))))) := by
      refine Measurable.mul (hM.mono (B.filt.mono (ht (Nat.zero_le n))) le_rfl) ?_
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      refine Finset.measurable_sum _ fun i hi => ?_
      have hin : i + 1 ≤ n := Finset.mem_range.1 hi
      have hai : Measurable[B.filt (t n)] (a i) :=
        (ha i).mono (B.filt.mono (ht (Nat.le_of_succ_le hin))) le_rfl
      have haij : ∀ j, Measurable[B.filt (t n)] (fun ω => a i ω j) := fun j =>
        (measurable_pi_apply j).comp hai
      refine Measurable.sub (Finset.measurable_sum _ fun j _ => (haij j).mul
        (meas_dW_filt B (ht (Nat.le_of_succ_le hin)) (ht hin) j)) ?_
      exact ((Finset.measurable_sum _ fun j _ => (haij j).pow_const 2).const_mul _).mul_const _
    rw [← exp_step B (ht (Nat.le_succ n)) _ hMn (a n) (ha n)]
    refine lintegral_congr fun ω => ?_
    rw [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (mul_assoc _ _ _).symm

section Pieces

theorem dW_add (B : Base d T Ω) (a b c : ℝ≥0) (ω : Ω) (j : Fin d) :
    dW B a c ω j = dW B a b ω j + dW B b c ω j := by simp only [dW]; ring

theorem pair0 (B : Base d T Ω) {c b e : ℝ≥0} (hcb : c ≤ b) (hbe : b ≤ e) (i j : Fin d)
    {ξ η : Ω → ℝ} (hξ : StronglyMeasurable[B.filt c] ξ) (hξ2 : MemLp ξ 2 B.P)
    (hη : StronglyMeasurable[B.filt c] η) (hη2 : MemLp η 2 B.P) :
    ∫ ω, (ξ ω * dW B c b ω i) * (η ω * dW B c e ω j) ∂B.P =
      (∫ ω, ξ ω * η ω ∂B.P) * if i = j then (b : ℝ) - c else 0 := by
  have h1 : ∀ ω, (ξ ω * dW B c b ω i) * (η ω * dW B c e ω j) =
      (ξ ω * dW B c b ω i) * (η ω * dW B c b ω j) +
      (ξ ω * dW B c b ω i) * (η ω * dW B b e ω j) := by
    intro ω; rw [dW_add B c b e ω j]; ring
  have hη' : StronglyMeasurable[B.filt b] η := hη.mono (B.filt.mono hcb)
  have m1 := memLp_mul_dW B hcb i hξ hξ2
  have m2 := memLp_mul_dW B hcb j hη hη2
  have m3 := memLp_mul_dW B hbe j hη' hη2
  simp_rw [h1]
  rw [integral_add ((MFGLib.imul m1 m2)) ((MFGLib.imul m1 m3))]
  have e1 : ∫ ω, (ξ ω * dW B c b ω i) * (η ω * dW B c b ω j) ∂B.P =
      (∫ ω, ξ ω * η ω ∂B.P) * if i = j then (b : ℝ) - c else 0 := by
    refine Eq.trans ?_ (integral_mul_dW_dW B hcb i j (hξ.mul hη))
    refine integral_congr_ae (ae_of_all _ fun ω => ?_); show _ = (ξ ω * η ω) * _; ring
  have e2 : ∫ ω, (ξ ω * dW B c b ω i) * (η ω * dW B b e ω j) ∂B.P = 0 := by
    have hX : StronglyMeasurable[B.filt b] (fun ω => ξ ω * dW B c b ω i * η ω) :=
      ((hξ.mono (B.filt.mono hcb)).mul
        (meas_dW_filt B hcb le_rfl i).stronglyMeasurable).mul hη'
    rw [← integral_mul_dW B hbe j hX]
    congr 1; funext ω; ring
  rw [e1, e2, add_zero]

theorem pair_aux (B : Base d T Ω) {a b c e : ℝ≥0} (hab : a ≤ b) (hce : c ≤ e) (hac : a ≤ c)
    (i j : Fin d) {ξ η : Ω → ℝ} (hξ : StronglyMeasurable[B.filt a] ξ) (hξ2 : MemLp ξ 2 B.P)
    (hη : StronglyMeasurable[B.filt c] η) (hη2 : MemLp η 2 B.P) :
    ∫ ω, (ξ ω * dW B a b ω i) * (η ω * dW B c e ω j) ∂B.P =
      (∫ ω, ξ ω * η ω ∂B.P) *
        if i = j then max 0 (min (b : ℝ) e - max (a : ℝ) c) else 0 := by
  have hac' : (a : ℝ) ≤ c := hac
  have hce' : (c : ℝ) ≤ e := hce
  rcases le_total b c with hbc | hcb
  · have hbc' : (b : ℝ) ≤ c := hbc
    have hX : StronglyMeasurable[B.filt c] (fun ω => ξ ω * dW B a b ω i * η ω) :=
      ((hξ.mono (B.filt.mono hac)).mul (meas_dW_filt B hac hbc i).stronglyMeasurable).mul hη
    have h0 := integral_mul_dW B hce j hX
    have : max 0 (min (b : ℝ) e - max (a : ℝ) c) = 0 := by
      apply max_eq_left
      have := min_le_left (b : ℝ) e
      have := le_max_right (a : ℝ) c
      linarith
    rw [this]
    simp only [ite_self, mul_zero]
    rw [← h0]
    congr 1; funext ω; ring
  · have hcb' : (c : ℝ) ≤ b := hcb
    have hmax : max (a : ℝ) c = c := max_eq_right hac'
    have hξ' : StronglyMeasurable[B.filt c] ξ := hξ.mono (B.filt.mono hac)
    have h1 : ∀ ω, (ξ ω * dW B a b ω i) * (η ω * dW B c e ω j) =
        (ξ ω * dW B a c ω i) * (η ω * dW B c e ω j) +
        (ξ ω * dW B c b ω i) * (η ω * dW B c e ω j) := by
      intro ω; rw [dW_add B a c b ω i]; ring
    have m1 := memLp_mul_dW B hac i hξ hξ2
    have m2 := memLp_mul_dW B hce j hη hη2
    have m3 := memLp_mul_dW B hcb i hξ' hξ2
    simp_rw [h1]
    rw [integral_add ((MFGLib.imul m1 m2)) ((MFGLib.imul m3 m2))]
    have e1 : ∫ ω, (ξ ω * dW B a c ω i) * (η ω * dW B c e ω j) ∂B.P = 0 := by
      have hX : StronglyMeasurable[B.filt c] (fun ω => ξ ω * dW B a c ω i * η ω) :=
        (hξ'.mul (meas_dW_filt B hac le_rfl i).stronglyMeasurable).mul hη
      rw [← integral_mul_dW B hce j hX]
      congr 1; funext ω; ring
    rw [e1, zero_add]
    rcases le_total b e with hbe | heb
    · have hbe' : (b : ℝ) ≤ e := hbe
      rw [pair0 B hcb hbe i j hξ' hξ2 hη hη2, hmax, min_eq_left hbe', max_eq_right (by linarith)]
    · have heb' : (e : ℝ) ≤ b := heb
      have h2 := pair0 B hce heb j i hη hη2 hξ' hξ2
      rw [hmax, min_eq_right heb', max_eq_right (by linarith)]
      have e3 : ∫ ω, (ξ ω * dW B c b ω i) * (η ω * dW B c e ω j) ∂B.P =
          ∫ ω, (η ω * dW B c e ω j) * (ξ ω * dW B c b ω i) ∂B.P := by
        congr 1; funext ω; ring
      rw [e3, h2]
      have e4 : ∫ ω, η ω * ξ ω ∂B.P = ∫ ω, ξ ω * η ω ∂B.P := by
        congr 1; funext ω; ring
      rw [e4]
      congr 1
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (Ne.symm hij)]

theorem pair_int (B : Base d T Ω) {a b c e : ℝ≥0} (hab : a ≤ b) (hce : c ≤ e)
    (i j : Fin d) {ξ η : Ω → ℝ} (hξ : StronglyMeasurable[B.filt a] ξ) (hξ2 : MemLp ξ 2 B.P)
    (hη : StronglyMeasurable[B.filt c] η) (hη2 : MemLp η 2 B.P) :
    ∫ ω, (ξ ω * dW B a b ω i) * (η ω * dW B c e ω j) ∂B.P =
      (∫ ω, ξ ω * η ω ∂B.P) *
        if i = j then max 0 (min (b : ℝ) e - max (a : ℝ) c) else 0 := by
  rcases le_total a c with hac | hca
  · exact pair_aux B hab hce hac i j hξ hξ2 hη hη2
  · have h2 := pair_aux B hce hab hca j i hη hη2 hξ hξ2
    have e3 : ∫ ω, (ξ ω * dW B a b ω i) * (η ω * dW B c e ω j) ∂B.P =
        ∫ ω, (η ω * dW B c e ω j) * (ξ ω * dW B a b ω i) ∂B.P := by
      congr 1; funext ω; ring
    have e4 : ∫ ω, η ω * ξ ω ∂B.P = ∫ ω, ξ ω * η ω ∂B.P := by
      congr 1; funext ω; ring
    rw [e3, h2, e4, min_comm (e : ℝ), max_comm (c : ℝ)]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (Ne.symm hij)]

theorem ofReal_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem ind_sq_int {ι : Type*} [Fintype ι] (a b : ι → ℝ) (c : ι → ℝ) :
    MemLp (fun s : ℝ => ∑ i, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) s) 2 volume ∧
    ∫ s : ℝ, (∑ i, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) s) ^ 2 =
      ∑ i, ∑ i', c i * c i' * max 0 (min (b i) (b i') - max (a i) (a i')) := by
  refine ⟨memLp_finsetSum _ fun i _ => memLp_indicator_const 2 measurableSet_Ioc _
    (Or.inr (by simp)), ?_⟩
  have h2 : ∀ s : ℝ, (∑ i, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) s) ^ 2 =
      ∑ i, ∑ i', (Set.Ioc (a i) (b i) ∩ Set.Ioc (a i') (b i')).indicator
        (fun _ => c i * c i') s := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  simp_rw [h2]
  have hi : ∀ i i', Integrable (fun s : ℝ =>
      (Set.Ioc (a i) (b i) ∩ Set.Ioc (a i') (b i')).indicator (fun _ => c i * c i') s)
      volume := by
    intro i i'
    refine (integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).2 ?_
    refine integrableOn_const ?_
    exact ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hi i i']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun i' _ => hi i i']
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
    Real.volume_real_Ioc, smul_eq_mul, mul_comm, max_comm]

theorem pieces_iso (B : Base d T Ω) {ι : Type*} [Fintype ι] (j : ι → Fin d) (a b : ι → ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (ξ : ι → Ω → ℝ) (hξ : ∀ i, StronglyMeasurable[B.filt (a i)] (ξ i))
    (hξ2 : ∀ i, MemLp (ξ i) 2 B.P) :
    ∫⁻ ω, ‖∑ i, ξ i ω * dW B (a i) (b i) ω (j i)‖ₑ ^ 2 ∂B.P =
      ∑ k, ∫⁻ ω, ∫⁻ s : ℝ, ‖∑ i, if j i = k ∧ ((a i : ℝ) < s ∧ s ≤ b i) then ξ i ω else 0‖ₑ ^ 2
        ∂volume ∂B.P := by
  classical
  set ov : ι → ι → ℝ := fun i i' => if j i = j i' then
    max 0 (min (b i : ℝ) (b i') - max (a i : ℝ) (a i')) else 0 with hov
  have hm : ∀ i, MemLp (fun ω => ξ i ω * dW B (a i) (b i) ω (j i)) 2 B.P := fun i =>
    memLp_mul_dW B (hab i) (j i) (hξ i) (hξ2 i)
  have hint : ∀ i i', Integrable (fun ω => ξ i ω * ξ i' ω) B.P := fun i i' =>
    (MFGLib.imul (hξ2 i) (hξ2 i'))
  have hL : ∫ ω, (∑ i, ξ i ω * dW B (a i) (b i) ω (j i)) ^ 2 ∂B.P =
      ∫ ω, ∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i' ∂B.P := by
    have h1 : ∀ ω, (∑ i, ξ i ω * dW B (a i) (b i) ω (j i)) ^ 2 =
        ∑ i, ∑ i', (ξ i ω * dW B (a i) (b i) ω (j i)) * (ξ i' ω * dW B (a i') (b i') ω (j i')) := by
      intro ω; rw [sq, Finset.sum_mul_sum]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
        (MFGLib.imul (hm i) (hm i')),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ =>
        (hint i i').mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => (MFGLib.imul (hm i) (hm i')),
      integral_finsetSum _ fun i' _ => (hint i i').mul_const _]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [pair_int B (hab i) (hab i') _ _ (hξ i) (hξ2 i) (hξ i') (hξ2 i'), integral_mul_const]
  have hG : ∀ ω k (s : ℝ), (∑ i, if j i = k ∧ ((a i : ℝ) < s ∧ s ≤ b i) then ξ i ω else 0) =
      ∑ i, (Set.Ioc (a i : ℝ) (b i)).indicator (fun _ => if j i = k then ξ i ω else 0) s := by
    intro ω k s
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_apply]
    by_cases h1 : j i = k <;> by_cases h2 : (a i : ℝ) < s ∧ s ≤ b i <;>
      simp [h1, h2, Set.mem_Ioc]
  have hQ : ∀ ω, ∑ k, ∫ s : ℝ, (∑ i, (Set.Ioc (a i : ℝ) (b i)).indicator
        (fun _ => if j i = k then ξ i ω else 0) s) ^ 2 = ∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i' := by
    intro ω
    simp_rw [(ind_sq_int _ _ _).2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single (j i)]
    · simp only [hov, if_true]
      by_cases h : j i = j i'
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    · intro k _ hk; rw [if_neg (Ne.symm hk)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ ω, ∑ k, ∫⁻ s : ℝ, ‖∑ i, if j i = k ∧ ((a i : ℝ) < s ∧ s ≤ b i) then ξ i ω else 0‖ₑ ^ 2
      = ENNReal.ofReal (∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i') := by
    intro ω
    simp_rw [hG]
    rw [← hQ ω, ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun k _ => ofReal_integral_sq (ind_sq_int _ _ _).1
  have hmeas : ∀ k, Measurable (fun p : Ω × ℝ =>
      ‖∑ i, if j i = k ∧ ((a i : ℝ) < p.2 ∧ p.2 ≤ b i) then ξ i p.1 else 0‖ₑ ^ 2) := by
    intro k
    refine Measurable.pow_const (Measurable.enorm (Finset.measurable_sum _ fun i _ => ?_)) _
    refine Measurable.ite ?_ (((hξ i).mono (B.filt.le _)).measurable.comp measurable_fst)
      measurable_const
    refine (MeasurableSet.const _).inter ?_
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hge : ∀ ω, 0 ≤ ∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i' := fun ω => by
    rw [← hQ ω]
    exact Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
  calc ∫⁻ ω, ‖∑ i, ξ i ω * dW B (a i) (b i) ω (j i)‖ₑ ^ 2 ∂B.P
      = ENNReal.ofReal (∫ ω, (∑ i, ξ i ω * dW B (a i) (b i) ω (j i)) ^ 2 ∂B.P) :=
        ofReal_integral_sq (memLp_finsetSum _ fun i _ => hm i)
    _ = ENNReal.ofReal (∫ ω, ∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i' ∂B.P) := by rw [hL]
    _ = ∫⁻ ω, ENNReal.ofReal (∑ i, ∑ i', ξ i ω * ξ i' ω * ov i i') ∂B.P :=
        ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun i' _ => (hint i i').mul_const _) (ae_of_all _ hge)
    _ = ∫⁻ ω, ∑ k, ∫⁻ s : ℝ,
          ‖∑ i, if j i = k ∧ ((a i : ℝ) < s ∧ s ≤ b i) then ξ i ω else 0‖ₑ ^ 2 ∂volume ∂B.P :=
        lintegral_congr fun ω => (hR ω).symm
    _ = _ := lintegral_finsetSum _ fun k _ => (hmeas k).lintegral_prod_right'

end Pieces

end MFGLib

namespace MFGLib

open WeakMFG.Existence Peng1990.SMP

section L2lim
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lsq_eq (f : α → ℝ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num)
  have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2] at h
  simp only [ENNReal.rpow_natCast] at h
  exact h.symm

theorem sq_tendsto_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞} :
    Tendsto (fun i => f i ^ 2) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    have h2 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h
    have h3 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    rw [h3] at h2
    refine h2.congr fun i => ?_
    simp only [Function.comp]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · intro h
    have := ENNReal.Tendsto.pow (n := 2) h
    simpa using this

theorem lsq_lim_eLp {f : ℕ → α → ℝ} {g : α → ℝ} :
    Tendsto (fun m => ∫⁻ x, ‖f m x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) ↔
      Tendsto (fun m => eLpNorm (fun x => f m x - g x) 2 μ) atTop (𝓝 0) := by
  simp_rw [lsq_eq]
  exact sq_tendsto_zero

theorem lsq_lim {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ m, AEStronglyMeasurable (f m) μ)
    (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun m => ∫⁻ x, ‖f m x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ x, ‖f m x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ)) := by
  rw [lsq_lim_eLp] at h
  simp_rw [lsq_eq]
  refine ENNReal.Tendsto.pow ?_
  have hlow : Tendsto (fun m => eLpNorm g 2 μ - eLpNorm (fun x => f m x - g x) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ - 0)) := ENNReal.Tendsto.sub tendsto_const_nhds h (Or.inr (by simp))
  have hup : Tendsto (fun m => eLpNorm g 2 μ + eLpNorm (fun x => f m x - g x) 2 μ) atTop
      (𝓝 (eLpNorm g 2 μ + 0)) := tendsto_const_nhds.add h
  rw [tsub_zero] at hlow
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup ?_ ?_
  · intro m
    refine tsub_le_iff_right.2 ?_
    have h1 : g = fun x => f m x - (f m x - g x) := by funext x; ring
    calc eLpNorm g 2 μ = eLpNorm (fun x => f m x - (f m x - g x)) 2 μ := by rw [← h1]
      _ ≤ _ := eLpNorm_sub_le (hf m) ((hf m).sub hg) (by norm_num)
  · intro m
    have h1 : f m = fun x => g x + (f m x - g x) := by funext x; ring
    calc eLpNorm (f m) 2 μ = eLpNorm (fun x => g x + (f m x - g x)) 2 μ := by rw [← h1]
      _ ≤ _ := eLpNorm_add_le hg ((hf m).sub hg) (by norm_num)

theorem lsq_comb {κ : Type*} [Fintype κ] (c : κ → ℝ) {f : ℕ → κ → α → ℝ} {g : κ → α → ℝ}
    (hf : ∀ m k, AEStronglyMeasurable (f m k) μ) (hg : ∀ k, AEStronglyMeasurable (g k) μ)
    (h : ∀ k, Tendsto (fun m => ∫⁻ x, ‖f m k x - g k x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫⁻ x, ‖∑ k, c k * f m k x - ∑ k, c k * g k x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  rw [lsq_lim_eLp]
  have h' : ∀ k, Tendsto (fun m => eLpNorm (fun x => f m k x - g k x) 2 μ) atTop (𝓝 0) :=
    fun k => lsq_lim_eLp.1 (h k)
  have hb : Tendsto (fun m => ∑ k, ‖c k‖ₑ * eLpNorm (fun x => f m k x - g k x) 2 μ) atTop
      (𝓝 0) := by
    have : Tendsto (fun m => ∑ k, ‖c k‖ₑ * eLpNorm (fun x => f m k x - g k x) 2 μ) atTop
        (𝓝 (∑ k, ‖c k‖ₑ * 0)) :=
      tendsto_finsetSum _ fun k _ => ENNReal.Tendsto.const_mul (h' k) (Or.inr (by simp))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) ?_
  intro m
  have h1 : (fun x => ∑ k, c k * f m k x - ∑ k, c k * g k x) =
      ∑ k, (c k • fun x => f m k x - g k x) := by
    funext x
    rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_sub]
  simp only
  rw [h1]
  refine (eLpNorm_sum_le (fun k _ => ((hf m k).sub (hg k)).const_smul (c k)) (by norm_num)).trans ?_
  exact Finset.sum_le_sum fun k _ => (eLpNorm_const_smul_le).trans le_rfl

theorem memLp_of_lsq_lim {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ m, MemLp (f m) 2 μ)
    (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun m => ∫⁻ x, ‖f m x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) : MemLp g 2 μ := by
  rw [lsq_lim_eLp] at h
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds (zero_lt_one (α := ℝ≥0∞)))).exists
  refine ⟨hg, ?_⟩
  have h1 : g = fun x => f m x - (f m x - g x) := by funext x; ring
  calc eLpNorm g 2 μ = eLpNorm (fun x => f m x - (f m x - g x)) 2 μ := by rw [← h1]
    _ ≤ _ := eLpNorm_sub_le (hf m).1 ((hf m).1.sub hg) (by norm_num)
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨(hf m).2, hm.trans ENNReal.one_lt_top⟩

theorem memLp_two_of_lsq {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤) : MemLp f 2 μ := by
  refine ⟨hf, ?_⟩
  rw [lsq_eq] at h
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at h
  simp at h

theorem lsq_lt_top {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [lsq_eq]; exact ENNReal.pow_lt_top hf.2

/-- `L²` convergence implies convergence of inner products. -/
theorem inner_lim {f : ℕ → α → ℝ} {g X : α → ℝ} (hf : ∀ m, MemLp (f m) 2 μ) (hg : MemLp g 2 μ)
    (hX : MemLp X 2 μ) (h : Tendsto (fun m => ∫⁻ x, ‖f m x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, X x * f m x ∂μ) atTop (𝓝 (∫ x, X x * g x ∂μ)) := by
  rw [lsq_lim_eLp] at h
  refine tendsto_integral_of_L1 _ ((MFGLib.imul hX hg)).1
    (Eventually.of_forall fun m => (MFGLib.imul hX (hf m))) ?_
  have hb : Tendsto (fun m => eLpNorm X 2 μ * eLpNorm (fun x => f m x - g x) 2 μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul h (Or.inr hX.2.ne)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) ?_
  intro m
  have h1 : ∫⁻ x, ‖X x * f m x - X x * g x‖ₑ ∂μ = eLpNorm (X * fun x => f m x - g x) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr fun x => ?_
    simp [mul_sub]
  try simp only [Pi.mul_apply]
  rw [h1]
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) ((hf m).1.sub hg.1) hX.1
  exact h2

end L2lim

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Prog

/-- Joint measurable extension of a progressive process. -/
theorem prog_ext {β : Type*} [TopologicalSpace β] {𝓕 : Filtration ℝ≥0 mΩ} {φ : ℝ≥0 → Ω → β}
    (h : IsStronglyProgressive 𝓕 φ) (T : ℝ≥0) :
    StronglyMeasurable (fun p : Ω × ℝ => φ (min p.2.toNNReal T) p.1) := by
  have h1 := h T
  have h2 : Measurable[_, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : Ω × ℝ => ((⟨min p.2.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.1)) := by
    refine Measurable.prodMk ?_ (measurable_fst.mono le_rfl (𝓕.le T))
    exact ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk
  exact h1.comp_measurable h2

theorem ae_mem_S {P : Measure Ω} [IsProbabilityMeasure P] {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ p ∂(P.prod (volume.restrict S)), p.2 ∈ S := by
  have h1 : P.prod (volume.restrict S) = (P.prod volume).restrict (Set.univ ×ˢ S) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h1]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hS)] with p hp using hp.2

theorem prog_aesm {β : Type*} [TopologicalSpace β] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ≥0 → Ω → β}
    (h : IsStronglyProgressive 𝓕 φ) {T : ℝ≥0} {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Icc 0 (T : ℝ)) :
    AEStronglyMeasurable (fun p : Ω × ℝ => φ p.2.toNNReal p.1) (P.prod (volume.restrict S)) := by
  refine ⟨_, prog_ext h T, ?_⟩
  filter_upwards [ae_mem_S hS] with p hp
  have : p.2.toNNReal ≤ T := by
    rw [Real.toNNReal_le_iff_le_coe]; exact (hST hp).2
  rw [min_eq_left this]

end Prog

section Simple

variable (B : Base d T Ω)

theorem simple_incr (H : SimpleIntegrand B.filt B.P T) (j : Fin d) {t u : ℝ≥0} (htu : t ≤ u)
    (ω : Ω) :
    H.integral (fun s ω => B.W s ω j) u ω - H.integral (fun s ω => B.W s ω j) t ω =
      ∑ i : Fin H.r, (if H.t i.castSucc ≤ u then H.ξ i ω else 0) *
        dW B (max t (min (H.t i.castSucc) u)) (max t (min (H.t i.succ) u)) ω j := by
  have key : ∀ x : ℝ≥0, B.W (min x u) ω j - B.W (min x t) ω j = B.W (max t (min x u)) ω j
      - B.W t ω j := by
    intro x
    rcases le_total x t with h | h
    · rw [min_eq_left (h.trans htu), min_eq_left h, max_eq_left h]; ring
    · rw [min_eq_right h, max_eq_right (le_min h htu)]
  simp only [SimpleIntegrand.integral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k1 := key (H.t i.castSucc)
  have k2 := key (H.t i.succ)
  have hab : H.t i.castSucc ≤ H.t i.succ := H.mono (Fin.castSucc_le_succ i)
  simp only [dW]
  split_ifs with h
  · linear_combination (H.ξ i ω) * (k2 - k1)
  · push Not at h
    rw [min_eq_right h.le, max_eq_right htu] at k1
    rw [min_eq_right (h.le.trans hab), max_eq_right htu] at k2
    rw [min_eq_right h.le, min_eq_right (h.le.trans hab)]
    linear_combination (H.ξ i ω) * (k2 - k1)

theorem simple_eval (H : SimpleIntegrand B.filt B.P T) {t u : ℝ≥0} (htu : t ≤ u)
    (ω : Ω) (s : ℝ) :
    (∑ i : Fin H.r, if ((max t (min (H.t i.castSucc) u) : ℝ≥0) : ℝ) < s ∧
        s ≤ ((max t (min (H.t i.succ) u) : ℝ≥0) : ℝ) then
        (if H.t i.castSucc ≤ u then H.ξ i ω else 0) else 0) =
      (Set.Ioc (t : ℝ) u).indicator (fun s => H.eval s.toNNReal ω) s := by
  have htu' : (t : ℝ) ≤ u := htu
  by_cases hs : s ∈ Set.Ioc (t : ℝ) u
  · rw [Set.indicator_of_mem hs]
    have hs0 : 0 ≤ s := (t.2.trans hs.1.le)
    lift s to ℝ≥0 using hs0
    have h1 : t < s := by exact_mod_cast hs.1
    have h2 : s ≤ u := by exact_mod_cast hs.2
    simp only [SimpleIntegrand.eval, Real.toNNReal_coe, NNReal.coe_lt_coe, NNReal.coe_le_coe]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : max t (min (H.t i.castSucc) u) < s ↔ H.t i.castSucc < s := by
      rw [max_lt_iff, min_lt_iff]
      exact ⟨fun h => h.2.resolve_right (not_lt.2 h2), fun h => ⟨h1, Or.inl h⟩⟩
    have e2 : s ≤ max t (min (H.t i.succ) u) ↔ s ≤ H.t i.succ := by
      rw [le_max_iff, le_min_iff]
      exact ⟨fun h => (h.resolve_left (not_le.2 h1)).1, fun h => Or.inr ⟨h, h2⟩⟩
    simp only [e1, e2]
    split_ifs with h3 h4
    · rfl
    · exact absurd (h3.1.le.trans h2) h4
    · rfl
  · rw [Set.indicator_of_notMem hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hs
    constructor
    · refine lt_of_le_of_lt ?_ h1
      exact_mod_cast le_max_left _ _
    · refine h2.trans ?_
      exact_mod_cast max_le htu (min_le_right _ _)

theorem simple_xi_meas (H : SimpleIntegrand B.filt B.P T) {t u : ℝ≥0} (i : Fin H.r) :
    StronglyMeasurable[B.filt (max t (min (H.t i.castSucc) u))]
      (fun ω => if H.t i.castSucc ≤ u then H.ξ i ω else 0) := by
  by_cases h : H.t i.castSucc ≤ u
  · simp only [h, if_true]
    refine (H.meas i).mono (B.filt.mono ?_)
    rw [min_eq_left h]; exact le_max_right _ _
  · simp only [h, if_false]
    exact stronglyMeasurable_const

theorem simple_xi_memLp (H : SimpleIntegrand B.filt B.P T) {u : ℝ≥0} (i : Fin H.r) :
    MemLp (fun ω => if H.t i.castSucc ≤ u then H.ξ i ω else 0) 2 B.P := by
  by_cases h : H.t i.castSucc ≤ u
  · simp only [h, if_true]
    exact memLp_two_of_lsq ((H.meas i).mono (B.filt.le _)).aestronglyMeasurable (H.sq i)
  · simp only [h, if_false]
    exact memLp_const _

theorem simple_eval_meas (H : SimpleIntegrand B.filt B.P T) :
    Measurable (fun p : Ω × ℝ => H.eval p.2.toNNReal p.1) := by
  simp only [SimpleIntegrand.eval]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_
    (((H.meas i).mono (B.filt.le _)).measurable.comp measurable_fst) measurable_const
  have h1 : Measurable (fun p : Ω × ℝ => p.2.toNNReal) := measurable_real_toNNReal.comp measurable_snd
  exact (measurableSet_lt measurable_const h1).inter (MFGLib.msle h1 _)

theorem cl_mono (H : SimpleIntegrand B.filt B.P T) (t u : ℝ≥0) (i : Fin H.r) :
    max t (min (H.t i.castSucc) u) ≤ max t (min (H.t i.succ) u) :=
  max_le_max le_rfl (min_le_min (H.mono (Fin.castSucc_le_succ i)) le_rfl)

theorem simple_incr_memLp (H : SimpleIntegrand B.filt B.P T) (j : Fin d) {t u : ℝ≥0}
    (htu : t ≤ u) :
    MemLp (fun ω => H.integral (fun s ω => B.W s ω j) u ω
      - H.integral (fun s ω => B.W s ω j) t ω) 2 B.P := by
  simp_rw [simple_incr B H j htu]
  exact memLp_finsetSum _ fun i _ =>
    memLp_mul_dW B (cl_mono B H t u i) j (simple_xi_meas B H i) (simple_xi_memLp B H i)

theorem simple_int_zero (H : SimpleIntegrand B.filt B.P T) (j : Fin d) (ω : Ω) :
    H.integral (fun s ω => B.W s ω j) 0 ω = 0 := by
  simp [SimpleIntegrand.integral]

theorem simple_int_memLp (H : SimpleIntegrand B.filt B.P T) (j : Fin d) (u : ℝ≥0) :
    MemLp (fun ω => H.integral (fun s ω => B.W s ω j) u ω) 2 B.P := by
  have := simple_incr_memLp B H j (zero_le (a := u))
  simpa [simple_int_zero] using this

theorem simple_iso {κ : Type*} [Fintype κ] (H : κ → SimpleIntegrand B.filt B.P T) (j : κ → Fin d)
    (c : κ → ℝ) {t u : ℝ≥0} (htu : t ≤ u) :
    ∫⁻ ω, ‖∑ k, c k * ((H k).integral (fun s ω => B.W s ω (j k)) u ω
        - (H k).integral (fun s ω => B.W s ω (j k)) t ω)‖ₑ ^ 2 ∂B.P =
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u,
        ‖∑ k, c k * (if j k = l then (H k).eval s.toNNReal ω else 0)‖ₑ ^ 2 ∂volume ∂B.P := by
  classical
  have h := pieces_iso B (ι := Σ k, Fin (H k).r) (fun i => j i.1)
    (fun i => max t (min ((H i.1).t i.2.castSucc) u)) (fun i => max t (min ((H i.1).t i.2.succ) u))
    (fun i => cl_mono B (H i.1) t u i.2)
    (fun i ω => c i.1 * (if (H i.1).t i.2.castSucc ≤ u then (H i.1).ξ i.2 ω else 0))
    (fun i => (simple_xi_meas B (H i.1) i.2).const_mul _)
    (fun i => (simple_xi_memLp B (H i.1) i.2).const_mul _)
  have hL : ∀ ω, ∑ i : Σ k, Fin (H k).r, c i.1 * (if (H i.1).t i.2.castSucc ≤ u then
      (H i.1).ξ i.2 ω else 0) * dW B (max t (min ((H i.1).t i.2.castSucc) u))
        (max t (min ((H i.1).t i.2.succ) u)) ω (j i.1) =
      ∑ k, c k * ((H k).integral (fun s ω => B.W s ω (j k)) u ω
        - (H k).integral (fun s ω => B.W s ω (j k)) t ω) := by
    intro ω
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [simple_incr B (H k) (j k) htu ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  simp only [hL] at h
  rw [h]
  refine Finset.sum_congr rfl fun l _ => lintegral_congr fun ω => ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s => ?_
  have hR : (∑ i : Σ k, Fin (H k).r, if j i.1 = l ∧
      (((max t (min ((H i.1).t i.2.castSucc) u) : ℝ≥0) : ℝ) < s ∧
        s ≤ ((max t (min ((H i.1).t i.2.succ) u) : ℝ≥0) : ℝ)) then
      c i.1 * (if (H i.1).t i.2.castSucc ≤ u then (H i.1).ξ i.2 ω else 0) else 0) =
      (Set.Ioc (t : ℝ) u).indicator
        (fun s => ∑ k, c k * (if j k = l then (H k).eval s.toNNReal ω else 0)) s := by
    rw [Fintype.sum_sigma]
    have h1 : ∀ k, (∑ i : Fin (H k).r, if j k = l ∧
      (((max t (min ((H k).t i.castSucc) u) : ℝ≥0) : ℝ) < s ∧
        s ≤ ((max t (min ((H k).t i.succ) u) : ℝ≥0) : ℝ)) then
      c k * (if (H k).t i.castSucc ≤ u then (H k).ξ i ω else 0) else 0) =
      c k * (if j k = l then (Set.Ioc (t : ℝ) u).indicator
        (fun s => (H k).eval s.toNNReal ω) s else 0) := by
      intro k
      rw [← simple_eval B (H k) htu ω s]
      by_cases hk : j k = l
      · simp only [hk, true_and, if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      · simp [hk]
    simp only [h1]
    by_cases hs : s ∈ Set.Ioc (t : ℝ) u
    · simp [Set.indicator_of_mem hs]
    · simp [Set.indicator_of_notMem hs]
  rw [hR]
  by_cases hs : s ∈ Set.Ioc (t : ℝ) u
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]; simp

theorem simple_orth (H : SimpleIntegrand B.filt B.P T) (j : Fin d) {t u : ℝ≥0}
    (htu : t ≤ u) {X : Ω → ℝ} (hX : StronglyMeasurable[B.filt t] X) (hX2 : MemLp X 2 B.P) :
    ∫ ω, X ω * (H.integral (fun s ω => B.W s ω j) u ω
      - H.integral (fun s ω => B.W s ω j) t ω) ∂B.P = 0 := by
  simp_rw [simple_incr B H j htu, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => (MFGLib.imul hX2
    (memLp_mul_dW B (cl_mono B H t u i) j (simple_xi_meas B H i) (simple_xi_memLp B H i)))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : StronglyMeasurable[B.filt (max t (min (H.t i.castSucc) u))]
      (fun ω => X ω * (if H.t i.castSucc ≤ u then H.ξ i ω else 0)) :=
    (hX.mono (B.filt.mono (le_max_left _ _))).mul (simple_xi_meas B H i)
  refine Eq.trans ?_ (integral_mul_dW B (cl_mono B H t u i) j h1)
  congr 1; funext ω; ring

end Simple

section Ito

variable (B : Base d T Ω)

theorem ito_meas {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) (t : ℝ≥0) :
    AEStronglyMeasurable (J t) B.P := ((hJ.2.1 t).mono (B.filt.le t)).aestronglyMeasurable

theorem ito_memLp {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (J t) 2 B.P := by
  obtain ⟨Hs, -, h2⟩ := hJ.2.2
  exact memLp_of_lsq_lim (fun m => simple_int_memLp B (Hs m) j t) (ito_meas B hJ t) (h2 t ht)

theorem ito_incr_lim {j : Fin d} {H J : ℝ≥0 → Ω → ℝ} (Hs : ℕ → SimpleIntegrand B.filt B.P T)
    (h2 : ∀ t ≤ T, Tendsto (fun m => ∫⁻ ω, ‖(Hs m).integral (fun s ω => B.W s ω j) t ω - J t ω‖ₑ ^ 2
      ∂B.P) atTop (𝓝 0))
    (hJ : ∀ t, AEStronglyMeasurable (J t) B.P) {t u : ℝ≥0} (htu : t ≤ u) (huT : u ≤ T) :
    Tendsto (fun m => ∫⁻ ω, ‖((Hs m).integral (fun s ω => B.W s ω j) u ω
      - (Hs m).integral (fun s ω => B.W s ω j) t ω) - (J u ω - J t ω)‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
  have h := lsq_comb (μ := B.P) (κ := Bool) (fun b => if b then 1 else -1)
    (f := fun m b ω => (Hs m).integral (fun s ω => B.W s ω j) (if b then u else t) ω)
    (g := fun b ω => J (if b then u else t) ω)
    (fun m b => (simple_int_memLp B (Hs m) j _).1) (fun b => hJ _)
    (fun b => h2 _ (by split_ifs; exacts [huT, htu.trans huT]))
  refine h.congr fun m => lintegral_congr fun ω => ?_
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  congr 2; ring

theorem L2F_lsq {φ : ℝ≥0 → Ω → ℝ} (h : L2F B.filt B.P T φ) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Icc 0 (T : ℝ)) :
    MemLp (fun p : Ω × ℝ => φ p.2.toNNReal p.1) 2 (B.P.prod (volume.restrict S)) := by
  have hm := prog_aesm (P := B.P) h.1 hS hST
  refine memLp_two_of_lsq hm ?_
  rw [lintegral_prod _ (hm.enorm.pow_const 2)]
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) h.2
  exact lintegral_mono_set hST

/-- Itô isometry for finite linear combinations. -/
theorem ito_iso {κ : Type*} [Fintype κ] (H J : κ → ℝ≥0 → Ω → ℝ) (j : κ → Fin d)
    (hJ : ∀ k, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω (j k)) (H k) (J k))
    (c : κ → ℝ) {t u : ℝ≥0} (htu : t ≤ u) (huT : u ≤ T) :
    ∫⁻ ω, ‖∑ k, c k * (J k u ω - J k t ω)‖ₑ ^ 2 ∂B.P =
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u,
        ‖∑ k, c k * (if j k = l then H k s.toNNReal ω else 0)‖ₑ ^ 2 ∂volume ∂B.P := by
  choose Hs h1 h2 using fun k => (hJ k).2.2
  have hL : Tendsto (fun m => ∫⁻ ω, ‖∑ k, c k * ((Hs k m).integral (fun s ω => B.W s ω (j k)) u ω
        - (Hs k m).integral (fun s ω => B.W s ω (j k)) t ω)‖ₑ ^ 2 ∂B.P) atTop
      (𝓝 (∫⁻ ω, ‖∑ k, c k * (J k u ω - J k t ω)‖ₑ ^ 2 ∂B.P)) := by
    refine lsq_lim (fun m => ?_) ?_ ?_
    · exact (memLp_finsetSum _ fun k _ =>
        ((simple_incr_memLp B (Hs k m) (j k) htu).const_mul (c k))).1
    · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      exact ((ito_meas B (hJ k) u).sub (ito_meas B (hJ k) t)).const_mul _
    · refine lsq_comb c (fun m k => (simple_incr_memLp B (Hs k m) (j k) htu).1)
        (fun k => (ito_meas B (hJ k) u).sub (ito_meas B (hJ k) t)) fun k => ?_
      exact ito_incr_lim (H := H k) B (Hs k) (h2 k) (fun t => ito_meas B (hJ k) t) htu huT
  have hS : Set.Ioc (t : ℝ) u ⊆ Set.Icc 0 (T : ℝ) := fun s hs =>
    ⟨t.2.trans hs.1.le, hs.2.trans (by exact_mod_cast huT)⟩
  have hR : Tendsto (fun m => ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u,
        ‖∑ k, c k * (if j k = l then (Hs k m).eval s.toNNReal ω else 0)‖ₑ ^ 2 ∂volume ∂B.P) atTop
      (𝓝 (∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u,
        ‖∑ k, c k * (if j k = l then H k s.toNNReal ω else 0)‖ₑ ^ 2 ∂volume ∂B.P)) := by
    refine tendsto_finsetSum _ fun l _ => ?_
    set Q := B.P.prod (volume.restrict (Set.Ioc (t : ℝ) u)) with hQ
    have m1 : ∀ m k, AEStronglyMeasurable (fun p : Ω × ℝ =>
        if j k = l then (Hs k m).eval p.2.toNNReal p.1 else 0) Q := by
      intro m k
      by_cases hk : j k = l
      · simp only [hk, if_true]; exact (simple_eval_meas B (Hs k m)).aestronglyMeasurable
      · simp only [hk, if_false]; exact aestronglyMeasurable_const
    have m2' : ∀ k, AEStronglyMeasurable (fun p : Ω × ℝ => H k p.2.toNNReal p.1) Q := fun k =>
      prog_aesm (hJ k).1.1 measurableSet_Ioc hS
    have m2 : ∀ k, AEStronglyMeasurable (fun p : Ω × ℝ =>
        if j k = l then H k p.2.toNNReal p.1 else 0) Q := by
      intro k
      by_cases hk : j k = l
      · simp only [hk, if_true]; exact m2' k
      · simp only [hk, if_false]; exact aestronglyMeasurable_const
    have m3 : ∀ m, AEStronglyMeasurable (fun p : Ω × ℝ =>
        ∑ k, c k * (if j k = l then (Hs k m).eval p.2.toNNReal p.1 else 0)) Q := fun m =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (m1 m k).const_mul _
    have m4 : AEStronglyMeasurable (fun p : Ω × ℝ =>
        ∑ k, c k * (if j k = l then H k p.2.toNNReal p.1 else 0)) Q :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (m2 k).const_mul _
    have key := lsq_lim m3 m4 (lsq_comb c m1 m2 fun k => by
      by_cases hk : j k = l
      · simp only [hk, if_true]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 k)
          (fun _ => zero_le) fun m => ?_
        rw [hQ, lintegral_prod _ ((asub (simple_eval_meas B (Hs k m)).aestronglyMeasurable
          (m2' k)).enorm.pow_const 2)]
        exact lintegral_mono fun ω => lintegral_mono_set hS
      · simp only [hk, if_false]; simp)
    rw [hQ, lintegral_prod _ (m4.enorm.pow_const 2)] at key
    refine key.congr fun m => ?_
    rw [lintegral_prod _ ((m3 m).enorm.pow_const 2)]
  refine tendsto_nhds_unique hL (hR.congr fun m => ?_)
  exact (simple_iso B (fun k => Hs k m) j c htu).symm

theorem ito_orth {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) {t u : ℝ≥0}
    (htu : t ≤ u) (huT : u ≤ T) {X : Ω → ℝ} (hX : StronglyMeasurable[B.filt t] X)
    (hX2 : MemLp X 2 B.P) : ∫ ω, X ω * (J u ω - J t ω) ∂B.P = 0 := by
  obtain ⟨Hs, -, h2⟩ := hJ.2.2
  have h := inner_lim (fun m => simple_incr_memLp B (Hs m) j htu)
    ((ito_memLp B hJ huT).sub (ito_memLp B hJ (htu.trans huT))) hX2
    (ito_incr_lim (H := H) B Hs h2 (fun t => ito_meas B hJ t) htu huT)
  simp only [Pi.sub_apply, simple_orth B _ j htu hX hX2] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

theorem ito_zero {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) : J 0 =ᵐ[B.P] 0 := by
  obtain ⟨Hs, -, h2⟩ := hJ.2.2
  have h := h2 0 zero_le
  simp only [simple_int_zero, zero_sub, enorm_neg] at h
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  rw [lintegral_eq_zero_iff' ((ito_meas B hJ 0).enorm.pow_const 2)] at h0
  filter_upwards [h0] with ω hω
  simpa using hω

end Ito

end MFGLib

namespace MFGH

open WeakMFG.Existence

/-- Convergence of maxima under continuous convergence on a compact set. -/
theorem sup_seq {E : Type*} [MetricSpace E] {A : Set E} (hA : IsCompact A) (hne : A.Nonempty)
    (hn : ℕ → E → ℝ) (h : E → ℝ) (hcn : ∀ n, ContinuousOn (hn n) A) (hc : ContinuousOn h A)
    (hconv : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ (an : ℕ → E) (a : E), (∀ n, an n ∈ A) → a ∈ A →
      Tendsto an atTop (𝓝 a) → Tendsto (fun n => hn (u n) (an n)) atTop (𝓝 (h a))) :
    Tendsto (fun n => sSup (hn n '' A)) atTop (𝓝 (sSup (h '' A))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmax : ∀ k, ∃ a ∈ A, sSup (hn (ns k) '' A) = hn (ns k) a ∧ ∀ y ∈ A, hn (ns k) y ≤ hn (ns k) a :=
    fun k => hA.exists_sSup_image_eq_and_ge hne (hcn _)
  choose a haA hsup hle using hmax
  obtain ⟨a₀, ha₀, ms, hms, hlim⟩ := hA.tendsto_subseq haA
  refine ⟨ms, ?_⟩
  have hu : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have h1 := hconv _ hu (fun k => a (ms k)) a₀ (fun k => haA _) ha₀ hlim
  obtain ⟨b, hb, hbs, hbge⟩ := hA.exists_sSup_image_eq_and_ge hne hc
  have h2 := hconv _ hu (fun _ => b) b (fun _ => hb) hb tendsto_const_nhds
  have h3 : h b ≤ h a₀ := le_of_tendsto_of_tendsto' h2 h1 fun k => hle (ms k) b hb
  have h4 : sSup (h '' A) = h a₀ := by rw [hbs]; exact le_antisymm h3 (hbge a₀ ha₀)
  rw [h4]
  refine h1.congr fun k => (hsup _).symm

theorem maxim_seq {E : Type*} [MetricSpace E] {A : Set E} (hA : IsCompact A)
    (hn : ℕ → E → ℝ) (h : E → ℝ) (hcn : ∀ n, ContinuousOn (hn n) A) (hc : ContinuousOn h A)
    (hconv : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ (an : ℕ → E) (a : E), (∀ n, an n ∈ A) → a ∈ A →
      Tendsto an atTop (𝓝 a) → Tendsto (fun n => hn (u n) (an n)) atTop (𝓝 (h a)))
    (a : ℕ → E) (haA : ∀ n, a n ∈ A) (hmax : ∀ n, hn n (a n) = sSup (hn n '' A))
    {ε : ℝ} (hε : 0 < ε) : ∃ n, ∃ b ∈ A, h b = sSup (h '' A) ∧ dist (a n) b < ε := by
  obtain ⟨a₀, ha₀, ms, hms, hlim⟩ := hA.tendsto_subseq haA
  have hu : Tendsto ms atTop atTop := hms.tendsto_atTop
  have h1 := hconv _ hu (fun k => a (ms k)) a₀ (fun k => haA _) ha₀ hlim
  have h2 := (sup_seq hA ⟨a₀, ha₀⟩ hn h hcn hc hconv).comp hu
  have h3 : h a₀ = sSup (h '' A) := tendsto_nhds_unique (h1.congr fun k => hmax (ms k)) h2
  obtain ⟨k, hk⟩ := (hlim.eventually (Metric.ball_mem_nhds a₀ hε)).exists
  exact ⟨ms k, a₀, ha₀, h3, hk⟩

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

theorem dot_cont (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 ⬝ᵥ (M *ᵥ p.2)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem ham_contOn (hS : Standing B A ψ σ b f g X Xp) (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ)
    (q : PA A) (z : Fin d → ℝ) : ContinuousOn (ham σ b f t x μ q z) A := by
  have h1 := hS.2.2.2.1.2.1 t x μ q
  have h2 := hS.2.1.2.2.2.2 t x μ
  exact h1.add ((dot_cont (σ t x)⁻¹).comp_continuousOn (continuousOn_const.prodMk h2))

theorem ham_seq (hE : CondE B A ψ b f g Xp) (t : ℝ≥0) (x : Path d T)
    {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} {qn : ℕ → PA A} {q : PA A} {zn : ℕ → Fin d → ℝ} {z : Fin d → ℝ}
    (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (h1 : Tendsto μn atTop (𝓝 μ)) (h2 : Tendsto qn atTop (𝓝 q)) (h3 : Tendsto zn atTop (𝓝 z))
    {an : ℕ → EA} {a : EA} (han : ∀ n, an n ∈ A) (ha : a ∈ A) (h4 : Tendsto an atTop (𝓝 a)) :
    Tendsto (fun n => ham σ b f t x (μn n) (qn n) (zn n) (an n)) atTop
      (𝓝 (ham σ b f t x μ q z a)) := by
  obtain ⟨e1, e2, -⟩ := hE t x
  have f1 := e2 μn μ qn q an a (fun n => (hμn n).1) hμ.1 han ha h1 h2 h4
  have f2 := e1 μn μ an a (fun n => (hμn n).1) hμ.1 han ha h1 h4
  exact f1.add (((dot_cont (σ t x)⁻¹).tendsto (z, b t x μ a)).comp (h3.prodMk_nhds f2))

theorem Ham_seq (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (t : ℝ≥0)
    (x : Path d T) {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} {qn : ℕ → PA A} {q : PA A}
    {zn : ℕ → Fin d → ℝ} {z : Fin d → ℝ}
    (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (h1 : Tendsto μn atTop (𝓝 μ)) (h2 : Tendsto qn atTop (𝓝 q)) (h3 : Tendsto zn atTop (𝓝 z)) :
    Tendsto (fun n => Ham σ b f t x (μn n) (qn n) (zn n)) atTop (𝓝 (Ham σ b f t x μ q z)) := by
  rcases A.eq_empty_or_nonempty with h0 | hne
  · simp only [Ham, h0, Set.image_empty]; exact tendsto_const_nhds
  · refine sup_seq hS.2.1.1 hne (fun n => ham σ b f t x (μn n) (qn n) (zn n))
      (ham σ b f t x μ q z) (fun n => ham_contOn hS t x _ _ _) (ham_contOn hS t x _ _ _) ?_
    intro u hu an a han ha hlim
    exact ham_seq hE t x (fun n => hμn (u n)) hμ (h1.comp hu) (h2.comp hu) (h3.comp hu) han ha hlim

/-- Sequential form of the upper hemicontinuity of the maximizer sets. -/
theorem Amax_seq (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (t : ℝ≥0)
    (x : Path d T) {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (q : PA A)
    {zn : ℕ → Fin d → ℝ} {z : Fin d → ℝ}
    (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (h1 : Tendsto μn atTop (𝓝 μ)) (h3 : Tendsto zn atTop (𝓝 z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ Amax σ b f t x (μn n) q (zn n),
      ∃ c ∈ Amax σ b f t x μ q z, dist a c < ε := by
  by_contra hcon
  obtain ⟨u, hu, hu2⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hcon)
  push Not at hu2
  choose a ha hdist using hu2
  have huT := hu.tendsto_atTop
  obtain ⟨n, c, hcA, hc, hd⟩ := maxim_seq hS.2.1.1
    (fun n => ham σ b f t x (μn (u n)) q (zn (u n))) (ham σ b f t x μ q z)
    (fun n => ham_contOn hS t x _ _ _) (ham_contOn hS t x _ _ _) (by
      intro v hv an a han ha hlim
      exact ham_seq hE t x (fun n => hμn (u (v n))) hμ (h1.comp (huT.comp hv)) tendsto_const_nhds
        (h3.comp (huT.comp hv)) han ha hlim) a (fun n => (ha n).1) (fun n => (ha n).2) hε
  exact absurd hd (not_lt.2 (hdist n c ⟨hcA, hc⟩))

theorem PA_metrizable (hA : IsCompact A) : TopologicalSpace.MetrizableSpace (PA A) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA
  haveI : SecondCountableTopology A := inferInstance
  exact inferInstanceAs (TopologicalSpace.MetrizableSpace (ProbabilityMeasure A))

theorem PA_compact (hA : IsCompact A) : CompactSpace (PA A) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA
  exact inferInstanceAs (CompactSpace (ProbabilityMeasure A))

theorem lemma79 (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp)
    (hQm : TopologicalSpace.MetrizableSpace (Qset B A σ b Xp)) (t : ℝ≥0) (x : Path d T) :
    ContinuousOn (fun p : Ppsi ψ × PA A × (Fin d → ℝ) => Ham σ b f t x p.1 p.2.1 p.2.2)
      (Qset B A σ b Xp ×ˢ Set.univ) ∧
    ∀ (q : PA A) (p : Qset B A σ b Xp × (Fin d → ℝ)),
      UHCAt (fun p : Qset B A σ b Xp × (Fin d → ℝ) => Amax σ b f t x p.1.1 q p.2) p := by
  haveI := PA_metrizable (A := A) hS.2.1.1
  constructor
  · have hG : Continuous (fun p : Qset B A σ b Xp × (PA A × (Fin d → ℝ)) =>
        Ham σ b f t x p.1.1 p.2.1 p.2.2) := by
      refine continuous_iff_seqContinuous.2 ?_
      intro pn p hp
      have h1 : Tendsto (fun n => (pn n).1.1) atTop (𝓝 p.1.1) :=
        ((continuous_subtype_val.comp continuous_fst).tendsto p).comp hp
      have h2 : Tendsto (fun n => (pn n).2.1) atTop (𝓝 p.2.1) :=
        ((continuous_fst.comp continuous_snd).tendsto p).comp hp
      have h3 : Tendsto (fun n => (pn n).2.2) atTop (𝓝 p.2.2) :=
        ((continuous_snd.comp continuous_snd).tendsto p).comp hp
      exact Ham_seq hS hE t x (fun n => (pn n).1.2) p.1.2 h1 h2 h3
    rw [continuousOn_iff_continuous_domRestrict]
    have hφ : Continuous (fun p : ↥((Qset B A σ b Xp) ×ˢ (Set.univ : Set (PA A × (Fin d → ℝ)))) =>
        ((⟨p.1.1, p.2.1⟩ : Qset B A σ b Xp), p.1.2)) := by
      refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
      exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact hG.comp hφ
  · intro q p ε hε
    by_contra hcon
    obtain ⟨pn, hpn, hbad⟩ := exists_seq_forall_of_frequently (l := 𝓝 p) (Filter.not_eventually.1 hcon)
    have h1 : Tendsto (fun n => (pn n).1.1) atTop (𝓝 p.1.1) :=
      ((continuous_subtype_val.comp continuous_fst).tendsto p).comp hpn
    have h3 : Tendsto (fun n => (pn n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hpn
    obtain ⟨n, hn⟩ := (Amax_seq hS hE t x q (fun n => (pn n).1.2) p.1.2 h1 h3 hε).exists
    exact hbad n hn

end MFGH

namespace MFGS

open WeakMFG.Existence

section Selection

theorem dense_iInf {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [TopologicalSpace.SeparableSpace K] {G : K → ℝ} (hG : Continuous G) :
    ⨅ k, G k = ⨅ n, G (TopologicalSpace.denseSeq K n) := by
  have hb : BddBelow (Set.range G) := (isCompact_range hG).bddBelow
  have hb' : BddBelow (Set.range fun n => G (TopologicalSpace.denseSeq K n)) :=
    hb.mono (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)
  apply le_antisymm
  · exact le_ciInf fun n => ciInf_le hb _
  · refine le_ciInf fun k => ?_
    have hc : IsClosed {k | (⨅ n, G (TopologicalSpace.denseSeq K n)) ≤ G k} :=
      isClosed_le continuous_const hG
    have hs : Set.range (TopologicalSpace.denseSeq K) ⊆
        {k | (⨅ n, G (TopologicalSpace.denseSeq K n)) ≤ G k} := by
      rintro _ ⟨n, rfl⟩; exact ciInf_le hb' n
    have := closure_minimal hs hc
    exact this (TopologicalSpace.denseRange_denseSeq K k)

theorem meas_iInf {P K : Type*} {m : MeasurableSpace P} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [TopologicalSpace.SeparableSpace K] {G : P → K → ℝ} (hG : ∀ p, Continuous (G p))
    (hm : ∀ k, Measurable (fun p => G p k)) : Measurable (fun p => ⨅ k, G p k) := by
  simp_rw [fun p => dense_iInf (hG p)]
  exact Measurable.iInf fun n => hm _

/-- A universal Borel selection of minimizers over a compact metric space. -/
theorem exists_selection (A : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] :
    ∃ S : (A → ℝ) → A, (∀ F, Continuous F → ∀ a, F (S F) ≤ F a) ∧
      ∀ {P : Type*} (m : MeasurableSpace P) (F : P → A → ℝ), (∀ p, Continuous (F p)) →
        (∀ a, Measurable (fun p => F p a)) → Measurable (fun p => S (F p)) := by
  classical
  obtain ⟨π₀, hπ₀c, hπ₀s⟩ := exists_nat_bool_continuous_surjective_of_compact A
  let π : cantorSet → A := π₀ ∘ cantorSetHomeomorphNatToBool
  have hπc : Continuous π := hπ₀c.comp cantorSetHomeomorphNatToBool.continuous
  have hπs : Function.Surjective π := hπ₀s.comp cantorSetHomeomorphNatToBool.surjective
  have hKc : IsCompact cantorSet := isCompact_cantorSet
  let M : (A → ℝ) → Set ℝ := fun F => {c | ∃ h : c ∈ cantorSet, ∀ a, F (π ⟨c, h⟩) ≤ F a}
  let cs : (A → ℝ) → ℝ := fun F => sInf (M F)
  have hMsub : ∀ F, M F ⊆ cantorSet := fun F c hc => hc.1
  have hMcl : ∀ F, Continuous F → IsClosed (M F) := by
    intro F hF
    have h1 : IsClosed {c : cantorSet | ∀ a, F (π c) ≤ F a} := by
      have : {c : cantorSet | ∀ a, F (π c) ≤ F a} = ⋂ a, {c | F (π c) ≤ F a} := by ext; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_le (hF.comp hπc) continuous_const
    have h2 : M F = Subtype.val '' {c : cantorSet | ∀ a, F (π c) ≤ F a} := by
      ext c
      constructor
      · rintro ⟨h, hc⟩; exact ⟨⟨c, h⟩, hc, rfl⟩
      · rintro ⟨⟨c, h⟩, hc, rfl⟩; exact ⟨h, hc⟩
    rw [h2]
    exact hKc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  have hMne : ∀ F, Continuous F → (M F).Nonempty := by
    intro F hF
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
    obtain ⟨c, rfl⟩ := hπs a
    exact ⟨c.1, c.2, fun b => ha (Set.mem_univ b)⟩
  have hbdd : ∀ F, BddBelow (M F) := fun F => hKc.bddBelow.mono (hMsub F)
  have hcs : ∀ F, Continuous F → cs F ∈ M F := fun F hF =>
    (hMcl F hF).csInf_mem (hMne F hF) (hbdd F)
  let S : (A → ℝ) → A := fun F => if h : cs F ∈ cantorSet then π ⟨cs F, h⟩ else Classical.arbitrary A
  refine ⟨S, ?_, ?_⟩
  · intro F hF a
    obtain ⟨h, h2⟩ := hcs F hF
    simp only [S]
    rw [dif_pos h]
    exact h2 a
  · intro P m F hF hm
    have hcsm : Measurable (fun p => cs (F p)) := by
      refine measurable_of_Iic fun r => ?_
      by_cases hne : (cantorSet ∩ Set.Iic r).Nonempty
      · haveI : CompactSpace ↥(cantorSet ∩ Set.Iic r) :=
          isCompact_iff_compactSpace.1 (hKc.inter_right isClosed_Iic)
        haveI : Nonempty ↥(cantorSet ∩ Set.Iic r) := hne.to_subtype
        let ρ : ↥(cantorSet ∩ Set.Iic r) → A := fun c => π ⟨c.1, c.2.1⟩
        have hρ : Continuous ρ := hπc.comp (continuous_subtype_val.subtype_mk _)
        have heq : (fun p => cs (F p)) ⁻¹' Set.Iic r = {p | (⨅ c, F p (ρ c)) ≤ ⨅ a, F p a} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
          constructor
          · intro h
            obtain ⟨h1, h2⟩ := hcs (F p) (hF p)
            refine le_ciInf fun a => ?_
            refine (ciInf_le (isCompact_range ((hF p).comp hρ)).bddBelow ⟨cs (F p), h1, h⟩).trans ?_
            exact h2 a
          · intro h
            obtain ⟨c, -, hc⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
              ((hF p).comp hρ).continuousOn
            have h1 : F p (ρ c) ≤ ⨅ c, F p (ρ c) := le_ciInf fun c' => hc (Set.mem_univ c')
            have h2 : c.1 ∈ M (F p) := ⟨c.2.1, fun a => h1.trans (h.trans
              (ciInf_le (isCompact_range (hF p)).bddBelow a))⟩
            exact (csInf_le (hbdd _) h2).trans c.2.2
        rw [heq]
        exact measurableSet_le (meas_iInf (fun p => (hF p).comp hρ) fun c => hm _)
          (meas_iInf hF hm)
      · have heq : (fun p => cs (F p)) ⁻¹' Set.Iic r = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hne ⟨cs (F p), (hcs (F p) (hF p)).1, h⟩
        rw [heq]; exact MeasurableSet.empty
    have hSe : (fun p => S (F p)) = fun p => π ⟨cs (F p), (hcs (F p) (hF p)).1⟩ := by
      funext p
      simp only [S]
      rw [dif_pos (hcs (F p) (hF p)).1]
    rw [hSe]
    exact hπc.measurable.comp hcsm.subtype_mk

/-- A universal Borel selection of nearest zeros. -/
theorem exists_near_selection (A : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] :
    ∃ S : (A → ℝ) → A → A, (∀ G, Continuous G → (∀ a, 0 ≤ G a) → (∃ a, G a = 0) → ∀ a₀,
        G (S G a₀) = 0 ∧ ∀ a, G a = 0 → dist a₀ (S G a₀) ≤ dist a₀ a) ∧
      ∀ {P : Type*} (m : MeasurableSpace P) (G : P → A → ℝ) (a₀ : P → A), (∀ p, Continuous (G p)) →
        (∀ a, Measurable (fun p => G p a)) → Measurable a₀ → Measurable (fun p => S (G p) (a₀ p)) := by
  obtain ⟨S, hS, hSm⟩ := exists_selection A
  let δ : (A → ℝ) → A → ℝ := fun G a₀ => ⨆ n : ℕ, ⨅ a, (dist a₀ a + n * G a)
  refine ⟨fun G a₀ => S (fun a => max (G a) (dist a₀ a - δ G a₀)), ?_, ?_⟩
  · intro G hG h0 hz a₀
    have hZ : IsCompact {a | G a = 0} := (isClosed_eq hG continuous_const).isCompact
    obtain ⟨z, hz1, hz2⟩ := hZ.exists_isMinOn hz (f := fun a => dist a₀ a) (by fun_prop)
    have hcn : ∀ n : ℕ, Continuous (fun a => dist a₀ a + n * G a) := fun n => by fun_prop
    have hbn : ∀ n : ℕ, BddBelow (Set.range fun a => dist a₀ a + n * G a) := fun n =>
      (isCompact_range (hcn n)).bddBelow
    have hle : ∀ n : ℕ, (⨅ a, (dist a₀ a + n * G a)) ≤ dist a₀ z := by
      intro n
      refine (ciInf_le (hbn n) z).trans ?_
      have : G z = 0 := hz1
      rw [this]; simp
    have hbd : BddAbove (Set.range fun n : ℕ => ⨅ a, (dist a₀ a + n * G a)) :=
      ⟨dist a₀ z, by rintro _ ⟨n, rfl⟩; exact hle n⟩
    have hδ : dist a₀ z ≤ δ G a₀ := by
      have hex : ∀ n : ℕ, ∃ a, dist a₀ a + n * G a = ⨅ a, (dist a₀ a + n * G a) := by
        intro n
        obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hcn n).continuousOn
        exact ⟨a, le_antisymm (le_ciInf fun b => ha (Set.mem_univ b)) (ciInf_le (hbn n) a)⟩
      choose a ha using hex
      obtain ⟨b, ms, hms, hlim⟩ := CompactSpace.tendsto_subseq a
      have hGb : G b = 0 := by
        refine le_antisymm ?_ (h0 b)
        by_contra hcon
        push Not at hcon
        have h1 : Tendsto (fun k => G (a (ms k))) atTop (𝓝 (G b)) := (hG.tendsto b).comp hlim
        have h2 := h1.eventually (lt_mem_nhds (half_lt_self hcon))
        obtain ⟨N, hN⟩ := exists_nat_gt (dist a₀ z / (G b / 2))
        obtain ⟨k, hk1, hk2⟩ := (h2.and (eventually_ge_atTop N)).exists
        have h3 : (ms k : ℝ) * G (a (ms k)) ≤ dist a₀ z := by
          have := hle (ms k)
          rw [← ha (ms k)] at this
          linarith [dist_nonneg (x := a₀) (y := a (ms k))]
        have h4 : (N : ℝ) ≤ ms k := by exact_mod_cast hk2.trans (hms.id_le k)
        rw [div_lt_iff₀ (half_pos hcon)] at hN
        have h5 : (N : ℝ) * (G b / 2) ≤ ms k * G (a (ms k)) :=
          mul_le_mul h4 hk1.le (half_pos hcon).le (by positivity)
        linarith
      have h1 : Tendsto (fun k => dist a₀ (a (ms k))) atTop (𝓝 (dist a₀ b)) :=
        tendsto_const_nhds.dist hlim
      have h2 : dist a₀ b ≤ δ G a₀ := by
        refine le_of_tendsto' h1 fun k => ?_
        refine le_trans ?_ (le_ciSup hbd (ms k))
        have h3 := ha (ms k)
        have h4 : 0 ≤ (ms k : ℝ) * G (a (ms k)) := mul_nonneg (by positivity) (h0 _)
        linarith
      exact (hz2 hGb).trans h2
    have hδ' : δ G a₀ ≤ dist a₀ z := ciSup_le hle
    have hF : Continuous (fun a => max (G a) (dist a₀ a - δ G a₀)) :=
      hG.max ((continuous_const.dist continuous_id).sub continuous_const)
    have hmin := hS _ hF z
    have hz0 : max (G z) (dist a₀ z - δ G a₀) = 0 := by
      have : G z = 0 := hz1
      rw [this]; exact max_eq_left (by linarith)
    rw [hz0] at hmin
    set s := S (fun a => max (G a) (dist a₀ a - δ G a₀)) with hs
    refine ⟨le_antisymm ((le_max_left _ _).trans hmin) (h0 _), fun a ha => ?_⟩
    have h1 : dist a₀ s - δ G a₀ ≤ 0 := (le_max_right _ _).trans hmin
    have h2 : dist a₀ z ≤ dist a₀ a := hz2 ha
    show dist a₀ s ≤ dist a₀ a
    linarith
  · intro P m G a₀ hG hGm ha₀
    have hdm : ∀ a, Measurable (fun p => dist (a₀ p) a) := fun a => by
      have : Continuous (fun x : A => dist x a) := by fun_prop
      exact this.measurable.comp ha₀
    have hδm : Measurable (fun p => δ (G p) (a₀ p)) := by
      refine Measurable.iSup fun n => meas_iInf (fun p => ?_) fun a => ?_
      · have := hG p; fun_prop
      · exact (hdm a).add ((hGm a).const_mul _)
    refine hSm m (fun p a => max (G p a) (dist (a₀ p) a - δ (G p) (a₀ p))) (fun p => ?_) fun a => ?_
    · exact (hG p).max ((continuous_const.dist continuous_id).sub continuous_const)
    · exact (hGm a).max ((hdm a).sub hδm)

end Selection

section Process

theorem inv_mulVec_meas {P : Type*} {m : MeasurableSpace P} {d : ℕ}
    {M : P → Matrix (Fin d) (Fin d) ℝ} (hM : StronglyMeasurable M) {v : P → Fin d → ℝ}
    (hv : StronglyMeasurable v) : StronglyMeasurable (fun p => (M p)⁻¹ *ᵥ v p) := by
  have h1 : StronglyMeasurable (fun p => (M p).det) :=
    (continuous_id.matrix_det).comp_stronglyMeasurable hM
  have h2 : StronglyMeasurable (fun p => (M p).adjugate) :=
    (continuous_id.matrix_adjugate).comp_stronglyMeasurable hM
  have h3 : StronglyMeasurable (fun p => ((M p).det)⁻¹) := h1.measurable.inv.stronglyMeasurable
  have h4 : StronglyMeasurable (fun p => (M p).adjugate *ᵥ v p) := by
    have : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => q.1 *ᵥ q.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact this.comp_stronglyMeasurable (h2.prodMk hv)
  have h5 : (fun p => (M p)⁻¹ *ᵥ v p) = fun p => ((M p).det)⁻¹ • ((M p).adjugate *ᵥ v p) := by
    funext p
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec]
  rw [h5]
  exact h3.smul h4

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

theorem Xp_adapted (hS : Standing B A ψ σ b f g X Xp) (i : ℝ≥0) :
    Measurable[B.filt i, pathFilt d T i] Xp := by
  have hX := hS.2.2.1
  rw [measurable_iff_comap_le]
  have h1 : pathFilt d T i = ⨆ j ≤ i, MeasurableSpace.comap (fun x : Path d T => x (clampT T j))
    inferInstance := rfl
  rw [h1, MeasurableSpace.comap_iSup]
  refine iSup_le fun j => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hj => ?_
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have h2 : ((fun x : Path d T => x (clampT T j)) ∘ Xp) =
      fun ω => (X (clampT T j).1.toNNReal ω - B.ξ ω) + B.ξ ω := by
    funext ω
    simp only [Function.comp, sub_add_cancel]
    exact hX.1 ω (clampT T j)
  rw [h2]
  have hle : (clampT T j).1.toNNReal ≤ i := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact (min_le_left _ _).trans (by exact_mod_cast hj)
  have h3 : StronglyMeasurable[B.filt (clampT T j).1.toNNReal]
      (fun ω => X (clampT T j).1.toNNReal ω - B.ξ ω) := hX.2.2.1.1.stronglyAdapted _
  have h4 : Measurable[B.filt i] B.ξ :=
    Measurable.mono (comap_measurable B.ξ) (le_sup_of_le_left le_sup_left) le_rfl
  exact (h3.mono (B.filt.mono hle)).measurable.add h4

theorem comp_Xp (hS : Standing B A ψ σ b f g X Xp) {β : Type*} [TopologicalSpace β]
    {u : ℝ≥0 → Path d T → β} (hu : IsStronglyProgressive (pathFilt d T) u) :
    IsStronglyProgressive B.filt (fun t ω => u t (Xp ω)) := by
  intro i
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (B.filt i),
      Subtype.instMeasurableSpace.prod (pathFilt d T i)]
      (fun p : Set.Iic i × Ω => (p.1, Xp p.2)) :=
    MFGLib.mpair
      (@measurable_fst _ _ _ (B.filt i))
      ((Xp_adapted hS i).comp (@measurable_snd _ _ _ (B.filt i)))
  exact (hu i).comp_measurable h1

theorem ham_prog (hS : Standing B A ψ σ b f g X Xp) (μ : Ppsi ψ) (q : PA A) (a : EA)
    {Z : ℝ≥0 → Ω → Fin d → ℝ} (hZ : IsStronglyProgressive B.filt Z) :
    IsStronglyProgressive B.filt (fun t ω => ham σ b f t (Xp ω) μ q (Z t ω) a) := by
  intro i
  have h1 := comp_Xp hS (hS.2.2.2.1.1 μ q a) i
  have h2 := comp_Xp hS (hS.2.1.2.2.2.1 μ a) i
  have h3 := comp_Xp hS hS.2.1.2.2.1 i
  have h4 := inv_mulVec_meas h3 h2
  have h5 : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 ⬝ᵥ p.2) := by
    simp only [dotProduct]; fun_prop
  exact h1.add (h5.comp_stronglyMeasurable ((hZ i).prodMk h4))

theorem ham_cont_sub (hS : Standing B A ψ σ b f g X Xp) (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ)
    (q : PA A) (z : Fin d → ℝ) : Continuous (fun a : A => ham σ b f t x μ q z a) :=
  continuousOn_iff_continuous_domRestrict.1 (MFGH.ham_contOn hS t x μ q z)

theorem Ham_eq (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) (t : ℝ≥0) (x : Path d T)
    (μ : Ppsi ψ) (q : PA A) (z : Fin d → ℝ) :
    Ham σ b f t x μ q z = - ⨅ a : A, - ham σ b f t x μ q z a := by
  haveI : Nonempty A := hA.to_subtype
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hS.2.1.1
  obtain ⟨a, ha, h1, h2⟩ := hS.2.1.1.exists_sSup_image_eq_and_ge hA (MFGH.ham_contOn hS t x μ q z)
  rw [Ham, h1]
  have hb : BddBelow (Set.range fun a : A => - ham σ b f t x μ q z a) :=
    (isCompact_range (ham_cont_sub hS t x μ q z).neg).bddBelow
  have : (⨅ a : A, - ham σ b f t x μ q z a) = - ham σ b f t x μ q z a := by
    apply le_antisymm
    · exact ciInf_le hb ⟨a, ha⟩
    · exact le_ciInf fun c => neg_le_neg (h2 c c.2)
  rw [this, neg_neg]

theorem Ham_prog (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) (μ : Ppsi ψ) (q : PA A)
    {Z : ℝ≥0 → Ω → Fin d → ℝ} (hZ : IsStronglyProgressive B.filt Z) :
    IsStronglyProgressive B.filt (fun t ω => Ham σ b f t (Xp ω) μ q (Z t ω)) := by
  haveI : Nonempty A := hA.to_subtype
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hS.2.1.1
  intro i
  simp_rw [Ham_eq hS hA]
  refine Measurable.stronglyMeasurable (Measurable.neg ?_)
  exact meas_iInf (fun p => (ham_cont_sub hS _ _ _ _ _).neg)
    fun a => ((ham_prog hS μ q a hZ) i).measurable.neg

theorem mem_Amax_iff (hS : Standing B A ψ σ b f g X Xp) (t : ℝ≥0) (x : Path d T)
    (μ : Ppsi ψ) (q : PA A) (z : Fin d → ℝ) (a : EA) :
    a ∈ Amax σ b f t x μ q z ↔ a ∈ A ∧ ∀ c ∈ A, ham σ b f t x μ q z c ≤ ham σ b f t x μ q z a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    rw [h2, Ham]
    exact le_csSup (hS.2.1.1.image_of_continuousOn (MFGH.ham_contOn hS t x μ q z)).bddAbove
      ⟨c, hc, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, le_antisymm ?_ ?_⟩
    · exact le_csSup (hS.2.1.1.image_of_continuousOn (MFGH.ham_contOn hS t x μ q z)).bddAbove
        ⟨a, h1, rfl⟩
    · exact csSup_le ⟨_, a, h1, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact h2 c hc)

theorem val_prog (hA : IsCompact A) {α : ℝ≥0 → Ω → A}
    (h : ∀ i, Measurable[Subtype.instMeasurableSpace.prod (B.filt i)]
      (fun p : Set.Iic i × Ω => α p.1 p.2)) :
    IsStronglyProgressive B.filt (fun t ω => (α t ω : EA)) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA
  haveI : SecondCountableTopology A := inferInstance
  intro i
  exact continuous_subtype_val.comp_stronglyMeasurable (h i).stronglyMeasurable

/-- A progressive selection of maximizers of the Hamiltonian. -/
theorem exists_opt_control (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) (μ : Ppsi ψ)
    (q : PA A) {Z : ℝ≥0 → Ω → Fin d → ℝ} (hZ : IsStronglyProgressive B.filt Z) :
    ∃ α : ℝ≥0 → Ω → EA, IsAdmissible B A α ∧
      ∀ t ω, α t ω ∈ Amax σ b f t (Xp ω) μ q (Z t ω) := by
  haveI : Nonempty A := hA.to_subtype
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hS.2.1.1
  obtain ⟨S, hS1, hS2⟩ := exists_selection A
  refine ⟨fun t ω => (S (fun a : A => - ham σ b f t (Xp ω) μ q (Z t ω) a) : EA), ⟨?_, ?_⟩, ?_⟩
  · refine val_prog hS.2.1.1 fun i => ?_
    exact hS2 _ (fun (p : Set.Iic i × Ω) (a : A) => - ham σ b f p.1 (Xp p.2) μ q (Z p.1 p.2) a)
      (fun p => (ham_cont_sub hS _ _ _ _ _).neg) fun a => ((ham_prog hS μ q a hZ) i).measurable.neg
  · intro t ω; exact Subtype.coe_prop _
  · intro t ω
    rw [mem_Amax_iff hS]
    refine ⟨Subtype.coe_prop _, fun c hc => ?_⟩
    have := hS1 _ (ham_cont_sub hS t (Xp ω) μ q (Z t ω)).neg ⟨c, hc⟩
    exact neg_le_neg_iff.1 this

/-- A progressive selection of the maximizer nearest to a given control. -/
theorem exists_near_control (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) (μ : Ppsi ψ)
    (q : PA A) {Z : ℝ≥0 → Ω → Fin d → ℝ} (hZ : IsStronglyProgressive B.filt Z)
    {β : ℝ≥0 → Ω → EA} (hβ : IsAdmissible B A β) :
    ∃ α : ℝ≥0 → Ω → EA, IsAdmissible B A α ∧
      ∀ t ω, α t ω ∈ Amax σ b f t (Xp ω) μ q (Z t ω) ∧
        ∀ c ∈ Amax σ b f t (Xp ω) μ q (Z t ω), dist (β t ω) (α t ω) ≤ dist (β t ω) c := by
  haveI : Nonempty A := hA.to_subtype
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hS.2.1.1
  obtain ⟨S, hS1, hS2⟩ := exists_near_selection A
  let G : ℝ≥0 → Ω → A → ℝ := fun t ω a =>
    Ham σ b f t (Xp ω) μ q (Z t ω) - ham σ b f t (Xp ω) μ q (Z t ω) a
  have hGc : ∀ t ω, Continuous (G t ω) := fun t ω =>
    continuous_const.sub (ham_cont_sub hS _ _ _ _ _)
  have hG0 : ∀ t ω a, 0 ≤ G t ω a := fun t ω a => sub_nonneg.2
    (le_csSup (hS.2.1.1.image_of_continuousOn (MFGH.ham_contOn hS _ _ _ _ _)).bddAbove
      ⟨a, a.2, rfl⟩)
  have hGz : ∀ t ω (a : A), G t ω a = 0 ↔ (a : EA) ∈ Amax σ b f t (Xp ω) μ q (Z t ω) := by
    intro t ω a
    constructor
    · intro h; exact ⟨a.2, (sub_eq_zero.1 h).symm⟩
    · intro h; exact sub_eq_zero.2 h.2.symm
  have hex : ∀ t ω, ∃ a, G t ω a = 0 := by
    intro t ω
    obtain ⟨a, ha, h1, h2⟩ := hS.2.1.1.exists_sSup_image_eq_and_ge hA
      (MFGH.ham_contOn hS t (Xp ω) μ q (Z t ω))
    exact ⟨⟨a, ha⟩, (hGz t ω _).2 ⟨ha, h1.symm⟩⟩
  let β' : ℝ≥0 → Ω → A := fun t ω => ⟨β t ω, hβ.2 t ω⟩
  have key := fun t ω => hS1 (G t ω) (hGc t ω) (hG0 t ω) (hex t ω) (β' t ω)
  refine ⟨fun t ω => (S (G t ω) (β' t ω) : EA), ⟨?_, fun t ω => Subtype.coe_prop _⟩, ?_⟩
  · refine val_prog hS.2.1.1 fun i => ?_
    refine hS2 _ (fun (p : Set.Iic i × Ω) => G p.1 p.2) (fun p => β' p.1 p.2) (fun p => hGc _ _)
      (fun a => ?_) ?_
    · exact ((Ham_prog hS hA μ q hZ) i).measurable.sub ((ham_prog hS μ q a hZ) i).measurable
    · exact ((hβ.1 i).measurable).subtype_mk
  · intro t ω
    refine ⟨(hGz t ω _).1 (key t ω).1, fun c hc => ?_⟩
    exact (key t ω).2 ⟨c, hc.1⟩ ((hGz t ω _).2 hc)

end Process

end MFGS

namespace MFGB

open WeakMFG.Existence Peng1990.SMP MFGLib

section Analysis

theorem esq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  norm_cast
  rw [← mul_add]
  exact add_sq_le

theorem esq3 (a b c : ℝ≥0∞) : (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * c ^ 2 := by
  calc (a + b + c) ^ 2 ≤ 2 * (a + b) ^ 2 + 2 * c ^ 2 := esq_add_le _ _
    _ ≤ 2 * (2 * a ^ 2 + 2 * b ^ 2) + 2 * c ^ 2 := by gcongr; exact esq_add_le _ _
    _ = 4 * a ^ 2 + 4 * b ^ 2 + 2 * c ^ 2 := by ring

theorem cs_enorm {S : Set ℝ} {h : ℝ≥0∞} (hS : volume S ≤ h) (g : ℝ → ℝ) :
    ‖∫ s in S, g s‖ₑ ^ 2 ≤ h * ∫⁻ s in S, ‖g s‖ₑ ^ 2 := by
  by_cases hg : AEStronglyMeasurable g (volume.restrict S)
  · have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hg
    have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 := by norm_num
    rw [e, eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at h1
    have h2 := (enorm_integral_le_lintegral_enorm (μ := volume.restrict S) g).trans h1
    calc ‖∫ s in S, g s‖ₑ ^ 2 ≤ (eLpNorm g 2 (volume.restrict S) * volume S ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left' h2 2
      _ = volume S * ∫⁻ s in S, ‖g s‖ₑ ^ 2 := by
          rw [lsq_eq, mul_pow, ← ENNReal.rpow_natCast (volume S ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
            mul_comm]
          norm_num
      _ ≤ _ := by gcongr
  · rw [integral_non_aestronglyMeasurable hg]; simp

theorem pyth {α : Type*} [MeasurableSpace α] {μ : Measure α} {X M : α → ℝ} (hX : MemLp X 2 μ)
    (hM : MemLp M 2 μ) (h0 : ∫ x, X x * M x ∂μ = 0) :
    ∫⁻ x, ‖X x + M x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖X x‖ₑ ^ 2 ∂μ + ∫⁻ x, ‖M x‖ₑ ^ 2 ∂μ := by
  have hXM : MemLp (fun x => X x + M x) 2 μ := hX.add hM
  have hi : Integrable (fun x => X x * M x) μ := (MFGLib.imul hX hM)
  rw [ofReal_integral_sq hXM, ofReal_integral_sq hX, ofReal_integral_sq hM,
    ← ENNReal.ofReal_add (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)]
  congr 1
  have e : (fun x => (X x + M x) ^ 2) = fun x => (X x ^ 2 + M x ^ 2) + 2 * (X x * M x) := by
    funext x; ring
  rw [e, integral_add (iadd hX.integrable_sq hM.integrable_sq) (hi.const_mul 2),
    integral_add hX.integrable_sq hM.integrable_sq, integral_const_mul, h0]
  ring

theorem meas_eval {K : Type*} [TopologicalSpace K] [HasOuterApproxClosed K] [MeasurableSpace K]
    [BorelSpace K] {P : Type*} [MeasurableSpace P] {ν : P → ProbabilityMeasure K}
    (h : @Measurable _ _ _ (borel (ProbabilityMeasure K)) ν) :
    Measurable (fun p => (ν p : Measure K)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := {s | IsClosed s})
    ((BorelSpace.measurable_eq (α := K)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed ?_
  intro s hs
  have hs' : IsClosed s := hs
  refine measurable_of_tendsto_metrizable (f := fun n p => ∫⁻ x, hs'.apprSeq n x ∂(ν p : Measure K))
    (fun n => ?_) (tendsto_pi_nhds.2 fun p => HasOuterApproxClosed.tendsto_lintegral_apprSeq hs' _)
  have hc : Continuous (fun μ : ProbabilityMeasure K => ∫⁻ x, hs'.apprSeq n x ∂(μ : Measure K)) :=
    continuous_iff_continuousAt.2 fun μ =>
      ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 tendsto_id (hs'.apprSeq n)
  letI : MeasurableSpace (ProbabilityMeasure K) := borel _
  haveI : BorelSpace (ProbabilityMeasure K) := ⟨rfl⟩
  exact hc.measurable.comp h

theorem int_meas {K : Type*} [MeasurableSpace K] {P : Type*} [MeasurableSpace P] {ρ : P → Measure K}
    (hρ : Measurable ρ) [hp : ∀ p, IsProbabilityMeasure (ρ p)] {F : P × K → ℝ}
    (hF : StronglyMeasurable F) : StronglyMeasurable (fun p => ∫ q, F (p, q) ∂(ρ p)) := by
  let κ : Kernel P K := ⟨ρ, hρ⟩
  haveI : IsMarkovKernel κ := ⟨fun p => hp p⟩
  exact hF.integral_kernel_prod_right' (κ := κ)

theorem int_prob_le {K : Type*} [MeasurableSpace K] {ρ : Measure K} [IsProbabilityMeasure ρ]
    {G : K → ℝ} {c : ℝ} (h : ∀ q, |G q| ≤ c) : ‖∫ q, G q ∂ρ‖ ≤ c := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (C := c) (ae_of_all _ fun q => (Real.norm_eq_abs (G q)).le.trans (h q))
  simpa using this

/-- Stable convergence tested against dominated Carathéodory functions. -/
theorem stable_unbdd {K : Type*} [TopologicalSpace K] [MeasurableSpace K] {T : ℝ≥0}
    {νn : ℕ → ℝ≥0 → Measure K} {ν : ℝ≥0 → Measure K} (hνn : ∀ n, Measurable (νn n))
    (hν : Measurable ν) [∀ n s, IsProbabilityMeasure (νn n s)] [∀ s, IsProbabilityMeasure (ν s)]
    (hst : ∀ φ : ℝ≥0 → K → ℝ, Measurable (Function.uncurry φ) → (∃ C, ∀ t q, |φ t q| ≤ C) →
      (∀ t, Continuous (φ t)) →
      Tendsto (fun n => ∫ t in Set.Icc (0 : ℝ) T, ∫ q, φ t.toNNReal q ∂(νn n t.toNNReal)) atTop
        (𝓝 (∫ t in Set.Icc (0 : ℝ) T, ∫ q, φ t.toNNReal q ∂(ν t.toNNReal))))
    {g : ℝ≥0 → K → ℝ} (hgm : StronglyMeasurable (Function.uncurry g)) (hgc : ∀ t, Continuous (g t))
    {b : ℝ≥0 → ℝ} (hbm : Measurable b) (hb0 : ∀ t, 0 ≤ b t) (hb : ∀ t q, |g t q| ≤ b t)
    (hbi : Integrable (fun s : ℝ => b s.toNNReal) (volume.restrict (Set.Icc (0 : ℝ) T))) :
    Tendsto (fun n => ∫ t in Set.Icc (0 : ℝ) T, ∫ q, g t.toNNReal q ∂(νn n t.toNNReal)) atTop
        (𝓝 (∫ t in Set.Icc (0 : ℝ) T, ∫ q, g t.toNNReal q ∂(ν t.toNNReal))) := by
  set φ : ℕ → ℝ≥0 → K → ℝ := fun N t q => if b t ≤ N then g t q else 0 with hφ
  set r : ℕ → ℝ → ℝ := fun N s => if b s.toNNReal ≤ N then 0 else b s.toNNReal with hr
  have hbm' : Measurable (fun s : ℝ => b s.toNNReal) := hbm.comp measurable_real_toNNReal
  have hrm : ∀ N, Measurable (r N) := fun N =>
    Measurable.ite (measurableSet_le hbm' measurable_const) measurable_const hbm'
  have hr0 : ∀ N s, ‖r N s‖ ≤ b s.toNNReal := by
    intro N s
    simp only [hr]
    split_ifs
    · simpa using hb0 _
    · rw [Real.norm_of_nonneg (hb0 _)]
  have hri : ∀ N, Integrable (r N) (volume.restrict (Set.Icc (0 : ℝ) T)) := fun N =>
    hbi.mono' (hrm N).aestronglyMeasurable (ae_of_all _ (hr0 N))
  have hrlim : Tendsto (fun N => ∫ s in Set.Icc (0 : ℝ) T, r N s) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := r) (f := fun _ => (0 : ℝ))
      (μ := volume.restrict (Set.Icc (0 : ℝ) T)) (fun s => b s.toNNReal)
      (fun N => (hrm N).aestronglyMeasurable) hbi (fun N => ae_of_all _ (hr0 N))
      (ae_of_all _ fun s => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈b s.toNNReal⌉₊] with N hN
        have : b s.toNNReal ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
        simp only [hr, this, if_true])
    simpa using this
  have hφm : ∀ N, StronglyMeasurable (Function.uncurry (φ N)) := by
    intro N
    have hs : MeasurableSet {p : ℝ≥0 × K | b p.1 ≤ N} :=
      measurableSet_le (hbm.comp measurable_fst) measurable_const
    have : StronglyMeasurable (fun p : ℝ≥0 × K => if b p.1 ≤ N then Function.uncurry g p else 0) :=
      StronglyMeasurable.ite hs hgm stronglyMeasurable_const
    exact this
  have hφb : ∀ N t q, |φ N t q| ≤ b t := by
    intro N t q
    simp only [hφ]
    split_ifs
    · exact hb t q
    · simpa using hb0 t
  have err : ∀ (ρ : ℝ≥0 → Measure K), Measurable ρ → (∀ s, IsProbabilityMeasure (ρ s)) → ∀ N,
      |(∫ t in Set.Icc (0 : ℝ) T, ∫ q, g t.toNNReal q ∂(ρ t.toNNReal)) -
        ∫ t in Set.Icc (0 : ℝ) T, ∫ q, φ N t.toNNReal q ∂(ρ t.toNNReal)| ≤
        ∫ s in Set.Icc (0 : ℝ) T, r N s := by
    intro ρ hρ hp N
    have m1 : ∀ G : ℝ≥0 → K → ℝ, StronglyMeasurable (Function.uncurry G) →
        StronglyMeasurable (fun s : ℝ => ∫ q, G s.toNNReal q ∂(ρ s.toNNReal)) := fun G hG =>
      (int_meas hρ hG).comp_measurable measurable_real_toNNReal
    have i1 : ∀ G : ℝ≥0 → K → ℝ, StronglyMeasurable (Function.uncurry G) →
        (∀ t q, |G t q| ≤ b t) → Integrable (fun s : ℝ => ∫ q, G s.toNNReal q ∂(ρ s.toNNReal))
          (volume.restrict (Set.Icc (0 : ℝ) T)) := fun G hG hGb =>
      hbi.mono' (m1 G hG).aestronglyMeasurable (ae_of_all _ fun s => int_prob_le (hGb _))
    rw [← integral_sub (i1 g hgm hb) (i1 (φ N) (hφm N) (hφb N)), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hri N) (ae_of_all _ fun s => ?_)
    by_cases h : b s.toNNReal ≤ N
    · simp [hφ, hr, h]
    · simp only [hφ, hr, h, if_false, integral_zero, sub_zero]
      exact int_prob_le (hb _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (hrlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  have h1 := hst (φ N) (hφm N).measurable ⟨N, fun t q => by
    simp only [hφ]
    split_ifs with h
    · exact (hb t q).trans h
    · simp⟩ (fun t => by
      simp only [hφ]
      by_cases h : b t ≤ N
      · simp only [h, if_true]; exact hgc t
      · simp only [h, if_false]; exact continuous_const)
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)] with n hn
  have e1 := err (νn n) (hνn n) (fun s => inferInstance) N
  have e2 := err ν hν (fun s => inferInstance) N
  rw [Real.dist_eq, abs_lt] at hn ⊢
  rw [abs_le] at e1 e2
  constructor <;> linarith [hn.1, hn.2, e1.1, e1.2, e2.1, e2.2]

end Analysis

section HamEst

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

theorem unif_Ham (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (t : ℝ≥0)
    (x : Path d T) {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (z : Fin d → ℝ)
    (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (h1 : Tendsto μn atTop (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q : PA A, |Ham σ b f t x (μn n) q z - Ham σ b f t x μ q z| < ε := by
  by_contra hcon
  obtain ⟨u, hu, hu2⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hcon)
  push Not at hu2
  choose q hq using hu2
  haveI := MFGH.PA_metrizable (A := A) hS.2.1.1
  haveI := MFGH.PA_compact (A := A) hS.2.1.1
  obtain ⟨q0, v, hv, hlim⟩ := CompactSpace.tendsto_subseq q
  have e1 := MFGH.Ham_seq hS hE t x (fun k => hμn (u (v k))) hμ
    (h1.comp (hu.tendsto_atTop.comp hv.tendsto_atTop)) hlim (tendsto_const_nhds (x := z))
  have e2 := MFGH.Ham_seq hS hE t x (μn := fun _ => μ) (fun _ => hμ) hμ tendsto_const_nhds hlim
    (tendsto_const_nhds (x := z))
  have e3 := (e1.sub e2).abs
  rw [sub_self, abs_zero] at e3
  obtain ⟨k, hk⟩ := (e3.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt.2 (hq (v k)))

theorem Ham_cont_q (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (t : ℝ≥0)
    (x : Path d T) {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp) (z : Fin d → ℝ) :
    Continuous (fun q : PA A => Ham σ b f t x μ q z) := by
  haveI := MFGH.PA_metrizable (A := A) hS.2.1.1
  refine continuous_iff_seqContinuous.2 fun qn q hq => ?_
  exact MFGH.Ham_seq hS hE t x (μn := fun _ => μ) (fun _ => hμ) hμ tendsto_const_nhds hq
    tendsto_const_nhds

theorem ham_bdd (hS : Standing B A ψ σ b f g X Xp) (t : ℝ≥0) (x : Path d T) (μ : Ppsi ψ)
    (q : PA A) (z : Fin d → ℝ) : BddAbove (ham σ b f t x μ q z '' A) :=
  (hS.2.1.1.image_of_continuousOn (MFGH.ham_contOn hS t x μ q z)).bddAbove

theorem Ham_lip (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) {t : ℝ≥0} {x : Path d T}
    {μ : Ppsi ψ} {c : ℝ} (hc : ∀ a ∈ A, ‖(σ t x)⁻¹ *ᵥ b t x μ a‖ ≤ c) (q : PA A)
    (z z' : Fin d → ℝ) :
    |Ham σ b f t x μ q z - Ham σ b f t x μ q z'| ≤ c * ∑ j, |z j - z' j| := by
  have key : ∀ z z' : Fin d → ℝ, Ham σ b f t x μ q z ≤ Ham σ b f t x μ q z' + c * ∑ j, |z j - z' j| := by
    intro z z'
    refine csSup_le (hA.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have h1 : ham σ b f t x μ q z' a ≤ Ham σ b f t x μ q z' :=
      le_csSup (ham_bdd hS t x μ q z') ⟨a, ha, rfl⟩
    have h2 : ham σ b f t x μ q z a - ham σ b f t x μ q z' a =
        ∑ j, (z j - z' j) * ((σ t x)⁻¹ *ᵥ b t x μ a) j := by
      simp only [ham, dotProduct, sub_mul, Finset.sum_sub_distrib]
      ring
    have h3 : ∑ j, (z j - z' j) * ((σ t x)⁻¹ *ᵥ b t x μ a) j ≤ c * ∑ j, |z j - z' j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ j).trans (hc a ha)) (abs_nonneg _)
    linarith
  rw [abs_le]
  have e1 := key z z'
  have e2 := key z' z
  have e3 : ∑ j, |z' j - z j| = ∑ j, |z j - z' j| :=
    Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  rw [e3] at e2
  constructor <;> linarith

theorem Ham_bd (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) {t : ℝ≥0} {x : Path d T}
    {μ : Ppsi ψ} {c F : ℝ} (hc : ∀ a ∈ A, ‖(σ t x)⁻¹ *ᵥ b t x μ a‖ ≤ c) (q : PA A)
    (hF : ∀ a ∈ A, |f t x μ q a| ≤ F) (z : Fin d → ℝ) :
    |Ham σ b f t x μ q z| ≤ F + c * ∑ j, |z j| := by
  have h1 := Ham_lip hS hA hc q z 0
  simp only [Pi.zero_apply, sub_zero] at h1
  have h0 : ∀ a, ham σ b f t x μ q 0 a = f t x μ q a := fun a => by simp [ham]
  have h2 : |Ham σ b f t x μ q 0| ≤ F := by
    obtain ⟨a, ha⟩ := hA
    rw [abs_le]
    constructor
    · refine (neg_le_of_abs_le (hF a ha)).trans ?_
      rw [← h0 a]
      exact le_csSup (ham_bdd hS t x μ q 0) ⟨a, ha, rfl⟩
    · refine csSup_le ⟨_, a, ha, rfl⟩ ?_
      rintro _ ⟨c', hc', rfl⟩
      rw [h0]
      exact le_of_abs_le (hF c' hc')
  have := abs_le.1 h1
  have h3 := abs_le.1 h2
  rw [abs_le]
  constructor <;> linarith [this.1, this.2, h3.1, h3.2]

end HamEst

end MFGB

namespace MFGB

open WeakMFG.Existence Peng1990.SMP MFGLib

section Stab

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

/-- Truncated time. -/
noncomputable def ct (T : ℝ≥0) (s : ℝ) : ℝ≥0 := min s.toNNReal T

theorem ct_le (T : ℝ≥0) (s : ℝ) : ct T s ≤ T := min_le_right _ _

theorem ct_eq {T : ℝ≥0} {s : ℝ} (hs : s ≤ T) : ct T s = s.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs)

theorem ct_meas (T : ℝ≥0) : Measurable (ct T) := measurable_real_toNNReal.min measurable_const

/-- The driver along the paths. -/
noncomputable def HH (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (Xp : Ω → Path d T) (μ : Ppsi ψ) (ν : Mflow A)
    (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (p : Ω × ℝ) : ℝ :=
  Hbar σ b f (ct T p.2) (Xp p.1) μ (ν.1 (ct T p.2)) (fun j => Z j (ct T p.2) p.1 ())

/-- The dominating function. -/
noncomputable def bb (ψ : Path d T → ℝ) (Xp : Ω → Path d T) (K R c : ℝ)
    (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (p : Ω × ℝ) : ℝ :=
  K * (ψ (Xp p.1) + R) + c * ∑ j, |Z j (ct T p.2) p.1 ()|

/-- Difference of integrands. -/
noncomputable def dz (T : ℝ≥0) (Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (l : Fin d) (p : Ω × ℝ) : ℝ :=
  Z' l (ct T p.2) p.1 () - Z l (ct T p.2) p.1 ()

theorem en_le {a b : ℝ} (h : |a| ≤ b) : ‖a‖ₑ ≤ ‖b‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self b))

theorem en_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem Zv_prog {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    IsStronglyProgressive B.filt (fun s ω (j : Fin d) => Z j s ω ()) := by
  intro i
  exact Measurable.stronglyMeasurable (mpi fun j => ((hZ j).1 i).measurable)

theorem Z_ct_sm {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) (j : Fin d) :
    StronglyMeasurable (fun p : Ω × ℝ => Z j (ct T p.2) p.1 ()) := prog_ext (hZ j).1 T

theorem Z_ct_memLp {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) (j : Fin d) :
    MemLp (fun p : Ω × ℝ => Z j (ct T p.2) p.1 ()) 2
      (B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  haveI := B.isProb
  refine (L2F_lsq B (hZ j) measurableSet_Icc subset_rfl).ae_eq ?_
  filter_upwards [ae_mem_S (P := B.P) (S := Set.Icc (0 : ℝ) T) measurableSet_Icc] with p hp
  rw [ct_eq hp.2]

theorem dz_sm {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ' : ∀ j, L2F B.filt B.P T (fun s ω => Z' j s ω ()))
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) (l : Fin d) :
    StronglyMeasurable (dz T Z' Z l) := (Z_ct_sm hZ' l).sub (Z_ct_sm hZ l)

theorem dz_fin {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ' : ∀ j, L2F B.filt B.P T (fun s ω => Z' j s ω ()))
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) (l : Fin d) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ∫⁻ s in S, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P < ⊤ := by
  haveI := B.isProb
  have h := lsq_lt_top ((Z_ct_memLp hZ' l).sub (Z_ct_memLp hZ l))
  have hm : Measurable (fun p : Ω × ℝ => ‖dz T Z' Z l p‖ₑ ^ 2) :=
    (dz_sm hZ' hZ l).measurable.enorm.pow_const 2
  have h2 : ∫⁻ p, ‖dz T Z' Z l p‖ₑ ^ 2 ∂(B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) < ⊤ := h
  rw [lintegral_prod _ hm.aemeasurable] at h2
  exact (lintegral_mono fun ω => lintegral_mono_set hS).trans_lt h2

theorem Ham_joint (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    StronglyMeasurable (fun p : (Ω × ℝ) × PA A =>
      Ham σ b f (ct T p.1.2) (Xp p.1.1) μ p.2 (fun j => Z j (ct T p.1.2) p.1.1 ())) := by
  haveI := MFGH.PA_metrizable (A := A) hS.2.1.1
  haveI := MFGH.PA_compact (A := A) hS.2.1.1
  letI := TopologicalSpace.metrizableSpaceMetric (PA A)
  haveI : SecondCountableTopology (PA A) := inferInstance
  have h1 : StronglyMeasurable (Function.uncurry fun (q : PA A) (p : Ω × ℝ) =>
      Ham σ b f (ct T p.2) (Xp p.1) μ q (fun j => Z j (ct T p.2) p.1 ())) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun p => Ham_cont_q hS hE _ _ hμ _)
      (fun q => prog_ext (MFGS.Ham_prog hS hA μ q (Zv_prog hZ)) T)
  exact h1.comp_measurable measurable_swap

theorem flow_meas (hS : Standing B A ψ σ b f g X Xp) (ν : Mflow A) :
    Measurable (fun s : ℝ≥0 => (ν.1 s : Measure (PA A))) := by
  haveI := MFGH.PA_metrizable (A := A) hS.2.1.1
  letI := TopologicalSpace.metrizableSpaceMetric (PA A)
  exact meas_eval ν.2

theorem HH_meas (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp) (ν : Mflow A) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    StronglyMeasurable (HH σ b f Xp μ ν Z) := by
  have hρ : Measurable (fun p : Ω × ℝ => (ν.1 (ct T p.2) : Measure (PA A))) :=
    (flow_meas hS ν).comp ((ct_meas T).comp measurable_snd)
  exact int_meas hρ (Ham_joint hS hE hA hμ hZ)

/-- The growth bound with uniform constants. -/
def GoodM (ψ : Path d T → ℝ) (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ)
    (g : Path d T → Ppsi ψ → ℝ) (K R : ℝ) (μ : Ppsi ψ) : Prop :=
  ∀ t x q, ∀ a ∈ A, |g x μ| + |f t x μ q a| ≤ K * (ψ x + R)

/-- The good event. -/
def GoodW (A : Set EA) (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)) (Xp : Ω → Path d T) (c : ℝ) (ω : Ω) : Prop :=
  ∀ t ≤ T, ∀ μ, ∀ a ∈ A, ‖(σ t (Xp ω))⁻¹ *ᵥ b t (Xp ω) μ a‖ ≤ c

theorem good_consts (hS : Standing B A ψ σ b f g X Xp) {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ}
    (h : Tendsto μn atTop (𝓝 μ)) :
    ∃ K R c : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ 0 ≤ c ∧ (∀ n, GoodM ψ f g K R (μn n)) ∧ GoodM ψ f g K R μ ∧
      ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω := by
  obtain ⟨K, hK, ρ, hρ0, hρm, h4⟩ := hS.2.2.2.2.1
  obtain ⟨c, hc⟩ := hS.2.2.1.2.2.2.2.2.2
  have hψ := hS.1
  let F : Bpsi ψ := ⟨ψ, hψ.1, 1, fun x => by
    rw [one_mul, abs_of_nonneg (zero_le_one.trans (hψ.2 x))]⟩
  have h1 : Continuous (fun (μ : Ppsi ψ) (f : Bpsi ψ) => ∫ x, f.1 x ∂μ.toMeasure) :=
    continuous_induced_dom
  have h2 : Tendsto (fun n => ∫ x, ψ x ∂(μn n).toMeasure) atTop (𝓝 (∫ x, ψ x ∂μ.toMeasure)) :=
    (((continuous_apply F).comp h1).tendsto μ).comp h
  obtain ⟨M, hM⟩ := h2.bddAbove_range
  have hMn : ∀ n, ∫ x, ψ x ∂(μn n).toMeasure ≤ M := fun n => hM ⟨n, rfl⟩
  have hMi : ∫ x, ψ x ∂μ.toMeasure ≤ M := le_of_tendsto' h2 hMn
  refine ⟨K, ρ M, max c 0, hK.le, hρ0 _, le_max_right _ _, fun n t x q a ha => ?_,
    fun t x q a ha => ?_, ?_⟩
  · exact (h4 t x _ q a ha).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hρm (hMn n))) hK.le)
  · exact (h4 t x _ q a ha).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hρm hMi)) hK.le)
  · filter_upwards [hc] with ω hω t ht μ a ha
    exact (hω t ht μ a ha).trans (le_max_left _ _)

theorem HH_bd (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) {K R c : ℝ} {μ : Ppsi ψ}
    (hG : GoodM ψ f g K R μ) {ω : Ω} (hω : GoodW A σ b Xp c ω) (ν : Mflow A)
    (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (s : ℝ) :
    |HH σ b f Xp μ ν Z (ω, s)| ≤ bb ψ Xp K R c Z (ω, s) :=
  int_prob_le fun q => Ham_bd hS hA (hω _ (ct_le T s) μ) q
    (fun a ha => (le_add_of_nonneg_left (abs_nonneg _)).trans (hG _ _ q a ha)) _

theorem Ham_int (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R c : ℝ} {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp)
    (hG : GoodM ψ f g K R μ) {ω : Ω} (hω : GoodW A σ b Xp c ω) (ρ : ProbabilityMeasure (PA A))
    {t : ℝ≥0} (ht : t ≤ T) (z : Fin d → ℝ) :
    Integrable (fun q => Ham σ b f t (Xp ω) μ q z) (ρ : Measure (PA A)) :=
  Integrable.of_bound (Ham_cont_q hS hE t (Xp ω) hμ z).aestronglyMeasurable
    (K * (ψ (Xp ω) + R) + c * ∑ j, |z j|) (ae_of_all _ fun q =>
      Ham_bd hS hA (hω _ ht μ) q
        (fun a ha => (le_add_of_nonneg_left (abs_nonneg _)).trans (hG _ _ q a ha)) _)

theorem HH_lip (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R c : ℝ} {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp)
    (hG : GoodM ψ f g K R μ) {ω : Ω} (hω : GoodW A σ b Xp c ω) (ν : Mflow A)
    (Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (s : ℝ) :
    |HH σ b f Xp μ ν Z' (ω, s) - HH σ b f Xp μ ν Z (ω, s)| ≤ c * ∑ l, |dz T Z' Z l (ω, s)| := by
  have h1 := Ham_int hS hE hA hμ hG hω (ν.1 (ct T s)) (ct_le T s) (fun j => Z' j (ct T s) ω ())
  have h2 := Ham_int hS hE hA hμ hG hω (ν.1 (ct T s)) (ct_le T s) (fun j => Z j (ct T s) ω ())
  have h3 : HH σ b f Xp μ ν Z' (ω, s) - HH σ b f Xp μ ν Z (ω, s) =
      ∫ q, (Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z' j (ct T s) ω ()) -
        Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ())) ∂(ν.1 (ct T s) : Measure (PA A)) :=
    (integral_sub h1 h2).symm
  rw [h3]
  exact int_prob_le fun q => Ham_lip hS hA (hω _ (ct_le T s) μ) q _ _

theorem bb_sm (hS : Standing B A ψ σ b f g X Xp) (K R c : ℝ) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    Measurable (bb ψ Xp K R c Z) := by
  have h1 : Measurable (fun p : Ω × ℝ => ψ (Xp p.1)) :=
    hS.1.1.comp (hS.2.2.1.2.1.comp measurable_fst)
  refine ((h1.add_const R).const_mul K).add (Measurable.const_mul ?_ c)
  exact Finset.measurable_fun_sum _ fun j _ => (Z_ct_sm hZ j).measurable.norm

theorem psi_memLp (hS : Standing B A ψ σ b f g X Xp) : MemLp (fun ω => ψ (Xp ω)) 2 B.P := by
  refine memLp_two_of_lsq (hS.1.1.comp hS.2.2.1.2.1).aestronglyMeasurable ?_
  refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hS.2.2.1.2.2.2.2.1
  rw [Real.enorm_eq_ofReal (zero_le_one.trans (hS.1.2 _))]

theorem bb_memLp (hS : Standing B A ψ σ b f g X Xp) (K R c : ℝ) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    MemLp (bb ψ Xp K R c Z) 2 (B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  haveI := B.isProb
  have h1 : MemLp (fun ω => K * (ψ (Xp ω) + R)) 2 B.P :=
    ((psi_memLp hS).add (memLp_const R)).const_mul K
  have h2 := h1.comp_fst (volume.restrict (Set.Icc (0 : ℝ) T))
  exact h2.add ((memLp_finsetSum _ fun j _ => (Z_ct_memLp hZ j).norm).const_mul c)

theorem bb_int (hS : Standing B A ψ σ b f g X Xp) (K R c : ℝ) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    ∀ᵐ ω ∂B.P, Integrable (fun s => bb ψ Xp K R c Z (ω, s)) (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  haveI := B.isProb
  exact ((bb_memLp hS K R c hZ).integrable (by norm_num)).prod_right_ae

theorem HH_int (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R c : ℝ} {μ : Ppsi ψ} (hμ : μ ∈ Qset B A σ b Xp)
    (hG : GoodM ψ f g K R μ) {ω : Ω} (hω : GoodW A σ b Xp c ω) (ν : Mflow A)
    {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ} (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ()))
    (hi : Integrable (fun s => bb ψ Xp K R c Z (ω, s)) (volume.restrict (Set.Icc (0 : ℝ) T)))
    {S : Set ℝ} (hST : S ⊆ Set.Icc (0 : ℝ) T) :
    Integrable (fun s => HH σ b f Xp μ ν Z (ω, s)) (volume.restrict S) :=
  (hi.mono_measure (Measure.restrict_mono hST le_rfl)).mono'
    ((HH_meas hS hE hA hμ ν hZ).comp_measurable measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun s => HH_bd hS hA hG hω ν Z s)

theorem Ioc_sub {t u : ℝ≥0} (huT : u ≤ T) : Set.Ioc (t : ℝ) u ⊆ Set.Icc (0 : ℝ) T := fun s hs =>
  ⟨t.2.trans hs.1.le, hs.2.trans (by exact_mod_cast huT)⟩

/-- The drivers converge in mean square when only `(μⁿ, νⁿ)` vary. -/
theorem D_conv (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R c : ℝ} {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (hμn : ∀ n, μn n ∈ Qset B A σ b Xp)
    (hμ : μ ∈ Qset B A σ b Xp) (hμc : Tendsto μn atTop (𝓝 μ))
    (hGn : ∀ n, GoodM ψ f g K R (μn n)) (hG : GoodM ψ f g K R μ)
    (hgood : ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω)
    {νn : ℕ → Mflow A} {ν : Mflow A} (hν : StableTendsto T νn ν)
    {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ} (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ()))
    {t u : ℝ≥0} (htu : t ≤ u) (huT : u ≤ T) :
    Tendsto (fun n => ∫⁻ ω, ‖∫ s in Set.Ioc (t : ℝ) u,
      (HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
  haveI := B.isProb
  have hsub := Ioc_sub (T := T) (t := t) huT
  have hvol : volume (Set.Ioc (t : ℝ) u) ≤ ENNReal.ofReal T := by
    rw [Real.volume_Ioc]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (u : ℝ) ≤ T := by exact_mod_cast huT
    have h2 := t.2
    linarith [NNReal.coe_nonneg t]
  have hbbm : Measurable (fun p : Ω × ℝ => ‖2 * bb ψ Xp K R c Z p‖ₑ ^ 2) :=
    ((bb_sm hS K R c hZ).const_mul 2).enorm.pow_const 2
  have hmain := tendsto_lintegral_of_dominated_convergence' (μ := B.P)
    (F := fun n ω => ‖∫ s in Set.Ioc (t : ℝ) u,
      (HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))‖ₑ ^ 2) (f := fun _ => 0)
    (fun ω => ENNReal.ofReal T * ∫⁻ s in Set.Icc (0 : ℝ) T, ‖2 * bb ψ Xp K R c Z (ω, s)‖ₑ ^ 2)
    ?_ ?_ ?_ ?_
  · simpa using hmain
  · intro n
    exact ((((HH_meas hS hE hA (hμn n) (νn n) hZ).sub
      (HH_meas hS hE hA hμ ν hZ)).integral_prod_right'
        (ν := volume.restrict (Set.Ioc (t : ℝ) u))).measurable.enorm.pow_const 2).aemeasurable
  · intro n
    filter_upwards [hgood] with ω hω
    refine (cs_enorm hvol _).trans ?_
    refine mul_le_mul_right ?_ _
    refine (lintegral_mono_set hsub).trans (lintegral_mono fun s => ?_)
    refine pow_le_pow_left' (en_le ?_) 2
    have h1 := HH_bd hS hA (hGn n) hω (νn n) Z s
    have h2 := HH_bd hS hA hG hω ν Z s
    exact (abs_sub _ _).trans (by linarith)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have h := lsq_lt_top ((bb_memLp hS K R c hZ).const_mul 2)
    rw [lintegral_prod _ hbbm.aemeasurable] at h
    exact h.ne
  · filter_upwards [hgood, bb_int hS K R c hZ] with ω hω hi
    suffices h : Tendsto (fun n => ∫ s in Set.Ioc (t : ℝ) u,
        (HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))) atTop (𝓝 0) by
      have h2 : Continuous (fun x : ℝ => ‖x‖ₑ ^ 2) := (ENNReal.continuous_pow 2).comp continuous_enorm
      have h3 := (h2.tendsto 0).comp h
      simpa [Function.comp_def] using h3
    have hi' := hi.mono_measure (Measure.restrict_mono hsub le_rfl)
    have i1 : ∀ n, Integrable (fun s => HH σ b f Xp (μn n) (νn n) Z (ω, s))
        (volume.restrict (Set.Ioc (t : ℝ) u)) := fun n =>
      HH_int hS hE hA (hμn n) (hGn n) hω (νn n) hZ hi hsub
    have i2 : ∀ ρ : Mflow A, Integrable (fun s => HH σ b f Xp μ ρ Z (ω, s))
        (volume.restrict (Set.Ioc (t : ℝ) u)) := fun ρ => HH_int hS hE hA hμ hG hω ρ hZ hi hsub
    have ha : Tendsto (fun n => ∫ s in Set.Ioc (t : ℝ) u,
        (HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ (νn n) Z (ω, s))) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (t : ℝ) u))
        (F := fun n s => HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ (νn n) Z (ω, s))
        (f := fun _ => (0 : ℝ)) (fun s => 2 * bb ψ Xp K R c Z (ω, s))
        (fun n => ((i1 n).sub (i2 (νn n))).1) (hi'.const_mul 2)
        (fun n => ae_of_all _ fun s => by
          have h1 := HH_bd hS hA (hGn n) hω (νn n) Z s
          have h2 := HH_bd hS hA hG hω (νn n) Z s
          exact (abs_sub _ _).trans (by linarith)) (ae_of_all _ fun s => by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [unif_Ham hS hE (ct T s) (Xp ω) (fun j => Z j (ct T s) ω ()) hμn hμ hμc
            (half_pos hε)] with n hn
          rw [Real.dist_eq, sub_zero]
          have h3 : HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ (νn n) Z (ω, s) =
            ∫ q, (Ham σ b f (ct T s) (Xp ω) (μn n) q (fun j => Z j (ct T s) ω ()) -
              Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()))
                ∂((νn n).1 (ct T s) : Measure (PA A)) :=
            (integral_sub (Ham_int hS hE hA (hμn n) (hGn n) hω _ (ct_le T s) _)
              (Ham_int hS hE hA hμ hG hω _ (ct_le T s) _)).symm
          rw [h3]
          have h4 : |∫ q, (Ham σ b f (ct T s) (Xp ω) (μn n) q (fun j => Z j (ct T s) ω ()) -
              Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()))
                ∂((νn n).1 (ct T s) : Measure (PA A))| ≤ ε / 2 := int_prob_le fun q => (hn q).le
          linarith)
      simpa using this
    have hb : Tendsto (fun n => ∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ (νn n) Z (ω, s)) atTop
        (𝓝 (∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ ν Z (ω, s))) := by
      classical
      set G : ℝ≥0 → PA A → ℝ := fun s q => if t < s ∧ s ≤ u then
        Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()) else 0 with hGdef
      have hbb0 : ∀ s, 0 ≤ bb ψ Xp K R c Z (ω, s) := fun s =>
        (abs_nonneg _).trans (HH_bd hS hA hG hω ν Z s)
      have hGm : StronglyMeasurable (Function.uncurry G) := by
        have hs : MeasurableSet {p : ℝ≥0 × PA A | t < p.1 ∧ p.1 ≤ u} :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (msle measurable_fst _)
        have hc : Measurable (fun p : ℝ≥0 × PA A => (((ω, (p.1 : ℝ)) : Ω × ℝ), p.2)) :=
          (measurable_const.prodMk (measurable_coe_nnreal_real.comp measurable_fst)).prodMk
            measurable_snd
        exact StronglyMeasurable.ite hs ((Ham_joint hS hE hA hμ hZ).comp_measurable hc)
          stronglyMeasurable_const
      have hconv : ∀ ρ : Mflow A, ∫ s in Set.Icc (0 : ℝ) T,
          ∫ q, G s.toNNReal q ∂(ρ.1 s.toNNReal : Measure (PA A)) =
          ∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ ρ Z (ω, s) := by
        intro ρ
        have h := setIntegral_indicator (μ := volume) (s := Set.Icc (0 : ℝ) T)
          (f := fun s => HH σ b f Xp μ ρ Z (ω, s)) (measurableSet_Ioc (a := (t : ℝ)) (b := (u : ℝ)))
        rw [Set.inter_eq_right.2 hsub] at h
        rw [← h]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        have hs0 : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hs.1
        have hiff : (t < s.toNNReal ∧ s.toNNReal ≤ u) ↔ s ∈ Set.Ioc (t : ℝ) u := by
          rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, hs0]; rfl
        by_cases h : s ∈ Set.Ioc (t : ℝ) u
        · have hc := hiff.2 h
          have hct : ct T s = s.toNNReal := ct_eq hs.2
          simp only [hGdef, if_pos hc, hs0, Set.indicator_of_mem h]
          rw [HH, Hbar]
          simp only [hct]
        · have hc : ¬ (t < s.toNNReal ∧ s.toNNReal ≤ u) := fun h' => h (hiff.1 h')
          simp only [hGdef, if_neg hc, Set.indicator_of_notMem h, integral_zero]
      have := stable_unbdd (K := PA A) (T := T) (νn := fun n s => ((νn n).1 s : Measure (PA A)))
        (ν := fun s => (ν.1 s : Measure (PA A))) (fun n => flow_meas hS (νn n)) (flow_meas hS ν)
        hν (g := G) hGm (fun s => by
          by_cases hc : t < s ∧ s ≤ u
          · simp only [hGdef, if_pos hc]; exact Ham_cont_q hS hE _ _ hμ _
          · simp only [hGdef, if_neg hc]; exact continuous_const)
        (b := fun s => bb ψ Xp K R c Z (ω, (s : ℝ)))
        ((bb_sm hS K R c hZ).comp (measurable_const.prodMk measurable_coe_nnreal_real))
        (fun s => hbb0 _) (fun s q => by
          by_cases hc : t < s ∧ s ≤ u
          · simp only [hGdef, if_pos hc]
            exact Ham_bd hS hA (hω _ (ct_le T s) μ) q
              (fun a ha => (le_add_of_nonneg_left (abs_nonneg _)).trans (hG _ _ q a ha)) _
          · simp only [hGdef, if_neg hc, abs_zero]; exact hbb0 _)
        (hi.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.coe_toNNReal _ hs.1]))
      simp only [hconv] at this
      exact this
    have hc := ha.add (hb.sub_const (∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ ν Z (ω, s)))
    rw [sub_self, add_zero] at hc
    refine hc.congr fun n => ?_
    rw [integral_sub (i1 n) (i2 (νn n)), integral_sub (i1 n) (i2 ν)]
    ring

end Stab

end MFGB

namespace MFGB

open WeakMFG.Existence Peng1990.SMP MFGLib

section Stab2

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

/-- The BSDE on `[t, u]`, in scalar form. -/
theorem bsde_incr {μ : Ppsi ψ} {ν : Mflow A} {Y : ℝ≥0 → Ω → Unit → ℝ}
    {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ} (h : IsBSDE71 B σ b f g Xp μ ν Y Z) :
    (∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) ∧
    (∀ t, StronglyMeasurable[B.filt t] (fun ω => Y t ω ())) ∧
    (∀ᵐ ω ∂B.P, Y T ω () = g (Xp ω) μ) ∧
    ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ j, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) (fun s ω => Z j s ω ()) (J j)) ∧
      ∀ t u, t ≤ u → u ≤ T → ∀ᵐ ω ∂B.P,
        Y t ω () + ∑ j, (J j u ω - J j t ω) =
          Y u ω () + ∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ ν Z (ω, s) := by
  obtain ⟨hY, hZ, J, hJ, heq⟩ := h
  refine ⟨fun j => (hJ () j).1, fun t => ?_, ?_, J (), hJ (), fun t u htu huT => ?_⟩
  · exact (continuous_apply ()).comp_stronglyMeasurable (hY.1.stronglyAdapted t)
  · filter_upwards [heq T le_rfl] with ω hω
    have h1 := hω.2 ()
    rw [h1]
    simp
  · filter_upwards [heq t (htu.trans huT), heq u huT] with ω h1 h2
    obtain ⟨i1, e1⟩ := h1
    obtain ⟨i2, e2⟩ := h2
    set F : ℝ → Unit → ℝ := fun s _ => Hbar σ b f s.toNNReal (Xp ω) μ (ν.1 s.toNNReal)
      (fun j => Z j s.toNNReal ω ()) with hF
    have i1' : IntegrableOn F (Set.Icc (t : ℝ) T) := i1
    have i2' : IntegrableOn F (Set.Icc (u : ℝ) T) := i2
    have e1' := e1 ()
    have e2' := e2 ()
    have c1 : (∫ s in Set.Icc (t : ℝ) T, F s) () = ∫ s in Set.Icc (t : ℝ) T, F s () :=
      eval_integral (fun i => Integrable.eval i1' i) ()
    have c2 : (∫ s in Set.Icc (u : ℝ) T, F s) () = ∫ s in Set.Icc (u : ℝ) T, F s () :=
      eval_integral (fun i => Integrable.eval i2' i) ()
    have e1'' : Y t ω () = g (Xp ω) μ + (∫ s in Set.Icc (t : ℝ) T, F s) () -
      ∑ j, (J () j T ω - J () j t ω) := e1'
    have e2'' : Y u ω () = g (Xp ω) μ + (∫ s in Set.Icc (u : ℝ) T, F s) () -
      ∑ j, (J () j T ω - J () j u ω) := e2'
    have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
    have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
    have i1s : IntegrableOn (fun s => F s ()) (Set.Icc (t : ℝ) T) := Integrable.eval i1' ()
    have hsplit : ∫ s in Set.Icc (t : ℝ) T, F s () = (∫ s in Set.Ioc (t : ℝ) u, F s ()) +
        ∫ s in Set.Icc (u : ℝ) T, F s () := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← Set.Ioc_union_Ioc_eq_Ioc htu' huT']
      refine setIntegral_union ?_ measurableSet_Ioc ?_ ?_
      · exact Set.disjoint_left.2 fun s hs hs' => absurd hs.2 (not_le.2 hs'.1)
      · exact i1s.mono_set fun s hs => ⟨hs.1.le, hs.2.trans huT'⟩
      · exact i1s.mono_set fun s hs => ⟨htu'.trans hs.1.le, hs.2⟩
    have hHH : ∫ s in Set.Ioc (t : ℝ) u, HH σ b f Xp μ ν Z (ω, s) =
        ∫ s in Set.Ioc (t : ℝ) u, F s () := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hct : ct T s = s.toNNReal := ct_eq (hs.2.trans huT')
      simp only [HH, hF, hct]
    rw [hHH, e1'', e2'', c1, c2, hsplit]
    simp only [Finset.sum_sub_distrib]
    ring

theorem diff_iso {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ} {J' J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ' : ∀ j, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) (fun s ω => Z' j s ω ()) (J' j))
    (hJ : ∀ j, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) (fun s ω => Z j s ω ()) (J j))
    {t u : ℝ≥0} (htu : t ≤ u) (huT : u ≤ T) :
    ∫⁻ ω, ‖∑ j, ((J' j u ω - J' j t ω) - (J j u ω - J j t ω))‖ₑ ^ 2 ∂B.P =
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P := by
  classical
  have h := ito_iso B (κ := Fin d × Bool)
    (fun k => if k.2 then (fun s ω => Z' k.1 s ω ()) else (fun s ω => Z k.1 s ω ()))
    (fun k => if k.2 then J' k.1 else J k.1) (fun k => k.1)
    (fun k => by
      obtain ⟨j, b⟩ := k
      cases b
      · exact hJ j
      · exact hJ' j) (fun k => if k.2 then 1 else -1) htu huT
  have huT' : (u : ℝ) ≤ T := by exact_mod_cast huT
  refine Eq.trans (lintegral_congr fun ω => ?_) (h.trans (Finset.sum_congr rfl fun l _ =>
    lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_))
  · have e : ∑ k : Fin d × Bool, (if k.2 then (1 : ℝ) else -1) *
        ((if k.2 then J' k.1 else J k.1) u ω - (if k.2 then J' k.1 else J k.1) t ω) =
        ∑ j, ((J' j u ω - J' j t ω) - (J j u ω - J j t ω)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      ring
    simp only [e]
  · have e : ∑ k : Fin d × Bool, (if k.2 then (1 : ℝ) else -1) * (if k.1 = l then
        (if k.2 then (fun s ω => Z' k.1 s ω ()) else (fun s ω => Z k.1 s ω ())) s.toNNReal ω else 0) =
        dz T Z' Z l (ω, s) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
      · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, dz,
          ct_eq (hs.2.trans huT')]
        ring
      · intro j _ hj
        simp [hj]
      · intro h; exact absurd (Finset.mem_univ l) h
    simp only [e]

/-- One step of the stability estimate. -/
theorem step_ineq (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R c : ℝ} (hc0 : 0 ≤ c) {μ' μ : Ppsi ψ} (hμ' : μ' ∈ Qset B A σ b Xp)
    (hμ : μ ∈ Qset B A σ b Xp) (hG' : GoodM ψ f g K R μ') (hG : GoodM ψ f g K R μ)
    (hgood : ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω) {ν' ν : Mflow A}
    {Y' Y : ℝ≥0 → Ω → Unit → ℝ} {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (h' : IsBSDE71 B σ b f g Xp μ' ν' Y' Z') (h : IsBSDE71 B σ b f g Xp μ ν Y Z)
    {t u : ℝ≥0} (htu : t ≤ u) (huT : u ≤ T)
    (hu2 : MemLp (fun ω => Y' u ω () - Y u ω ()) 2 B.P)
    {κ : ℝ≥0∞} (hκ : volume (Set.Ioc (t : ℝ) u) ≤ κ)
    (hsmall : 2 * (κ * ENNReal.ofReal (c ^ 2 * d)) ≤ 2⁻¹) :
    MemLp (fun ω => Y' t ω () - Y t ω ()) 2 B.P ∧
    ∫⁻ ω, ‖Y' t ω () - Y t ω ()‖ₑ ^ 2 ∂B.P ≤
      4 * ∫⁻ ω, ‖Y' u ω () - Y u ω ()‖ₑ ^ 2 ∂B.P + 4 * ∫⁻ ω, ‖∫ s in Set.Ioc (t : ℝ) u,
        (HH σ b f Xp μ' ν' Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))‖ₑ ^ 2 ∂B.P ∧
    ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P ≤
      2 * (4 * ∫⁻ ω, ‖Y' u ω () - Y u ω ()‖ₑ ^ 2 ∂B.P + 4 * ∫⁻ ω, ‖∫ s in Set.Ioc (t : ℝ) u,
        (HH σ b f Xp μ' ν' Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))‖ₑ ^ 2 ∂B.P) := by
  haveI := B.isProb
  obtain ⟨hZ', hYm', -, J', hJ', he'⟩ := bsde_incr h'
  obtain ⟨hZ, hYm, -, J, hJ, he⟩ := bsde_incr h
  have hsub := Ioc_sub (T := T) (t := t) huT
  have htT : t ≤ T := htu.trans huT
  set M : Ω → ℝ := fun ω => ∑ j, ((J' j u ω - J' j t ω) - (J j u ω - J j t ω)) with hM
  set D : Ω → ℝ := fun ω => ∫ s in Set.Ioc (t : ℝ) u,
        (HH σ b f Xp μ' ν' Z (ω, s) - HH σ b f Xp μ ν Z (ω, s)) with hD
  set E : Ω → ℝ → ℝ := fun ω s => HH σ b f Xp μ' ν' Z' (ω, s) - HH σ b f Xp μ' ν' Z (ω, s) with hEdef
  have hMj : ∀ j, MemLp (fun ω => (J' j u ω - J' j t ω) - (J j u ω - J j t ω)) 2 B.P := fun j =>
    ((ito_memLp B (hJ' j) huT).sub (ito_memLp B (hJ' j) htT)).sub
      ((ito_memLp B (hJ j) huT).sub (ito_memLp B (hJ j) htT))
  have hM2 : MemLp M 2 B.P := memLp_finsetSum _ fun j _ => hMj j
  have hDm : Measurable D := ((((HH_meas hS hE hA hμ' ν' hZ).sub
      (HH_meas hS hE hA hμ ν hZ)).integral_prod_right'
        (ν := volume.restrict (Set.Ioc (t : ℝ) u)))).measurable
  -- pathwise identity
  have hpath : ∀ᵐ ω ∂B.P, (Y' t ω () - Y t ω ()) + M ω =
      (Y' u ω () - Y u ω ()) + D ω + ∫ s in Set.Ioc (t : ℝ) u, E ω s := by
    filter_upwards [he' t u htu huT, he t u htu huT, hgood, bb_int hS K R c hZ', bb_int hS K R c hZ]
      with ω e' e hω hi' hi
    have i1 := HH_int hS hE hA hμ' hG' hω ν' hZ' hi' hsub
    have i2 := HH_int hS hE hA hμ' hG' hω ν' hZ hi hsub
    have i3 := HH_int hS hE hA hμ hG hω ν hZ hi hsub
    simp only [hD, hM, hEdef]
    rw [integral_sub i2 i3, integral_sub i1 i2, Finset.sum_sub_distrib]
    linarith
  set G : Fin d → Ω → ℝ≥0∞ := fun l ω => ∫⁻ s in Set.Ioc (t : ℝ) u, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 with hGd
  have hdm : ∀ l, Measurable (fun p : Ω × ℝ => ‖dz T Z' Z l p‖ₑ ^ 2) := fun l =>
    (dz_sm hZ' hZ l).measurable.enorm.pow_const 2
  have hGm : ∀ l, Measurable (G l) := fun l =>
    (hdm l).lintegral_prod_right' (ν := volume.restrict (Set.Ioc (t : ℝ) u))
  have hbound : ∀ᵐ ω ∂B.P, ‖(Y' t ω () - Y t ω ()) + M ω‖ₑ ^ 2 ≤
      4 * ‖Y' u ω () - Y u ω ()‖ₑ ^ 2 + 4 * ‖D ω‖ₑ ^ 2 +
        2 * (κ * (ENNReal.ofReal (c ^ 2 * d) * ∑ l, G l ω)) := by
    filter_upwards [hpath, hgood] with ω e hω
    rw [e]
    refine (pow_le_pow_left' ((enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)) 2).trans
      ((esq3 _ _ _).trans ?_)
    refine add_le_add le_rfl (mul_le_mul_right ?_ _)
    refine (cs_enorm hκ _).trans ?_
    refine mul_le_mul_right ?_ _
    have hdm' : ∀ l, Measurable (fun s => ‖dz T Z' Z l (ω, s)‖ₑ ^ 2) := fun l =>
      (hdm l).comp measurable_prodMk_left
    rw [← lintegral_finsetSum' _ fun l _ => (hdm' l).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    have h1 := HH_lip hS hE hA hμ' hG' hω ν' Z' Z s
    have h2 : (c * ∑ l, |dz T Z' Z l (ω, s)|) ^ 2 ≤ c ^ 2 * d * ∑ l, dz T Z' Z l (ω, s) ^ 2 := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => |dz T Z' Z l (ω, s)|)
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h3
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
    calc ‖E ω s‖ₑ ^ 2 ≤ ‖c * ∑ l, |dz T Z' Z l (ω, s)|‖ₑ ^ 2 := pow_le_pow_left' (en_le h1) 2
      _ = ENNReal.ofReal ((c * ∑ l, |dz T Z' Z l (ω, s)|) ^ 2) := en_sq _
      _ ≤ ENNReal.ofReal (c ^ 2 * d * ∑ l, dz T Z' Z l (ω, s) ^ 2) := ENNReal.ofReal_le_ofReal h2
      _ = ENNReal.ofReal (c ^ 2 * d) * ∑ l, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        congr 1
        exact Finset.sum_congr rfl fun l _ => (en_sq _).symm
  have hum : Measurable (fun ω => ‖Y' u ω () - Y u ω ()‖ₑ ^ 2) :=
    ((((hYm' u).mono (B.filt.le u)).sub ((hYm u).mono (B.filt.le u))).measurable.enorm.pow_const 2)
  set V := ∑ l, ∫⁻ ω, G l ω ∂B.P with hV
  have hVfin : V ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => (dz_fin hZ' hZ l hsub).ne
  set r := 4 * ∫⁻ ω, ‖Y' u ω () - Y u ω ()‖ₑ ^ 2 ∂B.P + 4 * ∫⁻ ω, ‖D ω‖ₑ ^ 2 ∂B.P with hr
  have hint : ∫⁻ ω, ‖(Y' t ω () - Y t ω ()) + M ω‖ₑ ^ 2 ∂B.P ≤ r + V / 2 := by
    refine (lintegral_mono_ae hbound).trans ?_
    have hκt : κ * ENNReal.ofReal (c ^ 2 * d) * 2 ≤ 2⁻¹ := by rwa [mul_comm]
    refine le_of_eq_of_le (lintegral_add_left
      (f := fun ω => 4 * ‖Y' u ω () - Y u ω ()‖ₑ ^ 2 + 4 * ‖D ω‖ₑ ^ 2)
      ((hum.const_mul 4).add ((hDm.enorm.pow_const 2).const_mul 4)) _) ?_
    rw [lintegral_add_left (hum.const_mul 4), lintegral_const_mul _ hum,
      lintegral_const_mul _ (hDm.enorm.pow_const 2)]
    refine add_le_add le_rfl ?_
    have e1 : (fun ω => 2 * (κ * (ENNReal.ofReal (c ^ 2 * d) * ∑ l, G l ω))) =
        fun ω => (2 * (κ * ENNReal.ofReal (c ^ 2 * d))) * ∑ l, G l ω := by
      funext ω; ring
    rw [e1, lintegral_const_mul _ (Finset.measurable_fun_sum _ fun l _ => hGm l),
      lintegral_finsetSum' _ fun l _ => (hGm l).aemeasurable, div_eq_mul_inv, mul_comm V]
    exact mul_le_mul_left hsmall _
  -- the increment is square integrable
  have hYt : StronglyMeasurable[B.filt t] (fun ω => Y' t ω () - Y t ω ()) := (hYm' t).sub (hYm t)
  have hDfin : ∫⁻ ω, ‖D ω‖ₑ ^ 2 ∂B.P < ⊤ := by
    have hbbm : Measurable (fun p : Ω × ℝ => ‖2 * bb ψ Xp K R c Z p‖ₑ ^ 2) :=
      ((bb_sm hS K R c hZ).const_mul 2).enorm.pow_const 2
    have h2 := lsq_lt_top ((bb_memLp hS K R c hZ).const_mul 2)
    rw [lintegral_prod _ hbbm.aemeasurable] at h2
    refine lt_of_le_of_lt (b := ∫⁻ ω, volume (Set.Ioc (t : ℝ) u) *
      ∫⁻ s in Set.Icc (0 : ℝ) T, ‖2 * bb ψ Xp K R c Z (ω, s)‖ₑ ^ 2 ∂volume ∂B.P) ?_ ?_
    · refine lintegral_mono_ae ?_
      filter_upwards [hgood] with ω hω
      refine (cs_enorm le_rfl _).trans ?_
      refine mul_le_mul_right ?_ _
      refine (lintegral_mono_set hsub).trans (lintegral_mono fun s => ?_)
      refine pow_le_pow_left' (en_le ?_) 2
      have h1 := HH_bd hS hA hG' hω ν' Z s
      have h2 := HH_bd hS hA hG hω ν Z s
      exact (abs_sub _ _).trans (by linarith)
    · have hv : volume (Set.Ioc (t : ℝ) u) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ hv]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hv) h2
  have hrfin : r ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by simp) (lsq_lt_top hu2).ne, ENNReal.mul_ne_top (by simp) hDfin.ne⟩
  have hsum2 : MemLp (fun ω => (Y' t ω () - Y t ω ()) + M ω) 2 B.P := by
    refine memLp_two_of_lsq ((hYt.mono (B.filt.le t)).aestronglyMeasurable.add hM2.1) ?_
    refine hint.trans_lt (lt_top_iff_ne_top.2 (ENNReal.add_ne_top.2 ⟨hrfin, ?_⟩))
    exact ENNReal.div_ne_top hVfin (by simp)
  have hYt2 : MemLp (fun ω => Y' t ω () - Y t ω ()) 2 B.P := by
    have := hsum2.sub hM2
    refine this.ae_eq (ae_of_all _ fun ω => ?_)
    simp
  have horth : ∫ ω, (Y' t ω () - Y t ω ()) * M ω ∂B.P = 0 := by
    have e : (fun ω => (Y' t ω () - Y t ω ()) * M ω) = fun ω => ∑ j,
        ((Y' t ω () - Y t ω ()) * (J' j u ω - J' j t ω) -
          (Y' t ω () - Y t ω ()) * (J j u ω - J j t ω)) := by
      funext ω
      simp only [hM, Finset.mul_sum, mul_sub]
    have ia : ∀ j, Integrable (fun ω => (Y' t ω () - Y t ω ()) * (J' j u ω - J' j t ω)) B.P :=
      fun j => (MFGLib.imul hYt2 ((ito_memLp B (hJ' j) huT).sub (ito_memLp B (hJ' j) htT)))
    have ib : ∀ j, Integrable (fun ω => (Y' t ω () - Y t ω ()) * (J j u ω - J j t ω)) B.P :=
      fun j => (MFGLib.imul hYt2 ((ito_memLp B (hJ j) huT).sub (ito_memLp B (hJ j) htT)))
    rw [e, integral_finsetSum _ fun j _ => MFGLib.isub (ia j) (ib j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_sub (ia j) (ib j), ito_orth B (hJ' j) htu huT hYt hYt2,
      ito_orth B (hJ j) htu huT hYt hYt2, sub_zero]
  have hfinal : ∫⁻ ω, ‖Y' t ω () - Y t ω ()‖ₑ ^ 2 ∂B.P + V ≤ r + V / 2 := by
    have h1 := pyth hYt2 hM2 horth
    have h2 : ∫⁻ ω, ‖M ω‖ₑ ^ 2 ∂B.P = V := diff_iso hJ' hJ htu huT
    rw [h2] at h1
    rw [← h1]; exact hint
  have hV2 : V / 2 ≠ ⊤ := ENNReal.div_ne_top hVfin (by simp)
  have hf2 : ∫⁻ ω, ‖Y' t ω () - Y t ω ()‖ₑ ^ 2 ∂B.P + V / 2 ≤ r := by
    refine ENNReal.le_of_add_le_add_right hV2 ?_
    rw [add_assoc, ENNReal.add_halves]
    exact hfinal
  refine ⟨hYt2, le_self_add.trans hf2, ?_⟩
  have h3 : V / 2 ≤ r := le_add_self.trans hf2
  calc V = V / 2 + V / 2 := (ENNReal.add_halves V).symm
    _ ≤ r + r := add_le_add h3 h3
    _ = 2 * r := (two_mul r).symm

/-- Terminal values converge. -/
theorem term_conv (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp) (hA : A.Nonempty)
    {K R : ℝ} {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (hμn : ∀ n, μn n ∈ Qset B A σ b Xp)
    (hμ : μ ∈ Qset B A σ b Xp) (hμc : Tendsto μn atTop (𝓝 μ))
    (hGn : ∀ n, GoodM ψ f g K R (μn n)) (hG : GoodM ψ f g K R μ) (ν : Mflow A)
    {Y' : ℕ → ℝ≥0 → Ω → Unit → ℝ} {Y : ℝ≥0 → Ω → Unit → ℝ}
    (hY' : ∀ n, ∀ᵐ ω ∂B.P, Y' n T ω () = g (Xp ω) (μn n))
    (hY : ∀ᵐ ω ∂B.P, Y T ω () = g (Xp ω) μ) :
    (∀ n, MemLp (fun ω => Y' n T ω () - Y T ω ()) 2 B.P) ∧
    Tendsto (fun n => ∫⁻ ω, ‖Y' n T ω () - Y T ω ()‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
  haveI := B.isProb
  obtain ⟨a0, ha0⟩ := hA
  have q0 : PA A := (@Classical.arbitrary (PA A) (nonempty_of_isProbabilityMeasure
    (ν.1 0 : Measure (PA A))))
  have gm : ∀ μ, Measurable (fun ω => g (Xp ω) μ) := fun μ =>
    (hS.2.2.2.1.2.2 μ).comp hS.2.2.1.2.1
  have hb : ∀ n ω, |g (Xp ω) (μn n) - g (Xp ω) μ| ≤ 2 * (K * (ψ (Xp ω) + R)) := by
    intro n ω
    have h1 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hGn n 0 (Xp ω) q0 a0 ha0)
    have h2 := (le_add_of_nonneg_right (abs_nonneg _)).trans (hG 0 (Xp ω) q0 a0 ha0)
    exact (abs_sub _ _).trans (by linarith)
  have hdom : MemLp (fun ω => 2 * (K * (ψ (Xp ω) + R))) 2 B.P :=
    (((psi_memLp hS).add (memLp_const R)).const_mul K).const_mul 2
  have hm : ∀ n, MemLp (fun ω => g (Xp ω) (μn n) - g (Xp ω) μ) 2 B.P := fun n =>
    hdom.mono ((gm _).sub (gm _)).aestronglyMeasurable (ae_of_all _ fun ω =>
      (hb n ω).trans (le_abs_self _))
  have hae : ∀ n, (fun ω => g (Xp ω) (μn n) - g (Xp ω) μ) =ᵐ[B.P]
      fun ω => Y' n T ω () - Y T ω () := fun n => by
    filter_upwards [hY' n, hY] with ω h1 h2
    rw [h1, h2]
  refine ⟨fun n => (hm n).ae_eq (hae n), ?_⟩
  have h := tendsto_lintegral_of_dominated_convergence' (μ := B.P)
    (F := fun n ω => ‖g (Xp ω) (μn n) - g (Xp ω) μ‖ₑ ^ 2) (f := fun _ => 0)
    (fun ω => ‖2 * (K * (ψ (Xp ω) + R))‖ₑ ^ 2)
    (fun n => (((gm _).sub (gm _)).enorm.pow_const 2).aemeasurable)
    (fun n => ae_of_all _ fun ω => pow_le_pow_left' (en_le (hb n ω)) 2) (lsq_lt_top hdom).ne
    (ae_of_all _ fun ω => by
      have h1 := (hE 0 (Xp ω)).2.2 μn μ (fun n => (hμn n).1) hμ.1 hμc
      have h2 := h1.sub_const (g (Xp ω) μ)
      rw [sub_self] at h2
      have h3 : Continuous (fun x : ℝ => ‖x‖ₑ ^ 2) := (ENNReal.continuous_pow 2).comp continuous_enorm
      have h4 := (h3.tendsto 0).comp h2
      simpa [Function.comp_def] using h4)
  rw [lintegral_zero] at h
  refine h.congr fun n => lintegral_congr_ae ?_
  filter_upwards [hae n] with ω hω
  rw [hω]

theorem dz_split {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ' : ∀ j, L2F B.filt B.P T (fun s ω => Z' j s ω ()))
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) {t u v : ℝ≥0} (htu : t ≤ u) (huv : u ≤ v) :
    ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) v, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P =
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (t : ℝ) u, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P +
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (u : ℝ) v, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdm : Measurable (fun p : Ω × ℝ => ‖dz T Z' Z l p‖ₑ ^ 2) :=
    (dz_sm hZ' hZ l).measurable.enorm.pow_const 2
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  rw [← lintegral_add_left (hdm.lintegral_prod_right' (ν := volume.restrict (Set.Ioc (t : ℝ) u)))]
  refine lintegral_congr fun ω => ?_
  rw [← Set.Ioc_union_Ioc_eq_Ioc htu' huv']
  exact lintegral_union measurableSet_Ioc
    (Set.disjoint_left.2 fun s hs hs' => absurd hs.2 (not_le.2 hs'.1))

/-- Lemma 7.10. -/
theorem lemma710 (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp)
    {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (hμc : Tendsto μn atTop (𝓝 μ)) {νn : ℕ → Mflow A} {ν : Mflow A} (hν : StableTendsto T νn ν)
    {Yn : ℕ → ℝ≥0 → Ω → Unit → ℝ} {Zn : ℕ → Fin d → ℝ≥0 → Ω → Unit → ℝ}
    {Y : ℝ≥0 → Ω → Unit → ℝ} {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hYZn : ∀ n, IsBSDE71 B σ b f g Xp (μn n) (νn n) (Yn n) (Zn n))
    (hYZ : IsBSDE71 B σ b f g Xp μ ν Y Z) :
    Tendsto (fun n => ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖dz T (Zn n) Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P)
      atTop (𝓝 0) := by
  haveI := B.isProb
  have hA : A.Nonempty := by
    by_contra h
    have hne : Nonempty (PA A) := nonempty_of_isProbabilityMeasure (ν.1 0 : Measure (PA A))
    obtain ⟨⟨q, hq⟩⟩ := hne
    have : Nonempty A := @nonempty_of_isProbabilityMeasure _ _ q hq
    exact h (Set.nonempty_coe_sort.1 this)
  obtain ⟨K, R, c, hK, hR, hc, hGn, hG, hgood⟩ := good_consts hS hμc
  have hZn := fun n => (bsde_incr (hYZn n)).1
  have hZ := (bsde_incr hYZ).1
  obtain ⟨hT1, hT2⟩ := term_conv hS hE hA hμn hμ hμc hGn hG ν
    (fun n => (bsde_incr (hYZn n)).2.2.1) (bsde_incr hYZ).2.2.1
  -- step size
  set h0 : ℝ≥0 := (1 / (4 * (c ^ 2 * d + 1))).toNNReal with hh0
  have hden : 0 < 4 * (c ^ 2 * d + 1) := by positivity
  have hh0p : 0 < h0 := Real.toNNReal_pos.2 (by positivity)
  have hh0v : (h0 : ℝ) = 1 / (4 * (c ^ 2 * d + 1)) := Real.coe_toNNReal _ (by positivity)
  have hsmall : 2 * (ENNReal.ofReal h0 * ENNReal.ofReal (c ^ 2 * d)) ≤ 2⁻¹ := by
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have e3 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [e3, e2, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [hh0v]
    have h1 : 1 / (4 * (c ^ 2 * d + 1)) * (c ^ 2 * d) ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden (by norm_num)]
      linarith
    linarith
  have key : ∀ k : ℕ, (∀ n, MemLp (fun ω => Yn n (T - k • h0) ω () - Y (T - k • h0) ω ()) 2 B.P) ∧
      Tendsto (fun n => ∫⁻ ω, ‖Yn n (T - k • h0) ω () - Y (T - k • h0) ω ()‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (((T - k • h0 : ℝ≥0)) : ℝ) T,
        ‖dz T (Zn n) Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P) atTop (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_smul, tsub_zero]
      refine ⟨hT1, hT2, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      set u : ℝ≥0 := T - k • h0 with hu
      have ht : T - (k + 1) • h0 = u - h0 := by
        rw [hu, tsub_tsub, succ_nsmul]
      rw [ht]
      have htu : u - h0 ≤ u := tsub_le_self
      have huT : u ≤ T := tsub_le_self
      have hvol : volume (Set.Ioc (((u - h0 : ℝ≥0)) : ℝ) u) ≤ ENNReal.ofReal h0 := by
        rw [Real.volume_Ioc]
        apply ENNReal.ofReal_le_ofReal
        have : u ≤ u - h0 + h0 := le_tsub_add
        have : (u : ℝ) ≤ ((u - h0 : ℝ≥0) : ℝ) + h0 := by exact_mod_cast this
        linarith
      have hst := fun n => step_ineq hS hE hA hc (hμn n) hμ (hGn n) hG hgood (hYZn n) hYZ htu huT
        (ih1 n) hvol hsmall
      have hD := D_conv hS hE hA hμn hμ hμc hGn hG hgood hν hZ htu huT
      have hr : Tendsto (fun n => 4 * ∫⁻ ω, ‖Yn n u ω () - Y u ω ()‖ₑ ^ 2 ∂B.P +
          4 * ∫⁻ ω, ‖∫ s in Set.Ioc (((u - h0 : ℝ≥0)) : ℝ) u,
            (HH σ b f Xp (μn n) (νn n) Z (ω, s) - HH σ b f Xp μ ν Z (ω, s))‖ₑ ^ 2 ∂B.P)
          atTop (𝓝 0) := by
        have h1 := ENNReal.Tendsto.const_mul (a := 4) ih2 (Or.inr (by simp))
        have h2 := ENNReal.Tendsto.const_mul (a := 4) hD (Or.inr (by simp))
        simpa using h1.add h2
      have hr2 := ENNReal.Tendsto.const_mul (a := 2) hr (Or.inr (by simp))
      rw [mul_zero] at hr2
      refine ⟨fun n => (hst n).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
        (fun _ => zero_le) (fun n => (hst n).2.1), ?_⟩
      have hV := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr2
        (fun _ => zero_le) (fun n => (hst n).2.2)
      have h3 := hV.add ih3
      rw [add_zero] at h3
      refine h3.congr fun n => ?_
      exact (dz_split (hZn n) hZ htu huT).symm
  obtain ⟨k, hk⟩ := exists_nat_ge ((T : ℝ) / h0)
  have hk' : T - k • h0 = 0 := by
    apply tsub_eq_zero_of_le
    rw [nsmul_eq_mul, ← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀ (by exact_mod_cast hh0p)] at hk
  have h := (key k).2.2
  rw [hk', NNReal.coe_zero] at h
  exact h

theorem lemma710' {Z' Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hZ' : ∀ j, L2F B.filt B.P T (fun s ω => Z' j s ω ()))
    (hZ : ∀ j, L2F B.filt B.P T (fun s ω => Z j s ω ())) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T, ∑ j, ‖Z' j t.toNNReal ω () - Z j t.toNNReal ω ()‖ₑ ^ 2
        ∂volume ∂B.P =
      ∑ l, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖dz T Z' Z l (ω, s)‖ₑ ^ 2 ∂volume ∂B.P := by
  have hdm : ∀ l, Measurable (fun p : Ω × ℝ => ‖dz T Z' Z l p‖ₑ ^ 2) := fun l =>
    (dz_sm hZ' hZ l).measurable.enorm.pow_const 2
  rw [← lintegral_finsetSum' _ fun l _ => ((hdm l).lintegral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) T))).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_finsetSum' _ fun l _ =>
    (show Measurable (fun y : ℝ => ‖dz T Z' Z l (ω, y)‖ₑ ^ 2) from
      (hdm l).comp measurable_prodMk_left).aemeasurable]
  rw [← setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T))]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [dz, ct_eq hs.2]

end Stab2

end MFGB

namespace MFGC

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB

section Aux

theorem ae_sub_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
    {h : ℕ → α → E} {h0 : α → E} (hm : ∀ n, AEStronglyMeasurable (h n) μ)
    (hm0 : AEStronglyMeasurable h0 μ)
    (hl : Tendsto (fun n => ∫⁻ x, ‖h n x - h0 x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i => h (ns i) x) atTop (𝓝 (h0 x)) := by
  have h1 : Tendsto (fun n => eLpNorm (h n - h0) 1 μ) atTop (𝓝 0) := by
    refine hl.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm]; rfl
  exact (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hm hm0 h1).exists_seq_tendsto_ae

theorem ae_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure ℝ}
    [SFinite ν] {Q : ℝ × Ω → Prop} (h : ∀ᵐ p ∂(ν.prod P), Q p) :
    ∀ᵐ p ∂(P.prod ν), Q (p.2, p.1) :=
  (Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving.ae h

theorem ae_swap' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure ℝ}
    [SFinite ν] {Q : ℝ × Ω → Prop} (h : ∀ᵐ p ∂(P.prod ν), Q (p.2, p.1)) :
    ∀ᵐ p ∂(ν.prod P), Q p :=
  (Measure.measurePreserving_swap (μ := ν) (ν := P)).quasiMeasurePreserving.ae h

end Aux

section Main

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

theorem A_nonempty (ν : Mflow A) : A.Nonempty := by
  have hne : Nonempty (PA A) := nonempty_of_isProbabilityMeasure (ν.1 0 : Measure (PA A))
  obtain ⟨⟨q, hq⟩⟩ := hne
  have : Nonempty A := @nonempty_of_isProbabilityMeasure _ _ q hq
  exact Set.nonempty_coe_sort.1 this

theorem Aopt_convex (hS : Standing B A ψ σ b f g X Xp) (hC : CondC σ b f) (μ : Ppsi ψ)
    (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (q₀ : PA A) : Convex ℝ (Aopt B σ b f Xp μ Z q₀) := by
  haveI := B.isProb
  rintro α ⟨hα, hα2⟩ β ⟨hβ, hβ2⟩ r s hr hs hrs
  refine ⟨⟨?_, fun t ω => hS.2.1.2.1 (hα.2 t ω) (hβ.2 t ω) hr hs hrs⟩, ?_⟩
  · intro i
    exact ((hα.1 i).const_smul r).add ((hβ.1 i).const_smul s)
  · have hdet := hS.2.2.1.2.2.2.2.2.1
    have h1 : ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod B.P),
        ∀ t ≤ T, IsUnit (σ t (Xp p.2)).det := Measure.quasiMeasurePreserving_snd.ae hdet
    have h2 : ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod B.P), p.1 ∈ Set.Icc (0 : ℝ) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hα2, hβ2, h1, h2] with p e1 e2 e3 e4
    have ht : p.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 e4.2
    exact hC _ _ (e3 _ ht) _ _ _ e1 e2 hr hs hrs

theorem adm_aesm {α : ℝ≥0 → Ω → EA} (hα : IsAdmissible B A α) :
    AEStronglyMeasurable (fun p : Ω × ℝ => α p.2.toNNReal p.1)
      (B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  haveI := B.isProb
  exact prog_aesm hα.1 measurableSet_Icc subset_rfl

theorem iter_eq {α β : ℝ≥0 → Ω → EA} (hα : IsAdmissible B A α) (hβ : IsAdmissible B A β) :
    ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T, ‖α t.toNNReal ω - β t.toNNReal ω‖ₑ ∂volume ∂B.P =
      ∫⁻ p, ‖α p.2.toNNReal p.1 - β p.2.toNNReal p.1‖ₑ
        ∂(B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := by
  haveI := B.isProb
  exact (lintegral_prod (fun p : Ω × ℝ => ‖α p.2.toNNReal p.1 - β p.2.toNNReal p.1‖ₑ)
    ((adm_aesm hα).sub (adm_aesm hβ)).enorm).symm

theorem Aopt_closed (hS : Standing B A ψ σ b f g X Xp) (μ : Ppsi ψ)
    (Z : Fin d → ℝ≥0 → Ω → Unit → ℝ) (q₀ : PA A) {αn : ℕ → ℝ≥0 → Ω → EA} {α : ℝ≥0 → Ω → EA}
    (hαn : ∀ n, αn n ∈ Aopt B σ b f Xp μ Z q₀) (hα : IsAdmissible B A α)
    (hl : Tendsto (fun n => ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T,
          ‖αn n t.toNNReal ω - α t.toNNReal ω‖ₑ ∂volume ∂B.P) atTop (𝓝 0)) :
    α ∈ Aopt B σ b f Xp μ Z q₀ := by
  haveI := B.isProb
  simp_rw [fun n => iter_eq (hαn n).1 hα] at hl
  obtain ⟨ns, -, hns⟩ := ae_sub_L1 (fun n => adm_aesm (hαn n).1) (adm_aesm hα) hl
  refine ⟨hα, ae_swap' ?_⟩
  have h1 := ae_all_iff.2 fun n => ae_swap (hαn n).2
  filter_upwards [hns, h1] with p e1 e2
  rw [MFGS.mem_Amax_iff hS]
  refine ⟨hα.2 _ _, fun c hc => ?_⟩
  have hcont := MFGH.ham_contOn hS p.2.toNNReal (Xp p.1) μ q₀ (fun j => Z j p.2.toNNReal p.1 ())
    (α p.2.toNNReal p.1) (hα.2 _ _)
  have h2 : Tendsto (fun i => αn (ns i) p.2.toNNReal p.1) atTop
      (𝓝[A] (α p.2.toNNReal p.1)) :=
    tendsto_nhdsWithin_iff.2 ⟨e1, Eventually.of_forall fun i => (hαn _).1.2 _ _⟩
  refine ge_of_tendsto' (hcont.tendsto.comp h2) fun i => ?_
  exact ((MFGS.mem_Amax_iff hS _ _ _ _ _ _).1 (e2 (ns i))).2 c hc

theorem Aopt_uhc (hS : Standing B A ψ σ b f g X Xp) (hE : CondE B A ψ b f g Xp)
    {μn : ℕ → Ppsi ψ} {μ : Ppsi ψ} (hμn : ∀ n, μn n ∈ Qset B A σ b Xp) (hμ : μ ∈ Qset B A σ b Xp)
    (hμc : Tendsto μn atTop (𝓝 μ)) {νn : ℕ → Mflow A} {ν : Mflow A} (hν : StableTendsto T νn ν)
    {Yn : ℕ → ℝ≥0 → Ω → Unit → ℝ} {Zn : ℕ → Fin d → ℝ≥0 → Ω → Unit → ℝ}
    {Y : ℝ≥0 → Ω → Unit → ℝ} {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hYZn : ∀ n, IsBSDE71 B σ b f g Xp (μn n) (νn n) (Yn n) (Zn n))
    (hYZ : IsBSDE71 B σ b f g Xp μ ν Y Z) (q₀ : PA A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ αn ∈ Aopt B σ b f Xp (μn n) (Zn n) q₀,
      ∃ α ∈ Aopt B σ b f Xp μ Z q₀,
        ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T,
          ‖αn t.toNNReal ω - α t.toNNReal ω‖ₑ ∂volume ∂B.P < ENNReal.ofReal ε := by
  haveI := B.isProb
  have hA := A_nonempty ν
  by_contra hcon
  obtain ⟨u, hu, hu2⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hcon)
  push Not at hu2
  choose β hβ hβ2 using hu2
  have hZn := fun n => (bsde_incr (hYZn n)).1
  have hZ := (bsde_incr hYZ).1
  set Λ := B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T)) with hΛ
  -- almost sure convergence of `Z` along a subsequence
  have h710 : Tendsto (fun n => ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T,
      ∑ j, ‖Zn n j t.toNNReal ω () - Z j t.toNNReal ω ()‖ₑ ^ 2 ∂volume ∂B.P) atTop (𝓝 0) := by
    refine (lemma710 hS hE hμn hμ hμc hν hYZn hYZ).congr fun n => ?_
    exact (lemma710' (hZn n) hZ).symm
  let S : ℕ → Ω × ℝ → ℝ := fun n p =>
    ∑ j, (Zn n j p.2.toNNReal p.1 () - Z j p.2.toNNReal p.1 ()) ^ 2
  have hSm : ∀ n, AEStronglyMeasurable (S n) Λ := fun n =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (((prog_aesm (hZn n j).1 measurableSet_Icc subset_rfl).sub
        (prog_aesm (hZ j).1 measurableSet_Icc subset_rfl)).pow 2)
  have hSe : ∀ n p, ‖S n p - 0‖ₑ = ∑ j, ‖Zn n j p.2.toNNReal p.1 () - Z j p.2.toNNReal p.1 ()‖ₑ ^ 2 := by
    intro n p
    rw [sub_zero, Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ => (en_sq _).symm
  have hSl : Tendsto (fun k => ∫⁻ p, ‖S (u k) p - 0‖ₑ ∂Λ) atTop (𝓝 0) := by
    refine (h710.comp hu.tendsto_atTop).congr fun k => ?_
    simp only [Function.comp]
    rw [lintegral_prod (fun p : Ω × ℝ => ‖S (u k) p - 0‖ₑ)
      ((hSm (u k)).sub aestronglyMeasurable_const).enorm]
    simp only [hSe]
  obtain ⟨v, hv, hv2⟩ := ae_sub_L1 (h0 := fun _ => (0 : ℝ)) (fun k => hSm (u k))
    aestronglyMeasurable_const hSl
  have hZae : ∀ᵐ p ∂Λ, Tendsto (fun i => fun j => Zn (u (v i)) j p.2.toNNReal p.1 ()) atTop
      (𝓝 (fun j => Z j p.2.toNNReal p.1 ())) := by
    filter_upwards [hv2] with p hp
    rw [tendsto_pi_nhds]
    intro j
    have h1 : Tendsto (fun i => (Zn (u (v i)) j p.2.toNNReal p.1 () - Z j p.2.toNNReal p.1 ()) ^ 2)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => sq_nonneg _)
        (fun i => Finset.single_le_sum (f := fun j =>
          (Zn (u (v i)) j p.2.toNNReal p.1 () - Z j p.2.toNNReal p.1 ()) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    have h3 := (tendsto_zero_iff_abs_tendsto_zero _).2 h2
    have h4 := h3.add_const (Z j p.2.toNNReal p.1 ())
    simpa using h4
  -- nearest selections
  have hnear := fun k => MFGS.exists_near_control hS hA μ q₀ (Zv_prog hZ) (hβ k).1
  choose γ hγ hγ2 using hnear
  have hγopt : ∀ k, γ k ∈ Aopt B σ b f Xp μ Z q₀ := fun k =>
    ⟨hγ k, ae_of_all _ fun p => (hγ2 k p.1.toNNReal p.2).1⟩
  obtain ⟨C, hC⟩ := hS.2.1.1.isBounded.exists_norm_le
  have hdom : ∀ k (p : Ω × ℝ), ‖β k p.2.toNNReal p.1 - γ k p.2.toNNReal p.1‖ₑ ≤ ENNReal.ofReal (C + C) := by
    intro k p
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
      (add_le_add (hC _ ((hβ k).1.2 _ _)) (hC _ ((hγ k).2 _ _))))
  have hlim : Tendsto (fun i => ∫⁻ p, ‖β (v i) p.2.toNNReal p.1 - γ (v i) p.2.toNNReal p.1‖ₑ ∂Λ)
      atTop (𝓝 (∫⁻ p, 0 ∂Λ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (C + C))
      (fun i => ((adm_aesm (hβ (v i)).1).sub (adm_aesm (hγ (v i)))).enorm)
      (fun i => ae_of_all _ (hdom (v i))) ?_ ?_
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · have h1 := ae_all_iff.2 fun k => ae_swap (hβ k).2
      filter_upwards [hZae, h1] with p e1 e2
      have h2 : Tendsto (fun i => dist (β (v i) p.2.toNNReal p.1) (γ (v i) p.2.toNNReal p.1)) atTop
          (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have h3 := MFGH.Amax_seq hS hE p.2.toNNReal (Xp p.1) q₀
          (μn := fun i => μn (u (v i))) (fun i => hμn _) hμ
          (hμc.comp (hu.tendsto_atTop.comp hv.tendsto_atTop)) e1 hδ
        filter_upwards [h3] with i hi
        obtain ⟨c, hc, hcd⟩ := hi _ (e2 (v i))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
        exact ((hγ2 (v i) _ _).2 c hc).trans_lt hcd
      have h4 : Continuous (fun x : ℝ => ENNReal.ofReal x) := ENNReal.continuous_ofReal
      have h5 := (h4.tendsto 0).comp h2
      rw [ENNReal.ofReal_zero] at h5
      refine h5.congr fun i => ?_
      simp only [Function.comp]
      rw [dist_eq_norm, ofReal_norm_eq_enorm]
  rw [lintegral_zero] at hlim
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have h6 := hβ2 (v i) (γ (v i)) (hγopt (v i))
  rw [iter_eq (hβ (v i)).1 (hγ (v i))] at h6
  exact absurd hi (not_lt.2 h6)

end Main

end MFGC

open WeakMFG.Existence

theorem solution {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hE : CondE B A ψ b f g Xp) (hC : CondC σ b f)
    (Ysol : Ppsi ψ → Mflow A → ℝ≥0 → Ω → Unit → ℝ)
    (Zsol : Ppsi ψ → Mflow A → Fin d → ℝ≥0 → Ω → Unit → ℝ)
    (hsol : ∀ μ ∈ Qset B A σ b Xp, ∀ ν : Mflow A,
      IsBSDE71 B σ b f g Xp μ ν (Ysol μ ν) (Zsol μ ν))
    (q₀ : PA A) :
    (∀ μ ∈ Qset B A σ b Xp, ∀ ν : Mflow A, Convex ℝ (Aopt B σ b f Xp μ (Zsol μ ν) q₀)) ∧
    (∀ μ ∈ Qset B A σ b Xp, ∀ ν : Mflow A, ∀ (αn : ℕ → ℝ≥0 → Ω → EA) (α : ℝ≥0 → Ω → EA),
      (∀ n, αn n ∈ Aopt B σ b f Xp μ (Zsol μ ν) q₀) → IsAdmissible B A α →
      Tendsto (fun n => ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T,
          ‖αn n t.toNNReal ω - α t.toNNReal ω‖ₑ ∂volume ∂B.P) atTop (𝓝 0) →
      α ∈ Aopt B σ b f Xp μ (Zsol μ ν) q₀) ∧
    (∀ (μn : ℕ → Ppsi ψ) (μ : Ppsi ψ) (νn : ℕ → Mflow A) (ν : Mflow A),
      (∀ n, μn n ∈ Qset B A σ b Xp) → μ ∈ Qset B A σ b Xp →
      Tendsto μn atTop (𝓝 μ) → StableTendsto T νn ν →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ αn ∈ Aopt B σ b f Xp (μn n) (Zsol (μn n) (νn n)) q₀,
          ∃ α ∈ Aopt B σ b f Xp μ (Zsol μ ν) q₀,
            ∫⁻ ω, ∫⁻ t in Set.Icc (0 : ℝ) T,
              ‖αn t.toNNReal ω - α t.toNNReal ω‖ₑ ∂volume ∂B.P < ENNReal.ofReal ε) := by
  refine ⟨fun μ _ ν => MFGC.Aopt_convex hS hC μ _ q₀, fun μ _ ν αn α h1 h2 h3 =>
    MFGC.Aopt_closed hS μ _ q₀ h1 h2 h3, ?_⟩
  intro μn μ νn ν hμn hμ hμc hν ε hε
  exact MFGC.Aopt_uhc hS hE hμn hμ hμc hν (fun n => hsol _ (hμn n) _) (hsol _ hμ _) q₀ hε
