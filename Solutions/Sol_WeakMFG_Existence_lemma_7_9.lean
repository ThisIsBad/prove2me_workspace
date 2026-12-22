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

namespace MFGLib

open WeakMFG.Existence Peng1990.SMP

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : Base d T Ω)

section SimpleIto

theorem simple_eval_prog (H : SimpleIntegrand B.filt B.P T) : IsStronglyProgressive B.filt H.eval := by
  intro u
  have : Measurable[Subtype.instMeasurableSpace.prod (B.filt u)]
      (fun p : Set.Iic u × Ω => H.eval p.1 p.2) := by
    simp only [SimpleIntegrand.eval]
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : H.t i.castSucc ≤ u
    · refine Measurable.ite ?_ ((((H.meas i).mono (B.filt.mono h)).measurable).comp
        (@measurable_snd _ _ _ (B.filt u))) measurable_const
      have h1 : Measurable[Subtype.instMeasurableSpace.prod (B.filt u)]
          (fun p : Set.Iic u × Ω => (p.1 : ℝ≥0)) :=
        measurable_subtype_coe.comp (@measurable_fst _ _ _ (B.filt u))
      exact (measurableSet_lt measurable_const h1).inter (MFGLib.msle h1 _)
    · have : (fun p : Set.Iic u × Ω => if H.t i.castSucc < (p.1 : ℝ≥0) ∧ (p.1 : ℝ≥0) ≤ H.t i.succ
          then H.ξ i p.2 else 0) = fun _ => 0 := by
        funext p
        rw [if_neg]
        rintro ⟨h1, -⟩
        exact h (h1.le.trans p.1.2)
      rw [this]
      exact measurable_const
  exact this.stronglyMeasurable

theorem simple_eval_memLp (H : SimpleIntegrand B.filt B.P T) {S : Set ℝ}
    (hS2 : volume S < ⊤) :
    MemLp (fun p : Ω × ℝ => H.eval p.2.toNNReal p.1) 2 (B.P.prod (volume.restrict S)) := by
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS2⟩
  simp only [SimpleIntegrand.eval]
  refine memLp_finsetSum _ fun i _ => ?_
  have h1 : MemLp (fun p : Ω × ℝ => H.ξ i p.1) 2 (B.P.prod (volume.restrict S)) :=
    (memLp_two_of_lsq ((H.meas i).mono (B.filt.le _)).aestronglyMeasurable (H.sq i)).comp_fst _
  have hm : MeasurableSet {p : Ω × ℝ | H.t i.castSucc < p.2.toNNReal ∧ p.2.toNNReal ≤ H.t i.succ} := by
    have h1 : Measurable (fun p : Ω × ℝ => p.2.toNNReal) :=
      measurable_real_toNNReal.comp measurable_snd
    exact (measurableSet_lt measurable_const h1).inter (MFGLib.msle h1 _)
  refine (h1.indicator hm).ae_eq (ae_of_all _ fun p => ?_)
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

/-- A simple integrand is Itô integrable with its elementary integral. -/
theorem simple_isIto (H : SimpleIntegrand B.filt B.P T) (j : Fin d) :
    IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H.eval
      (H.integral (fun s ω => B.W s ω j)) := by
  refine ⟨⟨simple_eval_prog B H, ?_⟩, ?_, fun _ => H, ?_, ?_⟩
  · have h := lsq_lt_top (simple_eval_memLp B H (S := Set.Icc (0 : ℝ) T) (by simp))
    rwa [lintegral_prod _ ((simple_eval_meas B H).aestronglyMeasurable.enorm.pow_const 2)] at h
  · intro u
    have : Measurable[B.filt u] (H.integral (fun s ω => B.W s ω j) u) := by
      have he : H.integral (fun s ω => B.W s ω j) u = fun ω => ∑ i : Fin H.r, H.ξ i ω *
          (B.W (min (H.t i.succ) u) ω j - B.W (min (H.t i.castSucc) u) ω j) := rfl
      rw [he]
      refine Finset.measurable_sum _ fun i _ => ?_
      by_cases h : H.t i.castSucc ≤ u
      · exact ((H.meas i).mono (B.filt.mono h)).measurable.mul
          ((meas_W_filt B (min_le_right _ _) j).sub (meas_W_filt B (min_le_right _ _) j))
      · have h' := (not_le.1 h).le
        have h2 : H.t i.castSucc ≤ H.t i.succ := H.mono (Fin.castSucc_le_succ i)
        simp only [min_eq_right h', min_eq_right (h'.trans h2), sub_self, mul_zero]
        exact measurable_const
    exact this.stronglyMeasurable
  · simp
  · intro t _; simp

/-- Distance between two Itô integrals over `[0, u]`. -/
theorem ito_dist {j : Fin d} {H J H' J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J)
    (hJ' : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H' J') {u : ℝ≥0} (hu : u ≤ T) :
    ∫⁻ ω, ‖J u ω - J' u ω‖ₑ ^ 2 ∂B.P =
      ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) u, ‖H s.toNNReal ω - H' s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P := by
  have h := ito_iso B (κ := Bool) (fun b => if b then H else H') (fun b => if b then J else J')
    (fun _ => j) (fun b => by cases b <;> simpa) (fun b => if b then 1 else -1) (zero_le (a := u)) hu
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  have h1 : ∫⁻ ω, ‖J u ω - J' u ω‖ₑ ^ 2 ∂B.P =
      ∫⁻ ω, ‖1 * (J u ω - J 0 ω) + -1 * (J' u ω - J' 0 ω)‖ₑ ^ 2 ∂B.P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ito_zero B hJ, ito_zero B hJ'] with ω h1 h2
    rw [h1, h2]
    simp only [Pi.zero_apply]
    congr 2; ring
  rw [h1, h, Finset.sum_eq_single j]
  · simp only [if_true, NNReal.coe_zero]
    refine lintegral_congr fun ω => lintegral_congr fun s => ?_
    congr 2; ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ito_unique {j : Fin d} {H J J' : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J)
    (hJ' : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J') {u : ℝ≥0} (hu : u ≤ T) :
    J u =ᵐ[B.P] J' u := by
  have h := ito_dist B hJ hJ' hu
  simp only [sub_self, enorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    lintegral_zero] at h
  have h' := (lintegral_eq_zero_iff' (f := fun ω => ‖J u ω - J' u ω‖ₑ ^ 2)
    (((ito_meas B hJ u).sub (ito_meas B hJ' u)).enorm.pow_const 2)).1 h
  filter_upwards [h'] with ω hω
  have : ‖J u ω - J' u ω‖ₑ = 0 := by simpa using hω
  exact sub_eq_zero.1 (enorm_eq_zero.1 this)

/-- Approximation: simple integrals of an approximating sequence converge to `J T`. -/
theorem ito_approx {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J)
    (K : ℕ → SimpleIntegrand B.filt B.P T)
    (hK : Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      ‖(K m).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P) atTop (𝓝 0))
    {u : ℝ≥0} (hu : u ≤ T) :
    Tendsto (fun m => ∫⁻ ω, ‖(K m).integral (fun s ω => B.W s ω j) u ω - J u ω‖ₑ ^ 2 ∂B.P)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ => zero_le) ?_
  intro m
  simp only
  rw [ito_dist B (simple_isIto B (K m) j) hJ hu]
  refine lintegral_mono fun ω => lintegral_mono_set fun s hs => ⟨hs.1.le, hs.2.trans ?_⟩
  exact_mod_cast hu

theorem ae_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ m, AEStronglyMeasurable (f m) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun m => ∫⁻ x, ‖f m x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun m => f (s m) x) atTop (𝓝 (g x)) := by
  rw [lsq_lim_eLp] at h
  exact (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hf hg h).exists_seq_tendsto_ae

end SimpleIto

section ExpBound

theorem clip_dist {c x y : ℝ} (hy : |y| ≤ c) : |max (-c) (min x c) - y| ≤ |x - y| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total x c with h | h
  · rw [min_eq_left h]
    rcases le_total (-c) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

theorem clip_abs {c x : ℝ} (hc : 0 ≤ c) : |max (-c) (min x c)| ≤ c :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Truncation of a simple integrand. -/
noncomputable def clipS (H : SimpleIntegrand B.filt B.P T) (c : ℝ) : SimpleIntegrand B.filt B.P T where
  r := H.r
  t := H.t
  mono := H.mono
  start := H.start
  finish := H.finish
  ξ i ω := max (-c) (min (H.ξ i ω) c)
  meas i := clip_sm (H.meas i) c
  sq i := by
    refine lsq_lt_top (MemLp.of_bound (C := |c|) ?_ ?_)
    · exact (stronglyMeasurable_const.sup (((H.meas i).mono (B.filt.le _)).inf
        stronglyMeasurable_const)).aestronglyMeasurable
    · refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact (neg_le_neg (le_abs_self c)).trans (le_max_left _ _)
      · exact max_le (neg_le_abs c) ((min_le_right _ _).trans (le_abs_self c))

theorem eval_cases (H : SimpleIntegrand B.filt B.P T) (s : ℝ≥0) :
    (∀ i : Fin H.r, ¬ (H.t i.castSucc < s ∧ s ≤ H.t i.succ)) ∨
    ∃ i : Fin H.r, (H.t i.castSucc < s ∧ s ≤ H.t i.succ) ∧
      ∀ k, k ≠ i → ¬ (H.t k.castSucc < s ∧ s ≤ H.t k.succ) := by
  by_cases h : ∃ i : Fin H.r, (H.t i.castSucc < s ∧ s ≤ H.t i.succ)
  · right
    obtain ⟨i, hi⟩ := h
    refine ⟨i, hi, fun k hk hcon => ?_⟩
    rcases lt_or_gt_of_ne hk with h1 | h1
    · have : k.succ ≤ i.castSucc := by
        rw [Fin.le_def]; simp; exact h1
      exact absurd (hcon.2.trans (H.mono this)) (not_le.2 hi.1)
    · have : i.succ ≤ k.castSucc := by
        rw [Fin.le_def]; simp; exact h1
      exact absurd (hi.2.trans (H.mono this)) (not_le.2 hcon.1)
  · left; push Not at h; intro i hi; exact absurd hi.2 (not_le.2 (h i hi.1))

theorem clipS_eval (H : SimpleIntegrand B.filt B.P T) {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (ω : Ω) :
    (clipS B H c).eval s ω = max (-c) (min (H.eval s ω) c) := by
  simp only [SimpleIntegrand.eval]
  show (∑ i : Fin H.r, if H.t i.castSucc < s ∧ s ≤ H.t i.succ then
    max (-c) (min (H.ξ i ω) c) else 0) = _
  rcases eval_cases B H s with h | ⟨i, hi, h⟩
  · rw [Finset.sum_eq_zero fun i _ => if_neg (h i), Finset.sum_eq_zero fun i _ => if_neg (h i)]
    rw [min_eq_left hc, max_eq_right (by linarith)]
  · rw [Finset.sum_eq_single i (fun k _ hk => if_neg (h k hk)) (by simp),
      Finset.sum_eq_single i (fun k _ hk => if_neg (h k hk)) (by simp), if_pos hi, if_pos hi]

theorem exp_simple (H : SimpleIntegrand B.filt B.P T) (j : Fin d) {c : ℝ}
    (hH : ∀ i ω, |H.ξ i ω| ≤ c) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (p * H.integral (fun s ω => B.W s ω j) T ω)) ∂B.P ≤
      ENNReal.ofReal (Real.exp (p ^ 2 * c ^ 2 * T / 2)) := by
  classical
  set t' : ℕ → ℝ≥0 := fun n => H.t ⟨min n H.r, Nat.lt_succ_of_le (min_le_right _ _)⟩ with ht'
  have ht'm : Monotone t' := fun a b hab => H.mono (by
    rw [Fin.le_def]; exact min_le_min hab le_rfl)
  have ht1 : ∀ i : Fin H.r, t' i = H.t i.castSucc := fun i => by
    simp only [ht']; congr 1; ext; simp [min_eq_left i.2.le]
  have ht2 : ∀ i : Fin H.r, t' (i + 1) = H.t i.succ := fun i => by
    simp only [ht']; congr 1; ext; simp
  set a' : ℕ → Ω → Fin d → ℝ := fun n ω l =>
    if h : n < H.r then (if l = j then p * H.ξ ⟨n, h⟩ ω else 0) else 0 with ha'
  have ham : ∀ n, Measurable[B.filt (t' n)] (a' n) := by
    intro n
    refine mpi fun l => ?_
    simp only [ha']
    by_cases h : n < H.r
    · simp only [h, dif_pos]
      by_cases hl : l = j
      · simp only [hl, if_true]
        have := (H.meas ⟨n, h⟩).measurable
        rw [← ht1 ⟨n, h⟩] at this
        exact this.const_mul p
      · simp only [hl, if_false]; exact measurable_const
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
  have key := exp_iter B t' ht'm a' ham (fun _ => 1) measurable_const H.r
  have hsum : ∀ ω, p * H.integral (fun s ω => B.W s ω j) T ω ≤
      (∑ i ∈ Finset.range H.r, (∑ l, a' i ω l * dW B (t' i) (t' (i + 1)) ω l
        - 1 / 2 * (∑ l, a' i ω l ^ 2) * ((t' (i + 1) - t' i : ℝ≥0) : ℝ))) + p ^ 2 * c ^ 2 * T / 2 := by
    intro ω
    have hle : ∀ x : Fin (H.r + 1), H.t x ≤ T := fun x => by
      exact (H.mono (Fin.le_last x)).trans H.finish.le
    have e1 : ∀ i : Fin H.r, ∑ l, a' i ω l * dW B (t' i) (t' (i + 1)) ω l =
        p * (H.ξ i ω * (B.W (min (H.t i.succ) T) ω j - B.W (min (H.t i.castSucc) T) ω j)) := by
      intro i
      rw [Finset.sum_eq_single j]
      · simp only [ha', i.2, dif_pos, if_true, Fin.eta]
        rw [ht1, ht2, min_eq_left (hle _), min_eq_left (hle _)]
        simp only [dW]; ring
      · intro l _ hl; simp [ha', hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e2 : ∀ i : Fin H.r, ∑ l, a' i ω l ^ 2 = p ^ 2 * H.ξ i ω ^ 2 := by
      intro i
      rw [Finset.sum_eq_single j]
      · simp only [ha', i.2, dif_pos, if_true, Fin.eta]; ring
      · intro l _ hl; simp [ha', hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e3 : ∑ i ∈ Finset.range H.r, ((t' (i + 1) - t' i : ℝ≥0) : ℝ) = T := by
      have : ∀ i, ((t' (i + 1) - t' i : ℝ≥0) : ℝ) = (t' (i + 1) : ℝ) - t' i := fun i =>
        NNReal.coe_sub (ht'm (Nat.le_succ i))
      simp only [this]
      rw [Finset.sum_range_sub (fun i => (t' i : ℝ))]
      have h0 : t' 0 = 0 := (congrArg H.t (Fin.ext (by simp))).trans H.start
      have hr : t' H.r = T := (congrArg H.t (Fin.ext (by simp))).trans H.finish
      rw [h0, hr]; simp
    rw [Finset.sum_sub_distrib]
    have e4 : ∑ i ∈ Finset.range H.r, 1 / 2 * (∑ l, a' i ω l ^ 2) * ((t' (i + 1) - t' i : ℝ≥0) : ℝ)
        ≤ p ^ 2 * c ^ 2 * T / 2 := by
      calc _ ≤ ∑ i ∈ Finset.range H.r, 1 / 2 * (p ^ 2 * c ^ 2) * ((t' (i + 1) - t' i : ℝ≥0) : ℝ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := Finset.mem_range.1 hi
            rw [e2 ⟨i, hi'⟩]
            have h1 : H.ξ ⟨i, hi'⟩ ω ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 (hH _ ω)).1 (abs_le.1 (hH _ ω)).2
            have h2 : (0 : ℝ) ≤ ((t' (i + 1) - t' i : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
            have h3 : 0 ≤ p ^ 2 := sq_nonneg p
            gcongr
        _ = p ^ 2 * c ^ 2 * T / 2 := by rw [← Finset.mul_sum, e3]; ring
    have e5 : p * H.integral (fun s ω => B.W s ω j) T ω =
        ∑ i ∈ Finset.range H.r, ∑ l, a' i ω l * dW B (t' i) (t' (i + 1)) ω l := by
      rw [Finset.sum_range (fun i => ∑ l, a' i ω l * dW B (t' i) (t' (i + 1)) ω l)]
      simp only [SimpleIntegrand.integral, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (e1 i).symm
    rw [e5]; linarith
  calc _ ≤ ∫⁻ ω, 1 * ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range H.r,
        (∑ l, a' i ω l * dW B (t' i) (t' (i + 1)) ω l
        - 1 / 2 * (∑ l, a' i ω l ^ 2) * ((t' (i + 1) - t' i : ℝ≥0) : ℝ)))) *
          ENNReal.ofReal (Real.exp (p ^ 2 * c ^ 2 * T / 2)) ∂B.P := by
        refine lintegral_mono fun ω => ?_
        simp only
        rw [one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hsum ω))
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, key]
        simp

/-- Exponential moments of Itô integrals with bounded integrand. -/
theorem exp_ito {j : Fin d} {H J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) {c : ℝ} (hc : 0 ≤ c)
    (hH : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |H t ω| ≤ c) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (p * J T ω)) ∂B.P ≤
      ENNReal.ofReal (Real.exp (p ^ 2 * c ^ 2 * T / 2)) := by
  obtain ⟨Hs, h1, -⟩ := hJ.2.2
  have h1' : Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      ‖(clipS B (Hs m) c).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) ?_
    intro m
    refine lintegral_mono_ae ?_
    filter_upwards [hH] with ω hω
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [clipS_eval B _ hc]
    have hs' : s.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
    gcongr
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (clip_dist (hω _ hs'))
  have h2 := ito_approx B hJ (fun m => clipS B (Hs m) c) h1' le_rfl
  obtain ⟨s, hs, hae⟩ := ae_subseq (fun m => (simple_int_memLp B (clipS B (Hs m) c) j T).1)
    (ito_meas B hJ T) h2
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (p * J T ω)) ∂B.P
      = ∫⁻ ω, liminf (fun m => ENNReal.ofReal (Real.exp (p *
          (clipS B (Hs (s m)) c).integral (fun s ω => B.W s ω j) T ω))) atTop ∂B.P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        refine (Tendsto.liminf_eq ?_).symm
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          ((Real.continuous_exp.tendsto _).comp (hω.const_mul p))
    _ ≤ liminf (fun m => ∫⁻ ω, ENNReal.ofReal (Real.exp (p *
          (clipS B (Hs (s m)) c).integral (fun s ω => B.W s ω j) T ω)) ∂B.P) atTop := by
        refine lintegral_liminf_le' fun m => ?_
        have := (simple_int_memLp B (clipS B (Hs (s m)) c) j T).1.aemeasurable
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          (Real.measurable_exp.comp_aemeasurable (this.const_mul p))
    _ ≤ ENNReal.ofReal (Real.exp (p ^ 2 * c ^ 2 * T / 2)) := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨m, hm⟩ := hb.exists
        exact hm.trans (exp_simple B _ j (fun i ω => clip_abs hc) p)

end ExpBound

end MFGLib

namespace MFGLib

open WeakMFG.Existence Peng1990.SMP

theorem rpow_tangent {q x y : ℝ} (hq : 1 ≤ |q|) (hx : 0 < x) (hy : 0 < y) :
    y ^ q + q * y ^ (q - 1) * (x - y) ≤ x ^ q := by
  have hu : 0 < x / y := div_pos hx hy
  have h1 : 1 + q * (x / y - 1) ≤ (x / y) ^ q := by
    rcases le_total 0 q with h0 | h0
    · rw [abs_of_nonneg h0] at hq
      have := one_add_mul_self_le_rpow_one_add (s := x / y - 1) (by linarith) hq
      rwa [add_sub_cancel] at this
    · rw [Real.rpow_def_of_pos hu]
      have h2 := Real.add_one_le_exp (Real.log (x / y) * q)
      have h3 := Real.log_le_sub_one_of_pos hu
      nlinarith [mul_le_mul_of_nonpos_right h3 h0]
  have h2 : x ^ q = y ^ q * (x / y) ^ q := by
    rw [← Real.mul_rpow hy.le hu.le]; congr 1; field_simp
  have h3 : y ^ (q - 1) = y ^ q / y := by rw [Real.rpow_sub hy, Real.rpow_one]
  have h4 : 0 < y ^ q := Real.rpow_pos_of_pos hy q
  rw [h2, h3]
  have h5 : y ^ q + q * (y ^ q / y) * (x - y) = y ^ q * (1 + q * (x / y - 1)) := by
    field_simp
  rw [h5]
  exact mul_le_mul_of_nonneg_left h1 h4.le

/-- Jensen's inequality for the density of an image measure. -/
theorem rn_moment {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → X} (hY : Measurable Y) {D : Ω → ℝ} (hD0 : ∀ ω, 0 < D ω)
    (hDi : Integrable D P) {q : ℝ} (hq : 1 ≤ |q|) :
    ∫⁻ x, ((Pma P D).map Y).rnDeriv (P.map Y) x ^ q ∂(P.map Y) ≤
      ∫⁻ ω, ENNReal.ofReal (D ω ^ q) ∂P := by
  have hDm : AEMeasurable (fun ω => ENNReal.ofReal (D ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hDi.1.aemeasurable
  haveI hfin : IsFiniteMeasure (Pma P D) := by
    refine ⟨?_⟩
    rw [Pma, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hDi.lintegral_lt_top
  haveI : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  haveI : IsFiniteMeasure ((Pma P D).map Y) := Measure.isFiniteMeasure_map _ _
  set ρ := (Pma P D).map Y with hρ
  set Λ := P.map Y with hΛ
  have hac : ρ ≪ Λ := (withDensity_absolutelyContinuous P _).map hY
  have hac2 : Λ ≪ ρ := by
    have h1 : P ≪ Pma P D := withDensity_absolutelyContinuous' hDm
      (ae_of_all _ fun ω => by simpa using hD0 ω)
    exact h1.map hY
  set y : X → ℝ := fun x => (ρ.rnDeriv Λ x).toReal with hy
  have hym : Measurable y := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hpos : ∀ᵐ x ∂Λ, 0 < ρ.rnDeriv Λ x ∧ ρ.rnDeriv Λ x ≠ ⊤ :=
    by filter_upwards [hac2.ae_le (Measure.rnDeriv_pos hac), Measure.rnDeriv_ne_top ρ Λ] with x h1 h2
      using ⟨h1, h2⟩
  have hyi : Integrable y Λ := Measure.integrable_toReal_rnDeriv
  have hyY : Integrable (fun ω => y (Y ω)) P :=
    (integrable_map_measure hyi.1 hY.aemeasurable).1 hyi
  have hk : ∀ φ : X → ℝ, Measurable φ →
      ∫ ω, D ω * φ (Y ω) ∂P = ∫ ω, y (Y ω) * φ (Y ω) ∂P := by
    intro φ hφ
    have e1 : ∫ ω, φ (Y ω) ∂(Pma P D) = ∫ ω, D ω * φ (Y ω) ∂P := by
      rw [Pma, integral_withDensity_eq_integral_toReal_smul₀ hDm (ae_of_all _ fun _ => by simp)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (hD0 ω).le]
    have e2 : ∫ x, φ x ∂ρ = ∫ ω, φ (Y ω) ∂(Pma P D) :=
      integral_map hY.aemeasurable hφ.aestronglyMeasurable
    have e3 : ∫ x, y x * φ x ∂Λ = ∫ x, φ x ∂ρ := by
      have := integral_rnDeriv_smul (f := φ) hac
      simpa only [smul_eq_mul] using this
    have e4 : ∫ x, y x * φ x ∂Λ = ∫ ω, y (Y ω) * φ (Y ω) ∂P :=
      integral_map hY.aemeasurable (hym.mul hφ).aestronglyMeasurable
    rw [← e1, ← e2, ← e3, e4]
  -- exhausting sets
  set G : ℕ → Set X := fun n => {x | 1 / ((n : ℝ) + 1) ≤ y x ∧ y x ≤ (n : ℝ) + 1} with hG
  have hGm : ∀ n, MeasurableSet (G n) := fun n =>
    (measurableSet_le measurable_const hym).inter (measurableSet_le hym measurable_const)
  have hGmono : Monotone G := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine ⟨le_trans ?_ hx.1, hx.2.trans (by linarith)⟩
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hGpos : ∀ n x, x ∈ G n → 0 < y x := fun n x hx => lt_of_lt_of_le (by positivity) hx.1
  have hstep : ∀ n, ∫⁻ x in G n, ρ.rnDeriv Λ x ^ q ∂Λ ≤ ∫⁻ ω, ENNReal.ofReal (D ω ^ q) ∂P := by
    intro n
    by_cases htop : ∫⁻ ω, ENNReal.ofReal (D ω ^ q) ∂P = ⊤
    · rw [htop]; exact le_top
    have hDq0 : ∀ ω, 0 ≤ D ω ^ q := fun ω => (Real.rpow_pos_of_pos (hD0 ω) q).le
    have hDqm : AEStronglyMeasurable (fun ω => D ω ^ q) P :=
      (hDi.1.aemeasurable.pow_const q).aestronglyMeasurable
    have hDqi : Integrable (fun ω => D ω ^ q) P := by
      refine ⟨hDqm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hDq0)]
      exact lt_of_le_of_ne le_top htop
    have hb : ∀ r : ℝ, ∃ C, ∀ x ∈ G n, ‖y x ^ r‖ ≤ C := by
      intro r
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := 1 / ((n : ℝ) + 1)) (b := (n : ℝ) + 1)).exists_bound_of_continuousOn
        (f := fun t : ℝ => t ^ r) (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl
          (lt_of_lt_of_le (by positivity) ht.1).ne')
      exact ⟨C, fun x hx => hC (y x) hx⟩
    obtain ⟨C1, hC1⟩ := hb q
    obtain ⟨C2, hC2⟩ := hb (q - 1)
    set g1 : X → ℝ := (G n).indicator (fun x => y x ^ q) with hg1
    set g2 : X → ℝ := (G n).indicator (fun x => q * y x ^ (q - 1)) with hg2
    have hg1m : Measurable g1 := (hym.pow_const q).indicator (hGm n)
    have hg2m : Measurable g2 := ((hym.pow_const (q - 1)).const_mul q).indicator (hGm n)
    have hg1b : ∀ x, ‖g1 x‖ ≤ |C1| := by
      intro x
      by_cases hx : x ∈ G n
      · rw [hg1, Set.indicator_of_mem hx]; exact (hC1 x hx).trans (le_abs_self _)
      · rw [hg1, Set.indicator_of_notMem hx]; simp
    have hg2b : ∀ x, ‖g2 x‖ ≤ |q| * |C2| := by
      intro x
      by_cases hx : x ∈ G n
      · rw [hg2, Set.indicator_of_mem hx, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hC2 x hx).trans (le_abs_self _)) (abs_nonneg _)
      · rw [hg2, Set.indicator_of_notMem hx]; simp; positivity
    have i1 : Integrable (fun ω => g1 (Y ω)) P :=
      Integrable.of_bound (hg1m.comp hY).aestronglyMeasurable |C1| (ae_of_all _ fun ω => hg1b _)
    have i2 : Integrable (fun ω => D ω * g2 (Y ω)) P :=
      hDi.mul_bdd (hg2m.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => hg2b _)
    have i3 : Integrable (fun ω => y (Y ω) * g2 (Y ω)) P :=
      hyY.mul_bdd (hg2m.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => hg2b _)
    have e1 : ∫ ω, g1 (Y ω) ∂P = ∫ ω, (g1 (Y ω) + (D ω * g2 (Y ω) - y (Y ω) * g2 (Y ω))) ∂P := by
      rw [integral_add i1 (isub i2 i3), integral_sub i2 i3, hk g2 hg2m, sub_self, add_zero]
    have e2 : ∫ ω, (g1 (Y ω) + (D ω * g2 (Y ω) - y (Y ω) * g2 (Y ω))) ∂P ≤ ∫ ω, D ω ^ q ∂P := by
      refine integral_mono (i1.add (i2.sub i3)) hDqi fun ω => ?_
      by_cases hx : Y ω ∈ G n
      · simp only [hg1, hg2, Set.indicator_of_mem hx]
        have := rpow_tangent hq (hD0 ω) (hGpos n _ hx)
        linarith
      · simp only [hg1, hg2, Set.indicator_of_notMem hx]
        simpa using hDq0 ω
    calc ∫⁻ x in G n, ρ.rnDeriv Λ x ^ q ∂Λ = ∫⁻ x, ENNReal.ofReal (g1 x) ∂Λ := by
          rw [← lintegral_indicator (hGm n)]
          refine lintegral_congr_ae ?_
          filter_upwards [hpos] with x hx
          by_cases hxG : x ∈ G n
          · rw [hg1, Set.indicator_of_mem hxG, Set.indicator_of_mem hxG,
              ← ENNReal.ofReal_rpow_of_pos (hGpos n x hxG), hy]
            simp only
            rw [ENNReal.ofReal_toReal hx.2]
          · rw [hg1, Set.indicator_of_notMem hxG, Set.indicator_of_notMem hxG]; simp
      _ = ∫⁻ ω, ENNReal.ofReal (g1 (Y ω)) ∂P := lintegral_map hg1m.ennreal_ofReal hY
      _ = ENNReal.ofReal (∫ ω, g1 (Y ω) ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun ω => ?_)]
          simp only [hg1, Pi.zero_apply]
          exact Set.indicator_nonneg (fun x hx => (Real.rpow_pos_of_pos (hGpos n x hx) q).le) _
      _ ≤ ENNReal.ofReal (∫ ω, D ω ^ q ∂P) := ENNReal.ofReal_le_ofReal (e1.trans_le e2)
      _ = ∫⁻ ω, ENNReal.ofReal (D ω ^ q) ∂P :=
          ofReal_integral_eq_lintegral_ofReal hDqi (ae_of_all _ hDq0)
  have hfull : ∀ᵐ x ∂Λ, x ∈ ⋃ n, G n := by
    filter_upwards [hpos] with x hx
    have hyx : 0 < y x := ENNReal.toReal_pos hx.1.ne' hx.2
    obtain ⟨n, hn⟩ := exists_nat_ge (max (y x) (1 / y x))
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
    · have h1 : 1 / y x ≤ (n : ℝ) + 1 := (le_max_right _ _).trans (hn.trans (by linarith))
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hyx] at h1
      linarith
    · exact (le_max_left _ _).trans (hn.trans (by linarith))
  calc ∫⁻ x, ρ.rnDeriv Λ x ^ q ∂Λ = ∫⁻ x in ⋃ n, G n, ρ.rnDeriv Λ x ^ q ∂Λ := by
        rw [Measure.restrict_eq_self_of_ae_mem hfull]
    _ = ⨆ n, ∫⁻ x in G n, ρ.rnDeriv Λ x ^ q ∂Λ :=
        setLIntegral_iUnion_of_directed _ (hGmono.directed_le)
    _ ≤ _ := iSup_le hstep

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]

/-- The Girsanov integrands are bounded by a common constant. -/
theorem theta_bound {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
    {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}
    (hS : Standing B A ψ σ b f g X Xp) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ (μ : Ppsi ψ) (α : ℝ≥0 → Ω → EA), IsAdmissible B A α →
      ∀ l, |theta σ b Xp μ α t ω l| ≤ c := by
  obtain ⟨c, hc⟩ := hS.2.2.1.2.2.2.2.2.2
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  filter_upwards [hc] with ω hω t ht μ α hα l
  have h1 := hω t ht μ (α t ω) (hα.2 t ω)
  exact ((norm_le_pi_norm _ l).trans h1).trans (le_max_left _ _)

theorem density_pos {ψ : Path d T → ℝ} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)} {Xp : Ω → Path d T}
    {μ : Ppsi ψ} {α : ℝ≥0 → Ω → EA} {D : Ω → ℝ} (hD : IsDensity B σ b Xp μ α D) (ω : Ω) :
    0 < D ω := by
  obtain ⟨J, -, h⟩ := hD
  rw [h ω]; exact Real.exp_pos _

theorem density_aesm {ψ : Path d T → ℝ} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)} {Xp : Ω → Path d T}
    {μ : Ppsi ψ} {α : ℝ≥0 → Ω → EA} {D : Ω → ℝ} (hD : IsDensity B σ b Xp μ α D) :
    AEStronglyMeasurable D B.P := by
  obtain ⟨J, hJ, h⟩ := hD
  have hDe : D = fun ω => Real.exp (∑ j, J j T ω -
      (1 / 2) * ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (theta σ b Xp μ α s.toNNReal ω j) ^ 2) := funext h
  rw [hDe]
  refine Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.sub ?_ ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => ito_meas B (hJ j) T
  · refine AEStronglyMeasurable.const_mul ?_ _
    have h1 : AEStronglyMeasurable (fun p : Ω × ℝ => ∑ j, (theta σ b Xp μ α p.2.toNNReal p.1 j) ^ 2)
        (B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (prog_aesm (hJ j).1.1 measurableSet_Icc le_rfl).pow 2
    exact h1.integral_prod_right'

/-- Uniform moment bounds for the densities. -/
theorem density_moment {ψ : Path d T → ℝ} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)} {Xp : Ω → Path d T}
    {c : ℝ} (hc : 0 ≤ c) {μ : Ppsi ψ} {α : ℝ≥0 → Ω → EA}
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ l, |theta σ b Xp μ α t ω l| ≤ c)
    {D : Ω → ℝ} (hD : IsDensity B σ b Xp μ α D) (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (D ω ^ r) ∂B.P ≤
      ENNReal.ofReal (Real.exp (|r| / 2 * (d * c ^ 2 * T))) *
        (1 + ∑ _l : Fin d, ENNReal.ofReal (Real.exp ((r * d) ^ 2 * c ^ 2 * T / 2))) := by
  obtain ⟨J, hJ, h⟩ := hD
  have hpt : ∀ᵐ ω ∂B.P, ENNReal.ofReal (D ω ^ r) ≤
      ENNReal.ofReal (Real.exp (|r| / 2 * (d * c ^ 2 * T))) *
        (1 + ∑ l : Fin d, ENNReal.ofReal (Real.exp ((r * d) * J l T ω))) := by
    filter_upwards [hb] with ω hω
    set I := ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (theta σ b Xp μ α s.toNNReal ω j) ^ 2 with hI
    have hI1 : |I| ≤ d * c ^ 2 * T := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
        (f := fun s => ∑ j, (theta σ b Xp μ α s.toNNReal ω j) ^ 2) (C := d * c ^ 2) (by simp) (by
          intro s hs
          have hs' : s.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc _ ≤ ∑ _j : Fin d, c ^ 2 := Finset.sum_le_sum fun j _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω _ hs' j) 2
            _ = d * c ^ 2 := by simp)
      simpa using this
    have hDr : D ω ^ r = Real.exp (-(r / 2) * I) * Real.exp (∑ l, r * J l T ω) := by
      rw [h ω, ← Real.exp_mul, ← Real.exp_add, ← Finset.mul_sum]
      congr 1; ring
    have h1 : Real.exp (-(r / 2) * I) ≤ Real.exp (|r| / 2 * (d * c ^ 2 * T)) := by
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg, abs_div, abs_two]
      exact mul_le_mul_of_nonneg_left hI1 (by positivity)
    have h2 : Real.exp (∑ l, r * J l T ω) ≤ 1 + ∑ l : Fin d, Real.exp ((r * d) * J l T ω) := by
      rcases isEmpty_or_nonempty (Fin d) with he | hne
      · simp
      · obtain ⟨l0, -, hl0⟩ := Finset.exists_max_image Finset.univ (fun l => r * J l T ω)
          Finset.univ_nonempty
        have h3 : ∑ l, r * J l T ω ≤ (r * d) * J l0 T ω := by
          calc _ ≤ ∑ _l : Fin d, r * J l0 T ω := Finset.sum_le_sum fun l hl => hl0 l hl
            _ = _ := by simp; ring
        have h4 : Real.exp ((r * d) * J l0 T ω) ≤ ∑ l : Fin d, Real.exp ((r * d) * J l T ω) :=
          Finset.single_le_sum (f := fun l => Real.exp ((r * d) * J l T ω))
            (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ l0)
        linarith [Real.exp_le_exp.2 h3]
    have h5 : (1 + ∑ l : Fin d, ENNReal.ofReal (Real.exp ((r * d) * J l T ω))) =
        ENNReal.ofReal (1 + ∑ l : Fin d, Real.exp ((r * d) * J l T ω)) := by
      rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le),
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le]
    rw [h5, ← ENNReal.ofReal_mul (Real.exp_pos _).le, hDr]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le)
  refine (lintegral_mono_ae hpt).trans ?_
  have hm : ∀ l : Fin d, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((r * d) * J l T ω))) B.P :=
    fun l => ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable ((ito_meas B (hJ l) T).aemeasurable.const_mul _))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    lintegral_finsetSum' _ fun l _ => hm l]
  refine mul_le_mul_right (add_le_add (by simp) (Finset.sum_le_sum fun l _ => ?_)) _
  refine exp_ito B (hJ l) hc ?_ (r * d)
  filter_upwards [hb] with ω hω t ht using hω t ht l

theorem density_memLp {ψ : Path d T → ℝ} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)} {Xp : Ω → Path d T}
    {c : ℝ} (hc : 0 ≤ c) {μ : Ppsi ψ} {α : ℝ≥0 → Ω → EA}
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ l, |theta σ b Xp μ α t ω l| ≤ c)
    {D : Ω → ℝ} (hD : IsDensity B σ b Xp μ α D) : MemLp D 2 B.P := by
  refine memLp_two_of_lsq (density_aesm hD) ?_
  have h := density_moment hc hb hD 2
  refine lt_of_le_of_lt (le_of_eq ?_) (h.trans_lt ?_)
  · refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal (density_pos hD ω).le, ← ENNReal.ofReal_pow (density_pos hD ω).le]
    norm_num
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨by simp, ?_⟩)
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

theorem Mq_lt_top {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
    {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
    {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}
    (hS : Standing B A ψ σ b f g X Xp) (q : ℝ) (hq : 1 ≤ |q|) :
    Mq (A := A) B σ b Xp q < ⊤ := by
  obtain ⟨c, hc, hb⟩ := theta_bound hS
  refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.exp (|q| / 2 * (d * c ^ 2 * T))) *
        (1 + ∑ _l : Fin d, ENNReal.ofReal (Real.exp ((q * d) ^ 2 * c ^ 2 * T / 2)))) ?_ ?_
  · refine iSup_le fun μ => iSup_le fun α => iSup_le fun hα => iSup_le fun D => iSup_le fun hD => ?_
    have hb' : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ l, |theta σ b Xp μ α t ω l| ≤ c := by
      filter_upwards [hb] with ω hω t ht l using hω t ht μ α hα l
    exact (rn_moment B.P hS.2.2.1.2.1 (density_pos hD)
      ((density_memLp hc hb' hD).integrable (by norm_num)) hq).trans (density_moment hc hb' hD q)
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨by simp, ?_⟩)
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

end MFGLib

namespace MFGQ

open WeakMFG.Existence

section Abstract
variable {X : Type*} [MeasurableSpace X] (Λ : Measure X)

/-- The class of `f` in `L²(Λ)` (zero if `f ∉ L²`). -/
noncomputable def E2 (f : X → ℝ) : Lp ℝ 2 Λ :=
  open Classical in if h : MemLp f 2 Λ then h.toLp f else 0

variable {Λ}

theorem E2_coe {f : X → ℝ} (h : MemLp f 2 Λ) : E2 Λ f =ᵐ[Λ] f := by
  rw [E2, dif_pos h]; exact h.coeFn_toLp

theorem inner_E2 (h : Lp ℝ 2 Λ) {f : X → ℝ} (hf : MemLp f 2 Λ) :
    inner ℝ h (E2 Λ f) = ∫ x, h x * f x ∂Λ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [E2_coe hf] with x hx
  rw [hx]; simp [mul_comm]

variable (Λ)

/-- The weak-* compact convex set of density functionals. -/
def KM (M : ℝ) : Set (WeakDual ℝ (Lp ℝ 2 Λ)) :=
  {l | l ∈ WeakDual.toStrongDual ⁻¹' (Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 Λ)) (Real.sqrt M)) ∧
    (∀ A, MeasurableSet A → 0 ≤ l (E2 Λ (A.indicator fun _ => 1))) ∧
    l (E2 Λ (fun _ => 1)) = 1 ∧
    ∀ φ : X → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      2 * ∫ x, φ x ∂Λ - l (E2 Λ (fun x => φ x ^ 2)) ≤ M}

theorem KM_compact (M : ℝ) : IsCompact (KM Λ M) := by
  have h1 := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ (Lp ℝ 2 Λ)) (Real.sqrt M)
  refine h1.inter_right (s := WeakDual.toStrongDual ⁻¹' (Metric.closedBall
    (0 : StrongDual ℝ (Lp ℝ 2 Λ)) (Real.sqrt M))) (t := {l | (∀ A, MeasurableSet A →
      0 ≤ l (E2 Λ (A.indicator fun _ => 1))) ∧ l (E2 Λ (fun _ => 1)) = 1 ∧
      ∀ φ : X → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
      2 * ∫ x, φ x ∂Λ - l (E2 Λ (fun x => φ x ^ 2)) ≤ M}) ?_
  have hev : ∀ v : Lp ℝ 2 Λ, Continuous (fun l : WeakDual ℝ (Lp ℝ 2 Λ) => l v) :=
    fun v => WeakDual.eval_continuous v
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · have : {l : WeakDual ℝ (Lp ℝ 2 Λ) | ∀ A, MeasurableSet A →
        0 ≤ l (E2 Λ (A.indicator fun _ => 1))} =
        ⋂ A, ⋂ (_ : MeasurableSet A), {l | 0 ≤ l (E2 Λ (A.indicator fun _ => 1))} := by
      ext; simp
    exact (congrArg IsClosed this).mpr
      (isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le continuous_const (hev _))
  · exact isClosed_eq (hev _) continuous_const
  · have : {l : WeakDual ℝ (Lp ℝ 2 Λ) | ∀ φ : X → ℝ, Measurable φ → (∃ C, ∀ x, |φ x| ≤ C) →
        2 * ∫ x, φ x ∂Λ - l (E2 Λ (fun x => φ x ^ 2)) ≤ M} =
        ⋂ φ : X → ℝ, ⋂ (_ : Measurable φ), ⋂ (_ : ∃ C, ∀ x, |φ x| ≤ C),
          {l | 2 * ∫ x, φ x ∂Λ - l (E2 Λ (fun x => φ x ^ 2)) ≤ M} := by
      ext; simp
    exact (congrArg IsClosed this).mpr
      (isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.sub (hev _)) continuous_const)

theorem KM_convex (M : ℝ) {l l' : WeakDual ℝ (Lp ℝ 2 Λ)} (hl : l ∈ KM Λ M) (hl' : l' ∈ KM Λ M)
    {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s • l + (1 - s) • l' ∈ KM Λ M := by
  have hap : ∀ v, (s • l + (1 - s) • l') v = s * l v + (1 - s) * l' v := fun v => rfl
  have h1' : 0 ≤ 1 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := convex_closedBall (0 : StrongDual ℝ (Lp ℝ 2 Λ)) (Real.sqrt M)
    have := hc hl.1 hl'.1 h0 h1' (by ring)
    exact this
  · intro A hA
    rw [hap]
    exact add_nonneg (mul_nonneg h0 (hl.2.1 A hA)) (mul_nonneg h1' (hl'.2.1 A hA))
  · rw [hap, hl.2.2.1, hl'.2.2.1]; ring
  · intro φ hφ hb
    rw [hap]
    have e1 := mul_le_mul_of_nonneg_left (hl.2.2.2 φ hφ hb) h0
    have e2 := mul_le_mul_of_nonneg_left (hl'.2.2.2 φ hφ hb) h1'
    nlinarith

variable {Λ}

/-- Every measure with the two bounds yields a functional in `KM`. -/
theorem KM_of_measure [IsProbabilityMeasure Λ] {M : ℝ} (hM : 0 ≤ M) (μ : Measure X)
    [IsProbabilityMeasure μ] (h1 : μ ≪ Λ) (h2 : Λ ≪ μ)
    (h3 : ∫⁻ x, μ.rnDeriv Λ x ^ 2 ∂Λ ≤ ENNReal.ofReal M)
    (h4 : ∫⁻ x, Λ.rnDeriv μ x ∂Λ ≤ ENNReal.ofReal M) :
    ∃ l ∈ KM Λ M, ∀ f : X → ℝ, MemLp f 2 Λ → l (E2 Λ f) = ∫ x, f x ∂μ := by
  set h : X → ℝ := fun x => (μ.rnDeriv Λ x).toReal with hh
  have hm : Measurable h := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfin := Measure.rnDeriv_ne_top μ Λ
  have hsq : ∫⁻ x, ‖h x‖ₑ ^ 2 ∂Λ ≤ ENNReal.ofReal M := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h3
    filter_upwards [hfin] with x hx
    rw [hh, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hL2 : eLpNorm h 2 Λ ^ 2 ≤ ENNReal.ofReal M := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := h) (μ := Λ) (p := 2) (by norm_num)
    have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2] at h
    simp only [ENNReal.rpow_natCast] at h
    have h' : eLpNorm (fun x => (μ.rnDeriv Λ x).toReal) 2 Λ ^ 2 =
      ∫⁻ x, ‖(μ.rnDeriv Λ x).toReal‖ₑ ^ 2 ∂Λ := h
    rw [h']; exact hsq
  have hmem : MemLp h 2 Λ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at hL2
    simp at hL2
  set H : Lp ℝ 2 Λ := hmem.toLp h with hH
  have hHc : H =ᵐ[Λ] h := hmem.coeFn_toLp
  have hint : ∀ f : X → ℝ, ∫ x, h x * f x ∂Λ = ∫ x, f x ∂μ := by
    intro f
    have := integral_rnDeriv_smul (f := f) h1
    simpa only [smul_eq_mul] using this
  have hrep : ∀ f : X → ℝ, MemLp f 2 Λ → inner ℝ H (E2 Λ f) = ∫ x, f x ∂μ := by
    intro f hf
    rw [inner_E2 H hf, ← hint f]
    refine integral_congr_ae ?_
    filter_upwards [hHc] with x hx; rw [hx]
  refine ⟨StrongDual.toWeakDual (innerSL ℝ H), ⟨?_, ?_, ?_, ?_⟩, fun f hf => hrep f hf⟩
  · show innerSL ℝ H ∈ Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 Λ)) (Real.sqrt M)
    rw [mem_closedBall_zero_iff, innerSL_apply_norm]
    apply Real.le_sqrt_of_sq_le
    rw [hH, Lp.norm_toLp, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_le_of_le_ofReal hM hL2
  · intro A hA
    show 0 ≤ inner ℝ H (E2 Λ (A.indicator fun _ => 1))
    rw [hrep _ ((memLp_const (1 : ℝ)).indicator hA)]
    exact integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · show inner ℝ H (E2 Λ (fun _ => 1)) = 1
    rw [hrep _ (memLp_const 1)]; simp
  · intro φ hφ ⟨C, hC⟩
    show 2 * ∫ x, φ x ∂Λ - inner ℝ H (E2 Λ (fun x => φ x ^ 2)) ≤ M
    have hC0 : ∀ x, φ x ^ 2 ≤ C ^ 2 := fun x => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    have hφi : Integrable φ Λ := Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ hC)
    have hφ2 : MemLp (fun x => φ x ^ 2) 2 Λ :=
      MemLp.of_bound (hφ.pow_const 2).aestronglyMeasurable (C ^ 2) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hC0 x)
    rw [hrep _ hφ2, ← hint, ← integral_const_mul, ← integral_sub (hφi.const_mul 2)
      ((MFGLib.imul hmem hφ2))]
    have hpos : ∀ᵐ x ∂Λ, 0 < μ.rnDeriv Λ x := h2.ae_le (Measure.rnDeriv_pos h1)
    have hinv := Measure.inv_rnDeriv h2
    have hkey : ∀ᵐ x ∂Λ, 2 * φ x - h x * φ x ^ 2 ≤ (Λ.rnDeriv μ x).toReal := by
      filter_upwards [hpos, hfin, hinv] with x hx hx' hxi
      have hy : 0 < h x := ENNReal.toReal_pos hx.ne' hx'
      have : (Λ.rnDeriv μ x).toReal = (h x)⁻¹ := by
        simp only [Pi.inv_apply] at hxi
        rw [hh]; simp only
        rw [← hxi, ENNReal.toReal_inv, inv_inv]
      rw [this, ← sub_nonneg]
      have : (h x)⁻¹ - (2 * φ x - h x * φ x ^ 2) = (h x)⁻¹ * (h x * φ x - 1) ^ 2 := by
        field_simp; ring
      rw [this]; positivity
    have hi : Integrable (fun x => (Λ.rnDeriv μ x).toReal) Λ := by
      refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
      exact (h4.trans_lt ENNReal.ofReal_lt_top).ne
    refine (integral_mono_ae ((hφi.const_mul 2).sub ((MFGLib.imul hmem hφ2))) hi hkey).trans ?_
    have hfin4 : ∀ᵐ x ∂Λ, Λ.rnDeriv μ x < ⊤ := h2.ae_le (Measure.rnDeriv_lt_top _ _)
    rw [integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable hfin4]
    exact ENNReal.toReal_le_of_le_ofReal hM h4

/-- Every functional in `KM` comes from a measure with the two bounds. -/
theorem measure_of_KM [IsProbabilityMeasure Λ] {M : ℝ} (hM : 0 ≤ M)
    {l : WeakDual ℝ (Lp ℝ 2 Λ)} (hl : l ∈ KM Λ M) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ Λ ∧ Λ ≪ μ ∧
      ∫⁻ x, μ.rnDeriv Λ x ^ 2 ∂Λ ≤ ENNReal.ofReal M ∧
      ∫⁻ x, Λ.rnDeriv μ x ∂Λ ≤ ENNReal.ofReal M ∧
      ∀ f : X → ℝ, MemLp f 2 Λ → Integrable f μ ∧ l (E2 Λ f) = ∫ x, f x ∂μ := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  set H : Lp ℝ 2 Λ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 Λ)).symm (WeakDual.toStrongDual l) with hH
  have hlH : ∀ v, l v = inner ℝ H v := fun v =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Lp ℝ 2 Λ)
      (y := WeakDual.toStrongDual l)).symm
  have hHn : ‖H‖ ≤ Real.sqrt M := by
    rw [hH, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 h1
  have hHm : MemLp H 2 Λ := Lp.memLp H
  have hHsm : StronglyMeasurable H := Lp.stronglyMeasurable H
  have hHi : Integrable H Λ := hHm.integrable (by norm_num)
  have hrep : ∀ f : X → ℝ, MemLp f 2 Λ → l (E2 Λ f) = ∫ x, H x * f x ∂Λ := fun f hf => by
    rw [hlH, inner_E2 H hf]
  have hH0 : 0 ≤ᵐ[Λ] H := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hHi fun A hA _ => ?_
    have := h2 A hA
    rw [hrep _ ((memLp_const (1 : ℝ)).indicator hA)] at this
    refine this.trans (le_of_eq ?_)
    rw [← integral_indicator hA]
    congr 1; funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hHint : ∫ x, H x ∂Λ = 1 := by
    have := h3
    rw [hrep _ (memLp_const 1)] at this
    simpa using this
  set μ := Λ.withDensity (fun x => ENNReal.ofReal (H x)) with hμ
  have hHe : Measurable (fun x => ENNReal.ofReal (H x)) := hHsm.measurable.ennreal_ofReal
  have hμp : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hHi hH0, hHint, ENNReal.ofReal_one]
  have hac : μ ≪ Λ := withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv Λ =ᵐ[Λ] fun x => ENNReal.ofReal (H x) :=
    Measure.rnDeriv_withDensity Λ hHe
  -- the lower bound
  have hinvle : ∫⁻ x, (ENNReal.ofReal (H x))⁻¹ ∂Λ ≤ ENNReal.ofReal M := by
    set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
    have hεp : ∀ n, 0 < ε n := fun n => by positivity
    set φ : ℕ → X → ℝ := fun n x => (max (H x) (ε n))⁻¹ with hφ
    have hmp : ∀ n x, 0 < max (H x) (ε n) := fun n x => lt_max_of_lt_right (hεp n)
    have hφm : ∀ n, Measurable (φ n) := fun n => (hHsm.measurable.max measurable_const).inv
    have hφ0 : ∀ n x, 0 ≤ φ n x := fun n x => (inv_pos.2 (hmp n x)).le
    have hφb : ∀ n x, φ n x ≤ (ε n)⁻¹ := fun n x =>
      inv_anti₀ (hεp n) (le_max_right _ _)
    have hφi : ∀ n, Integrable (φ n) Λ := fun n =>
      Integrable.of_bound (hφm n).aestronglyMeasurable (ε n)⁻¹ (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hφ0 n x)]; exact hφb n x)
    have hφ2 : ∀ n, MemLp (fun x => φ n x ^ 2) 2 Λ := fun n =>
      MemLp.of_bound ((hφm n).pow_const 2).aestronglyMeasurable ((ε n)⁻¹ ^ 2) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hφ0 n x) (hφb n x) 2)
    have hφM : ∀ n, ∫ x, φ n x ∂Λ ≤ M := by
      intro n
      have h := h4 (φ n) (hφm n) ⟨(ε n)⁻¹, fun x => by rw [abs_of_nonneg (hφ0 n x)]; exact hφb n x⟩
      rw [hrep _ (hφ2 n), ← integral_const_mul, ← integral_sub ((hφi n).const_mul 2)
        ((MFGLib.imul hHm (hφ2 n)))] at h
      refine le_trans (integral_mono_ae (hφi n) (((hφi n).const_mul 2).sub
        ((MFGLib.imul hHm (hφ2 n)))) ?_) h
      filter_upwards [hH0] with x hx
      have e1 : H x * φ n x ≤ 1 := by
        rw [hφ]; simp only
        rw [← div_eq_mul_inv, div_le_one (hmp n x)]
        exact le_max_left _ _
      have e2 := hφ0 n x
      show φ n x ≤ 2 * φ n x - H x * φ n x ^ 2
      nlinarith [mul_le_mul_of_nonneg_right e1 e2]
    have hlim : ∀ᵐ x ∂Λ, Tendsto (fun n => ENNReal.ofReal (φ n x)) atTop
        (𝓝 (ENNReal.ofReal (H x))⁻¹) := by
      filter_upwards [hH0] with x hx
      have hx' : (0 : ℝ) ≤ H x := hx
      have e1 : ∀ n, ENNReal.ofReal (φ n x) = (ENNReal.ofReal (max (H x) (ε n)))⁻¹ := fun n =>
        ENNReal.ofReal_inv_of_pos (hmp n x)
      simp_rw [e1]
      refine ((continuous_inv (G := ℝ≥0∞)).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
      have e2 : Tendsto (fun n => max (H x) (ε n)) atTop (𝓝 (max (H x) 0)) :=
        tendsto_const_nhds.max tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [max_eq_left hx'] at e2
    calc ∫⁻ x, (ENNReal.ofReal (H x))⁻¹ ∂Λ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (φ n x)) atTop ∂Λ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx using hx.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (φ n x) ∂Λ) atTop :=
          lintegral_liminf_le fun n => (hφm n).ennreal_ofReal
      _ ≤ ENNReal.ofReal M := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hφi n) (ae_of_all _ (hφ0 n))]
          exact ENNReal.ofReal_le_ofReal (hφM n)
  have hpos : ∀ᵐ x ∂Λ, ENNReal.ofReal (H x) ≠ 0 := by
    have := ae_lt_top hHe.inv (hinvle.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [this] with x hx
    simpa using hx
  have hac2 : Λ ≪ μ := withDensity_absolutelyContinuous' hHe.aemeasurable hpos
  refine ⟨μ, hμp, hac, hac2, ?_, ?_, ?_⟩
  · have e1 : ∫⁻ x, μ.rnDeriv Λ x ^ 2 ∂Λ = ∫⁻ x, ‖H x‖ₑ ^ 2 ∂Λ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn, hH0] with x hx hx0
      rw [hx, Real.enorm_eq_ofReal hx0]
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := H) (μ := Λ) (p := 2) (by norm_num)
    have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2] at h
    simp only [ENNReal.rpow_natCast] at h
    rw [e1, ← h]
    have e2 : eLpNorm H 2 Λ = ENNReal.ofReal ‖H‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top H)]
    have e3 : eLpNorm H ((2 : ℝ≥0) : ℝ≥0∞) Λ = ENNReal.ofReal ‖H‖ := e2
    rw [e3, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖H‖ ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hHn 2
      _ = M := Real.sq_sqrt hM
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hinvle
    have := Measure.inv_rnDeriv hac2
    filter_upwards [this, hrn] with x hx hx2
    rw [← hx2, ← hx]; simp
  · intro f hf
    have e1 : ∫ x, f x ∂μ = ∫ x, H x * f x ∂Λ := by
      rw [hμ, integral_withDensity_eq_integral_toReal_smul hHe (ae_of_all _ fun _ => by simp)]
      refine integral_congr_ae ?_
      filter_upwards [hH0] with x hx
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
    refine ⟨?_, by rw [hrep f hf, e1]⟩
    rw [hμ, integrable_withDensity_iff_integrable_smul₀' hHe.aemeasurable
      (ae_of_all _ fun _ => by simp)]
    refine ((MFGLib.imul hHm hf)).congr ?_
    filter_upwards [hH0] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

end Abstract

section Main
variable {d : ℕ} {T : ℝ≥0} {ψ : Path d T → ℝ}

theorem Ppsi_ext {μ ν : Ppsi ψ} (h : μ.toMeasure = ν.toMeasure) : μ = ν := by
  cases μ; cases ν; simp only at h; subst h; rfl

theorem Bpsi_L2 {Λ : Measure (Path d T)} (hψ : PsiHyp ψ)
    (hψ2 : ∫⁻ x, ENNReal.ofReal (ψ x) ^ 2 ∂Λ < ⊤) {f : Path d T → ℝ} (hf : Measurable f)
    (hc : ∃ c : ℝ, ∀ x, |f x| ≤ c * ψ x) : MemLp f 2 Λ := by
  have h1 : MemLp ψ 2 Λ := by
    refine ⟨hψ.1.aestronglyMeasurable, ?_⟩
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := ψ) (μ := Λ) (p := 2) (by norm_num)
    have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2] at h
    simp only [ENNReal.rpow_natCast] at h
    have h3 : ∫⁻ x, ‖ψ x‖ₑ ^ 2 ∂Λ = ∫⁻ x, ENNReal.ofReal (ψ x) ^ 2 ∂Λ :=
      lintegral_congr fun x => by rw [Real.enorm_eq_ofReal (zero_le_one.trans (hψ.2 x))]
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    have hcon' : eLpNorm ψ ((2 : ℝ≥0) : ℝ≥0∞) Λ = ⊤ := hcon
    rw [hcon', h3] at h
    rw [← h] at hψ2
    simp at hψ2
  obtain ⟨c, hc⟩ := hc
  refine (h1.const_mul c).mono hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hc x).trans (le_abs_self _)

/-- Topological part of Proposition 7.8 for the abstract set. -/
theorem Q_props {Λ : Measure (Path d T)} [IsProbabilityMeasure Λ] (hψ : PsiHyp ψ)
    (hψ2 : ∫⁻ x, ENNReal.ofReal (ψ x) ^ 2 ∂Λ < ⊤) {M : ℝ≥0∞} (hM : M ≠ ⊤) (Q : Set (Ppsi ψ))
    (hQ : Q = {μ : Ppsi ψ | MEquiv μ.toMeasure Λ ∧ ∫⁻ x, (μ.toMeasure.rnDeriv Λ x) ^ 2 ∂Λ ≤ M ∧
      ∫⁻ x, Λ.rnDeriv μ.toMeasure x ∂Λ ≤ M}) :
    (∀ μ ∈ Q, ∀ μ' ∈ Q, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∀ ν : Ppsi ψ, ν.toMeasure = ENNReal.ofReal s • μ.toMeasure +
        ENNReal.ofReal (1 - s) • μ'.toMeasure → ν ∈ Q) ∧
    IsCompact Q ∧ TopologicalSpace.MetrizableSpace Q ∧
    TopologicalSpace.induced (Subtype.val : Q → Ppsi ψ) (tauTop ψ (fun _ => 1)) =
      TopologicalSpace.induced (Subtype.val : Q → Ppsi ψ) (tauTop ψ ψ) := by
  classical
  set m := M.toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hMm : ENNReal.ofReal m = M := ENNReal.ofReal_toReal hM
  have hB : ∀ f : Bpsi ψ, MemLp f.1 2 Λ := fun f => Bpsi_L2 hψ hψ2 f.2.1 f.2.2
  have hA : ∀ μ ∈ Q, ∃ l ∈ KM Λ m, ∀ f : Path d T → ℝ, MemLp f 2 Λ →
      l (E2 Λ f) = ∫ x, f x ∂μ.toMeasure := by
    intro μ hμ
    rw [hQ] at hμ
    haveI := μ.isProb
    exact KM_of_measure hm0 μ.toMeasure hμ.1.1 hμ.1.2 (by rw [hMm]; exact hμ.2.1)
      (by rw [hMm]; exact hμ.2.2)
  have hBk : ∀ l ∈ KM Λ m, ∃ μ ∈ Q, ∀ f : Path d T → ℝ, MemLp f 2 Λ →
      l (E2 Λ f) = ∫ x, f x ∂μ.toMeasure := by
    intro l hl
    obtain ⟨μ, h1, h2, h3, h4, h5, h6⟩ := measure_of_KM hm0 hl
    have hψi := (h6 ψ (Bpsi_L2 hψ hψ2 hψ.1 ⟨1, fun x => by
      rw [one_mul, abs_of_nonneg (zero_le_one.trans (hψ.2 x))]⟩)).1
    refine ⟨⟨μ, h1, hψi.lintegral_lt_top⟩, ?_, fun f hf => (h6 f hf).2⟩
    rw [hQ]
    exact ⟨⟨h2, h3⟩, by rw [hMm] at h4; exact h4, by rw [hMm] at h5; exact h5⟩
  have hdet : ∀ μ ν : Ppsi ψ, (∀ A : Set (Path d T), MeasurableSet A →
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂μ.toMeasure =
      ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ν.toMeasure) → μ = ν := by
    intro μ ν h
    haveI := μ.isProb
    haveI := ν.isProb
    apply Ppsi_ext
    ext A hA
    have := h A hA
    rw [integral_indicator_const _ hA, integral_indicator_const _ hA] at this
    simp only [smul_eq_mul, mul_one] at this
    exact (measureReal_eq_measureReal_iff).1 this
  have hind : ∀ A : Set (Path d T), MeasurableSet A →
      MemLp (A.indicator (fun _ => (1 : ℝ))) 2 Λ := fun A hA => (memLp_const 1).indicator hA
  -- the parametrization
  choose Θ hΘQ hΘ using hBk
  have hΘs : ∀ μ ∈ Q, ∀ l (hl : l ∈ KM Λ m), (∀ f : Path d T → ℝ, MemLp f 2 Λ →
      l (E2 Λ f) = ∫ x, f x ∂μ.toMeasure) → Θ l hl = μ := by
    intro μ hμ l hl h
    refine hdet _ _ fun A hA => ?_
    rw [← hΘ l hl _ (hind A hA), h _ (hind A hA)]
  let Θ' : KM Λ m → Ppsi ψ := fun l => Θ l.1 l.2
  have hΘc : Continuous Θ' := by
    refine continuous_induced_rng.2 (continuous_pi fun f => ?_)
    have : ((fun (μ : Ppsi ψ) (f : Bpsi ψ) => ∫ x, f.1 x ∂μ.toMeasure) ∘ Θ') = fun l f =>
        ∫ x, f.1 x ∂(Θ' l).toMeasure := rfl
    simp only [Function.comp]
    have h2 : (fun l : KM Λ m => ∫ x, f.1 x ∂(Θ' l).toMeasure) = fun l => l.1 (E2 Λ f.1) := by
      funext l; exact (hΘ l.1 l.2 f.1 (hB f)).symm
    rw [h2]
    exact (WeakDual.eval_continuous _).comp continuous_subtype_val
  have hrange : Set.range Θ' = Q := by
    ext μ
    constructor
    · rintro ⟨l, rfl⟩; exact hΘQ l.1 l.2
    · intro hμ
      obtain ⟨l, hl, h⟩ := hA μ hμ
      exact ⟨⟨l, hl⟩, hΘs μ hμ l hl h⟩
  haveI : CompactSpace (KM Λ m) := isCompact_iff_compactSpace.1 (KM_compact Λ m)
  have hcomp : IsCompact Q := by rw [← hrange]; exact isCompact_range hΘc
  haveI : CompactSpace Q := isCompact_iff_compactSpace.1 hcomp
  -- comparison with weak convergence
  let ι : Ppsi ψ → ProbabilityMeasure (Path d T) := fun μ => ⟨μ.toMeasure, μ.isProb⟩
  have hιinj : Function.Injective ι := by
    intro μ ν h
    exact Ppsi_ext (congrArg Subtype.val h)
  have hι1 : @Continuous _ _ (tauTop ψ (fun _ => 1)) _ ι := by
    letI := tauTop ψ (fun _ => 1)
    rw [continuous_iff_continuousAt]
    intro μ
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).2 fun f => ?_
    let f' : Bpsi (d := d) (T := T) (fun _ => 1) := ⟨f, f.continuous.measurable, ‖f‖, fun x => by
      rw [mul_one]; exact f.norm_coe_le_norm x⟩
    have h1 : Continuous (fun (μ : Ppsi ψ) (f : Bpsi (d := d) (T := T) (fun _ => 1)) =>
      ∫ x, f.1 x ∂μ.toMeasure) := continuous_induced_dom
    exact ((continuous_apply f').comp h1).tendsto μ
  have hle : tauTop ψ ψ ≤ tauTop ψ (fun _ => 1) := by
    refine continuous_iff_le_induced.1 ?_
    letI := tauTop ψ ψ
    refine continuous_pi fun f => ?_
    obtain ⟨c, hc⟩ := f.2.2
    let f' : Bpsi ψ := ⟨f.1, f.2.1, |c|, fun x => by
      have h1 := hc x
      have h2 := hψ.2 x
      have h3 := le_abs_self c
      have h4 := abs_nonneg c
      simp only [mul_one] at h1
      nlinarith⟩
    have h1 : Continuous (fun (μ : Ppsi ψ) (f : Bpsi ψ) => ∫ x, f.1 x ∂μ.toMeasure) :=
      continuous_induced_dom
    exact (continuous_apply f').comp h1
  have hιψ : Continuous (fun μ : Q => ι μ.1) := by
    have h1 : @Continuous _ _ (tauTop ψ ψ) _ ι := continuous_iff_le_induced.2
      (hle.trans (continuous_iff_le_induced.1 hι1))
    exact h1.comp continuous_subtype_val
  have hemb : Topology.IsClosedEmbedding (fun μ : Q => ι μ.1) :=
    hιψ.isClosedEmbedding (hιinj.comp Subtype.val_injective)
  refine ⟨?_, hcomp, hemb.isEmbedding.metrizableSpace, ?_⟩
  · intro μ hμ μ' hμ' s h0 h1 ν hν
    obtain ⟨l, hl, hlμ⟩ := hA μ hμ
    obtain ⟨l', hl', hlμ'⟩ := hA μ' hμ'
    have hl'' := KM_convex Λ m hl hl' h0 h1
    have : Θ _ hl'' = ν := by
      refine hdet _ _ fun A hA' => ?_
      rw [← hΘ _ hl'' _ (hind A hA')]
      have hap : (s • l + (1 - s) • l') (E2 Λ (A.indicator fun _ => 1)) =
        s * l (E2 Λ (A.indicator fun _ => 1)) + (1 - s) * l' (E2 Λ (A.indicator fun _ => 1)) := rfl
      rw [hap, hlμ _ (hind A hA'), hlμ' _ (hind A hA'), hν]
      haveI := μ.isProb
      haveI := μ'.isProb
      have hi : ∀ (ρ : Measure (Path d T)) [IsProbabilityMeasure ρ],
          Integrable (A.indicator (fun _ => (1 : ℝ))) ρ := fun ρ _ =>
        (integrable_const 1).indicator hA'
      rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
        ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
    rw [← this]
    exact hΘQ _ hl''
  · apply le_antisymm
    · -- `τ₁ ≤ induced ι = τ_ψ` on `Q`
      have e1 : TopologicalSpace.induced (Subtype.val : Q → Ppsi ψ) (tauTop ψ ψ) =
          TopologicalSpace.induced (fun μ : Q => ι μ.1) inferInstance := hemb.isEmbedding.eq_induced
      rw [e1]
      have e2 : TopologicalSpace.induced (fun μ : Q => ι μ.1) inferInstance =
          TopologicalSpace.induced (Subtype.val : Q → Ppsi ψ)
            (TopologicalSpace.induced ι inferInstance) := by rw [induced_compose]; rfl
      rw [e2]
      exact induced_mono (continuous_iff_le_induced.1 hι1)
    · exact induced_mono hle

end Main

end MFGQ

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

open WeakMFG.Existence

theorem solution {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type*} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hE : CondE B A ψ b f g Xp) (t : ℝ≥0) (x : Path d T) :
    ContinuousOn (fun p : Ppsi ψ × PA A × (Fin d → ℝ) => Ham σ b f t x p.1 p.2.1 p.2.2)
      (Qset B A σ b Xp ×ˢ Set.univ) ∧
    ∀ (q : PA A) (p : Qset B A σ b Xp × (Fin d → ℝ)),
      UHCAt (fun p : Qset B A σ b Xp × (Fin d → ℝ) => Amax σ b f t x p.1.1 q p.2) p := by
  haveI := B.isProb
  have hXm : Measurable Xp := hS.2.2.1.2.1
  haveI : IsProbabilityMeasure (lawX B Xp) := Measure.isProbabilityMeasure_map hXm.aemeasurable
  have hψ2 : ∫⁻ x, ENNReal.ofReal (ψ x) ^ 2 ∂(lawX B Xp) < ⊤ := by
    rw [lawX, lintegral_map (hS.1.1.ennreal_ofReal.pow_const 2) hXm]
    exact hS.2.2.1.2.2.2.2.1
  have hM : Mbound B A σ b Xp ≠ ⊤ := (max_lt (MFGLib.Mq_lt_top hS 2 (by norm_num))
    (MFGLib.Mq_lt_top hS (-1) (by norm_num))).ne
  exact MFGH.lemma79 hS hE (MFGQ.Q_props hS.1 hψ2 hM _ rfl).2.2.1 t x
