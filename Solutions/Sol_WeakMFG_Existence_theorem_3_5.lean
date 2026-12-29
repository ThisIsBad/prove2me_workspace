import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_WeakMFG_Existence_Model
import Definitions.Def_WeakMFG_Existence_Hyp
import Definitions.Def_WeakMFG_Existence_Reward
import Definitions.Def_WeakMFG_Existence_FixedPoint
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

namespace MFGD

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB

section Meas

theorem prog_sub {Ω β : Type*} {m : MeasurableSpace Ω} [TopologicalSpace β] {t : ℝ≥0}
    {φ : ℝ≥0 → Ω → β} (h : StronglyMeasurable (fun p : Set.Iic t × Ω => φ p.1 p.2)) :
    StronglyMeasurable (fun p : Ω × ℝ => φ (min p.2.toNNReal t) p.1) := by
  have h2 : Measurable (fun p : Ω × ℝ =>
      ((⟨min p.2.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic t), p.1)) :=
    (((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk).prodMk
      measurable_fst
  exact h.comp_measurable h2

theorem int_sub {Ω : Type*} {m : MeasurableSpace Ω} {t : ℝ≥0} {φ : ℝ≥0 → Ω → ℝ}
    (h : StronglyMeasurable (fun p : Set.Iic t × Ω => φ p.1 p.2)) {S : Set ℝ}
    (hS : MeasurableSet S) (hSt : ∀ s ∈ S, s ≤ t) :
    StronglyMeasurable (fun ω => ∫ s in S, φ s.toNNReal ω) := by
  have h1 := (prog_sub h).integral_prod_right' (ν := volume.restrict S)
  refine (congrArg StronglyMeasurable ?_).mp h1
  funext ω
  refine setIntegral_congr_fun hS fun s hs => ?_
  have : min s.toNNReal t = s.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 (hSt s hs))
  simp only [this]

end Meas

section Dyadic

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : Base d T Ω}

/-- Mesh. -/
noncomputable def msh (T : ℝ≥0) (N : ℕ) : ℝ≥0 := T / (N + 1)

/-- Average of `H` over the previous interval of the partition. -/
noncomputable def avg (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (N i : ℕ) (ω : Ω) : ℝ :=
  if i = 0 then 0 else ((msh T N : ℝ≥0) : ℝ)⁻¹ *
    ∫ s in Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N), H s.toNNReal ω

theorem msh_mul (T : ℝ≥0) (N : ℕ) : ((N : ℝ≥0) + 1) * msh T N = T := by
  rw [msh, mul_div_cancel₀]
  positivity

theorem avg_meas {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive B.filt H) (N i : ℕ) :
    StronglyMeasurable[B.filt ((i : ℝ≥0) * msh T N)] (avg T H N i) := by
  by_cases hi : i = 0
  · have : avg T H N i = fun _ => (0 : ℝ) := by funext ω; simp [avg, hi]
    rw [this]; exact stronglyMeasurable_const
  · have h1 := int_sub (m := B.filt ((i : ℝ≥0) * msh T N)) (hH ((i : ℝ≥0) * msh T N))
      (S := Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N)) measurableSet_Ioc
      (fun s hs => by push_cast; exact hs.2)
    have : avg T H N i = fun ω => ((msh T N : ℝ≥0) : ℝ)⁻¹ *
        ∫ s in Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N), H s.toNNReal ω := by
      funext ω; simp [avg, hi]
    rw [this]
    exact h1.const_mul _

theorem Ioc_part {N i : ℕ} (hi : i ≠ 0) (hiN : i ≤ N + 1) :
    Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N) ⊆ Set.Icc (0 : ℝ) T := by
  intro s hs
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
  have h2 : (i : ℝ) ≤ N + 1 := by exact_mod_cast hiN
  have h3 : ((N : ℝ) + 1) * msh T N = T := by exact_mod_cast msh_mul T N
  have h4 : (0 : ℝ) ≤ msh T N := NNReal.coe_nonneg _
  exact ⟨(mul_nonneg (by linarith) h4).trans hs.1.le,
    hs.2.trans ((mul_le_mul_of_nonneg_right h2 h4).trans h3.le)⟩

theorem avg_abs {H : ℝ≥0 → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) {ω : Ω} (h : ∀ t ≤ T, |H t ω| ≤ c)
    {N i : ℕ} (hiN : i ≤ N + 1) : |avg T H N i ω| ≤ c := by
  by_cases hi : i = 0
  · simp [avg, hi, hc]
  · simp only [avg, hi, if_false]
    have h4 : (0 : ℝ) ≤ msh T N := NNReal.coe_nonneg _
    have hvol : volume.real (Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N)) = msh T N := by
      rw [measureReal_def, Real.volume_Ioc]
      have : (i : ℝ) * msh T N - ((i : ℝ) - 1) * msh T N = msh T N := by ring
      rw [this, ENNReal.toReal_ofReal h4]
    have h5 : ‖∫ s in Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N), H s.toNNReal ω‖ ≤
        c * msh T N := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N)) (f := fun s => H s.toNNReal ω) (C := c)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (fun s hs => h _ (Real.toNNReal_le_iff_le_coe.2 (Ioc_part hi hiN hs).2))
      rwa [hvol] at this
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 h4)]
    rw [Real.norm_eq_abs] at h5
    rcases h4.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hc
    · calc ((msh T N : ℝ≥0) : ℝ)⁻¹ * |∫ s in Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N), H s.toNNReal ω|
          ≤ ((msh T N : ℝ≥0) : ℝ)⁻¹ * (c * msh T N) :=
            mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 h4)
        _ = c := by field_simp

theorem avg_sq {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) {N i : ℕ} (hiN : i ≤ N + 1) :
    ∫⁻ ω, ‖avg T H N i ω‖ₑ ^ 2 ∂B.P < ⊤ := by
  by_cases hi : i = 0
  · simp [avg, hi]
  · simp only [avg, hi, if_false, enorm_mul, mul_pow]
    have hv : volume (Set.Ioc (((i : ℝ) - 1) * msh T N) (i * msh T N)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have he : ‖((msh T N : ℝ≥0) : ℝ)⁻¹‖ₑ ^ 2 ≠ ⊤ := by simp
    rw [lintegral_const_mul' _ _ he]
    refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 he) ?_
    refine lt_of_le_of_lt (lintegral_mono fun ω => (cs_enorm le_rfl _).trans
      (mul_le_mul_right (lintegral_mono_set (Ioc_part hi hiN)) _)) ?_
    rw [lintegral_const_mul' _ _ hv]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hv) hH.2

/-- The dyadic approximation as a simple integrand. -/
noncomputable def dy (H : ℝ≥0 → Ω → ℝ) (hH : L2F B.filt B.P T H) (N : ℕ) :
    SimpleIntegrand B.filt B.P T where
  r := N + 1
  t i := (i : ℕ) * msh T N
  mono := fun i j hij => by
    have : ((i : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0) := by exact_mod_cast hij
    exact mul_le_mul_left this _
  start := by simp
  finish := by
    simp only [Fin.val_last]
    push_cast
    exact msh_mul T N
  ξ i := avg T H N i
  meas i := by
    exact avg_meas hH.1 N i
  sq i := avg_sq hH (by omega)

theorem dy_eval (H : ℝ≥0 → Ω → ℝ) (hH : L2F B.filt B.P T H) (N : ℕ) {i : ℕ} (hi : i < N + 1)
    {s : ℝ≥0} (h1 : (i : ℝ≥0) * msh T N < s) (h2 : s ≤ ((i : ℝ≥0) + 1) * msh T N) (ω : Ω) :
    (dy H hH N).eval s ω = avg T H N i ω := by
  have h0 : ∀ k : Fin (N + 1), (((k : ℕ) : ℝ≥0) * msh T N < s ∧ s ≤ (((k : ℕ) + 1 : ℕ) : ℝ≥0) * msh T N) →
      (k : ℕ) = i := by
    intro k hk
    have hk2 := hk.2
    push_cast at hk2
    rcases lt_trichotomy (k : ℕ) i with h | h | h
    · have : (((k : ℕ) : ℝ≥0) + 1) ≤ (i : ℝ≥0) := by exact_mod_cast h
      exact absurd (hk2.trans (mul_le_mul_left this _)) (not_le.2 h1)
    · exact h
    · have : ((i : ℝ≥0) + 1) ≤ ((k : ℕ) : ℝ≥0) := by exact_mod_cast h
      exact absurd (h2.trans (mul_le_mul_left this _)) (not_le.2 hk.1)
  show ∑ k : Fin (N + 1), (if ((k.castSucc : ℕ) : ℝ≥0) * msh T N < s ∧
    s ≤ ((k.succ : ℕ) : ℝ≥0) * msh T N then avg T H N k ω else 0) = avg T H N i ω
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (N + 1))]
  · rw [if_pos]
    refine ⟨h1, ?_⟩
    push_cast
    exact h2
  · intro k _ hk
    rw [if_neg]
    intro hc
    exact hk (Fin.ext (h0 k hc))
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exists_cell (N : ℕ) {s : ℝ≥0} (hs0 : 0 < s) (hsT : s ≤ T) :
    ∃ i : ℕ, i < N + 1 ∧ (i : ℝ≥0) * msh T N < s ∧ s ≤ ((i : ℝ≥0) + 1) * msh T N := by
  classical
  have hex : ∃ i : ℕ, s ≤ ((i : ℝ≥0) + 1) * msh T N := ⟨N, by rw [msh_mul]; exact hsT⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · exact Nat.lt_succ_of_le (Nat.find_min' hex (by rw [msh_mul]; exact hsT))
  · by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hcon
      simp at hcon
      exact absurd hcon hs0.ne'
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have := Nat.find_min hex (m := k) (by omega)
      apply this
      rw [hk] at hcon
      push_cast at hcon
      exact hcon

theorem dy_eval_abs {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) (N : ℕ) {c : ℝ} (hc : 0 ≤ c) {ω : Ω}
    (h : ∀ t ≤ T, |H t ω| ≤ c) {s : ℝ≥0} (hs0 : 0 < s) (hsT : s ≤ T) :
    |(dy H hH N).eval s ω| ≤ c := by
  obtain ⟨i, hi, h1, h2⟩ := exists_cell N hs0 hsT
  rw [dy_eval H hH N hi h1 h2]
  exact avg_abs hc h (by omega)

/-- Pointwise convergence of the dyadic averages. -/
theorem dy_tendsto {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) {ω : Ω}
    (hi : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Icc (0 : ℝ) T)) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      Tendsto (fun N => (dy H hH N).eval s.toNNReal ω) atTop (𝓝 (H s.toNNReal ω)) := by
  set F : ℝ → ℝ := (Set.Icc (0 : ℝ) T).indicator (fun s => H s.toNNReal ω) with hF
  have hFi : Integrable F := hi.integrable_indicator measurableSet_Icc
  have hd := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℝ))
    hFi.locallyIntegrable 3
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioc] with s hs hsT
  have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.2 hsT.1
  have hsT' : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hsT.2
  have hsc : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal _ hsT.1.le
  have hTp : (0 : ℝ) < T := hsT.1.trans_le hsT.2
  have hcell := fun N => exists_cell (T := T) N hs0 hsT'
  choose i hi1 hi2 hi3 using hcell
  have hi2' : ∀ N, (i N : ℝ) * msh T N < s := fun N => by
    rw [← hsc]; exact_mod_cast hi2 N
  have hi3' : ∀ N, s ≤ ((i N : ℝ) + 1) * msh T N := fun N => by
    rw [← hsc]; exact_mod_cast hi3 N
  have hmv : ∀ N, ((msh T N : ℝ≥0) : ℝ) = T / ((N : ℝ) + 1) := fun N => by
    rw [msh]; push_cast; rfl
  have hmp : ∀ N, (0 : ℝ) < msh T N := fun N => by rw [hmv]; positivity
  have hm0 : Tendsto (fun N => ((msh T N : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp_rw [hmv]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    ring
  have hδ : Tendsto (fun N => ((msh T N : ℝ≥0) : ℝ) / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => half_pos (hmp N)⟩
    have := hm0.div_const 2
    rwa [zero_div] at this
  have hav := hs (l := atTop) (fun N => ((i N : ℝ) - 1 / 2) * msh T N)
    (fun N => ((msh T N : ℝ≥0) : ℝ) / 2) hδ (Eventually.of_forall fun N => by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      have h1 := hi2' N
      have h2 := hi3' N
      constructor <;> nlinarith [hmp N])
  have hFs : F s = H s.toNNReal ω := Set.indicator_of_mem (Set.Ioc_subset_Icc_self hsT) _
  rw [hFs] at hav
  refine hav.congr' ?_
  filter_upwards [hm0.eventually (gt_mem_nhds hsT.1)] with N hN
  rw [dy_eval H hH N (hi1 N) (hi2 N) (hi3 N)]
  have hine : i N ≠ 0 := by
    intro h0
    have := hi3' N
    rw [h0] at this
    simp at this
    linarith
  simp only [avg, hine, if_false]
  have hball : Metric.closedBall (((i N : ℝ) - 1 / 2) * msh T N) (((msh T N : ℝ≥0) : ℝ) / 2) =
      Set.Icc (((i N : ℝ) - 1) * msh T N) (i N * msh T N) := by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> ring
  rw [hball, setAverage_eq, integral_Icc_eq_integral_Ioc, smul_eq_mul, measureReal_def,
    Real.volume_Icc]
  have hw : (i N : ℝ) * msh T N - ((i N : ℝ) - 1) * msh T N = msh T N := by ring
  rw [hw, ENNReal.toReal_ofReal (hmp N).le]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  exact Set.indicator_of_mem (Ioc_part hine (hi1 N).le hr) _

theorem bdd_L2F {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive B.filt H) {c : ℝ}
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |H t ω| ≤ c) : L2F B.filt B.P T H := by
  haveI := B.isProb
  refine ⟨hH, ?_⟩
  refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ‖c‖ₑ ^ 2 ∂volume ∂B.P) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [hb] with ω hω
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    exact pow_le_pow_left' (en_le (hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2))) 2
  · simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      measure_univ, mul_one, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

theorem sect_int {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) :
    ∀ᵐ ω ∂B.P, IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Icc (0 : ℝ) T) := by
  haveI := B.isProb
  exact ((L2F_lsq B hH measurableSet_Icc subset_rfl).integrable (by norm_num)).prod_right_ae

/-- Mean square convergence of the dyadic approximations for bounded integrands. -/
theorem dy_conv {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |H t ω| ≤ c) :
    Tendsto (fun N => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      ‖(dy H hH N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P) atTop (𝓝 0) := by
  haveI := B.isProb
  have hIoc : ∀ F : ℝ → ℝ≥0∞, ∫⁻ s in Set.Icc (0 : ℝ) T, F s = ∫⁻ s in Set.Ioc (0 : ℝ) T, F s :=
    fun F => (setLIntegral_congr Ioc_ae_eq_Icc).symm
  simp_rw [hIoc]
  have hm : ∀ N, AEMeasurable (fun p : Ω × ℝ =>
      ‖(dy H hH N).eval p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2)
      (B.P.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := fun N =>
    (((simple_eval_meas B (dy H hH N)).aestronglyMeasurable.sub
      (prog_aesm hH.1 measurableSet_Ioc Set.Ioc_subset_Icc_self)).enorm.pow_const 2)
  have hbd : ∀ᵐ ω ∂B.P, ∀ N, ∀ s ∈ Set.Ioc (0 : ℝ) T,
      ‖(dy H hH N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ≤ ‖c + c‖ₑ ^ 2 := by
    filter_upwards [hb] with ω hω N s hs
    have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.2 hs.1
    have hsT' : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact pow_le_pow_left' (en_le ((abs_sub _ _).trans
      (add_le_add (dy_eval_abs hH N hc hω hs0 hsT') (hω _ hsT')))) 2
  have hsm : ∀ᵐ ω ∂B.P, ∀ N, AEMeasurable (fun s : ℝ =>
      ‖(dy H hH N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2)
      (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    filter_upwards [sect_int hH] with ω hω N
    have h1 : Measurable (fun s : ℝ => (dy H hH N).eval s.toNNReal ω) :=
      (simple_eval_meas B (dy H hH N)).comp measurable_prodMk_left
    exact ((h1.aestronglyMeasurable.sub
      (hω.mono_set Set.Ioc_subset_Icc_self).1).enorm.pow_const 2)
  have hfin : ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖c + c‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have h := tendsto_lintegral_of_dominated_convergence' (μ := B.P)
    (F := fun N ω => ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖(dy H hH N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2)
    (f := fun _ => 0) (fun _ => ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖c + c‖ₑ ^ 2)
    (fun N => (hm N).lintegral_prod_right') (fun N => by
      filter_upwards [hbd] with ω hω
      exact setLIntegral_mono' measurableSet_Ioc (hω N)) (by
      rw [lintegral_const, measure_univ, mul_one]; exact hfin) (by
      filter_upwards [hbd, hsm, sect_int hH] with ω hω hω2 hω3
      have h2 := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Set.Ioc (0 : ℝ) T))
        (F := fun N s => ‖(dy H hH N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2) (f := fun _ => 0)
        (fun _ => ‖c + c‖ₑ ^ 2) hω2 (fun N => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hω N s hs) hfin (by
          filter_upwards [dy_tendsto hH hω3] with s hs
          have h3 : Continuous (fun x : ℝ => ‖x‖ₑ ^ 2) :=
            (ENNReal.continuous_pow 2).comp continuous_enorm
          have h4 := hs.sub_const (H s.toNNReal ω)
          rw [sub_self] at h4
          have h5 := (h3.tendsto 0).comp h4
          simpa [Function.comp_def] using h5)
      simpa using h2)
  simpa using h

/-- Existence of Itô integrals of bounded progressive integrands. -/
theorem ito_exists (j : Fin d) {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive B.filt H) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |H t ω| ≤ c) :
    ∃ J, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J := by
  haveI := B.isProb
  have hL := bdd_L2F hH hb
  have hconv := dy_conv hL hc hb
  set a : ℕ → ℝ≥0∞ := fun N => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      ‖(dy H hL N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P with ha
  set I : ℕ → ℝ≥0 → Ω → ℝ := fun N => (dy H hL N).integral (fun s ω => B.W s ω j) with hI
  have hito : ∀ N, IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) (dy H hL N).eval (I N) :=
    fun N => simple_isIto B (dy H hL N) j
  have key : ∀ t : ℝ≥0, t ≤ T → ∃ J : Ω → ℝ, StronglyMeasurable[B.filt t] J ∧
      Tendsto (fun N => ∫⁻ ω, ‖I N t ω - J ω‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
    intro t ht
    have hmem : ∀ N, MemLp (I N t) 2 B.P := fun N => ito_memLp B (hito N) ht
    have hdist : ∀ N M, ∫⁻ ω, ‖I N t ω - I M t ω‖ₑ ^ 2 ∂B.P ≤ 2 * a N + 2 * a M := by
      intro N M
      rw [ito_dist B (hito N) (hito M) ht]
      have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T := fun s hs =>
        ⟨hs.1.le, hs.2.trans (by exact_mod_cast ht)⟩
      have hm : ∀ N, AEMeasurable (fun p : Ω × ℝ =>
          ‖(dy H hL N).eval p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2)
          (B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T))) := fun N =>
        (((simple_eval_meas B (dy H hL N)).aestronglyMeasurable.sub
          (prog_aesm hL.1 measurableSet_Icc subset_rfl)).enorm.pow_const 2)
      calc ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) t, ‖(dy H hL N).eval s.toNNReal ω -
            (dy H hL M).eval s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P
          ≤ ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (2 * ‖(dy H hL N).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2 +
              2 * ‖(dy H hL M).eval s.toNNReal ω - H s.toNNReal ω‖ₑ ^ 2) ∂volume ∂B.P := by
            refine lintegral_mono fun ω => (lintegral_mono_set hsub).trans
              (lintegral_mono fun s => ?_)
            refine le_trans (pow_le_pow_left' ?_ 2) (esq_add_le _ _)
            have e : (dy H hL N).eval s.toNNReal ω - (dy H hL M).eval s.toNNReal ω =
              ((dy H hL N).eval s.toNNReal ω - H s.toNNReal ω) -
                ((dy H hL M).eval s.toNNReal ω - H s.toNNReal ω) := by ring
            rw [e]
            exact enorm_sub_le
        _ = 2 * a N + 2 * a M := by
            have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
            rw [← lintegral_prod (fun p : Ω × ℝ =>
              2 * ‖(dy H hL N).eval p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2 +
              2 * ‖(dy H hL M).eval p.2.toNNReal p.1 - H p.2.toNNReal p.1‖ₑ ^ 2)
              (((hm N).const_mul 2).add ((hm M).const_mul 2)),
              lintegral_add_left' ((hm N).const_mul 2), lintegral_const_mul' _ _ h2,
              lintegral_const_mul' _ _ h2, lintegral_prod _ (hm N), lintegral_prod _ (hm M)]
    have hcau : CauchySeq (fun N => (hmem N).toLp (I N t)) := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      have h1 : Tendsto (fun n : ℕ × ℕ => 2 * a n.1 + 2 * a n.2) atTop (𝓝 0) := by
        rw [← prod_atTop_atTop_eq]
        have e1 := ENNReal.Tendsto.const_mul (a := 2) hconv (Or.inr (by simp))
        rw [mul_zero] at e1
        have e2 := (e1.comp tendsto_fst).add (e1.comp (tendsto_snd (f := (atTop : Filter ℕ))))
        rw [add_zero] at e2
        exact e2
      have h2 : Tendsto (fun n : ℕ × ℕ => eLpNorm (I n.1 t - I n.2 t) 2 B.P ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
          (fun _ => zero_le) fun n => ?_
        have := hdist n.1 n.2
        rw [lsq_eq (fun ω => I n.1 t ω - I n.2 t ω)] at this
        exact this
      have h3 := sq_tendsto_zero.1 h2
      have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
      rw [ENNReal.toReal_zero] at h4
      refine h4.congr fun n => ?_
      simp only [Function.comp]
      rw [dist_edist, Lp.edist_toLp_toLp]
    obtain ⟨L, hLim⟩ := cauchySeq_tendsto_of_complete hcau
    have hLim2 : Tendsto (fun N => ∫⁻ ω, ‖I N t ω - L ω‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
      rw [lsq_lim_eLp]
      have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hLim
      refine h1.congr fun N => eLpNorm_congr_ae ?_
      filter_upwards [(hmem N).coeFn_toLp] with ω hω
      rw [Pi.sub_apply, hω]
    obtain ⟨ns, -, hns⟩ := ae_subseq (fun N => (hmem N).1) (Lp.memLp L).1 hLim2
    refine ⟨fun ω => limUnder atTop fun k => I (ns k) t ω, ?_, ?_⟩
    · exact @StronglyMeasurable.limUnder _ _ _ (B.filt t) _ _ _ _ _ _ _
        (fun k => (hito (ns k)).2.1 t)
    · refine hLim2.congr fun N => lintegral_congr_ae ?_
      filter_upwards [hns] with ω hω
      rw [hω.limUnder_eq]
  choose! J hJ1 hJ2 using key
  refine ⟨fun t => J (min t T), hL, fun t => ?_, dy H hL, hconv, fun t ht => ?_⟩
  · exact (hJ1 _ (min_le_right _ _)).mono (B.filt.mono (min_le_left _ _))
  · simpa only [min_eq_left ht] using hJ2 t ht

end Dyadic

end MFGD

namespace MFGG

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB MFGD

section Gir

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : Base d T Ω}

/-- Convergence of the elementary integrals of the dyadic approximations. -/
def Lim (B : Base d T Ω) (j : Fin d) (H : ℝ≥0 → Ω → ℝ) (hL : L2F B.filt B.P T H) (U : Ω → ℝ) : Prop :=
  Tendsto (fun N => ∫⁻ ω, ‖(dy H hL N).integral (fun s ω => B.W s ω j) T ω - U ω‖ₑ ^ 2 ∂B.P)
    atTop (𝓝 0)

/-- The exponential functional. -/
noncomputable def dens (T : ℝ≥0) (θ : Fin d → ℝ≥0 → Ω → ℝ) (U : Fin d → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (∑ j, U j ω - 1 / 2 * ∫ s in Set.Icc (0 : ℝ) T, ∑ j, θ j s.toNNReal ω ^ 2)

theorem dy_integral (H : ℝ≥0 → Ω → ℝ) (hL : L2F B.filt B.P T H) (N : ℕ) (j : Fin d) (ω : Ω) :
    (dy H hL N).integral (fun s ω => B.W s ω j) T ω =
      ∑ i ∈ Finset.range (N + 1), avg T H N i ω *
        dW B ((i : ℕ) * msh T N) ((i + 1 : ℕ) * msh T N) ω j := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => avg T H N i ω *
        dW B ((i : ℕ) * msh T N) ((i + 1 : ℕ) * msh T N) ω j) (N + 1)]
  show ∑ k : Fin (N + 1), avg T H N k ω * (B.W (min (((k.succ : ℕ) : ℝ≥0) * msh T N) T) ω j -
    B.W (min (((k.castSucc : ℕ) : ℝ≥0) * msh T N) T) ω j) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ m : ℕ, m ≤ N + 1 → (m : ℝ≥0) * msh T N ≤ T := by
    intro m hm
    have h1 : (m : ℝ≥0) ≤ (N : ℝ≥0) + 1 := by exact_mod_cast hm
    exact (mul_le_mul_left h1 _).trans (msh_mul T N).le
  rw [Fin.val_succ, Fin.val_castSucc, min_eq_left (h _ (by omega)), min_eq_left (h _ (by omega))]
  rfl

theorem dy_sq (θ : Fin d → ℝ≥0 → Ω → ℝ) (hL : ∀ j, L2F B.filt B.P T (θ j)) (N : ℕ) (ω : Ω) :
    ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2 =
      ∑ i ∈ Finset.range (N + 1), (∑ j, avg T (θ j) N i ω ^ 2) * msh T N := by
  set F : ℝ → ℝ := fun s => ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2 with hF
  have hm : (0 : ℝ) ≤ msh T N := NNReal.coe_nonneg _
  have hcell : ∀ i < N + 1, ∀ s ∈ Set.Ioc ((i : ℝ) * msh T N) (((i + 1 : ℕ) : ℝ) * msh T N),
      F s = ∑ j, avg T (θ j) N i ω ^ 2 := by
    intro i hi s hs
    have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg i) hm).trans hs.1.le
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dy_eval (θ j) (hL j) N hi]
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs0]; push_cast; exact hs.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; push_cast
      have := hs.2; push_cast at this; exact this
  have hle : ∀ i : ℕ, (i : ℝ) * msh T N ≤ ((i + 1 : ℕ) : ℝ) * msh T N := fun i =>
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hm
  have hint : ∀ k < N + 1, IntervalIntegrable F volume ((fun i : ℕ => (i : ℝ) * msh T N) k)
      ((fun i : ℕ => (i : ℝ) * msh T N) (k + 1)) := by
    intro k hk
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)]
    refine IntegrableOn.congr_fun (f := fun _ => ∑ j, avg T (θ j) N k ω ^ 2) ?_
      (fun s hs => (hcell k hk s hs).symm) measurableSet_Ioc
    exact integrableOn_const (by simp)
  have h := intervalIntegral.sum_integral_adjacent_intervals hint
  have hT : ((N + 1 : ℕ) : ℝ) * msh T N = T := by
    have := msh_mul T N
    exact_mod_cast this
  simp only [hT, Nat.cast_zero, zero_mul] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg T), ← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_of_le (hle i),
    setIntegral_congr_fun measurableSet_Ioc (hcell i (Finset.mem_range.1 hi)), setIntegral_const,
    measureReal_def, Real.volume_Ioc]
  have : ((i + 1 : ℕ) : ℝ) * msh T N - i * msh T N = msh T N := by push_cast; ring
  rw [this, ENNReal.toReal_ofReal hm, smul_eq_mul, mul_comm]

theorem dens_simple (θ : Fin d → ℝ≥0 → Ω → ℝ) (hL : ∀ j, L2F B.filt B.P T (θ j)) (N : ℕ)
    {M : Ω → ℝ≥0∞} (hM : Measurable[B.filt 0] M) (p : ℝ) :
    ∫⁻ ω, M ω * ENNReal.ofReal (Real.exp
      (p * ∑ j, (dy (θ j) (hL j) N).integral (fun s ω => B.W s ω j) T ω - p ^ 2 / 2 *
        ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2)) ∂B.P =
      ∫⁻ ω, M ω ∂B.P := by
  have hmono : Monotone (fun i : ℕ => (i : ℝ≥0) * msh T N) := fun i k hik =>
    mul_le_mul_left (by exact_mod_cast hik) _
  have h := exp_iter B (fun i : ℕ => (i : ℝ≥0) * msh T N) hmono
    (fun i ω j => p * avg T (θ j) N i ω)
    (fun i => MFGLib.mpi fun j => ((avg_meas (hL j).1 N i).measurable.const_mul p))
    M (by
      show Measurable[B.filt (((0 : ℕ) : ℝ≥0) * msh T N)] M
      rw [show ((0 : ℕ) : ℝ≥0) * msh T N = 0 by simp]; exact hM) (N + 1)
  rw [← h]
  refine lintegral_congr fun ω => ?_
  congr 3
  rw [dy_sq θ hL N ω]
  simp_rw [dy_integral]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (((i + 1 : ℕ) : ℝ≥0) * msh T N - (i : ℝ≥0) * msh T N) = msh T N := by
    push_cast
    rw [add_mul, one_mul, add_tsub_cancel_left]
  have a1 : ∑ j, p * avg T (θ j) N i ω *
      dW B ((i : ℝ≥0) * msh T N) (((i + 1 : ℕ) : ℝ≥0) * msh T N) ω j =
      p * ∑ j, avg T (θ j) N i ω *
        dW B ((i : ℝ≥0) * msh T N) (((i + 1 : ℕ) : ℝ≥0) * msh T N) ω j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have a2 : ∑ j, (p * avg T (θ j) N i ω) ^ 2 = p ^ 2 * ∑ j, avg T (θ j) N i ω ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  rw [e, a1, a2]
  ring

theorem lim_of_ito {j : Fin d} {H : ℝ≥0 → Ω → ℝ} (hL : L2F B.filt B.P T H) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |H t ω| ≤ c) {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) H J) : Lim B j H hL (J T) :=
  ito_approx B hJ (dy H hL) (dy_conv hL hc hb) le_rfl

theorem avg_comb {H K : ℝ≥0 → Ω → ℝ} {ε : ℝ} {ω : Ω}
    (h1 : IntegrableOn (fun s : ℝ => H s.toNNReal ω) (Set.Icc (0 : ℝ) T))
    (h2 : IntegrableOn (fun s : ℝ => K s.toNNReal ω) (Set.Icc (0 : ℝ) T)) {N i : ℕ}
    (hi : i ≤ N + 1) :
    avg T (fun s ω => H s ω + ε * K s ω) N i ω = avg T H N i ω + ε * avg T K N i ω := by
  by_cases h0 : i = 0
  · simp [avg, h0]
  · simp only [avg, h0, if_false]
    have hs := Ioc_part (T := T) h0 hi
    rw [integral_add (h1.mono_set hs) ((h2.mono_set hs).const_mul ε), integral_const_mul]
    ring

theorem lim_comb {j : Fin d} {H K : ℝ≥0 → Ω → ℝ} {hH : L2F B.filt B.P T H}
    {hK : L2F B.filt B.P T K} {U V : Ω → ℝ} (hU : Lim B j H hH U) (hV : Lim B j K hK V) (ε : ℝ)
    (hHK : L2F B.filt B.P T (fun s ω => H s ω + ε * K s ω)) (hUm : AEStronglyMeasurable U B.P) :
    Lim B j (fun s ω => H s ω + ε * K s ω) hHK (fun ω => U ω + ε * V ω) := by
  haveI := B.isProb
  have h0 : Tendsto (fun N =>
      2 * ∫⁻ ω, ‖(dy H hH N).integral (fun s ω => B.W s ω j) T ω - U ω‖ₑ ^ 2 ∂B.P +
      2 * (‖ε‖ₑ ^ 2 * ∫⁻ ω, ‖(dy K hK N).integral (fun s ω => B.W s ω j) T ω - V ω‖ₑ ^ 2 ∂B.P))
      atTop (𝓝 0) := by
    have e1 := ENNReal.Tendsto.const_mul (a := 2) hU (Or.inr (by simp))
    have e2 := ENNReal.Tendsto.const_mul (a := 2)
      (ENNReal.Tendsto.const_mul (a := ‖ε‖ₑ ^ 2) hV (Or.inr (by simp))) (Or.inr (by simp))
    have := e1.add e2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
    fun N => ?_
  have hm1 : AEMeasurable (fun ω => 2 * ‖(dy H hH N).integral (fun s ω => B.W s ω j) T ω - U ω‖ₑ ^ 2)
      B.P := (((ito_meas B (simple_isIto B (dy H hH N) j) T).sub hUm).enorm.pow_const 2).const_mul 2
  have e : 2 * ∫⁻ ω, ‖(dy H hH N).integral (fun s ω => B.W s ω j) T ω - U ω‖ₑ ^ 2 ∂B.P +
      2 * (‖ε‖ₑ ^ 2 * ∫⁻ ω, ‖(dy K hK N).integral (fun s ω => B.W s ω j) T ω - V ω‖ₑ ^ 2 ∂B.P) =
      ∫⁻ ω, (2 * ‖(dy H hH N).integral (fun s ω => B.W s ω j) T ω - U ω‖ₑ ^ 2 +
        2 * (‖ε‖ₑ ^ 2 * ‖(dy K hK N).integral (fun s ω => B.W s ω j) T ω - V ω‖ₑ ^ 2)) ∂B.P := by
    rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (by simp)]
  rw [e]
  refine lintegral_mono_ae ?_
  filter_upwards [sect_int hH, sect_int hK] with ω h1 h2
  have e3 : (dy (fun s ω => H s ω + ε * K s ω) hHK N).integral (fun s ω => B.W s ω j) T ω =
      (dy H hH N).integral (fun s ω => B.W s ω j) T ω +
        ε * (dy K hK N).integral (fun s ω => B.W s ω j) T ω := by
    rw [dy_integral, dy_integral, dy_integral, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [avg_comb h1 h2 (Finset.mem_range.1 hi).le]
    ring
  rw [e3]
  have e4 : (dy H hH N).integral (fun s ω => B.W s ω j) T ω +
        ε * (dy K hK N).integral (fun s ω => B.W s ω j) T ω - (U ω + ε * V ω) =
      ((dy H hH N).integral (fun s ω => B.W s ω j) T ω - U ω) +
        ε * ((dy K hK N).integral (fun s ω => B.W s ω j) T ω - V ω) := by ring
  rw [e4, ← mul_pow, ← enorm_mul]
  exact (pow_le_pow_left' (enorm_add_le _ _) 2).trans (esq_add_le _ _)

theorem sq_int_le {θ : Fin d → ℝ} {c : ℝ} (h : ∀ j, |θ j| ≤ c) : ∑ j, θ j ^ 2 ≤ d * c ^ 2 := by
  calc ∑ j, θ j ^ 2 ≤ ∑ _j : Fin d, c ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = d * c ^ 2 := by simp

theorem Qn_le {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    {ω : Ω} (h : ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) (N : ℕ) :
    ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2 ≤ d * c ^ 2 * T := by
  rw [integral_Icc_eq_integral_Ioc]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) T)
    (f := fun s => ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2) (C := d * c ^ 2) (by simp) (by
      intro s hs
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sq_int_le fun j => dy_eval_abs (hL j) N hc (fun t ht => h t ht j)
        (Real.toNNReal_pos.2 hs.1) (Real.toNNReal_le_iff_le_coe.2 hs.2))
  have h2 := (le_abs_self _).trans this
  simpa using h2

/-- Approximations of the exponential functional converge almost surely along a subsequence. -/
theorem dens_ae {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) {U : Fin d → Ω → ℝ}
    (hUm : ∀ j, AEStronglyMeasurable (U j) B.P) (hU : ∀ j, Lim B j (θ j) (hL j) (U j)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ ω ∂B.P, Tendsto (fun n => Real.exp
      (∑ j, (dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω - 1 / 2 *
        ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) (v n)).eval s.toNNReal ω ^ 2)) atTop
      (𝓝 (dens T θ U ω)) := by
  haveI := B.isProb
  let S : ℕ → Ω → ℝ := fun N ω =>
    ∑ j, ((dy (θ j) (hL j) N).integral (fun s ω => B.W s ω j) T ω - U j ω) ^ 2
  have hSm1 : ∀ N j, AEStronglyMeasurable
      (fun ω => (dy (θ j) (hL j) N).integral (fun s ω => B.W s ω j) T ω - U j ω) B.P := fun N j =>
    (ito_meas B (simple_isIto B (dy (θ j) (hL j) N) j) T).sub (hUm j)
  have hSm : ∀ N, AEStronglyMeasurable (S N) B.P := fun N =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hSm1 N j).pow 2
  have hSl : Tendsto (fun N => ∫⁻ ω, ‖S N ω - 0‖ₑ ∂B.P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => ∑ j, ∫⁻ ω, ‖(dy (θ j) (hL j) N).integral (fun s ω => B.W s ω j) T ω -
        U j ω‖ₑ ^ 2 ∂B.P) atTop (𝓝 (∑ _j : Fin d, 0)) := tendsto_finsetSum _ fun j _ => hU j
    rw [Finset.sum_const_zero] at h1
    refine h1.congr fun N => ?_
    rw [← lintegral_finsetSum' _ fun j _ => (hSm1 N j).enorm.pow_const 2]
    refine lintegral_congr fun ω => ?_
    rw [sub_zero, Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ => en_sq _
  obtain ⟨v, hv, hv2⟩ := MFGC.ae_sub_L1 (h0 := fun _ => (0 : ℝ)) hSm aestronglyMeasurable_const hSl
  refine ⟨v, hv, ?_⟩
  have hsec := ae_all_iff.2 fun j => sect_int (hL j)
  filter_upwards [hv2, hb, hsec] with ω h1 h2 h3
  have hUlim : ∀ j, Tendsto (fun n => (dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω)
      atTop (𝓝 (U j ω)) := by
    intro j
    have e1 : Tendsto (fun n => ((dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω -
        U j ω) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => sq_nonneg _)
        (fun n => Finset.single_le_sum (f := fun j =>
          ((dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω - U j ω) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have e2 := e1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at e2
    have e3 := ((tendsto_zero_iff_abs_tendsto_zero _).2 e2).add_const (U j ω)
    simpa using e3
  have hQlim : Tendsto (fun N => ∫ s in Set.Icc (0 : ℝ) T,
      ∑ j, (dy (θ j) (hL j) N).eval s.toNNReal ω ^ 2) atTop
      (𝓝 (∫ s in Set.Icc (0 : ℝ) T, ∑ j, θ j s.toNNReal ω ^ 2)) := by
    simp_rw [integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun _ => (d : ℝ) * c ^ 2) (fun N => ?_)
      (integrable_const _) (fun N => ?_) ?_
    · refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
      exact (((simple_eval_meas B (dy (θ j) (hL j) N)).comp
        measurable_prodMk_left).pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sq_int_le fun j => dy_eval_abs (hL j) N hc (fun t ht => h2 t ht j)
        (Real.toNNReal_pos.2 hs.1) (Real.toNNReal_le_iff_le_coe.2 hs.2)
    · have h4 := ae_all_iff.2 fun j => dy_tendsto (hL j) (h3 j)
      filter_upwards [h4] with s hs
      exact tendsto_finsetSum _ fun j _ => (hs j).pow 2
  have h5 : Tendsto (fun n => ∑ j, (dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω -
      1 / 2 * ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) (v n)).eval s.toNNReal ω ^ 2) atTop
      (𝓝 (∑ j, U j ω - 1 / 2 * ∫ s in Set.Icc (0 : ℝ) T, ∑ j, θ j s.toNNReal ω ^ 2)) :=
    (tendsto_finsetSum _ fun j _ => hUlim j).sub ((hQlim.comp hv.tendsto_atTop).const_mul _)
  exact (Real.continuous_exp.tendsto _).comp h5

/-- The exponential functional has mean one, conditionally on the initial information, and is square
integrable. -/
theorem dens_main {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) {U : Fin d → Ω → ℝ}
    (hUm : ∀ j, AEStronglyMeasurable (U j) B.P) (hU : ∀ j, Lim B j (θ j) (hL j) (U j)) :
    MemLp (dens T θ U) 2 B.P ∧ ∫ ω, dens T θ U ω ∂B.P = 1 ∧
      ∀ S, MeasurableSet[B.filt 0] S → ∫⁻ ω in S, ENNReal.ofReal (dens T θ U ω) ∂B.P = B.P S := by
  haveI := B.isProb
  obtain ⟨v, hv, hlim⟩ := dens_ae hL hc hb hUm hU
  set Dn : ℕ → Ω → ℝ := fun n ω => Real.exp
      (∑ j, (dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω - 1 / 2 *
        ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) (v n)).eval s.toNNReal ω ^ 2) with hDn
  set D := dens T θ U with hD
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => (Real.exp_pos _).le
  have hDn0 : ∀ n ω, 0 ≤ Dn n ω := fun n ω => (Real.exp_pos _).le
  have hDnm : ∀ n, AEMeasurable (Dn n) B.P := by
    intro n
    refine Real.measurable_exp.comp_aemeasurable (AEMeasurable.sub ?_ (Measurable.aemeasurable ?_))
    · exact Finset.aemeasurable_fun_sum _ fun j _ =>
        (ito_meas B (simple_isIto B (dy (θ j) (hL j) (v n)) j) T).aemeasurable
    · simp_rw [dy_sq θ hL]
      refine Measurable.const_mul ?_ _
      refine Finset.measurable_sum _ fun i _ => Measurable.mul_const ?_ _
      refine Finset.measurable_sum _ fun j _ => Measurable.pow_const ?_ 2
      exact ((avg_meas (hL j).1 (v n) i).measurable).mono (B.filt.le _) le_rfl
  have hDm : AEMeasurable D B.P := aemeasurable_of_tendsto_metrizable_ae atTop hDnm hlim
  -- first moments
  have h1 : ∀ n, ∀ S, MeasurableSet[B.filt 0] S →
      ∫⁻ ω in S, ENNReal.ofReal (Dn n ω) ∂B.P = B.P S := by
    intro n S hS
    have hS' := B.filt.le 0 S hS
    have e1 := dens_simple θ hL (v n) (M := S.indicator 1) (MFGLib.ind_meas hS) 1
    rw [lintegral_indicator_one hS'] at e1
    rw [← e1, ← lintegral_indicator hS']
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul, one_pow, hDn]
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  -- second moments
  set C : ℝ := Real.exp (d * c ^ 2 * T) with hC
  have h2 : ∀ n, ∫⁻ ω, ENNReal.ofReal (Dn n ω ^ 2) ∂B.P ≤ ENNReal.ofReal C := by
    intro n
    have e1 := dens_simple θ hL (v n) (M := fun _ => 1) measurable_const 2
    simp only [one_mul, lintegral_const, measure_univ, mul_one] at e1
    calc ∫⁻ ω, ENNReal.ofReal (Dn n ω ^ 2) ∂B.P
        ≤ ∫⁻ ω, ENNReal.ofReal C * ENNReal.ofReal (Real.exp
          (2 * ∑ j, (dy (θ j) (hL j) (v n)).integral (fun s ω => B.W s ω j) T ω - 2 ^ 2 / 2 *
            ∫ s in Set.Icc (0 : ℝ) T, ∑ j, (dy (θ j) (hL j) (v n)).eval s.toNNReal ω ^ 2)) ∂B.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hb] with ω hω
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hDn, hC]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := Qn_le hL hc hω (v n)
          push_cast
          linarith
      _ = ENNReal.ofReal C := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1, mul_one]
  have hlim' : ∀ᵐ ω ∂B.P, Tendsto (fun n => ENNReal.ofReal (Dn n ω)) atTop
      (𝓝 (ENNReal.ofReal (D ω))) := by
    filter_upwards [hlim] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp hω
  -- upper bounds by Fatou's lemma
  have hup : ∀ S, MeasurableSet[B.filt 0] S → ∫⁻ ω in S, ENNReal.ofReal (D ω) ∂B.P ≤ B.P S := by
    intro S hS
    calc ∫⁻ ω in S, ENNReal.ofReal (D ω) ∂B.P
        = ∫⁻ ω in S, liminf (fun n => ENNReal.ofReal (Dn n ω)) atTop ∂B.P := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hlim'] with ω hω
          exact hω.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω in S, ENNReal.ofReal (Dn n ω) ∂B.P) atTop :=
          lintegral_liminf_le' fun n => (hDnm n).ennreal_ofReal.restrict
      _ = B.P S := by simp only [h1 _ S hS]; exact tendsto_const_nhds.liminf_eq
  have hup2 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂B.P ≤ ENNReal.ofReal C := by
    calc ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂B.P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Dn n ω ^ 2)) atTop ∂B.P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with ω hω
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Dn n ω ^ 2) ∂B.P) atTop :=
          lintegral_liminf_le' fun n => ((hDnm n).pow_const 2).ennreal_ofReal
      _ ≤ ENNReal.ofReal C :=
          liminf_le_of_frequently_le' (Frequently.of_forall h2)
  have hD2 : MemLp D 2 B.P := by
    refine (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2
      ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact hup2.trans_lt ENNReal.ofReal_lt_top
  have hDi : Integrable D B.P := hD2.integrable (by norm_num)
  have hDn2 : ∀ n, MemLp (Dn n) 2 B.P := by
    intro n
    refine (memLp_two_iff_integrable_sq (hDnm n).aestronglyMeasurable).2
      ⟨((hDnm n).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact (h2 n).trans_lt ENNReal.ofReal_lt_top
  have hI1 : ∀ n, ∫ ω, Dn n ω ∂B.P = 1 := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hDn0 n)) (hDnm n).aestronglyMeasurable]
    have := h1 n Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at this
    rw [this]; simp
  have hI2 : ∀ n, ∫ ω, Dn n ω ^ 2 ∂B.P ≤ C := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      ((hDnm n).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (h2 n)
  -- lower bound by truncation
  have hlow : ∀ K : ℝ, 0 < K → 1 - C / K ≤ ∫ ω, D ω ∂B.P := by
    intro K hK
    have hmin : Tendsto (fun n => ∫ ω, min (Dn n ω) K ∂B.P) atTop (𝓝 (∫ ω, min (D ω) K ∂B.P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => K)
        (fun n => ((hDnm n).min aemeasurable_const).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => ?_) ?_
      · rw [Real.norm_of_nonneg (le_min (hDn0 n ω) hK.le)]; exact min_le_right _ _
      · filter_upwards [hlim] with ω hω using hω.min tendsto_const_nhds
    have hmi : ∀ {F : Ω → ℝ}, AEMeasurable F B.P → (∀ ω, 0 ≤ F ω) →
        Integrable (fun ω => min (F ω) K) B.P := by
      intro F hF hF0
      refine Integrable.mono' (integrable_const K) (hF.min aemeasurable_const).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (le_min (hF0 ω) hK.le)]; exact min_le_right _ _
    have hge : ∀ n, 1 - C / K ≤ ∫ ω, min (Dn n ω) K ∂B.P := by
      intro n
      have hi := (hDn2 n).integrable (by norm_num)
      have hi2 := (hDn2 n).integrable_sq
      calc 1 - C / K ≤ ∫ ω, Dn n ω ∂B.P - (∫ ω, Dn n ω ^ 2 ∂B.P) / K := by
            rw [hI1 n]
            have := div_le_div_of_nonneg_right (hI2 n) hK.le
            linarith
        _ = ∫ ω, (Dn n ω - Dn n ω ^ 2 / K) ∂B.P := by
            rw [integral_sub hi (hi2.div_const K), integral_div]
        _ ≤ ∫ ω, min (Dn n ω) K ∂B.P := by
            refine integral_mono (hi.sub (hi2.div_const K)) (hmi (hDnm n) (hDn0 n)) fun ω => ?_
            have h0 := hDn0 n ω
            refine le_min ?_ ?_
            · have : 0 ≤ Dn n ω ^ 2 / K := by positivity
              simp only; linarith
            · simp only
              have : Dn n ω ^ 2 / K * K = Dn n ω ^ 2 := by field_simp
              have h3 : 0 ≤ Dn n ω ^ 2 / K := by positivity
              nlinarith [sq_nonneg (Dn n ω - K), sq_nonneg (Dn n ω)]
    refine (ge_of_tendsto' hmin hge).trans ?_
    exact integral_mono (hmi hDm hD0) hDi fun ω => min_le_left _ _
  have hge1 : 1 ≤ ∫ ω, D ω ∂B.P := by
    have h3 : Tendsto (fun n : ℕ => 1 - C / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      rw [mul_zero] at this
      refine this.congr fun n => by ring
    rw [sub_zero] at h3
    exact le_of_tendsto' h3 fun n => hlow _ (by positivity)
  have hofr : ENNReal.ofReal (∫ ω, D ω ∂B.P) = ∫⁻ ω, ENNReal.ofReal (D ω) ∂B.P :=
    ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ hD0)
  have huniv := hup Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at huniv
  have hle1 : ∫ ω, D ω ∂B.P ≤ 1 := by
    rw [← hofr, ← ENNReal.ofReal_one] at huniv
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 huniv
  have htot : ∫⁻ ω, ENNReal.ofReal (D ω) ∂B.P = 1 := by
    rw [← hofr, le_antisymm hle1 hge1, ENNReal.ofReal_one]
  refine ⟨hD2, le_antisymm hle1 hge1, fun S hS => le_antisymm (hup S hS) ?_⟩
  have hS' := B.filt.le 0 S hS
  have e1 := lintegral_add_compl (μ := B.P) (fun ω => ENNReal.ofReal (D ω)) hS'
  rw [htot, ← prob_add_prob_compl (μ := B.P) hS'] at e1
  have e2 := hup Sᶜ (MeasurableSet.compl hS)
  by_contra hcon
  push Not at hcon
  have := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top B.P Sᶜ |> fun h => ne_top_of_le_ne_top h e2)
    hcon e2
  exact this.ne e1

/-- Expectation of initial random variables under the new measure. -/
theorem dens_init {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) {U : Fin d → Ω → ℝ}
    (hUm : ∀ j, AEStronglyMeasurable (U j) B.P) (hU : ∀ j, Lim B j (θ j) (hL j) (U j))
    {Y : Ω → ℝ} (hY : StronglyMeasurable[B.filt 0] Y) :
    ∫ ω, dens T θ U ω * Y ω ∂B.P = ∫ ω, Y ω ∂B.P := by
  haveI := B.isProb
  obtain ⟨h1, -, h3⟩ := dens_main hL hc hb hUm hU
  have hm := B.filt.le 0
  set P' := B.P.withDensity (fun ω => ENNReal.ofReal (dens T θ U ω)) with hP'
  have htr : P'.trim hm = B.P.trim hm := by
    refine @Measure.ext _ (B.filt 0) _ _ fun S hS => ?_
    rw [trim_measurableSet_eq hm hS, trim_measurableSet_eq hm hS, hP', withDensity_apply _ (hm S hS),
      h3 S hS]
  have e1 : ∫ ω, Y ω ∂P' = ∫ ω, Y ω ∂B.P := by
    rw [integral_trim hm hY, htr, ← integral_trim hm hY]
  rw [← e1, hP', integral_withDensity_eq_integral_toReal_smul₀ h1.1.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_eq_mul]
  rw [show (ENNReal.ofReal (dens T θ U ω)).toReal = dens T θ U ω from
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem quad_zero {x C : ℝ} (hC : 0 ≤ C) (h : ∀ ε : ℝ, ε * x ≤ ε ^ 2 * C) : x = 0 := by
  by_contra hx
  have h1 := h (x / (C + 1))
  have h2 : 0 < x ^ 2 := by positivity
  have h3 : x / (C + 1) * x = x ^ 2 / (C + 1) := by ring
  have h4 : (x / (C + 1)) ^ 2 * C = x ^ 2 / (C + 1) * (C / (C + 1)) := by field_simp
  rw [h3, h4] at h1
  have h5 : 0 < x ^ 2 / (C + 1) := by positivity
  have h6 : C / (C + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

theorem sect_sm {H : ℝ≥0 → Ω → ℝ} (hH : L2F B.filt B.P T H) :
    ∀ᵐ ω ∂B.P, AEStronglyMeasurable (fun s : ℝ => H s.toNNReal ω)
      (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  filter_upwards [sect_int hH] with ω hω using hω.1

theorem bdd_int {F : ℝ → ℝ} (hF : AEStronglyMeasurable F (volume.restrict (Set.Icc (0 : ℝ) T)))
    {K : ℝ} (hb : ∀ s ∈ Set.Icc (0 : ℝ) T, |F s| ≤ K) : IntegrableOn F (Set.Icc (0 : ℝ) T) := by
  refine Integrable.mono' (integrable_const K) hF ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hb s hs

/-- Girsanov: the drift of a bounded stochastic integral under the new measure. -/
theorem gir_bdd {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) {U : Fin d → Ω → ℝ}
    (hUm : ∀ j, AEStronglyMeasurable (U j) B.P) (hU : ∀ j, Lim B j (θ j) (hL j) (U j))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : L2F B.filt B.P T Z) {m : ℝ} (hm : 0 ≤ m)
    (hZb : ∀ t ω, |Z t ω| ≤ m) {j : Fin d} {K : ℝ≥0 → Ω → ℝ}
    (hK : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) Z K) :
    ∫ ω, dens T θ U ω * (K T ω - ∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω) ∂B.P
      = 0 := by
  classical
  haveI := B.isProb
  obtain ⟨hD2, hD1, -⟩ := dens_main hL hc hb hUm hU
  have hKL : Lim B j Z hZ (K T) := lim_of_ito hZ hm (ae_of_all _ fun ω t _ => hZb t ω) hK
  have hK2 := ito_memLp B hK le_rfl
  set D := dens T θ U with hD
  have hD0 : ∀ ω, 0 < D ω := fun ω => Real.exp_pos _
  set I : Ω → ℝ := fun ω => ∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω with hI
  set q : Ω → ℝ := fun ω => ∫ s in Set.Icc (0 : ℝ) T, Z s.toNNReal ω ^ 2 with hq
  have hvol : volume.real (Set.Icc (0 : ℝ) T) = T := by simp
  have hθm := prog_aesm (P := B.P) (hL j).1 (T := T) measurableSet_Icc subset_rfl
  have hZm := prog_aesm (P := B.P) hZ.1 (T := T) measurableSet_Icc subset_rfl
  have hIm : AEStronglyMeasurable I B.P := (hθm.mul hZm).integral_prod_right'
  have hqm : AEStronglyMeasurable q B.P := (hZm.pow 2).integral_prod_right'
  have hIb : ∀ᵐ ω ∂B.P, ‖I ω‖ ≤ c * m * T := by
    filter_upwards [hb] with ω hω
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
      (f := fun s => θ j s.toNNReal ω * Z s.toNNReal ω) (C := c * m) (by simp) (fun s hs => by
        rw [norm_mul]
        exact mul_le_mul (hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2) j) (hZb _ _) (abs_nonneg _) hc)
    rwa [hvol] at this
  have hqb : ∀ ω, |q ω| ≤ m ^ 2 * T := by
    intro ω
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
      (f := fun s => Z s.toNNReal ω ^ 2) (C := m ^ 2) (by simp) (fun s hs => by
        rw [norm_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb _ _) 2)
    rwa [hvol] at this
  have hG2 : MemLp (fun ω => K T ω - I ω) 2 B.P := hK2.sub (MemLp.of_bound hIm _ hIb)
  have hq2 : MemLp q 2 B.P := MemLp.of_bound hqm _ (ae_of_all _ hqb)
  have hDG : Integrable (fun ω => D ω * (K T ω - I ω)) B.P := (MFGLib.imul hD2 hG2)
  have hDq : Integrable (fun ω => D ω * q ω) B.P := (MFGLib.imul hD2 hq2)
  have hDi : Integrable D B.P := hD2.integrable (by norm_num)
  refine quad_zero (C := m ^ 2 * T / 2) (by positivity) fun ε => ?_
  -- the perturbed exponential
  set θ' : Fin d → ℝ≥0 → Ω → ℝ := fun k => if k = j then fun s ω => θ j s ω + ε * Z s ω else θ k
    with hθ'
  set U' : Fin d → Ω → ℝ := fun k => if k = j then fun ω => U j ω + ε * K T ω else U k with hU'
  have hpj : IsStronglyProgressive B.filt (fun s ω => θ j s ω + ε * Z s ω) := fun i =>
    ((hL j).1 i).add ((hZ.1 i).const_mul ε)
  have hbj : ∀ᵐ ω ∂B.P, ∀ t ≤ T, |θ j t ω + ε * Z t ω| ≤ c + |ε| * m := by
    filter_upwards [hb] with ω hω t ht
    refine (abs_add_le _ _).trans (add_le_add (hω t ht j) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZb _ _) (abs_nonneg _)
  have hLj := bdd_L2F hpj hbj
  have hem : 0 ≤ |ε| * m := mul_nonneg (abs_nonneg _) hm
  have hL' : ∀ k, L2F B.filt B.P T (θ' k) := by
    intro k
    by_cases h : k = j
    · simp only [hθ', h, if_true]; exact hLj
    · simp only [hθ', h, if_false]; exact hL k
  have hb' : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ k, |θ' k t ω| ≤ c + |ε| * m := by
    filter_upwards [hb, hbj] with ω h1 h2 t ht k
    by_cases h : k = j
    · simp only [hθ', h, if_true]; exact h2 t ht
    · simp only [hθ', h, if_false]; exact (h1 t ht k).trans (by linarith)
  have hUm' : ∀ k, AEStronglyMeasurable (U' k) B.P := by
    intro k
    by_cases h : k = j
    · simp only [hU', h, if_true]; exact (hUm j).add (hK2.1.const_mul ε)
    · simp only [hU', h, if_false]; exact hUm k
  have hLimj : Lim B j (fun s ω => θ j s ω + ε * Z s ω) hLj (fun ω => U j ω + ε * K T ω) :=
    lim_comb (hU j) hKL ε hLj (hUm j)
  have hlim' : ∀ k, Lim B k (θ' k) (hL' k) (U' k) := by
    intro k
    by_cases h : k = j
    · subst h
      have e1 : θ' k = fun s ω => θ k s ω + ε * Z s ω := by simp only [hθ', if_true]
      have e2 : U' k = fun ω => U k ω + ε * K T ω := by simp only [hU', if_true]
      have key : ∀ (H : ℝ≥0 → Ω → ℝ) (h : L2F B.filt B.P T H) (V : Ω → ℝ),
          H = (fun s ω => θ k s ω + ε * Z s ω) → V = (fun ω => U k ω + ε * K T ω) →
          Lim B k H h V := by
        intro H h V h1 h2; subst h1; subst h2; exact hLimj
      exact key _ _ _ e1 e2
    · have e1 : θ' k = θ k := by simp only [hθ', h, if_false]
      have e2 : U' k = U k := by simp only [hU', h, if_false]
      have key : ∀ (H : ℝ≥0 → Ω → ℝ) (h : L2F B.filt B.P T H) (V : Ω → ℝ),
          H = θ k → V = U k → Lim B k H h V := by
        intro H h V h1 h2; subst h1; subst h2; exact hU k
      exact key _ _ _ e1 e2
  obtain ⟨hE2, hE1, -⟩ := dens_main hL' (add_nonneg hc hem) hb' hUm' hlim'
  have hfac : ∀ᵐ ω ∂B.P, dens T θ' U' ω = D ω * Real.exp (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω) := by
    have hsec := ae_all_iff.2 fun k => sect_sm (hL k)
    filter_upwards [hb, hsec, sect_sm hZ] with ω h1 h2 h3
    rw [hD, dens, dens, ← Real.exp_add]
    congr 1
    have hbk : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) T, |θ k s.toNNReal ω| ≤ c := fun k s hs =>
      h1 _ (Real.toNNReal_le_iff_le_coe.2 hs.2) k
    have i1 : IntegrableOn (fun s : ℝ => ∑ k, θ k s.toNNReal ω ^ 2) (Set.Icc (0 : ℝ) T) := by
      refine bdd_int (K := d * c ^ 2) (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (h2 k).pow 2)
        fun s hs => ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact sq_int_le fun k => hbk k s hs
    have i2 : IntegrableOn (fun s : ℝ => θ j s.toNNReal ω * Z s.toNNReal ω) (Set.Icc (0 : ℝ) T) :=
      bdd_int (K := c * m) ((h2 j).mul h3) fun s hs => by
        rw [abs_mul]; exact mul_le_mul (hbk j s hs) (hZb _ _) (abs_nonneg _) hc
    have i3 : IntegrableOn (fun s : ℝ => Z s.toNNReal ω ^ 2) (Set.Icc (0 : ℝ) T) :=
      bdd_int (K := m ^ 2) (h3.pow 2) fun s hs => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb _ _) 2
    have s1 : ∑ k, U' k ω = ∑ k, U k ω + ε * K T ω := by
      have : ∀ k, U' k ω = U k ω + if k = j then ε * K T ω else 0 := by
        intro k
        by_cases h : k = j
        · subst h; simp [hU']
        · simp [hU', h]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp
    have s2 : ∀ s : ℝ, ∑ k, θ' k s.toNNReal ω ^ 2 = (∑ k, θ k s.toNNReal ω ^ 2 +
        2 * ε * (θ j s.toNNReal ω * Z s.toNNReal ω)) + ε ^ 2 * Z s.toNNReal ω ^ 2 := by
      intro s
      have : ∀ k, θ' k s.toNNReal ω ^ 2 = θ k s.toNNReal ω ^ 2 + if k = j then
          (2 * ε * (θ j s.toNNReal ω * Z s.toNNReal ω) + ε ^ 2 * Z s.toNNReal ω ^ 2) else 0 := by
        intro k
        by_cases h : k = j
        · subst h; simp only [hθ', if_true]; ring
        · simp [hθ', h]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, if_true]
      ring
    simp_rw [s2]
    rw [s1, integral_add (MFGLib.iadd i1 (i2.const_mul (2 * ε))) (i3.const_mul (ε ^ 2)),
      integral_add i1 (i2.const_mul (2 * ε)),
      integral_const_mul, integral_const_mul]
    simp only [hI, hq]
    ring
  have hmain : ∫ ω, (D ω * (1 + (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω))) ∂B.P ≤ 1 := by
    refine le_of_le_of_eq ?_ hE1
    refine integral_mono_ae ?_ (hE2.integrable (by norm_num)) ?_
    · have : (fun ω => D ω * (1 + (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω))) = fun ω =>
          D ω + (ε * (D ω * (K T ω - I ω)) - ε ^ 2 / 2 * (D ω * q ω)) := by funext ω; ring
      rw [this]
      exact hDi.add ((hDG.const_mul ε).sub (hDq.const_mul _))
    · filter_upwards [hfac] with ω hω
      rw [hω]
      refine mul_le_mul_of_nonneg_left ?_ (hD0 ω).le
      have := Real.add_one_le_exp (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω)
      linarith
  have hsplit : ∫ ω, (D ω * (1 + (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω))) ∂B.P =
      1 + (ε * ∫ ω, D ω * (K T ω - I ω) ∂B.P - ε ^ 2 / 2 * ∫ ω, D ω * q ω ∂B.P) := by
    have : (fun ω => D ω * (1 + (ε * (K T ω - I ω) - ε ^ 2 / 2 * q ω))) = fun ω =>
        D ω + (ε * (D ω * (K T ω - I ω)) - ε ^ 2 / 2 * (D ω * q ω)) := by funext ω; ring
    rw [this, integral_add hDi (MFGLib.isub (hDG.const_mul ε) (hDq.const_mul (ε ^ 2 / 2))), hD1,
      integral_sub (hDG.const_mul ε) (hDq.const_mul _), integral_const_mul, integral_const_mul]
  have hqle : ∫ ω, D ω * q ω ∂B.P ≤ m ^ 2 * T := by
    calc ∫ ω, D ω * q ω ∂B.P ≤ ∫ ω, D ω * (m ^ 2 * T) ∂B.P :=
          integral_mono hDq (hDi.mul_const _) fun ω =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hqb ω)) (hD0 ω).le
      _ = m ^ 2 * T := by rw [integral_mul_const, hD1, one_mul]
  rw [hsplit] at hmain
  have h9 : ε ^ 2 / 2 * ∫ ω, D ω * q ω ∂B.P ≤ ε ^ 2 / 2 * (m ^ 2 * T) :=
    mul_le_mul_of_nonneg_left hqle (by positivity)
  have h10 : ε ^ 2 / 2 * (m ^ 2 * T) = ε ^ 2 * (m ^ 2 * T / 2) := by ring
  linarith

/-- Girsanov for square integrable integrands. -/
theorem gir {θ : Fin d → ℝ≥0 → Ω → ℝ} (hL : ∀ j, L2F B.filt B.P T (θ j)) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |θ j t ω| ≤ c) {U : Fin d → Ω → ℝ}
    (hUm : ∀ j, AEStronglyMeasurable (U j) B.P) (hU : ∀ j, Lim B j (θ j) (hL j) (U j))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : L2F B.filt B.P T Z) {j : Fin d} {K : ℝ≥0 → Ω → ℝ}
    (hK : IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) Z K) :
    MemLp (fun ω => K T ω - ∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω) 2 B.P ∧
    ∫ ω, dens T θ U ω * (K T ω - ∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω) ∂B.P
      = 0 := by
  haveI := B.isProb
  obtain ⟨hD2, -, -⟩ := dens_main hL hc hb hUm hU
  set Λ := B.P.prod (volume.restrict (Set.Icc (0 : ℝ) T)) with hΛ
  set D := dens T θ U with hD
  have hK2 := ito_memLp B hK le_rfl
  have hθm := prog_aesm (P := B.P) (hL j).1 (T := T) measurableSet_Icc subset_rfl
  have hZ2 := L2F_lsq B hZ (S := Set.Icc (0 : ℝ) T) measurableSet_Icc subset_rfl
  -- general bound on the drift part
  have hdr : ∀ V : ℝ≥0 → Ω → ℝ, ∀ᵐ ω ∂B.P,
      ‖∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * V s.toNNReal ω‖ₑ ^ 2 ≤
        ENNReal.ofReal T * (‖c‖ₑ ^ 2 * ∫⁻ s in Set.Icc (0 : ℝ) T, ‖V s.toNNReal ω‖ₑ ^ 2) := by
    intro V
    filter_upwards [hb] with ω hω
    refine (cs_enorm (h := ENNReal.ofReal T) (by simp) _).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [enorm_mul, mul_pow]
    exact mul_le_mul_left (pow_le_pow_left' (en_le (hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2) j)) 2) _
  have hIm : AEStronglyMeasurable (fun ω => ∫ s in Set.Icc (0 : ℝ) T,
      θ j s.toNNReal ω * Z s.toNNReal ω) B.P := (hθm.mul hZ2.1).integral_prod_right'
  have hI2 : MemLp (fun ω => ∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω) 2 B.P := by
    refine ⟨hIm, ?_⟩
    have h1 : ∫⁻ ω, ‖∫ s in Set.Icc (0 : ℝ) T, θ j s.toNNReal ω * Z s.toNNReal ω‖ₑ ^ 2 ∂B.P < ⊤ := by
      refine (lintegral_mono_ae (hdr Z)).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) hZ.2)
    rw [lsq_eq] at h1
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at h1
    simp at h1
  have hG2 := hK2.sub hI2
  refine ⟨hG2, ?_⟩
  -- truncations
  set Zn : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω => max (-(n : ℝ)) (min (Z s ω) n) with hZn
  have hZnp : ∀ n, IsStronglyProgressive B.filt (Zn n) := fun n i =>
    clip_sm (hZ.1 i) n
  have hZnb : ∀ n t ω, |Zn n t ω| ≤ n := fun n t ω => clip_abs (Nat.cast_nonneg n)
  have hZnL : ∀ n, L2F B.filt B.P T (Zn n) := fun n =>
    bdd_L2F (hZnp n) (ae_of_all _ fun ω t _ => hZnb n t ω)
  choose Kn hKn using fun n => ito_exists j (hZnp n) (Nat.cast_nonneg n)
    (ae_of_all B.P fun ω t _ => hZnb n t ω)
  have hz := fun n => gir_bdd hL hc hb hUm hU (hZnL n) (Nat.cast_nonneg n) (hZnb n) (hKn n)
  set r : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    ‖Zn n s.toNNReal ω - Z s.toNNReal ω‖ₑ ^ 2 ∂volume ∂B.P with hr
  have hZnm := fun n => prog_aesm (P := B.P) (hZnp n) (T := T) measurableSet_Icc subset_rfl
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hm : ∀ n, AEMeasurable (fun p : Ω × ℝ => ‖Zn n p.2.toNNReal p.1 - Z p.2.toNNReal p.1‖ₑ ^ 2) Λ :=
      fun n => ((hZnm n).sub hZ2.1).enorm.pow_const 2
    have e1 : ∀ n, r n = ∫⁻ p, ‖Zn n p.2.toNNReal p.1 - Z p.2.toNNReal p.1‖ₑ ^ 2 ∂Λ := fun n =>
      (lintegral_prod _ (hm n)).symm
    rw [show r = _ from funext e1]
    have h0 : ∫⁻ p, (0 : ℝ≥0∞) ∂Λ = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence' (fun p => ‖Z p.2.toNNReal p.1‖ₑ ^ 2) hm
      (fun n => ae_of_all _ fun p => ?_) ?_ (ae_of_all _ fun p => ?_)
    · refine pow_le_pow_left' ?_ 2
      rw [show ‖Z p.2.toNNReal p.1‖ₑ = ‖|Z p.2.toNNReal p.1|‖ₑ by
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_abs_eq_norm]]
      refine en_le ?_
      have := clip_dist (c := n) (x := Z p.2.toNNReal p.1) (y := Zn n p.2.toNNReal p.1) (hZnb n _ _)
      simp only [hZn]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases le_total 0 (Z p.2.toNNReal p.1) with h | h
      · rw [abs_of_nonneg h]
        rw [max_eq_right (le_trans (by linarith) (le_min h hn))]
        rw [abs_le]; constructor
        · have := le_min h hn; linarith
        · have := min_le_left (Z p.2.toNNReal p.1) (n : ℝ); linarith
      · rw [abs_of_nonpos h, min_eq_left (h.trans hn), abs_le]
        constructor
        · have := le_max_right (-(n : ℝ)) (Z p.2.toNNReal p.1); linarith
        · have : max (-(n : ℝ)) (Z p.2.toNNReal p.1) ≤ 0 := max_le (by linarith) h
          linarith
    · rw [hΛ, lintegral_prod _ (hZ2.1.enorm.pow_const 2)]
      exact hZ.2.ne
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |Z p.2.toNNReal p.1|
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : |Z p.2.toNNReal p.1| ≤ n := hN.trans (by exact_mod_cast hn)
      rw [abs_le] at h1
      simp only [hZn]
      rw [min_eq_left h1.2, max_eq_right h1.1, sub_self]
      simp
  set Gn : ℕ → Ω → ℝ := fun n ω => Kn n T ω - ∫ s in Set.Icc (0 : ℝ) T,
    θ j s.toNNReal ω * Zn n s.toNNReal ω with hGn
  set G : Ω → ℝ := fun ω => K T ω - ∫ s in Set.Icc (0 : ℝ) T,
    θ j s.toNNReal ω * Z s.toNNReal ω with hG
  have hGnm : ∀ n, AEStronglyMeasurable (Gn n) B.P := fun n =>
    (ito_memLp B (hKn n) le_rfl).1.sub ((hθm.mul (hZnm n)).integral_prod_right')
  have hGl : Tendsto (fun n => ∫⁻ ω, ‖Gn n ω - G ω‖ₑ ^ 2 ∂B.P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * r n + 2 * (ENNReal.ofReal T * (‖c‖ₑ ^ 2 * r n))) atTop (𝓝 0) := by
      have e1 := ENNReal.Tendsto.const_mul (a := 2) hr0 (Or.inr (by simp))
      have e2 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T)
        (ENNReal.Tendsto.const_mul (a := ‖c‖ₑ ^ 2) hr0 (Or.inr (by simp)))
        (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (by simp))
      have := e1.add e2
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have h2 : ∫⁻ ω, ‖Kn n T ω - K T ω‖ₑ ^ 2 ∂B.P ≤ r n := by
      rw [ito_dist B (hKn n) hK le_rfl]
      exact lintegral_mono fun ω => lintegral_mono_set Set.Ioc_subset_Icc_self
    have h3 := hdr (fun s ω => Zn n s ω - Z s ω)
    have hZs : ∀ᵐ ω ∂B.P, IntegrableOn (fun s : ℝ => θ j s.toNNReal ω * Zn n s.toNNReal ω)
        (Set.Icc (0 : ℝ) T) ∧ IntegrableOn (fun s : ℝ => θ j s.toNNReal ω * Z s.toNNReal ω)
        (Set.Icc (0 : ℝ) T) := by
      filter_upwards [hb, sect_sm (hL j), sect_int (hZnL n), sect_int hZ] with ω h1 h2 h3 h4
      have hbs : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ‖θ j s.toNNReal ω‖ ≤ c := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact h1 _ (Real.toNNReal_le_iff_le_coe.2 hs.2) j
      exact ⟨Integrable.bdd_mul h3 h2 hbs, Integrable.bdd_mul h4 h2 hbs⟩
    calc ∫⁻ ω, ‖Gn n ω - G ω‖ₑ ^ 2 ∂B.P
        ≤ ∫⁻ ω, (2 * ‖Kn n T ω - K T ω‖ₑ ^ 2 + 2 * (ENNReal.ofReal T * (‖c‖ₑ ^ 2 *
            ∫⁻ s in Set.Icc (0 : ℝ) T, ‖Zn n s.toNNReal ω - Z s.toNNReal ω‖ₑ ^ 2))) ∂B.P := by
          refine lintegral_mono_ae ?_
          filter_upwards [h3, hZs] with ω e1 e2
          have e3 : Gn n ω - G ω = (Kn n T ω - K T ω) - ∫ s in Set.Icc (0 : ℝ) T,
              θ j s.toNNReal ω * (Zn n s.toNNReal ω - Z s.toNNReal ω) := by
            simp_rw [mul_sub]
            rw [integral_sub e2.1 e2.2]
            simp only [hGn, hG]; ring
          rw [e3]
          refine (pow_le_pow_left' enorm_sub_le 2).trans ((esq_add_le _ _).trans ?_)
          exact add_le_add le_rfl (mul_le_mul_right e1 _)
      _ = 2 * ∫⁻ ω, ‖Kn n T ω - K T ω‖ₑ ^ 2 ∂B.P + 2 * (ENNReal.ofReal T * (‖c‖ₑ ^ 2 * r n)) := by
          refine (lintegral_add_left' (f := fun ω => 2 * ‖Kn n T ω - K T ω‖ₑ ^ 2)
            ((((ito_memLp B (hKn n) le_rfl).1.sub hK2.1).enorm.pow_const 2).const_mul 2) _).trans ?_
          rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := add_le_add (mul_le_mul_right h2 _) le_rfl
  rw [lsq_lim_eLp] at hGl
  have hGn2 : ∀ n, MemLp (Gn n) 2 B.P := by
    intro n
    refine (ito_memLp B (hKn n) le_rfl).sub (MemLp.of_bound (C := c * n * T)
      ((hθm.mul (hZnm n)).integral_prod_right') ?_)
    filter_upwards [hb] with ω hω
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
      (f := fun s => θ j s.toNNReal ω * Zn n s.toNNReal ω) (C := c * n) (by simp) (fun s hs => by
        rw [norm_mul]
        exact mul_le_mul (hω _ (Real.toNNReal_le_iff_le_coe.2 hs.2) j) (hZnb _ _ _) (abs_nonneg _) hc)
    simpa using this
  have hfin := tendsto_integral_of_L1' (μ := B.P) (fun ω => D ω * G ω) ((MFGLib.imul hD2 hG2)).1
    (F := fun n ω => D ω * Gn n ω) (l := atTop)
    (Eventually.of_forall fun n => (MFGLib.imul hD2 (hGn2 n))) (by
      have h1 : Tendsto (fun n => eLpNorm D 2 B.P * eLpNorm (fun ω => Gn n ω - G ω) 2 B.P) atTop
          (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := eLpNorm D 2 B.P) hGl (Or.inr hD2.2.ne)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun n => ?_
      have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := B.P)
        ((hGnm n).sub hG2.1) hD2.1
      refine le_trans (le_of_eq ?_) h2
      congr 1
      funext ω
      simp only [Pi.sub_apply, Pi.smul_apply', smul_eq_mul, hGn, hG]
      ring)
  have h0 : ∀ n, ∫ ω, D ω * Gn n ω ∂B.P = 0 := hz
  simp_rw [h0] at hfin
  exact (tendsto_nhds_unique hfin tendsto_const_nhds)

end Gir

end MFGG

namespace MFGO

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB MFGD MFGG

section Main

variable {d : ℕ} {T : ℝ≥0} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
  {ψ : Path d T → ℝ} {A : Set EA} {B : Base d T Ω}
  {σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ)}
  {f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ} {g : Path d T → Ppsi ψ → ℝ}
  {X : ℝ≥0 → Ω → Fin d → ℝ} {Xp : Ω → Path d T}

theorem theta_prog (hS : Standing B A ψ σ b f g X Xp) (μ : Ppsi ψ) {β : ℝ≥0 → Ω → EA}
    (hβ : IsAdmissible B A β) (j : Fin d) :
    IsStronglyProgressive B.filt (fun s ω => theta σ b Xp μ β s ω j) := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.1 hS.2.1.1
  haveI : SecondCountableTopology A := inferInstance
  intro i
  have h3 := MFGS.comp_Xp hS hS.2.1.2.2.1 i
  have hb1 := @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (Set.Iic i × Ω)
    (Fin d → ℝ) A _ _ _ _ _ _ _ (Subtype.instMeasurableSpace.prod (B.filt i))
    (fun (a : A) (p : Set.Iic i × Ω) => b p.1 (Xp p.2) μ a)
    (fun p => continuousOn_iff_continuous_domRestrict.1 (hS.2.1.2.2.2.2 p.1 (Xp p.2) μ))
    (fun a => MFGS.comp_Xp hS (hS.2.1.2.2.2.1 μ a) i)
  have hβm : Measurable[Subtype.instMeasurableSpace.prod (B.filt i)]
      (fun p : Set.Iic i × Ω => (⟨β p.1 p.2, hβ.2 _ _⟩ : A)) := ((hβ.1 i).measurable).subtype_mk
  have hb2 : StronglyMeasurable[Subtype.instMeasurableSpace.prod (B.filt i)]
      (fun p : Set.Iic i × Ω => b p.1 (Xp p.2) μ (β p.1 p.2)) :=
    hb1.comp_measurable (mpair hβm (@measurable_id _ (Subtype.instMeasurableSpace.prod (B.filt i))))
  exact (continuous_apply j).comp_stronglyMeasurable (MFGS.inv_mulVec_meas h3 hb2)

theorem theta_bd {c : ℝ} (hgood : ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω) (μ : Ppsi ψ) {β : ℝ≥0 → Ω → EA}
    (hβ : IsAdmissible B A β) :
    ∀ᵐ ω ∂B.P, ∀ t ≤ T, ∀ j, |theta σ b Xp μ β t ω j| ≤ c := by
  filter_upwards [hgood] with ω hω t ht j
  exact (norm_le_pi_norm _ j).trans (hω t ht μ _ (hβ.2 t ω))

/-- Densities exist for all admissible controls. -/
theorem dens_exists (hS : Standing B A ψ σ b f g X Xp) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω) (μ : Ppsi ψ) {β : ℝ≥0 → Ω → EA}
    (hβ : IsAdmissible B A β) : ∃ D, IsDensity B σ b Xp μ β D := by
  have h := fun j => ito_exists (B := B) j (theta_prog hS μ hβ j) hc (by
    filter_upwards [theta_bd hgood μ hβ] with ω hω t ht using hω t ht j)
  choose J hJ using h
  exact ⟨_, J, hJ, fun ω => rfl⟩

/-- Properties of densities. -/
theorem dens_props {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ᵐ ω ∂B.P, GoodW A σ b Xp c ω) (μ : Ppsi ψ) {β : ℝ≥0 → Ω → EA}
    (hβ : IsAdmissible B A β) {D : Ω → ℝ} (hD : IsDensity B σ b Xp μ β D) :
    MemLp D 2 B.P ∧ (∀ Y : Ω → ℝ, StronglyMeasurable[B.filt 0] Y →
      ∫ ω, D ω * Y ω ∂B.P = ∫ ω, Y ω ∂B.P) ∧
    ∀ (j : Fin d) (Z K : ℝ≥0 → Ω → ℝ), IsItoIntegral B.filt B.P T (fun s ω => B.W s ω j) Z K →
      MemLp (fun ω => K T ω - ∫ s in Set.Icc (0 : ℝ) T,
        theta σ b Xp μ β s.toNNReal ω j * Z s.toNNReal ω) 2 B.P ∧
      ∫ ω, D ω * (K T ω - ∫ s in Set.Icc (0 : ℝ) T,
        theta σ b Xp μ β s.toNNReal ω j * Z s.toNNReal ω) ∂B.P = 0 := by
  obtain ⟨J, hJ, h⟩ := hD
  have hbd := theta_bd hgood μ hβ
  have hL := fun j => (hJ j).1
  have hlim : ∀ j, Lim B j _ (hL j) (J j T) := fun j => lim_of_ito (hL j) hc (by
    filter_upwards [hbd] with ω hω t ht using hω t ht j) (hJ j)
  have hUm := fun j => (ito_meas B (hJ j) T)
  have hDe : D = dens T (fun j s ω => theta σ b Xp μ β s ω j) (fun j => J j T) := funext h
  rw [hDe]
  refine ⟨(dens_main hL hc hbd hUm hlim).1, fun Y hY => dens_init hL hc hbd hUm hlim hY,
    fun j Z K hK => gir hL hc hbd hUm hlim hK.1 hK⟩

theorem max_all (hS : Standing B A ψ σ b f g X Xp) {t : ℝ≥0} {x : Path d T} {μ : Ppsi ψ}
    {q₀ : PA A} {z : Fin d → ℝ} {a : EA} (ha : a ∈ Amax σ b f t x μ q₀ z) (q : PA A) :
    Ham σ b f t x μ q z = ham σ b f t x μ q z a := by
  obtain ⟨f₁, f₂, hf⟩ := hS.2.2.2.2.2
  have h1 := (MFGS.mem_Amax_iff hS _ _ _ _ _ _).1 ha
  refine ((MFGS.mem_Amax_iff hS _ _ _ _ _ _).2 ⟨h1.1, fun c hc => ?_⟩ :
    a ∈ Amax σ b f t x μ q z).2.symm
  have h2 := h1.2 c hc
  simp only [ham, hf] at h2 ⊢
  linarith

theorem f_joint (hD5 : JointProg A f) (hS : Standing B A ψ σ b f g X Xp) (μ : Ppsi ψ)
    {β : ℝ≥0 → Ω → EA} (hβ : IsAdmissible B A β) :
    StronglyMeasurable (fun p : (Ω × ℝ) × PA A =>
      f (ct T p.1.2) (Xp p.1.1) μ p.2 (β (ct T p.1.2) p.1.1)) := by
  have h1 := prog_ext (hD5 μ) T
  have h2 : Measurable (fun p : (Ω × ℝ) × PA A =>
      ((Xp p.1.1, (p.2, β (ct T p.1.2) p.1.1)), p.1.2)) :=
    ((hS.2.2.1.2.1.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.prodMk ((prog_ext hβ.1 T).measurable.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  exact h1.comp_measurable h2

theorem fbar_meas (hD5 : JointProg A f) (hS : Standing B A ψ σ b f g X Xp) (μ : Ppsi ψ)
    (ν : Mflow A) {β : ℝ≥0 → Ω → EA} (hβ : IsAdmissible B A β) :
    StronglyMeasurable (fun p : Ω × ℝ =>
      fbar f (ct T p.2) (Xp p.1) μ (ν.1 (ct T p.2)) (β (ct T p.2) p.1)) := by
  have hρ : Measurable (fun p : Ω × ℝ => (ν.1 (ct T p.2) : Measure (PA A))) :=
    (flow_meas hS ν).comp ((ct_meas T).comp measurable_snd)
  exact int_meas hρ (f_joint hD5 hS μ hβ)

theorem f_int (hD5 : JointProg A f) (hS : Standing B A ψ σ b f g X Xp) {μ : Ppsi ψ} {K R : ℝ}
    (hG : GoodM ψ f g K R μ)
    {β : ℝ≥0 → Ω → EA} (hβ : IsAdmissible B A β) (ω : Ω) (s : ℝ) (ρ : ProbabilityMeasure (PA A)) :
    Integrable (fun q => f (ct T s) (Xp ω) μ q (β (ct T s) ω)) (ρ : Measure (PA A)) := by
  refine Integrable.mono' (integrable_const (K * (ψ (Xp ω) + R)))
    ((f_joint hD5 hS μ hβ).comp_measurable (measurable_prodMk_left (x := (ω, s)))).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  have := hG (ct T s) (Xp ω) q _ (hβ.2 (ct T s) ω)
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (g (Xp ω) μ)]

/-- The Hamiltonian along an optimal control, and the bound for other controls. -/
theorem HH_cmp (hD5 : JointProg A f) (hS : Standing B A ψ σ b f g X Xp) {μ : Ppsi ψ} {K R : ℝ}
    (hG : GoodM ψ f g K R μ) (ν : Mflow A) {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ} {q₀ : PA A}
    {α : ℝ≥0 → Ω → EA} (hα : IsAdmissible B A α) {ω : Ω} {s : ℝ}
    (hm : α (ct T s) ω ∈ Amax σ b f (ct T s) (Xp ω) μ q₀ (fun j => Z j (ct T s) ω ())) :
    HH σ b f Xp μ ν Z (ω, s) = fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (α (ct T s) ω) +
      ∑ j, theta σ b Xp μ α (ct T s) ω j * Z j (ct T s) ω () ∧
    ∀ β, IsAdmissible B A β → fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω) +
      ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω () ≤ HH σ b f Xp μ ν Z (ω, s) := by
  have hs : ∀ β : ℝ≥0 → Ω → EA, IsAdmissible B A β → ∀ q,
      ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()) (β (ct T s) ω) =
      f (ct T s) (Xp ω) μ q (β (ct T s) ω) +
        ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω () := by
    intro β _ q
    simp only [ham, theta, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hint : ∀ β : ℝ≥0 → Ω → EA, IsAdmissible B A β →
      Integrable (fun q => ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ())
        (β (ct T s) ω)) (ν.1 (ct T s) : Measure (PA A)) ∧
      ∫ q, ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()) (β (ct T s) ω)
        ∂(ν.1 (ct T s) : Measure (PA A)) = fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω) +
        ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω () := by
    intro β hβ
    have h1 := f_int hD5 hS hG hβ ω s (ν.1 (ct T s))
    simp_rw [hs β hβ]
    refine ⟨h1.add (integrable_const _), ?_⟩
    rw [integral_add h1 (integrable_const _), integral_const]
    simp [fbar]
  have hHam : ∀ q, Ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()) =
      ham σ b f (ct T s) (Xp ω) μ q (fun j => Z j (ct T s) ω ()) (α (ct T s) ω) := max_all hS hm
  have hHH : HH σ b f Xp μ ν Z (ω, s) = ∫ q, ham σ b f (ct T s) (Xp ω) μ q
      (fun j => Z j (ct T s) ω ()) (α (ct T s) ω) ∂(ν.1 (ct T s) : Measure (PA A)) := by
    simp only [HH, Hbar, hHam]
  refine ⟨by rw [hHH, (hint α hα).2], fun β hβ => ?_⟩
  rw [← (hint β hβ).2, hHH]
  refine integral_mono (hint β hβ).1 (hint α hα).1 fun q => ?_
  simp only
  rw [← hHam q]
  exact le_csSup (ham_bdd hS _ _ _ _ _) ⟨_, hβ.2 _ _, rfl⟩

theorem optimal_set (hS : Standing B A ψ σ b f g X Xp) (hA : A.Nonempty) (hD5 : JointProg A f)
    (μ : Ppsi ψ) (ν : Mflow A) {Y : ℝ≥0 → Ω → Unit → ℝ} {Z : Fin d → ℝ≥0 → Ω → Unit → ℝ}
    (hYZ : IsBSDE71 B σ b f g Xp μ ν Y Z) (q₀ : PA A) :
    (Aopt B σ b f Xp μ Z q₀).Nonempty ∧
    ∀ α ∈ Aopt B σ b f Xp μ Z q₀,
      (∃ D, IsDensity B σ b Xp μ α D) ∧
      (∀ β : ℝ≥0 → Ω → EA, IsAdmissible B A β →
        ∀ Dα Dβ : Ω → ℝ, IsDensity B σ b Xp μ α Dα → IsDensity B σ b Xp μ β Dβ →
          JrewNu B f g Xp μ ν β Dβ ≤ JrewNu B f g Xp μ ν α Dα) ∧
      (∀ Dα : Ω → ℝ, IsDensity B σ b Xp μ α Dα →
        ∫ ω, Y 0 ω () ∂B.P = JrewNu B f g Xp μ ν α Dα) := by
  haveI := B.isProb
  obtain ⟨K, R, c, hK, hR, hc, -, hG, hgood⟩ := good_consts hS (tendsto_const_nhds (x := μ))
  obtain ⟨hZ, hYm, hYT, J, hJ, heq⟩ := bsde_incr hYZ
  obtain ⟨αs, hαs, hαs2⟩ := MFGS.exists_opt_control hS hA μ q₀ (Zv_prog hZ)
  -- running reward
  set F : (ℝ≥0 → Ω → EA) → Ω → ℝ := fun β ω => (∫ t in Set.Icc (0 : ℝ) T,
    fbar f t.toNNReal (Xp ω) μ (ν.1 t.toNNReal) (β t.toNNReal ω)) + g (Xp ω) μ with hF
  set G : (ℝ≥0 → Ω → EA) → Ω → ℝ := fun β ω => ∑ j, (J j T ω - ∫ s in Set.Icc (0 : ℝ) T,
    theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω ()) with hGd
  have hfb : ∀ β, IsAdmissible B A β → ∀ ω s,
      |fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω)| ≤ K * (ψ (Xp ω) + R) := by
    intro β hβ ω s
    refine int_prob_le fun q => ?_
    have := hG (ct T s) (Xp ω) q _ (hβ.2 (ct T s) ω)
    linarith [abs_nonneg (g (Xp ω) μ)]
  have hfi : ∀ β, IsAdmissible B A β → ∀ ω, IntegrableOn (fun s =>
      fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω)) (Set.Icc (0 : ℝ) T) := by
    intro β hβ ω
    refine Integrable.mono' (integrable_const (K * (ψ (Xp ω) + R)))
      ((fbar_meas hD5 hS μ ν hβ).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun s => hfb β hβ ω s)
  have hFe : ∀ β ω, F β ω = (∫ s in Set.Icc (0 : ℝ) T,
      fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω)) + g (Xp ω) μ := by
    intro β ω
    simp only [hF]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [ct_eq hs.2]
  have hF2 : ∀ β, IsAdmissible B A β → MemLp (F β) 2 B.P := by
    intro β hβ
    have hm : AEStronglyMeasurable (F β) B.P := by
      have e : F β = fun ω => (∫ s in Set.Icc (0 : ℝ) T,
        fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω)) + g (Xp ω) μ := funext (hFe β)
      rw [e]
      exact ((fbar_meas hD5 hS μ ν hβ).aestronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Icc (0 : ℝ) T))).add
        ((hS.2.2.2.1.2.2 μ).comp hS.2.2.1.2.1).aestronglyMeasurable
    have hdom : MemLp (fun ω => (T + 1 : ℝ) * (K * (ψ (Xp ω) + R))) 2 B.P :=
      (((psi_memLp hS).add (memLp_const R)).const_mul K).const_mul _
    refine hdom.mono hm (ae_of_all _ fun ω => ?_)
    have hψ0 : 0 ≤ ψ (Xp ω) := zero_le_one.trans (hS.1.2 _)
    have hnn : 0 ≤ K * (ψ (Xp ω) + R) := by positivity
    rw [hFe, Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) T)
      (f := fun s => fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω))
      (C := K * (ψ (Xp ω) + R)) (by simp) (fun s _ => hfb β hβ ω s)
    have h2 : volume.real (Set.Icc (0 : ℝ) T) = T := by simp
    rw [h2] at h1
    obtain ⟨a0, ha0⟩ := hA
    have h3 : |g (Xp ω) μ| ≤ K * (ψ (Xp ω) + R) := by
      have := hG 0 (Xp ω) q₀ a0 ha0
      linarith [abs_nonneg (f 0 (Xp ω) μ q₀ a0)]
    calc ‖_ + g (Xp ω) μ‖ ≤ K * (ψ (Xp ω) + R) * T + K * (ψ (Xp ω) + R) :=
          (norm_add_le _ _).trans (add_le_add h1 h3)
      _ = _ := by ring
  -- comparison
  have hJ0 : ∀ᵐ ω ∂B.P, ∀ j, J j 0 ω = 0 := ae_all_iff.2 fun j => ito_zero B (hJ j)
  have hZi := ae_all_iff.2 fun j => sect_int (hZ j)
  have hthi : ∀ β, IsAdmissible B A β → ∀ᵐ ω ∂B.P, ∀ j, IntegrableOn (fun s : ℝ =>
      theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω ()) (Set.Icc (0 : ℝ) T) := by
    intro β hβ
    have h1 := ae_all_iff.2 fun j => sect_sm (bdd_L2F (B := B) (T := T) (theta_prog hS μ hβ j) (c := c) (by
      filter_upwards [theta_bd hgood μ hβ] with ω hω t ht using hω t ht j))
    filter_upwards [h1, hZi, theta_bd hgood μ hβ] with ω e1 e2 e3 j
    refine Integrable.bdd_mul (e2 j) (e1 j) (c := c) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact e3 _ (Real.toNNReal_le_iff_le_coe.2 hs.2) j
  have hthe : ∀ β, IsAdmissible B A β → ∀ᵐ ω ∂B.P,
      IntegrableOn (fun s : ℝ => ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω ())
        (Set.Icc (0 : ℝ) T) ∧
      ∫ s in Set.Icc (0 : ℝ) T, ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω () =
        ∑ j, ∫ s in Set.Icc (0 : ℝ) T, theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω () := by
    intro β hβ
    filter_upwards [hthi β hβ] with ω hω
    have e : Set.EqOn (fun s : ℝ => ∑ j, theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω ())
        (fun s : ℝ => ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω ()) (Set.Icc (0 : ℝ) T) :=
      fun s hs => by simp only [ct_eq hs.2]
    refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun j _ => hω j) e measurableSet_Icc, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Icc e, integral_finsetSum _ fun j _ => hω j]
  have hbase : ∀ᵐ ω ∂B.P, ∀ β, Y 0 ω () + G β ω = g (Xp ω) μ +
      (∫ s in Set.Icc (0 : ℝ) T, HH σ b f Xp μ ν Z (ω, s)) -
      ∑ j, ∫ s in Set.Icc (0 : ℝ) T, theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω () := by
    filter_upwards [heq 0 T zero_le le_rfl, hJ0, hYT] with ω h1 h2 h3 β
    simp only [h2, sub_zero, h3, NNReal.coe_zero] at h1
    rw [integral_Icc_eq_integral_Ioc, ← h1]
    simp only [hGd, Finset.sum_sub_distrib]
    ring
  have hpt := fun ω s => HH_cmp hD5 hS hG ν (Z := Z) (q₀ := q₀) hαs (ω := ω) (s := s)
    (hαs2 (ct T s) ω)
  have hHi : ∀ᵐ ω ∂B.P, IntegrableOn (fun s => HH σ b f Xp μ ν Z (ω, s)) (Set.Icc (0 : ℝ) T) := by
    filter_upwards [hthe αs hαs] with ω h1
    have e : (fun s => HH σ b f Xp μ ν Z (ω, s)) = fun s =>
      fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (αs (ct T s) ω) +
      ∑ j, theta σ b Xp μ αs (ct T s) ω j * Z j (ct T s) ω () := funext fun s => (hpt ω s).1
    rw [e]
    exact (hfi αs hαs ω).add h1.1
  have hle : ∀ β, IsAdmissible B A β → ∀ᵐ ω ∂B.P, F β ω ≤ Y 0 ω () + G β ω := by
    intro β hβ
    filter_upwards [hbase, hthe β hβ, hHi] with ω h1 h2 h3
    rw [h1 β, hFe, ← h2.2]
    have h4 := integral_mono ((hfi β hβ ω).add h2.1) h3 fun s => (hpt ω s).2 β hβ
    have h5 : ∫ s in Set.Icc (0 : ℝ) T, ((fun s =>
        fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (β (ct T s) ω)) + fun s =>
        ∑ j, theta σ b Xp μ β (ct T s) ω j * Z j (ct T s) ω ()) s = _ :=
      integral_add (hfi β hβ ω) h2.1
    rw [h5] at h4
    linarith
  have heqo : ∀ α ∈ Aopt B σ b f Xp μ Z q₀, ∀ᵐ ω ∂B.P, F α ω = Y 0 ω () + G α ω := by
    intro α hα
    have h0 := Measure.ae_ae_of_ae_prod (MFGC.ae_swap hα.2)
    filter_upwards [hbase, hthe α hα.1, h0] with ω h1 h2 h3
    rw [h1 α, hFe, ← h2.2]
    have h4 : ∫ s in Set.Icc (0 : ℝ) T, HH σ b f Xp μ ν Z (ω, s) = ∫ s in Set.Icc (0 : ℝ) T,
        (fbar f (ct T s) (Xp ω) μ (ν.1 (ct T s)) (α (ct T s) ω) +
        ∑ j, theta σ b Xp μ α (ct T s) ω j * Z j (ct T s) ω ()) := by
      refine integral_congr_ae ?_
      filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with s hs hs2
      refine (HH_cmp hD5 hS hG ν hα.1 (q₀ := q₀) ?_).1
      rw [ct_eq hs2.2]; exact hs
    rw [h4, integral_add (hfi α hα.1 ω) h2.1]
    ring
  have hαsO : αs ∈ Aopt B σ b f Xp μ Z q₀ := ⟨hαs, ae_of_all _ fun p => hαs2 _ _⟩
  obtain ⟨Ds, hDs⟩ := dens_exists hS hc hgood μ hαs
  have hG2 : ∀ β, IsAdmissible B A β → MemLp (G β) 2 B.P := by
    intro β hβ
    obtain ⟨D, hD⟩ := dens_exists hS hc hgood μ hβ
    exact memLp_finsetSum _ fun j _ => ((dens_props hc hgood μ hβ hD).2.2 j _ _ (hJ j)).1
  have hY2 : MemLp (fun ω => Y 0 ω ()) 2 B.P := by
    refine ((hF2 αs hαs).sub (hG2 αs hαs)).ae_eq ?_
    filter_upwards [heqo αs hαsO] with ω hω
    simp only [Pi.sub_apply, hω]; ring
  have hval : ∀ β, IsAdmissible B A β → ∀ D, IsDensity B σ b Xp μ β D →
      ∫ ω, D ω * (Y 0 ω () + G β ω) ∂B.P = ∫ ω, Y 0 ω () ∂B.P := by
    intro β hβ D hD
    obtain ⟨p1, p2, p3⟩ := dens_props hc hgood μ hβ hD
    have e : ∀ ω, D ω * (Y 0 ω () + G β ω) = D ω * Y 0 ω () + ∑ j, D ω * (J j T ω -
        ∫ s in Set.Icc (0 : ℝ) T, theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω ()) := by
      intro ω; rw [mul_add, hGd, Finset.mul_sum]
    have hi : ∀ j, Integrable (fun ω => D ω * (J j T ω -
        ∫ s in Set.Icc (0 : ℝ) T, theta σ b Xp μ β s.toNNReal ω j * Z j s.toNNReal ω ())) B.P :=
      fun j => (MFGLib.imul p1 (p3 j _ _ (hJ j)).1)
    simp_rw [e]
    rw [integral_add ((MFGLib.imul p1 hY2)) (integrable_finsetSum _ fun j _ => hi j),
      integral_finsetSum _ fun j _ => hi j, p2 _ (hYm 0),
      Finset.sum_eq_zero fun j _ => (p3 j _ _ (hJ j)).2, add_zero]
  have hvalo : ∀ α ∈ Aopt B σ b f Xp μ Z q₀, ∀ Dα, IsDensity B σ b Xp μ α Dα →
      ∫ ω, Y 0 ω () ∂B.P = JrewNu B f g Xp μ ν α Dα := by
    intro α hα Dα hD
    rw [← hval α hα.1 Dα hD]
    refine integral_congr_ae ?_
    filter_upwards [heqo α hα] with ω hω
    rw [← hω]
  refine ⟨⟨αs, hαsO⟩, fun α hα => ⟨dens_exists hS hc hgood μ hα.1, ?_, hvalo α hα⟩⟩
  intro β hβ Dα Dβ hDα hDβ
  rw [← hvalo α hα Dα hDα, ← hval β hβ Dβ hDβ]
  have p1 := (dens_props hc hgood μ hβ hDβ).1
  refine integral_mono_ae ((MFGLib.imul p1 (hF2 β hβ))) ((MFGLib.imul p1 (hY2.add (hG2 β hβ)))) ?_
  filter_upwards [hle β hβ] with ω hω
  have hD0 : 0 ≤ Dβ ω := (density_pos hDβ ω).le
  exact mul_le_mul_of_nonneg_left hω hD0

end Main

end MFGO

namespace MFGW

section Iso

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem cf_sub {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (u : ℝ) :
    ‖charFun (P.map X) u - charFun (P.map Y) u‖ ≤
      |u| * (eLpNorm (fun ω => X ω - Y ω) 2 P).toReal := by
  have hm : ∀ {Z : Ω → ℝ}, MemLp Z 2 P →
      charFun (P.map Z) u = ∫ ω, Complex.exp (u * Z ω * Complex.I) ∂P := by
    intro Z hZ
    rw [charFun_apply_real, integral_map hZ.1.aemeasurable]
    exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I)).aestronglyMeasurable
  have hi : ∀ {Z : Ω → ℝ}, MemLp Z 2 P →
      Integrable (fun ω => Complex.exp (u * Z ω * Complex.I)) P := by
    intro Z hZ
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (u * x * Complex.I)).comp_aestronglyMeasurable hZ.1
    · rw [show (u : ℂ) * Z ω * Complex.I = ((u * Z ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  rw [hm hX, hm hY, ← integral_sub (hi hX) (hi hY)]
  have hD : MemLp (fun ω => X ω - Y ω) 2 P := hX.sub hY
  have hD1 : MemLp (fun ω => X ω - Y ω) 1 P := hD.mono_exponent (by norm_num)
  have hpt : ∀ ω, ‖Complex.exp (u * X ω * Complex.I) - Complex.exp (u * Y ω * Complex.I)‖ ≤
      |u| * ‖X ω - Y ω‖ := by
    intro ω
    have e : Complex.exp (u * X ω * Complex.I) - Complex.exp (u * Y ω * Complex.I) =
        Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((u * (X ω - Y ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2 <;> push_cast <;> ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc _ ≤ ∫ ω, |u| * ‖X ω - Y ω‖ ∂P :=
        norm_integral_le_of_norm_le ((memLp_one_iff_integrable.1 hD1).norm.const_mul _)
          (ae_of_all _ hpt)
    _ = |u| * (eLpNorm (fun ω => X ω - Y ω) 1 P).toReal := by
        rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm,
          integral_norm_eq_lintegral_enorm hD1.1]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hD.2.ne ?_) (abs_nonneg _)
        exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hD.1

end Iso

theorem isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ h, P.map (Φ h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let P : Measure (w → ℝ) := Measure.infinitePi (fun _ : w => gaussianReal 0 1)
  haveI hP : IsProbabilityMeasure P := inferInstance
  have law : ∀ i, P.map (fun ω : w → ℝ => ω i) = gaussianReal 0 1 := fun i =>
    Measure.infinitePi_map_eval (fun _ : w => gaussianReal 0 1) i
  have mp : ∀ i, MeasurePreserving (fun ω : w → ℝ => ω i) P (gaussianReal 0 1) := fun i =>
    ⟨measurable_pi_apply i, law i⟩
  have mem : ∀ i, MemLp (fun ω : w → ℝ => ω i) 2 P := fun i =>
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).comp_measurePreserving (mp i)
  have ind : iIndepFun (fun (i : w) (ω : w → ℝ) => ω i) P :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have m0 : ∀ i, ∫ ω, ω i ∂P = 0 := by
    intro i
    have h2 : ∫ ω : w → ℝ, ω i ∂P = ∫ x, x ∂(P.map (fun ω : w → ℝ => ω i)) :=
      (integral_map (μ := P) (φ := fun ω : w → ℝ => ω i) (f := fun x : ℝ => x)
        (measurable_pi_apply i).aemeasurable aestronglyMeasurable_id).symm
    rw [h2, law i, integral_id_gaussianReal]
  let Z : w → Lp ℝ 2 P := fun i => (mem i).toLp
  have hin : ∀ i j, inner ℝ (Z i) (Z j) = ∫ ω, ω i * ω j ∂P := by
    intro i j
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(mem i).coeFn_toLp, (mem j).coeFn_toLp] with ω h1 h2
    simp only [Z, h1, h2]
    simp [mul_comm]
  have on : Orthonormal ℝ Z := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 : ‖Z i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hin]
        have h2 : ∫ ω : w → ℝ, ω i * ω i ∂P =
            ∫ x, x * x ∂(P.map (fun ω : w → ℝ => ω i)) :=
          (integral_map (μ := P) (φ := fun ω : w → ℝ => ω i) (f := fun x : ℝ => x * x)
            (measurable_pi_apply i).aemeasurable
            (by fun_prop : Continuous fun x : ℝ => x * x).aestronglyMeasurable).symm
        rw [h2, law i]
        have h3 := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by norm_num))] at h3
        simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h3
        simpa [sq] using h3
      nlinarith [norm_nonneg (Z i)]
    · show inner ℝ (Z i) (Z j) = 0
      rw [hin]
      have := (ind.indepFun hij).integral_fun_mul_eq_mul_integral (mem i).1 (mem j).1
      rw [this, m0, zero_mul]
  let Φ : H →ₗᵢ[ℝ] Lp ℝ 2 P := on.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  refine ⟨w → ℝ, inferInstance, P, hP, Φ, fun h => ?_⟩
  have hs : HasSum (fun i => (b.repr h i) • Z i) (Φ h) :=
    on.orthogonalFamily.hasSum_linearIsometry (b.repr h)
  set c : w → ℝ := fun i => b.repr h i with hc
  set S : Finset w → Lp ℝ 2 P := fun F => ∑ i ∈ F, c i • Z i with hS
  have hST : Tendsto S atTop (𝓝 (Φ h)) := hs
  -- law of the partial sums
  have hSae : ∀ F, (S F : (w → ℝ) → ℝ) =ᵐ[P] ∑ i ∈ F, fun ω : w → ℝ => c i * ω i := by
    intro F
    induction F using Finset.induction_on with
    | empty => simpa [hS] using Lp.coeFn_zero ℝ 2 P
    | insert a F ha ih =>
      have e1 : S (insert a F) = c a • Z a + S F := by simp only [hS]; rw [Finset.sum_insert ha]
      rw [e1, Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • Z a) (S F), Lp.coeFn_smul (c a) (Z a),
        (mem a).coeFn_toLp, ih] with ω h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h4, Pi.add_apply]
      simp only [Z, h3, smul_eq_mul]
  have hSn : ∀ F, ‖S F‖ ^ 2 = ∑ i ∈ F, c i ^ 2 := by
    intro F
    have := on.orthogonalFamily.norm_sum (fun i => c i) F
    simpa [hS, LinearIsometry.toSpanSingleton_apply] using this
  have hcf : ∀ F u, charFun (P.map (S F)) u = Complex.exp (-((‖S F‖ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
    intro F u
    have ind2 : iIndepFun (fun (i : w) (ω : w → ℝ) => c i * ω i) P :=
      ind.comp (fun i x => c i * x) (fun i => measurable_const.mul measurable_id)
    rw [Measure.map_congr (hSae F), iIndepFun.charFun_map_finsetSum_eq_prod
      (X := fun (i : w) (ω : w → ℝ) => c i * ω i)
      (fun i _ => (measurable_const.mul (measurable_pi_apply i)).aemeasurable) (ind2.restrict F), Finset.prod_apply]
    have h1 : ∀ i, charFun (P.map fun ω : w → ℝ => c i * ω i) u =
        Complex.exp (-((c i ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
      intro i
      have e : P.map (fun ω : w → ℝ => c i * ω i) =
          (P.map (fun ω : w → ℝ => ω i)).map (fun x => c i * x) := by
        exact (Measure.map_map (μ := P) (g := fun x : ℝ => c i * x) (f := fun ω : w → ℝ => ω i)
        (measurable_const.mul measurable_id) (measurable_pi_apply i)).symm
      rw [e, law i, gaussianReal_map_const_mul, charFun_gaussianReal]
      congr 1
      push_cast
      simp
    simp_rw [h1]
    rw [← Complex.exp_sum, hSn, Finset.sum_neg_distrib]
    congr 2
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
  have hcf2 : ∀ u, charFun (P.map (Φ h)) u =
      Complex.exp (-((‖Φ h‖ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by
    intro u
    have t1 : Tendsto (fun F => charFun (P.map (S F)) u) atTop (𝓝 (charFun (P.map (Φ h)) u)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun F => |u| * (eLpNorm (fun ω => S F ω - Φ h ω) 2 P).toReal) atTop
          (𝓝 0) := by
        have h3 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' S (Φ h)).1 hST
        have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
        have h5 := h4.const_mul |u|
        rw [ENNReal.toReal_zero, mul_zero] at h5
        exact h5
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun F => cf_sub (Lp.memLp (S F)) (Lp.memLp (Φ h)) u) h2
    have t2 : Tendsto (fun F => charFun (P.map (S F)) u) atTop
        (𝓝 (Complex.exp (-((‖Φ h‖ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)))) := by
      simp_rw [hcf]
      have hcts : Continuous fun x : Lp ℝ 2 P =>
          Complex.exp (-((‖x‖ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) := by fun_prop
      exact (hcts.tendsto _).comp hST
    exact tendsto_nhds_unique t1 t2
  haveI : IsProbabilityMeasure (P.map (Φ h)) :=
    Measure.isProbabilityMeasure_map (Lp.aestronglyMeasurable _).aemeasurable
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [hcf2, charFun_gaussianReal, Φ.norm_map]
  congr 1
  push_cast
  simp

/-- A pre-Brownian motion with measurable marginals exists. -/
theorem exists_pre : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X : ℝ≥0 → Ω → ℝ),
    (∀ t, StronglyMeasurable (X t)) ∧ IsPreBrownianReal X P := by
  obtain ⟨Ω, mΩ, P, hP, Φ, hΦ⟩ := isonormal (Lp ℝ 2 (volume : Measure ℝ))
  have hfin : ∀ t : ℝ≥0, volume (Set.Ioc (0 : ℝ) t) ≠ ⊤ := fun t => by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  let e : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ) := fun t =>
    indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  have he : ∀ s t, s ≤ t → inner ℝ (e s) (e t) = (s : ℝ) := by
    intro s t hst
    have h1 := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℝ)
      (measurableSet_Ioc (a := (0 : ℝ)) (b := s)) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))
      (hfin s) (hfin t)
    refine h1.trans ?_
    rw [Set.Ioc_inter_Ioc, max_self, min_eq_left (by exact_mod_cast hst)]
    simp [Measure.real, Real.volume_Ioc]
  have mean : ∀ h, ∫ ω, Φ h ω ∂P = 0 := by
    intro h
    have h2 : ∫ ω, Φ h ω ∂P = ∫ x, x ∂(P.map (Φ h)) :=
      (integral_map (Lp.aestronglyMeasurable _).aemeasurable aestronglyMeasurable_id).symm
    rw [h2, hΦ, integral_id_gaussianReal]
  refine ⟨Ω, mΩ, P, hP, fun t => Φ (e t), fun t => Lp.stronglyMeasurable _, ?_⟩
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ⟨?_⟩⟩ (fun t => mean _) ?_
  · have hXm : AEMeasurable (fun ω => I.restrict (fun t => Φ (e t) ω)) P :=
      aemeasurable_pi_lambda _ fun i => (Lp.stronglyMeasurable _).measurable.aemeasurable
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    refine ⟨0, ‖∑ i : I, L (Pi.single i 1) • e i‖₊ ^ 2, ?_⟩
    rw [← hΦ, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hXm]
    refine Measure.map_congr ?_
    have h1 : ∀ F : Finset I, (Φ (∑ i ∈ F, L (Pi.single i 1) • e i) : Ω → ℝ) =ᵐ[P]
        fun ω => ∑ i ∈ F, L (Pi.single i 1) * Φ (e i) ω := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, map_zero]
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
        rw [hω]; simp
      | insert a F ha ih =>
        rw [Finset.sum_insert ha, map_add, map_smul]
        filter_upwards [Lp.coeFn_add (L (Pi.single a 1) • Φ (e a))
          (Φ (∑ i ∈ F, L (Pi.single i 1) • e i)), Lp.coeFn_smul (L (Pi.single a 1)) (Φ (e a)),
          ih] with ω h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Finset.sum_insert ha, smul_eq_mul]
    filter_upwards [h1 Finset.univ] with ω hω
    rw [hω, Function.comp_apply]
    have h2 := LinearMap.pi_apply_eq_sum_univ L.toLinearMap (I.restrict (fun t => Φ (e t) ω))
    refine h2.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, Finset.restrict]
    rw [mul_comm]
    congr 1
    show L _ = L _
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  · intro s t hst
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), mean, mean, zero_mul, sub_zero]
    have h1 : inner ℝ (Φ (e s)) (Φ (e t)) = (s : ℝ) := by rw [Φ.inner_map_map, he s t hst]
    rw [← h1, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [mul_comm]

end MFGW

namespace MFGW

/-- dyadic points -/
noncomputable def Dy (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ n

theorem Dy_two (n k : ℕ) : Dy (n + 1) (2 * k) = Dy n k := by
  rw [Dy, Dy, pow_succ]; push_cast
  rw [mul_comm (2 : ℝ≥0) (k : ℝ≥0), mul_div_mul_right _ _ (by norm_num)]

/-- Deterministic chaining. -/
theorem chain (x : ℝ≥0 → ℝ)
    (h : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n k, k < N * 2 ^ n →
      |x (Dy n (k + 1)) - x (Dy n k)| ≤ K * (9 / 10 : ℝ) ^ n) :
    ∃ y : ℝ≥0 → ℝ, Continuous y ∧
      ∀ t : ℝ≥0, Tendsto (fun n => x (Dy n ⌊t * 2 ^ n⌋₊)) atTop (𝓝 (y t)) := by
  have hfl : ∀ (N : ℕ) (t : ℝ≥0) (n : ℕ), t < N → ⌊t * 2 ^ n⌋₊ < N * 2 ^ n := by
    intro N t n ht
    have h1 : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le zero_le
    have h2 : t * 2 ^ n < N * 2 ^ n := mul_lt_mul_of_pos_right ht (by positivity)
    exact_mod_cast h1.trans_lt h2
  have hstep : ∀ (N : ℕ) (K : ℝ), 0 ≤ K → (∀ n k, k < N * 2 ^ n →
      |x (Dy n (k + 1)) - x (Dy n k)| ≤ K * (9 / 10 : ℝ) ^ n) → ∀ t : ℝ≥0, t < N → ∀ n,
      dist (x (Dy n ⌊t * 2 ^ n⌋₊)) (x (Dy (n + 1) ⌊t * 2 ^ (n + 1)⌋₊)) ≤ K * (9 / 10 : ℝ) ^ n := by
    intro N K hK hb t ht n
    set m := ⌊t * 2 ^ n⌋₊ with hm
    have h1 : (m : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le zero_le
    have h2 : t * 2 ^ n < m + 1 := Nat.lt_floor_add_one _
    have h3 : 2 * m ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      calc (2 : ℝ≥0) * m ≤ 2 * (t * 2 ^ n) := mul_le_mul_right h1 _
        _ = t * 2 ^ (n + 1) := by ring
    have h4 : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * m + 2 := by
      refine (Nat.floor_lt zero_le).2 ?_
      push_cast
      calc t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
        _ < 2 * (m + 1) := mul_lt_mul_of_pos_left h2 (by norm_num)
        _ = 2 * m + 2 := by ring
    have hpos : 0 ≤ K * (9 / 10 : ℝ) ^ n := by positivity
    rcases (by omega : ⌊t * 2 ^ (n + 1)⌋₊ = 2 * m ∨ ⌊t * 2 ^ (n + 1)⌋₊ = 2 * m + 1) with e | e
    · rw [e, Dy_two, dist_self]; exact hpos
    · rw [e, ← Dy_two n m, dist_comm, Real.dist_eq]
      have hlt := hfl N t n ht
      refine (hb (n + 1) (2 * m) ?_).trans ?_
      · rw [pow_succ]; rw [← hm] at hlt; nlinarith
      · refine mul_le_mul_of_nonneg_left ?_ hK
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  have hex : ∀ t : ℝ≥0, ∃ y, Tendsto (fun n => x (Dy n ⌊t * 2 ^ n⌋₊)) atTop (𝓝 y) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨K, hK, hb⟩ := h N
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (9 / 10) K (by norm_num) (hstep N K hK hb t hN))
  choose y hy using hex
  refine ⟨y, continuous_iff_continuousAt.2 fun t => ?_, hy⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  obtain ⟨K, hK, hb⟩ := h N
  have hd : ∀ s : ℝ≥0, s < N → ∀ n, dist (x (Dy n ⌊s * 2 ^ n⌋₊)) (y s) ≤
      K * (9 / 10 : ℝ) ^ n / (1 - 9 / 10) := fun s hs n =>
    dist_le_of_le_geometric_of_tendsto (9 / 10) K (by norm_num) (hstep N K hK hb s hs) (hy s) n
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => 21 * K * (9 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (21 * K)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨1 / 2 ^ n, by positivity, fun s hs => ?_⟩
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hs' : |(s : ℝ) - t| < 1 / 2 ^ n := by rwa [NNReal.dist_eq] at hs
  have hsN : s < N := by
    refine lt_of_le_of_lt ?_ hN
    rw [← NNReal.coe_le_coe]; push_cast
    have : (1 : ℝ) / 2 ^ n ≤ 1 := by rw [div_le_one h2n]; exact h2n1
    linarith [(abs_lt.1 hs').2]
  have htN : t < N := lt_of_le_of_lt (le_add_of_nonneg_right zero_le) hN
  have hdiff : |(s : ℝ) * 2 ^ n - t * 2 ^ n| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos h2n]
    calc |(s : ℝ) - t| * 2 ^ n < 1 / 2 ^ n * 2 ^ n := mul_lt_mul_of_pos_right hs' h2n
      _ = 1 := by field_simp
  have key : dist (x (Dy n ⌊s * 2 ^ n⌋₊)) (x (Dy n ⌊t * 2 ^ n⌋₊)) ≤ K * (9 / 10 : ℝ) ^ n := by
    have a1 : ((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ s * 2 ^ n := by
      have : ((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ≥0) ≤ s * 2 ^ n := Nat.floor_le zero_le
      exact_mod_cast this
    have a2 : (s : ℝ) * 2 ^ n < (⌊s * 2 ^ n⌋₊ : ℕ) + 1 := by
      have : s * 2 ^ n < ((⌊s * 2 ^ n⌋₊ : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one _
      exact_mod_cast this
    have b1 : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ t * 2 ^ n := by
      have : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le zero_le
      exact_mod_cast this
    have b2 : (t : ℝ) * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℕ) + 1 := by
      have : t * 2 ^ n < ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one _
      exact_mod_cast this
    have hs1 := hfl N s n hsN
    have ht1 := hfl N t n htN
    set p := ⌊s * 2 ^ n⌋₊
    set q := ⌊t * 2 ^ n⌋₊
    have c1 := (abs_lt.1 hdiff).1
    have c2 := (abs_lt.1 hdiff).2
    have d1 : p < q + 2 := by
      have : (p : ℝ) < q + 2 := by linarith
      exact_mod_cast this
    have d2 : q < p + 2 := by
      have : (q : ℝ) < p + 2 := by linarith
      exact_mod_cast this
    have hpos : 0 ≤ K * (9 / 10 : ℝ) ^ n := by positivity
    rcases (by omega : p = q ∨ p = q + 1 ∨ q = p + 1) with e | e | e
    · rw [e, dist_self]; exact hpos
    · rw [e, Real.dist_eq]; exact hb n q ht1
    · rw [e, dist_comm, Real.dist_eq]; exact hb n p hs1
  have e1 := hd s hsN n
  have e2 := hd t htN n
  have e3 : K * (9 / 10 : ℝ) ^ n / (1 - 9 / 10) = 10 * (K * (9 / 10 : ℝ) ^ n) := by ring
  rw [e3] at e1 e2
  calc dist (y s) (y t) ≤ dist (y s) (x (Dy n ⌊s * 2 ^ n⌋₊)) +
        dist (x (Dy n ⌊s * 2 ^ n⌋₊)) (x (Dy n ⌊t * 2 ^ n⌋₊)) +
          dist (x (Dy n ⌊t * 2 ^ n⌋₊)) (y t) := dist_triangle4 _ _ _ _
    _ ≤ 10 * (K * (9 / 10 : ℝ) ^ n) + K * (9 / 10 : ℝ) ^ n + 10 * (K * (9 / 10 : ℝ) ^ n) := by
        rw [dist_comm (y s)]; gcongr
    _ = 21 * K * (9 / 10 : ℝ) ^ n := by ring
    _ < ε := hn

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem gauss_mom (v : ℝ≥0) (p : ℕ) : ∫⁻ x, ‖x‖ₑ ^ (2 * p) ∂(gaussianReal 0 v) =
    (v : ℝ≥0∞) ^ p * ∫⁻ x, ‖x‖ₑ ^ (2 * p) ∂(gaussianReal 0 1) := by
  have h1 : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt v.2]
  rw [h1, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 : ∀ x : ℝ, ‖Real.sqrt v * x‖ₑ ^ (2 * p) = (v : ℝ≥0∞) ^ p * ‖x‖ₑ ^ (2 * p) := by
    intro x
    rw [enorm_mul, mul_pow, pow_mul, pow_mul]
    congr 2
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (NNReal.coe_nonneg v), ENNReal.ofReal_coe_nnreal]
  simp_rw [h2]
  exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem gauss_mom_fin : ∫⁻ x, ‖x‖ₑ ^ (2 * 2) ∂(gaussianReal 0 1) ≠ ⊤ := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
  have h2 := h.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h2
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
  refine lintegral_congr fun x => ?_
  rw [show ((4 : ℝ≥0∞).toReal) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rfl

theorem inc_mom {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hXm : ∀ t, StronglyMeasurable (X t))
    (s t : ℝ≥0) (p : ℕ) : ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (2 * p) ∂P =
      (nndist (s : ℝ) t : ℝ≥0∞) ^ p * ∫⁻ x, ‖x‖ₑ ^ (2 * p) ∂(gaussianReal 0 1) := by
  rw [← gauss_mom]
  have h := (hX.hasLaw_sub s t).map_eq
  have h2 : ∫⁻ x, ‖x‖ₑ ^ (2 * p) ∂(P.map (X s - X t)) = ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (2 * p) ∂P :=
    lintegral_map (by fun_prop) ((hXm s).sub (hXm t)).measurable
  rw [← h2, h]; rfl

theorem dyadic_bound {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hXm : ∀ t, StronglyMeasurable (X t)) (N : ℕ) :
    ∀ᵐ ω ∂P, ∃ K : ℝ, 0 ≤ K ∧ ∀ n k, k < N * 2 ^ n →
      |X (Dy n (k + 1)) ω - X (Dy n k) ω| ≤ K * (9 / 10 : ℝ) ^ n := by
  set C := ∫⁻ x, ‖x‖ₑ ^ (2 * 2) ∂(gaussianReal 0 1) with hC
  set r : ℝ≥0∞ := ENNReal.ofReal ((10 / 9) ^ 4) with hr
  have hrt : r ≠ ⊤ := ENNReal.ofReal_ne_top
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => r ^ n * ∑ k ∈ Finset.range (N * 2 ^ n),
    ‖X (Dy n (k + 1)) ω - X (Dy n k) ω‖ₑ ^ (2 * 2) with hF
  have hm1 : ∀ n k, Measurable (fun ω => ‖X (Dy n (k + 1)) ω - X (Dy n k) ω‖ₑ ^ (2 * 2)) :=
    fun n k => ((hXm _).sub (hXm _)).measurable.enorm.pow_const _
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (Finset.measurable_fun_sum _ fun k _ => hm1 n k).const_mul _
  have hd : ∀ n k, (nndist ((Dy n (k + 1) : ℝ≥0) : ℝ) (Dy n k) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by
    intro n k
    have e : nndist ((Dy n (k + 1) : ℝ≥0) : ℝ) (Dy n k) = (2⁻¹ : ℝ≥0) ^ n := by
      ext
      rw [coe_nndist, Real.dist_eq, Dy, Dy]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div, inv_pow]
    rw [e, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num)]; rfl
  have hI : ∀ n, ∫⁻ ω, F n ω ∂P = (N * C) * (r * 2⁻¹) ^ n := by
    intro n
    simp only [hF]
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => hm1 n k),
      lintegral_finsetSum _ fun k _ => hm1 n k]
    simp_rw [inc_mom hX hXm, hd]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hC, mul_pow]
    have e2 : (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    push_cast
    calc r ^ n * ((N : ℝ≥0∞) * 2 ^ n * ((2⁻¹ ^ n) ^ 2 * C)) =
        N * C * (r ^ n * 2⁻¹ ^ n) * ((2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ n) := by ring
      _ = _ := by rw [e2, mul_one]
  have hq : r * 2⁻¹ < 1 := by
    rw [hr, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_one]
    norm_num
  have hfin : ∫⁻ ω, ∑' n, F n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hFm n).aemeasurable]
    simp_rw [hI]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) gauss_mom_fin) ?_
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne'
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hFm) hfin] with ω hω
  set K4 := (∑' n, F n ω).toReal with hK4
  refine ⟨max 1 K4, le_trans zero_le_one (le_max_left _ _), fun n k hk => ?_⟩
  set z := X (Dy n (k + 1)) ω - X (Dy n k) ω with hz
  have h1 : r ^ n * ‖z‖ₑ ^ (2 * 2) ≤ ∑' n, F n ω := by
    refine le_trans ?_ (ENNReal.le_tsum n)
    refine mul_le_mul_right ?_ _
    exact Finset.single_le_sum (f := fun k => ‖X (Dy n (k + 1)) ω - X (Dy n k) ω‖ₑ ^ (2 * 2))
      (fun _ _ => zero_le) (Finset.mem_range.2 hk)
  have h2 : ((10 / 9 : ℝ) ^ n * |z|) ^ 4 ≤ K4 := by
    have h3 := ENNReal.toReal_mono hω.ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, hr,
      ENNReal.toReal_ofReal (by positivity), toReal_enorm, Real.norm_eq_abs] at h3
    refine le_trans (le_of_eq ?_) h3
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 4]
  have h4 : (10 / 9 : ℝ) ^ n * |z| ≤ max 1 K4 := by
    have h5 : ((10 / 9 : ℝ) ^ n * |z|) ^ 4 ≤ (max 1 K4) ^ 4 :=
      h2.trans ((le_max_right 1 K4).trans (le_self_pow₀ (le_max_left _ _) (by norm_num)))
    exact le_of_pow_le_pow_left₀ (by norm_num) (le_trans zero_le_one (le_max_left _ _)) h5
  have h6 : (9 / 10 : ℝ) ^ n * (10 / 9 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc |z| = (9 / 10 : ℝ) ^ n * ((10 / 9 : ℝ) ^ n * |z|) := by rw [← mul_assoc, h6, one_mul]
    _ ≤ (9 / 10 : ℝ) ^ n * max 1 K4 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := mul_comm _ _

theorem Dy_floor (t : ℝ≥0) (n : ℕ) :
    nndist ((Dy n ⌊t * 2 ^ n⌋₊ : ℝ≥0) : ℝ) t ≤ (2⁻¹ : ℝ≥0) ^ n := by
  rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, Dy]
  push_cast
  have h1 : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ t * 2 ^ n := by
    have : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le zero_le
    exact_mod_cast this
  have h2 : (t : ℝ) * 2 ^ n < (⌊t * 2 ^ n⌋₊ : ℕ) + 1 := by
    have : t * 2 ^ n < ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast this
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have e : ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ n - t =
      -((t * 2 ^ n - (⌊t * 2 ^ n⌋₊ : ℕ)) * (2 ^ n)⁻¹) := by field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity)), inv_pow]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem cont_mod {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hXm : ∀ t, StronglyMeasurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (Y t)) ∧ (∀ ω, Continuous fun t => Y t ω) ∧
      ∀ t, X t =ᵐ[P] Y t := by
  classical
  have h1 := ae_all_iff.2 (dyadic_bound hX hXm)
  set bad : Set Ω := toMeasurable P {ω | ¬ ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n k, k < N * 2 ^ n →
      |X (Dy n (k + 1)) ω - X (Dy n k) ω| ≤ K * (9 / 10 : ℝ) ^ n} with hbad
  have hb0 : P bad = 0 := by rw [hbad, measure_toMeasurable]; exact ae_iff.1 h1
  have hbm : MeasurableSet bad := measurableSet_toMeasurable _ _
  have hg : ∀ ω, ω ∉ bad → ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n k, k < N * 2 ^ n →
      |X (Dy n (k + 1)) ω - X (Dy n k) ω| ≤ K * (9 / 10 : ℝ) ^ n := by
    intro ω hω
    by_contra hcon
    exact hω (subset_toMeasurable P _ hcon)
  set XX : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => badᶜ.indicator (X (Dy n ⌊t * 2 ^ n⌋₊)) ω with hXX
  have hex : ∀ ω, ∃ y : ℝ≥0 → ℝ, Continuous y ∧
      ∀ t : ℝ≥0, Tendsto (fun n => XX n t ω) atTop (𝓝 (y t)) := by
    intro ω
    by_cases hω : ω ∈ bad
    · refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
      simp only [hXX, Set.indicator_of_notMem (show ω ∉ badᶜ from fun h => h hω)]
      exact tendsto_const_nhds
    · obtain ⟨y, h2, h3⟩ := chain (fun t => X t ω) (hg ω hω)
      refine ⟨y, h2, fun t => ?_⟩
      simp only [hXX, Set.indicator_of_mem (show ω ∈ badᶜ from hω)]
      exact h3 t
  choose y hyc hyl using hex
  have hXXm : ∀ n t, StronglyMeasurable (XX n t) := fun n t => (hXm _).indicator hbm.compl
  have hYm : ∀ t, StronglyMeasurable (fun ω => y ω t) := fun t =>
    stronglyMeasurable_of_tendsto atTop (fun n => hXXm n t)
      (tendsto_pi_nhds.2 fun ω => hyl ω t)
  refine ⟨fun t ω => y ω t, hYm, hyc, fun t => ?_⟩
  have hlim : Tendsto (fun n => ∫⁻ ω, ‖X (Dy n ⌊t * 2 ^ n⌋₊) ω - X t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have e1 : ∀ n, ∫⁻ ω, ‖X (Dy n ⌊t * 2 ^ n⌋₊) ω - X t ω‖ₑ ^ 2 ∂P ≤
        ((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) * ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) := by
      intro n
      have := inc_mom hX hXm (Dy n ⌊t * 2 ^ n⌋₊) t 1
      rw [pow_one, mul_one] at this
      rw [this, mul_one]
      exact mul_le_mul_left (ENNReal.coe_le_coe.2 (Dy_floor t n)) _
    have hg2 : ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) ≠ ⊤ := by
      have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).2
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h
      refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
      refine lintegral_congr fun x => ?_
      rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rfl
    have h0 : Tendsto (fun n : ℕ => (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one zero_le
        (by rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
    have h2 := ENNReal.Tendsto.mul_const (b := ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1)) h0
      (Or.inr hg2)
    rw [zero_mul] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) e1
  obtain ⟨s, hs, hs2⟩ := MFGLib.ae_subseq (fun n => (hXm _).aestronglyMeasurable)
    (hXm t).aestronglyMeasurable hlim
  have hgood : ∀ᵐ ω ∂P, ω ∉ bad := measure_eq_zero_iff_ae_notMem.1 hb0
  filter_upwards [hs2, hgood] with ω h2 h3
  have h4 := (hyl ω t).comp hs.tendsto_atTop
  refine tendsto_nhds_unique h2 (h4.congr fun n => ?_)
  simp only [hXX, Function.comp_apply, Set.indicator_of_mem (show ω ∈ badᶜ from h3)]

end

/-- Existence of a standard `d`-dimensional Brownian motion with continuous paths. -/
theorem exists_bm (d : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (W : ℝ≥0 → Ω → Fin d → ℝ),
    Peng1990.SMP.IsStdBrownian P W ∧ ∀ ω, Continuous fun t => W t ω := by
  obtain ⟨Ω, mΩ, P, hP, X, hXm, hX⟩ := exists_pre
  obtain ⟨Y, hYm, hYc, hXY⟩ := cont_mod hX hXm
  have hY : IsPreBrownianReal Y P := hX.congr hXY
  refine ⟨Fin d → Ω, inferInstance, Measure.pi (fun _ => P), inferInstance,
    fun t ω j => Y t (ω j), ⟨fun t => ?_, fun j => ⟨⟨fun I => ?_⟩, ?_⟩, ?_⟩, fun ω => ?_⟩
  · exact measurable_pi_iff.2 fun j => (hYm t).measurable.comp (measurable_pi_apply j)
  · exact (hY.hasLaw I).comp (measurePreserving_eval (fun _ : Fin d => P) j).hasLaw
  · exact ae_of_all _ fun ω => hYc (ω j)
  · exact iIndepFun_pi (μ := fun _ : Fin d => P) (X := fun _ (ω : Ω) (t : ℝ≥0) => Y t ω)
      (fun _ => (measurable_pi_iff.2 fun t => (hYm t).measurable).aemeasurable)
  · exact continuous_pi fun j => hYc (ω j)

end MFGW

namespace MFGX

noncomputable abbrev nu : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance nu_prob : IsProbabilityMeasure nu := ⟨by simp [nu]⟩

noncomputable def ker (t r : ℝ) : ℝ := max (t - r) 0

theorem ker_cont : Continuous (fun p : ℝ × ℝ => ker p.1 p.2) := by unfold ker; fun_prop

theorem ker_nonneg (t r : ℝ) : 0 ≤ ker t r := le_max_right _ _

theorem ker_le {t r : ℝ} (ht : t ≤ 1) (hr : 0 ≤ r) : ker t r ≤ 1 :=
  max_le (by linarith) zero_le_one

theorem ker_abs {t r : ℝ} (ht : t ≤ 1) (hr : 0 ≤ r) : |ker t r| ≤ 1 := by
  rw [abs_of_nonneg (ker_nonneg _ _)]; exact ker_le ht hr

theorem nu_mem : ∀ᵐ t ∂nu, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

noncomputable def opK (F : ℝ → ℝ) (r : ℝ) : ℝ := ∫ t, ker t r * F t ∂nu

noncomputable def opS (G : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r, ker t r * G r ∂nu

theorem int_bd {F : ℝ → ℝ} {c : ℝ} (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t| ≤ c) :
    |∫ t, F t ∂nu| ≤ c := by
  have h := norm_integral_le_of_norm_le_const (μ := nu) (f := F) (C := c) (by
    filter_upwards [nu_mem] with t ht using by simpa [Real.norm_eq_abs] using hF t ht)
  simpa [Real.norm_eq_abs] using h

theorem opK_bd {F : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : ∀ t, |F t| ≤ c) {r : ℝ} (hr : 0 ≤ r) :
    |opK F r| ≤ c := int_bd fun t ht => by
  rw [abs_mul]
  calc |ker t r| * |F t| ≤ 1 * c := mul_le_mul (ker_abs ht.2 hr) (hF t) (abs_nonneg _) zero_le_one
    _ = c := one_mul c

theorem opS_bd {G : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ r ∈ Set.Icc (0 : ℝ) 1, |G r| ≤ c) {t : ℝ}
    (ht : t ≤ 1) : |opS G t| ≤ c := int_bd fun r hr => by
  rw [abs_mul]
  calc |ker t r| * |G r| ≤ 1 * c := mul_le_mul (ker_abs ht hr.1) (hG r hr) (abs_nonneg _) zero_le_one
    _ = c := one_mul c

theorem opK_meas {F : ℝ → ℝ} (hF : Measurable F) : StronglyMeasurable (opK F) := by
  have h : StronglyMeasurable (fun p : ℝ × ℝ => ker p.2 p.1 * F p.2) :=
    ((ker_cont.comp continuous_swap).measurable.mul (hF.comp measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right' (ν := nu)

theorem ae_prod_nu : ∀ᵐ p ∂(nu.prod nu), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [nu, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem dual {F G : ℝ → ℝ} (hF : AEStronglyMeasurable F nu) (hG : AEStronglyMeasurable G nu) {c : ℝ}
    (hc : 0 ≤ c) (hFb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t| ≤ c) (hGb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |G t| ≤ c) :
    ∫ t, F t * opS G t ∂nu = ∫ r, opK F r * G r ∂nu := by
  have hi : Integrable (fun p : ℝ × ℝ => F p.1 * (ker p.1 p.2 * G p.2)) (nu.prod nu) := by
    refine Integrable.of_bound (C := c * c) ?_ ?_
    · exact (hF.comp_fst (ν := nu)).mul
        (ker_cont.aestronglyMeasurable.mul (hG.comp_snd (μ := nu)))
    · filter_upwards [ae_prod_nu] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |F p.1| * (|ker p.1 p.2| * |G p.2|) ≤ c * (1 * c) := by
            refine mul_le_mul (hFb _ hp.1) ?_ (by positivity) hc
            exact mul_le_mul (ker_abs hp.1.2 hp.2.1) (hGb _ hp.2) (abs_nonneg _) zero_le_one
        _ = c * c := by ring
  calc ∫ t, F t * opS G t ∂nu = ∫ t, ∫ r, F t * (ker t r * G r) ∂nu ∂nu := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ r, ∫ t, F t * (ker t r * G r) ∂nu ∂nu := integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        show ∫ t, F t * (ker t r * G r) ∂nu = opK F r * G r
        rw [opK, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun t => by ring)

theorem opK_eq (F : ℝ → ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    opK F r = ∫ t in r..1, (t - r) * F t := by
  rw [opK, intervalIntegral.integral_of_le hr.2]
  have h1 : ∫ t in Set.Icc (0 : ℝ) 1, ker t r * F t = ∫ t in Set.Ioc r 1, ker t r * F t := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc
      (fun t ht => ⟨hr.1.trans ht.1.le, ht.2⟩) fun t ht => ?_
    have : t ≤ r := by
      by_contra h
      exact ht.2 ⟨not_le.1 h, ht.1.2⟩
    rw [ker, max_eq_right (by linarith), zero_mul]
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [ker]
  rw [max_eq_left (by linarith [ht.1])]

theorem locint {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t| ≤ c) :
    Integrable ((Set.Icc (0 : ℝ) 1).indicator F) volume := by
  rw [integrable_indicator_iff measurableSet_Icc]
  refine Measure.integrableOn_of_bounded (M := c) (by simp) hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]; exact hb t ht

/-- A bounded function whose tails vanish is zero. -/
theorem inj0 {F : ℝ → ℝ} (hF : Integrable F volume)
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∫ t in r..1, F t = 0) : ∀ᵐ t ∂nu, F t = 0 := by
  have hd := LocallyIntegrable.ae_hasDerivAt_integral hF.locallyIntegrable
  have h01 : ∀ᵐ t ∂nu, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [nu, ← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae hd, h01] with t ht ht1
  have h1 := ht 1
  have h2 : (fun x => ∫ s in (1 : ℝ)..x, F s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht1.1 ht1.2] with x hx
    rw [intervalIntegral.integral_symm, h x ⟨hx.1.le, hx.2.le⟩, neg_zero]
  exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const t (0 : ℝ))

theorem inj {F : ℝ → ℝ} (hF : Measurable F) {c : ℝ} (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t| ≤ c)
    (h : ∀ᵐ r ∂nu, opK F r = 0) : ∀ᵐ t ∂nu, F t = 0 := by
  set F' := (Set.Icc (0 : ℝ) 1).indicator F with hF'
  have hFi := locint hF hb
  set F1 : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun t => t * F t) with hF1
  have hF1i : Integrable F1 volume := locint (c := c) (measurable_id.mul hF) fun t ht => by
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |F t| ≤ 1 * |F t| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ ≤ c := by rw [one_mul]; exact hb t ht
  set P0 : ℝ → ℝ := fun r => ∫ t in (1 : ℝ)..r, F' t with hP0
  set P1 : ℝ → ℝ := fun r => ∫ t in (1 : ℝ)..r, F1 t with hP1
  have hP0c : Continuous P0 := intervalIntegral.continuous_primitive
    (fun a b => hFi.intervalIntegrable) 1
  have hP1c : Continuous P1 := intervalIntegral.continuous_primitive
    (fun a b => hF1i.intervalIntegrable) 1
  have hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, opK F r = r * P0 r - P1 r := by
    intro r hr
    rw [opK_eq F hr]
    have e1 : ∫ t in r..1, (t - r) * F t = ∫ t in r..1, (F1 t - r * F' t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hr.2] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
      simp only [hF1, hF', Set.indicator_of_mem ht']
      ring
    rw [e1, intervalIntegral.integral_sub hF1i.intervalIntegrable
      (hFi.intervalIntegrable.const_mul r), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_symm 1 r, intervalIntegral.integral_symm 1 r]
    simp only [hP0, hP1]; ring
  have hg0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * P0 r - P1 r = 0 := by
    have h1 : (fun r => r * P0 r - P1 r) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ => 0 := by
      filter_upwards [h, nu_mem] with r h1 h2
      rw [← hg r h2, h1]
    exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) h1
      ((continuous_id.mul hP0c).sub hP1c).continuousOn continuousOn_const
  have hd0 := LocallyIntegrable.ae_hasDerivAt_integral hFi.locallyIntegrable
  have hd1 := LocallyIntegrable.ae_hasDerivAt_integral hF1i.locallyIntegrable
  have h01 : ∀ᵐ t ∂nu, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [nu, ← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hP00 : ∀ᵐ r ∂nu, P0 r = 0 := by
    filter_upwards [ae_restrict_of_ae hd0, ae_restrict_of_ae hd1, h01] with t h2 h3 ht
    have h4 := ((hasDerivAt_id t).mul (h2 1)).sub (h3 1)
    have h5 : (fun r => r * P0 r - P1 r) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using hg0 x ⟨hx.1.le, hx.2.le⟩
    have h6 : HasDerivAt (fun r => r * P0 r - P1 r) (1 * P0 t + t * F' t - F1 t) t := h4
    have h7 := (h6.congr_of_eventuallyEq h5.symm).unique (hasDerivAt_const t (0 : ℝ))
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    simp only [hF1, hF', Set.indicator_of_mem ht'] at h7
    linarith
  have hP000 : ∀ r ∈ Set.Icc (0 : ℝ) 1, P0 r = 0 :=
    Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hP00 hP0c.continuousOn continuousOn_const
  have h8 := inj0 hFi fun r hr => by
    rw [intervalIntegral.integral_symm]
    have := hP000 r hr
    simp only [hP0] at this
    rw [this, neg_zero]
  filter_upwards [h8, nu_mem] with t h1 h2
  rwa [Set.indicator_of_mem h2] at h1

theorem opK_cos {w : ℝ} (hw : 1 ≤ w) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |opK (fun t => Real.cos (w * t)) r| ≤ 3 / w := by
  have hw0 : 0 < w := by linarith
  rw [opK_eq _ hr]
  have hd : ∀ t, HasDerivAt (fun t => (t - r) * Real.sin (w * t) / w + Real.cos (w * t) / w ^ 2)
      ((t - r) * Real.cos (w * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => w * t) w t := by simpa using (hasDerivAt_id t).const_mul w
    have h2 := (((hasDerivAt_id t).sub_const r).mul h1.sin).div_const w
    have h3 := h1.cos.div_const (w ^ 2)
    refine (h2.add h3).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t => (t - r) * Real.cos (w * t)).intervalIntegrable _ _)]
  have hw2 : 1 / w ^ 2 ≤ 1 / w := by
    apply one_div_le_one_div_of_le hw0; nlinarith
  have a1 : |(1 - r) * Real.sin (w * 1) / w| ≤ 1 / w := by
    rw [abs_div, abs_of_pos hw0, abs_mul, abs_of_nonneg (by linarith [hr.2])]
    refine div_le_div_of_nonneg_right ?_ hw0.le
    calc (1 - r) * |Real.sin (w * 1)| ≤ 1 * 1 :=
          mul_le_mul (by linarith [hr.1]) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have a2 : ∀ x, |Real.cos x / w ^ 2| ≤ 1 / w := by
    intro x
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)).trans hw2
  have e : (3 : ℝ) / w = 1 / w + 1 / w + 1 / w := by ring
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 (a2 (w * 1))
  have b3 := abs_le.1 (a2 (w * r))
  rw [e, sub_self, zero_mul, zero_div, zero_add, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

theorem ker_int {F : ℝ → ℝ} (hF : AEStronglyMeasurable F nu) {c : ℝ}
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |F t| ≤ c) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun t => ker t r * F t) nu := by
  refine Integrable.of_bound (C := c) ?_ ?_
  · exact (by unfold ker; fun_prop : Continuous fun t => ker t r).aestronglyMeasurable.mul hF
  · filter_upwards [nu_mem] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    calc |ker t r| * |F t| ≤ 1 * |F t| := mul_le_mul_of_nonneg_right (ker_abs ht.2 hr) (abs_nonneg _)
      _ ≤ c := by rw [one_mul]; exact hb t ht

theorem opK_cos2 {w : ℝ} (hw : 1 ≤ w) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |opK (fun t => Real.cos (w * t) ^ 2) r - opK (fun _ => 1 / 2) r| ≤ 3 / (4 * w) := by
  have h1 := opK_cos (w := 2 * w) (by linarith) hr
  have e : opK (fun t => Real.cos (w * t) ^ 2) r - opK (fun _ => 1 / 2) r =
      1 / 2 * opK (fun t => Real.cos (2 * w * t)) r := by
    simp only [opK]
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only
      rw [Real.cos_sq, ← mul_assoc]; ring
    · exact ker_int (c := 1) (by fun_prop : Continuous fun t => Real.cos (w * t) ^ 2).aestronglyMeasurable
        (fun t _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)) hr.1
    · exact ker_int (c := 1) aestronglyMeasurable_const (fun t _ => by norm_num) hr.1
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |opK (fun t => Real.cos (2 * w * t)) r| ≤ 1 / 2 * (3 / (2 * w)) := by linarith
    _ = 3 / (4 * w) := by field_simp; ring

noncomputable def kap : ℝ := opS (opK fun _ => 1 / 2) 1

theorem kap_ne : kap ≠ 0 := by
  intro h
  have hm := opK_meas (F := fun _ : ℝ => (1 / 2 : ℝ)) measurable_const
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) 1, |opK (fun _ => (1 / 2 : ℝ)) r| ≤ 1 / 2 := fun r hr =>
    opK_bd (by norm_num) (fun _ => by norm_num) hr.1
  have hn : ∀ r, 0 ≤ opK (fun _ => (1 / 2 : ℝ)) r := fun r =>
    integral_nonneg fun t => mul_nonneg (ker_nonneg _ _) (by norm_num)
  have hi : Integrable (fun r => ker 1 r * opK (fun _ => (1 / 2 : ℝ)) r) nu := by
    refine Integrable.of_bound (C := 1 / 2) ?_ ?_
    · exact (by unfold ker; fun_prop : Continuous fun r => ker 1 r).aestronglyMeasurable.mul
        hm.aestronglyMeasurable
    · filter_upwards [nu_mem] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      calc |ker 1 r| * |opK (fun _ => (1 / 2 : ℝ)) r| ≤ 1 * (1 / 2) :=
            mul_le_mul (ker_abs le_rfl hr.1) (hb r hr) (abs_nonneg _) zero_le_one
        _ = 1 / 2 := by ring
  have h1 := (integral_eq_zero_iff_of_nonneg
    (fun r => mul_nonneg (ker_nonneg _ _) (hn r)) hi).1 h
  have h01 : ∀ᵐ t ∂nu, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [nu, ← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have h2 : ∀ᵐ r ∂nu, opK (fun _ => (1 / 2 : ℝ)) r = 0 := by
    filter_upwards [h1, h01] with r h3 h4
    have h5 : ker 1 r ≠ 0 := by
      rw [ker, max_eq_left (by linarith [h4.2])]; linarith [h4.2]
    exact (mul_eq_zero.1 h3).resolve_left h5
  have h3 := inj (F := fun _ => (1 / 2 : ℝ)) measurable_const (c := 1) (fun _ _ => by norm_num) h2
  obtain ⟨t, ht⟩ := h3.exists
  norm_num at ht

end MFGX

namespace MFGX

open WeakMFG.Existence Peng1990.SMP MFGLib

section Gen

variable {Γ : Type} {m : MeasurableSpace Γ} {Φ : Γ → ℝ → ℝ}

theorem gen_prog (hm : ∀ s, StronglyMeasurable (fun x => Φ x s)) (hc : ∀ x, Continuous (Φ x)) :
    StronglyMeasurable (fun p : Γ × ℝ => Φ p.1 p.2) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun s x => Φ x s)
    hc hm).comp_measurable measurable_swap

theorem gen_int (hm : ∀ s, StronglyMeasurable (fun x => Φ x s)) (hc : ∀ x, Continuous (Φ x))
    (i : ℝ≥0) : StronglyMeasurable (fun p : Set.Iic i × Γ =>
      ∫ s, (if s ≤ ((p.1 : ℝ≥0) : ℝ) then Φ p.2 s else 0) ∂nu) := by
  have h1 : MeasurableSet {q : (Set.Iic i × Γ) × ℝ | q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ)} :=
    measurableSet_le measurable_snd
      (measurable_subtype_coe.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  have h2 : StronglyMeasurable (fun q : (Set.Iic i × Γ) × ℝ => Φ q.1.2 q.2) :=
    (gen_prog hm hc).comp_measurable
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h : StronglyMeasurable (fun q : (Set.Iic i × Γ) × ℝ =>
      if q.2 ≤ ((q.1.1 : ℝ≥0) : ℝ) then Φ q.1.2 q.2 else 0) :=
    StronglyMeasurable.ite h1 h2 stronglyMeasurable_const
  exact h.integral_prod_right' (ν := nu)

end Gen

abbrev E3 : Type := (Fin 2 → ℝ) × ℝ

def A3 : Set E3 := Metric.closedBall 0 1

abbrev P2 : Type := WeakMFG.Existence.Path 2 1

theorem A3_mem {a : E3} (ha : a ∈ A3) : |a.1 0| ≤ 1 ∧ |a.1 1| ≤ 1 ∧ |a.2| ≤ 1 := by
  have h : ‖a‖ ≤ 1 := by simpa [A3] using ha
  have h1 := (norm_fst_le a).trans h
  exact ⟨(norm_le_pi_norm a.1 0).trans h1, (norm_le_pi_norm a.1 1).trans h1,
    (norm_snd_le a).trans h⟩

theorem mem_A3 {u : Fin 2 → ℝ} {y : ℝ} (h1 : ∀ j, |u j| ≤ 1) (h2 : |y| ≤ 1) : ((u, y) : E3) ∈ A3 := by
  have : ‖((u, y) : E3)‖ ≤ 1 :=
    max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => h1 j) h2
  simpa [A3] using this

noncomputable def px (x : P2) (s : ℝ) : Fin 2 → ℝ := x (clampT 1 s.toNNReal)

theorem clamp_cont : Continuous (fun s : ℝ => clampT 1 s.toNNReal) := by
  unfold clampT
  exact Continuous.subtype_mk (by fun_prop) _

theorem px_cont (x : P2) : Continuous (px x) := x.continuous.comp clamp_cont

theorem px_contx (s : ℝ) : Continuous (fun x : P2 => px x s) :=
  continuous_eval_const (F := P2) (clampT 1 s.toNNReal)

theorem px_j (x : P2) (s : ℝ) (j : Fin 2) : |px x s j| ≤ ‖px x s‖ := norm_le_pi_norm (px x s) j

noncomputable def psi3 (x : P2) : ℝ := 1 + ∫ s, ‖px x s‖ ∂nu

theorem px_int (x : P2) : Integrable (fun s => ‖px x s‖) nu :=
  ((px_cont x).norm.continuousOn.integrableOn_compact isCompact_Icc)

theorem psi3_ge (x : P2) : 1 ≤ psi3 x :=
  le_add_of_nonneg_right (integral_nonneg fun _ => norm_nonneg _)

theorem psi3_meas : Measurable psi3 := by
  have h := gen_prog (Γ := P2) (Φ := fun x s => ‖px x s‖)
    (fun s => (px_contx s).norm.stronglyMeasurable) (fun x => (px_cont x).norm)
  exact (h.integral_prod_right' (ν := nu)).measurable.const_add 1

noncomputable def I3 (j : Fin 2) (t : ℝ≥0) (x : P2) : ℝ :=
  ∫ s, (if s ≤ (t : ℝ) then px x s j else 0) ∂nu

theorem I3_bd (j : Fin 2) (t : ℝ≥0) (x : P2) : |I3 j t x| ≤ psi3 x := by
  have h := norm_integral_le_of_norm_le (μ := nu) (f := fun s => if s ≤ (t : ℝ) then px x s j else 0)
    (px_int x) (ae_of_all _ fun s => by
      split_ifs
      · exact px_j x s j
      · rw [norm_zero]; exact norm_nonneg _)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem I3_prog (j : Fin 2) : IsStronglyProgressive (pathFilt 2 1) (I3 j) := by
  intro i
  have hm : ∀ s : ℝ, StronglyMeasurable[pathFilt 2 1 i] (fun x : P2 => px x (min s i) j) := by
    intro s
    have h1 : StronglyMeasurable[pathFilt 2 1 (min s (i : ℝ)).toNNReal]
        (fun x : P2 => px x (min s i)) :=
      Filtration.stronglyAdapted_natural (u := fun t (x : WeakMFG.Existence.Path 2 1) => x (clampT 1 t))
        (fun t => (continuous_eval_const (clampT 1 t)).measurable.stronglyMeasurable) _
    have h2 : (min s (i : ℝ)).toNNReal ≤ i := by
      rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _
    exact (continuous_apply j).comp_stronglyMeasurable (h1.mono ((pathFilt 2 1).mono h2))
  have hc : ∀ x : P2, Continuous (fun s : ℝ => px x (min s i) j) := fun x =>
    (continuous_apply j).comp ((px_cont x).comp (continuous_id.min continuous_const))
  have h := @gen_int P2 (pathFilt 2 1 i) (fun x s => px x (min s i) j) hm hc i
  refine (congrArg (fun F => @StronglyMeasurable _ _ _ (Subtype.instMeasurableSpace.prod (pathFilt 2 1 i)) F) ?_).mp h
  funext p
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  split_ifs with hs
  · rw [min_eq_left (hs.trans (by exact_mod_cast p.1.2))]
  · rfl

theorem I3_meas (j : Fin 2) (t : ℝ≥0) : Measurable (I3 j t) :=
  (((I3_prog j).stronglyAdapted t).mono ((pathFilt 2 1).le t)).measurable

noncomputable def mq (q : PA A3) : ℝ := ∫ a, (a : E3).2 ∂q.meas

theorem mq_bd (q : PA A3) : |mq q| ≤ 1 := by
  haveI : IsProbabilityMeasure q.meas := (show ProbabilityMeasure A3 from q).2
  have h := norm_integral_le_of_norm_le_const (μ := q.meas) (f := fun a : A3 => (a : E3).2) (C := 1)
    (ae_of_all _ fun a => (A3_mem a.2).2.2)
  simpa [mq, Real.norm_eq_abs] using h

theorem mq_cont : Continuous mq := by
  have h : @Continuous (ProbabilityMeasure A3) ℝ _ _
      (fun q => ∫ a, (a : E3).2 ∂(q : Measure A3)) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (tendsto_id (α := ProbabilityMeasure A3) (x := 𝓝 q))
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun a : A3 => (a : E3).2)
        (continuous_snd.comp continuous_subtype_val) 1 (fun a => (A3_mem a.2).2.2))
  exact h

noncomputable def EI (j : Fin 2) (t : ℝ≥0) (μ : Ppsi psi3) : ℝ := ∫ x, I3 j t x ∂μ.toMeasure

theorem psi_int (μ : Ppsi psi3) : Integrable psi3 μ.toMeasure := by
  refine ⟨psi3_meas.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) μ.lintegral_psi_lt_top
  rw [Real.enorm_eq_ofReal (zero_le_one.trans (psi3_ge x))]

theorem EI_bd (j : Fin 2) (t : ℝ≥0) (μ : Ppsi psi3) : |EI j t μ| ≤ ∫ x, psi3 x ∂μ.toMeasure :=
  norm_integral_le_of_norm_le (f := fun x => I3 j t x) (psi_int μ)
    (ae_of_all _ fun x => I3_bd j t x)

theorem EI_meas (j : Fin 2) (μ : Ppsi psi3) :
    AEStronglyMeasurable (fun t : ℝ => EI j t.toNNReal μ) nu := by
  haveI := μ.isProb
  have h := (prog_ext (I3_prog j) 1)
  have h2 : StronglyMeasurable (fun t : ℝ => ∫ x, I3 j (min t.toNNReal 1) x ∂μ.toMeasure) :=
    h.integral_prod_left' (μ := μ.toMeasure)
  refine ⟨_, h2, ?_⟩
  filter_upwards [nu_mem] with t ht
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 (by simpa using ht.2))]
  rfl

noncomputable def lam (μ : Ppsi psi3) : ℝ :=
  min 1 (|EI 1 1 μ - kap| + ∫ t, |EI 0 t.toNNReal μ| ∂nu)

theorem lam_nonneg (μ : Ppsi psi3) : 0 ≤ lam μ :=
  le_min zero_le_one (add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

theorem lam_le (μ : Ppsi psi3) : lam μ ≤ 1 := min_le_left _ _

theorem tau_lim {μn : ℕ → Ppsi psi3} {μ : Ppsi psi3} (h : Tendsto μn atTop (𝓝 μ)) {F : P2 → ℝ}
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ psi3 x) :
    Tendsto (fun n => ∫ x, F x ∂(μn n).toMeasure) atTop (𝓝 (∫ x, F x ∂μ.toMeasure)) := by
  have h1 : Continuous (fun (μ : Ppsi psi3) (f : Bpsi psi3) => ∫ x, f.1 x ∂μ.toMeasure) :=
    continuous_induced_dom
  have h2 := (continuous_pi_iff.1 h1 ⟨F, hF, 1, fun x => by rw [one_mul]; exact hb x⟩)
  exact (h2.tendsto μ).comp h

theorem lam_lim {μn : ℕ → Ppsi psi3} {μ : Ppsi psi3} (h : Tendsto μn atTop (𝓝 μ)) :
    Tendsto (fun n => lam (μn n)) atTop (𝓝 (lam μ)) := by
  have h1 : ∀ j t, Tendsto (fun n => EI j t (μn n)) atTop (𝓝 (EI j t μ)) := fun j t =>
    tau_lim h (I3_meas j t) (I3_bd j t)
  have h2 := tau_lim h psi3_meas (fun x => (abs_of_nonneg (zero_le_one.trans (psi3_ge x))).le)
  obtain ⟨C, hC⟩ := h2.bddAbove_range
  have h3 : Tendsto (fun n => ∫ t, |EI 0 t.toNNReal (μn n)| ∂nu) atTop
      (𝓝 (∫ t, |EI 0 t.toNNReal μ| ∂nu)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (EI_meas 0 (μn n)).norm) (integrable_const _) (fun n => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => (h1 0 t.toNNReal).abs)
    rw [Real.norm_eq_abs, abs_abs]
    exact (EI_bd 0 _ _).trans (hC ⟨n, rfl⟩)
  exact tendsto_const_nhds.min ((((h1 1 1).sub_const kap).abs).add h3)

noncomputable def f3 (t : ℝ≥0) (x : P2) (μ : Ppsi psi3) (q : PA A3) (a : E3) : ℝ :=
  -(1 / 2) * (a.1 0 ^ 2 + a.1 1 ^ 2) - lam μ * |a.2 - Real.cos (10 / lam μ * t)| +
    mq q * I3 0 t x + mq q ^ 2 * I3 1 t x

def b3 (t : ℝ≥0) (x : P2) (μ : Ppsi psi3) (a : E3) : Fin 2 → ℝ := a.1

def s3 (t : ℝ≥0) (x : P2) : Matrix (Fin 2) (Fin 2) ℝ := 1

def g3 (x : P2) (μ : Ppsi psi3) : ℝ := 0

theorem hS1 : S1 A3 psi3 s3 b3 :=
  ⟨isCompact_closedBall _ _, convex_closedBall _ _, isStronglyProgressive_const _ _,
    fun μ a => isStronglyProgressive_const _ _, fun t x μ => continuous_fst.continuousOn⟩

theorem prog_det {Γ β : Type} {m : MeasurableSpace Γ} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β] (𝓕 : Filtration ℝ≥0 m) {F : ℝ → β} (hF : Measurable F) :
    IsStronglyProgressive 𝓕 (fun (t : ℝ≥0) (_ : Γ) => F t) := by
  intro i
  have h : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
      (fun p : Set.Iic i × Γ => F ((p.1 : ℝ≥0) : ℝ)) :=
    hF.comp (measurable_subtype_coe.comp (measurable_subtype_coe.comp
      (@measurable_fst _ _ Subtype.instMeasurableSpace (𝓕 i))))
  exact h.stronglyMeasurable

theorem hS3 : S3 A3 psi3 f3 g3 := by
  refine ⟨fun μ q a => ?_, fun t x μ q => ?_, fun μ => measurable_const⟩
  · intro i
    have h1 := prog_det (pathFilt 2 1) (F := fun t : ℝ => -(1 / 2) * (a.1 0 ^ 2 + a.1 1 ^ 2) -
      lam μ * |a.2 - Real.cos (10 / lam μ * t)|) (by fun_prop) i
    exact (h1.add ((I3_prog 0 i).const_mul (mq q))).add ((I3_prog 1 i).const_mul (mq q ^ 2))
  · exact (by unfold f3; fun_prop : Continuous (f3 t x μ q)).continuousOn

theorem f3_bd {t : ℝ≥0} {x : P2} {μ : Ppsi psi3} {q : PA A3} {a : E3} (ha : a ∈ A3) :
    |f3 t x μ q a| ≤ 5 * psi3 x := by
  obtain ⟨h1, h2, h3⟩ := A3_mem ha
  have h4 := Real.abs_cos_le_one (10 / lam μ * t)
  have a1 : |-(1 / 2) * (a.1 0 ^ 2 + a.1 1 ^ 2)| ≤ 1 := by
    have b1 : a.1 0 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    have b2 : a.1 1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a.1 0), sq_nonneg (a.1 1)]
  have a2 : |lam μ * abs (a.2 - Real.cos (10 / lam μ * t))| ≤ 2 := by
    rw [abs_mul, abs_abs, abs_of_nonneg (lam_nonneg μ)]
    calc lam μ * |a.2 - Real.cos (10 / lam μ * t)| ≤ 1 * (1 + 1) :=
          mul_le_mul (lam_le μ) ((abs_sub _ _).trans (add_le_add h3 h4)) (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  have hp := psi3_ge x
  have a3 : |mq q * I3 0 t x| ≤ psi3 x := by
    rw [abs_mul]
    calc _ ≤ 1 * psi3 x := mul_le_mul (mq_bd q) (I3_bd 0 t x) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have a4 : |mq q ^ 2 * I3 1 t x| ≤ psi3 x := by
    rw [abs_mul, abs_pow]
    calc _ ≤ 1 * psi3 x := mul_le_mul (pow_le_one₀ (abs_nonneg _) (mq_bd q)) (I3_bd 1 t x)
          (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  unfold f3
  rw [abs_le] at a1 a2 a3 a4 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem hS4 : S4 A3 psi3 f3 g3 := by
  refine ⟨5, by norm_num, fun _ => 0, fun _ => le_rfl, monotone_const, fun t x μ q a ha => ?_⟩
  rw [g3, abs_zero, zero_add, add_zero]
  exact f3_bd ha

theorem hS5 : S5 A3 psi3 f3 :=
  ⟨fun t x μ a => -(1 / 2) * (a.1 0 ^ 2 + a.1 1 ^ 2) - lam μ * |a.2 - Real.cos (10 / lam μ * t)|,
    fun t x μ q => mq q * I3 0 t x + mq q ^ 2 * I3 1 t x, fun t x μ q a => by unfold f3; ring⟩

theorem osc_lim {ln yn : ℕ → ℝ} {l y : ℝ} (hl : Tendsto ln atTop (𝓝 l)) (hy : Tendsto yn atTop (𝓝 y))
    (t : ℝ) : Tendsto (fun n => ln n * |yn n - Real.cos (10 / ln n * t)|) atTop
      (𝓝 (l * |y - Real.cos (10 / l * t)|)) := by
  by_cases h0 : l = 0
  · subst h0
    rw [zero_mul]
    have h1 : Tendsto (fun n => |ln n| * (|yn n| + 1)) atTop (𝓝 0) := by
      simpa using hl.abs.mul (hy.abs.add_const 1)
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add le_rfl (Real.abs_cos_le_one _))) (abs_nonneg _)
  · have h1 : Tendsto (fun n => 10 / ln n * t) atTop (𝓝 (10 / l * t)) :=
      (tendsto_const_nhds.div hl h0).mul_const t
    exact hl.mul ((hy.sub ((Real.continuous_cos.tendsto _).comp h1)).abs)

theorem hE3 {Ω : Type} [MeasurableSpace Ω] (B : Base 2 1 Ω) (Xp : Ω → WeakMFG.Existence.Path 2 1) :
    CondE B A3 psi3 b3 f3 g3 Xp := by
  intro t x
  refine ⟨fun μn μ an a _ _ _ _ _ ha => (continuous_fst.tendsto a).comp ha,
    fun μn μ qn q an a _ _ _ _ hμ hq ha => ?_, fun _ _ _ _ _ => tendsto_const_nhds⟩
  have h1 : Tendsto (fun n => -(1 / 2 : ℝ) * ((an n).1 0 ^ 2 + (an n).1 1 ^ 2)) atTop
      (𝓝 (-(1 / 2) * (a.1 0 ^ 2 + a.1 1 ^ 2))) :=
    ((by fun_prop : Continuous fun a : E3 => -(1 / 2 : ℝ) * (a.1 0 ^ 2 + a.1 1 ^ 2)).tendsto a).comp ha
  have h2 := osc_lim (lam_lim hμ) ((continuous_snd.tendsto a).comp ha) t
  have h3 := (mq_cont.tendsto q).comp hq
  exact ((h1.sub h2).add (h3.mul_const _)).add ((h3.pow 2).mul_const _)

theorem ham3 (t : ℝ≥0) (x : P2) (μ : Ppsi psi3) (q : PA A3) (z : Fin 2 → ℝ) (a : E3) :
    ham s3 b3 f3 t x μ q z a = f3 t x μ q a + (z 0 * a.1 0 + z 1 * a.1 1) := by
  unfold ham s3 b3
  rw [inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]

theorem hC3 : CondC (A := A3) s3 b3 f3 := by
  intro t x _ μ q z
  intro a ha a' ha' r r' hr hr' hrr
  have hmem : r • a + r' • a' ∈ A3 := convex_closedBall _ _ ha.1 ha'.1 hr hr' hrr
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨_, hmem, rfl⟩
    have hc : ContinuousOn (ham s3 b3 f3 t x μ q z) A3 := by
      have : Continuous (ham s3 b3 f3 t x μ q z) := by
        rw [show ham s3 b3 f3 t x μ q z = fun a => f3 t x μ q a + (z 0 * a.1 0 + z 1 * a.1 1) from
          funext fun a => ham3 t x μ q z a]
        unfold f3; fun_prop
      exact this.continuousOn
    exact (IsCompact.image_of_continuousOn (isCompact_closedBall _ _) hc).bddAbove
  · have h1 : ham s3 b3 f3 t x μ q z a = Ham (A := A3) s3 b3 f3 t x μ q z := ha.2
    have h2 : ham s3 b3 f3 t x μ q z a' = Ham (A := A3) s3 b3 f3 t x μ q z := ha'.2
    generalize Ham (A := A3) s3 b3 f3 t x μ q z = H at h1 h2 ⊢
    rw [ham3] at h1 h2 ⊢
    have e1 : (r • a + r' • a').1 0 = r * a.1 0 + r' * a'.1 0 := rfl
    have e2 : (r • a + r' • a').1 1 = r * a.1 1 + r' * a'.1 1 := rfl
    have e3 : (r • a + r' • a').2 = r * a.2 + r' * a'.2 := rfl
    unfold f3 at h1 h2 ⊢
    rw [e1, e2, e3]
    have hr2 : r' = 1 - r := by linarith
    set k := Real.cos (10 / lam μ * t)
    have c1 : lam μ * |r * a.2 + r' * a'.2 - k| ≤
        r * (lam μ * |a.2 - k|) + r' * (lam μ * |a'.2 - k|) := by
      have : |r * a.2 + r' * a'.2 - k| ≤ r * |a.2 - k| + r' * |a'.2 - k| := by
        have e : r * a.2 + r' * a'.2 - k = r * (a.2 - k) + r' * (a'.2 - k) := by rw [hr2]; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hr']
      calc _ ≤ lam μ * (r * |a.2 - k| + r' * |a'.2 - k|) :=
            mul_le_mul_of_nonneg_left this (lam_nonneg μ)
        _ = _ := by ring
    have c2 : ∀ p p' : ℝ, (r * p + r' * p') ^ 2 ≤ r * p ^ 2 + r' * p' ^ 2 := by
      intro p p'
      have : r * p ^ 2 + r' * p' ^ 2 - (r * p + r' * p') ^ 2 = r * r' * (p - p') ^ 2 := by
        rw [hr2]; ring
      nlinarith [mul_nonneg (mul_nonneg hr hr') (sq_nonneg (p - p'))]
    have c3 := c2 (a.1 0) (a'.1 0)
    have c4 := c2 (a.1 1) (a'.1 1)
    set M0 := mq q * I3 0 t x
    set M1 := mq q ^ 2 * I3 1 t x
    have d1 := congrArg (fun y => r * y) h1
    have d2 := congrArg (fun y => r' * y) h2
    beta_reduce at d1 d2
    have hH : H = r * H + r' * H := by rw [← add_mul, hrr, one_mul]
    have hM0 : M0 = r * M0 + r' * M0 := by rw [← add_mul, hrr, one_mul]
    have hM1 : M1 = r * M1 + r' * M1 := by rw [← add_mul, hrr, one_mul]
    linarith

end MFGX

namespace MFGX

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB MFGD MFGG

section Meas

theorem meas_of_dist {Ω Y : Type} [MeasurableSpace Ω] [PseudoMetricSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {F : Ω → Y}
    (h : ∀ (g : Y) (r : ℝ), MeasurableSet {ω | dist (F ω) g ≤ r}) : Measurable F := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · haveI : IsEmpty Ω := ⟨fun ω => hY.false (F ω)⟩
    exact measurable_of_empty F
  refine measurable_of_isOpen fun U hU => ?_
  have e : F ⁻¹' U = ⋃ (n : ℕ) (k : ℕ) (_ : Metric.closedBall (TopologicalSpace.denseSeq Y n)
      (1 / ((k : ℝ) + 1)) ⊆ U),
      {ω | dist (F ω) (TopologicalSpace.denseSeq Y n) ≤ 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · intro hω
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU _ hω
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Y).exists_dist_lt (F ω) hk0
      refine ⟨n, k, fun y hy => hb ?_, hn.le⟩
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      calc dist y (F ω) ≤ dist y (TopologicalSpace.denseSeq Y n) +
            dist (TopologicalSpace.denseSeq Y n) (F ω) := dist_triangle _ _ _
        _ < ε := by rw [dist_comm _ (F ω)]; linarith
    · rintro ⟨n, k, h1, h2⟩
      exact h1 h2
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    h _ _

theorem meas_path {Ω : Type} [MeasurableSpace Ω] {F : Ω → WeakMFG.Existence.Path 2 1}
    (h : ∀ s, Measurable (fun ω => F ω s)) : Measurable F := by
  haveI : Nonempty (Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) := ⟨⟨0, by simp⟩⟩
  refine meas_of_dist fun g r => ?_
  by_cases hr : 0 ≤ r
  · have e : {ω | dist (F ω) g ≤ r} = ⋂ n : ℕ,
        {ω | dist (F ω (TopologicalSpace.denseSeq _ n)) (g (TopologicalSpace.denseSeq _ n)) ≤ r} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [ContinuousMap.dist_le hr]
      refine ⟨fun h1 n => h1 _, fun h1 x => ?_⟩
      have hcl : IsClosed {x | dist (F ω x) (g x) ≤ r} :=
        isClosed_le ((F ω).continuous.dist g.continuous) continuous_const
      exact (TopologicalSpace.denseRange_denseSeq _).induction_on x hcl h1
    rw [e]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le ((h _).dist measurable_const) measurable_const
  · have e : {ω | dist (F ω) g ≤ r} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.1 hr) dist_nonneg
    rw [e]; exact MeasurableSet.empty

end Meas

section Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (B : Base 2 1 Ω)

noncomputable def cs (c : ℝ) (s : ℝ≥0) (hs : s ≤ 1) : SimpleIntegrand B.filt B.P 1 where
  r := 2
  t := ![0, s, 1]
  mono := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    fin_cases i
    · exact zero_le
    · exact hs
  start := rfl
  finish := rfl
  ξ := ![fun _ => c, fun _ => 0]
  meas := by
    intro i
    fin_cases i
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
  sq := by
    haveI := B.isProb
    intro i
    fin_cases i
    · show ∫⁻ ω, ‖c‖ₑ ^ 2 ∂B.P < ⊤
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.pow_lt_top enorm_lt_top
    · show ∫⁻ ω, ‖(0 : ℝ)‖ₑ ^ 2 ∂B.P < ⊤
      simp

theorem cs_eval (c : ℝ) (s : ℝ≥0) (hs : s ≤ 1) (u : ℝ≥0) (ω : Ω) :
    (cs B c s hs).eval u ω = if 0 < u ∧ u ≤ s then c else 0 := by
  show ∑ i : Fin 2, (if (![0, s, 1] : Fin 3 → ℝ≥0) i.castSucc < u ∧
    u ≤ (![0, s, 1] : Fin 3 → ℝ≥0) i.succ then
    (![fun _ => c, fun _ => 0] : Fin 2 → Ω → ℝ) i ω else 0) = _
  rw [Fin.sum_univ_two]
  simp

theorem cs_int (c : ℝ) (s : ℝ≥0) (hs : s ≤ 1) (W : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) :
    (cs B c s hs).integral W u ω = c * (W (min s u) ω - W (min 0 u) ω) := by
  show ∑ i : Fin 2, (![fun _ => c, fun _ => 0] : Fin 2 → Ω → ℝ) i ω *
    (W (min ((![0, s, 1] : Fin 3 → ℝ≥0) i.succ) u) ω -
      W (min ((![0, s, 1] : Fin 3 → ℝ≥0) i.castSucc) u) ω) = _
  rw [Fin.sum_univ_two]
  simp

theorem stop_ito (j : Fin 2) (s : ℝ≥0) (hs : s ≤ 1) :
    IsItoIntegral B.filt B.P 1 (fun u ω => B.W u ω j) (fun u _ => if 0 < u ∧ u ≤ s then 1 else 0)
      (fun u ω => B.W (min s u) ω j - B.W (min 0 u) ω j) := by
  have h := simple_isIto B (cs B 1 s hs) j
  have e1 : (cs B 1 s hs).eval = fun u _ => if 0 < u ∧ u ≤ s then 1 else 0 := by
    funext u ω; exact cs_eval B 1 s hs u ω
  have e2 : (cs B 1 s hs).integral (fun u ω => B.W u ω j) =
      fun u ω => B.W (min s u) ω j - B.W (min 0 u) ω j := by
    funext u ω; rw [cs_int, one_mul]
  rwa [e1, e2] at h

theorem const_ito (j : Fin 2) (c : ℝ) :
    IsItoIntegral B.filt B.P 1 (fun u ω => B.W u ω j) (fun _ _ => c)
      (fun u ω => c * (B.W (min 1 u) ω j - B.W (min 0 u) ω j)) := by
  haveI := B.isProb
  have h := simple_isIto B (cs B c 1 le_rfl) j
  have e2 : (cs B c 1 le_rfl).integral (fun u ω => B.W u ω j) =
      fun u ω => c * (B.W (min 1 u) ω j - B.W (min 0 u) ω j) := by
    funext u ω; rw [cs_int]
  refine ⟨bdd_L2F (isStronglyProgressive_const _ _) (c := |c|) (ae_of_all _ fun _ _ _ => le_rfl),
    e2 ▸ h.2.1, fun _ => cs B c 1 le_rfl, ?_, fun t ht => ?_⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    have : ∀ ω, ∫⁻ s in Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ),
        ‖(cs B c 1 le_rfl).eval s.toNNReal ω - c‖ₑ ^ 2 = 0 := by
      intro ω
      rw [← setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := ((1 : ℝ≥0) : ℝ)))]
      rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc fun s hs => ?_]
      · simp
      · simp only
        rw [cs_eval, if_pos ⟨Real.toNNReal_pos.2 hs.1, Real.toNNReal_le_iff_le_coe.2 hs.2⟩]
        simp
    simp_rw [this]; simp
  · refine tendsto_const_nhds.congr fun n => ?_
    have e3 : ∀ ω, (cs B c 1 le_rfl).integral (fun u ω => B.W u ω j) t ω =
        c * (B.W (min 1 t) ω j - B.W (min 0 t) ω j) := fun ω => cs_int B c 1 le_rfl _ t ω
    symm
    show ∫⁻ ω, ‖(cs B c 1 le_rfl).integral (fun u ω => B.W u ω j) t ω -
      c * (B.W (min 1 t) ω j - B.W (min 0 t) ω j)‖ₑ ^ 2 ∂B.P = 0
    simp_rw [e3]
    simp

end Ito

section State

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → Fin 2 → ℝ} (hW : IsStdBrownian P W) (hWc : ∀ ω, Continuous fun t => W t ω)

noncomputable def B3 : Base 2 1 Ω where
  P := P
  isProb := hP
  ξ := fun _ => 0
  meas_ξ := measurable_const
  W := W
  hW := hW
  indep := indepFun_const_left _ _

def Xp3 (ω : Ω) : WeakMFG.Existence.Path 2 1 := ⟨fun s => W s.1.toNNReal ω, (hWc ω).comp (by fun_prop)⟩

theorem Xp3_meas (hW : IsStdBrownian P W) : Measurable (Xp3 hWc) :=
  meas_path fun s => hW.meas _

theorem px_Xp (ω : Ω) (s : ℝ) : px (Xp3 hWc ω) s = W (min s.toNNReal 1) ω := by
  show W (min ((s.toNNReal : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ)).toNNReal ω = _
  congr 1
  rw [← NNReal.coe_min, Real.toNNReal_coe]

theorem g2_fin : ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) ≠ ⊤ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)] at h
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
  refine lintegral_congr fun x => ?_
  rw [show ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rfl

theorem enorm2 (v : Fin 2 → ℝ) : ‖v‖ₑ ^ 2 ≤ ‖v 0‖ₑ ^ 2 + ‖v 1‖ₑ ^ 2 := by
  have h : ‖v‖ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by
    have h1 : ‖v‖ ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      fin_cases j
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    calc ‖v‖ ^ 2 ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := Real.sq_sqrt (by positivity)
  rw [en_sq, en_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

include hW in
theorem W_mom (t : ℝ≥0) (ht : t ≤ 1) : ∫⁻ ω, ‖W t ω‖ₑ ^ 2 ∂P ≤
    2 * ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) := by
  have hj : ∀ j, ∫⁻ ω, ‖W t ω j‖ₑ ^ 2 ∂P ≤ ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) := by
    intro j
    have hm : Measurable (fun ω => W t ω j) := (measurable_pi_iff.1 (hW.meas t)) j
    have h := ((hW.brownian j).toIsPreBrownianReal.hasLaw_eval t).map_eq
    have h2 : ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(P.map (fun ω => W t ω j)) = ∫⁻ ω, ‖W t ω j‖ₑ ^ (2 * 1) ∂P :=
      lintegral_map (by fun_prop) hm
    calc ∫⁻ ω, ‖W t ω j‖ₑ ^ 2 ∂P = ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 t) := by
          rw [← h]; exact h2.symm
      _ = (t : ℝ≥0∞) ^ 1 * ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) := MFGW.gauss_mom t 1
      _ ≤ 1 * _ := mul_le_mul_left (by rw [pow_one]; exact_mod_cast ht) _
      _ = _ := one_mul _
  have hm : ∀ j, Measurable (fun ω => W t ω j) := fun j => (measurable_pi_iff.1 (hW.meas t)) j
  calc ∫⁻ ω, ‖W t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, (‖W t ω 0‖ₑ ^ 2 + ‖W t ω 1‖ₑ ^ 2) ∂P :=
        lintegral_mono fun ω => enorm2 _
    _ = ∫⁻ ω, ‖W t ω 0‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖W t ω 1‖ₑ ^ 2 ∂P :=
        lintegral_add_left ((hm 0).enorm.pow_const 2) _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hj 0) (hj 1)

include hWc in
theorem W_prog : IsStronglyProgressive (B3 hW).filt (fun t ω => W t ω) := by
  refine StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) hWc
  have h : Measurable[(B3 hW).filt t] (W t) := mpi fun j => meas_W_filt (B3 hW) le_rfl j
  exact h.stronglyMeasurable

theorem W_itoproc : IsItoProcess (B3 hW).filt P 1 W 0 0
    (fun j s ω i => s3 s (Xp3 hWc ω) i j) (fun t ω => W t ω - (B3 hW).ξ ω) := by
  have e : (fun (t : ℝ≥0) ω => W t ω - (B3 hW).ξ ω) = fun t ω => W t ω := by
    funext t ω; exact sub_zero _
  rw [e]
  refine ⟨W_prog hW hWc, ?_, fun i j u ω => (s3 0 0 i j) *
    (W (min 1 u) ω j - W (min 0 u) ω j), fun i j => const_ito (B3 hW) j _, fun t ht => ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun t ht => W_mom hW t ht) ?_
    exact ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 g2_fin)
  · have h0 : ∀ᵐ ω ∂P, ∀ j : Fin 2, W 0 ω j = 0 :=
      ae_all_iff.2 fun j => (hW.brownian j).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [h0] with ω hω
    refine ⟨?_, fun i => ?_⟩
    · simp only [Pi.zero_apply]; exact integrableOn_zero
    · have e0 : (∫ s in Set.Icc (0 : ℝ) t, (0 : ℝ≥0 → Ω → Fin 2 → ℝ) s.toNNReal ω) = 0 := by
        simp
      rw [e0, min_eq_right ht, min_eq_left zero_le]
      simp only [Pi.zero_apply, zero_add, Fin.sum_univ_two, hω, sub_zero, s3]
      revert i
      rw [Fin.forall_fin_two]
      constructor <;> simp

theorem hState : StateHyp (B3 hW) A3 psi3 s3 b3 W (Xp3 hWc) := by
  refine ⟨fun ω s => rfl, Xp3_meas hWc hW, W_itoproc hW hWc, ?_, ?_, ?_, 1, ?_⟩
  · intro X' X'p _ h' t ht
    obtain ⟨-, -, J, hJ, hx⟩ := W_itoproc hW hWc
    obtain ⟨-, -, J', hJ', hx'⟩ := h'
    have hu : ∀ᵐ ω ∂(B3 hW).P, ∀ i j, J' i j t ω = J i j t ω :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => ito_unique (B3 hW) (hJ' i j) (hJ i j) ht
    filter_upwards [hx t ht, hx' t ht, hu] with ω h1 h2 h3
    funext i
    have e1 := h1.2 i
    have e2 := h2.2 i
    simp only [h3] at e2
    have e3 := e2.trans e1.symm
    simp only [Pi.sub_apply] at e3
    linarith
  · have hjm : Measurable (fun p : Ω × ℝ => ‖px (Xp3 hWc p.1) p.2‖ₑ ^ 2) := by
      have h := gen_prog (Γ := Ω) (Φ := fun ω s => ‖px (Xp3 hWc ω) s‖) (fun s => by
        have : Measurable (fun ω => px (Xp3 hWc ω) s) :=
          (px_contx s).measurable.comp (Xp3_meas hWc hW)
        exact this.norm.stronglyMeasurable) (fun ω => (px_cont _).norm)
      have h2 := h.measurable.enorm.pow_const 2
      simpa only [enorm_norm] using h2
    set C := ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) with hC
    have hle : ∀ ω, ENNReal.ofReal (psi3 (Xp3 hWc ω)) ^ 2 ≤
        2 * 1 ^ 2 + 2 * ∫⁻ s, ‖px (Xp3 hWc ω) s‖ₑ ^ 2 ∂nu := by
      intro ω
      have h1 : ENNReal.ofReal (psi3 (Xp3 hWc ω)) ≤ 1 + ‖∫ s, ‖px (Xp3 hWc ω) s‖ ∂nu‖ₑ := by
        rw [psi3, ENNReal.ofReal_add zero_le_one (integral_nonneg fun _ => norm_nonneg _),
          ENNReal.ofReal_one, Real.enorm_eq_ofReal (integral_nonneg fun _ => norm_nonneg _)]
      have h2 := cs_enorm (S := Set.Icc (0 : ℝ) 1) (h := 1) (by simp)
        (fun s => ‖px (Xp3 hWc ω) s‖)
      simp only [enorm_norm, one_mul] at h2
      refine (pow_le_pow_left' h1 2).trans ((esq_add_le _ _).trans ?_)
      exact add_le_add le_rfl (mul_le_mul_right h2 _)
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    show ∫⁻ ω, (2 * 1 ^ 2 + 2 * ∫⁻ s, ‖px (Xp3 hWc ω) s‖ₑ ^ 2 ∂nu) ∂P < ⊤
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap hjm.aemeasurable]
    refine ENNReal.add_lt_top.2 ⟨by norm_num, ENNReal.mul_lt_top (by simp) ?_⟩
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 2 * C) fun s => ?_) ?_
    · simp only [px_Xp]
      exact W_mom hW _ (min_le_right _ _)
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 g2_fin)
  · exact ae_of_all _ fun ω t _ => by simp [s3]
  · refine ae_of_all _ fun ω t _ μ a ha => ?_
    rw [s3, inv_one, Matrix.one_mulVec, b3]
    have h : ‖a‖ ≤ 1 := by simpa [A3] using ha
    exact (norm_fst_le a).trans h

theorem hStand : Standing (B3 hW) A3 psi3 s3 b3 f3 g3 W (Xp3 hWc) :=
  ⟨⟨psi3_meas, psi3_ge⟩, hS1, hState hW hWc, hS3, hS4, hS5⟩

end State

end MFGX

namespace MFGX

open WeakMFG.Existence Peng1990.SMP MFGLib MFGB MFGD MFGG

section LLsec

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [hP : IsProbabilityMeasure P]

noncomputable def LL (D : Ω → ℝ) (F : Ω × ℝ → ℝ) : ℝ := ∫ p, D p.1 * F p ∂(P.prod nu)

noncomputable def bar (D : Ω → ℝ) (F : Ω × ℝ → ℝ) (s : ℝ) : ℝ := ∫ ω, D ω * F (ω, s) ∂P

variable {P} {D : Ω → ℝ}

theorem LL_int (hD : MemLp D 2 P) {F : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu)) :
    Integrable (fun p : Ω × ℝ => D p.1 * F p) (P.prod nu) :=
  (hD.comp_fst nu).integrable_mul hF

theorem LL_eq1 (hD : MemLp D 2 P) {F : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu)) :
    ∫ ω, D ω * ∫ s, F (ω, s) ∂nu ∂P = LL P D F := by
  rw [LL, integral_prod _ (LL_int hD hF)]
  exact integral_congr_ae (ae_of_all _ fun ω => (integral_const_mul _ _).symm)

theorem LL_eq2 (hD : MemLp D 2 P) {F : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu)) :
    ∫ s, bar P D F s ∂nu = LL P D F := by
  rw [LL, integral_prod_symm _ (LL_int hD hF)]
  rfl

theorem LL_int1 (hD : MemLp D 2 P) {F : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu)) :
    Integrable (fun ω => D ω * ∫ s, F (ω, s) ∂nu) P := by
  refine (LL_int hD hF).integral_prod_left.congr (ae_of_all _ fun ω => ?_)
  exact integral_const_mul (μ := nu) (D ω) (fun s => F (ω, s))

theorem LL_add (hD : MemLp D 2 P) {F G : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu))
    (hG : MemLp G 2 (P.prod nu)) : LL P D (fun p => F p + G p) = LL P D F + LL P D G := by
  rw [LL, LL, LL, ← integral_add (LL_int hD hF) (LL_int hD hG)]
  exact integral_congr_ae (ae_of_all _ fun p => mul_add _ _ _)

theorem LL_sub (hD : MemLp D 2 P) {F G : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu))
    (hG : MemLp G 2 (P.prod nu)) : LL P D (fun p => F p - G p) = LL P D F - LL P D G := by
  rw [LL, LL, LL, ← integral_sub (LL_int hD hF) (LL_int hD hG)]
  exact integral_congr_ae (ae_of_all _ fun p => mul_sub _ _ _)

theorem LL_det (h1 : ∫ ω, D ω ∂P = 1) (k : ℝ → ℝ) : LL P D (fun p => k p.2) = ∫ s, k s ∂nu := by
  rw [LL, integral_prod_mul (μ := P) (ν := nu) D k, h1, one_mul]

theorem LL_congr {F G : Ω × ℝ → ℝ} (h : ∀ᵐ p ∂(P.prod nu), F p = G p) : LL P D F = LL P D G :=
  integral_congr_ae (h.mono fun p hp => by simp only [hp])

theorem snd_mem : ∀ᵐ p ∂(P.prod nu), p.2 ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae nu_mem

theorem bdL {F : Ω × ℝ → ℝ} (hF : AEStronglyMeasurable F (P.prod nu)) {c : ℝ}
    (hb : ∀ p : Ω × ℝ, p.2 ∈ Set.Icc (0 : ℝ) 1 → |F p| ≤ c) : MemLp F 2 (P.prod nu) :=
  MemLp.of_bound hF c (snd_mem.mono fun p hp => hb p hp)

theorem bar_bd (hD : MemLp D 2 P) (h0 : ∀ ω, 0 ≤ D ω) (h1 : ∫ ω, D ω ∂P = 1) {F : Ω × ℝ → ℝ} {c : ℝ}
    {s : ℝ} (hb : ∀ ω, |F (ω, s)| ≤ c) : |bar P D F s| ≤ c := by
  have hi : Integrable (fun ω => D ω * c) P := (hD.integrable (by norm_num)).mul_const c
  have h := norm_integral_le_of_norm_le (f := fun ω => D ω * F (ω, s)) hi (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 ω)]
    exact mul_le_mul_of_nonneg_left (hb ω) (h0 ω))
  rw [integral_mul_const, h1, one_mul] at h
  exact h

theorem bar_aesm (hD : MemLp D 2 P) {F : Ω × ℝ → ℝ} (hF : MemLp F 2 (P.prod nu)) :
    AEStronglyMeasurable (bar P D F) nu := (LL_int hD hF).integral_prod_right.aestronglyMeasurable

theorem tri {G : ℝ → ℝ} (hG : AEStronglyMeasurable G nu) {c : ℝ}
    (hb : ∀ r ∈ Set.Icc (0 : ℝ) 1, |G r| ≤ c) {t : ℝ} (ht : t ≤ 1) :
    ∫ s, (if s ≤ t then ∫ r, (if r ≤ s then G r else 0) ∂nu else 0) ∂nu = opS G t := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t} :=
    (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hi : Integrable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t}.indicator
      (fun p => G p.2) p) (nu.prod nu) := by
    refine Integrable.indicator ?_ hset
    have h0 : Integrable G nu := Integrable.of_bound hG c (by
      filter_upwards [nu_mem] with r hr using hb r hr)
    exact h0.comp_snd nu
  have e1 : ∫ s, (if s ≤ t then ∫ r, (if r ≤ s then G r else 0) ∂nu else 0) ∂nu =
      ∫ s, ∫ r, {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t}.indicator (fun p => G p.2) (s, r) ∂nu ∂nu := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ≤ t
    · simp only [if_pos hs]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      simp [Set.indicator_apply, hs]
    · simp only [if_neg hs]
      simp [Set.indicator_apply, hs]
  rw [e1, integral_integral_swap (f := fun s r => {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t}.indicator
    (fun p => G p.2) (s, r)) hi, opS]
  refine integral_congr_ae ?_
  filter_upwards [nu_mem] with r hr
  have e2 : (fun s => {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ t}.indicator (fun p => G p.2) (s, r)) =
      (Set.Icc r t).indicator fun _ => G r := by
    funext s
    simp [Set.indicator_apply, Set.mem_Icc]
  rw [e2, integral_indicator measurableSet_Icc, nu, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.2 (Set.Icc_subset_Icc hr.1 ht), setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul, ker]

end LLsec

section Main

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → Fin 2 → ℝ} (hW : IsStdBrownian P W) (hWc : ∀ ω, Continuous fun t => W t ω)

theorem ct1 {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ((ct 1 s : ℝ≥0) : ℝ) = s := by
  rw [ct_eq (by simpa using hs.2), Real.coe_toNNReal _ hs.1]

theorem ct1' {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ct 1 s = s.toNNReal :=
  ct_eq (by simpa using hs.2)

theorem hgood3 : ∀ᵐ ω ∂(B3 hW).P, GoodW A3 s3 b3 (Xp3 hWc) 1 ω := by
  refine ae_of_all _ fun ω t _ μ a ha => ?_
  rw [s3, inv_one, Matrix.one_mulVec, b3]
  have h : ‖a‖ ≤ 1 := by simpa [A3] using ha
  exact (norm_fst_le a).trans h

theorem theta3 (Xp : Ω → P2) (μ : Ppsi psi3) (β : ℝ≥0 → Ω → E3) (s : ℝ≥0) (ω : Ω) :
    theta s3 b3 Xp μ β s ω = (β s ω).1 := by
  rw [theta, s3, inv_one, Matrix.one_mulVec, b3]

noncomputable def uu (β : ℝ≥0 → Ω → E3) (j : Fin 2) (p : Ω × ℝ) : ℝ := (β (ct 1 p.2) p.1).1 j

noncomputable def yy (β : ℝ≥0 → Ω → E3) (p : Ω × ℝ) : ℝ := (β (ct 1 p.2) p.1).2

variable {hW hWc} {μ : Ppsi psi3} {β : ℝ≥0 → Ω → E3} (hβ : IsAdmissible (B3 hW) A3 β) {D : Ω → ℝ}
  (hD : IsDensity (B3 hW) s3 b3 (Xp3 hWc) μ β D)

include hβ in
theorem uu_sm (j : Fin 2) : StronglyMeasurable (uu β j) :=
  (by fun_prop : Continuous fun a : E3 => a.1 j).comp_stronglyMeasurable (prog_ext hβ.1 1)

include hβ in
theorem yy_sm : StronglyMeasurable (yy β) :=
  continuous_snd.comp_stronglyMeasurable (prog_ext hβ.1 1)

include hβ in
theorem uu_bd (j : Fin 2) (p : Ω × ℝ) : |uu β j p| ≤ 1 := by
  have h := A3_mem (hβ.2 (ct 1 p.2) p.1)
  fin_cases j
  · exact h.1
  · exact h.2.1

include hβ in
theorem yy_bd (p : Ω × ℝ) : |yy β p| ≤ 1 := (A3_mem (hβ.2 (ct 1 p.2) p.1)).2.2

include hβ in
theorem uuL (j : Fin 2) : MemLp (uu β j) 2 (P.prod nu) :=
  bdL (uu_sm hβ j).aestronglyMeasurable fun p _ => uu_bd hβ j p

include hβ in
theorem yyL : MemLp (yy β) 2 (P.prod nu) :=
  bdL (yy_sm hβ).aestronglyMeasurable fun p _ => yy_bd hβ p

include hD in
theorem D_pos (ω : Ω) : 0 < D ω := by
  obtain ⟨J, -, h⟩ := hD
  rw [h]; exact Real.exp_pos _

include hβ hD in
theorem D_L2 : MemLp D 2 P :=
  (MFGO.dens_props zero_le_one (hgood3 hW hWc) μ hβ hD).1

include hβ hD in
theorem D_one : ∫ ω, D ω ∂P = 1 := by
  have h := (MFGO.dens_props zero_le_one (hgood3 hW hWc) μ hβ hD).2.1 (fun _ => 1)
    stronglyMeasurable_const
  have h' : ∫ ω, D ω * 1 ∂P = ∫ ω, (1 : ℝ) ∂P := h
  simpa using h'

theorem W_fin : (2 : ℝ≥0∞) * ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) < ⊤ :=
  ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 g2_fin)

theorem Wj_mom (hW : IsStdBrownian P W) (j : Fin 2) {s : ℝ≥0} (hs : s ≤ 1) :
    ∫⁻ ω, ‖W s ω j‖ₑ ^ 2 ∂P ≤ 2 * ∫⁻ x, ‖x‖ₑ ^ (2 * 1) ∂(gaussianReal 0 1) := by
  refine (lintegral_mono fun ω => pow_le_pow_left' ?_ 2).trans (W_mom hW s hs)
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (W s ω) j)

theorem WjL (hW : IsStdBrownian P W) (j : Fin 2) {s : ℝ≥0} (hs : s ≤ 1) :
    MemLp (fun ω => W s ω j) 2 P :=
  memLp_two_of_lsq ((measurable_pi_iff.1 (hW.meas s)) j).aestronglyMeasurable
    ((Wj_mom hW j hs).trans_lt W_fin)

theorem nu_pos : ∀ᵐ t ∂nu, t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [nu, ← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo

include hβ hD in
theorem stepA (j : Fin 2) {s : ℝ≥0} (hs : s ≤ 1) :
    ∫ ω, D ω * W s ω j ∂P = ∫ r, (if r ≤ (s : ℝ) then bar P D (uu β j) r else 0) ∂nu := by
  have hDL := D_L2 hβ hD
  have hg := ((MFGO.dens_props zero_le_one (hgood3 hW hWc) μ hβ hD).2.2 j _ _
    (stop_ito (B3 hW) j s hs)).2
  set F : Ω × ℝ → ℝ := fun p => if p.2 ≤ (s : ℝ) then uu β j p else 0 with hF
  have hFL : MemLp F 2 (P.prod nu) := by
    refine bdL (StronglyMeasurable.ite (measurableSet_le measurable_snd measurable_const)
      (uu_sm hβ j) stronglyMeasurable_const).aestronglyMeasurable (c := 1) fun p _ => ?_
    simp only [hF]
    split_ifs
    · exact uu_bd hβ j p
    · simp
  have h0 : ∀ᵐ ω ∂P, W 0 ω j = 0 := (hW.brownian j).toIsPreBrownianReal.eval_zero_ae_eq_zero
  have e1 : ∫ ω, D ω * (W s ω j - ∫ r, F (ω, r) ∂nu) ∂P = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hg
    filter_upwards [h0] with ω hω
    have e2 : ∫ r, F (ω, r) ∂nu = ∫ r in Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ),
        theta s3 b3 (Xp3 hWc) μ β r.toNNReal ω j *
          (if 0 < r.toNNReal ∧ r.toNNReal ≤ s then 1 else 0) := by
      show _ = ∫ r, _ ∂nu
      refine integral_congr_ae ?_
      filter_upwards [nu_pos] with r hr
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
      simp only [hF, uu, theta3, ct1' hr', Real.toNNReal_pos, hr.1, true_and,
        Real.toNNReal_le_iff_le_coe]
      split_ifs <;> simp
    show D ω * (W s ω j - ∫ r, F (ω, r) ∂nu) = D ω * ((W (min s 1) ω j - W (min 0 1) ω j) - _)
    rw [e2, min_eq_left hs, min_eq_left zero_le, hω, sub_zero]
  have i1 : Integrable (fun ω => D ω * W s ω j) P := hDL.integrable_mul (WjL hW j hs)
  have i2 := LL_int1 hDL hFL
  have e3 : ∫ ω, D ω * W s ω j ∂P = LL P D F := by
    rw [← LL_eq1 hDL hFL]
    have : ∫ ω, (D ω * W s ω j - D ω * ∫ r, F (ω, r) ∂nu) ∂P = 0 := by
      rw [← e1]; exact integral_congr_ae (ae_of_all _ fun ω => (mul_sub _ _ _).symm)
    rw [integral_sub i1 i2] at this
    linarith
  rw [e3, ← LL_eq2 hDL hFL]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [bar, hF]
  split_ifs <;> simp

theorem WL (hWc : ∀ ω, Continuous fun t => W t ω) (hW : IsStdBrownian P W) (j : Fin 2) :
    MemLp (fun p : Ω × ℝ => W (ct 1 p.2) p.1 j) 2 (P.prod nu) := by
  have hm : StronglyMeasurable (fun p : Ω × ℝ => W (ct 1 p.2) p.1 j) :=
    (continuous_apply j).comp_stronglyMeasurable (prog_ext (W_prog hW hWc) 1)
  refine memLp_two_of_lsq hm.aestronglyMeasurable ?_
  rw [lintegral_prod_symm' _ (hm.measurable.enorm.pow_const 2)]
  refine lt_of_le_of_lt (lintegral_mono fun s => Wj_mom hW j (ct_le 1 s)) ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact W_fin

theorem I3_X (hWc : ∀ ω, Continuous fun t => W t ω) (j : Fin 2) (t : ℝ≥0) (ω : Ω) :
    I3 j t (Xp3 hWc ω) = ∫ s, (if s ≤ (t : ℝ) then W (ct 1 s) ω j else 0) ∂nu := by
  rw [I3]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [px_Xp]
  rfl

include hβ hD in
theorem ubar_bd (j : Fin 2) (r : ℝ) : |bar P D (uu β j) r| ≤ 1 :=
  bar_bd (D_L2 hβ hD) (fun ω => (D_pos hD ω).le) (D_one hβ hD) fun ω => uu_bd hβ j _

include hβ hD in
theorem ubar_m (j : Fin 2) : AEStronglyMeasurable (bar P D (uu β j)) nu :=
  bar_aesm (D_L2 hβ hD) (uuL hβ j)

include hβ hD in
theorem stepB (j : Fin 2) {t : ℝ≥0} (ht : t ≤ 1) :
    ∫ ω, D ω * I3 j t (Xp3 hWc ω) ∂P = opS (bar P D (uu β j)) t := by
  have hDL := D_L2 hβ hD
  set F : Ω × ℝ → ℝ := {p : Ω × ℝ | p.2 ≤ (t : ℝ)}.indicator fun p => W (ct 1 p.2) p.1 j with hF
  have hFL : MemLp F 2 (P.prod nu) :=
    (WL hWc hW j).indicator (measurableSet_le measurable_snd measurable_const)
  have e1 : ∫ ω, D ω * I3 j t (Xp3 hWc ω) ∂P = LL P D F := by
    rw [← LL_eq1 hDL hFL]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [I3_X, hF, Set.indicator_apply, Set.mem_setOf_eq]
  rw [e1, ← LL_eq2 hDL hFL, ← tri (ubar_m hβ hD j) (fun r _ => ubar_bd hβ hD j r)
    (by exact_mod_cast ht)]
  refine integral_congr_ae ?_
  filter_upwards [nu_mem] with s hs
  by_cases h : s ≤ (t : ℝ)
  · have h2 := stepA hβ hD j (ct_le 1 s)
    rw [ct1 hs] at h2
    rw [if_pos h, ← h2]
    simp only [bar, hF, Set.indicator_apply, Set.mem_setOf_eq, if_pos h]
  · simp [bar, hF, Set.indicator_apply, h]

theorem psiL (hWc : ∀ ω, Continuous fun t => W t ω) (hW : IsStdBrownian P W) :
    MemLp (fun ω => psi3 (Xp3 hWc ω)) 2 P := by
  refine memLp_two_of_lsq (psi3_meas.comp (Xp3_meas hWc hW)).aestronglyMeasurable ?_
  have h := (hState hW hWc).2.2.2.2.1
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) h
  rw [Real.enorm_eq_ofReal (zero_le_one.trans (psi3_ge _))]

theorem hIL (hWc : ∀ ω, Continuous fun t => W t ω) (hW : IsStdBrownian P W) {h : ℝ → ℝ}
    (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (j : Fin 2) :
    MemLp (fun p : Ω × ℝ => h p.2 * I3 j (ct 1 p.2) (Xp3 hWc p.1)) 2 (P.prod nu) := by
  have hm : StronglyMeasurable (fun p : Ω × ℝ => I3 j (ct 1 p.2) (Xp3 hWc p.1)) :=
    (prog_ext (I3_prog j) 1).comp_measurable
      (((Xp3_meas hWc hW).comp measurable_fst).prodMk measurable_snd)
  refine ((psiL hWc hW).comp_fst nu).mono'
    ((hh.comp measurable_snd).stronglyMeasurable.mul hm).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |h p.2| * |I3 j (ct 1 p.2) (Xp3 hWc p.1)| ≤ 1 * psi3 (Xp3 hWc p.1) :=
        mul_le_mul (hb _) (I3_bd _ _ _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

include hβ in
theorem CuL {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (j : Fin 2) :
    MemLp (fun p : Ω × ℝ => opK h p.2 * uu β j p) 2 (P.prod nu) := by
  refine bdL (c := 1) (((opK_meas hh).comp_measurable measurable_snd).mul
    (uu_sm hβ j)).aestronglyMeasurable fun p hp => ?_
  rw [abs_mul]
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (opK_bd zero_le_one hb hp.1) (uu_bd hβ j p) (abs_nonneg _)
        zero_le_one
    _ = 1 := one_mul _

include hβ hD in
theorem stepC {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (j : Fin 2) :
    LL P D (fun p => h p.2 * I3 j (ct 1 p.2) (Xp3 hWc p.1)) =
      LL P D (fun p => opK h p.2 * uu β j p) := by
  have hDL := D_L2 hβ hD
  rw [← LL_eq2 hDL (hIL hWc hW hh hb j), ← LL_eq2 hDL (CuL hβ hh hb j)]
  have e1 : ∫ s, bar P D (fun p => h p.2 * I3 j (ct 1 p.2) (Xp3 hWc p.1)) s ∂nu =
      ∫ s, h s * opS (bar P D (uu β j)) s ∂nu := by
    refine integral_congr_ae ?_
    filter_upwards [nu_mem] with s hs
    have h2 := stepB hβ hD j (ct_le 1 s)
    rw [ct1 hs] at h2
    rw [← h2, bar, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)
  rw [e1, dual hh.aestronglyMeasurable (ubar_m hβ hD j) zero_le_one (fun t _ => hb t)
    (fun r _ => ubar_bd hβ hD j r)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [bar]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)

noncomputable def cc (μ : Ppsi psi3) (t : ℝ) : ℝ := Real.cos (10 / lam μ * t)

theorem cc_m (μ : Ppsi psi3) : Measurable (cc μ) := by unfold cc; fun_prop

theorem cc_bd (μ : Ppsi psi3) (t : ℝ) : |cc μ t| ≤ 1 := Real.abs_cos_le_one _

noncomputable def GG (μ : Ppsi psi3) (h : ℝ → ℝ) (β : ℝ≥0 → Ω → E3) (p : Ω × ℝ) : ℝ :=
  1 / 2 * ((uu β 0 p - opK h p.2) ^ 2 + (uu β 1 p - opK (fun t => h t ^ 2) p.2) ^ 2) +
    lam μ * |yy β p - cc μ p.2|

theorem GG_nonneg (h : ℝ → ℝ) (p : Ω × ℝ) : 0 ≤ GG μ h β p :=
  add_nonneg (by positivity) (mul_nonneg (lam_nonneg μ) (abs_nonneg _))

theorem sq_m {h : ℝ → ℝ} (hh : Measurable h) : Measurable fun t => h t ^ 2 := hh.pow_const 2

theorem sq_b {h : ℝ → ℝ} (hb : ∀ t, |h t| ≤ 1) (t : ℝ) : |h t ^ 2| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb t)

noncomputable def kk (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 * (opK h t ^ 2 + opK (fun t => h t ^ 2) t ^ 2)

theorem kkL {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    MemLp (fun p : Ω × ℝ => kk h p.2) 2 (P.prod nu) := by
  refine bdL (c := 1) ?_ fun p hp => ?_
  · exact ((((((opK_meas hh).pow 2).add ((opK_meas (sq_m hh)).pow 2)).const_mul (1 / 2))
      ).comp_measurable measurable_snd).aestronglyMeasurable
  · have h1 := sq_b (h := fun _ => opK h p.2) (fun _ => opK_bd zero_le_one hb hp.1) 0
    have h2 := sq_b (h := fun _ => opK (fun t => h t ^ 2) p.2)
      (fun _ => opK_bd zero_le_one (sq_b hb) hp.1) 0
    simp only [kk]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

include hβ in
theorem GGL {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    MemLp (GG μ h β) 2 (P.prod nu) := by
  have m0 := (uu_sm hβ 0).measurable
  have m1 := (uu_sm hβ 1).measurable
  have my := (yy_sm hβ).measurable
  have k0 : Measurable (fun p : Ω × ℝ => opK h p.2) := (opK_meas hh).measurable.comp measurable_snd
  have k1 : Measurable (fun p : Ω × ℝ => opK (fun t => h t ^ 2) p.2) :=
    (opK_meas (sq_m hh)).measurable.comp measurable_snd
  have kc : Measurable (fun p : Ω × ℝ => cc μ p.2) := (cc_m μ).comp measurable_snd
  have hm : Measurable (GG μ h β) :=
    ((((m0.sub k0).pow_const 2).add ((m1.sub k1).pow_const 2)).const_mul (1 / 2)).add
      (((my.sub kc).norm).const_mul (lam μ))
  refine bdL (c := 6) hm.aestronglyMeasurable fun p hp => ?_
  rw [abs_of_nonneg (GG_nonneg h p), GG]
  have a0 := abs_le.1 (uu_bd hβ 0 p)
  have a1 := abs_le.1 (uu_bd hβ 1 p)
  have b0 := abs_le.1 (opK_bd zero_le_one hb hp.1)
  have b1 := abs_le.1 (opK_bd zero_le_one (sq_b hb) hp.1)
  have c0 : (uu β 0 p - opK h p.2) ^ 2 ≤ 4 := by nlinarith [a0.1, a0.2, b0.1, b0.2]
  have c1 : (uu β 1 p - opK (fun t => h t ^ 2) p.2) ^ 2 ≤ 4 := by nlinarith [a1.1, a1.2, b1.1, b1.2]
  have c2 : lam μ * |yy β p - cc μ p.2| ≤ 1 * (1 + 1) :=
    mul_le_mul (lam_le μ) ((abs_sub _ _).trans (add_le_add (yy_bd hβ p) (cc_bd μ _)))
      (abs_nonneg _) zero_le_one
  linarith

include hβ hD in
theorem rew {q : ℝ≥0 → PA A3} (hq : Measurable q) :
    Jrew (B3 hW) f3 g3 (Xp3 hWc) μ q β D =
      ∫ t, kk (fun t => mq (q t.toNNReal)) t ∂nu -
        LL P D (GG μ (fun t => mq (q t.toNNReal)) β) := by
  set h : ℝ → ℝ := fun t => mq (q t.toNNReal) with hh
  have hm : Measurable h := mq_cont.measurable.comp (hq.comp measurable_real_toNNReal)
  have hb : ∀ t, |h t| ≤ 1 := fun t => mq_bd _
  have hDL := D_L2 hβ hD
  set S : Ω × ℝ → ℝ := fun p => -(1 / 2) * (uu β 0 p ^ 2 + uu β 1 p ^ 2) -
    lam μ * |yy β p - cc μ p.2| with hS
  have hC0 := CuL hβ (P := P) hm hb 0
  have hC1 := CuL hβ (P := P) (sq_m hm) (sq_b hb) 1
  have hI0 := hIL hWc hW hm hb 0
  have hI1 := hIL hWc hW (sq_m hm) (sq_b hb) 1
  have hSe : ∀ p, S p = (kk h p.2 - GG μ h β p) - (opK h p.2 * uu β 0 p +
      opK (fun t => h t ^ 2) p.2 * uu β 1 p) := by
    intro p; simp only [hS, kk, GG]; ring
  have hSL : MemLp S 2 (P.prod nu) := by
    rw [show S = _ from funext hSe]
    exact ((kkL hm hb).sub (GGL hβ hm hb)).sub (hC0.add hC1)
  set T0 : Ω × ℝ → ℝ := fun p => h p.2 * I3 0 (ct 1 p.2) (Xp3 hWc p.1)
  set T1 : Ω × ℝ → ℝ := fun p => h p.2 ^ 2 * I3 1 (ct 1 p.2) (Xp3 hWc p.1)
  have hFL : MemLp (fun p => (S p + T0 p) + T1 p) 2 (P.prod nu) := (hSL.add hI0).add hI1
  have e1 : Jrew (B3 hW) f3 g3 (Xp3 hWc) μ q β D = LL P D (fun p => (S p + T0 p) + T1 p) := by
    rw [← LL_eq1 hDL hFL]
    show ∫ ω, D ω * ((∫ t in Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ),
      f3 t.toNNReal (Xp3 hWc ω) μ (q t.toNNReal) (β t.toNNReal ω)) + g3 (Xp3 hWc ω) μ) ∂P = _
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [g3, add_zero]
    congr 1
    show ∫ t, _ ∂nu = _
    refine integral_congr_ae ?_
    filter_upwards [nu_mem] with t ht
    simp only [f3, hS, T0, T1, uu, yy, cc, hh, ct1' ht, Real.coe_toNNReal _ ht.1]
  have e0 : LL P D T0 = LL P D (fun p => opK h p.2 * uu β 0 p) := stepC hβ hD hm hb 0
  have e2 : LL P D T1 = LL P D (fun p => opK (fun t => h t ^ 2) p.2 * uu β 1 p) :=
    stepC hβ hD (sq_m hm) (sq_b hb) 1
  have e3 : LL P D (fun p => (S p + T0 p) + T1 p) =
      LL P D (fun p => (S p + opK h p.2 * uu β 0 p) + opK (fun t => h t ^ 2) p.2 * uu β 1 p) := by
    rw [LL_add (F := fun p => S p + T0 p) hDL (hSL.add hI0) hI1, LL_add hDL hSL hI0, e0, e2,
      LL_add (F := fun p => S p + opK h p.2 * uu β 0 p) hDL (hSL.add hC0) hC1,
      LL_add hDL hSL hC0]
  rw [e1, e3, ← LL_det (D_one hβ hD) (kk h), ← LL_sub hDL (kkL hm hb) (GGL hβ hm hb)]
  exact LL_congr (ae_of_all _ fun p => by simp only [hSe]; ring)

theorem Pma_int {D : Ω → ℝ} (hDm : AEMeasurable D P) (h0 : ∀ ω, 0 ≤ D ω) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(Pma P D) = ∫ ω, D ω * g ω ∂P := by
  rw [Pma, integral_withDensity_eq_integral_toReal_smul₀ hDm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ω => by
    simp only [ENNReal.toReal_ofReal (h0 ω), smul_eq_mul])

theorem swap_ae {Q : Ω × ℝ → Prop} (h : ∀ᵐ p ∂(P.prod nu), Q p) :
    ∀ᵐ t ∂nu, ∀ᵐ ω ∂P, Q (ω, t) := by
  have h2 : ∀ᵐ z ∂(nu.prod P), Q z.swap :=
    (Measure.measurePreserving_swap (μ := nu) (ν := P)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- The candidate control. -/
noncomputable def bs (μ : Ppsi psi3) (h : ℝ → ℝ) (t : ℝ) : E3 :=
  (![opK h t, opK (fun t => h t ^ 2) t], cc μ t)

theorem bs_adm (hW : IsStdBrownian P W) {h : ℝ → ℝ} (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    IsAdmissible (B3 hW) A3 (fun (t : ℝ≥0) (_ : Ω) => bs μ h t) := by
  refine ⟨prog_det _ (F := bs μ h) ?_, fun t ω => mem_A3 (fun j => ?_) (cc_bd μ _)⟩
  · refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (cc_m μ)
    fin_cases j
    · exact (opK_meas hh).measurable
    · exact (opK_meas (sq_m hh)).measurable
  · fin_cases j
    · exact opK_bd zero_le_one hb t.2
    · exact opK_bd zero_le_one (sq_b hb) t.2

theorem bs_G (h : ℝ → ℝ) : ∀ᵐ p ∂(P.prod nu), GG μ h (fun (t : ℝ≥0) (_ : Ω) => bs μ h t) p = 0 := by
  filter_upwards [snd_mem] with p hp
  simp [GG, uu, yy, bs, ct1 hp]

theorem no_sol (hW : IsStdBrownian P W) (hWc : ∀ ω, Continuous fun t => W t ω) :
    ¬ ∃ (μ : Ppsi psi3) (q : ℝ≥0 → PA A3), IsMFGSolution (B3 hW) s3 b3 f3 g3 (Xp3 hWc) μ q := by
  rintro ⟨μ, q, hq, α, hα, ⟨D, hD⟩, hopt, hlaw⟩
  obtain ⟨hl1, hl2⟩ := hlaw D hD
  set h : ℝ → ℝ := fun t => mq (q t.toNNReal) with hh
  have hm : Measurable h := mq_cont.measurable.comp (hq.comp measurable_real_toNNReal)
  have hb : ∀ t, |h t| ≤ 1 := fun t => mq_bd _
  have hDL := D_L2 hα hD
  have hD1 := D_one hα hD
  have hDm : AEMeasurable D P := hDL.1.aemeasurable
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => (D_pos hD ω).le
  have hbs := bs_adm (μ := μ) hW hm hb
  obtain ⟨D', hD'⟩ := MFGO.dens_exists (hStand hW hWc) zero_le_one (hgood3 hW hWc) μ hbs
  have h1 := hopt _ hbs D D' hD hD'
  rw [rew hα hD hq, rew hbs hD' hq] at h1
  have h2 : LL P D' (GG μ h (fun (t : ℝ≥0) (_ : Ω) => bs μ h t)) = 0 := by
    rw [LL_congr (G := fun _ => 0) (bs_G h)]; simp [LL]
  have h3 : LL P D (GG μ h α) = 0 := by
    refine le_antisymm (by linarith) (integral_nonneg fun p => mul_nonneg (hD0 _) (GG_nonneg _ _))
  have h4 := (integral_eq_zero_iff_of_nonneg
    (fun p : Ω × ℝ => mul_nonneg (hD0 p.1) (GG_nonneg (μ := μ) (β := α) h p))
    (LL_int hDL (GGL hα hm hb))).1 h3
  have h5 : ∀ᵐ p ∂(P.prod nu), uu α 0 p = opK h p.2 ∧ uu α 1 p = opK (fun t => h t ^ 2) p.2 ∧
      lam μ * |yy α p - cc μ p.2| = 0 := by
    filter_upwards [h4] with p hp
    have h6 : GG μ h α p = 0 := (mul_eq_zero.1 hp).resolve_left (D_pos hD p.1).ne'
    have h7 := mul_nonneg (lam_nonneg μ) (abs_nonneg (yy α p - cc μ p.2))
    rw [GG] at h6
    have s0 := sq_nonneg (uu α 0 p - opK h p.2)
    have s1 := sq_nonneg (uu α 1 p - opK (fun t => h t ^ 2) p.2)
    refine ⟨?_, ?_, by linarith⟩
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
    · exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  have h6 := swap_ae h5
  have hdet : ∀ (F : Ω × ℝ → ℝ) (c t : ℝ), (∀ᵐ ω ∂P, F (ω, t) = c) → bar P D F t = c := by
    intro F c t hF
    rw [bar, integral_congr_ae (g := fun ω => D ω * c) (hF.mono fun ω hω => by simp only [hω]),
      integral_mul_const, hD1, one_mul]
  have u0 : ∀ᵐ t ∂nu, bar P D (uu α 0) t = opK h t :=
    h6.mono fun t ht => hdet _ _ _ (ht.mono fun ω hω => hω.1)
  have u1 : ∀ᵐ t ∂nu, bar P D (uu α 1) t = opK (fun t => h t ^ 2) t :=
    h6.mono fun t ht => hdet _ _ _ (ht.mono fun ω hω => hω.2.1)
  -- consistency of the state law
  have hEI : ∀ j (s : ℝ≥0), s ≤ 1 → EI j s μ = opS (bar P D (uu α j)) s := by
    intro j s hs
    rw [← stepB hα hD j hs, EI, ← hl1]
    show ∫ x, I3 j s x ∂((Pma P D).map (Xp3 hWc)) = _
    rw [integral_map (Xp3_meas hWc hW).aemeasurable (I3_meas j s).aestronglyMeasurable,
      Pma_int hDm hD0]
  have hE0 : ∀ s : ℝ≥0, s ≤ 1 → EI 0 s μ = opS (opK h) s := fun s hs => by
    rw [hEI 0 s hs]
    exact integral_congr_ae (u0.mono fun r hr => by simp only [hr])
  have hE1 : EI 1 1 μ = opS (opK fun t => h t ^ 2) 1 := by
    rw [hEI 1 1 le_rfl]
    exact integral_congr_ae (u1.mono fun r hr => by simp only [hr, NNReal.coe_one])
  -- consistency of the control law
  have hy : ∀ᵐ t ∂nu, h t = bar P D (yy α) t := by
    have hl3 : ∀ᵐ t ∂nu, (Pma P D).map (α t.toNNReal) = (q t.toNNReal).meas.map Subtype.val := hl2
    filter_upwards [hl3, nu_mem] with t ht ht1
    have mα : Measurable (α t.toNNReal) :=
      ((hα.1.stronglyAdapted t.toNNReal).mono ((B3 hW).filt.le _)).measurable
    have e1 : h t = ∫ e : E3, e.2 ∂((q t.toNNReal).meas.map Subtype.val) :=
      (integral_map measurable_subtype_coe.aemeasurable
        continuous_snd.aestronglyMeasurable).symm
    rw [e1, ← ht, integral_map mα.aemeasurable continuous_snd.aestronglyMeasurable,
      Pma_int hDm hD0]
    simp only [bar, yy, ct1' ht1]
  have hsum : lam μ = min 1 (|EI 1 1 μ - kap| + ∫ t, |EI 0 t.toNNReal μ| ∂nu) := rfl
  have hE0' : ∀ᵐ t ∂nu, EI 0 t.toNNReal μ = opS (opK h) t := by
    filter_upwards [nu_mem] with t ht
    rw [hE0 _ (by rw [Real.toNNReal_le_iff_le_coe]; simpa using ht.2), Real.coe_toNNReal _ ht.1]
  have hint0 : 0 ≤ ∫ t, |EI 0 t.toNNReal μ| ∂nu := integral_nonneg fun _ => abs_nonneg _
  rcases (lam_nonneg μ).eq_or_lt with hl | hl
  · -- zero coupling
    have hs0 : |EI 1 1 μ - kap| + ∫ t, |EI 0 t.toNNReal μ| ∂nu = 0 := by
      rw [← hl] at hsum
      rcases min_choice 1 (|EI 1 1 μ - kap| + ∫ t, |EI 0 t.toNNReal μ| ∂nu) with h' | h'
      · rw [h'] at hsum; norm_num at hsum
      · rw [h'] at hsum; exact hsum.symm
    have z1 : EI 1 1 μ = kap := by
      have : |EI 1 1 μ - kap| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    have z0 : ∫ t, |EI 0 t.toNNReal μ| ∂nu = 0 :=
      le_antisymm (by linarith [abs_nonneg (EI 1 1 μ - kap)]) hint0
    have hInt : Integrable (fun t => |EI 0 t.toNNReal μ|) nu :=
      Integrable.of_bound (EI_meas 0 μ).norm (∫ x, psi3 x ∂μ.toMeasure)
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_abs]; exact EI_bd 0 _ μ)
    have z2 := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg _) hInt).1 z0
    have z3 : ∀ᵐ t ∂nu, opS (opK h) t = 0 := by
      filter_upwards [z2, hE0'] with t h7 h8
      rw [← h8]; exact abs_eq_zero.1 h7
    have hKb : ∀ r ∈ Set.Icc (0 : ℝ) 1, |opK h r| ≤ 1 := fun r hr => opK_bd zero_le_one hb hr.1
    have z4 := dual hm.aestronglyMeasurable (opK_meas hm).aestronglyMeasurable zero_le_one
      (fun t _ => hb t) hKb
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (z3.mono fun t ht => by simp only [ht, mul_zero]),
      integral_zero] at z4
    have hKi : Integrable (fun r => opK h r * opK h r) nu :=
      Integrable.of_bound ((opK_meas hm).mul (opK_meas hm)).aestronglyMeasurable (1 * 1) (by
        filter_upwards [nu_mem] with r hr
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKb r hr) (hKb r hr) (abs_nonneg _) zero_le_one)
    have z5 := (integral_eq_zero_iff_of_nonneg (fun r => mul_self_nonneg (opK h r)) hKi).1 z4.symm
    have z6 := inj hm (fun t _ => hb t) (z5.mono fun r hr => mul_self_eq_zero.1 hr)
    have z7 : ∀ r, opK (fun t => h t ^ 2) r = 0 := fun r => by
      rw [opK, integral_congr_ae (g := fun _ => (0 : ℝ)) (z6.mono fun t ht => by simp [ht]),
        integral_zero]
    refine kap_ne ?_
    rw [← z1, hE1, opS]
    simp [z7]
  · -- positive coupling
    set w := 10 / lam μ with hw
    have hw1 : 1 ≤ w := by
      rw [hw, le_div_iff₀ hl]; linarith [lam_le μ]
    have hw0 : 0 < w := by linarith
    have y1 : ∀ᵐ t ∂nu, h t = Real.cos (w * t) := by
      filter_upwards [hy, h6] with t h7 h8
      rw [h7]
      refine hdet _ _ _ (h8.mono fun ω hω => ?_)
      exact sub_eq_zero.1 (abs_eq_zero.1 ((mul_eq_zero.1 hω.2.2).resolve_left hl.ne'))
    have k0 : ∀ r, opK h r = opK (fun t => Real.cos (w * t)) r := fun r =>
      integral_congr_ae (y1.mono fun t ht => by simp only [ht])
    have k1 : ∀ r, opK (fun t => h t ^ 2) r = opK (fun t => Real.cos (w * t) ^ 2) r := fun r =>
      integral_congr_ae (y1.mono fun t ht => by simp only [ht])
    have q0 : ∀ t ≤ 1, |opS (opK h) t| ≤ 3 / w := fun t ht =>
      opS_bd (by positivity) (fun r hr => by rw [k0]; exact opK_cos hw1 hr) ht
    have q1 : |EI 1 1 μ - kap| ≤ 3 / (4 * w) := by
      have e1 : EI 1 1 μ - kap =
          opS (fun r => opK (fun t => h t ^ 2) r - opK (fun _ => 1 / 2) r) 1 := by
        rw [hE1, kap, opS, opS, opS, ← integral_sub]
        · exact integral_congr_ae (ae_of_all _ fun r => by simp only; ring)
        · refine Integrable.of_bound (C := 1) ((by unfold ker; fun_prop :
            Continuous fun r => ker 1 r).aestronglyMeasurable.mul
              (opK_meas (sq_m hm)).aestronglyMeasurable) ?_
          filter_upwards [nu_mem] with r hr
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (ker_abs le_rfl hr.1) (opK_bd zero_le_one (sq_b hb) hr.1)
            (abs_nonneg _) zero_le_one).trans (by norm_num)
        · refine Integrable.of_bound (C := 1) ((by unfold ker; fun_prop :
            Continuous fun r => ker 1 r).aestronglyMeasurable.mul
              (opK_meas measurable_const).aestronglyMeasurable) ?_
          filter_upwards [nu_mem] with r hr
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (ker_abs le_rfl hr.1) (opK_bd (c := 1) zero_le_one
            (fun _ => by norm_num) hr.1) (abs_nonneg _) zero_le_one).trans (by norm_num)
      rw [e1]
      exact opS_bd (by positivity) (fun r hr => by rw [k1]; exact opK_cos2 hw1 hr) le_rfl
    have q2 : ∫ t, |EI 0 t.toNNReal μ| ∂nu ≤ 3 / w := by
      have hpos : (0 : ℝ) ≤ 3 / w := by positivity
      calc ∫ t, |EI 0 t.toNNReal μ| ∂nu ≤ ∫ t, (3 / w) ∂nu := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
            filter_upwards [hE0', nu_mem] with t h7 h8
            rw [h7]; exact q0 t h8.2
        _ = 3 / w := by simp
    have q3 : lam μ ≤ 3 / (4 * w) + 3 / w := by
      rw [hsum]; exact (min_le_right _ _).trans (add_le_add q1 q2)
    have q4 : 3 / (4 * w) + 3 / w = 3 / 8 * lam μ := by
      rw [hw]; field_simp; norm_num
    linarith

end Main

end MFGX

open WeakMFG.Existence

theorem solution : ¬ (∀ {d : ℕ} {T : ℝ≥0} (hT : 0 < T) {ψ : Path d T → ℝ}
    {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [MeasurableSpace EA] [BorelSpace EA]
    {A : Set EA} {Ω : Type} [MeasurableSpace Ω] (B : Base d T Ω)
    (σ : ℝ≥0 → Path d T → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → Path d T → Ppsi ψ → EA → (Fin d → ℝ))
    (f : ℝ≥0 → Path d T → Ppsi ψ → PA A → EA → ℝ) (g : Path d T → Ppsi ψ → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (Xp : Ω → Path d T)
    (hS : Standing B A ψ σ b f g X Xp)
    (hA : A.Nonempty) (hE : CondE B A ψ b f g Xp) (hC : CondC σ b f),
    ∃ (μ : Ppsi ψ) (q : ℝ≥0 → PA A), IsMFGSolution B σ b f g Xp μ q) := by
  intro H
  obtain ⟨Ω, mΩ, P, hP, W, hW, hWc⟩ := MFGW.exists_bm 2
  exact MFGX.no_sol hW hWc (H (T := 1) one_pos (MFGX.B3 hW) MFGX.s3 MFGX.b3 MFGX.f3 MFGX.g3 W
    (MFGX.Xp3 hWc) (MFGX.hStand hW hWc) ⟨0, by simp [MFGX.A3]⟩ (MFGX.hE3 _ _) MFGX.hC3)
