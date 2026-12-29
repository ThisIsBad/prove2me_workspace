import Definitions.Def_FiniteStateContract_Equivalence_BSDE

open MeasureTheory
open scoped NNReal

open FiniteStateContract.Equivalence
open ExtFSMFG.Existence (Omega Xc Xm filt Q0 IsReference seminormE densityR jumpSet IsPath)

noncomputable section

/-- the unique path of the one-state chain -/
def fbω0 : Omega 1 1 :=
  ⟨fun _ => 0, fun _ => rfl, fun _ => continuousWithinAt_const,
    fun _ => ⟨0, tendsto_const_nhds⟩, continuousAt_const⟩

instance fb_subsingleton : Subsingleton (Omega 1 1) :=
  ⟨fun a b => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩

lemma fb_simp_mem : (fun _ : Fin 1 => (1:ℝ)) ∈ stdSimplex ℝ (Fin 1) :=
  ⟨fun _ => zero_le_one, by simp⟩

def fbp0 : stdSimplex ℝ (Fin 1) := ⟨fun _ => 1, fb_simp_mem⟩

def fbD : Data 1 0 1 where
  A := {0}
  p₀ := fbp0
  P := Measure.dirac fbω0
  q := fun _ _ _ _ _ => 0
  c := fun t _ _ _ => ((t : ℝ))⁻¹
  u := fun _ => 0
  U := fun _ => 0
  c₀ := fun _ _ => 0
  C₀ := fun _ => 0

def fba : Feedback 1 0 := fun _ _ _ _ => 0
def fbK : Contract 1 1 := ⟨fun _ _ => 0, fun _ => 0⟩
def fbα : Proc 1 1 (Action 0) := fun _ _ => 0
def fbp : Flow 1 := fun _ _ => 1

instance fb_prob : IsProbabilityMeasure fbD.P := by
  show IsProbabilityMeasure (Measure.dirac fbω0); infer_instance

lemma fb_erase (i : Fin 1) : (Finset.univ : Finset (Fin 1)).erase i = ∅ := by
  revert i; decide

lemma fb_Q0 : Q0 1 = 0 := by
  ext i j
  fin_cases i; fin_cases j; simp [Q0]

lemma fb_one (a b : Fin 1) : (1 : Matrix (Fin 1) (Fin 1) ℝ) a b = 1 := by
  fin_cases a; fin_cases b; simp

lemma fb_ref : IsReference (1:ℝ≥0) fbp0 (Measure.dirac fbω0) := by
  intro k t i _ _ _
  have hset : {ω : Omega 1 1 | ∀ r, Xc (t r) ω = i r} = Set.univ :=
    Set.eq_univ_of_forall fun ω r => Subsingleton.elim _ _
  rw [hset, measure_univ]
  simp [fb_Q0, fbp0, fb_one]

lemma fb_hS : Setting fbD :=
  ⟨by show IsCompact ({0} : Set (Action 0)); exact isCompact_singleton, fb_prob, fb_ref⟩

lemma fb_h21 : Assumption21 fbD := by
  refine ⟨?_, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · intro t _ i a _ p _; simp [fbD]
  · intro t _ i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro t _ i j a _ a' _ p _ p' _
    simp only [fbD, sub_self, abs_zero, one_mul]; positivity

lemma fb_h31 : Assumption31 fbD fba := by
  refine ⟨?_, fun i => measurable_const, ⟨1, one_pos, ?_⟩⟩
  · intro t _ i z p _
    refine ⟨by simp [fbD, fba], fun R b hb hne => (hne ?_).elim⟩
    simpa [fbD, fba] using hb
  · intro t _ i z z' p _
    simp only [fba, sub_self, norm_zero, one_mul]
    exact Real.sqrt_nonneg _

lemma fb_pred_const {E : Type*} [TopologicalSpace E] (c : E) :
    IsStronglyPredictable (filt 1 1) (fun (_ : ℝ≥0) (_ : Omega 1 1) => c) :=
  stronglyMeasurable_const

lemma fb_hK : IsContract fbD fbK :=
  ⟨fb_pred_const 0, measurable_const, by
    show MemLp (fun _ => (0:ℝ)) 2 fbD.P
    exact memLp_const 0⟩

lemma fb_hα : IsControl fbD fbα :=
  ⟨fb_pred_const 0, fun t _ ω => by simp [fbD, fbα]⟩

lemma fb_hp : IsFlow (T := 1) fbp :=
  ⟨measurable_const, fun _ _ => fb_simp_mem⟩

lemma fb_nonint : ¬ IntegrableOn (fun s : ℝ => ((s.toNNReal : ℝ))⁻¹)
    (Set.Icc (0:ℝ) ((1:ℝ≥0):ℝ)) := by
  intro h
  have h2 : IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioc 0 1) := by
    have := h.mono_set (by simpa using (Set.Ioc_subset_Icc_self : Set.Ioc (0:ℝ) 1 ⊆ Set.Icc 0 1))
    refine this.congr_fun (fun s hs => ?_) measurableSet_Ioc
    simp [Real.coe_toNNReal _ hs.1.le]
  have h3 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h2
  rw [intervalIntegrable_inv_iff] at h3
  simp at h3

lemma fb_H (t : ℝ≥0) (i : Fin 1) (z : Vec 1) (b : Action 0) (p : Vec 1) (R : ℝ) :
    H fbD t i z b p R = ((t:ℝ))⁻¹ - R := by
  simp only [H, fb_erase, Finset.sum_empty, add_zero]; rfl

lemma fb_frozen (K : Contract 1 1) (α : Proc 1 1 (Action 0)) (p : Flow 1) (t : ℝ≥0)
    (ω : Omega 1 1) (z : Vec 1) : frozenDriver fbD K α p t ω z = ((t:ℝ))⁻¹ := by
  simp only [frozenDriver, fb_H]; exact sub_zero _

lemma fb_opt (r : Proc 1 1 ℝ) (p : Flow 1) (t : ℝ≥0)
    (ω : Omega 1 1) (z : Vec 1) : optimizedDriver fbD fba r p t ω z = ((t:ℝ))⁻¹ := by
  simp only [optimizedDriver, Hhat, fb_H]; exact sub_zero _

lemma fb_noint_F (F : ℝ≥0 → Omega 1 1 → Vec 1 → ℝ) (hF : ∀ t ω z, F t ω z = ((t:ℝ))⁻¹)
    (Z : Proc 1 1 (Vec 1)) (ω : Omega 1 1) :
    ¬ IntegrableOn (fun s : ℝ => F s.toNNReal ω (Z s.toNNReal ω)) (Set.Icc 0 ((1:ℝ≥0):ℝ)) := by
  have : (fun s : ℝ => F s.toNNReal ω (Z s.toNNReal ω)) = fun s => ((s.toNNReal : ℝ))⁻¹ :=
    funext fun s => hF _ _ _
  rw [this]; exact fb_nonint

lemma fb_noBackward (K : Contract 1 1) (F : ℝ≥0 → Omega 1 1 → Vec 1 → ℝ)
    (hF : ∀ t ω z, F t ω z = ((t:ℝ))⁻¹) (Y : Proc 1 1 ℝ) (Z : Proc 1 1 (Vec 1)) :
    ¬ Backward fbD K F Y Z := by
  intro h
  obtain ⟨ω, -, hint, -⟩ := h.2.exists
  exact fb_noint_F F hF Z ω hint

lemma fb_density (α : Proc 1 1 (Action 0)) (p : Flow 1) (ω : Omega 1 1) :
    densityR 1 (rateField fbD α p) ω = 1 := by
  have hj : jumpSet ω = ∅ := by
    ext t; simp [jumpSet, Subsingleton.elim (Xc t ω) (Xm t ω)]
  simp only [densityR, fb_erase, Finset.sum_empty, hj, finprod_mem_empty]
  simp

lemma fb_law (α : Proc 1 1 (Action 0)) (p : Flow 1) : controlledLaw fbD α p = fbD.P := by
  show fbD.P.withDensity (fun ω => ENNReal.ofReal (densityR 1 (rateField fbD α p) ω)) = _
  simp_rw [fb_density, ENNReal.ofReal_one]
  exact withDensity_one

lemma fb_lawdef (α : Proc 1 1 (Action 0)) (p : Flow 1) : LawDefined fbD α p := by
  refine ⟨Filter.Eventually.of_forall fun ω => ?_, Subsingleton.measurable.aemeasurable,
    Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · simp only [fb_erase, Finset.sum_empty]; exact integrableOn_zero
  · rw [fb_density]; exact zero_le_one
  · rw [fb_law]; exact fb_prob

lemma fb_iv_top : IntegralValue (volume.restrict (Set.Icc (0:ℝ) ((1:ℝ≥0):ℝ)))
    (fun t : ℝ => ((((t.toNNReal : ℝ))⁻¹ : ℝ) : EReal)) ⊤ := by
  have hneg : ∀ t : ℝ, (-((((t.toNNReal : ℝ))⁻¹ : ℝ) : EReal)).toENNReal = 0 := fun t =>
    EReal.toENNReal_of_nonpos (by
      rw [← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact neg_nonpos.2 (inv_nonneg.2 (NNReal.coe_nonneg _)))
  have hmeas : Measurable fun t : ℝ => ((t.toNNReal : ℝ))⁻¹ :=
    (measurable_real_toNNReal.coe_nnreal_real).inv
  have h1 : (∫⁻ t in Set.Icc (0:ℝ) ((1:ℝ≥0):ℝ), ENNReal.ofReal (((t.toNNReal : ℝ))⁻¹)) = ⊤ := by
    by_contra hne
    apply fb_nonint
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t =>
      inv_nonneg.2 (NNReal.coe_nonneg _))]
    exact lt_top_iff_ne_top.2 hne
  refine ⟨(measurable_coe_real_ereal.comp hmeas).aemeasurable, Or.inr (by simp only [hneg, lintegral_zero]; exact ENNReal.zero_ne_top), ?_⟩
  simp only [hneg, EReal.real_coe_toENNReal, h1, lintegral_zero]
  simp

lemma fb_iv_top2 (Q : Measure (Omega 1 1)) [IsProbabilityMeasure Q] (g : Omega 1 1 → ℝ) :
    IntegralValue Q (fun ω => (⊤ : EReal) + (g ω : EReal)) ⊤ := by
  simp only [EReal.top_add_coe]
  refine ⟨aemeasurable_const, Or.inr (by simp), by simp⟩

lemma fb_cost (β : Proc 1 1 (Action 0)) : AgentCost fbD fbK β fbp ⊤ := by
  refine ⟨fb_lawdef β fbp, fun _ => ⊤, Filter.Eventually.of_forall fun ω => ?_, ?_⟩
  · change IntegralValue _ (fun t : ℝ => ((((t.toNNReal:ℝ))⁻¹ - 0 : ℝ) : EReal)) ⊤
    simp only [sub_zero]; exact fb_iv_top
  · have : IsProbabilityMeasure (controlledLaw fbD β fbp) := (fb_lawdef β fbp).2.2.2
    exact fb_iv_top2 _ (fun ω => -fbD.U (fbK.ξ ω))

lemma fb_nash : Nash fbD fbK fbα fbp := by
  refine ⟨fb_hp, rfl, ⟨fb_hα, ⊤, fb_cost fbα, fun β _ => ⟨⊤, fb_cost β, le_rfl⟩⟩, ?_⟩
  intro t _ i
  rw [fb_law]
  have : {ω : Omega 1 1 | Xc t ω = i} = Set.univ :=
    Set.eq_univ_of_forall fun ω => Subsingleton.elim _ _
  rw [this, measure_univ]
  simp [fbp]

lemma fb_FZ : ForwardZ fbD (fun _ _ => 0) := by
  refine ⟨fun t _ => stronglyMeasurable_const, fun ω t _ => continuousWithinAt_const, ?_⟩
  simp [ZMoment, seminormE]

end

theorem solution : ¬ (∀ {m l : ℕ} {T : ℝ≥0} (D : Data m l T) (a : Feedback m l)
    (hS : Setting D) (h21 : Assumption21 D) (h31 : Assumption31 D a)
    (K : Contract m T) (hK : IsContract D K) (α : Proc m T (Action l))
    (hα : IsControl D α) (p : Flow m) (hp : IsFlow (T := T) p),
    ((∃ Y Z, Backward D K (frozenDriver D K α p) Y Z) ∧
      UniqueBackward D K (frozenDriver D K α p) ∧
      ∀ Y Z, Backward D K (frozenDriver D K α p) Y Z →
        ∃ v, IntegralValue D.P (fun ω => (Y 0 ω : EReal)) v ∧ AgentCost D K α p v) ∧
    ((∃ Y Z, Backward D K (optimizedDriver D a K.r p) Y Z) ∧
      UniqueBackward D K (optimizedDriver D a K.r p) ∧
      ∀ Y Z, Backward D K (optimizedDriver D a K.r p) Y Z →
        ∃ v, IntegralValue D.P (fun ω => (Y 0 ω : EReal)) v ∧
          InfimumValue (IsControl D) (fun β c => AgentCost D K β p c) v ∧
          Optimal D K (feedbackControl a Z p) p ∧
          AgentCost D K (feedbackControl a Z p) p v)) := by
  intro h
  obtain ⟨⟨⟨Y, Z, hB⟩, -⟩, -⟩ := h fbD fba fb_hS fb_h21 fb_h31 fbK fb_hK fbα fb_hα fbp fb_hp
  exact fb_noBackward fbK _ (fb_frozen fbK fbα fbp) Y Z hB
