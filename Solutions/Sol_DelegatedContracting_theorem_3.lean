import Mathlib
import Definitions.Def_DelegatedContracting_MultiAgent

set_option linter.all false
open MeasureTheory ProbabilityTheory DelegatedContracting

namespace DC3
universe u

abbrev R : Type u := ULift.{u} ℝ
abbrev T : Type u := MechMenu Unit (fun _ => R.{u}) R.{u}

instance : StandardBorelSpace R.{u} := by
  have : PolishSpace R.{u} := (Homeomorph.ulift (X := ℝ)).isClosedEmbedding.polishSpace
  infer_instance

instance {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton z := by
    rcases z with a | b
    · rw [← Set.image_singleton]; exact (measurableSet_singleton a).inl_image
    · rw [← Set.image_singleton]; exact (measurableSet_singleton b).inr_image

open Classical in
noncomputable def Cx (x : Set R.{u}) : T.{u} :=
  ⟨fun _ => Set.univ, fun a => if a () ∈ x then ⟨-1⟩ else ⟨1⟩⟩

theorem Cx_inj {x y : Set R.{u}} (h : Cx x = Cx y) : x = y := by
  have h2 := congrArg MechMenu.outcome h
  ext p
  have h3 := congrFun h2 (fun _ => p)
  simp only [Cx] at h3
  by_cases h4 : p ∈ x <;> by_cases h5 : p ∈ y <;> simp_all
  · norm_num at h3
  · norm_num at h3

/-- the large sets of menus -/
def Big (A : Set T.{u}) : Prop :=
  ∃ D : Set R.{u}, D.Countable ∧ ∀ x : Set R.{u}, x.Countable → D ⊆ x → Cx x ∈ A

theorem Big.not_compl {A : Set T.{u}} (h : Big A) : ¬ Big Aᶜ := by
  rintro ⟨D', hD', h'⟩
  obtain ⟨D, hD, h⟩ := h
  exact h' _ (hD.union hD') Set.subset_union_right (h _ (hD.union hD') Set.subset_union_left)

theorem Big.mono {A B : Set T.{u}} (h : Big A) (hAB : A ⊆ B) : Big B := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, fun x hx hx' => hAB (h x hx hx')⟩

theorem Big.iInter {A : ℕ → Set T.{u}} (h : ∀ n, Big (A n)) : Big (⋂ n, A n) := by
  choose D hD h using h
  refine ⟨⋃ n, D n, Set.countable_iUnion hD, fun x hx hx' => Set.mem_iInter.2 fun n => ?_⟩
  exact h n x hx ((Set.subset_iUnion D n).trans hx')

def ms : MeasurableSpace T.{u} where
  MeasurableSet' A := Big A ∨ Big Aᶜ
  measurableSet_empty := Or.inr ⟨∅, Set.countable_empty, by simp⟩
  measurableSet_compl A h := by
    rcases h with h | h
    · right; rwa [compl_compl]
    · left; exact h
  measurableSet_iUnion A h := by
    by_cases h2 : ∃ n, Big (A n)
    · obtain ⟨n, hn⟩ := h2
      exact Or.inl (hn.mono (Set.subset_iUnion A n))
    · push Not at h2
      right
      rw [Set.compl_iUnion]
      exact Big.iInter fun n => (h n).resolve_left (h2 n)

attribute [local instance] ms

theorem ms_iff {A : Set T.{u}} : MeasurableSet A ↔ Big A ∨ Big Aᶜ := Iff.rfl

instance : MeasurableSingletonClass T.{u} where
  measurableSet_singleton C := by
    rw [ms_iff]; right
    by_cases h : ∃ x : Set R.{u}, x.Countable ∧ C = Cx x
    · obtain ⟨x, hx, rfl⟩ := h
      have : ∃ p : R.{u}, p ∉ x := by
        by_contra hcon
        push Not at hcon
        have h1 : x = Set.univ := Set.eq_univ_of_forall hcon
        rw [h1] at hx
        have h2 : Countable R.{u} := Set.countable_univ_iff.1 hx
        have h3 : Countable ℝ := Equiv.ulift.symm.injective.countable (β := R.{u})
        exact (not_countable (α := ℝ)) h3
      obtain ⟨p, hp⟩ := this
      refine ⟨{p}, Set.countable_singleton p, fun y hy hpy hc => ?_⟩
      have := Cx_inj (hc : Cx y = Cx x)
      subst this
      exact hp (hpy rfl)
    · refine ⟨∅, Set.countable_empty, fun y hy _ hc => h ⟨y, hy, (hc : Cx y = C).symm⟩⟩

open Classical in
noncomputable def m01 : Measure T.{u} :=
  Measure.ofMeasurable (fun A _ => if Big A then 1 else 0)
    (by
      have : ¬ Big (∅ : Set T.{u}) := by
        rintro ⟨D, hD, h⟩; exact h D hD subset_rfl
      simp [this])
    (by
      intro A hA hd
      by_cases h : ∃ n, Big (A n)
      · obtain ⟨n, hn⟩ := h
        rw [if_pos (hn.mono (Set.subset_iUnion A n)), tsum_eq_single n, if_pos hn]
        intro m hm
        rw [if_neg]
        intro hm2
        exact hn.not_compl (hm2.mono (Set.subset_compl_iff_disjoint_right.2 (hd hm)))
      · push Not at h
        rw [if_neg]
        · simp [h]
        · intro h2
          refine h2.not_compl ?_
          rw [Set.compl_iUnion]
          exact Big.iInter fun n => ((ms_iff.1 (hA n)).resolve_left (h n)))

theorem m01_apply {A : Set T.{u}} (hA : MeasurableSet A) [Decidable (Big A)] :
    m01 A = if Big A then 1 else 0 := by
  rw [m01, Measure.ofMeasurable_apply A hA]; congr

instance : IsProbabilityMeasure m01.{u} := ⟨by
  classical
  rw [m01_apply MeasurableSet.univ, if_pos]
  exact ⟨∅, Set.countable_empty, by simp⟩⟩

theorem ae_big {p : T.{u} → Prop} (h : Big {C | p C}) : ∀ᵐ C ∂m01.{u}, p C := by
  classical
  have hm : MeasurableSet {C | p C} := Or.inl h
  show m01 {C | p C}ᶜ = 0
  rw [m01_apply hm.compl, if_neg h.not_compl]

noncomputable def ν : Measure R.{u} := (volume.restrict (Set.Icc (0:ℝ) 1)).map ULift.up

instance : IsProbabilityMeasure ν.{u} := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map measurable_up.aemeasurable

theorem ν_countable {x : Set R.{u}} (hx : x.Countable) : ν x = 0 := by
  rw [ν, Measure.map_apply measurable_up hx.measurableSet]
  exact (hx.preimage ULift.up_injective).measure_zero _

theorem mdiag : Measurable (fun (x : R.{u}) => (fun _ : Unit => x)) :=
  measurable_pi_lambda _ fun _ => measurable_id

noncomputable def ν' : Measure (Unit → R.{u}) := ν.map (fun x _ => x)

instance : IsProbabilityMeasure ν'.{u} := Measure.isProbabilityMeasure_map mdiag.aemeasurable

theorem ν'_ae {x : Set R.{u}} (hx : x.Countable) : ∀ᵐ θ ∂ν'.{u}, θ () ∉ x := by
  have hms : MeasurableSet {θ : Unit → R.{u} | θ () ∉ x} :=
    (measurable_pi_apply (X := fun _ : Unit => R.{u}) ()) hx.measurableSet.compl
  rw [ν', ae_map_iff mdiag.aemeasurable hms]
  show ν {y | y ∉ x}ᶜ = 0
  have : {y | y ∉ x}ᶜ = x := by ext; simp
  rw [this]; exact ν_countable hx

noncomputable def E : MultiEnvironment Unit PUnit.{u+1} (fun _ => R.{u}) R.{u} :=
  ⟨Kernel.const _ ν', fun _ => Kernel.deterministic (fun x _ => x) mdiag,
    fun x _ => x.down, fun _ _ _ => 0, ⟨0⟩⟩

theorem opt_ne (x : Set R.{u}) : Cx x ≠ optOutMech ⟨0⟩ := by
  intro h
  have := congrFun (congrArg MechMenu.actions h) ()
  exact (Set.univ_nonempty (α := R.{u})).ne_empty this

open Classical in
noncomputable def g (p : T.{u} × R.{u}) : R.{u} ⊕ Unit :=
  if p.1 = optOutMech ⟨0⟩ then Sum.inr () else Sum.inl p.2

theorem hg : Measurable g.{u} := by
  classical
  refine Measurable.ite ?_ measurable_const (measurable_inl.comp measurable_snd)
  exact measurable_fst (measurableSet_singleton (optOutMech ⟨0⟩ : T.{u}))

noncomputable def P : MultiProfile Unit PUnit.{u+1} (fun _ => R.{u}) (fun _ => R.{u}) R.{u} :=
  ⟨fun _ => m01, fun _ => Kernel.deterministic g hg⟩

theorem moveLaw_eq (C : T.{u}) (θ : Unit → R.{u}) :
    moveLaw P C θ = Measure.dirac (fun j => g (C, θ j)) := by
  unfold moveLaw
  have : (fun j => P.σ j (C, θ j)) = fun j => Measure.dirac (g (C, θ j)) := by
    funext j; exact Kernel.deterministic_apply hg _
  rw [this]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  rw [Measure.dirac_apply' _ (hs _)]
  simp only [Set.indicator, Set.mem_pi, Set.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => h _ trivial, fun h i _ => by cases i; exact h⟩

theorem play_Cx (x : Set R.{u}) (θ : Unit → R.{u}) [Decidable (θ () ∈ x)] :
    (Cx x).play ⟨0⟩ (fun j => g (Cx x, θ j)) = if θ () ∈ x then ⟨-1⟩ else ⟨1⟩ := by
  have : (fun j : Unit => g (Cx x, θ j)) = fun j => Sum.inl (θ j) := by
    funext j; simp [g, opt_ne x]
  rw [this]
  unfold MechMenu.play
  have h0 : ∀ i : Unit, ((fun j : Unit => (Sum.inl (θ j) : R.{u} ⊕ Unit)) i).isLeft := fun _ => rfl
  rw [dif_pos h0]
  simp only [Sum.getLeft_inl, Cx]
  congr

theorem play_opt (b : Unit → R.{u} ⊕ Unit) :
    (optOutMech ⟨0⟩ : T.{u}).play ⟨0⟩ b = ⟨0⟩ := by
  unfold MechMenu.play optOutMech; split_ifs <;> rfl

def 𝒞 : Set T.{u} := {C | ∃ x : Set R.{u}, x.Countable ∧ C = Cx x}

theorem inner (C : T.{u}) (θ : Unit → R.{u}) (θ₁ : PUnit.{u+1}) :
    ∫ a, E.u₁ (C.play E.o a) θ₁ ∂(moveLaw P C θ) = (C.play ⟨0⟩ (fun j => g (C, θ j))).down := by
  rw [moveLaw_eq, integral_dirac]; rfl

theorem inner_Cx {x : Set R.{u}} (hx : x.Countable) (θ₁ : PUnit.{u+1}) :
    (fun θ => ∫ a, E.u₁ ((Cx x).play E.o a) θ₁ ∂(moveLaw P (Cx x) θ)) =ᵐ[ν'] fun _ => (1:ℝ) := by
  classical
  filter_upwards [ν'_ae hx] with θ hθ
  rw [inner, play_Cx, if_neg hθ]

theorem inner_opt (θ₁ : PUnit.{u+1}) :
    (fun θ => ∫ a, E.u₁ ((optOutMech ⟨0⟩ : T.{u}).play E.o a) θ₁ ∂(moveLaw P (optOutMech ⟨0⟩) θ)) =
      fun _ => (0:ℝ) := by
  funext θ; rw [inner, play_opt]

theorem val_Cx {x : Set R.{u}} (hx : x.Countable) (θ₁ : PUnit.{u+1}) :
    delegateValueMulti E P θ₁ (Cx x) = 1 := by
  unfold delegateValueMulti
  have : E.κ₁ θ₁ = ν'.{u} := Kernel.const_apply _ _
  rw [this, integral_congr_ae (inner_Cx hx θ₁)]; simp

theorem val_opt (θ₁ : PUnit.{u+1}) :
    delegateValueMulti E P θ₁ (optOutMech ⟨0⟩) = 0 := by
  unfold delegateValueMulti
  rw [inner_opt]; simp

theorem pbe : IsPBEMulti E 𝒞 P.{u} := by
  refine ⟨fun _ => (inferInstance : IsProbabilityMeasure m01),
    fun _ => Kernel.isMarkovKernel_deterministic hg, ?_, ?_⟩
  · intro C hC i θi
    have hz : ∀ b, agentValueMulti E P C i θi b = 0 := by
      intro b; simp [agentValueMulti, E]
    refine ⟨fun b _ => ?_, ?_⟩
    · simp [AgentValueMultiWellDefined, E]
    · have : P.σ i (C, θi) = Measure.dirac (g (C, θi)) := Kernel.deterministic_apply hg _
      rw [this, ae_dirac_eq]
      simp only [Filter.eventually_pure, hz, le_refl, implies_true, and_true]
      rcases hC with h | ⟨x, hx, rfl⟩
      · right; have h' : C = optOutMech ⟨0⟩ := h
        simp [g, h']
      · left; exact ⟨θi, trivial, by simp [g, opt_ne x]⟩
  · intro θ₁
    refine ⟨?_, ?_⟩
    · intro C hC
      refine ⟨Filter.Eventually.of_forall fun θ => ?_, ?_⟩
      · rw [moveLaw_eq]; exact integrable_dirac (by simp)
      · have hκ : E.κ₁ θ₁ = ν'.{u} := Kernel.const_apply _ _
        rw [hκ]
        rcases hC with h | ⟨x, hx, rfl⟩
        · have h' : C = optOutMech ⟨0⟩ := h
          rw [h', inner_opt]; exact integrable_const _
        · exact (integrable_const (1:ℝ)).congr (inner_Cx hx θ₁).symm
    · refine ae_big ⟨∅, Set.countable_empty, fun x hx _ => ⟨Or.inr ⟨x, hx, rfl⟩, ?_⟩⟩
      rw [val_Cx hx]
      rintro C' (h | ⟨y, hy, rfl⟩)
      · have h' : C' = optOutMech ⟨0⟩ := h
        rw [h', val_opt]; norm_num
      · rw [val_Cx hy]

theorem impl : ImplementableMulti E.{u} (fun _ => (⟨-1⟩ : R.{u})) Set.univ := by
  classical
  refine ⟨fun _ => R.{u}, inferInstance, ms, inferInstance, 𝒞, P, ?_, pbe, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Measurable.ite ((measurable_pi_apply (X := fun _ : Unit => R.{u}) ()) hx.measurableSet) measurable_const
      measurable_const
  · intro θ _
    refine ae_big ⟨{θ.2 ()}, Set.countable_singleton _, fun x hx hx' => ?_⟩
    show ∀ᵐ a ∂(moveLaw P (Cx x) θ.2), _
    rw [moveLaw_eq, ae_dirac_eq]
    simp only [Filter.eventually_pure]
    exact (play_Cx x θ.2).trans (if_pos (hx' rfl))

theorem msnd {A : Type*} [MeasurableSpace A] : Measurable (Prod.snd : A × R.{u} → R.{u}) :=
  measurable_snd

theorem comap_det {A : Type*} [mA : MeasurableSpace A] :
    ((Kernel.deterministic (fun (x : R.{u}) (_ : Unit) => x) mdiag).comap
        (Prod.snd : A × R.{u} → R.{u}) (msnd (A := A)) : Kernel (A × R.{u}) (Unit → R.{u})) =
        (Kernel.deterministic (fun p : A × R.{u} => fun _ : Unit => p.2)
          (mdiag.comp (msnd (A := A))) : Kernel (A × R.{u}) (Unit → R.{u})) := by
  ext p s hs
  rw [Kernel.comap_apply, Kernel.deterministic_apply, Kernel.deterministic_apply]

end DC3

open DC3 in
theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Θ₁ : Type} {Θ : ι → Type}
    {X : Type} [MeasurableSpace Θ₁] [StandardBorelSpace Θ₁] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, StandardBorelSpace (Θ i)] [MeasurableSpace X] [StandardBorelSpace X]
    (μo : Measure (Θ₁ × ((i : ι) → Θ i))) [IsProbabilityMeasure μo]
    (κ₁ : Kernel Θ₁ ((i : ι) → Θ i)) [IsMarkovKernel κ₁] (hκ₁ : μo.fst ⊗ₘ κ₁ = μo)
    (κ : (i : ι) → Kernel (Θ i) ((j : ι) → Θ j)) [∀ i, IsMarkovKernel (κ i)]
    (hAKM : ∀ i : ι,
      (μo.map (fun θ => (θ.1, θ.2 i))) ⊗ₘ ((κ i).comap Prod.snd measurable_snd) =
        μo.map (fun θ => ((θ.1, θ.2 i), θ.2)))
    (u₁ : X → Θ₁ → ℝ) (u : (i : ι) → X → Θ i → ℝ)
    (hu₁ : Measurable (fun p : X × Θ₁ => u₁ p.1 p.2))
    (hu : ∀ i, Measurable (fun p : X × Θ i => u i p.1 p.2))
    (o : X) (Y : Θ₁ × ((i : ι) → Θ i) → X) (hY : Measurable Y),
    ImplementableMulti (⟨κ₁, κ, u₁, u, o⟩ : MultiEnvironment ι Θ₁ Θ X) Y Set.univ ↔
      DelegateBICIIRMulti κ₁ u₁ Y o ∧ AgentsDSICDEPIRD κ u Y o) := by
  intro H
  let μo : Measure (PUnit.{1} × (Unit → R.{0})) := (Measure.dirac PUnit.unit).prod ν'
  have h1 : μo.fst ⊗ₘ (Kernel.const PUnit.{1} ν'.{0}) = μo := by
    rw [Measure.compProd_const, Measure.fst_prod]
  have h2 : ∀ i : Unit, (μo.map (fun θ => (θ.1, θ.2 i))) ⊗ₘ
      ((Kernel.deterministic (fun (x : R.{0}) (_ : Unit) => x) mdiag).comap
        (Prod.snd : PUnit.{1} × R.{0} → R.{0}) (msnd (A := PUnit.{1}))) =
        μo.map (fun θ => ((θ.1, θ.2 i), θ.2)) := by
    intro i
    have h3 := comap_det (A := PUnit.{1})
    have h4 : Measurable (fun θ : PUnit.{1} × (Unit → R.{0}) => (θ.1, θ.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply (X := fun _ : Unit => R.{0}) i).comp measurable_snd)
    have : IsProbabilityMeasure (μo.map (fun θ => (θ.1, θ.2 i))) :=
      Measure.isProbabilityMeasure_map h4.aemeasurable
    rw [h3, Measure.compProd_deterministic]
    refine (Measure.map_map (g := fun a : PUnit.{1} × R.{0} => (a, fun _ : Unit => a.2))
      (measurable_id.prodMk (mdiag.comp (msnd (A := PUnit.{1})))) h4).trans ?_
    rfl
  have h := (H μo (Kernel.const PUnit.{1} ν'.{0}) h1
    (fun _ : Unit => Kernel.deterministic (fun (x : R.{0}) (_ : Unit) => x) mdiag) h2
    (fun (x : R.{0}) _ => x.down) (fun _ _ _ => 0) (measurable_down.comp measurable_fst)
    (fun _ => measurable_const) (⟨0⟩ : R.{0}) (fun _ => (⟨-1⟩ : R.{0})) measurable_const).1 impl
  have h5 := (h.1 PUnit.unit PUnit.unit).2.2
  simp at h5
  norm_num at h5

