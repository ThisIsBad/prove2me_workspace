import Mathlib
import Definitions.Def_DelegatedContracting_Model
import Definitions.Def_DelegatedContracting_Interdependent

set_option linter.all false

open MeasureTheory ProbabilityTheory DelegatedContracting

namespace DCaux

variable {Θ₁ Θ₂ X : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace X]

theorem ae_eq_of_one {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] (m : Measure Z)
    [IsProbabilityMeasure m] (z : Z) (h : m {z} = 1) : ∀ᵐ x ∂m, x = z := by
  have h2 : m ({z} : Set Z)ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton z) (measure_ne_top _ _), h, measure_univ]; simp
  exact h2

theorem integral_of_one {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] (m : Measure Z)
    [IsProbabilityMeasure m] (z : Z) (h : ∀ᵐ x ∂m, x = z) (f : Z → ℝ) : ∫ x, f x ∂m = f z := by
  have : (fun x => f x) =ᵐ[m] fun _ => f z := by
    filter_upwards [h] with x hx; rw [hx]
  rw [integral_congr_ae this]; simp

/-- Necessity: incentive constraints from an equilibrium. -/
theorem only_if [StandardBorelSpace X] [MeasurableSpace (Menu X)]
    [MeasurableSingletonClass (Menu X)]
    (E : Environment Θ₁ Θ₂ X) [IsMarkovKernel E.κ] (𝒞 : Set (Menu X)) (F : Set X)
    (hF : ∀ C ∈ 𝒞, Menu.toSet C ⊆ F) (P : Profile Θ₁ Θ₂ X)
    (hP : IsPBE E 𝒞 P) (Y : Θ₁ × Θ₂ → X) (hY : Measurable Y) (hI : ImplementsOn P Y Set.univ)
    (V : X → Θ₂ → ℝ) (hV : ∀ C θ₂ x, agentValue E P C θ₂ x = V x θ₂) :
    (∀ θ₁ θ₂ θ₂', V (Y (θ₁, θ₂')) θ₂ ≤ V (Y (θ₁, θ₂)) θ₂ ∧ V E.o θ₂ ≤ V (Y (θ₁, θ₂)) θ₂) ∧
    (∀ θ, Y θ ∈ insert E.o F) ∧ DelegateBICIIR E.κ E.u₁ Y E.o := by
  obtain ⟨h1, h2, h3, hA, hD⟩ := hP
  have := h2
  have key0 : ∀ θ₁ θ₂, ∀ᵐ C ∂(P.σ₁ θ₁), Y (θ₁, θ₂) ∈ available E.o C ∧
      ∀ x' ∈ available E.o C, V x' θ₂ ≤ V (Y (θ₁, θ₂)) θ₂ := by
    intro θ₁ θ₂
    filter_upwards [hI (θ₁, θ₂) trivial, (hD θ₁).2] with C hC hC2
    have ha := (hA C hC2.1 θ₂).2
    have hb := ae_eq_of_one _ _ hC
    obtain ⟨x, hx, hx2⟩ := (ha.and hb).exists
    subst hx2
    refine ⟨hx.1, fun x' hx' => ?_⟩
    have := hx.2 x' hx'
    rwa [hV, hV] at this
  refine ⟨?_, ?_, ?_⟩
  · intro θ₁ θ₂ θ₂'
    have := h1 θ₁
    obtain ⟨C, hC, hC'⟩ := ((key0 θ₁ θ₂).and (key0 θ₁ θ₂')).exists
    exact ⟨hC.2 _ hC'.1, hC.2 _ (Set.mem_insert _ _)⟩
  · rintro ⟨θ₁, θ₂⟩
    have := h1 θ₁
    obtain ⟨C, hC, hC'⟩ := ((key0 θ₁ θ₂).and (hD θ₁).2).exists
    rcases hC.1 with h | h
    · exact Or.inl h
    · rcases hC'.1 with h' | h'
      · subst h'; exact Or.inl h
      · exact Or.inr (hF C h' h)
  · have key1 : ∀ θ₁ θ₁', ∀ᵐ C ∂(P.σ₁ θ₁'), ∀ᵐ θ₂ ∂(E.κ θ₁), P.σ₂ (C, θ₂) {Y (θ₁', θ₂)} = 1 := by
      intro θ₁ θ₁'
      have := h1 θ₁'
      have hm : Measurable (fun p : Menu X × Θ₂ => P.σ₂ p {Y (θ₁', p.2)}) := by
        have hs : MeasurableSet {q : (Menu X × Θ₂) × X | q.2 = Y (θ₁', q.1.2)} :=
          measurableSet_eq_fun measurable_snd
            (hY.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
        exact Kernel.measurable_kernel_prodMk_left hs
      have hms : MeasurableSet {p : Menu X × Θ₂ | P.σ₂ p {Y (θ₁', p.2)} = 1} :=
        hm (measurableSet_singleton 1)
      have : ∀ᵐ p ∂((P.σ₁ θ₁').prod (E.κ θ₁)), P.σ₂ p {Y (θ₁', p.2)} = 1 := by
        have h4 : ∀ᵐ p ∂((E.κ θ₁).prod (P.σ₁ θ₁')), P.σ₂ p.swap {Y (θ₁', p.1)} = 1 := by
          rw [Measure.ae_prod_iff_ae_ae (p := fun p : Θ₂ × Menu X => P.σ₂ p.swap {Y (θ₁', p.1)} = 1)
            (measurable_swap hms)]
          exact Filter.Eventually.of_forall fun θ₂ => hI (θ₁', θ₂) trivial
        rw [← Measure.prod_swap]
        exact (ae_map_iff measurable_swap.aemeasurable hms).2 h4
      exact Measure.ae_ae_of_ae_prod this
    have key2 : ∀ θ₁ θ₁', ∀ᵐ C ∂(P.σ₁ θ₁'), Integrable (fun θ₂ => E.u₁ (Y (θ₁', θ₂)) θ₁ θ₂) (E.κ θ₁)
        ∧ delegateValue E P θ₁ C = ∫ θ₂, E.u₁ (Y (θ₁', θ₂)) θ₁ θ₂ ∂(E.κ θ₁) := by
      intro θ₁ θ₁'
      filter_upwards [key1 θ₁ θ₁', (hD θ₁').2] with C hC hC2
      have he : (fun θ₂ => ∫ x, E.u₁ x θ₁ θ₂ ∂(P.σ₂ (C, θ₂))) =ᵐ[E.κ θ₁]
          fun θ₂ => E.u₁ (Y (θ₁', θ₂)) θ₁ θ₂ := by
        filter_upwards [hC] with θ₂ h
        exact integral_of_one _ _ (ae_eq_of_one _ _ h) _
      exact ⟨((hD θ₁).1 C hC2.1).2.congr he, integral_congr_ae he⟩
    have hopt : optOutMenu E.o ∈ admissible 𝒞 E.o := Set.mem_insert _ _
    have key3 : ∀ θ₁, (fun θ₂ => ∫ x, E.u₁ x θ₁ θ₂ ∂(P.σ₂ (optOutMenu E.o, θ₂))) =
        fun θ₂ => E.u₁ E.o θ₁ θ₂ := by
      intro θ₁; funext θ₂
      apply integral_of_one
      filter_upwards [(hA _ hopt θ₂).2] with x hx
      rcases hx.1 with h | h
      · exact h
      · exact h
    intro θ₁ θ₁'
    have := h1 θ₁
    have := h1 θ₁'
    obtain ⟨C, hC, hCo⟩ := ((key2 θ₁ θ₁).and (hD θ₁).2).exists
    obtain ⟨C', hC', hCo'⟩ := ((key2 θ₁ θ₁').and (hD θ₁').2).exists
    refine ⟨hC'.1, ?_, ?_, ?_⟩
    · have := ((hD θ₁).1 _ hopt).2
      rwa [key3 θ₁] at this
    · rw [← hC'.2, ← hC.2]; exact hCo.2 _ hCo'.1
    · have h5 := hCo.2 _ hopt
      rw [hC.2] at h5
      refine le_trans (le_of_eq ?_) h5
      unfold delegateValue; rw [key3 θ₁]

/-- Sufficiency: the separating equilibrium. -/
theorem if_dir [MeasurableSingletonClass X] [MeasurableSpace (Menu X)]
    [MeasurableSingletonClass (Menu X)]
    (E : Environment Θ₁ Θ₂ X) (Y : Θ₁ × Θ₂ → X) (hY : Measurable Y)
    (V : X → Θ₂ → ℝ) (μ : Menu X → Θ₂ → Measure Θ₁) (hμ : ∀ C θ₂, IsProbabilityMeasure (μ C θ₂))
    (hint : ∀ C θ₂ x, Integrable (fun θ₁' => E.u₂ x θ₁' θ₂) (μ C θ₂))
    (hV : ∀ C θ₂ x, ∫ θ₁', E.u₂ x θ₁' θ₂ ∂(μ C θ₂) = V x θ₂)
    (M : Θ₁ → Menu X) (t : Menu X → Θ₁) (ht : Measurable t)
    (hne : ∀ θ₁, (Menu.toSet (M θ₁)).Nonempty)
    (hmem : ∀ θ₁ θ₂, Y (θ₁, θ₂) ∈ available E.o (M θ₁))
    (hbest : ∀ θ₁ θ₂, ∀ z ∈ Menu.toSet (M θ₁), V z θ₂ ≤ V (Y (θ₁, θ₂)) θ₂)
    (hrec : ∀ θ₁ θ₂, Y (t (M θ₁), θ₂) = Y (θ₁, θ₂))
    (hIR : ∀ θ₁ θ₂, V E.o θ₂ ≤ V (Y (θ₁, θ₂)) θ₂)
    (hB : DelegateBICIIR E.κ E.u₁ Y E.o) :
    ∃ P : Profile Θ₁ Θ₂ X, IsPBE E (Set.range M) P ∧ ImplementsOn P Y Set.univ ∧ P.μ = μ ∧
      ∀ θ, outcomeLaw P θ = Measure.dirac (Y θ) := by
  classical
  let f : Menu X × Θ₂ → X := fun p => if p.1 = optOutMenu E.o then E.o else Y (t p.1, p.2)
  have hf : Measurable f := by
    refine Measurable.ite ?_ measurable_const
      (hY.comp ((ht.comp measurable_fst).prodMk measurable_snd))
    exact measurable_fst (measurableSet_singleton (optOutMenu E.o))
  have hfM : ∀ θ₁ θ₂, f (M θ₁, θ₂) = Y (θ₁, θ₂) := by
    intro θ₁ θ₂
    by_cases h : M θ₁ = optOutMenu E.o
    · have h1 := hmem θ₁ θ₂
      rw [h] at h1
      have h2 : Y (θ₁, θ₂) = E.o := by rcases h1 with h | h <;> exact h
      simp only [f, h, if_true, h2]
    · simp only [f, h, if_false]; exact hrec _ _
  have hfo : ∀ θ₂, f (optOutMenu E.o, θ₂) = E.o := fun θ₂ => by simp [f]
  let P : Profile Θ₁ Θ₂ X := ⟨fun θ₁ => Measure.dirac (M θ₁), Kernel.deterministic f hf, μ⟩
  have hσ : ∀ p, P.σ₂ p = Measure.dirac (f p) := fun p => Kernel.deterministic_apply hf p
  have hval : ∀ C θ₂ x, agentValue E P C θ₂ x = V x θ₂ := fun C θ₂ x => hV C θ₂ x
  have hin : ∀ (g : X → ℝ) p, Integrable g (P.σ₂ p) := by
    intro g p; rw [hσ]; exact integrable_dirac (by simp)
  have hii : ∀ (g : X → ℝ) p, ∫ x, g x ∂(P.σ₂ p) = g (f p) := by
    intro g p; rw [hσ]; exact integral_dirac _ _
  have hdM : ∀ θ₁ θ₁', delegateValue E P θ₁ (M θ₁') = ∫ θ₂, E.u₁ (Y (θ₁', θ₂)) θ₁ θ₂ ∂(E.κ θ₁) := by
    intro θ₁ θ₁'; unfold delegateValue; simp only [hii, hfM]
  have hdo : ∀ θ₁, delegateValue E P θ₁ (optOutMenu E.o) = ∫ θ₂, E.u₁ E.o θ₁ θ₂ ∂(E.κ θ₁) := by
    intro θ₁; unfold delegateValue; simp only [hii, hfo]
  refine ⟨P, ⟨fun θ₁ => Measure.dirac.isProbabilityMeasure, Kernel.isMarkovKernel_deterministic hf,
    hμ, ?_, ?_⟩, ?_, rfl, ?_⟩
  · intro C hC θ₂
    refine ⟨fun x _ => hint C θ₂ x, ?_⟩
    rw [hσ, ae_dirac_eq]
    simp only [Filter.eventually_pure, hval]
    rcases hC with h | ⟨θ₁, rfl⟩
    · subst h
      rw [hfo]
      refine ⟨Or.inl rfl, ?_⟩
      rintro x' (h | h)
      · rw [h]
      · rw [show x' = E.o from h]
    · rw [hfM]
      refine ⟨hmem θ₁ θ₂, ?_⟩
      rintro x' (h | h)
      · rw [h]; exact hIR θ₁ θ₂
      · exact hbest θ₁ θ₂ x' h
  · intro θ₁
    refine ⟨?_, ?_⟩
    · intro C hC
      refine ⟨Filter.Eventually.of_forall fun θ₂ => hin _ _, ?_⟩
      simp only [hii]
      rcases hC with h | ⟨θ₁', rfl⟩
      · subst h; simp only [hfo]; exact (hB θ₁ θ₁).2.1
      · simp only [hfM]; exact (hB θ₁ θ₁').1
    · show ∀ᵐ C ∂(Measure.dirac (M θ₁)), _
      rw [ae_dirac_eq]
      simp only [Filter.eventually_pure]
      refine ⟨Or.inr ⟨θ₁, rfl⟩, ?_⟩
      rintro C' (h | ⟨θ₁', rfl⟩)
      · subst h; rw [hdM, hdo]; exact (hB θ₁ θ₁).2.2.2
      · rw [hdM, hdM]; exact (hB θ₁ θ₁').2.2.1
  · rintro ⟨θ₁, θ₂⟩ _
    show ∀ᵐ C ∂(Measure.dirac (M θ₁)), _
    rw [ae_dirac_eq]
    simp only [Filter.eventually_pure]
    rw [hσ, hfM]; simp
  · rintro ⟨θ₁, θ₂⟩
    unfold outcomeLaw
    show (Measure.dirac (M θ₁)).bind (fun C => P.σ₂ (C, θ₂)) = _
    rw [Measure.dirac_bind (f := fun C => P.σ₂ (C, θ₂))
      (P.σ₂.measurable.comp (measurable_id.prodMk measurable_const))]
    show P.σ₂ (M θ₁, θ₂) = _
    rw [hσ, hfM]

end DCaux


open DelegatedContracting MeasureTheory ProbabilityTheory

theorem solution {Θ₁c Θ₁p Θ₂c Θ₂p X : Type*}
    [MeasurableSpace Θ₁c] [StandardBorelSpace Θ₁c] [MeasurableSpace Θ₁p] [StandardBorelSpace Θ₁p]
    [MeasurableSpace Θ₂c] [StandardBorelSpace Θ₂c] [MeasurableSpace Θ₂p] [StandardBorelSpace Θ₂p]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace (Menu X)] [MeasurableSingletonClass (Menu X)]
    (μo : Measure ((Θ₁c × Θ₁p) × (Θ₂c × Θ₂p))) [IsProbabilityMeasure μo]
    (κ : Kernel (Θ₁c × Θ₁p) (Θ₂c × Θ₂p)) [IsMarkovKernel κ] (hκ : μo.fst ⊗ₘ κ = μo)
    (w₁ : X → Θ₁c × Θ₁p → Θ₂c → ℝ) (w₂ : X → Θ₂c × Θ₂p → Θ₁c → ℝ)
    (hw₁ : Measurable (fun p : X × (Θ₁c × Θ₁p) × Θ₂c => w₁ p.1 p.2.1 p.2.2))
    (hw₂ : Measurable (fun p : X × (Θ₂c × Θ₂p) × Θ₁c => w₂ p.1 p.2.1 p.2.2))
    (ω : Θ₂c × Θ₂p → Θ₁c) (hω : Measurable ω) (hNI : ∀ᵐ θ ∂μo, θ.1.1 = ω θ.2)
    (o : X) (Y : (Θ₁c × Θ₁p) × (Θ₂c × Θ₂p) → X) (hY : Measurable Y) :
    (ImplementableUnderNI (Environment.nested κ w₁ w₂ o) ω Y Set.univ →
        DelegateBICIIR κ (Environment.nested κ w₁ w₂ o).u₁ Y o ∧
          AgentDSICEPIR (agentPayoffNI w₂ ω) Y o) ∧
    (MenusSeparable (agentPayoffNI w₂ ω) Y o →
        DelegateBICIIR κ (Environment.nested κ w₁ w₂ o).u₁ Y o →
        AgentDSICEPIR (agentPayoffNI w₂ ω) Y o →
        ImplementableUnderNI (Environment.nested κ w₁ w₂ o) ω Y Set.univ) := by
  haveI : IsMarkovKernel (Environment.nested κ w₁ w₂ o).κ := ‹IsMarkovKernel κ›
  constructor
  · rintro ⟨𝒞, P, _, hP, hBe, hI⟩
    haveI := hP.2.2.1
    have h := DCaux.only_if (Environment.nested κ w₁ w₂ o) 𝒞 Set.univ
      (fun _ _ => Set.subset_univ _) P hP Y hY hI (fun x θ₂ => w₂ x θ₂ (ω θ₂)) (by
        intro C θ₂ x
        unfold agentValue
        have : (fun θ₁' => (Environment.nested κ w₁ w₂ o).u₂ x θ₁' θ₂) =ᵐ[P.μ C θ₂]
            fun _ => w₂ x θ₂ (ω θ₂) := by
          filter_upwards [hBe C θ₂] with θ₁' h
          show w₂ x θ₂ θ₁'.1 = _
          rw [h]
        rw [integral_congr_ae this]; simp)
    exact ⟨h.2.2, h.1⟩
  · rintro ⟨M, t, ht, hM⟩ hB hA
    obtain ⟨⟨⟨_, p0⟩, _⟩⟩ := nonempty_of_isProbabilityMeasure μo
    obtain ⟨P, hP, hI, hμ, _⟩ := DCaux.if_dir (Environment.nested κ w₁ w₂ o) Y hY
      (fun x θ₂ => w₂ x θ₂ (ω θ₂)) (fun _ θ₂ => Measure.dirac (ω θ₂, p0))
      (fun _ _ => Measure.dirac.isProbabilityMeasure)
      (fun _ _ _ => integrable_dirac (by simp)) (fun _ _ _ => integral_dirac _ _)
      M t ht (fun θ₁ => (hM θ₁).1) (fun θ₁ θ₂ => ((hM θ₁).2 θ₂).1)
      (fun θ₁ θ₂ => ((hM θ₁).2 θ₂).2.1) (fun θ₁ θ₂ => ((hM θ₁).2 θ₂).2.2)
      (fun θ₁ θ₂ => (hA θ₁ θ₂ θ₂).2) hB
    refine ⟨Set.range M, P, ?_, hP, ?_, hI⟩
    · rintro _ ⟨θ₁, rfl⟩; exact (hM θ₁).1
    · intro C θ₂
      rw [hμ, ae_dirac_eq]; exact rfl

