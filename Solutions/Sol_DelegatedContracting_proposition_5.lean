import Mathlib
import Definitions.Def_DelegatedContracting_Efficiency

set_option linter.all false

namespace DCaux
open MeasureTheory ProbabilityTheory DelegatedContracting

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

set_option linter.all false
open MeasureTheory Set DelegatedContracting

namespace DCana

/-- subgradient inequality ⇒ envelope formula -/
theorem env {a b : ℝ} (hab : a ≤ b) {U g : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x + (y - x) * g x ≤ U y) :
    MonotoneOn g (Icc a b) ∧ IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = U b - U a := by
  have hm : MonotoneOn g (Icc a b) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with h1 | h1
    · rw [h1]
    · have h2 := h x hx y hy
      have h3 := h y hy x hx
      have : (y - x) * g x ≤ (y - x) * g y := by nlinarith
      exact le_of_mul_le_mul_left this (sub_pos.2 h1)
  have hi : IntervalIntegrable g volume a b := by
    apply MonotoneOn.intervalIntegrable; rwa [uIcc_of_le hab]
  refine ⟨hm, hi, ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hc : ContinuousOn U (Icc a b) := by
    let K : ℝ := max |g a| |g b|
    have hK : ∀ x ∈ Icc a b, |g x| ≤ K := by
      intro x hx
      have h1 := hm ha hx hx.1
      have h2 := hm hx hb hx.2
      rw [abs_le]
      constructor
      · have := neg_abs_le (g a); have := le_max_left |g a| |g b|; linarith
      · have := le_abs_self (g b); have := le_max_right |g a| |g b|; linarith
    have hl : LipschitzOnWith (Real.toNNReal K) U (Icc a b) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK a ha)
      rw [Real.coe_toNNReal _ hK0, Real.dist_eq, Real.dist_eq]
      have h1 := h x hx y hy
      have h2 := h y hy x hx
      have h3 := abs_le.1 (hK x hx)
      have h4 := abs_le.1 (hK y hy)
      rcases le_total x y with h5 | h5
      · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
        rw [abs_le]; constructor <;> nlinarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
        rw [abs_le]; constructor <;> nlinarith
    exact hl.continuousOn
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le U g hab
    (s := {x ∈ Icc a b | ¬ ContinuousWithinAt g (Icc a b) x})
    hm.countable_not_continuousWithinAt hc ?_ hi
  rintro x ⟨hx, hxs⟩
  have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hgc : ContinuousAt g x := by
    have : ContinuousWithinAt g (Icc a b) x := by
      by_contra hcon; exact hxs ⟨hx', hcon⟩
    exact this.continuousAt (Icc_mem_nhds hx.1 hx.2)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  have h1 : ∀ᶠ y in nhds x, |g y - g x| < c := by
    have := Metric.tendsto_nhds.1 hgc c hc0
    simpa [Real.dist_eq] using this
  filter_upwards [h1, Icc_mem_nhds hx.1 hx.2] with y hy hyI
  have h2 := h x hx' y hyI
  have h3 := h y hyI x hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h4 : |U y - U x - (y - x) * g x| ≤ |(y - x) * (g y - g x)| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ U y - U x - (y - x) * g x)]
    refine le_trans ?_ (le_abs_self _); linarith
  refine h4.trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)

variable (ν : Measure unitInterval) [IsProbabilityMeasure ν]

theorem cdf_mono : Monotone (cdf ν) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun θ (h : (θ:ℝ) ≤ x) => h.trans hxy)

theorem cdf_nonneg (x : ℝ) : 0 ≤ cdf ν x := ENNReal.toReal_nonneg

theorem cdf_le_one (x : ℝ) : cdf ν x ≤ 1 := by
  have : (ν {θ : unitInterval | (θ : ℝ) ≤ x}) ≤ 1 := prob_le_one
  exact ENNReal.toReal_mono ENNReal.one_ne_top this

theorem cdf_one : cdf ν 1 = 1 := by
  unfold cdf
  have : {θ : unitInterval | (θ : ℝ) ≤ 1} = univ := eq_univ_of_forall fun θ => θ.2.2
  rw [this]; simp

/-- what we need from a density -/
structure Good : Prop where
  zero : cdf ν 0 = 0
  cont : ContinuousOn (cdf ν) (Icc 0 1)

variable {ν}

theorem good_of_density {f : ℝ → ℝ} (hf : HasDensity ν f) : Good ν := by
  refine ⟨?_, ?_⟩
  · rw [hf.2 0 (by simp)]; simp
  · have hi : IntervalIntegrable f volume 0 1 := by
      by_contra hcon
      have h1 := hf.2 1 (by simp)
      rw [intervalIntegral.integral_undef hcon, cdf_one] at h1
      norm_num at h1
    have hc := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc)
    rw [uIcc_of_le zero_le_one] at hc
    exact hc.congr fun x hx => hf.2 x hx

theorem Good.noAtom (hg : Good ν) (x : unitInterval) : ν {x} = 0 := by
  by_contra hne
  have hpos : 0 < (ν {x}).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
  set ε := (ν {x}).toReal with hε
  have hlt : ∀ y : ℝ, y < x → cdf ν y + ε ≤ cdf ν x := by
    intro y hy
    unfold cdf
    rw [hε, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union _ (measurableSet_singleton x)]
    · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      rintro θ (h | h)
      · exact (le_of_lt (lt_of_le_of_lt h hy))
      · rw [mem_singleton_iff.1 h]; exact le_refl (x:ℝ)
    · rw [disjoint_singleton_right]
      intro h; exact absurd (h : (x:ℝ) ≤ y) (not_le.2 hy)
  have h0 : ε ≤ cdf ν x := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro θ h; rw [mem_singleton_iff.1 h]; exact le_refl (x:ℝ)
  have hiv := intermediate_value_Icc (f := cdf ν) x.2.1
    (hg.cont.mono (Icc_subset_Icc_right x.2.2))
  obtain ⟨y, hy, hy2⟩ := hiv (show cdf ν x - ε / 2 ∈ _ by rw [hg.zero]; constructor <;> linarith)
  rcases eq_or_lt_of_le hy.2 with h | h
  · rw [h] at hy2; linarith
  · have := hlt y h; linarith

theorem Good.ae_ne (hg : Good ν) (x : unitInterval) : ∀ᵐ θ ∂ν, θ ≠ x := by
  show ν {θ | θ ≠ x}ᶜ = 0
  have : {θ | θ ≠ x}ᶜ = ({x} : Set unitInterval) := by ext; simp
  rw [this]; exact hg.noAtom x

/-- `∫ 1(θ<x) = F x` -/
theorem Good.int_lt (hg : Good ν) (x : unitInterval) :
    Integrable (fun θ : unitInterval => if θ < x then (1:ℝ) else 0) ν ∧
    ∫ θ, (if θ < x then (1:ℝ) else 0) ∂ν = cdf ν x := by
  have hms : MeasurableSet {θ : unitInterval | θ < x} := measurableSet_Iio
  have h1 : (fun θ : unitInterval => if θ < x then (1:ℝ) else 0) =
      indicator {θ | θ < x} (fun _ => (1:ℝ)) := by
    funext θ; simp [indicator]
  rw [h1]
  refine ⟨(integrable_const _).indicator hms, ?_⟩
  rw [integral_indicator hms]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
  unfold cdf
  congr 1
  apply measure_congr
  filter_upwards [hg.ae_ne x] with θ hθ
  exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hθ⟩

theorem cdf_ii (a b : ℝ) : IntervalIntegrable (cdf ν) volume a b := (cdf_mono ν).intervalIntegrable

theorem icdf_sub (x y : ℝ) :
    integralCdf ν x + (y - x) * cdf ν x ≤ integralCdf ν y := by
  have h1 : integralCdf ν y - integralCdf ν x = ∫ v in x..y, cdf ν v := by
    unfold integralCdf
    rw [intervalIntegral.integral_interval_sub_left (cdf_ii _ _) (cdf_ii _ _)]
  have h2 : (y - x) * cdf ν x ≤ ∫ v in x..y, cdf ν v := by
    rcases le_total x y with h | h
    · have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => cdf ν x) h
        intervalIntegrable_const (cdf_ii (ν := ν) x y) (fun v hv => cdf_mono ν hv.1)
      simpa using this
    · have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => cdf ν x) h
        (cdf_ii (ν := ν) y x) intervalIntegrable_const (fun v hv => cdf_mono ν hv.2)
      rw [intervalIntegral.integral_symm]
      simp at this; linarith
  linarith

theorem icdf_zero : integralCdf ν 0 = 0 := by simp [integralCdf]

theorem icdf_cont : Continuous (integralCdf ν) :=
  intervalIntegral.continuous_primitive (fun _ _ => cdf_ii _ _) 0

/-- Fubini for `∫ (∫₀ˣ h) dν` -/
theorem fub {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ} (hK : ∀ x, |h x| ≤ K) :
    ∫ x, (∫ v in (0:ℝ)..(x:ℝ), h v) ∂ν = ∫ v in (0:ℝ)..1, h v * (1 - cdf ν v) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let G : unitInterval → ℝ → ℝ := fun x v => if v ≤ x then h v else 0
  have hGm : Measurable (fun p : unitInterval × ℝ => G p.1 p.2) := by
    refine Measurable.ite ?_ (hh.comp measurable_snd) measurable_const
    exact measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst)
  have hGi : Integrable (fun p : unitInterval × ℝ => G p.1 p.2)
      (ν.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    refine Integrable.mono' (integrable_const K) hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    show ‖(if p.2 ≤ p.1 then h p.2 else 0)‖ ≤ K
    split_ifs
    · exact hK _
    · simpa using hK0
  have hL : ∀ x : unitInterval, ∫ v in (0:ℝ)..(x:ℝ), h v = ∫ v in Ioc (0:ℝ) 1, G x v := by
    intro x
    rw [intervalIntegral.integral_of_le x.2.1]
    have : (fun v => G x v) = indicator (Iic (x:ℝ)) h := by
      funext v; simp [G, indicator]
    rw [this, setIntegral_indicator measurableSet_Iic]
    congr 2
    ext v; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans x.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  simp_rw [hL]
  rw [integral_integral_swap (f := G) hGi, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hcount : {v : ℝ | ν {θ : unitInterval | (θ:ℝ) = v} ≠ 0}.Countable := by
    have h1 := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν)
      (As := fun v : ℝ => {θ : unitInterval | (θ:ℝ) = v})
      (fun v => measurable_subtype_coe (measurableSet_singleton v))
      (by
        intro a b hab
        rw [Function.onFun, Set.disjoint_left]
        intro θ h1 h2
        exact hab ((h1 : (θ:ℝ) = a).symm.trans h2))
    refine h1.mono fun v hv => pos_iff_ne_zero.2 hv
  have h2 : ∀ᵐ v : ℝ, ν {θ : unitInterval | (θ:ℝ) = v} = 0 := by
    have := hcount.measure_zero (volume : Measure ℝ)
    filter_upwards [compl_mem_ae_iff.2 this] with v hv
    simpa using hv
  filter_upwards [h2] with v hv _
  have h3 : (fun x : unitInterval => G x v) =ᵐ[ν]
      fun x => h v * (1 - indicator {θ : unitInterval | (θ:ℝ) ≤ v} (fun _ => (1:ℝ)) x) := by
    have : ∀ᵐ x : unitInterval ∂ν, (x:ℝ) ≠ v := by
      show ν {x : unitInterval | (x:ℝ) ≠ v}ᶜ = 0
      convert hv using 2; ext; simp
    filter_upwards [this] with x hx
    simp only [G, indicator, mem_setOf_eq]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_neg (not_le.2 h), if_pos h.le]; ring
    · rw [if_pos h.le, if_neg (not_le.2 h)]; ring
  have hms : MeasurableSet {θ : unitInterval | (θ:ℝ) ≤ v} :=
    measurable_subtype_coe measurableSet_Iic
  rw [integral_congr_ae h3, integral_const_mul, integral_sub (integrable_const _)
    ((integrable_const _).indicator hms), integral_indicator hms]
  simp [cdf, measureReal_def]

theorem mean_eq : mean ν = 1 - integralCdf ν 1 := by
  have h := fub (ν := ν) (h := fun _ => 1) measurable_const (K := 1) (by simp)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_mul] at h
  unfold mean
  rw [h, intervalIntegral.integral_sub intervalIntegrable_const (cdf_ii _ _)]
  simp [integralCdf]

theorem int_icdf (ν' : Measure unitInterval) [IsProbabilityMeasure ν'] :
    ∫ x, integralCdf ν (x:ℝ) ∂ν' = (1 - mean ν) - ∫ v in (0:ℝ)..1, cdf ν v * cdf ν' v := by
  have h := fub (ν := ν') (h := cdf ν) (cdf_mono ν).measurable (K := 1)
    (fun x => abs_le.2 ⟨by linarith [cdf_nonneg ν x], cdf_le_one ν x⟩)
  have h1 : (fun v => cdf ν v * (1 - cdf ν' v)) = fun v => cdf ν v - cdf ν v * cdf ν' v := by
    funext v; ring
  have h2 : IntervalIntegrable (fun v => cdf ν v * cdf ν' v) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    intro x _ y _ hxy
    exact mul_le_mul (cdf_mono ν hxy) (cdf_mono ν' hxy) (cdf_nonneg _ _) (cdf_nonneg _ _)
  rw [h1, intervalIntegral.integral_sub (cdf_ii _ _) h2] at h
  unfold integralCdf
  rw [h, mean_eq]; simp [integralCdf]

theorem mean_mem : mean ν ∈ Icc (0:ℝ) 1 := by
  rw [mean_eq]
  have h1 := icdf_sub (ν := ν) 1 0
  have h2 := icdf_sub (ν := ν) 0 1
  rw [icdf_zero] at h1 h2
  have := cdf_nonneg ν 0
  have := cdf_one ν
  constructor <;> nlinarith

end DCana

namespace DCeff
open DCana

abbrev I := unitInterval
abbrev X4 := ℝ × ℝ × ℝ × ℝ

theorem env_u₁ (ν : Measure I) (rd ra : ℝ) (x : X4) (a b : I) :
    (delegationEnv ν rd ra).u₁ x a b = (a:ℝ) * qD x - tD x := rfl
theorem env_u₂ (ν : Measure I) (rd ra : ℝ) (x : X4) (a b : I) :
    (delegationEnv ν rd ra).u₂ x a b = (b:ℝ) * qA x - tA x := rfl
theorem env_κ (ν : Measure I) (rd ra : ℝ) (a : I) :
    (delegationEnv ν rd ra).κ a = ν := ProbabilityTheory.Kernel.const_apply _ _
theorem env_o (ν : Measure I) (rd ra : ℝ) :
    (delegationEnv ν rd ra).o = (rd, ra, 0, 0) := rfl

/-- a closure argument: `r t ≤ c` for `t ∈ (θ,x)` implies `r x ≤ c` -/
theorem clos_left {r c a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, r * t ≤ c) : r * b ≤ c := by
  have h1 : IsClosed {t : ℝ | r * t ≤ c} := isClosed_le (by fun_prop) continuous_const
  have h2 : closure (Ioo a b) ⊆ {t : ℝ | r * t ≤ c} := closure_minimal h h1
  rw [closure_Ioo hab.ne] at h2
  exact h2 (right_mem_Icc.2 hab.le)

theorem clos_right {r c a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, r * t ≤ c) : r * a ≤ c := by
  have h1 : IsClosed {t : ℝ | r * t ≤ c} := isClosed_le (by fun_prop) continuous_const
  have h2 : closure (Ioo a b) ⊆ {t : ℝ | r * t ≤ c} := closure_minimal h h1
  rw [closure_Ioo hab.ne] at h2
  exact h2 (left_mem_Icc.2 hab.le)

theorem nec {ν : Measure I} [IsProbabilityMeasure ν] (hg : Good ν) (rd ra : ℝ) (F : Set X4)
    (Y : I × I → X4) (hY : Measurable Y) (hE : IsEfficientSCF Y)
    (hI : @ImplementableWithin I I X4 _ _ _ ⊤ (delegationEnv ν rd ra) F Y Set.univ) :
    ∃ U : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, U x + (y - x) * cdf ν x ≤ U y) ∧
      (∀ x ∈ Icc (0:ℝ) 1, rd * x ≤ U x) ∧
      (∀ x : I, Integrable (fun θ => tD (Y (x, θ))) ν ∧
        ∫ θ, tD (Y (x, θ)) ∂ν = x * cdf ν x - U x) ∧
      (∀ x θ : I, θ ≠ x → tA (Y (x, θ)) ≤ (x:ℝ) - x * (if θ < x then 1 else 0) - ra * x) ∧
      ∀ θ, Y θ ∈ insert (rd, ra, 0, 0) F := by
  letI : MeasurableSpace (Menu X4) := ⊤
  haveI : MeasurableSingletonClass (Menu X4) := ⟨fun _ => trivial⟩
  obtain ⟨𝒞, P, h𝒞, hF, hP, hImp⟩ := hI
  haveI := hP.2.2.1
  haveI : ProbabilityTheory.IsMarkovKernel (delegationEnv ν rd ra).κ :=
    ⟨fun a => by rw [env_κ]; infer_instance⟩
  obtain ⟨hA, hF', hB⟩ := DCaux.only_if (delegationEnv ν rd ra) 𝒞 F hF P hP Y hY hImp
    (fun x b => (b:ℝ) * qA x - tA x) (by
      intro C θ₂ x
      unfold agentValue
      simp only [env_u₂]
      simp)
  have hq : ∀ x : I, (fun θ => qD (Y (x, θ))) =ᵐ[ν] fun θ => if θ < x then (1:ℝ) else 0 := by
    intro x
    filter_upwards [hg.ae_ne x] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [if_pos h]; exact ((hE (x, θ)).1 h).1
    · rw [if_neg (not_lt.2 h.le)]; exact ((hE (x, θ)).2.1 h).1
  have hqi : ∀ x : I, Integrable (fun θ => qD (Y (x, θ))) ν ∧ ∫ θ, qD (Y (x, θ)) ∂ν = cdf ν x :=
    fun x => ⟨(hg.int_lt x).1.congr (hq x).symm, (integral_congr_ae (hq x)).trans (hg.int_lt x).2⟩
  have hB' : ∀ x y : I, Integrable (fun θ => (x:ℝ) * qD (Y (y, θ)) - tD (Y (y, θ))) ν ∧
      ∫ θ, ((x:ℝ) * qD (Y (y, θ)) - tD (Y (y, θ))) ∂ν ≤
        ∫ θ, ((x:ℝ) * qD (Y (x, θ)) - tD (Y (x, θ))) ∂ν ∧
      (x:ℝ) * rd ≤ ∫ θ, ((x:ℝ) * qD (Y (x, θ)) - tD (Y (x, θ))) ∂ν := by
    intro x y
    obtain ⟨h1, h2, h3, h4⟩ := hB x y
    rw [env_κ] at h1 h2 h3 h4
    refine ⟨h1, h3, ?_⟩
    simp only [env_u₁, env_o] at h4
    simpa [qD, tD] using h4
  have hti : ∀ x : I, Integrable (fun θ => tD (Y (x, θ))) ν := by
    intro x
    have := ((hqi x).1.const_mul (x:ℝ)).sub (hB' x x).1
    refine this.congr (Filter.Eventually.of_forall fun θ => ?_)
    simp
  have hval : ∀ x y : I, ∫ θ, ((x:ℝ) * qD (Y (y, θ)) - tD (Y (y, θ))) ∂ν =
      x * cdf ν y - ∫ θ, tD (Y (y, θ)) ∂ν := by
    intro x y
    rw [integral_sub ((hqi y).1.const_mul _) (hti y), integral_const_mul, (hqi y).2]
  let U : ℝ → ℝ := fun r => ∫ θ, (((projIcc 0 1 zero_le_one r : I):ℝ) *
    qD (Y (projIcc 0 1 zero_le_one r, θ)) - tD (Y (projIcc 0 1 zero_le_one r, θ))) ∂ν
  have hU : ∀ x : I, U x = x * cdf ν x - ∫ θ, tD (Y (x, θ)) ∂ν := by
    intro x
    show ∫ θ, _ ∂ν = _
    rw [projIcc_val]; exact hval x x
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have h1 := (hB' ⟨y, hy⟩ ⟨x, hx⟩).2.1
    rw [hval, hval] at h1
    have h2 := hU ⟨x, hx⟩
    have h3 := hU ⟨y, hy⟩
    simp only at h1 h2 h3
    rw [h2, h3]; nlinarith
  · intro x hx
    have h1 := (hB' ⟨x, hx⟩ ⟨x, hx⟩).2.2
    rw [hval] at h1
    have h2 := hU ⟨x, hx⟩
    simp only at h1 h2
    rw [h2]; linarith
  · intro x
    exact ⟨hti x, by rw [hU]; ring⟩
  · intro x θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · rw [if_pos h]
      have hq0 : ∀ t : I, t < x → qA (Y (x, t)) = 0 := fun t ht => ((hE (x, t)).1 ht).2
      have h1 : ra * x ≤ - tA (Y (x, θ)) := by
        apply clos_left (a := θ) (b := x) h
        intro t ht
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨θ.2.1.trans ht.1.le, ht.2.le.trans x.2.2⟩
        have ht' : (⟨t, htI⟩ : I) < x := ht.2
        have h2 := (hA x ⟨t, htI⟩ ⟨t, htI⟩).2
        have h3 := (hA x θ ⟨t, htI⟩).1
        simp only [hq0 _ ht', hq0 _ h, env_o] at h2 h3
        simp only [qA, tA] at h2 h3 ⊢
        linarith
      linarith
    · rw [if_neg (not_lt.2 h.le)]
      have hq0 : ∀ t : I, x < t → qA (Y (x, t)) = 1 := fun t ht => ((hE (x, t)).2.1 ht).2
      have h1 : (ra - 1) * x ≤ - tA (Y (x, θ)) := by
        apply clos_right (a := x) (b := θ) h
        intro t ht
        have htI : t ∈ Icc (0:ℝ) 1 := ⟨x.2.1.trans ht.1.le, ht.2.le.trans θ.2.2⟩
        have ht' : x < (⟨t, htI⟩ : I) := ht.1
        have h2 := (hA x ⟨t, htI⟩ ⟨t, htI⟩).2
        have h3 := (hA x θ ⟨t, htI⟩).1
        simp only [hq0 _ ht', hq0 _ h, env_o] at h2 h3
        simp only [qA, tA] at h2 h3 ⊢
        linarith
      linarith
  · exact hF'

/-- the candidate outcome function -/
noncomputable def Yc (p q s : I → ℝ) (z : I × I) : X4 :=
  if z.2 < z.1 then (1, 0, p z.1, - s z.1) else (0, 1, q z.1, z.1 - s z.1)

theorem Yc_lt (p q s : I → ℝ) {x θ : I} (h : θ < x) : Yc p q s (x, θ) = (1, 0, p x, - s x) :=
  if_pos h
theorem Yc_ge (p q s : I → ℝ) {x θ : I} (h : ¬ θ < x) : Yc p q s (x, θ) = (0, 1, q x, x - s x) :=
  if_neg h

noncomputable def Mc (p q s : I → ℝ) (x : I) : Menu X4 :=
  Menu.ofSet {(1, 0, p x, - s x), (0, 1, q x, (x:ℝ) - s x), (0, 0, -(2 + (x:ℝ)), 2 + (x:ℝ))}

theorem mem_Mc {p q s : I → ℝ} {x : I} {z : X4} : z ∈ Menu.toSet (Mc p q s x) ↔
    z = (1, 0, p x, - s x) ∨ z = (0, 1, q x, (x:ℝ) - s x) ∨
      z = (0, 0, -(2 + (x:ℝ)), 2 + (x:ℝ)) := Iff.rfl

theorem Mc_inj (p q s : I → ℝ) : Function.Injective (Mc p q s) := by
  intro x y h
  have h1 : ((0, 0, -(2 + (x:ℝ)), 2 + (x:ℝ)) : X4) ∈ Menu.toSet (Mc p q s y) := by
    rw [← h]; exact mem_Mc.2 (Or.inr (Or.inr rfl))
  rcases mem_Mc.1 h1 with h2 | h2 | h2
  · simp at h2
  · simp at h2
  · simp only [Prod.mk.injEq, true_and] at h2
    exact Subtype.ext (by linarith [h2.2])

theorem suf {ν : Measure I} [IsProbabilityMeasure ν] (hg : Good ν) (rd ra U0 : ℝ)
    (h0 : 0 ≤ ra) (h1 : ra ≤ 1) (F : Set X4)
    (p q s : I → ℝ) (hp : Measurable p) (hq : Measurable q) (hs : Measurable s)
    (hF : ∀ x : I, ((1, 0, p x, - s x) : X4) ∈ F ∧ ((0, 1, q x, (x:ℝ) - s x) : X4) ∈ F ∧
      ((0, 0, -(2 + (x:ℝ)), 2 + (x:ℝ)) : X4) ∈ F)
    (hsr : ∀ x : I, ra * x ≤ s x)
    (hT : ∀ x : I, p x * cdf ν x + q x * (1 - cdf ν x) = x * cdf ν x - U0 - integralCdf ν x)
    (hIR : ∀ x : I, rd * x ≤ U0 + integralCdf ν x) :
    Measurable (Yc p q s) ∧ IsEfficientSCF (Yc p q s) ∧
    @ImplementableWithin I I X4 _ _ _ ⊤ (delegationEnv ν rd ra) F (Yc p q s) Set.univ := by
  letI : MeasurableSpace (Menu X4) := ⊤
  haveI : MeasurableSingletonClass (Menu X4) := ⟨fun _ => trivial⟩
  have hYm : Measurable (Yc p q s) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ ?_
    · exact measurable_const.prodMk (measurable_const.prodMk
        ((hp.comp measurable_fst).prodMk (hs.comp measurable_fst).neg))
    · exact measurable_const.prodMk (measurable_const.prodMk ((hq.comp measurable_fst).prodMk
        ((measurable_subtype_coe.comp measurable_fst).sub (hs.comp measurable_fst))))
  refine ⟨hYm, ?_, ?_⟩
  · rintro ⟨x, θ⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h' : θ < x := h
      rw [Yc_lt _ _ _ h']; exact ⟨rfl, rfl⟩
    · have h' : ¬ θ < x := not_lt.2 (le_of_lt h)
      rw [Yc_ge _ _ _ h']; exact ⟨rfl, rfl⟩
    · have h' : ¬ θ < x := not_lt.2 (Subtype.coe_le_coe.1 (le_of_eq h))
      rw [Yc_ge _ _ _ h']; simp [qD, qA]
  -- values
  have hval : ∀ x y : I, (fun θ => (x:ℝ) * qD (Yc p q s (y, θ)) - tD (Yc p q s (y, θ))) =
      fun θ => (x - p y + q y) * (if θ < y then (1:ℝ) else 0) - q y := by
    intro x y; funext θ
    by_cases h : θ < y
    · rw [Yc_lt _ _ _ h, if_pos h]; simp only [qD, tD]; ring
    · rw [Yc_ge _ _ _ h, if_neg h]; simp only [qD, tD]; ring
  have hint : ∀ x y : I,
      Integrable (fun θ => (x:ℝ) * qD (Yc p q s (y, θ)) - tD (Yc p q s (y, θ))) ν := by
    intro x y; rw [hval]
    exact ((hg.int_lt y).1.const_mul _).sub (integrable_const _)
  have hv2 : ∀ x y : I, ∫ θ, ((x:ℝ) * qD (Yc p q s (y, θ)) - tD (Yc p q s (y, θ))) ∂ν =
      U0 + integralCdf ν y + (x - y) * cdf ν y := by
    intro x y; rw [hval, integral_sub ((hg.int_lt y).1.const_mul _) (integrable_const _),
      integral_const_mul, (hg.int_lt y).2]
    have := hT y
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hB : DelegateBICIIR (delegationEnv ν rd ra).κ (delegationEnv ν rd ra).u₁ (Yc p q s)
      (delegationEnv ν rd ra).o := by
    intro x y
    rw [env_κ]
    simp only [env_u₁]
    refine ⟨hint x y, integrable_const _, ?_, ?_⟩
    · rw [hv2, hv2]
      have := icdf_sub (ν := ν) y x
      linarith
    · rw [hv2, env_o]
      have := hIR x
      simp [qD, tD]; linarith
  have hag : ∀ x θ : I, (ra * θ ≤ (θ:ℝ) * qA (Yc p q s (x, θ)) - tA (Yc p q s (x, θ))) ∧
      s x ≤ (θ:ℝ) * qA (Yc p q s (x, θ)) - tA (Yc p q s (x, θ)) ∧
      θ - x + s x ≤ (θ:ℝ) * qA (Yc p q s (x, θ)) - tA (Yc p q s (x, θ)) := by
    intro x θ
    have h2 := hsr x
    by_cases h : θ < x
    · have h' : (θ:ℝ) < x := h
      rw [Yc_lt _ _ _ h]; simp only [qA, tA]
      refine ⟨by nlinarith, by linarith, by linarith⟩
    · have h' : (x:ℝ) ≤ θ := not_lt.1 h
      rw [Yc_ge _ _ _ h]; simp only [qA, tA]
      refine ⟨by nlinarith, by linarith, by linarith⟩
  classical
  obtain ⟨P, hP, hImp, _, _⟩ := DCaux.if_dir (delegationEnv ν rd ra) (Yc p q s) hYm
    (fun x b => (b:ℝ) * qA x - tA x) (fun _ _ => ν) (fun _ _ => inferInstance)
    (fun _ _ _ => integrable_const _)
    (fun C θ₂ x => by simp only [env_u₂]; simp)
    (Mc p q s) (Function.invFun (Mc p q s)) measurable_from_top
    (fun x => ⟨_, mem_Mc.2 (Or.inl rfl)⟩)
    (fun x θ => by
      by_cases h : θ < x
      · rw [Yc_lt _ _ _ h]; exact Or.inr (mem_Mc.2 (Or.inl rfl))
      · rw [Yc_ge _ _ _ h]; exact Or.inr (mem_Mc.2 (Or.inr (Or.inl rfl))))
    (fun x θ z hz => by
      obtain ⟨h2, h3, h4⟩ := hag x θ
      rcases mem_Mc.1 hz with h | h | h
      · rw [h]; simp only [qA, tA] at h3 ⊢; linarith
      · rw [h]; simp only [qA, tA] at h4 ⊢; linarith
      · rw [h]; simp only [qA, tA] at h2 ⊢
        have := x.2.1; have := θ.2.1; nlinarith)
    (fun x θ => by rw [Function.leftInverse_invFun (Mc_inj p q s)])
    (fun x θ => by
      have := (hag x θ).1
      rw [env_o]; simp only [qA, tA] at this ⊢; linarith) hB
  refine ⟨range (Mc p q s), P, ?_, ?_, hP, hImp⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨_, mem_Mc.2 (Or.inl rfl)⟩
  · rintro _ ⟨x, rfl⟩ z hz
    obtain ⟨h2, h3, h4⟩ := hF x
    rcases mem_Mc.1 hz with h | h | h <;> rw [h] <;> assumption

/-- Proposition 3 -/
theorem prop3 {ν : Measure I} [IsProbabilityMeasure ν] (hg : Good ν) (hs : HasFullSupport ν)
    (rd ra : ℝ) (hrd : 0 ≤ rd) (hra : 0 ≤ ra) (hr : rd + ra ≤ 1) :
    EfficientlyImplementable ν rd ra budgetBalanced ↔ rd = 0 ∧ ra ≤ mean ν := by
  constructor
  · rintro ⟨Y, hY, hE, hI⟩
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := nec hg rd ra _ Y hY hE hI
    have hbb : ∀ θ, tD (Y θ) = - tA (Y θ) := by
      intro θ
      rcases h5 θ with h | h
      · rw [h]; simp [tD, tA]
      · linarith [h.2]
    have h6 : ∀ x : I, U x ≤ x - ra * x := by
      intro x
      obtain ⟨h7, h8⟩ := h3 x
      have h9 : ∫ θ, (-(x:ℝ) + ra * x + x * (if θ < x then 1 else 0)) ∂ν ≤
          ∫ θ, tD (Y (x, θ)) ∂ν := by
        refine integral_mono_ae ((integrable_const _).add ((hg.int_lt x).1.const_mul _)) h7 ?_
        filter_upwards [hg.ae_ne x] with θ hθ
        have := h4 x θ hθ
        simp only [hbb]
        linarith
      rw [integral_add (integrable_const _) ((hg.int_lt x).1.const_mul _), integral_const_mul,
        (hg.int_lt x).2, h8] at h9
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h9
      linarith
    have hU0 : U 0 = 0 := by
      have a := h6 0; have b := h2 0 (by simp)
      simp at a b; linarith
    have hUx : ∀ x ∈ Icc (0:ℝ) 1, U x = integralCdf ν x := by
      intro x hx
      have := (env hx.1 (U := U) (g := cdf ν) (fun a ha b hb =>
        h1 a ⟨ha.1, ha.2.trans hx.2⟩ b ⟨hb.1, hb.2.trans hx.2⟩)).2.2
      rw [hU0, sub_zero] at this; exact this.symm
    constructor
    · by_contra hne
      have hpos : 0 < rd := lt_of_le_of_ne hrd (Ne.symm hne)
      have hle : ∀ x ∈ Ioc (0:ℝ) 1, rd ≤ cdf ν x := by
        intro x hx
        have a := h2 x ⟨hx.1.le, hx.2⟩
        rw [hUx x ⟨hx.1.le, hx.2⟩] at a
        have b := icdf_sub (ν := ν) x 0
        rw [icdf_zero] at b
        have : rd * x ≤ cdf ν x * x := by linarith
        exact le_of_mul_le_mul_right this hx.1
      have hiv := intermediate_value_Icc zero_le_one hg.cont
      rw [hg.zero, cdf_one] at hiv
      obtain ⟨x, hx, hx2⟩ := hiv (show min (rd/2) 1 ∈ _ from ⟨by positivity, min_le_right _ _⟩)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [hg.zero] at hx2
        have : 0 < min (rd/2) 1 := by positivity
        linarith
      have := hle x ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
      have := min_le_left (rd/2) 1
      linarith
    · have a := h6 1
      have b := hUx 1 (by simp)
      rw [mean_eq]
      simp at a; linarith
  · rintro ⟨h1, h2⟩
    subst h1
    let s : I → ℝ := fun x => x - integralCdf ν x
    have hsm : Measurable s :=
      measurable_subtype_coe.sub (icdf_cont.measurable.comp measurable_subtype_coe)
    obtain ⟨a, b, c⟩ := suf hg 0 ra 0 hra (by linarith) budgetBalanced s (fun x => s x - x) s hsm
      (hsm.sub measurable_subtype_coe) hsm (by
        intro x
        refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩ <;>
          norm_num [qD, qA, tD, tA]) (by
        intro x
        -- concavity of x - IF x
        show ra * x ≤ x - integralCdf ν x
        have a := icdf_sub (ν := ν) x 0
        have b := icdf_sub (ν := ν) x 1
        rw [icdf_zero] at a
        rw [mean_eq] at h2
        have h3 := x.2.1; have h4 := x.2.2
        have c : integralCdf ν x ≤ x * integralCdf ν 1 := by nlinarith
        nlinarith) (by
        intro x; simp only [s]; ring) (by
        intro x
        have a := icdf_sub (ν := ν) 0 x
        rw [icdf_zero, hg.zero] at a; linarith)
    exact ⟨_, a, b, c⟩

/-- the minimal expected subsidy -/
theorem min_formula {νa νd : Measure I} [IsProbabilityMeasure νa] [IsProbabilityMeasure νd]
    (hg : Good νa) (rd ra : ℝ) (h0 : 0 ≤ ra) (h1 : ra ≤ 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1)
    (hmax : ∀ z ∈ Icc (0:ℝ) 1, rd * z - integralCdf νa z ≤ rd * y - integralCdf νa y) :
    minExpectedSubsidy νd νa rd ra =
      (rd * y - integralCdf νa y) + ∫ x, integralCdf νa (x:ℝ) ∂νd - (1 - ra) * mean νd := by
  set V := rd * y - integralCdf νa y with hV
  have hIi : Integrable (fun x : I => integralCdf νa (x:ℝ)) νd := by
    have hm : Measurable (fun x : I => integralCdf νa (x:ℝ)) :=
      icdf_cont.measurable.comp measurable_subtype_coe
    refine Integrable.mono' (integrable_const 1) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have a := icdf_sub (ν := νa) 0 x
    have b := icdf_sub (ν := νa) x 0
    rw [icdf_zero] at a b
    have c := cdf_nonneg νa 0; have d := cdf_le_one νa x
    have e := x.2.1; have f := x.2.2
    have g := cdf_nonneg νa x
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hxi : Integrable (fun x : I => (x:ℝ)) νd := by
    refine Integrable.mono' (integrable_const 1) measurable_subtype_coe.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [x.2.1, x.2.2]
  have hRi : Integrable (fun x : I => V + integralCdf νa x - (1 - ra) * (x:ℝ)) νd :=
    ((integrable_const V).add hIi).sub (hxi.const_mul _)
  have hR : ∫ x : I, (V + integralCdf νa x - (1 - ra) * (x:ℝ)) ∂νd =
      V + ∫ x, integralCdf νa (x:ℝ) ∂νd - (1 - ra) * mean νd := by
    have e1 : ∫ x : I, (V + integralCdf νa x - (1 - ra) * (x:ℝ)) ∂νd =
        ∫ x : I, (V + integralCdf νa x) ∂νd - ∫ x : I, (1 - ra) * (x:ℝ) ∂νd :=
      integral_sub ((integrable_const V).add hIi) (hxi.const_mul _)
    have e2 : ∫ x : I, (V + integralCdf νa x) ∂νd = ∫ x : I, V ∂νd + ∫ x : I, integralCdf νa x ∂νd :=
      integral_add (integrable_const V) hIi
    rw [e1, e2, integral_const_mul]
    simp [mean]
  rw [← hR]
  unfold minExpectedSubsidy
  apply IsLeast.csInf_eq
  constructor
  · -- attained
    let T : I → ℝ := fun x => x * cdf νa x - V - integralCdf νa x
    let s : I → ℝ := fun x => ra * x
    have hTm : Measurable T := ((measurable_subtype_coe.mul
      ((cdf_mono νa).measurable.comp measurable_subtype_coe)).sub measurable_const).sub
      (icdf_cont.measurable.comp measurable_subtype_coe)
    have hsm : Measurable s := measurable_subtype_coe.const_mul _
    obtain ⟨a, b, c⟩ := suf hg rd ra V h0 h1 feasibleAllocation T T s hTm hTm hsm (by
        intro x
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num [qD, qA, tD, tA])
        (fun x => le_rfl) (fun x => by simp only [T]; ring) (fun x => by
          have := hmax x x.2; linarith)
    have hsub : ∀ z : I × I, subsidy (Yc T T s z) =
        (- T z.1 + ra * z.1 - z.1) + z.1 * (if z.2 < z.1 then 1 else 0) := by
      rintro ⟨x, θ⟩
      by_cases h : θ < x
      · rw [Yc_lt _ _ _ h]; simp only [subsidy, tD, tA, s, if_pos h]; ring
      · rw [Yc_ge _ _ _ h]; simp only [subsidy, tD, tA, s, if_neg h]; ring
    have hsubi : Integrable (fun z => subsidy (Yc T T s z)) (νd.prod νa) := by
      have hm : Measurable (fun z => subsidy (Yc T T s z)) := by
        unfold subsidy tD tA
        exact ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp a))).add
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp a)))).neg
      refine Integrable.mono' (integrable_const (|V| + 5 + |ra|)) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [hsub]
      have e1 := z.1.2.1; have e2 := z.1.2.2
      have e3 := cdf_nonneg νa z.1; have e4 := cdf_le_one νa z.1
      have e5 : |integralCdf νa z.1| ≤ 1 := by
        have a := icdf_sub (ν := νa) 0 z.1
        have b := icdf_sub (ν := νa) z.1 0
        rw [icdf_zero] at a b
        have c := cdf_nonneg νa 0
        rw [abs_le]; constructor <;> nlinarith
      have e6 : |(z.1:ℝ) * cdf νa z.1| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg e1 e3)]; nlinarith
      have e7 : |ra * (z.1:ℝ)| ≤ |ra| := by
        rw [abs_mul, abs_of_nonneg e1]; nlinarith [abs_nonneg ra]
      have e8 : |(z.1:ℝ) * (if z.2 < z.1 then 1 else 0)| ≤ 1 := by
        rw [abs_of_nonneg (by split_ifs <;> linarith)]; split_ifs <;> linarith
      simp only [T, Real.norm_eq_abs]
      rw [abs_le] at *
      have f1 := neg_abs_le V; have f2 := le_abs_self V
      obtain ⟨e51, e52⟩ := e5; obtain ⟨e61, e62⟩ := e6
      obtain ⟨e71, e72⟩ := e7; obtain ⟨e81, e82⟩ := e8
      constructor <;> linarith
    refine ⟨Yc T T s, a, b, c, hsubi, ?_⟩
    rw [integral_prod _ hsubi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hsub]
    rw [integral_add (integrable_const _) ((hg.int_lt x).1.const_mul _), integral_const_mul,
      (hg.int_lt x).2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, T]
    ring
  · rintro _ ⟨Y, hY, hE, hI, hint, rfl⟩
    obtain ⟨U, h2, h3, h4, h5, _⟩ := nec hg rd ra _ Y hY hE hI
    rw [integral_prod _ hint]
    refine integral_mono_ae hRi hint.integral_prod_left ?_
    filter_upwards [hint.prod_right_ae] with x hx
    have hUx : U x = U 0 + integralCdf νa x := by
      have := (env x.2.1 (U := U) (g := cdf νa) (fun a ha b hb =>
        h2 a ⟨ha.1, ha.2.trans x.2.2⟩ b ⟨hb.1, hb.2.trans x.2.2⟩)).2.2
      unfold integralCdf; linarith
    have hU0 : V ≤ U 0 := by
      have a := h3 y hy
      have : U y = U 0 + integralCdf νa y := by
        have := (env hy.1 (U := U) (g := cdf νa) (fun a ha b hb =>
          h2 a ⟨ha.1, ha.2.trans hy.2⟩ b ⟨hb.1, hb.2.trans hy.2⟩)).2.2
        unfold integralCdf; linarith
      linarith
    obtain ⟨h7, h8⟩ := h4 x
    have h9 : ∫ θ, (- tD (Y (x, θ)) + ((-(x:ℝ) + ra * x) + x * (if θ < x then 1 else 0))) ∂νa ≤
        ∫ θ, subsidy (Y (x, θ)) ∂νa := by
      refine integral_mono_ae (h7.neg.add
        ((integrable_const _).add ((hg.int_lt x).1.const_mul _))) hx ?_
      filter_upwards [hg.ae_ne x] with θ hθ
      have := h5 x θ hθ
      simp only [subsidy, Pi.add_apply, Pi.neg_apply]
      linarith
    refine le_trans ?_ h9
    have e1 : ∫ θ, (- tD (Y (x, θ)) + ((-(x:ℝ) + ra * x) + x * (if θ < x then 1 else 0))) ∂νa =
        ∫ θ, - tD (Y (x, θ)) ∂νa + ∫ θ, ((-(x:ℝ) + ra * x) + x * (if θ < x then 1 else 0)) ∂νa :=
      integral_add h7.neg ((integrable_const _).add ((hg.int_lt x).1.const_mul _))
    rw [e1, integral_add (integrable_const _) ((hg.int_lt x).1.const_mul _), integral_const_mul,
      (hg.int_lt x).2, integral_neg, h8, hUx]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith

end DCeff

namespace DC5
open DelegatedContracting MeasureTheory Set DCana

theorem prim_convex {h : ℝ → ℝ} (hm : MonotoneOn h (Icc 0 1)) :
    ConvexOn ℝ (Icc 0 1) (fun x => ∫ t in (0:ℝ)..x, h t) := by
  have hii : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, IntervalIntegrable h volume x y := by
    intro x hx y hy
    apply MonotoneOn.intervalIntegrable
    exact hm.mono ((convex_Icc (0:ℝ) 1).ordConnected.uIcc_subset hx hy)
  apply convexOn_of_slope_mono_adjacent (convex_Icc 0 1)
  intro x y z hx hz hxy hyz
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  have e1 : (∫ t in (0:ℝ)..y, h t) - ∫ t in (0:ℝ)..x, h t = ∫ t in x..y, h t :=
    intervalIntegral.integral_interval_sub_left (hii _ h0 _ hy) (hii _ h0 _ hx)
  have e2 : (∫ t in (0:ℝ)..z, h t) - ∫ t in (0:ℝ)..y, h t = ∫ t in y..z, h t :=
    intervalIntegral.integral_interval_sub_left (hii _ h0 _ hz) (hii _ h0 _ hy)
  simp only [e1, e2]
  have a1 : ∫ t in x..y, h t ≤ (y - x) * h y := by
    have := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => h y) hxy.le
      (hii _ hx _ hy) intervalIntegrable_const
      (fun v hv => hm ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩ hy hv.2)
    simpa using this
  have a2 : (z - y) * h y ≤ ∫ t in y..z, h t := by
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => h y) hyz.le
      intervalIntegrable_const (hii _ hy _ hz)
      (fun v hv => hm hy ⟨hy.1.trans hv.1, hv.2.trans hz.2⟩ hv.1)
    simpa using this
  have b1 : (∫ t in x..y, h t) / (y - x) ≤ h y := by
    rw [div_le_iff₀ (sub_pos.2 hxy)]; linarith
  have b2 : h y ≤ (∫ t in y..z, h t) / (z - y) := by
    rw [le_div_iff₀ (sub_pos.2 hyz)]; linarith
  exact b1.trans b2

theorem conc {G : ℝ → ℝ} (hc : ConcaveOn ℝ (Icc 0 1) G)
    (hm : MonotoneOn G (Icc 0 1) ∨ AntitoneOn G (Icc 0 1)) {a : ℝ} (ha : 0 ≤ a) (ha2 : a < 1/2) :
    (1 - 2 * a) * ∫ x in (0:ℝ)..1, G x ≤ ∫ x in a..(1 - a), G x := by
  have hii : ∀ φ : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, φ x ∈ Icc (0:ℝ) 1) →
      (Monotone φ ∨ Antitone φ) → IntervalIntegrable (fun u => G (φ u)) volume 0 1 := by
    intro φ hφ hφm
    have key : MonotoneOn (fun u => G (φ u)) (uIcc 0 1) ∨ AntitoneOn (fun u => G (φ u)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      rcases hm with h | h <;> rcases hφm with h' | h'
      · exact Or.inl fun x hx y hy hxy => h (hφ x hx) (hφ y hy) (h' hxy)
      · exact Or.inr fun x hx y hy hxy => h (hφ y hy) (hφ x hx) (h' hxy)
      · exact Or.inr fun x hx y hy hxy => h (hφ x hx) (hφ y hy) (h' hxy)
      · exact Or.inl fun x hx y hy hxy => h (hφ y hy) (hφ x hx) (h' hxy)
    rcases key with h | h
    · exact h.intervalIntegrable
    · exact h.intervalIntegrable
  have hG : IntervalIntegrable G volume 0 1 := hii id (fun x hx => hx) (Or.inl monotone_id)
  have hGr : IntervalIntegrable (fun u => G (1 - u)) volume 0 1 :=
    hii (fun u => 1 - u) (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (Or.inr fun x y hxy => by simp only; linarith)
  have hl : 0 < 1 - 2 * a := by linarith
  have hGa : IntervalIntegrable (fun u => G (a + (1 - 2 * a) * u)) volume 0 1 :=
    hii (fun u => a + (1 - 2 * a) * u)
      (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
      (Or.inl fun x y hxy => by simp only; nlinarith)
  set m := ∫ x in (0:ℝ)..1, G x with hmdef
  have hhalf : m ≤ G (1/2) := by
    have e : ∫ u in (0:ℝ)..1, G (1 - u) = m := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => G u) 1]; simp [hmdef]
    have h1 := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun u => (1/2) * G u + (1/2) * G (1 - u)) (g := fun _ => G (1/2)) zero_le_one
      ((hG.const_mul _).add (hGr.const_mul _)) intervalIntegrable_const (fun u hu => by
        have := hc.2 hu (show 1 - u ∈ Icc (0:ℝ) 1 from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at this
        have h2 : (1/2) * u + (1/2) * (1 - u) = 1/2 := by ring
        rwa [h2] at this)
    rw [intervalIntegral.integral_add (hG.const_mul _) (hGr.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e] at h1
    simp at h1; linarith
  have h2 := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun u => (1 - 2 * a) * G u + 2 * a * G (1/2)) (g := fun u => G (a + (1 - 2 * a) * u))
      zero_le_one ((hG.const_mul _).add intervalIntegrable_const) hGa (fun u hu => by
        have := hc.2 hu (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
          hl.le (show (0:ℝ) ≤ 2 * a by linarith) (by ring)
        simp only [smul_eq_mul] at this
        have h2 : (1 - 2 * a) * u + 2 * a * (1/2) = a + (1 - 2 * a) * u := by ring
        rwa [h2] at this)
  rw [intervalIntegral.integral_add (hG.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul G hl.ne' a] at h2
  have e3 : a + (1 - 2 * a) * 0 = a := by ring
  have e4 : a + (1 - 2 * a) * 1 = 1 - a := by ring
  rw [e3, e4] at h2
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, smul_eq_mul] at h2
  have h5 : m ≤ (1 - 2 * a)⁻¹ * ∫ x in a..(1 - a), G x := by nlinarith
  rw [← div_eq_inv_mul, le_div_iff₀ hl] at h5
  linarith

end DC5

open DelegatedContracting MeasureTheory

theorem solution (ν : MeasureTheory.Measure unitInterval) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) (hf : HasDensity ν f) (hs : HasFullSupport ν)
    (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hpart : r₁ + r₂ = 1) :
    (MonotoneOn f (Set.Icc 0 1) → player1OptimalDelegate ν ν r₁ r₂) ∧
    (AntitoneOn f (Set.Icc 0 1) → player2OptimalDelegate ν ν r₁ r₂) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      minExpectedSubsidy ν ν (cdf ν (mean ν)) (1 - cdf ν (mean ν)) ≤
        minExpectedSubsidy ν ν r (1 - r)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      minExpectedSubsidy ν ν r (1 - r) ≤
          minExpectedSubsidy ν ν (cdf ν (mean ν)) (1 - cdf ν (mean ν)) →
        r = cdf ν (mean ν)) := by
  have hg := DCana.good_of_density hf
  have hex : ∀ r : ℝ, ∃ y : ℝ, r ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 ∧ cdf ν y = r := by
    intro r
    by_cases hr : r ∈ Set.Icc (0:ℝ) 1
    · have hiv := intermediate_value_Icc zero_le_one hg.cont
      rw [hg.zero, DCana.cdf_one] at hiv
      obtain ⟨y, hy, hy2⟩ := hiv hr
      exact ⟨y, fun _ => ⟨hy, hy2⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Q hQ using hex
  let V : ℝ → ℝ := fun r => r * Q r - integralCdf ν (Q r)
  have hV : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ z, r * z - integralCdf ν z ≤ V r := by
    intro r hr z
    have := DCana.icdf_sub (ν := ν) (Q r) z
    rw [(hQ r hr).2] at this
    simp only [V]; linarith
  have hVs : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1, V r + (r' - r) * Q r ≤ V r' := by
    intro r hr r' hr'
    have := hV r' hr' (Q r)
    simp only [V] at this ⊢; linarith
  set K := ∫ x, integralCdf ν (x:ℝ) ∂ν with hK
  have hmin : ∀ r ∈ Set.Icc (0:ℝ) 1, minExpectedSubsidy ν ν r (1 - r) = V r + K - r * mean ν := by
    intro r hr
    rw [DCeff.min_formula hg r (1 - r) (by linarith [hr.2]) (by linarith [hr.1]) (Q r) (hQ r hr).1
      (fun z _ => hV r hr z)]
    simp only [V]; ring
  have h01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by simp
  have hQ0 : Q 0 = 0 := hs.injOn (hQ 0 h01).1 h01 (by rw [(hQ 0 h01).2, hg.zero])
  have hQ1 : Q 1 = 1 := hs.injOn (hQ 1 h11).1 h11 (by rw [(hQ 1 h11).2, DCana.cdf_one])
  have hV01 : V 1 - V 0 = mean ν := by
    simp only [V, hQ0, hQ1, DCana.icdf_zero, DCana.mean_eq]; ring
  have hr₂ : r₂ = 1 - r₁ := by linarith
  have hr1I : r₁ ∈ Set.Icc (0:ℝ) 1 := ⟨hr₁, by linarith⟩
  have hr2I : 1 - r₁ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhalf : r₁ < 1/2 := by linarith
  have henv0 := DCana.env zero_le_one hVs
  have henv1 := DCana.env (a := r₁) (b := 1 - r₁) (by linarith) (U := V) (g := Q)
    (fun x hx y hy => hVs x ⟨hr₁.trans hx.1, hx.2.trans hr2I.2⟩ y ⟨hr₁.trans hy.1, hy.2.trans hr2I.2⟩)
  have hm1 := hmin _ hr1I
  have hm2 := hmin _ hr2I
  have e : 1 - (1 - r₁) = r₁ := by ring
  rw [e] at hm2
  have hμ := DCana.mean_mem (ν := ν)
  have hrs : cdf ν (mean ν) ∈ Set.Icc (0:ℝ) 1 := ⟨DCana.cdf_nonneg _ _, DCana.cdf_le_one _ _⟩
  have hVst : V (cdf ν (mean ν)) = cdf ν (mean ν) * mean ν - integralCdf ν (mean ν) := by
    have : Q (cdf ν (mean ν)) = mean ν := hs.injOn (hQ _ hrs).1 hμ (hQ _ hrs).2
    simp only [V, this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmono
    have hFc : ConvexOn ℝ (Set.Icc 0 1) (cdf ν) :=
      (DC5.prim_convex hmono).congr fun x hx => (hf.2 x hx).symm
    have hQc : ConcaveOn ℝ (Set.Icc 0 1) Q := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
      have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
      have hz2 := (convex_Icc (0:ℝ) 1) (hQ x hx).1 (hQ y hy).1 ha hb hab
      have := hFc.2 (hQ x hx).1 (hQ y hy).1 ha hb hab
      rw [(hQ x hx).2, (hQ y hy).2, ← (hQ _ hz).2] at this
      exact (hs.le_iff_le hz2 (hQ _ hz).1).1 this
    have := DC5.conc hQc (Or.inl henv0.1) hr₁ hhalf
    rw [henv0.2.2, henv1.2.2, hV01] at this
    unfold player1OptimalDelegate
    rw [hr₂, hm1, hm2]; linarith
  · intro hanti
    have hFc : ConcaveOn ℝ (Set.Icc 0 1) (cdf ν) := by
      have h1 := DC5.prim_convex (h := fun x => - f x) hanti.neg
      have h2 := h1.neg
      refine h2.congr fun x hx => ?_
      simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_neg]
      exact (hf.2 x hx).symm
    have hQc : ConcaveOn ℝ (Set.Icc 0 1) (fun x => - Q x) := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
      have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
      have hz2 := (convex_Icc (0:ℝ) 1) (hQ x hx).1 (hQ y hy).1 ha hb hab
      have := hFc.2 (hQ x hx).1 (hQ y hy).1 ha hb hab
      rw [(hQ x hx).2, (hQ y hy).2, ← (hQ _ hz).2] at this
      have h3 := (hs.le_iff_le (hQ _ hz).1 hz2).1 this
      simp only [smul_eq_mul] at h3 ⊢; linarith
    have := DC5.conc hQc (Or.inr henv0.1.neg) hr₁ hhalf
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg,
      henv0.2.2, henv1.2.2, hV01] at this
    unfold player2OptimalDelegate
    rw [hr₂, hm1, hm2]; linarith
  · intro r hr
    rw [hmin r hr, hmin _ hrs, hVst]
    have := hV r hr (mean ν)
    linarith
  · intro r hr h
    rw [hmin r hr, hmin _ hrs, hVst] at h
    have hmax : ∀ z, r * z - integralCdf ν z ≤ r * mean ν - integralCdf ν (mean ν) := by
      intro z; have := hV r hr z; linarith
    by_contra hne
    set c := (r + cdf ν (mean ν)) / 2 with hc
    have hcI : c ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hr.1, hrs.1], by linarith [hr.2, hrs.2]⟩
    obtain ⟨hy, hy2⟩ := hQ c hcI
    have h1 := hmax (Q c)
    have h2 := DCana.icdf_sub (ν := ν) (Q c) (mean ν)
    rw [hy2] at h2
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have h4 : Q c < mean ν := (hs.lt_iff_lt hy hμ).1 (by rw [hy2]; linarith)
      nlinarith
    · have h4 : mean ν < Q c := (hs.lt_iff_lt hμ hy).1 (by rw [hy2]; linarith)
      nlinarith

