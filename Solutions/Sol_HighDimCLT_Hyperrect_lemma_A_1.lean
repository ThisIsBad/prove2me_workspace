import Mathlib
import Definitions.Def_HighDimCLT_Hyperrect_Setting

open MeasureTheory ProbabilityTheory

open MeasureTheory ProbabilityTheory Set Real

namespace Fb18

/-! ## One-dimensional Gaussian facts -/

lemma phi0_eq (x : ℝ) : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma nu_real (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (fun x => gaussianPDFReal_nonneg _ _ x)

lemma key_sq {c u a t s : ℝ} (hc : 0 ≤ c) (hu : u ≤ c) (ha : 0 < a) (had : a * (c + 1) ≤ 1)
    (ht1 : u ≤ t) (ht2 : t ≤ u + a) (hs1 : u + a ≤ s) (hs2 : s ≤ u + a + 1 / (c + 1)) :
    s ^ 2 - t ^ 2 ≤ 8 := by
  set δ := 1 / (c + 1) with hδdef
  have hc1 : 0 < c + 1 := by linarith
  have hδ : 0 < δ := by positivity
  have hδc : δ * (c + 1) = 1 := by rw [hδdef]; field_simp
  have hδ1 : δ ≤ 1 := by nlinarith
  have haδ : a ≤ δ := by nlinarith
  have h1 : 0 ≤ s - t := by linarith
  have h2 : s - t ≤ 2 * δ := by linarith
  have h3 : s + t ≤ 2 * c + 4 * δ := by linarith
  have hid : s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
  rw [hid]
  rcases le_or_gt (s + t) 0 with h | h
  · nlinarith
  · have hm : (s - t) * (s + t) ≤ 2 * δ * (2 * c + 4 * δ) :=
      mul_le_mul h2 h3 h.le (by linarith)
    have hδδ : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ.le
    nlinarith

lemma key_phi {c u a t s : ℝ} (hc : 0 ≤ c) (hu : u ≤ c) (ha : 0 < a) (had : a * (c + 1) ≤ 1)
    (ht1 : u ≤ t) (ht2 : t ≤ u + a) (hs1 : u + a ≤ s) (hs2 : s ≤ u + a + 1 / (c + 1)) :
    gaussianPDFReal 0 1 t ≤ rexp 4 * gaussianPDFReal 0 1 s := by
  have h := key_sq hc hu ha had ht1 ht2 hs1 hs2
  rw [phi0_eq, phi0_eq]
  have : rexp 4 * ((√(2 * π))⁻¹ * rexp (-s ^ 2 / 2)) = (√(2 * π))⁻¹ * rexp (4 + -s ^ 2 / 2) := by
    rw [Real.exp_add]; ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (sqrt_nonneg _))
  apply Real.exp_le_exp.2
  linarith

lemma lemA {c u a : ℝ} (hc : 0 ≤ c) (hu : u ≤ c) (ha : 0 < a) (had : a * (c + 1) ≤ 1) :
    (gaussianReal 0 1).real (Ioc u (u + a)) ≤
      rexp 4 * a * (c + 1) * (gaussianReal 0 1).real (Ioi (u + a)) := by
  set δ := 1 / (c + 1) with hδdef
  have hc1 : 0 < c + 1 := by linarith
  have hδ : 0 < δ := by positivity
  set m := (gaussianReal 0 1).real (Ioc u (u + a)) with hm
  have hpt : ∀ s ∈ Icc (u + a) (u + a + δ), m ≤ rexp 4 * a * gaussianPDFReal 0 1 s := by
    intro s hs
    rw [hm, nu_real]
    calc ∫ x in Ioc u (u + a), gaussianPDFReal 0 1 x
        ≤ ∫ x in Ioc u (u + a), rexp 4 * gaussianPDFReal 0 1 s := by
          apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
            (integrableOn_const (by simp)) measurableSet_Ioc
          intro t ht
          exact key_phi hc hu ha had ht.1.le ht.2 hs.1 hs.2
      _ = rexp 4 * a * gaussianPDFReal 0 1 s := by
          rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
  have hJ : δ * (m / (rexp 4 * a)) ≤ (gaussianReal 0 1).real (Ioi (u + a)) := by
    calc δ * (m / (rexp 4 * a))
        = ∫ s in Ioc (u + a) (u + a + δ), m / (rexp 4 * a) := by
          rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ∫ s in Ioc (u + a) (u + a + δ), gaussianPDFReal 0 1 s := by
          apply setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc
          intro s hs
          rw [div_le_iff₀ (by positivity)]
          have := hpt s ⟨hs.1.le, hs.2⟩
          linarith
      _ = (gaussianReal 0 1).real (Ioc (u + a) (u + a + δ)) := (nu_real _).symm
      _ ≤ (gaussianReal 0 1).real (Ioi (u + a)) := measureReal_mono Ioc_subset_Ioi_self
  have heq : m = rexp 4 * a * (c + 1) * (δ * (m / (rexp 4 * a))) := by
    rw [hδdef]; field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

lemma lemB {c u a : ℝ} (hc : 0 ≤ c) (hu : c ≤ u) (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Ioc u (u + a)) ≤ a * gaussianPDFReal 0 1 c := by
  rw [nu_real]
  calc ∫ x in Ioc u (u + a), gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioc u (u + a), gaussianPDFReal 0 1 c := by
        apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioc
        intro t ht
        rw [phi0_eq, phi0_eq]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (sqrt_nonneg _))
        apply Real.exp_le_exp.2
        have : c ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
        linarith
    _ = a * gaussianPDFReal 0 1 c := by
        rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

lemma phi_at_c {p : ℕ} (hp : 0 < p) :
    (p : ℝ) * gaussianPDFReal 0 1 (√(2 * Real.log p)) ≤ 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  rw [phi0_eq, Real.sq_sqrt (by positivity)]
  have : -(2 * Real.log p) / 2 = -Real.log p := by ring
  rw [this, Real.exp_neg, Real.exp_log hp']
  have h1 : 1 ≤ √(2 * π) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have h2 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  calc (p : ℝ) * ((√(2 * π))⁻¹ * (p : ℝ)⁻¹) = (√(2 * π))⁻¹ := by field_simp
    _ ≤ 1 := h2

/-! ## The combinatorial core -/

lemma indep_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {f : Ω → ℝ} {g : Ω → (Fin p → ℝ)} (h : IndepFun f g P) {s : Set ℝ} {t : Set (Fin p → ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  simp only [measureReal_def, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]

lemma core {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ}
    (W : Fin p → Ω → ℝ) (hW : ∀ j, Measurable (W j)) (ρ : Fin p → Fin p → ℝ)
    (hρ : ∀ j k, ρ j k ≤ 1)
    (hind : ∀ j, IndepFun (W j) (fun ω k => W k ω - ρ j k * W j ω) P)
    (z : Fin p → ℝ) (a : ℝ) :
    ∃ G : Fin p → ℝ, (∀ j, 0 ≤ G j) ∧ (∀ j, G j ≤ 1) ∧
      P.real {ω | ∀ k, W k ω ≤ z k + a} ≤ P.real {ω | ∀ k, W k ω ≤ z k} +
        ∑ j, G j * P.real (W j ⁻¹' Ioc (z j) (z j + a)) ∧
      ∑ j, G j * P.real (W j ⁻¹' Ioi (z j + a)) ≤ 1 := by
  classical
  let V : Fin p → Ω → (Fin p → ℝ) := fun j ω k => W k ω - ρ j k * W j ω
  let R : Fin p → Set (Fin p → ℝ) := fun j => {v | ∀ k,
    (k < j → v k < z k - z j + (1 - ρ j k) * (z j + a)) ∧
    (j < k → v k ≤ z k - z j + (1 - ρ j k) * (z j + a))}
  have hR : ∀ j, MeasurableSet (R j) := by
    intro j
    have : R j = ⋂ k, ({v : Fin p → ℝ | k < j → v k < z k - z j + (1 - ρ j k) * (z j + a)} ∩
        {v | j < k → v k ≤ z k - z j + (1 - ρ j k) * (z j + a)}) := by
      ext v; simp [R, forall_and]
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    refine MeasurableSet.inter ?_ ?_
    · by_cases hk : k < j
      · simp only [hk, true_implies]
        exact measurableSet_lt (measurable_pi_apply k) measurable_const
      · simp [hk]
    · by_cases hk : j < k
      · simp only [hk, true_implies]
        exact measurableSet_le (measurable_pi_apply k) measurable_const
      · simp [hk]
  have hVm : ∀ j, Measurable (V j) := by
    intro j
    exact measurable_pi_lambda _ (fun k => (hW k).sub ((hW j).const_mul _))
  refine ⟨fun j => P.real (V j ⁻¹' R j), fun j => measureReal_nonneg,
    fun j => measureReal_le_one, ?_, ?_⟩
  · have hsub : {ω | ∀ k, W k ω ≤ z k + a} ⊆ {ω | ∀ k, W k ω ≤ z k} ∪
        ⋃ j, (W j ⁻¹' Ioc (z j) (z j + a) ∩ V j ⁻¹' R j) := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      by_cases hB : ∀ k, W k ω ≤ z k
      · exact Or.inl hB
      right
      push_neg at hB
      obtain ⟨k0, hk0⟩ := hB
      have hne : (Finset.univ.filter (fun k => ∀ l, W l ω - z l ≤ W k ω - z k)).Nonempty := by
        obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => W k ω - z k)
          ⟨k0, Finset.mem_univ _⟩
        exact ⟨k, by simpa using fun l => hk l (Finset.mem_univ _)⟩
      set S := Finset.univ.filter (fun k => ∀ l, W l ω - z l ≤ W k ω - z k) with hS
      set j := S.min' hne with hj
      have hjmem : j ∈ S := Finset.min'_mem _ hne
      have hjmax : ∀ l, W l ω - z l ≤ W j ω - z j := by
        simpa [hS] using hjmem
      have hjfirst : ∀ k, k < j → W k ω - z k < W j ω - z j := by
        intro k hk
        by_contra hcon
        push_neg at hcon
        have hkS : k ∈ S := by
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          intro l; exact (hjmax l).trans hcon
        have := Finset.min'_le S k hkS
        rw [← hj] at this
        exact absurd hk (not_lt.2 this)
      refine mem_iUnion.2 ⟨j, ?_, ?_⟩
      · constructor
        · have := hjmax k0; linarith
        · exact hω j
      · intro k
        have hWj : W j ω ≤ z j + a := hω j
        have h1ρ : 0 ≤ 1 - ρ j k := by linarith [hρ j k]
        have hm : (1 - ρ j k) * W j ω ≤ (1 - ρ j k) * (z j + a) :=
          mul_le_mul_of_nonneg_left hWj h1ρ
        constructor
        · intro hk
          have := hjfirst k hk
          show W k ω - ρ j k * W j ω < _
          nlinarith
        · intro hk
          have := hjmax k
          show W k ω - ρ j k * W j ω ≤ _
          nlinarith
    calc P.real {ω | ∀ k, W k ω ≤ z k + a}
        ≤ P.real ({ω | ∀ k, W k ω ≤ z k} ∪
            ⋃ j, (W j ⁻¹' Ioc (z j) (z j + a) ∩ V j ⁻¹' R j)) := measureReal_mono hsub
      _ ≤ P.real {ω | ∀ k, W k ω ≤ z k} +
            P.real (⋃ j, (W j ⁻¹' Ioc (z j) (z j + a) ∩ V j ⁻¹' R j)) :=
          measureReal_union_le _ _
      _ ≤ P.real {ω | ∀ k, W k ω ≤ z k} +
            ∑ j, P.real (W j ⁻¹' Ioc (z j) (z j + a) ∩ V j ⁻¹' R j) := by
          gcongr; exact measureReal_iUnion_fintype_le _
      _ = P.real {ω | ∀ k, W k ω ≤ z k} +
            ∑ j, P.real (V j ⁻¹' R j) * P.real (W j ⁻¹' Ioc (z j) (z j + a)) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [indep_real (hind j) measurableSet_Ioc (hR j)]
          ring
  · let E : Fin p → Set Ω := fun j => W j ⁻¹' Ioi (z j + a) ∩ V j ⁻¹' R j
    have hEm : ∀ j, MeasurableSet (E j) := fun j =>
      (hW j measurableSet_Ioi).inter (hVm j (hR j))
    have hEA : ∀ j ω, ω ∈ E j → ∀ k, (k < j → W k ω - z k < W j ω - z j) ∧
        (j < k → W k ω - z k ≤ W j ω - z j) := by
      intro j ω hω k
      obtain ⟨h1, h2⟩ := hω
      have h1' : z j + a < W j ω := h1
      have h1ρ : 0 ≤ 1 - ρ j k := by linarith [hρ j k]
      have hm : (1 - ρ j k) * (z j + a) ≤ (1 - ρ j k) * W j ω :=
        mul_le_mul_of_nonneg_left h1'.le h1ρ
      have h2k : (k < j → W k ω - ρ j k * W j ω < z k - z j + (1 - ρ j k) * (z j + a)) ∧
          (j < k → W k ω - ρ j k * W j ω ≤ z k - z j + (1 - ρ j k) * (z j + a)) := h2 k
      constructor
      · intro hk; have := h2k.1 hk; nlinarith
      · intro hk; have := h2k.2 hk; nlinarith
    have hdisj : Pairwise (Function.onFun Disjoint E) := by
      intro j l hjl
      rw [Function.onFun, Set.disjoint_left]
      intro ω hj hl
      rcases lt_or_gt_of_ne hjl with h | h
      · have := (hEA l ω hl j).1 h; have := (hEA j ω hj l).2 h; linarith
      · have := (hEA j ω hj l).1 h; have := (hEA l ω hl j).2 h; linarith
    calc ∑ j, P.real (V j ⁻¹' R j) * P.real (W j ⁻¹' Ioi (z j + a))
        = ∑ j, P.real (E j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [indep_real (hind j) measurableSet_Ioi (hR j)]
          ring
      _ = P.real (⋃ j, E j) := (measureReal_iUnion_fintype hdisj hEm).symm
      _ ≤ 1 := measureReal_le_one

end Fb18


open MeasureTheory ProbabilityTheory Set Real

namespace Fb18

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}

lemma coord_gauss {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : HasGaussianLaw Y P) (j : Fin p) :
    HasGaussianLaw (fun ω => Y ω j) P :=
  hY.map_fun (EuclideanSpace.proj j)

lemma coord_meas {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : Measurable Y) (j : Fin p) :
    Measurable (fun ω => Y ω j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hY

noncomputable def Wf (σ : Fin p → ℝ) (Y : Ω → EuclideanSpace ℝ (Fin p)) (j : Fin p) (ω : Ω) : ℝ :=
  (σ j)⁻¹ * Y ω j

lemma W_gauss {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : HasGaussianLaw Y P) (σ : Fin p → ℝ)
    (j : Fin p) : HasGaussianLaw (Wf σ Y j) P :=
  (coord_gauss hY j).fun_smul (σ j)⁻¹

lemma W_meas {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : Measurable Y) (σ : Fin p → ℝ)
    (j : Fin p) : Measurable (Wf σ Y j) :=
  (coord_meas hY j).const_mul _

lemma W_memLp [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hY : HasGaussianLaw Y P) (σ : Fin p → ℝ) (j : Fin p) : MemLp (Wf σ Y j) 2 P :=
  (W_gauss hY σ j).memLp_two

lemma W_int0 {Y : Ω → EuclideanSpace ℝ (Fin p)} (σ : Fin p → ℝ)
    (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) (j : Fin p) : ∫ ω, Wf σ Y j ω ∂P = 0 := by
  simp only [Wf]
  rw [integral_const_mul, h0, mul_zero]

lemma W_sq {Y : Ω → EuclideanSpace ℝ (Fin p)} (σ : Fin p → ℝ) (hσ : ∀ j, 0 < σ j)
    (hσ2 : ∀ j, ∫ ω, Y ω j ^ 2 ∂P = σ j ^ 2) (j : Fin p) : ∫ ω, Wf σ Y j ω ^ 2 ∂P = 1 := by
  simp only [Wf, mul_pow]
  rw [integral_const_mul, hσ2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hσ j).ne')]

lemma W_map [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : HasGaussianLaw Y P)
    (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) (σ : Fin p → ℝ) (hσ : ∀ j, 0 < σ j)
    (hσ2 : ∀ j, ∫ ω, Y ω j ^ 2 ∂P = σ j ^ 2) (j : Fin p) :
    P.map (Wf σ Y j) = gaussianReal 0 1 := by
  rw [(W_gauss hY σ j).map_eq_gaussianReal, W_int0 σ h0 j,
    variance_of_integral_eq_zero (W_gauss hY σ j).aemeasurable (W_int0 σ h0 j),
    W_sq σ hσ hσ2 j]
  simp

lemma rho_le [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin p)} (hY : HasGaussianLaw Y P)
    (σ : Fin p → ℝ) (hσ : ∀ j, 0 < σ j)
    (hσ2 : ∀ j, ∫ ω, Y ω j ^ 2 ∂P = σ j ^ 2) (j k : Fin p) :
    ∫ ω, Wf σ Y j ω * Wf σ Y k ω ∂P ≤ 1 := by
  have hj := W_memLp hY σ j
  have hk := W_memLp hY σ k
  calc ∫ ω, Wf σ Y j ω * Wf σ Y k ω ∂P
      ≤ ∫ ω, (Wf σ Y j ω ^ 2 + Wf σ Y k ω ^ 2) / 2 ∂P := by
        apply integral_mono (hj.integrable_mul hk)
          ((hj.integrable_sq.add hk.integrable_sq).div_const 2)
        intro ω
        show Wf σ Y j ω * Wf σ Y k ω ≤ (Wf σ Y j ω ^ 2 + Wf σ Y k ω ^ 2) / 2
        nlinarith [sq_nonneg (Wf σ Y j ω - Wf σ Y k ω)]
    _ = ((∫ ω, Wf σ Y j ω ^ 2 ∂P) + ∫ ω, Wf σ Y k ω ^ 2 ∂P) / 2 := by
        rw [integral_div, integral_add hj.integrable_sq hk.integrable_sq]
    _ = 1 := by rw [W_sq σ hσ hσ2, W_sq σ hσ hσ2]; norm_num

lemma W_indep [IsProbabilityMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin p)}
    (hY : HasGaussianLaw Y P) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) (σ : Fin p → ℝ)
    (hσ : ∀ j, 0 < σ j) (hσ2 : ∀ j, ∫ ω, Y ω j ^ 2 ∂P = σ j ^ 2) (j : Fin p) :
    IndepFun (Wf σ Y j) (fun ω k => Wf σ Y k ω -
      (∫ ω', Wf σ Y j ω' * Wf σ Y k ω' ∂P) * Wf σ Y j ω) P := by
  set ρ : Fin p → ℝ := fun k => ∫ ω', Wf σ Y j ω' * Wf σ Y k ω' ∂P with hρ
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] (Unit → ℝ) × (Fin p → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit => (σ j)⁻¹ • EuclideanSpace.proj j).prod
      (ContinuousLinearMap.pi fun k =>
        (σ k)⁻¹ • EuclideanSpace.proj k - (ρ k * (σ j)⁻¹) • EuclideanSpace.proj j)
  have heq : (fun ω => (fun _ : Unit => Wf σ Y j ω,
      fun k => Wf σ Y k ω - ρ k * Wf σ Y j ω)) = fun ω => L (Y ω) := by
    funext ω
    refine Prod.ext ?_ ?_
    · funext i
      simp [L, Wf]
    · funext k
      simp [L, Wf]
      ring
  have hG : HasGaussianLaw (fun ω => (fun _ : Unit => Wf σ Y j ω,
      fun k => Wf σ Y k ω - ρ k * Wf σ Y j ω)) P := by
    rw [heq]; exact hY.map_fun L
  have hcov0 : ∀ k, cov[Wf σ Y j, Wf σ Y k; P] = ρ k := by
    intro k
    rw [covariance_eq_sub (W_memLp hY σ j) (W_memLp hY σ k), W_int0 σ h0 j, zero_mul, sub_zero]
    rfl
  have hjj : ρ j = 1 := by
    simp only [hρ]
    simp_rw [← sq]
    exact W_sq σ hσ hσ2 j
  have hcov : ∀ (i : Unit) (k : Fin p),
      cov[(fun _ : Unit => Wf σ Y j) i, (fun k ω => Wf σ Y k ω - ρ k * Wf σ Y j ω) k; P] = 0 := by
    intro i k
    simp only
    rw [covariance_fun_sub_right (W_memLp hY σ j) (W_memLp hY σ k)
      ((W_memLp hY σ j).const_mul (ρ k)), covariance_const_mul_right, hcov0, hcov0, hjj]
    ring
  have h := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun _ : Unit => Wf σ Y j) (Y := fun k ω => Wf σ Y k ω - ρ k * Wf σ Y j ω) hG hcov
  exact h.comp (measurable_pi_apply ()) measurable_id

end Fb18


open MeasureTheory ProbabilityTheory Set Real

namespace Fb18

lemma exp4_le : rexp 4 ≤ 55 := by
  have h : rexp 4 = rexp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  calc rexp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le h1.le 4
    _ ≤ 55 := by norm_num

theorem main_meas (b : ℝ) (hb : 0 < b) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℕ) (hp : 3 ≤ p) (Y : Ω → EuclideanSpace ℝ (Fin p))
    (hYm : Measurable Y) (hY : HasGaussianLaw Y P)
    (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) (h2 : ∀ j, b ≤ ∫ ω, Y ω j ^ 2 ∂P)
    (y : EuclideanSpace ℝ (Fin p)) (a : ℝ) (ha : 0 < a) :
    P.real {ω | ∀ j, Y ω j ≤ y j + a} - P.real {ω | ∀ j, Y ω j ≤ y j} ≤
      200 / √b * a * √(Real.log p) := by
  set σ : Fin p → ℝ := fun j => √(∫ ω, Y ω j ^ 2 ∂P) with hσdef
  have hσ : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.2 (lt_of_lt_of_le hb (h2 j))
  have hσ2 : ∀ j, ∫ ω, Y ω j ^ 2 ∂P = σ j ^ 2 := fun j =>
    (Real.sq_sqrt (le_trans hb.le (h2 j))).symm
  have hσb : ∀ j, √b ≤ σ j := fun j => Real.sqrt_le_sqrt (h2 j)
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  set W : Fin p → Ω → ℝ := Wf σ Y with hWdef
  set ρ : Fin p → Fin p → ℝ := fun j k => ∫ ω, W j ω * W k ω ∂P with hρdef
  set z : Fin p → ℝ := fun j => (σ j)⁻¹ * y j with hzdef
  set a' := a / √b with ha'def
  have ha' : 0 < a' := div_pos ha hsb
  set L := √(Real.log p) with hLdef
  set c := √(2 * Real.log p) with hcdef
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog1 : 1 ≤ Real.log p := by
    have h3 : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) hp3
    have h4 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hL1 : 1 ≤ L := by rw [hLdef, Real.one_le_sqrt]; exact hlog1
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcL : c + 1 ≤ 5 / 2 * L := by
    have hc' : c = √2 * L := by rw [hcdef, hLdef, Real.sqrt_mul (by norm_num)]
    have h2' : √2 ≤ 3 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hc']
    nlinarith
  have hRHS : 200 / √b * a * L = 200 * a' * L := by
    rw [ha'def]; ring
  rw [hRHS]
  by_cases hcase : a' * (c + 1) ≤ 1
  · obtain ⟨G, hG0, hG1, hA, hT⟩ := core P W (fun j => W_meas hYm σ j) ρ
      (fun j k => rho_le hY σ hσ hσ2 j k) (fun j => W_indep hY h0 σ hσ hσ2 j) z a'
    have hsetA : P.real {ω | ∀ j, Y ω j ≤ y j + a} ≤ P.real {ω | ∀ k, W k ω ≤ z k + a'} := by
      refine measureReal_mono ?_ (measure_ne_top P _)
      intro ω hω k
      have hk : Y ω k ≤ y k + a := hω k
      show (σ k)⁻¹ * Y ω k ≤ (σ k)⁻¹ * y k + a / √b
      have h1 : (σ k)⁻¹ * Y ω k ≤ (σ k)⁻¹ * (y k + a) :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.2 (hσ k).le)
      have h2 : (σ k)⁻¹ * a ≤ a / √b := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hσ k) hsb).2 (hσb k)) ha.le
      linarith [mul_add (σ k)⁻¹ (y k) a]
    have hsetB : P.real {ω | ∀ j, Y ω j ≤ y j} = P.real {ω | ∀ k, W k ω ≤ z k} := by
      congr 1
      ext ω
      show (∀ j, Y ω j ≤ y j) ↔ ∀ k, (σ k)⁻¹ * Y ω k ≤ (σ k)⁻¹ * y k
      constructor
      · intro h k; exact mul_le_mul_of_nonneg_left (h k) (inv_nonneg.2 (hσ k).le)
      · intro h k
        have := mul_le_mul_of_nonneg_left (h k) (hσ k).le
        rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hσ k).ne', one_mul, one_mul] at this
    have hlaw : ∀ j (S : Set ℝ), MeasurableSet S →
        P.real (W j ⁻¹' S) = (gaussianReal 0 1).real S := by
      intro j S hS
      rw [← W_map hY h0 σ hσ hσ2 j, map_measureReal_apply (W_meas hYm σ j) hS]
    have hterm : ∀ j, G j * P.real (W j ⁻¹' Ioc (z j) (z j + a')) ≤
        rexp 4 * a' * (c + 1) * (G j * P.real (W j ⁻¹' Ioi (z j + a'))) +
          a' * gaussianPDFReal 0 1 c := by
      intro j
      rw [hlaw j _ measurableSet_Ioc, hlaw j _ measurableSet_Ioi]
      have hpos : 0 ≤ a' * gaussianPDFReal 0 1 c :=
        mul_nonneg ha'.le (gaussianPDFReal_nonneg _ _ _)
      have hT0 : 0 ≤ (gaussianReal 0 1).real (Ioi (z j + a')) := measureReal_nonneg
      have hI0 : 0 ≤ (gaussianReal 0 1).real (Ioc (z j) (z j + a')) := measureReal_nonneg
      by_cases hzj : z j ≤ c
      · have h1 := lemA hc0 hzj ha' hcase
        have h2 := mul_le_mul_of_nonneg_left h1 (hG0 j)
        have h3 : G j * (rexp 4 * a' * (c + 1) * (gaussianReal 0 1).real (Ioi (z j + a'))) =
            rexp 4 * a' * (c + 1) * (G j * (gaussianReal 0 1).real (Ioi (z j + a'))) := by ring
        linarith
      · push_neg at hzj
        have hB := lemB hc0 hzj.le ha'.le
        have h1 : G j * (gaussianReal 0 1).real (Ioc (z j) (z j + a')) ≤
            1 * (a' * gaussianPDFReal 0 1 c) := mul_le_mul (hG1 j) hB hI0 (by norm_num)
        have h2 : 0 ≤ rexp 4 * a' * (c + 1) * (G j * (gaussianReal 0 1).real (Ioi (z j + a'))) := by
          have := hG0 j
          positivity
        linarith
    have hsum : ∑ j, G j * P.real (W j ⁻¹' Ioc (z j) (z j + a')) ≤
        rexp 4 * a' * (c + 1) * 1 + a' := by
      calc ∑ j, G j * P.real (W j ⁻¹' Ioc (z j) (z j + a'))
          ≤ ∑ j, (rexp 4 * a' * (c + 1) * (G j * P.real (W j ⁻¹' Ioi (z j + a'))) +
              a' * gaussianPDFReal 0 1 c) := Finset.sum_le_sum fun j _ => hterm j
        _ = rexp 4 * a' * (c + 1) * ∑ j, G j * P.real (W j ⁻¹' Ioi (z j + a')) +
              (p : ℝ) * (a' * gaussianPDFReal 0 1 c) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ rexp 4 * a' * (c + 1) * 1 + a' := by
            have h1 := phi_at_c (p := p) (by omega)
            have h2 : (p : ℝ) * (a' * gaussianPDFReal 0 1 c) ≤ a' := by
              have : (p : ℝ) * (a' * gaussianPDFReal 0 1 c) =
                  a' * ((p : ℝ) * gaussianPDFReal 0 1 c) := by ring
              rw [this]
              calc a' * ((p : ℝ) * gaussianPDFReal 0 1 c) ≤ a' * 1 :=
                    mul_le_mul_of_nonneg_left h1 ha'.le
                _ = a' := mul_one _
            have h3 : rexp 4 * a' * (c + 1) * ∑ j, G j * P.real (W j ⁻¹' Ioi (z j + a')) ≤
                rexp 4 * a' * (c + 1) * 1 :=
              mul_le_mul_of_nonneg_left hT (by positivity)
            linarith
    have he4 := exp4_le
    have hfin : rexp 4 * a' * (c + 1) * 1 + a' ≤ 200 * a' * L := by
      have h1 : rexp 4 * (c + 1) ≤ 55 * (5 / 2 * L) :=
        mul_le_mul he4 hcL (by linarith) (by norm_num)
      have h2 : a' * (rexp 4 * (c + 1)) ≤ a' * (55 * (5 / 2 * L)) :=
        mul_le_mul_of_nonneg_left h1 ha'.le
      have h3 : a' ≤ a' * L := le_mul_of_one_le_right ha'.le hL1
      nlinarith
    linarith
  · push_neg at hcase
    have hA1 : P.real {ω | ∀ j, Y ω j ≤ y j + a} ≤ 1 := measureReal_le_one
    have hB0 : 0 ≤ P.real {ω | ∀ j, Y ω j ≤ y j} := measureReal_nonneg
    have h1 : 1 < a' * (5 / 2 * L) :=
      lt_of_lt_of_le hcase (mul_le_mul_of_nonneg_left hcL ha'.le)
    nlinarith

end Fb18


open HighDimCLT.Hyperrect

universe u

theorem solution :
    ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p : ℕ), 3 ≤ p →
      ∀ (Y : Ω → E p), HasGaussianLaw Y P →
        (∀ j, ∫ ω, Y ω j ∂P = 0) →
        (∀ j, b ≤ ∫ ω, Y ω j ^ 2 ∂P) →
      ∀ (y : E p) (a : ℝ), 0 < a →
        P.real {ω | ∀ j, Y ω j ≤ y j + a} - P.real {ω | ∀ j, Y ω j ≤ y j}
          ≤ C * a * Real.sqrt (Real.log p) := by
  intro b hb
  refine ⟨200 / Real.sqrt b, by positivity, ?_⟩
  intro Ω _ P _ p hp Y hY h0 h2 y a ha
  set Y' := hY.aemeasurable.mk Y with hY'def
  have hY'm : Measurable Y' := hY.aemeasurable.measurable_mk
  have hYY' : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hY' : HasGaussianLaw Y' P := hY.congr hYY'
  have h0' : ∀ j, ∫ ω, Y' ω j ∂P = 0 := by
    intro j
    rw [← h0 j]
    refine integral_congr_ae ?_
    filter_upwards [hYY'] with ω hω
    rw [hω]
  have h2' : ∀ j, b ≤ ∫ ω, Y' ω j ^ 2 ∂P := by
    intro j
    have : ∫ ω, Y ω j ^ 2 ∂P = ∫ ω, Y' ω j ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hYY'] with ω hω
      rw [hω]
    rw [← this]; exact h2 j
  have hA : P.real {ω | ∀ j, Y ω j ≤ y j + a} = P.real {ω | ∀ j, Y' ω j ≤ y j + a} := by
    refine measureReal_congr ?_
    filter_upwards [hYY'] with ω hω
    change (∀ j, Y ω j ≤ y j + a) = (∀ j, Y' ω j ≤ y j + a)
    rw [hω]
  have hB : P.real {ω | ∀ j, Y ω j ≤ y j} = P.real {ω | ∀ j, Y' ω j ≤ y j} := by
    refine measureReal_congr ?_
    filter_upwards [hYY'] with ω hω
    change (∀ j, Y ω j ≤ y j) = (∀ j, Y' ω j ≤ y j)
    rw [hω]
  rw [hA, hB]
  exact Fb18.main_meas b hb P p hp Y' hY'm hY' h0' h2' y a ha
