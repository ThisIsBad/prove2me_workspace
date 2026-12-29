import Mathlib
import Definitions.Def_StochConvexProg_Duality_Problem
import Definitions.Def_StochConvexProg_Duality_Dual

open MeasureTheory

namespace Fa7CX

set_option linter.unusedSectionVars false
set_option linter.deprecated false
variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ] {n : ℕ}

noncomputable abbrev eu (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

lemma inner_eu (a b : Fin n → ℝ) : inner ℝ (eu n a) (eu n b) = a ⬝ᵥ b := by
  simp [eu, PiLp.inner_apply, dotProduct, mul_comm]

lemma abs_dot_le (a b : Fin n → ℝ) : |a ⬝ᵥ b| ≤ n * (‖a‖ * ‖b‖) := by
  unfold dotProduct
  calc |∑ i, a i * b i| ≤ ∑ i, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖b‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i) (abs_nonneg _) (norm_nonneg _)
    _ = n * (‖a‖ * ‖b‖) := by simp

lemma aesm_dot {f g : S → Fin n → ℝ} (hf : AEStronglyMeasurable f σ)
    (hg : AEStronglyMeasurable g σ) : AEStronglyMeasurable (fun s => f s ⬝ᵥ g s) σ := by
  have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ p.2) :=
    continuous_fst.dotProduct continuous_snd
  exact hc.comp_aestronglyMeasurable (hf.prodMk hg)

lemma memL2 (x : Lp (Fin n → ℝ) ⊤ σ) : MemLp (fun s => eu n (x s)) 2 σ := by
  have h := ((eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp_memLp x)
  exact h.mono_exponent le_top

noncomputable def co : Lp (Fin n → ℝ) ⊤ σ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin n)) 2 σ where
  toFun x := (memL2 x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(memL2 (x+y)).coeFn_toLp, (memL2 x).coeFn_toLp, (memL2 y).coeFn_toLp,
      Lp.coeFn_add x y, Lp.coeFn_add ((memL2 x).toLp _) ((memL2 y).toLp _)] with s h1 h2 h3 h4 h5
    rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, map_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(memL2 (c • x)).coeFn_toLp, (memL2 x).coeFn_toLp, Lp.coeFn_smul c x,
      Lp.coeFn_smul c ((memL2 x).toLp _)] with s h1 h2 h3 h4
    rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, map_smul]

lemma co_ae (x : Lp (Fin n → ℝ) ⊤ σ) : (co x : S → EuclideanSpace ℝ (Fin n)) =ᵐ[σ] fun s => eu n (x s) :=
  (memL2 x).coeFn_toLp

def Xp (σ : Measure S) (C : Set (Fin n → ℝ)) : Set (Lp (Fin n → ℝ) ⊤ σ) := {x | ∀ᵐ s ∂σ, x s ∈ C}

lemma Xp_convex {C : Set (Fin n → ℝ)} (hC : Convex ℝ C) : Convex ℝ (Xp σ C) := by
  intro x hx y hy a b ha hb hab
  simp only [Xp, Set.mem_setOf_eq] at *
  filter_upwards [hx, hy, Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y]
    with s h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5]
  exact hC h1 h2 ha hb hab

lemma K_closed {C : Set (Fin n → ℝ)} (hC : IsClosed C) (hb : Bornology.IsBounded C) :
    IsClosed ((co (σ := σ) (n := n)) '' Xp σ C) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro k h hk hlim
  choose x hx hxk using hk
  have hm : TendstoInMeasure σ (fun m => (k m : S → EuclideanSpace ℝ (Fin n))) Filter.atTop h := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    · intro m; exact Lp.aestronglyMeasurable _
    · exact Lp.aestronglyMeasurable _
    · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hlim
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  have hmem : ∀ᵐ s ∂σ, (eu n).symm (h s) ∈ C := by
    have h1 : ∀ᵐ s ∂σ, ∀ m, x m s ∈ C := ae_all_iff.mpr (fun m => hx m)
    have h2 : ∀ᵐ s ∂σ, ∀ m, (k m : S → EuclideanSpace ℝ (Fin n)) s = eu n (x m s) :=
      ae_all_iff.mpr (fun m => by rw [← hxk m]; exact co_ae (x m))
    filter_upwards [h1, h2, hns] with s h1 h2 h3
    apply hC.mem_of_tendsto (((eu n).symm.continuous.tendsto _).comp h3)
    exact Filter.Eventually.of_forall (fun i => by
      simp only [Function.comp, h2]; rw [ContinuousLinearEquiv.symm_apply_apply]; exact h1 _)
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hmeas : AEStronglyMeasurable (fun s => (eu n).symm (h s)) σ :=
    (eu n).symm.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)
  have hbd : ∀ᵐ s ∂σ, ‖(eu n).symm (h s)‖ ≤ R := by
    filter_upwards [hmem] with s hs using hR _ hs
  have hML : MemLp (fun s => (eu n).symm (h s)) ⊤ σ := memLp_top_of_bound hmeas R hbd
  refine ⟨hML.toLp _, ?_, ?_⟩
  · show ∀ᵐ s ∂σ, (hML.toLp _ : S → Fin n → ℝ) s ∈ C
    filter_upwards [hML.coeFn_toLp, hmem] with s h1 h2
    rw [h1]; exact h2
  · apply Lp.ext
    filter_upwards [co_ae (hML.toLp _), hML.coeFn_toLp] with s h1 h2
    rw [h1, h2]
    simp

lemma co_norm_le {C : Set (Fin n → ℝ)} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ c ∈ C, ‖c‖ ≤ R)
    {x : Lp (Fin n → ℝ) ⊤ σ} (hx : x ∈ Xp σ C) :
    ‖co x‖ ≤ (measureUnivNNReal σ : ℝ) ^ (2 : ENNReal).toReal⁻¹ *
      (‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * R) := by
  apply Lp.norm_le_of_ae_bound (mul_nonneg (norm_nonneg _) hR0)
  filter_upwards [co_ae x, hx] with s h1 h2
  rw [h1]
  calc ‖eu n (x s)‖ = ‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) (x s)‖ := rfl
    _ ≤ ‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖x s‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hR _ h2) (norm_nonneg _)


variable (σ) (n) in
noncomputable abbrev HH := Lp (EuclideanSpace ℝ (Fin n)) 2 σ

variable (σ) (n) in
noncomputable def Ψ (x : Lp (Fin n → ℝ) ⊤ σ) : WeakDual ℝ (HH σ n) :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (HH σ n) (co x))

lemma Ψ_apply (x : Lp (Fin n → ℝ) ⊤ σ) (g : HH σ n) : Ψ σ n x g = inner ℝ (co x) g := rfl

lemma Ψ_image_closed {C : Set (Fin n → ℝ)} (hcv : Convex ℝ C) (hC : IsClosed C)
    (hb : Bornology.IsBounded C) : IsClosed (Ψ σ n '' Xp σ C) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro ℓ hℓ
  set h0 : HH σ n := (InnerProductSpace.toDual ℝ (HH σ n)).symm (WeakDual.toStrongDual ℓ) with hh0
  have hnot : h0 ∉ co '' Xp σ C := by
    rintro ⟨x, hx, hxe⟩
    apply hℓ
    refine ⟨x, hx, ?_⟩
    simp only [Ψ, hxe, hh0, LinearIsometryEquiv.apply_symm_apply]
    rfl
  obtain ⟨f, u, hfu, hfK⟩ :=
    geometric_hahn_banach_point_closed ((Xp_convex hcv).linear_image co) (K_closed hC hb) hnot
  set g : HH σ n := (InnerProductSpace.toDual ℝ (HH σ n)).symm f with hg
  have hfg : ∀ z, f z = inner ℝ z g := by
    intro z; rw [real_inner_comm, hg, InnerProductSpace.toDual_symm_apply]
  refine ⟨{ℓ' | ℓ' g < u}, ?_, isOpen_lt (WeakDual.eval_continuous g) continuous_const, ?_⟩
  · intro ℓ' hℓ' hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    have h1 := hfK (co x) ⟨x, hx, rfl⟩
    rw [hfg] at h1
    have h2 : Ψ σ n x g < u := hℓ'
    rw [Ψ_apply] at h2
    linarith
  · have : f h0 = ℓ g := by rw [hfg, hh0, InnerProductSpace.toDual_symm_apply]; rfl
    show ℓ g < u
    rw [← this]; exact hfu

lemma Ψ_image_compact {C : Set (Fin n → ℝ)} (hcv : Convex ℝ C) (hC : IsClosed C)
    (hb : Bornology.IsBounded C) : IsCompact (Ψ σ n '' Xp σ C) := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hR' : ∀ c ∈ C, ‖c‖ ≤ max R 0 := fun c hc => (hR c hc).trans (le_max_left _ _)
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (HH σ n))
    ((measureUnivNNReal σ : ℝ) ^ (2 : ENNReal).toReal⁻¹ *
      (‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * max R 0))).of_isClosed_subset
    (Ψ_image_closed hcv hC hb) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
  show ‖InnerProductSpace.toDual ℝ (HH σ n) (co x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact co_norm_le (le_max_right _ _) hR' hx

lemma cont_of_unif {C : Set (Fin n → ℝ)} (hb : Bornology.IsBounded C)
    {X : Type*} [TopologicalSpace X] (P : X → WeakDual ℝ (HH σ n)) (hP : Continuous P)
    (val : X → Lp (Fin n → ℝ) ⊤ σ) (hval : ∀ x, val x ∈ Xp σ C) (hrel : ∀ x, P x = Ψ σ n (val x))
    (v : Lp (Fin n → ℝ) 1 σ) : Continuous (fun x => ∫ s, (val x) s ⬝ᵥ v s ∂σ) := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hR' : ∀ c ∈ C, ‖c‖ ≤ max R 0 := fun c hc => (hR c hc).trans (le_max_left _ _)
  set R0 := max R 0 with hR0
  have hR00 : 0 ≤ R0 := le_max_right _ _
  set vv : S → Fin n → ℝ := (v : S → Fin n → ℝ) with hvv
  let vN : ℕ → S → Fin n → ℝ := fun N => Set.indicator {s | ‖vv s‖ ≤ N} vv
  have hmeasset : ∀ N : ℕ, MeasurableSet {s | ‖vv s‖ ≤ N} := fun N =>
    measurableSet_le (Lp.stronglyMeasurable v).measurable.norm measurable_const
  have hvN_aesm : ∀ N, AEStronglyMeasurable (vN N) σ := fun N =>
    (Lp.aestronglyMeasurable v).indicator (hmeasset N)
  have hvN_bd : ∀ N s, ‖vN N s‖ ≤ N := by
    intro N s
    by_cases h : ‖vv s‖ ≤ N
    · simp [vN, Set.indicator, h]
    · simp [vN, Set.indicator, h]
  have hdiff : ∀ N s, ‖vv s - vN N s‖ ≤ ‖vv s‖ := by
    intro N s
    by_cases h : ‖vv s‖ ≤ N
    · simp only [vN, Set.indicator, Set.mem_setOf_eq, h, if_true, sub_self, norm_zero]; positivity
    · simp only [vN, Set.indicator, Set.mem_setOf_eq, h, if_false, sub_zero]; rfl
  have hwN : ∀ N : ℕ, MemLp (fun s => eu n (vN N s)) 2 σ := by
    intro N
    refine (memLp_top_of_bound ((eu n).continuous.comp_aestronglyMeasurable (hvN_aesm N))
      (‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * N) (ae_of_all _ (fun s => ?_))).mono_exponent le_top
    calc ‖eu n (vN N s)‖ = ‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) (vN N s)‖ := rfl
      _ ≤ ‖(eu n : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖vN N s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hvN_bd N s) (norm_nonneg _)
  let wN : ℕ → HH σ n := fun N => (hwN N).toLp _
  have hF : ∀ N x, P x (wN N) = ∫ s, (val x) s ⬝ᵥ vN N s ∂σ := by
    intro N x
    rw [hrel, Ψ_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [co_ae (val x), (hwN N).coeFn_toLp] with s h1 h2
    rw [h1, h2, inner_eu]
  have hvint : Integrable vv σ := L1.integrable_coeFn v
  have hconv : Filter.Tendsto (fun N : ℕ => ∫ s, ‖vv s - vN N s‖ ∂σ) Filter.atTop (nhds 0) := by
    have := tendsto_integral_of_dominated_convergence (fun s => ‖vv s‖)
      (F := fun N s => ‖vv s - vN N s‖) (f := fun _ => (0:ℝ)) ?_ hvint.norm ?_ ?_
    · simpa using this
    · intro N; exact ((Lp.aestronglyMeasurable v).sub (hvN_aesm N)).norm
    · intro N; refine ae_of_all _ (fun s => ?_)
      rw [norm_norm]; exact hdiff N s
    · refine ae_of_all _ (fun s => ?_)
      obtain ⟨N0, hN0⟩ := exists_nat_ge ‖vv s‖
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop N0] with N hN
      have hle : ‖vv s‖ ≤ (N:ℝ) := hN0.trans (by exact_mod_cast hN)
      have : vN N s = vv s := Set.indicator_of_mem (show s ∈ {s | ‖vv s‖ ≤ (N:ℝ)} from hle) _
      simp [this]
  have hxv : ∀ x N, ∀ᵐ s ∂σ, ‖(val x) s ⬝ᵥ (vv s - vN N s)‖ ≤ n * R0 * ‖vv s - vN N s‖ := by
    intro x N
    filter_upwards [hval x] with s hs
    rw [Real.norm_eq_abs]
    calc _ ≤ n * (‖(val x) s‖ * ‖vv s - vN N s‖) := abs_dot_le _ _
      _ ≤ n * (R0 * ‖vv s - vN N s‖) := by gcongr; exact hR' _ hs
      _ = _ := by ring
  have hint1 : ∀ x, Integrable (fun s => (val x) s ⬝ᵥ vv s) σ := by
    intro x
    refine (hvint.norm.const_mul (n * R0)).mono' (aesm_dot (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable v)) ?_
    filter_upwards [hval x] with s hs
    rw [Real.norm_eq_abs]
    calc _ ≤ n * (‖(val x) s‖ * ‖vv s‖) := abs_dot_le _ _
      _ ≤ n * (R0 * ‖vv s‖) := by gcongr; exact hR' _ hs
      _ = _ := by ring
  have hint2 : ∀ x N, Integrable (fun s => (val x) s ⬝ᵥ vN N s) σ := by
    intro x N
    refine (hvint.norm.const_mul (n * R0)).mono' (aesm_dot (Lp.aestronglyMeasurable _)
      (hvN_aesm N)) ?_
    filter_upwards [hval x] with s hs
    rw [Real.norm_eq_abs]
    calc _ ≤ n * (‖(val x) s‖ * ‖vN N s‖) := abs_dot_le _ _
      _ ≤ n * (R0 * ‖vv s‖) := by
          gcongr
          · exact hR' _ hs
          · exact norm_indicator_le_norm_self _ _
      _ = _ := by ring
  refine TendstoUniformly.continuous (F := fun N x => P x (wN N)) (p := Filter.atTop) ?_
    (Filter.Frequently.of_forall (fun N => (WeakDual.eval_continuous (wN N)).comp hP))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hK : 0 < n * R0 + 1 := by positivity
  filter_upwards [(tendsto_order.1 hconv).2 (ε / (n * R0 + 1)) (div_pos hε hK)] with N hN
  intro x
  show dist (∫ s, (val x) s ⬝ᵥ vv s ∂σ) (P x (wN N)) < ε
  rw [hF, Real.dist_eq, ← integral_sub (hint1 x) (hint2 x N)]
  have hvN_int : Integrable (vN N) σ := hvint.indicator (hmeasset N)
  calc |∫ s, ((val x) s ⬝ᵥ vv s - (val x) s ⬝ᵥ vN N s) ∂σ|
      = ‖∫ s, (val x) s ⬝ᵥ (vv s - vN N s) ∂σ‖ := by
        rw [Real.norm_eq_abs]; congr 2; funext s; rw [dotProduct_sub]
    _ ≤ ∫ s, n * R0 * ‖vv s - vN N s‖ ∂σ :=
        norm_integral_le_of_norm_le ((hvint.sub hvN_int).norm.const_mul (n * R0)) (hxv x N)
    _ = n * R0 * ∫ s, ‖vv s - vN N s‖ ∂σ := integral_const_mul _ _
    _ ≤ n * R0 * (ε / (n * R0 + 1)) := by gcongr
    _ = ε * (n * R0 / (n * R0 + 1)) := by ring
    _ < ε * 1 := by
        gcongr
        rw [div_lt_one hK]; linarith
    _ = ε := mul_one ε

theorem compact_Xp {C : Set (Fin n → ℝ)} (hcv : Convex ℝ C) (hC : IsClosed C)
    (hb : Bornology.IsBounded C) :
    @IsCompact (Lp (Fin n → ℝ) ⊤ σ) (StochConvexProg.Duality.weakLinf σ n) (Xp σ C) := by
  let τ : TopologicalSpace (Lp (Fin n → ℝ) ⊤ σ) := TopologicalSpace.induced (Ψ σ n) inferInstance
  have hind : @Topology.IsInducing _ _ τ _ (Ψ σ n) := @Topology.IsInducing.mk _ _ τ _ _ rfl
  have hc1 : @IsCompact _ τ (Xp σ C) :=
    (@Topology.IsInducing.isCompact_iff _ _ τ _ _ _ hind).mpr (Ψ_image_compact hcv hC hb)
  have hcont : @ContinuousOn _ _ τ (StochConvexProg.Duality.weakLinf σ n) id (Xp σ C) := by
    rw [@continuousOn_iff_continuous_restrict _ _ τ (StochConvexProg.Duality.weakLinf σ n)]
    unfold StochConvexProg.Duality.weakLinf
    rw [continuous_iInf_rng]
    intro v
    rw [continuous_induced_rng]
    have hPc : @Continuous (Xp σ C) _ (@instTopologicalSpaceSubtype _ _ τ) _
        (fun x => Ψ σ n (x : Lp (Fin n → ℝ) ⊤ σ)) :=
      (@continuous_induced_dom _ _ (Ψ σ n) _).comp (@continuous_subtype_val _ τ _)
    exact @cont_of_unif S _ σ _ n C hb (Xp σ C) (@instTopologicalSpaceSubtype _ _ τ) _ hPc
      Subtype.val (fun x => x.2) (fun x => rfl) v
  have := @IsCompact.image_of_continuousOn _ _ τ (StochConvexProg.Duality.weakLinf σ n) _ _ hc1 hcont
  simpa using this

end Fa7CX

open StochConvexProg.Duality in
theorem solution {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsProbabilityMeasure σ] {n₁ n₂ m₁ m₂ : ℕ} (pr : Problem S σ n₁ n₂ m₁ m₂)
    (hC₁ : Bornology.IsBounded pr.C₁) (hC₂ : Bornology.IsBounded pr.C₂) :
    @IsCompact (XSpace σ n₁ n₂) (weakX σ n₁ n₂) pr.X₀ ∧
      @IsCompact (Lp (Fin n₂ → ℝ) ⊤ σ) (weakLinf σ n₂) pr.X₀' := by
  have h2 : @IsCompact (Lp (Fin n₂ → ℝ) ⊤ σ) (weakLinf σ n₂) pr.X₀' :=
    Fa7CX.compact_Xp pr.C₂_convex pr.C₂_closed hC₂
  refine ⟨?_, h2⟩
  have hC1c : IsCompact pr.C₁ := Metric.isCompact_of_isClosed_isBounded pr.C₁_closed hC₁
  have hprod := @IsCompact.prod _ _ _ (weakLinf σ n₂) _ _ hC1c h2
  have hcont : @Continuous _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂))
      (weakX σ n₁ n₂) id := by
    unfold weakX
    rw [continuous_iInf_rng]
    intro v
    rw [continuous_induced_rng]
    show @Continuous _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) _
      (fun x : XSpace σ n₁ n₂ => x.1 ⬝ᵥ v.1 + ∫ s, x.2 s ⬝ᵥ v.2 s ∂σ)
    have hA : @Continuous _ ℝ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) _
        (fun x : XSpace σ n₁ n₂ => x.1 ⬝ᵥ v.1) :=
      @Continuous.comp _ _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) _ _ Prod.fst
        (fun y : Fin n₁ → ℝ => y ⬝ᵥ v.1) (continuous_id.dotProduct continuous_const)
        (@continuous_fst _ _ _ (weakLinf σ n₂))
    have h3 : @Continuous _ ℝ (weakLinf σ n₂) _
        (fun x₂ : Lp (Fin n₂ → ℝ) ⊤ σ => ∫ s, x₂ s ⬝ᵥ v.2 s ∂σ) := by
      unfold weakLinf
      exact continuous_iInf_dom (i := v.2) continuous_induced_dom
    have hB : @Continuous _ ℝ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) _
        (fun x : XSpace σ n₁ n₂ => ∫ s, x.2 s ⬝ᵥ v.2 s ∂σ) :=
      @Continuous.comp _ _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) (weakLinf σ n₂) _
        Prod.snd _ h3 (@continuous_snd _ _ _ (weakLinf σ n₂))
    exact @Continuous.add _ _ _ _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂)) _ _ hA hB
  have := @IsCompact.image _ _ (@instTopologicalSpaceProd _ _ _ (weakLinf σ n₂))
    (weakX σ n₁ n₂) _ _ hprod hcont
  rw [Set.image_id] at this
  exact this
