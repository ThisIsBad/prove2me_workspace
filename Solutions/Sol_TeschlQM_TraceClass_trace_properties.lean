import Mathlib
import Definitions.Def_TeschlQM_Shared_compactOperators
import Definitions.Def_TeschlQM_TraceClass_schattenNorm
import Definitions.Def_TeschlQM_TraceClass_schattenClass
import Definitions.Def_TeschlQM_TraceClass_trace

set_option linter.unusedSectionVars false

namespace TeschlAux

open scoped InnerProductSpace ENNReal
open Filter Topology TeschlQM.TraceClass

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma on_hasSum_inner {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {c : ι → ℂ} {p : H}
    (h : HasSum (fun j => c j • e j) p) (i : ι) : ⟪e i, p⟫_ℂ = c i := by
  classical
  have h1 := h.mapL (innerSL ℂ (e i))
  have h2 : HasSum (fun j => (innerSL ℂ (e i)) (c j • e j)) (c i) := by
    convert hasSum_ite_eq i (c i) using 2 with j
    simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one,
      mul_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact h1.unique h2

lemma on_norm_sq {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {c : ι → ℂ} {p : H}
    (h : HasSum (fun j => c j • e j) p) : HasSum (fun j => ‖c j‖ ^ 2) (‖p‖ ^ 2) := by
  have h1 := h.mapL (innerSL ℂ p)
  have h2 : (fun j => (innerSL ℂ p) (c j • e j)) = fun j => ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
    ext j
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [← inner_conj_symm, on_hasSum_inner he h, RCLike.mul_conj]
    simp
  rw [h2, innerSL_apply_apply, inner_self_eq_norm_sq_to_K] at h1
  apply Complex.hasSum_ofReal.mp
  simpa using h1

lemma enorm_sq_eq (x : H) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma enorm_sq_eqC (x : ℂ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

lemma on_enorm_sq {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {c : ι → ℂ} {p : H}
    (h : HasSum (fun j => c j • e j) p) : ∑' j, ‖c j‖ₑ ^ 2 = ‖p‖ₑ ^ 2 := by
  have := on_norm_sq he h
  rw [enorm_sq_eq, ← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    this.summable]
  simp_rw [enorm_sq_eqC]

lemma parseval {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' n, ‖⟪b n, x⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  apply on_enorm_sq b.orthonormal
  simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr x

lemma bessel {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) (x : H) :
    ∑' n, ‖⟪e n, x⟫_ℂ‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  rw [enorm_sq_eq]
  simp_rw [enorm_sq_eqC]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (he.inner_products_summable x)]
  exact ENNReal.ofReal_le_ofReal (he.tsum_inner_products_le x)

variable [CompleteSpace H]

lemma on_summable {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) {c : ι → ℂ}
    (hc : Summable fun j => ‖c j‖ ^ 2) : Summable fun j => c j • e j := by
  have := (he.orthogonalFamily.summable_iff_norm_sq_summable (f := c)).mpr hc
  simpa using this

lemma bessel_split {ι : Type*} {e : ι → H} (he : Orthonormal ℂ e) (x : H) :
    ∃ p, HasSum (fun j => ⟪e j, x⟫_ℂ • e j) p ∧ ∀ j, ⟪e j, x - p⟫_ℂ = 0 := by
  obtain ⟨p, hp⟩ := on_summable he (he.inner_products_summable x) (c := fun j => ⟪e j, x⟫_ℂ)
  refine ⟨p, hp, fun j => ?_⟩
  rw [inner_sub_right, on_hasSum_inner he hp, sub_self]

/-- singular value data -/
structure SVD {ι : Type*} (K : H →L[ℂ] H) (f e : ι → H) (s : ι → ℝ) : Prop where
  hf : Orthonormal ℂ f
  he : Orthonormal ℂ e
  pos : ∀ j, 0 < s j
  sum : ∀ x, HasSum (fun j => ((s j : ℂ) * ⟪e j, x⟫_ℂ) • f j) (K x)
  lim : Tendsto s cofinite (𝓝 0)

namespace SVD
variable {ι : Type*} {K : H →L[ℂ] H} {f e : ι → H} {s : ι → ℝ}

lemma inner_f (h : SVD K f e s) (j : ι) (x : H) : ⟪f j, K x⟫_ℂ = s j * ⟪e j, x⟫_ℂ :=
  on_hasSum_inner h.hf (h.sum x) j

lemma adj_f (h : SVD K f e s) (j : ι) : ContinuousLinearMap.adjoint K (f j) = (s j : ℂ) • e j := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, h.inner_f, inner_smul_left]
  simp

lemma adj (h : SVD K f e s) : SVD (ContinuousLinearMap.adjoint K) e f s := by
  refine ⟨h.he, h.hf, h.pos, fun x => ?_, h.lim⟩
  obtain ⟨p, hp, hp0⟩ := bessel_split h.hf x
  have h1 : ContinuousLinearMap.adjoint K (x - p) = 0 := by
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    have := (h.sum y).mapL (innerSL ℂ (x - p))
    refine this.unique ?_
    convert hasSum_zero with j
    simp only [innerSL_apply_apply, inner_smul_right]
    rw [← inner_conj_symm (x - p), hp0]; simp
  have h2 : ContinuousLinearMap.adjoint K x = ContinuousLinearMap.adjoint K p := by
    rw [← sub_eq_zero, ← map_sub, h1]
  rw [h2]
  convert hp.mapL (ContinuousLinearMap.adjoint K) using 2 with j
  rw [map_smul, h.adj_f, smul_smul, mul_comm]

lemma apply_e (h : SVD K f e s) (j : ι) : K (e j) = (s j : ℂ) • f j := by
  simpa using h.adj.adj_f j

lemma fin_fiber (h : SVD K f e s) {r : ℝ} (hr : 0 < r) : {j | r ≤ s j}.Finite := by
  have := h.lim.eventually (gt_mem_nhds hr)
  simpa [Filter.eventually_cofinite, not_lt] using this

lemma mult (h : SVD K f e s) {μ : ℝ} (hμ : 0 < μ) :
    ENat.card {j // s j ^ 2 = μ} = singularMultiplicity K μ := by
  have hfin : {j | s j ^ 2 = μ}.Finite := by
    refine (h.fin_fiber (Real.sqrt_pos.mpr hμ)).subset fun j hj => ?_
    simp only [Set.mem_ofPred_eq] at hj ⊢
    rw [← hj, Real.sqrt_sq (h.pos j).le]
  have : Fintype {j // s j ^ 2 = μ} := hfin.fintype
  have hTe : ∀ j, (ContinuousLinearMap.adjoint K ∘L K) (e j) = ((s j ^ 2 : ℝ) : ℂ) • e j := by
    intro j
    rw [ContinuousLinearMap.comp_apply, h.apply_e, map_smul, h.adj_f, smul_smul]
    push_cast; ring_nf
  have hspan : Module.End.eigenspace
      ((ContinuousLinearMap.adjoint K ∘L K : H →L[ℂ] H) : H →ₗ[ℂ] H) (μ : ℂ) =
      Submodule.span ℂ (Set.range fun j : {j // s j ^ 2 = μ} => e j) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx
      have hx' : ContinuousLinearMap.adjoint K (K x) = (μ : ℂ) • x := hx
      have h1 := h.adj.sum (K x)
      simp_rw [h.inner_f] at h1
      rw [hx'] at h1
      have h0 : ∀ j ∉ hfin.toFinset, ((s j : ℂ) * ((s j : ℂ) * ⟪e j, x⟫_ℂ)) • e j = 0 := by
        intro j hj
        have hj' : s j ^ 2 ≠ μ := by simpa using hj
        have h3 := on_hasSum_inner h.he h1 j
        rw [inner_smul_right] at h3
        have : (((s j ^ 2 : ℝ) : ℂ) - μ) * ⟪e j, x⟫_ℂ = 0 := by
          push_cast; linear_combination -h3
        rcases mul_eq_zero.mp this with h4 | h4
        · exact absurd (by exact_mod_cast sub_eq_zero.mp h4) hj'
        · simp [h4]
      have h2 := h1.unique (hasSum_sum_of_ne_finset_zero h0)
      have h5 : x = (μ : ℂ)⁻¹ • ((μ : ℂ) • x) := by
        rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hμ.ne'), one_smul]
      rw [h5, h2]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j, by simpa using hj⟩, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      simp only [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      have := hTe j
      rw [hj] at this
      exact this
  have hli : LinearIndependent ℂ (fun j : {j // s j ^ 2 = μ} => e j) :=
    (h.he.comp _ Subtype.val_injective).linearIndependent
  rw [singularMultiplicity, hspan, rank_span hli, ← ENat.card,
    ENat.card_congr (Equiv.ofInjective _ hli.injective)]

lemma norm_eq (h : SVD K f e s) (p : ℝ) :
    schattenNorm p K = (∑' j, ENNReal.ofReal (s j) ^ p) ^ (1 / p) := by
  unfold schattenNorm
  congr 1
  let g : ι → {μ : ℝ // 0 < μ} := fun j => ⟨s j ^ 2, pow_pos (h.pos j) 2⟩
  rw [← (Equiv.sigmaFiberEquiv g).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun μ => ?_
  have h1 : ∀ j : {j // g j = μ}, ENNReal.ofReal (s (Equiv.sigmaFiberEquiv g ⟨μ, j⟩)) ^ p =
      ENNReal.ofReal (μ : ℝ) ^ (p / 2) := by
    rintro ⟨j, hj⟩
    have : (μ : ℝ) = s j ^ 2 := by rw [← hj]
    rw [this, ENNReal.ofReal_pow (h.pos j).le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp only [Equiv.sigmaFiberEquiv_apply]
    congr 1; push_cast; ring
  rw [tsum_congr h1, ENNReal.tsum_const, ← h.mult μ.2]
  congr 2
  exact ENat.card_congr (Equiv.subtypeEquivRight fun j => by simp [g, Subtype.ext_iff])

end SVD
end
end TeschlAux

namespace TeschlAux

open scoped InnerProductSpace ENNReal
open Filter Topology TeschlQM.TraceClass TeschlQM.Shared

section
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] 

lemma isCompact_of_mem [CompleteSpace H] {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) : IsCompactOperator K := by
  have : closure {K : H →L[ℂ] H | IsFiniteRank K} ⊆ {K | IsCompactOperator K} := by
    apply closure_minimal
    · intro F hF
      have : FiniteDimensional ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) := hF
      have h1 : IsCompactOperator (F.rangeRestrict) := by
        have : ProperSpace (LinearMap.range (F : H →ₗ[ℂ] H)) :=
          FiniteDimensional.proper_rclike ℂ _
        exact isCompactOperator_of_locallyCompactSpace_dom (F.rangeRestrict)
      exact h1.clm_comp (LinearMap.range (F : H →ₗ[ℂ] H)).subtypeL
    · exact isClosed_setOfPred_isCompactOperator
  exact this hK

lemma compact_add {K L : H →L[ℂ] H} (hK : K ∈ compactOperators H) (hL : L ∈ compactOperators H) :
    K + L ∈ compactOperators H := by
  refine map_mem_closure₂ continuous_add hK hL ?_
  intro A hA B hB
  have h1 : FiniteDimensional ℂ (LinearMap.range (A : H →ₗ[ℂ] H)) := hA
  have h2 : FiniteDimensional ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) := hB
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (A : H →ₗ[ℂ] H) ⊔
    LinearMap.range (B : H →ₗ[ℂ] H)) ?_
  rintro _ ⟨x, rfl⟩
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

lemma compact_mul_left (A : H →L[ℂ] H) {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) :
    A * K ∈ compactOperators H := by
  refine map_mem_closure (f := fun K => A * K) (continuous_const.mul continuous_id) hK ?_
  intro B hB
  have h2 : FiniteDimensional ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) := hB
  refine Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range (B : H →ₗ[ℂ] H)).map
    (A : H →ₗ[ℂ] H)) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨B x, ⟨x, rfl⟩, rfl⟩

lemma compact_mul_right (A : H →L[ℂ] H) {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) :
    K * A ∈ compactOperators H := by
  refine map_mem_closure (f := fun K => K * A) (continuous_id.mul continuous_const) hK ?_
  intro B hB
  have h2 : FiniteDimensional ℂ (LinearMap.range (B : H →ₗ[ℂ] H)) := hB
  refine Submodule.finiteDimensional_of_le (S₂ := (LinearMap.range (B : H →ₗ[ℂ] H))) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨A x, rfl⟩

lemma compact_smul (c : ℂ) {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) :
    c • K ∈ compactOperators H := by
  have := compact_mul_left (c • (1 : H →L[ℂ] H)) hK
  simpa using this

lemma compact_zero : (0 : H →L[ℂ] H) ∈ compactOperators H := by
  apply subset_closure
  change FiniteDimensional ℂ (LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H))
  have : LinearMap.range ((0 : H →L[ℂ] H) : H →ₗ[ℂ] H) = ⊥ := LinearMap.range_zero
  rw [this]
  infer_instance

variable [CompleteSpace H]

lemma exists_diag {ι : Type*} {f e : ι → H} (hf : Orthonormal ℂ f) (he : Orthonormal ℂ e)
    (c : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j, |c j| ≤ C) :
    ∃ D : H →L[ℂ] H, (∀ x, HasSum (fun j => ((c j : ℂ) * ⟪e j, x⟫_ℂ) • f j) (D x)) ∧ ‖D‖ ≤ C := by
  have hle : ∀ x j, ‖(c j : ℂ) * ⟪e j, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖⟪e j, x⟫_ℂ‖ ^ 2 := by
    intro x j
    rw [norm_mul, mul_pow]
    gcongr
    simpa using hc j
  have hsq : ∀ x, Summable fun j => ‖(c j : ℂ) * ⟪e j, x⟫_ℂ‖ ^ 2 := fun x =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (hle x)
      ((he.inner_products_summable x).mul_left _)
  have hs : ∀ x, Summable fun j => ((c j : ℂ) * ⟪e j, x⟫_ℂ) • f j := fun x =>
    on_summable hf (hsq x)
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ∑' j, ((c j : ℂ) * ⟪e j, x⟫_ℂ) • f j
      map_add' := by
        intro x y
        rw [← (hs x).tsum_add (hs y)]
        refine tsum_congr fun j => ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, ← (hs x).tsum_const_smul]
        refine tsum_congr fun j => ?_
        rw [inner_smul_right, smul_smul]; ring_nf }
  have hL : ∀ x, ‖L x‖ ≤ C * ‖x‖ := by
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    have h1 : ‖L x‖ ^ 2 = ∑' j, ‖(c j : ℂ) * ⟪e j, x⟫_ℂ‖ ^ 2 :=
      (on_norm_sq hf (hs x).hasSum).tsum_eq.symm
    rw [h1, mul_pow]
    calc _ ≤ ∑' j, C ^ 2 * ‖⟪e j, x⟫_ℂ‖ ^ 2 :=
          (hsq x).tsum_le_tsum (hle x) ((he.inner_products_summable x).mul_left _)
      _ ≤ _ := by
          rw [tsum_mul_left]
          gcongr
          exact he.tsum_inner_products_le x
  exact ⟨L.mkContinuous C hL, fun x => (hs x).hasSum, L.mkContinuous_norm_le hC hL⟩

lemma compact_of_sum {ι : Type*} {f e : ι → H} (hf : Orthonormal ℂ f) (he : Orthonormal ℂ e)
    {c : ι → ℝ} (hc : Tendsto c cofinite (𝓝 0)) {K : H →L[ℂ] H}
    (h : ∀ x, HasSum (fun j => ((c j : ℂ) * ⟪e j, x⟫_ℂ) • f j) (K x)) :
    K ∈ compactOperators H := by
  classical
  rw [compactOperators, Metric.mem_closure_iff]
  intro ε hε
  have hfin : {j | ¬ |c j| < ε / 2}.Finite := by
    have := hc.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨D, hD, hDn⟩ := exists_diag hf he (fun j => if |c j| < ε / 2 then c j else 0)
    (half_pos hε).le (fun j => by
      split_ifs with h
      · exact h.le
      · simpa using (half_pos hε).le)
  refine ⟨K - D, ?_, ?_⟩
  · have hfd : FiniteDimensional ℂ (Submodule.span ℂ (f '' {j | ¬ |c j| < ε / 2})) :=
      FiniteDimensional.span_of_finite ℂ (hfin.image f)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (f '' {j | ¬ |c j| < ε / 2})) ?_
    rintro _ ⟨x, rfl⟩
    have h1 := (h x).sub (hD x)
    have h2 := h1.unique (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) (by
      intro j hj
      have : |c j| < ε / 2 := by simpa using hj
      simp [this]))
    change K x - D x ∈ _
    rw [h2]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [← sub_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simpa using hj, rfl⟩)
  · rw [dist_eq_norm, sub_sub_cancel]
    exact hDn.trans_lt (half_lt_self hε)

lemma SVD.compact {ι : Type*} {K : H →L[ℂ] H} {f e : ι → H} {s : ι → ℝ} (h : SVD K f e s) :
    K ∈ compactOperators H := compact_of_sum h.hf h.he h.lim h.sum

lemma lim_of_compact {ι : Type*} {f e : ι → H} (hf : Orthonormal ℂ f) (he : Orthonormal ℂ e)
    {s : ι → ℝ} (hs : ∀ j, 0 < s j) {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (h : ∀ j, K (e j) = (s j : ℂ) • f j) : Tendsto s cofinite (𝓝 0) := by
  by_contra hcon
  rw [Metric.tendsto_nhds] at hcon
  push Not at hcon
  obtain ⟨ε, hε, hinf⟩ := hcon
  have hinf' : {j | ε ≤ s j}.Infinite := by
    intro hfin
    apply hinf
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun j hj => ?_
    simpa [abs_of_pos (hs j)] using hj
  let g := hinf'.natEmbedding
  have hc : IsCompact (closure (K '' Metric.closedBall 0 1)) :=
    hK.isCompact_closure_image_closedBall 1
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := fun n => K (e (g n))) (fun n =>
    subset_closure ⟨_, by simp [he.norm_eq_one], rfl⟩)
  have hcau := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcau
  obtain ⟨N, hN⟩ := hcau ε hε
  have h1 := hN (N + 1) (by omega)
  have hne : ((g (φ N) : ι)) ≠ g (φ (N + 1)) := by
    intro h2
    have := hφ.injective (g.injective (Subtype.ext h2))
    omega
  simp only [Function.comp_apply, h, dist_eq_norm] at h1
  have h2 : ‖⟪f (g (φ (N + 1))), (s (g (φ (N + 1))) : ℂ) • f (g (φ (N + 1))) -
      (s (g (φ N)) : ℂ) • f (g (φ N))⟫_ℂ‖ = s (g (φ (N + 1))) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hf.inner_eq_zero hne.symm,
      inner_self_eq_norm_sq_to_K, hf.norm_eq_one]
    simp [abs_of_pos (hs _)]
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (f (g (φ (N + 1)))) ((s (g (φ (N + 1))) : ℂ) • f (g (φ (N + 1))) -
      (s (g (φ N)) : ℂ) • f (g (φ N)))
  rw [h2, hf.norm_eq_one, one_mul] at h3
  have h4 : ε ≤ s (g (φ (N + 1))) := (g (φ (N + 1))).2
  linarith

lemma exists_svd {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) :
    ∃ (ι : Type u) (f e : ι → H) (s : ι → ℝ), SVD K f e s := by
  have hKc := isCompact_of_mem hK
  set T : H →L[ℂ] H := ContinuousLinearMap.adjoint K ∘L K with hT
  have hTc : IsCompactOperator T := hKc.clm_comp (ContinuousLinearMap.adjoint K)
  have hTin : ∀ x y, ⟪x, T y⟫_ℂ = ⟪K x, K y⟫_ℂ := fun x y =>
    ContinuousLinearMap.adjoint_inner_right K x (K y)
  have hTs : (T : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    rw [hTin, ← inner_conj_symm, hTin, inner_conj_symm]
  have hTs' : T.IsSymmetric := hTs
  let E : ℂ → Submodule ℂ H := fun μ => Module.End.eigenspace (T : H →ₗ[ℂ] H) μ
  have hE : ∀ {μ x}, x ∈ E μ ↔ T x = μ • x := fun {μ x} => Module.End.mem_eigenspace_iff
  have hfd : ∀ μ : ℂ, μ ≠ 0 → FiniteDimensional ℂ (E μ) := fun μ hμ =>
    ContinuousLinearMap.finite_dimensional_eigenspace hTc μ hμ
  let P := {μ : ℝ // 0 < μ}
  have : ∀ μ : P, FiniteDimensional ℂ (E ((μ : ℝ) : ℂ)) := fun μ =>
    hfd _ (by exact_mod_cast μ.2.ne')
  have hO : OrthogonalFamily ℂ (fun μ : P => E ((μ : ℝ) : ℂ))
      (fun μ => (E ((μ : ℝ) : ℂ)).subtypeₗᵢ) :=
    hTs.orthogonalFamily_eigenspaces.comp (γ := P) (f := fun μ => ((μ : ℝ) : ℂ))
      (fun a b hab => Subtype.ext (Complex.ofReal_injective hab))
  let b := fun μ : P => stdOrthonormalBasis ℂ (E ((μ : ℝ) : ℂ))
  have hon := hO.orthonormal_sigma_orthonormal (v_family := fun μ => ⇑(b μ))
    (fun μ => (b μ).orthonormal)
  let ι₀ := Σ μ : P, Fin (Module.finrank ℂ (E ((μ : ℝ) : ℂ)))
  let ι := ULift.{u} ι₀
  let e : ι → H := fun j => (b j.down.1 j.down.2 : H)
  let s : ι → ℝ := fun j => Real.sqrt j.down.1
  let f : ι → H := fun j => ((s j)⁻¹ : ℂ) • K (e j)
  have he : Orthonormal ℂ e := hon.comp (ULift.down : ι → ι₀) ULift.down_injective
  have hs : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr j.down.1.2
  have hs' : ∀ j, (s j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hs j).ne'
  have hTe : ∀ j, T (e j) = ((s j : ℂ) ^ 2) • e j := by
    intro j
    have h1 : T (e j) = ((j.down.1 : ℝ) : ℂ) • e j := hE.mp (b j.down.1 j.down.2).2
    rw [h1]
    congr 1
    rw [← Complex.ofReal_pow, Real.sq_sqrt j.down.1.2.le]
  have hf : Orthonormal ℂ f := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    simp only [f]
    rw [inner_smul_left, inner_smul_right, ← hTin, hTe, inner_smul_right,
      orthonormal_iff_ite.mp he]
    split_ifs with hij
    · subst hij
      simp only [map_inv₀, Complex.conj_ofReal]
      field_simp [hs' i]
    · simp
  have hKe : ∀ j, K (e j) = (s j : ℂ) • f j := by
    intro j
    simp only [f]
    rw [smul_smul, mul_inv_cancel₀ (hs' j), one_smul]
  have hker : ∀ y, (∀ j, ⟪e j, y⟫_ℂ = 0) → K y = 0 := by
    intro y hy
    have : CompleteSpace (E 0) := by
      have : IsClosed (E 0 : Set H) := by
        have : (E 0 : Set H) = T ⁻¹' {0} := by
          ext x; simp [hE]
        rw [this]
        exact isClosed_singleton.preimage T.continuous
      exact this.completeSpace_coe
    obtain ⟨z, hz, w, hw, hyzw⟩ := (E 0).exists_add_mem_mem_orthogonal y
    have hw0 : w ∈ (⨆ μ, Module.End.eigenspace (T : Module.End ℂ H) μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal]
      intro v hv
      by_cases hμ : μ = 0
      · subst hμ; exact (Submodule.mem_orthogonal _ _).mp hw v hv
      · by_cases hv0 : v = 0
        · simp [hv0]
        have hTv : T v = μ • v := hE.mp hv
        have h1 : ⟪v, z⟫_ℂ = 0 := by
          have h2 : ⟪T v, z⟫_ℂ = ⟪v, T z⟫_ℂ := hTs v z
          rw [hTv, hE.mp hz, inner_smul_left, zero_smul, inner_zero_right] at h2
          simpa [hμ] using h2
        have h2 : μ * ‖v‖ ^ 2 = (‖K v‖ ^ 2 : ℝ) := by
          have := hTin v v
          rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
          simpa using this
        have hv1 : 0 < ‖v‖ ^ 2 := by positivity
        have h3 : μ = ((‖K v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_div, ← h2]
          have : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hv0)
          push_cast
          field_simp
        have h4 : 0 < ‖K v‖ ^ 2 / ‖v‖ ^ 2 := by
          refine lt_of_le_of_ne (by positivity) (fun h5 => hμ ?_)
          rw [h3, ← h5]; simp
        generalize ‖K v‖ ^ 2 / ‖v‖ ^ 2 = r at h3 h4
        subst h3
        have hvy : ⟪v, y⟫_ℂ = 0 := by
          let r' : P := ⟨r, h4⟩
          have h6 := (b r').sum_repr ⟨v, hv⟩
          have h7 : v = ∑ k, (b r').repr ⟨v, hv⟩ k • (b r' k : H) := by
            have := congrArg (Subtype.val) h6
            simpa using this.symm
          rw [h7, sum_inner]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [inner_smul_left]
          have := hy ⟨⟨r', k⟩⟩
          simp only [e] at this
          rw [this, mul_zero]
        rw [hyzw, inner_add_right, h1, zero_add] at hvy
        exact hvy
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs',
      Submodule.mem_bot] at hw0
    rw [hw0, add_zero] at hyzw
    have h1 : T y = 0 := by rw [hyzw, hE.mp hz, zero_smul]
    have h2 := hTin y y
    rw [h1, inner_zero_right] at h2
    exact inner_self_eq_zero.mp h2.symm
  refine ⟨ι, f, e, s, hf, he, hs, fun x => ?_, lim_of_compact hf he hs hKc hKe⟩
  obtain ⟨p, hp, hp0⟩ := bessel_split he x
  have h1 : K x = K p := by rw [← sub_eq_zero, ← map_sub, hker _ hp0]
  rw [h1]
  convert hp.mapL K using 1
  funext j
  rw [mul_comm, mul_smul, ← hKe j, map_smul]

lemma compact_adj {K : H →L[ℂ] H} (hK : K ∈ compactOperators H) :
    ContinuousLinearMap.adjoint K ∈ compactOperators H := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  exact h.adj.compact

end
end TeschlAux

namespace TeschlAux

open scoped InnerProductSpace ENNReal
open Filter Topology TeschlQM.TraceClass TeschlQM.Shared

section ennreal

lemma tsum_le_of_fin {ι : Type*} {f : ι → ℝ≥0∞} {B : ℝ≥0∞} (h : ∀ s : Finset ι, ∑ i ∈ s, f i ≤ B) :
    ∑' i, f i ≤ B := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le h

lemma weight_tsum {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (w f : ι → ℝ≥0∞) (hw : ∑' k, w k ≤ 1) :
    (∑' k, f k * w k) ^ p ≤ ∑' k, f k ^ p * w k := by
  have hp0 : 0 < p := by linarith
  have h1 : ∑' k, f k * w k ≤ (∑' k, f k ^ p * w k) ^ p⁻¹ := by
    refine tsum_le_of_fin fun t => ?_
    have h2 := ENNReal.inner_le_weight_mul_Lp_of_nonneg t hp w f
    simp_rw [mul_comm (f _), mul_comm (f _ ^ p)]
    refine h2.trans ?_
    calc _ ≤ (1 : ℝ≥0∞) ^ (1 - p⁻¹) * (∑' k, w k * f k ^ p) ^ p⁻¹ := by
          gcongr
          · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp
          · exact (ENNReal.sum_le_tsum t).trans hw
          · exact ENNReal.sum_le_tsum t
      _ = _ := by rw [ENNReal.one_rpow, one_mul]
  calc _ ≤ ((∑' k, f k ^ p * w k) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

lemma cs_tsum {ι : Type*} (a b : ι → ℝ≥0∞) :
    ∑' i, a i * b i ≤ (∑' i, a i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, b i ^ 2) ^ (1 / 2 : ℝ) := by
  refine tsum_le_of_fin fun t => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq t a b Real.HolderConjugate.two_two
  refine h.trans ?_
  simp_rw [← ENNReal.rpow_natCast]
  push_cast
  gcongr
  · exact ENNReal.sum_le_tsum t
  · exact ENNReal.sum_le_tsum t

lemma cs_tsum_one {ι : Type*} (a b : ι → ℝ≥0∞) (ha : ∑' i, a i ^ 2 ≤ 1) (hb : ∑' i, b i ^ 2 ≤ 1) :
    ∑' i, a i * b i ≤ 1 := by
  refine (cs_tsum a b).trans ?_
  calc _ ≤ (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by gcongr
    _ = 1 := by simp

lemma mink_tsum {ι : Type*} {p : ℝ} (hp : 1 ≤ p) (a b : ι → ℝ≥0∞) :
    (∑' i, (a i + b i) ^ p) ^ (1 / p) ≤ (∑' i, a i ^ p) ^ (1 / p) + (∑' i, b i ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rw [one_div, ENNReal.rpow_inv_le_iff hp0]
  refine tsum_le_of_fin fun t => ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  refine (ENNReal.Lp_add_le t a b hp).trans ?_
  gcongr
  · exact ENNReal.sum_le_tsum t
  · exact ENNReal.sum_le_tsum t

lemma sqrt_sq' (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma sq_sqrt' (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end ennreal

section
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} {K : H →L[ℂ] H} {f e : ι → H} {s : ι → ℝ}

lemma enorm_ofReal {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_of_nonneg hr]

lemma bessel' {v : κ → H} (hv : Orthonormal ℂ v) (x : H) :
    ∑' n, ‖⟪x, v n⟫_ℂ‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (bessel hv x)
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

lemma parseval' (b : HilbertBasis κ ℂ H) (x : H) :
    ∑' n, ‖⟪x, b n⟫_ℂ‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  refine (tsum_congr fun n => ?_).trans (parseval b x)
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

lemma SVD.sum_pair_le (h : SVD K f e s) {p : ℝ} (hp : 1 ≤ p) {ψ φ : κ → H}
    (hψ : Orthonormal ℂ ψ) (hφ : Orthonormal ℂ φ) :
    ∑' j, ‖⟪ψ j, K (φ j)⟫_ℂ‖ₑ ^ p ≤ ∑' k, ENNReal.ofReal (s k) ^ p := by
  have hp0 : 0 < p := by linarith
  let w : κ → ι → ℝ≥0∞ := fun j k => ‖⟪e k, φ j⟫_ℂ‖ₑ * ‖⟪ψ j, f k⟫_ℂ‖ₑ
  have hw1 : ∀ j, ∑' k, w j k ≤ 1 := fun j =>
    cs_tsum_one _ _ ((bessel h.he _).trans (by rw [hφ.enorm_eq_one]; simp))
      ((bessel' h.hf _).trans (by rw [hψ.enorm_eq_one]; simp))
  have hw2 : ∀ k, ∑' j, w j k ≤ 1 := fun k =>
    cs_tsum_one _ _ ((bessel' hφ _).trans (by rw [h.he.enorm_eq_one]; simp))
      ((bessel hψ _).trans (by rw [h.hf.enorm_eq_one]; simp))
  have h1 : ∀ j, ‖⟪ψ j, K (φ j)⟫_ℂ‖ₑ ≤ ∑' k, ENNReal.ofReal (s k) * w j k := by
    intro j
    have h2 := (h.sum (φ j)).mapL (innerSL ℂ (ψ j))
    rw [innerSL_apply_apply] at h2
    rw [← h2.tsum_eq]
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun k => ?_))
    rw [innerSL_apply_apply, inner_smul_right, enorm_mul, enorm_mul, enorm_ofReal (h.pos k).le,
      mul_assoc]
  calc _ ≤ ∑' j, ∑' k, ENNReal.ofReal (s k) ^ p * w j k :=
        ENNReal.tsum_le_tsum fun j => (ENNReal.rpow_le_rpow (h1 j) hp0.le).trans
          (weight_tsum hp _ _ (hw1 j))
    _ = ∑' k, ENNReal.ofReal (s k) ^ p * ∑' j, w j k := by
        rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' k, ENNReal.ofReal (s k) ^ p * 1 := by gcongr with k; exact hw2 k
    _ = _ := by simp

lemma SVD.pair_self (h : SVD K f e s) (j : ι) : ⟪f j, K (e j)⟫_ℂ = s j := by
  rw [h.inner_f, inner_self_eq_norm_sq_to_K, h.he.norm_eq_one]; simp

lemma pair_le (hK : K ∈ compactOperators H) {p : ℝ} (hp : 1 ≤ p) {ψ φ : κ → H}
    (hψ : Orthonormal ℂ ψ) (hφ : Orthonormal ℂ φ) :
    (∑' j, ‖⟪ψ j, K (φ j)⟫_ℂ‖ₑ ^ p) ^ (1 / p) ≤ schattenNorm p K := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  rw [h.norm_eq]
  have hp0 : 0 ≤ 1 / p := by positivity
  exact ENNReal.rpow_le_rpow (h.sum_pair_le hp hψ hφ) hp0

lemma schatten_le (hK : K ∈ compactOperators H) {p : ℝ} {B : ℝ≥0∞}
    (hB : ∀ (κ : Type u) (ψ φ : κ → H), Orthonormal ℂ ψ → Orthonormal ℂ φ →
      (∑' j, ‖⟪ψ j, K (φ j)⟫_ℂ‖ₑ ^ p) ^ (1 / p) ≤ B) : schattenNorm p K ≤ B := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  rw [h.norm_eq]
  refine le_trans (le_of_eq ?_) (hB ι f e h.hf h.he)
  simp_rw [h.pair_self, enorm_ofReal (h.pos _).le]

lemma schatten_adj (hK : K ∈ compactOperators H) (p : ℝ) :
    schattenNorm p (ContinuousLinearMap.adjoint K) = schattenNorm p K := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  rw [h.norm_eq, h.adj.norm_eq]

lemma SVD.enorm_apply (h : SVD K f e s) (x : H) :
    ‖K x‖ₑ ^ 2 = ∑' j, ENNReal.ofReal (s j) ^ 2 * ‖⟪e j, x⟫_ℂ‖ₑ ^ 2 := by
  rw [← on_enorm_sq h.hf (h.sum x)]
  refine tsum_congr fun j => ?_
  rw [enorm_mul, mul_pow, enorm_ofReal (h.pos j).le]

lemma SVD.two_sq (h : SVD K f e s) :
    schattenNorm 2 K ^ 2 = ∑' j, ENNReal.ofReal (s j) ^ 2 := by
  rw [h.norm_eq, sqrt_sq']
  refine tsum_congr fun j => ?_
  rw [← ENNReal.rpow_natCast]; norm_num

lemma hs_onb (hK : K ∈ compactOperators H) (b : HilbertBasis κ ℂ H) :
    ∑' n, ‖K (b n)‖ₑ ^ 2 = schattenNorm 2 K ^ 2 := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  rw [h.two_sq]
  simp_rw [h.enorm_apply]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left, parseval', h.he.enorm_eq_one]; simp

lemma hs_ons (hK : K ∈ compactOperators H) {v : κ → H} (hv : Orthonormal ℂ v) :
    ∑' n, ‖K (v n)‖ₑ ^ 2 ≤ schattenNorm 2 K ^ 2 := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  rw [h.two_sq]
  simp_rw [h.enorm_apply]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [ENNReal.tsum_mul_left]
  calc _ ≤ ENNReal.ofReal (s j) ^ 2 * 1 := by
        gcongr
        refine (bessel' hv _).trans ?_
        rw [h.he.enorm_eq_one]; simp
    _ = _ := mul_one _

lemma one_eq (h : SVD K f e s) : schattenNorm 1 K = ∑' j, ENNReal.ofReal (s j) := by
  rw [h.norm_eq]; simp

end
end TeschlAux

namespace TeschlAux

open scoped InnerProductSpace ENNReal
open Filter Topology TeschlQM.TraceClass TeschlQM.Shared

section
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} {K : H →L[ℂ] H} {f e : ι → H} {s : ι → ℝ}

lemma le_of_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rw [← sq_sqrt' a, ← sq_sqrt' b]
  exact ENNReal.rpow_le_rpow h (by norm_num)

lemma hs_mul_left (A : H →L[ℂ] H) (hK : K ∈ compactOperators H) :
    schattenNorm 2 (A * K) ≤ ‖A‖ₑ * schattenNorm 2 K := by
  apply le_of_sq
  rw [mul_pow, ← hs_onb (compact_mul_left A hK) (someONB H), ← hs_onb hK (someONB H),
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_pow]
  gcongr
  exact A.le_opENorm _

lemma hs_mul_right (A : H →L[ℂ] H) (hK : K ∈ compactOperators H) :
    schattenNorm 2 (K * A) ≤ ‖A‖ₑ * schattenNorm 2 K := by
  have h := hs_mul_left (ContinuousLinearMap.adjoint A) (compact_adj hK)
  have h1 : ContinuousLinearMap.adjoint A * ContinuousLinearMap.adjoint K =
      ContinuousLinearMap.adjoint (K * A) := (ContinuousLinearMap.adjoint_comp K A).symm
  rw [h1, schatten_adj (compact_mul_right A hK), schatten_adj hK] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, ContinuousLinearMap.adjoint.norm_map]

lemma mul_hs_le {K₁ K₂ : H →L[ℂ] H} (h1 : K₁ ∈ compactOperators H) (h2 : K₂ ∈ compactOperators H) :
    schattenNorm 1 (K₁ * K₂) ≤ schattenNorm 2 K₁ * schattenNorm 2 K₂ := by
  refine schatten_le (compact_mul_left K₁ h2) fun κ ψ φ hψ hφ => ?_
  simp only [ENNReal.rpow_one, div_one]
  calc _ ≤ ∑' j, ‖ContinuousLinearMap.adjoint K₁ (ψ j)‖ₑ * ‖K₂ (φ j)‖ₑ := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have : ⟪ψ j, (K₁ * K₂) (φ j)⟫_ℂ = ⟪ContinuousLinearMap.adjoint K₁ (ψ j), K₂ (φ j)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left K₁ _ _).symm
        rw [this, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ ≤ _ := cs_tsum _ _
    _ ≤ (schattenNorm 2 K₁ ^ 2) ^ (1 / 2 : ℝ) * (schattenNorm 2 K₂ ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr
        · rw [← schatten_adj h1]
          exact hs_ons (compact_adj h1) hψ
        · exact hs_ons h2 hφ
    _ = _ := by rw [sq_sqrt', sq_sqrt']

lemma exists_svd_of (hf : Orthonormal ℂ f) (he : Orthonormal ℂ e) (hs : ∀ j, 0 < s j)
    (hl : Tendsto s cofinite (𝓝 0)) : ∃ D : H →L[ℂ] H, SVD D f e s := by
  obtain ⟨C, hC⟩ := hl.bddAbove_range_of_cofinite
  obtain ⟨D, hD, -⟩ := exists_diag hf he s (C := max C 0) (le_max_right _ _) (fun j => by
    rw [abs_of_pos (hs j)]
    exact (hC ⟨j, rfl⟩).trans (le_max_left _ _))
  exact ⟨D, hf, he, hs, hD, hl⟩

lemma factor (hK : K ∈ compactOperators H) : ∃ K₁ K₂ : H →L[ℂ] H, K₁ ∈ compactOperators H ∧
    K₂ ∈ compactOperators H ∧ K = K₁ * K₂ ∧ schattenNorm 2 K₁ ^ 2 = schattenNorm 1 K ∧
    schattenNorm 2 K₂ ^ 2 = schattenNorm 1 K := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  have hs : ∀ j, 0 < Real.sqrt (s j) := fun j => Real.sqrt_pos.mpr (h.pos j)
  have hl : Tendsto (fun j => Real.sqrt (s j)) cofinite (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h.lim
    rw [Real.sqrt_zero] at this
    exact this
  obtain ⟨K₁, h1⟩ := exists_svd_of h.hf h.he hs hl
  obtain ⟨K₂, h2⟩ := exists_svd_of h.he h.he hs hl
  have hsq : ∑' j, ENNReal.ofReal (Real.sqrt (s j)) ^ 2 = schattenNorm 1 K := by
    rw [one_eq h]
    refine tsum_congr fun j => ?_
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (h.pos j).le]
  refine ⟨K₁, K₂, h1.compact, h2.compact, ?_, by rw [h1.two_sq, hsq], by rw [h2.two_sq, hsq]⟩
  ext x
  refine (h.sum x).unique ?_
  have h3 := h1.sum (K₂ x)
  simp_rw [h2.inner_f, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (h.pos _).le] at h3
  exact h3

lemma schatten_zero {p : ℝ} (hp : 1 ≤ p) : schattenNorm p (0 : H →L[ℂ] H) = 0 := by
  have hp0 : 0 < p := by linarith
  refine le_antisymm (schatten_le compact_zero fun κ ψ φ _ _ => ?_) zero_le
  simp [ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]

lemma schatten_add {p : ℝ} (hp : 1 ≤ p) {L : H →L[ℂ] H} (hK : K ∈ compactOperators H)
    (hL : L ∈ compactOperators H) : schattenNorm p (K + L) ≤ schattenNorm p K + schattenNorm p L := by
  refine schatten_le (compact_add hK hL) fun κ ψ φ hψ hφ => ?_
  calc _ ≤ (∑' j, (‖⟪ψ j, K (φ j)⟫_ℂ‖ₑ + ‖⟪ψ j, L (φ j)⟫_ℂ‖ₑ) ^ p) ^ (1 / p) := by
        gcongr with j
        rw [add_apply, inner_add_right]
        exact enorm_add_le _ _
    _ ≤ _ := mink_tsum hp _ _
    _ ≤ _ := add_le_add (pair_le hK hp hψ hφ) (pair_le hL hp hψ hφ)

lemma schatten_smul_le {p : ℝ} (hp : 1 ≤ p) (c : ℂ) (hK : K ∈ compactOperators H) :
    schattenNorm p (c • K) ≤ ‖c‖ₑ * schattenNorm p K := by
  have hp0 : 0 < p := by linarith
  refine schatten_le (compact_smul c hK) fun κ ψ φ hψ hφ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (pair_le hK hp hψ hφ) ‖c‖ₑ)
  simp_rw [smul_apply, inner_smul_right, enorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

lemma schatten_smul {p : ℝ} (hp : 1 ≤ p) (c : ℂ) (hK : K ∈ compactOperators H) :
    schattenNorm p (c • K) = ‖c‖ₑ * schattenNorm p K := by
  refine le_antisymm (schatten_smul_le hp c hK) ?_
  by_cases hc : c = 0
  · simp [hc]
  have h := schatten_smul_le hp c⁻¹ (compact_smul c hK)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  calc _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * schattenNorm p (c • K)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hc, enorm_one, one_mul]

lemma opNorm_le_schatten {p : ℝ} (hp : 1 ≤ p) (hK : K ∈ compactOperators H) :
    ‖K‖ₑ ≤ schattenNorm p K := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK
  have hs : ∀ j, ENNReal.ofReal (s j) ≤ schattenNorm p K := by
    intro j
    rw [h.norm_eq, one_div, ENNReal.le_rpow_inv_iff hp0]
    exact ENNReal.le_tsum (f := fun j => ENNReal.ofReal (s j) ^ p) j
  refine ContinuousLinearMap.opENorm_le_bound _ fun x => le_of_sq ?_
  rw [h.enorm_apply, mul_pow]
  calc _ ≤ ∑' j, schattenNorm p K ^ 2 * ‖⟪e j, x⟫_ℂ‖ₑ ^ 2 := by
        gcongr with j; exact hs j
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact bessel h.he x

lemma schatten_complete {p : ℝ} (hp : 1 ≤ p) (Kseq : ℕ → H →L[ℂ] H)
    (hKs : ∀ n, Kseq n ∈ schattenClass H p)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, schattenNorm p (Kseq m - Kseq n) < ε) :
    ∃ K ∈ schattenClass H p, Tendsto (fun n => schattenNorm p (Kseq n - K)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hsub : ∀ {A B : H →L[ℂ] H}, A ∈ compactOperators H → B ∈ compactOperators H →
      A - B ∈ compactOperators H := by
    intro A B hA hB
    have := compact_add hA (compact_smul (-1) hB)
    simpa [sub_eq_add_neg] using this
  have hcau : CauchySeq Kseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := (opNorm_le_schatten hp (hsub (hKs m).1 (hKs n).1)).trans_lt (hN m hm n hn)
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at this
    rwa [dist_eq_norm]
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hcau
  have hKc : K ∈ compactOperators H :=
    isClosed_closure.mem_of_tendsto hK (Eventually.of_forall fun n => (hKs n).1)
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, schattenNorm p (Kseq m - K) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm => schatten_le (hsub (hKs m).1 hKc) fun κ ψ φ hψ hφ => ?_⟩
    rw [one_div, ENNReal.rpow_inv_le_iff hp0]
    refine tsum_le_of_fin fun t => ?_
    have hlim : Tendsto (fun n => ∑ j ∈ t, ‖⟪ψ j, (Kseq m - Kseq n) (φ j)⟫_ℂ‖ₑ ^ p) atTop
        (𝓝 (∑ j ∈ t, ‖⟪ψ j, (Kseq m - K) (φ j)⟫_ℂ‖ₑ ^ p)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      have hcont : Continuous fun A : H →L[ℂ] H => ‖⟪ψ j, (Kseq m - A) (φ j)⟫_ℂ‖ₑ ^ p := by
        refine (ENNReal.continuous_rpow_const (y := p)).comp (continuous_enorm.comp ?_)
        exact continuous_const.inner ((continuous_const.sub continuous_id).clm_apply
          continuous_const)
      exact (hcont.tendsto K).comp hK
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (ENNReal.sum_le_tsum t).trans ?_
    rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
    exact (pair_le (hsub (hKs m).1 (hKs n).1) hp hψ hφ).trans (hN m hm n hn).le
  refine ⟨K, ⟨hKc, ?_⟩, ?_⟩
  · obtain ⟨N, hN⟩ := key 1 one_pos
    have h1 : K = Kseq N + (-1 : ℂ) • (Kseq N - K) := by simp
    rw [h1]
    refine (schatten_add hp (hKs N).1 (compact_smul _ (hsub (hKs N).1 hKc))).trans_lt ?_
    rw [schatten_smul hp _ (hsub (hKs N).1 hKc)]
    refine ENNReal.add_lt_top.mpr ⟨(hKs N).2, ?_⟩
    simpa using (hN N le_rfl).trans_lt ENNReal.one_lt_top
  · rw [ENNReal.tendsto_atTop_zero]
    exact key

end
end TeschlAux

namespace TeschlAux

open scoped InnerProductSpace ENNReal
open Filter Topology TeschlQM.TraceClass TeschlQM.Shared

section
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} {K : H →L[ℂ] H} {f e : ι → H} {s : ι → ℝ}

lemma trace_aux (hs : ∑' j, ENNReal.ofReal (s j) ≠ ⊤) (hpos : ∀ j, 0 < s j) {x y : ι → H}
    {C D : ℝ} (hx : ∀ j, ‖x j‖ ≤ C) (hy : ∀ j, ‖y j‖ ≤ D) (b : HilbertBasis κ ℂ H) :
    HasSum (fun n => ∑' j, (s j : ℂ) * (⟪x j, b n⟫_ℂ * ⟪b n, y j⟫_ℂ))
      (∑' j, (s j : ℂ) * ⟪x j, y j⟫_ℂ) ∧
    ∀ n, Summable (fun j => (s j : ℂ) * (⟪x j, b n⟫_ℂ * ⟪b n, y j⟫_ℂ)) := by
  let F : ι × κ → ℂ := fun q => (s q.1 : ℂ) * (⟪x q.1, b q.2⟫_ℂ * ⟪b q.2, y q.1⟫_ℂ)
  have hin : ∀ j, ∑' n, ‖⟪x j, b n⟫_ℂ‖ₑ * ‖⟪b n, y j⟫_ℂ‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal D := by
    intro j
    refine (cs_tsum _ _).trans ?_
    rw [parseval', parseval, sq_sqrt', sq_sqrt', ← ofReal_norm, ← ofReal_norm]
    gcongr
    · exact hx j
    · exact hy j
  have hF : Summable F := by
    apply Summable.of_nnnorm
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have h1 : ∑' q, ‖F q‖ₑ ≤ (∑' j, ENNReal.ofReal (s j)) *
        (ENNReal.ofReal C * ENNReal.ofReal D) := by
      rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun j => ?_
      simp only [F, enorm_mul, enorm_ofReal (hpos _).le]
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact hin j
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hs
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h1
  have hF' : Summable fun q : κ × ι => F q.swap := hF.prod_symm
  refine ⟨?_, fun n => hF'.prod_factor n⟩
  have h2 : ∑' j, (s j : ℂ) * ⟪x j, y j⟫_ℂ = ∑' q : κ × ι, F q.swap := by
    have h3 : ∑' q : κ × ι, F q.swap = ∑' q, F q := (Equiv.prodComm κ ι).tsum_eq F
    rw [h3, hF.tsum_prod]
    refine tsum_congr fun j => ?_
    simp only [F]
    rw [tsum_mul_left, b.tsum_inner_mul_inner]
  rw [h2]
  exact hF'.hasSum.prod_fiberwise fun n => (hF'.prod_factor n).hasSum

lemma SVD.sum_ne_top (h : SVD K f e s) (hK : IsTraceClass K) :
    ∑' j, ENNReal.ofReal (s j) ≠ ⊤ := by
  rw [← one_eq h]; exact hK.2.ne

lemma SVD.trace_left (h : SVD K f e s) (hK : IsTraceClass K) (A : H →L[ℂ] H)
    (b : HilbertBasis κ ℂ H) :
    HasSum (fun n => ⟪b n, A (K (b n))⟫_ℂ) (∑' j, (s j : ℂ) * ⟪e j, A (f j)⟫_ℂ) := by
  obtain ⟨h1, h2⟩ := trace_aux (h.sum_ne_top hK) h.pos (x := e) (y := fun j => A (f j)) (C := 1)
    (D := ‖A‖ * 1) (fun j => (h.he.norm_eq_one j).le)
    (fun j => (A.le_opNorm _).trans (by rw [h.hf.norm_eq_one])) b
  convert h1 using 2 with n
  have h3 := ((h.sum (b n)).mapL A).mapL (innerSL ℂ (b n))
  rw [innerSL_apply_apply] at h3
  rw [← h3.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [map_smul, innerSL_apply_apply, inner_smul_right, mul_assoc]

lemma SVD.trace_right (h : SVD K f e s) (hK : IsTraceClass K) (A : H →L[ℂ] H)
    (b : HilbertBasis κ ℂ H) :
    HasSum (fun n => ⟪b n, K (A (b n))⟫_ℂ) (∑' j, (s j : ℂ) * ⟪e j, A (f j)⟫_ℂ) := by
  obtain ⟨h1, h2⟩ := trace_aux (h.sum_ne_top hK) h.pos
    (x := fun j => ContinuousLinearMap.adjoint A (e j)) (y := f)
    (C := ‖ContinuousLinearMap.adjoint A‖ * 1) (D := 1)
    (fun j => (ContinuousLinearMap.le_opNorm _ _).trans (by rw [h.he.norm_eq_one]))
    (fun j => (h.hf.norm_eq_one j).le) b
  simp_rw [ContinuousLinearMap.adjoint_inner_left] at h1
  convert h1 using 2 with n
  have h3 := ((h.sum (A (b n)))).mapL (innerSL ℂ (b n))
  rw [innerSL_apply_apply] at h3
  rw [← h3.tsum_eq]
  refine tsum_congr fun j => ?_
  rw [innerSL_apply_apply, inner_smul_right, mul_assoc]

lemma trace_hasSum (hK : IsTraceClass K) (b : HilbertBasis κ ℂ H) :
    HasSum (fun n => ⟪b n, K (b n)⟫_ℂ) (trace K) := by
  obtain ⟨ι, f, e, s, h⟩ := exists_svd hK.1
  have h1 := h.trace_left hK 1 b
  have h2 := h.trace_left hK 1 (someONB H)
  have h3 : trace K = ∑' j, (s j : ℂ) * ⟪e j, (1 : H →L[ℂ] H) (f j)⟫_ℂ := h2.tsum_eq
  rw [h3]
  exact h1

end
end TeschlAux

open TeschlQM.TraceClass
open scoped ComplexOrder

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K K₁ K₂ A : H →L[ℂ] H) (hK : IsTraceClass K) (hK₁ : IsTraceClass K₁)
    (hK₂ : IsTraceClass K₂) :
    (trace (K₁ + K₂) = trace K₁ + trace K₂ ∧ ∀ c : ℂ, trace (c • K) = c * trace K) ∧
    trace (ContinuousLinearMap.adjoint K) = starRingEnd ℂ (trace K) ∧
    (K₁ ≤ K₂ → trace K₁ ≤ trace K₂) ∧
    trace (A * K) = trace (K * A) := by
  have h := TeschlAux.trace_hasSum hK (someONB H)
  have h1 := TeschlAux.trace_hasSum hK₁ (someONB H)
  have h2 := TeschlAux.trace_hasSum hK₂ (someONB H)
  refine ⟨⟨?_, fun c => ?_⟩, ?_, fun hle => ?_, ?_⟩
  · rw [← (h1.add h2).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [add_apply, inner_add_right]
  · rw [← (h.mul_left c).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [smul_apply, inner_smul_right]
  · have h3 := h.map (starRingEnd ℂ) Complex.continuous_conj
    rw [← h3.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, Function.comp_apply, inner_conj_symm]
  · refine hasSum_le (fun n => ?_) h1 h2
    have hpos : (K₂ - K₁).IsPositive := (ContinuousLinearMap.le_def _ _).mp hle
    have := hpos.inner_nonneg_right (someONB H n)
    rw [sub_apply, inner_sub_right] at this
    exact sub_nonneg.mp this
  · obtain ⟨ι, f, e, s, hs⟩ := TeschlAux.exists_svd hK.1
    exact (hs.trace_left hK A (someONB H)).tsum_eq.trans
      (hs.trace_right hK A (someONB H)).tsum_eq.symm
