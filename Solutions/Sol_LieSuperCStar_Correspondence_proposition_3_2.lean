import Mathlib
import Definitions.Def_LieSuperCStar_Correspondence_Setting

set_option linter.style.haveILetI false


noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Gb5

/-- the bilinear map governing the derivative of `e ↦ L (Θ e) w`. -/
def dL {E V B W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : B →L[ℝ] V →L[ℝ] W) : (E →L[ℝ] B) →L[ℝ] V →L[ℝ] (E →L[ℝ] W) :=
  ((ContinuousLinearMap.compL ℝ E B W).comp L.flip).flip

lemma dL_apply {E V B W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : B →L[ℝ] V →L[ℝ] W) (T : E →L[ℝ] B) (w : V) : dL L T w = (L.flip w).comp T := rfl

theorem contDiffOn_integral_aux
    {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    [IsManifold I ∞ N] [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N}
    [IsFiniteMeasureOnCompacts μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : N → V) (hu : Continuous u) {U : Set E} (hU : IsOpen U) {K : Set N} (hK : IsCompact K)
    (n : ℕ) :
    ∀ {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W]
      [NormedSpace ℝ W] [CompleteSpace W] (L : B →L[ℝ] V →L[ℝ] W) (Θ : N → E → B),
      ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (Function.uncurry Θ) (univ ×ˢ U) →
      (∀ k e, e ∈ U → k ∉ K → Θ k e = 0) →
      ContDiffOn ℝ n (fun e => ∫ k, L (Θ k e) (u k) ∂μ) U := by
  induction n with
  | zero =>
    intro B W _ _ _ _ _ L Θ hΘ hsupp
    rw [Nat.cast_zero, contDiffOn_zero]
    have h1 : ContinuousOn (fun p : E × N => Θ p.2 p.1) (U ×ˢ univ) := by
      have := hΘ.continuousOn.comp continuous_swap.continuousOn
        (fun p (hp : p ∈ U ×ˢ univ) => (⟨mem_univ _, hp.1⟩ : (Prod.swap p) ∈ univ ×ˢ U))
      exact this
    have h2 : ContinuousOn (fun p : E × N => L (Θ p.2 p.1) (u p.2)) (U ×ˢ univ) :=
      (L.continuous.comp_continuousOn h1).clm_apply (hu.comp continuous_snd).continuousOn
    exact continuousOn_integral_of_compact_support (f := fun e k => L (Θ k e) (u k)) hK h2
      (fun e k he hk => by simp [hsupp k e he hk])
  | succ n ih =>
    intro B W _ _ _ _ _ L Θ hΘ hsupp
    have hΘk : ∀ k, ContDiffOn ℝ ∞ (Θ k) U := fun k => by
      have h2 : ContMDiffOn 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) ∞ (fun e : E => (k, e)) U :=
        (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      have : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (Θ k) U :=
        hΘ.comp h2 (fun e he => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
      exact contMDiffOn_iff_contDiffOn.1 this
    have hderiv : ∀ k, ∀ e ∈ U, HasFDerivAt (Θ k) (fderiv ℝ (Θ k) e) e := fun k e he =>
      (((hΘk k).differentiableOn (by simp) e he).differentiableAt
        (hU.mem_nhds he)).hasFDerivAt
    let Θ' : N → E → (E →L[ℝ] B) := fun k e => fderiv ℝ (Θ k) e
    have hΘ' : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] B) ∞ (Function.uncurry Θ')
        (univ ×ˢ U) := by
      intro p hp
      have hpU : univ ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds hp
      have h0 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (Function.uncurry Θ) p :=
        (hΘ p hp).contMDiffAt hpU
      have h1 : ContMDiffAt ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞
          (Function.uncurry (fun (q : N × E) (e : E) => Θ q.1 e)) (p, p.2) := by
        have hm : ContMDiffAt ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
            (fun r : (N × E) × E => (r.1.1, r.2)) (p, p.2) :=
          (contMDiffAt_fst.fst).prodMk contMDiffAt_snd
        exact h0.comp (p, p.2) hm
      have h2 := ContMDiffAt.mfderiv (fun (q : N × E) (e : E) => Θ q.1 e) Prod.snd h1
        contMDiffAt_snd (ENat.coe_top_add_one).le
      have h3 : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, B) (Prod.snd : N × E → E)
          (fun x => Θ x.1 x.2) (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (fun e => Θ x.1 e) x.2) p =
          fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (fun e => Θ x.1 e) x.2 :=
        inTangentCoordinates_model_space _ _ _ _
      rw [h3] at h2
      refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards with q
      rw [mfderiv_eq_fderiv]
      rfl
    have hsupp' : ∀ k e, e ∈ U → k ∉ K → Θ' k e = 0 := by
      intro k e he hk
      have : Θ k =ᶠ[𝓝 e] fun _ => 0 := by
        filter_upwards [hU.mem_nhds he] with e' he' using hsupp k e' he' hk
      simp only [Θ', this.fderiv_eq, fderiv_const_apply]
    have hcontk : ∀ e ∈ U, Continuous (fun k => L (Θ k e) (u k)) := by
      intro e he
      have : Continuous (fun k => Θ k e) :=
        hΘ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun k => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
      exact (L.continuous.comp this).clm_apply hu
    have hcontk' : ∀ e ∈ U, Continuous (fun k => dL L (Θ' k e) (u k)) := by
      intro e he
      have : Continuous (fun k => Θ' k e) :=
        hΘ'.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
          (fun k => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
      exact ((dL L).continuous.comp this).clm_apply hu
    have hcont2 : ContinuousOn (fun p : E × N => dL L (Θ' p.2 p.1) (u p.2)) (U ×ˢ univ) := by
      have h1 : ContinuousOn (fun p : E × N => Θ' p.2 p.1) (U ×ˢ univ) := by
        have := hΘ'.continuousOn.comp continuous_swap.continuousOn
          (fun p (hp : p ∈ U ×ˢ univ) => (⟨mem_univ _, hp.1⟩ : (Prod.swap p) ∈ univ ×ˢ U))
        exact this
      exact ((dL L).continuous.comp_continuousOn h1).clm_apply (hu.comp continuous_snd).continuousOn
    have hF : ∀ e₀ ∈ U, HasFDerivAt (fun e => ∫ k, L (Θ k e) (u k) ∂μ)
        (∫ k, dL L (Θ' k e₀) (u k) ∂μ) e₀ := by
      intro e₀ he₀
      obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hU e₀ he₀
      have hcb : closedBall e₀ (ε / 2) ⊆ U :=
        (closedBall_subset_ball (by linarith)).trans hε
      have hbU : ball e₀ (ε / 2) ⊆ U := ball_subset_closedBall.trans hcb
      have hcomp : IsCompact (closedBall e₀ (ε / 2) ×ˢ K) := (isCompact_closedBall _ _).prod hK
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
        (hcont2.mono (prod_mono hcb (subset_univ _)))
      have hKm : MeasurableSet K := hK.isClosed.measurableSet
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := K.indicator (fun _ => C))
        (F := fun e k => L (Θ k e) (u k)) (F' := fun e k => dL L (Θ' k e) (u k))
        (ball_mem_nhds e₀ (half_pos εpos)) ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hU.mem_nhds he₀] with e he
        exact ((hcontk e he).stronglyMeasurable_of_support_subset_isCompact hK
          (Function.support_subset_iff'.2 (fun k hk => by simp [hsupp k e he hk]))).aestronglyMeasurable
      · exact (hcontk e₀ he₀).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK (fun k hk => by simp [hsupp k e₀ he₀ hk]))
      · exact ((hcontk' e₀ he₀).stronglyMeasurable_of_support_subset_isCompact hK
          (Function.support_subset_iff'.2
            (fun k hk => by simp [hsupp' k e₀ he₀ hk]))).aestronglyMeasurable
      · refine Eventually.of_forall (fun k e he => ?_)
        by_cases hk : k ∈ K
        · rw [indicator_of_mem hk]
          exact hC (e, k) ⟨ball_subset_closedBall he, hk⟩
        · rw [indicator_of_notMem hk, hsupp' k e (hbU he) hk]
          simp
      · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_ne_top)
      · refine Eventually.of_forall (fun k e he => ?_)
        have h1 := ((L.flip (u k)).hasFDerivAt).comp e (hderiv k e (hbU he))
        have h2 : (fun e => L (Θ k e) (u k)) = (L.flip (u k)) ∘ Θ k := by
          funext e; simp
        rw [h2]
        exact h1
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun e he => (hF e he).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · exact (ih (dL L) Θ' hΘ' hsupp').congr (fun e he => (hF e he).fderiv)

end Gb5



noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff Pointwise

namespace Gb5

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

theorem lie_t2 (E : Type) {G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] : T2Space G := by
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  have : T1Space G := ChartedSpace.t1Space (H := E) (M := G)
  infer_instance

/-- Smoothness of a convolution-type integral on a Lie group. -/
theorem smooth_conv {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : G → ℂ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f)
    (u : G → H) (hu : Continuous u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (fun g => ∫ k, f (g⁻¹ * k) • u k ∂μ) := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  haveI : T2Space G := lie_t2 E
  intro g₀
  let φ := chartAt E g₀
  have hg₀ : φ g₀ ∈ φ.target := φ.map_source (mem_chart_source E g₀)
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.1 φ.open_target (φ g₀) hg₀
  have hcbU : closedBall (φ g₀) (r / 2) ⊆ φ.target :=
    (closedBall_subset_ball (by linarith)).trans hr
  have hbU : ball (φ g₀) (r / 2) ⊆ φ.target := ball_subset_closedBall.trans hcbU
  let K : Set G := (φ.symm '' closedBall (φ g₀) (r / 2)) * tsupport f
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hcbU)).mul hfc
  let Θ : G → E → ℂ := fun k e => f ((φ.symm e)⁻¹ * k)
  have hΘ : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞ (Function.uncurry Θ)
      (univ ×ˢ ball (φ g₀) (r / 2)) := by
    have h1 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × E => φ.symm p.2)
        (univ ×ˢ ball (φ g₀) (r / 2)) :=
      ((contMDiffOn_chart_symm (x := g₀)).mono hbU).comp contMDiff_snd.contMDiffOn
        (fun p (hp : p ∈ univ ×ˢ ball (φ g₀) (r / 2)) => hp.2)
    exact hf.comp_contMDiffOn (h1.inv.mul contMDiff_fst.contMDiffOn)
  have hsupp : ∀ k e, e ∈ ball (φ g₀) (r / 2) → k ∉ K → Θ k e = 0 := by
    intro k e he hk
    by_contra hne
    apply hk
    have h1 : (φ.symm e)⁻¹ * k ∈ tsupport f := subset_tsupport _ hne
    have h2 : φ.symm e ∈ φ.symm '' closedBall (φ g₀) (r / 2) :=
      mem_image_of_mem _ (ball_subset_closedBall he)
    simpa using Set.mul_mem_mul h2 h1
  have hΛ : ContDiffOn ℝ ∞
      (fun e => ∫ k, ContinuousLinearMap.lsmul ℝ ℂ (Θ k e) (u k) ∂μ) (ball (φ g₀) (r / 2)) :=
    contDiffOn_infty.2 fun n =>
      contDiffOn_integral_aux (I := 𝓘(ℝ, E)) u hu isOpen_ball hK n _ Θ hΘ hsupp
  have hnhds : φ.source ∩ φ ⁻¹' ball (φ g₀) (r / 2) ∈ 𝓝 g₀ :=
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source E g₀, mem_ball_self (half_pos rpos)⟩
  have hev : (fun g => ∫ k, f (g⁻¹ * k) • u k ∂μ) =ᶠ[𝓝 g₀]
      (fun e => ∫ k, ContinuousLinearMap.lsmul ℝ ℂ (Θ k e) (u k) ∂μ) ∘ φ := by
    filter_upwards [hnhds] with g hg
    simp [Θ, φ.left_inv hg.1]
  have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ g₀ :=
    (contMDiffOn_chart (x := g₀)).contMDiffAt (φ.open_source.mem_nhds (mem_chart_source E g₀))
  have hc := (hΛ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos rpos)))).comp_contMDiffAt hφ
  exact hc.congr_of_eventuallyEq hev

/-- Gårding: an integrated vector has a smooth orbit. -/
theorem garding {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (hπ : ∀ v, Continuous fun g => π g v)
    (f : G → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) (v : H) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (fun g => π g (∫ k, f k • π k v ∂μ)) := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  have hmul : ∀ a b : G, ∀ w : H, π (a * b) w = π a (π b w) := fun a b w => by
    rw [map_mul]; rfl
  have heq : (fun g => π g (∫ k, f k • π k v ∂μ)) = fun g => ∫ k, f (g⁻¹ * k) • π k v ∂μ := by
    funext g
    calc π g (∫ k, f k • π k v ∂μ) = ∫ k, π g (f k • π k v) ∂μ :=
          ((π g).toLinearIsometry.integral_comp_comm _).symm
      _ = ∫ k, f k • π (g * k) v ∂μ := by
          congr 1; funext k; rw [hmul, map_smul]
      _ = ∫ k, f (g⁻¹ * k) • π k v ∂μ := by
          have := integral_mul_left_eq_self (μ := μ) (fun k => f (g⁻¹ * k) • π k v) g
          simp only [inv_mul_cancel_left] at this
          exact this
  rw [heq]
  exact smooth_conv μ f hf hfc (fun k => π k v) (hπ v)

end Gb5



noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff Pointwise

namespace Gb5

theorem partial_smooth
    {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    [IsManifold I ∞ N]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set E} (hU : IsOpen U) (Θ : N → E → B)
    (hΘ : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (Function.uncurry Θ) (univ ×ˢ U)) :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] B) ∞
      (Function.uncurry fun k e => fderiv ℝ (Θ k) e) (univ ×ˢ U) := by
  intro p hp
  have hpU : univ ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds hp
  have h0 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (Function.uncurry Θ) p :=
    (hΘ p hp).contMDiffAt hpU
  have h1 : ContMDiffAt ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞
      (Function.uncurry (fun (q : N × E) (e : E) => Θ q.1 e)) (p, p.2) := by
    have hm : ContMDiffAt ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
        (fun r : (N × E) × E => (r.1.1, r.2)) (p, p.2) :=
      (contMDiffAt_fst.fst).prodMk contMDiffAt_snd
    exact h0.comp (p, p.2) hm
  have h2 := ContMDiffAt.mfderiv (fun (q : N × E) (e : E) => Θ q.1 e) Prod.snd h1
    contMDiffAt_snd (ENat.coe_top_add_one).le
  have h3 : inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, B) (Prod.snd : N × E → E)
      (fun x => Θ x.1 x.2) (fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (fun e => Θ x.1 e) x.2) p =
      fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (fun e => Θ x.1 e) x.2 :=
    inTangentCoordinates_model_space _ _ _ _
  rw [h3] at h2
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards with q
  rw [mfderiv_eq_fderiv]
  rfl

theorem hasFDerivAt_integral'
    {EN HN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    [IsManifold I ∞ N] [T2Space N] [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N}
    [IsFiniteMeasureOnCompacts μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : N → V) (hu : Continuous u) {U : Set E} (hU : IsOpen U) {K : Set N} (hK : IsCompact K)
    {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (L : B →L[ℝ] V →L[ℝ] W) (Θ : N → E → B)
    (hΘ : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (Function.uncurry Θ) (univ ×ˢ U))
    (hsupp : ∀ k e, e ∈ U → k ∉ K → Θ k e = 0) (e₀ : E) (he₀ : e₀ ∈ U) :
    HasFDerivAt (fun e => ∫ k, L (Θ k e) (u k) ∂μ)
      (∫ k, dL L (fderiv ℝ (Θ k) e₀) (u k) ∂μ) e₀ := by
  have hΘk : ∀ k, ContDiffOn ℝ ∞ (Θ k) U := fun k => by
    have h2 : ContMDiffOn 𝓘(ℝ, E) (I.prod 𝓘(ℝ, E)) ∞ (fun e : E => (k, e)) U :=
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    have : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (Θ k) U :=
      hΘ.comp h2 (fun e he => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
    exact contMDiffOn_iff_contDiffOn.1 this
  have hderiv : ∀ k, ∀ e ∈ U, HasFDerivAt (Θ k) (fderiv ℝ (Θ k) e) e := fun k e he =>
    (((hΘk k).differentiableOn (by simp) e he).differentiableAt
      (hU.mem_nhds he)).hasFDerivAt
  let Θ' : N → E → (E →L[ℝ] B) := fun k e => fderiv ℝ (Θ k) e
  have hΘ' : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] B) ∞ (Function.uncurry Θ')
      (univ ×ˢ U) := partial_smooth hU Θ hΘ
  have hsupp' : ∀ k e, e ∈ U → k ∉ K → Θ' k e = 0 := by
    intro k e he hk
    have : Θ k =ᶠ[𝓝 e] fun _ => 0 := by
      filter_upwards [hU.mem_nhds he] with e' he' using hsupp k e' he' hk
    simp only [Θ', this.fderiv_eq, fderiv_const_apply]
  have hcontk : ∀ e ∈ U, Continuous (fun k => L (Θ k e) (u k)) := by
    intro e he
    have : Continuous (fun k => Θ k e) :=
      hΘ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun k => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
    exact (L.continuous.comp this).clm_apply hu
  have hcontk' : ∀ e ∈ U, Continuous (fun k => dL L (Θ' k e) (u k)) := by
    intro e he
    have : Continuous (fun k => Θ' k e) :=
      hΘ'.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun k => (⟨mem_univ _, he⟩ : (k, e) ∈ univ ×ˢ U))
    exact ((dL L).continuous.comp this).clm_apply hu
  have hcont2 : ContinuousOn (fun p : E × N => dL L (Θ' p.2 p.1) (u p.2)) (U ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : E × N => Θ' p.2 p.1) (U ×ˢ univ) := by
      have := hΘ'.continuousOn.comp continuous_swap.continuousOn
        (fun p (hp : p ∈ U ×ˢ univ) => (⟨mem_univ _, hp.1⟩ : (Prod.swap p) ∈ univ ×ˢ U))
      exact this
    exact ((dL L).continuous.comp_continuousOn h1).clm_apply (hu.comp continuous_snd).continuousOn
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hU e₀ he₀
  have hcb : closedBall e₀ (ε / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hε
  have hbU : ball e₀ (ε / 2) ⊆ U := ball_subset_closedBall.trans hcb
  have hcomp : IsCompact (closedBall e₀ (ε / 2) ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hcont2.mono (prod_mono hcb (subset_univ _)))
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := K.indicator (fun _ => C))
    (F := fun e k => L (Θ k e) (u k)) (F' := fun e k => dL L (Θ' k e) (u k))
    (ball_mem_nhds e₀ (half_pos εpos)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds he₀] with e he
    exact ((hcontk e he).stronglyMeasurable_of_support_subset_isCompact hK
      (Function.support_subset_iff'.2 (fun k hk => by simp [hsupp k e he hk]))).aestronglyMeasurable
  · exact (hcontk e₀ he₀).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun k hk => by simp [hsupp k e₀ he₀ hk]))
  · exact ((hcontk' e₀ he₀).stronglyMeasurable_of_support_subset_isCompact hK
      (Function.support_subset_iff'.2
        (fun k hk => by simp [hsupp' k e₀ he₀ hk]))).aestronglyMeasurable
  · refine Eventually.of_forall (fun k e he => ?_)
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk]
      exact hC (e, k) ⟨ball_subset_closedBall he, hk⟩
    · rw [indicator_of_notMem hk, hsupp' k e (hbU he) hk]
      simp
  · exact (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_ne_top)
  · refine Eventually.of_forall (fun k e he => ?_)
    have h1 := ((L.flip (u k)).hasFDerivAt).comp e (hderiv k e (hbU he))
    have h2 : (fun e => L (Θ k e) (u k)) = (L.flip (u k)) ∘ Θ k := by
      funext e; simp
    rw [h2]
    exact h1

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

/-- The derivative of a test function along `x` (left-regular action), in chart coordinates. -/
def dTest (f : G → ℂ) (x : E) : G → ℂ := fun k =>
  fderiv ℝ (fun e => f (((chartAt E (1 : G)).symm e)⁻¹ * k)) (chartAt E (1 : G) 1) x

/-- Chart data around the identity. -/
theorem chart_data (f : G → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ r > 0, closedBall (chartAt E (1 : G) 1) r ⊆ (chartAt E (1 : G)).target ∧
      ∃ K : Set G, IsCompact K ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℂ) ∞
        (Function.uncurry fun k e => f (((chartAt E (1 : G)).symm e)⁻¹ * k))
        (univ ×ˢ ball (chartAt E (1 : G) 1) r) ∧
      ∀ k e, e ∈ ball (chartAt E (1 : G) 1) r → k ∉ K →
        f (((chartAt E (1 : G)).symm e)⁻¹ * k) = 0 := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  let φ := chartAt E (1 : G)
  have hg₀ : φ 1 ∈ φ.target := φ.map_source (mem_chart_source E 1)
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.1 φ.open_target (φ 1) hg₀
  have hcbU : closedBall (φ 1) (r / 2) ⊆ φ.target :=
    (closedBall_subset_ball (by linarith)).trans hr
  have hbU : ball (φ 1) (r / 2) ⊆ φ.target := ball_subset_closedBall.trans hcbU
  refine ⟨r / 2, half_pos rpos, hcbU, (φ.symm '' closedBall (φ 1) (r / 2)) * tsupport f,
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hcbU)).mul hfc,
    ?_, ?_⟩
  · have h1 : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × E => φ.symm p.2)
        (univ ×ˢ ball (φ 1) (r / 2)) :=
      ((contMDiffOn_chart_symm (x := (1 : G))).mono hbU).comp contMDiff_snd.contMDiffOn
        (fun p (hp : p ∈ univ ×ˢ ball (φ 1) (r / 2)) => hp.2)
    exact hf.comp_contMDiffOn (h1.inv.mul contMDiff_fst.contMDiffOn)
  · intro k e he hk
    by_contra hne
    apply hk
    have h1 : (φ.symm e)⁻¹ * k ∈ tsupport f := subset_tsupport _ hne
    have h2 : φ.symm e ∈ φ.symm '' closedBall (φ 1) (r / 2) :=
      mem_image_of_mem _ (ball_subset_closedBall he)
    simpa using Set.mul_mem_mul h2 h1

theorem dTest_smooth (f : G → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f) (x : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (dTest f x) ∧ HasCompactSupport (dTest f x) := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  haveI : T2Space G := lie_t2 E
  obtain ⟨r, rpos, -, K, hK, hΘ, hsupp⟩ := chart_data f hf hfc
  have he₀ : chartAt E (1 : G) 1 ∈ ball (chartAt E (1 : G) 1) r := mem_ball_self rpos
  have hΘ' := partial_smooth isOpen_ball _ hΘ
  constructor
  · have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] ℂ) ∞
        (fun k : G => fderiv ℝ (fun e => f (((chartAt E (1 : G)).symm e)⁻¹ * k))
          (chartAt E (1 : G) 1)) :=
      hΘ'.comp_contMDiff (contMDiff_id.prodMk contMDiff_const)
        (fun k => (⟨mem_univ _, he₀⟩ : (k, chartAt E (1 : G) 1) ∈ univ ×ˢ _))
    exact h1.clm_apply contMDiff_const
  · refine HasCompactSupport.intro hK (fun k hk => ?_)
    have : (fun e => f (((chartAt E (1 : G)).symm e)⁻¹ * k)) =ᶠ[𝓝 (chartAt E (1 : G) 1)]
        fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds he₀] with e' he' using hsupp k e' he' hk
    simp only [dTest, this.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- Derivative of a Gårding vector along the identity. -/
theorem deriv_formula {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (hπ : ∀ v, Continuous fun g => π g v)
    (f : G → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) (v : H)
    (x : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (fun g => π g (∫ k, f k • π k v ∂μ)) 1 x =
      ∫ k, dTest f x k • π k v ∂μ := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  haveI : T2Space G := lie_t2 E
  have hmul : ∀ a b : G, ∀ w : H, π (a * b) w = π a (π b w) := fun a b w => by
    rw [map_mul]; rfl
  have heq : (fun g => π g (∫ k, f k • π k v ∂μ)) = fun g => ∫ k, f (g⁻¹ * k) • π k v ∂μ := by
    funext g
    calc π g (∫ k, f k • π k v ∂μ) = ∫ k, π g (f k • π k v) ∂μ :=
          ((π g).toLinearIsometry.integral_comp_comm _).symm
      _ = ∫ k, f k • π (g * k) v ∂μ := by
          congr 1; funext k; rw [hmul, map_smul]
      _ = ∫ k, f (g⁻¹ * k) • π k v ∂μ := by
          have := integral_mul_left_eq_self (μ := μ) (fun k => f (g⁻¹ * k) • π k v) g
          simp only [inv_mul_cancel_left] at this
          exact this
  rw [heq]
  obtain ⟨r, rpos, hcb, K, hK, hΘ, hsupp⟩ := chart_data f hf hfc
  let φ := chartAt E (1 : G)
  let Θ : G → E → ℂ := fun k e => f ((φ.symm e)⁻¹ * k)
  have he₀ : φ 1 ∈ ball (φ 1) r := mem_ball_self rpos
  have hΛ := hasFDerivAt_integral' (μ := μ) (fun k => π k v) (hπ v) isOpen_ball hK
    (ContinuousLinearMap.lsmul ℝ ℂ) Θ hΘ hsupp (φ 1) he₀
  have hnhds : φ.source ∩ φ ⁻¹' ball (φ 1) r ∈ 𝓝 (1 : G) :=
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨mem_chart_source E 1, he₀⟩
  have hev : (fun g => ∫ k, f (g⁻¹ * k) • π k v ∂μ) =ᶠ[𝓝 (1 : G)]
      (fun e => ∫ k, ContinuousLinearMap.lsmul ℝ ℂ (Θ k e) (π k v) ∂μ) ∘ φ := by
    filter_upwards [hnhds] with g hg
    simp [Θ, φ.left_inv hg.1]
  have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ 1 :=
    (contMDiffOn_chart (x := (1 : G))).contMDiffAt (φ.open_source.mem_nhds (mem_chart_source E 1))
  have hφd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1) :=
    (hφ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := (hasMFDerivAt_iff_hasFDerivAt.2 hΛ).comp (1 : G) hφd
  rw [hev.mfderiv_eq, hcomp.mfderiv]
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 x = x := by
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E 1)]
    exact tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := (1 : G)) (z := (1 : G)) (v := x)
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) (1 : G))
  have hint : Integrable (fun k => dL (ContinuousLinearMap.lsmul ℝ ℂ)
      (fderiv ℝ (Θ k) (φ 1)) (π k v)) μ := by
    have hΘ' := partial_smooth isOpen_ball _ hΘ
    have hc1 : Continuous (fun k => fderiv ℝ (Θ k) (φ 1)) :=
      hΘ'.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun k => (⟨mem_univ _, he₀⟩ : (k, φ 1) ∈ univ ×ˢ _))
    refine ((dL (ContinuousLinearMap.lsmul ℝ ℂ)).continuous.comp hc1).clm_apply (hπ v)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (fun k hk => ?_))
    have : Θ k =ᶠ[𝓝 (φ 1)] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds he₀] with e' he' using hsupp k e' he' hk
    simp [this.fderiv_eq]
  calc _ = (∫ k, dL (ContinuousLinearMap.lsmul ℝ ℂ) (fderiv ℝ (Θ k) (φ 1)) (π k v) ∂μ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ 1 x) := rfl
    _ = _ := by
      rw [hid, ContinuousLinearMap.integral_apply hint]
      rfl

end Gb5



noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Gb5
open LieSuperCStar.Correspondence

variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Both components are test functions. -/
def TP (f : TestPair G) : Prop := IsTestFn (E := E) f.1 ∧ IsTestFn (E := E) f.2

/-- The smooth-vector valued version of `genOp`. -/
def sv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) {hc : HCPair E G F} (π : UnitaryRep hc H)
    (xs : List (SuperLie E G F)) (f : TestPair G) (v : H) : smoothVectors (E := E) π.π := by
  classical
  exact if h : piInt μ π f v ∈ smoothVectors (E := E) π.π then
    wordAct π xs ⟨piInt μ π f v, h⟩ else 0

lemma genOp_eq_sv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) {hc : HCPair E G F} (π : UnitaryRep hc H)
    (xs : List (SuperLie E G F)) (f : TestPair G) (v : H) :
    genOp μ π xs f v = (sv μ π xs f v : H) := by
  unfold genOp sv
  split_ifs <;> rfl

lemma sv_cons {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) {hc : HCPair E G F} (π : UnitaryRep hc H)
    (u : SuperLie E G F) (xs : List (SuperLie E G F)) (f : TestPair G) (v : H) :
    sv μ π (u :: xs) f v = π.ρ u (sv μ π xs f v) := by
  unfold sv
  split_ifs
  · rfl
  · exact (map_zero _).symm

lemma piInt_smooth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] {hc : HCPair E G F} (π : UnitaryRep hc H)
    (f : TestPair G) (hf : TP (E := E) f) (v : H) :
    piInt μ π f v ∈ smoothVectors (E := E) π.π := by
  have h1 := garding μ π.π π.cont f.1 hf.1.1 hf.1.2 v
  have h2 := garding μ π.π π.cont f.2 hf.2.1 hf.2.2 (π.P v)
  show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (fun g => π.π g (piInt μ π f v))
  have : (fun g => π.π g (piInt μ π f v)) = fun g => π.π g (∫ k, f.1 k • π.π k v ∂μ) +
      π.π g (∫ k, f.2 k • π.π k (π.P v) ∂μ) := by
    funext g
    simp [piInt, QAlgorithms.Papers.Independent.Renew46.P09.integratedVector]
  rw [this]
  exact h1.add h2

lemma sv_nil {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] {hc : HCPair E G F} (π : UnitaryRep hc H)
    (f : TestPair G) (hf : TP (E := E) f) (v : H) :
    (sv μ π [] f v : H) = piInt μ π f v := by
  unfold sv
  rw [dif_pos (piInt_smooth μ π f hf v)]
  rfl

/-- Derivative of a test pair along an even direction. -/
def dT (f : TestPair G) (x : EvenLie E G) : TestPair G :=
  (dTest (E := E) f.1 x, dTest (E := E) f.2 x)

lemma dT_TP (f : TestPair G) (hf : TP (E := E) f) (x : EvenLie E G) :
    TP (E := E) (dT f x) :=
  ⟨dTest_smooth f.1 hf.1.1 hf.1.2 x, dTest_smooth f.2 hf.2.1 hf.2.2 x⟩

lemma even_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] {hc : HCPair E G F} (π : UnitaryRep hc H)
    (f : TestPair G) (hf : TP (E := E) f) (x : EvenLie E G) (v : H) :
    π.ρ (x, 0) (sv μ π [] f v) = sv μ π [] (dT f x) v := by
  apply Subtype.ext
  rw [π.deriv, sv_nil μ π _ (dT_TP f hf x), sv_nil μ π _ hf]
  have h1 := garding μ π.π π.cont f.1 hf.1.1 hf.1.2 v
  have h2 := garding μ π.π π.cont f.2 hf.2.1 hf.2.2 (π.P v)
  have e1 : (fun g => π.π g (piInt μ π f v)) = (fun g => π.π g (∫ k, f.1 k • π.π k v ∂μ)) +
      (fun g => π.π g (∫ k, f.2 k • π.π k (π.P v) ∂μ)) := by
    funext g
    simp [piInt, QAlgorithms.Papers.Independent.Renew46.P09.integratedVector]
  rw [e1, mfderiv_add ((h1 1).mdifferentiableAt (by simp)) ((h2 1).mdifferentiableAt (by simp))]
  have key : ∀ (A B : E →L[ℝ] H), (A + B) x = A x + B x := fun _ _ => rfl
  refine (key (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (fun g => π.π g (∫ k, f.1 k • π.π k v ∂μ)) 1)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (fun g => π.π g (∫ k, f.2 k • π.π k (π.P v) ∂μ)) 1)).trans ?_
  have d1 := deriv_formula μ π.π π.cont f.1 hf.1.1 hf.1.2 v x
  have d2 := deriv_formula μ π.π π.cont f.2 hf.2.1 hf.2.2 (π.P v) x
  refine (congrArg (fun z : H => z + _) d1).trans ((congrArg (fun z : H => _ + z) d2).trans ?_)
  rfl

/-- The bracket of an even element with a super element. -/
def brk (hc : HCPair E G F) (x : EvenLie E G) (u : SuperLie E G F) : SuperLie E G F :=
  (⁅x, u.1⁆, hc.act x u.2)

lemma comm_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {hc : HCPair E G F} (π : UnitaryRep hc H) (x : EvenLie E G) (u : SuperLie E G F)
    (w : smoothVectors (E := E) π.π) :
    π.ρ (x, 0) (π.ρ u w) = π.ρ u (π.ρ (x, 0) w) + π.ρ (brk hc x u) w := by
  obtain ⟨a, b⟩ := u
  have hab : ((a, b) : SuperLie E G F) = (a, 0) + (0, b) := by simp
  have hbr : brk hc x (a, b) = (⁅x, a⁆, 0) + (0, hc.act x b) := by simp [brk]
  rw [hbr, map_add, LinearMap.add_apply, π.even_bracket, π.mixed_bracket, hab, map_add,
    LinearMap.add_apply, LinearMap.add_apply, map_add]
  abel

theorem even_reduce (μ : Measure G) [μ.IsHaarMeasure] (hc : HCPair E G F) (x : EvenLie E G)
    (ws : List (SuperLie E G F)) :
    ∀ (f : TestPair G), TP (E := E) f →
    ∃ L : List (List (SuperLie E G F) × TestPair G),
      (∀ p ∈ L, p.1.length = ws.length ∧ TP (E := E) p.2) ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : UnitaryRep hc H) (v : H),
        π.ρ (x, 0) (sv μ π ws f v) = (L.map fun p => sv μ π p.1 p.2 v).sum := by
  induction ws with
  | nil =>
    intro f hf
    refine ⟨[([], dT f x)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, dT_TP f hf x⟩
    · intro H _ _ _ π v
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact even_step μ π f hf x v
  | cons u ws ih =>
    intro f hf
    obtain ⟨L, hL1, hL2⟩ := ih f hf
    refine ⟨L.map (fun p => (u :: p.1, p.2)) ++ [(brk hc x u :: ws, f)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl
      · exact ⟨by simp [(hL1 q hq).1], (hL1 q hq).2⟩
      · exact ⟨by simp, hf⟩
    · intro H _ _ _ π v
      rw [sv_cons, comm_step, hL2 H π v, map_list_sum, List.map_append, List.sum_append,
        List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← sv_cons]
      congr 2
      rw [List.map_map]
      congr 1
      funext p
      simp [Function.comp_def, sv_cons]

theorem sum_bound (μ : Measure G) (hc : HCPair E G F) (n : ℕ)
    (IH : ∀ ws : List (SuperLie E G F), ws.length = n → ∀ f : TestPair G, TP (E := E) f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (π : UnitaryRep hc H) (v : H), ‖sv μ π ws f v‖ ≤ M * ‖v‖)
    (L : List (List (SuperLie E G F) × TestPair G))
    (hL : ∀ p ∈ L, p.1.length = n ∧ TP (E := E) p.2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (π : UnitaryRep hc H) (v : H),
        ‖(L.map fun p => sv μ π p.1 p.2 v).sum‖ ≤ M * ‖v‖ := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun H _ _ _ π v => by simp⟩
  | cons p L ih =>
    obtain ⟨M1, hM1, h1⟩ := IH p.1 (hL p (by simp)).1 p.2 (hL p (by simp)).2
    obtain ⟨M2, hM2, h2⟩ := ih (fun q hq => hL q (by simp [hq]))
    refine ⟨M1 + M2, by positivity, fun H _ _ _ π v => ?_⟩
    rw [List.map_cons, List.sum_cons]
    calc _ ≤ ‖sv μ π p.1 p.2 v‖ + ‖(L.map fun p => sv μ π p.1 p.2 v).sum‖ := norm_add_le _ _
      _ ≤ M1 * ‖v‖ + M2 * ‖v‖ := add_le_add (h1 H π v) (h2 H π v)
      _ = _ := by ring

lemma odd_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {hc : HCPair E G F} (π : UnitaryRep hc H) (y : F) (W : smoothVectors (E := E) π.π) :
    ‖π.ρ (0, y) W‖ ^ 2 ≤ ‖W‖ * ‖π.ρ (hc.obr y y, 0) W‖ := by
  have h1 := π.symm y W (π.ρ (0, y) W)
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h4 := π.odd_bracket y y W
  set Z := π.ρ (0, y) (π.ρ (0, y) W) with hZ
  have h5 : ‖π.ρ (hc.obr y y, 0) W‖ = 2 * ‖Z‖ := by
    rw [h4]
    change ‖(Z : H) + (Z : H)‖ = 2 * ‖(Z : H)‖
    rw [← two_smul ℂ (Z : H), norm_smul]
    simp
  have h3 : ‖(π.ρ (0, y) W : H)‖ ^ 2 ≤ ‖(W : H)‖ * ‖(Z : H)‖ := by
    have := congrArg norm h1
    rw [norm_pow, RCLike.norm_ofReal, abs_norm] at this
    rw [this]
    calc _ ≤ ‖(W : H)‖ * ‖(-Complex.I) • (Z : H)‖ := norm_inner_le_norm _ _
      _ = _ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  change ‖(π.ρ (0, y) W : H)‖ ^ 2 ≤ ‖(W : H)‖ * ‖π.ρ (hc.obr y y, 0) W‖
  rw [h5]
  change _ ≤ ‖(W : H)‖ * (2 * ‖(Z : H)‖)
  nlinarith [norm_nonneg (W : H), norm_nonneg (Z : H)]

lemma int_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (v : H) :
    ‖∫ k, f k • π k v ∂μ‖ ≤ (∫ k, ‖f k‖ ∂μ) * ‖v‖ := by
  calc ‖∫ k, f k • π k v ∂μ‖ ≤ ∫ k, ‖f k‖ * ‖v‖ ∂μ :=
        norm_integral_le_of_norm_le
          ((hf.norm.integrable_of_hasCompactSupport hfc.norm).mul_const _)
          (Eventually.of_forall fun k =>
            le_of_eq (by rw [norm_smul, LinearIsometryEquiv.norm_map]))
    _ = (∫ k, ‖f k‖ ∂μ) * ‖v‖ := integral_mul_const _ _

lemma P_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {hc : HCPair E G F} (π : UnitaryRep hc H) (v : H) : ‖π.P v‖ ≤ ‖v‖ := by
  have hsq : ‖π.P‖ * ‖π.P‖ = ‖(1 : H →L[ℂ] H)‖ := by
    rw [← CStarRing.norm_star_mul_self, π.P_sa, π.P_sq]
  have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hP : ‖π.P‖ ≤ 1 := by nlinarith [norm_nonneg π.P]
  calc ‖π.P v‖ ≤ ‖π.P‖ * ‖v‖ := π.P.le_opNorm v
    _ ≤ 1 * ‖v‖ := by gcongr
    _ = ‖v‖ := one_mul _

theorem main_bound (μ : Measure G) [μ.IsHaarMeasure] (hc : HCPair E G F) (n : ℕ) :
    ∀ ws : List (SuperLie E G F), ws.length = n → ∀ f : TestPair G, TP (E := E) f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (π : UnitaryRep hc H) (v : H), ‖sv μ π ws f v‖ ≤ M * ‖v‖ := by
  haveI : T2Space G := lie_t2 E
  induction n with
  | zero =>
    intro ws hws f hf
    cases ws with
    | cons u ws => simp at hws
    | nil =>
    refine ⟨(∫ k, ‖f.1 k‖ ∂μ) + ∫ k, ‖f.2 k‖ ∂μ,
      add_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (integral_nonneg fun _ => norm_nonneg _), fun H _ _ _ π v => ?_⟩
    change ‖(sv μ π [] f v : H)‖ ≤ _
    rw [sv_nil μ π f hf v]
    have e : piInt μ π f v = (∫ k, f.1 k • π.π k v ∂μ) + ∫ k, f.2 k • π.π k (π.P v) ∂μ := rfl
    rw [e]
    have b1 := int_bound μ π.π f.1 hf.1.1.continuous hf.1.2 v
    have b2 := int_bound μ π.π f.2 hf.2.1.continuous hf.2.2 (π.P v)
    have b3 := P_norm π v
    have i2 : 0 ≤ ∫ k, ‖f.2 k‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    calc _ ≤ ‖∫ k, f.1 k • π.π k v ∂μ‖ + ‖∫ k, f.2 k • π.π k (π.P v) ∂μ‖ := norm_add_le _ _
      _ ≤ (∫ k, ‖f.1 k‖ ∂μ) * ‖v‖ + (∫ k, ‖f.2 k‖ ∂μ) * ‖v‖ := by
          gcongr
          exact b2.trans (by gcongr)
      _ = _ := by ring
  | succ n ih =>
    intro ws hws f hf
    cases ws with
    | nil => simp at hws
    | cons u ws' =>
    have hws' : ws'.length = n := by simpa using hws
    obtain ⟨M0, hM0, h0⟩ := ih ws' hws' f hf
    obtain ⟨L1, hL1a, hL1b⟩ := even_reduce μ hc u.1 ws' f hf
    obtain ⟨M1, hM1, h1⟩ := sum_bound μ hc n ih L1
      (fun p hp => ⟨(hL1a p hp).1.trans hws', (hL1a p hp).2⟩)
    obtain ⟨L2, hL2a, hL2b⟩ := even_reduce μ hc (hc.obr u.2 u.2) ws' f hf
    obtain ⟨M2, hM2, h2⟩ := sum_bound μ hc n ih L2
      (fun p hp => ⟨(hL2a p hp).1.trans hws', (hL2a p hp).2⟩)
    refine ⟨M1 + (M0 + M2), by positivity, fun H _ _ _ π v => ?_⟩
    rw [sv_cons]
    have hsplit : π.ρ u (sv μ π ws' f v) =
        π.ρ (u.1, 0) (sv μ π ws' f v) + π.ρ (0, u.2) (sv μ π ws' f v) := by
      have hu : u = (u.1, 0) + (0, u.2) := by simp
      conv_lhs => rw [hu]
      rw [map_add, LinearMap.add_apply]
    rw [hsplit]
    have hE : ‖π.ρ (u.1, 0) (sv μ π ws' f v)‖ ≤ M1 * ‖v‖ := by
      rw [hL1b H π v]; exact h1 H π v
    have hO2 : ‖π.ρ (hc.obr u.2 u.2, 0) (sv μ π ws' f v)‖ ≤ M2 * ‖v‖ := by
      rw [hL2b H π v]; exact h2 H π v
    have hW := h0 H π v
    have hsq := odd_sq π u.2 (sv μ π ws' f v)
    have hO : ‖π.ρ (0, u.2) (sv μ π ws' f v)‖ ≤ (M0 + M2) * ‖v‖ := by
      have hv := norm_nonneg v
      have ha := norm_nonneg (π.ρ (0, u.2) (sv μ π ws' f v))
      have hb := norm_nonneg (sv μ π ws' f v)
      have hc' := norm_nonneg (π.ρ (hc.obr u.2 u.2, 0) (sv μ π ws' f v))
      have hprod : ‖sv μ π ws' f v‖ * ‖π.ρ (hc.obr u.2 u.2, 0) (sv μ π ws' f v)‖ ≤
          (M0 * ‖v‖) * (M2 * ‖v‖) := mul_le_mul hW hO2 hc' (by positivity)
      have hsq2 : ‖π.ρ (0, u.2) (sv μ π ws' f v)‖ ^ 2 ≤ ((M0 + M2) * ‖v‖) ^ 2 := by
        nlinarith [mul_nonneg hM0 hM2, mul_nonneg hv hv]
      exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 hsq2
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ M1 * ‖v‖ + (M0 + M2) * ‖v‖ := add_le_add hE hO
      _ = _ := by ring

theorem prop32 (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (xs : List (SuperLie E G F)) (f : TestPair G)
    (hf₀ : IsTestFn (E := E) f.1) (hf₁ : IsTestFn (E := E) f.2) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : UnitaryRep hc H) (v : H),
        ‖genOp μ π xs f v‖ ≤ M * ‖v‖ := by
  obtain ⟨M, hM, h⟩ := main_bound μ hc xs.length xs rfl f ⟨hf₀, hf₁⟩
  refine ⟨M + 1, by linarith, fun H _ _ _ π v => ?_⟩
  rw [genOp_eq_sv]
  have := h H π v
  calc ‖(sv μ π xs f v : H)‖ ≤ M * ‖v‖ := this
    _ ≤ (M + 1) * ‖v‖ := by nlinarith [norm_nonneg v]

end Gb5


open LieSuperCStar.Correspondence in
theorem solution
    {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (xs : List (SuperLie E G F)) (f : TestPair G)
    (hf₀ : IsTestFn (E := E) f.1) (hf₁ : IsTestFn (E := E) f.2) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : UnitaryRep hc H) (v : H),
        ‖genOp μ π xs f v‖ ≤ M * ‖v‖ :=
  Gb5.prop32 hc μ xs f hf₀ hf₁
