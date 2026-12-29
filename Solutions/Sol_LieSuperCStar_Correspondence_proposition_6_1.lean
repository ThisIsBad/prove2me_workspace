import Mathlib
import Definitions.Def_LieSuperCStar_Correspondence_Setting

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000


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
open scoped Manifold ContDiff

namespace Gb5
open LieSuperCStar.Correspondence

variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The integrated operator `v ↦ ∫ f(k) π(k) v dμ(k)`. -/
def opInt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (hπ : ∀ v, Continuous fun g => π g v)
    (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun v => ∫ k, f k • π k v ∂μ
       map_add' := fun v w => by
         simp only [map_add, smul_add]
         exact integral_add ((hf.smul (hπ v)).integrable_of_hasCompactSupport hfc.smul_right)
           ((hf.smul (hπ w)).integrable_of_hasCompactSupport hfc.smul_right)
       map_smul' := fun c v => by
         simp only [map_smul, RingHom.id_apply]
         rw [← integral_smul]
         congr 1; funext k; rw [smul_comm] } : H →ₗ[ℂ] H)
    (∫ k, ‖f k‖ ∂μ) (fun v => by
      calc ‖∫ k, f k • π k v ∂μ‖ ≤ ∫ k, ‖f k‖ * ‖v‖ ∂μ :=
            norm_integral_le_of_norm_le
              ((hf.norm.integrable_of_hasCompactSupport hfc.norm).mul_const _)
              (Eventually.of_forall fun k =>
                le_of_eq (by rw [norm_smul, LinearIsometryEquiv.norm_map]))
        _ = (∫ k, ‖f k‖ ∂μ) * ‖v‖ := integral_mul_const _ _)

lemma opInt_apply {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (hπ : ∀ v, Continuous fun g => π g v)
    (f : G → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) (v : H) :
    opInt μ π hπ f hf hfc v = ∫ k, f k • π k v ∂μ := rfl

/-- The C*-algebra structure of the universal family (used locally). -/
abbrev bigCStar (hc : HCPair E G F) : NonUnitalCStarAlgebra (Big hc) where

/-- The generator attached to a test function (with empty word). -/
def genAt (hc : HCPair E G F) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : G → ℂ)
    (hf : Continuous f) (hfc : HasCompactSupport f) : Big hc :=
  ⟨fun r => opInt μ r.rep.π r.rep.cont f hf hfc, memℓp_infty ⟨∫ k, ‖f k‖ ∂μ, by
    rintro _ ⟨r, rfl⟩
    exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _⟩⟩

theorem isGen_genAt (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure] (f : G → ℂ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    IsGen hc μ (genAt hc μ f hf.continuous hfc) [] (f, 0) := by
  refine ⟨⟨hf, hfc⟩, ⟨(contMDiff_const : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ fun _ : G => (0 : ℂ)),
    HasCompactSupport.zero⟩, fun r v => ?_⟩
  have hpi : piInt μ r.rep (f, 0) v = ∫ k, f k • r.rep.π k v ∂μ := by
    simp [piInt, QAlgorithms.Papers.Independent.Renew46.P09.integratedVector]
  have hsm : piInt μ r.rep (f, 0) v ∈ smoothVectors (E := E) r.rep.π := by
    rw [hpi]; exact garding μ r.rep.π r.rep.cont f hf hfc v
  unfold genOp
  rw [dif_pos hsm]
  exact hpi.symm

/-- Evaluation at one representation. -/
def evalHom (hc : HCPair E G F) (μ : Measure G) (r : RepIdx hc) :
    CStarAlg hc μ →⋆ₙₐ[ℂ] (r.H →L[ℂ] r.H) where
  toFun a := (a : Big hc) r
  map_smul' c a := rfl
  map_zero' := rfl
  map_add' a b := rfl
  map_mul' a b := rfl
  map_star' a := rfl

lemma evalHom_apply (hc : HCPair E G F) (μ : Measure G) (r : RepIdx hc) (a : CStarAlg hc μ) :
    evalHom hc μ r a = (a : Big hc) r := rfl

theorem approx_id {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (π : G →* (H ≃ₗᵢ[ℂ] H))
    (hπ : ∀ v, Continuous fun g => π g v) (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G → ℂ, ∃ hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f, ∃ hfc : HasCompactSupport f,
      ‖∫ k, f k • π k v ∂μ - v‖ < ε := by
  haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  haveI : T2Space G := lie_t2 E
  let V : Set G := {g | ‖π g v - v‖ < ε / 2}
  have hV : V ∈ 𝓝 (1 : G) := by
    have hc : Continuous fun g => ‖π g v - v‖ := ((hπ v).sub continuous_const).norm
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp [V, half_pos hε])
  obtain ⟨b, -, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (1 : G)).mem_iff.1 hV
  have hb1 : b 1 = 1 := b.eventuallyEq_one.eq_of_nhds
  have hbs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b := b.contMDiff
  have hbc : Continuous b := hbs.continuous
  have hpos : 0 < ∫ k, b k ∂μ :=
    hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport
      (fun k => b.nonneg) (x := 1) (by rw [hb1]; exact one_ne_zero)
  set c := ∫ k, b k ∂μ with hcdef
  have hcn : 0 ≤ c⁻¹ := inv_nonneg.2 hpos.le
  let φ : G → ℂ := fun k => ((c⁻¹ * b k : ℝ) : ℂ)
  have h1s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun k => c⁻¹ * b k := contMDiff_const.mul hbs
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ φ :=
    Complex.ofRealCLM.contDiff.comp_contMDiff h1s
  have hbcs : HasCompactSupport fun k => c⁻¹ * b k := b.hasCompactSupport.mul_left
  have hφc : HasCompactSupport φ := hbcs.comp_left Complex.ofReal_zero
  have hφcont : Continuous φ := hφs.continuous
  refine ⟨φ, hφs, hφc, ?_⟩
  have hint1 : Integrable (fun k => φ k • π k v) μ :=
    (hφcont.smul (hπ v)).integrable_of_hasCompactSupport hφc.smul_right
  have hint2 : Integrable (fun k => φ k • v) μ :=
    (hφcont.smul continuous_const).integrable_of_hasCompactSupport hφc.smul_right
  have hφint : ∫ k, φ k ∂μ = 1 := by
    simp only [φ]
    rw [integral_complex_ofReal, integral_const_mul, ← hcdef, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one]
  have h1 : ∫ k, φ k • π k v ∂μ - v = ∫ k, φ k • (π k v - v) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, integral_smul_const, hφint, one_smul]
  rw [h1]
  have hint3 : Integrable (fun k => c⁻¹ * b k * (ε / 2)) μ :=
    (h1s.continuous.mul continuous_const).integrable_of_hasCompactSupport hbcs.mul_right
  have hpt : ∀ k, ‖φ k • (π k v - v)‖ ≤ c⁻¹ * b k * (ε / 2) := by
    intro k
    have hnn : 0 ≤ c⁻¹ * b k := mul_nonneg hcn b.nonneg
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
    by_cases hbk : b k = 0
    · simp [hbk]
    · exact mul_le_mul_of_nonneg_left (hb (subset_tsupport _ hbk)).le hnn
  calc ‖∫ k, φ k • (π k v - v) ∂μ‖ ≤ ∫ k, c⁻¹ * b k * (ε / 2) ∂μ :=
        norm_integral_le_of_norm_le hint3 (Eventually.of_forall hpt)
    _ = ε / 2 := by
        rw [integral_mul_const, integral_const_mul, ← hcdef, inv_mul_cancel₀ hpos.ne', one_mul]
    _ < ε := half_lt_self hε

theorem adj_le (hc : HCPair E G F) (μ : Measure G) :
    NonUnitalStarAlgebra.adjoin ℂ (gens hc μ) ≤ CStarAlg hc μ :=
  NonUnitalStarSubalgebra.le_topologicalClosure _

theorem agree_adjoin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) (Φ Φ' : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ x (hx : x ∈ gens hc μ),
      Φ ⟨x, adj_le hc μ (NonUnitalStarAlgebra.subset_adjoin ℂ _ hx)⟩ =
        Φ' ⟨x, adj_le hc μ (NonUnitalStarAlgebra.subset_adjoin ℂ _ hx)⟩) :
    ∀ x (hx : x ∈ NonUnitalStarAlgebra.adjoin ℂ (gens hc μ)),
      Φ ⟨x, adj_le hc μ hx⟩ = Φ' ⟨x, adj_le hc μ hx⟩ := by
  have key : NonUnitalStarAlgebra.adjoin ℂ (gens hc μ) ≤
      NonUnitalStarSubalgebra.map (NonUnitalStarSubalgebraClass.subtype (CStarAlg hc μ))
        (NonUnitalStarAlgHom.equalizer Φ Φ') :=
    NonUnitalStarAlgebra.adjoin_le (fun x hx => ⟨⟨x, _⟩, h x hx, rfl⟩)
  intro x hx
  obtain ⟨y, hy, hyx⟩ := key hx
  have : y = ⟨x, adj_le hc μ hx⟩ := Subtype.ext hyx
  rw [← this]
  exact hy

theorem hom_norm_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) (Φ : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (a : CStarAlg hc μ) : ‖Φ a‖ ≤ ‖(a : Big hc)‖ := by
  letI : NonUnitalCStarAlgebra (Big hc) := bigCStar hc
  haveI : IsClosed ((CStarAlg hc μ : Set (Big hc))) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure _
  exact NonUnitalStarAlgHom.norm_apply_le Φ a

theorem hom_lip {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) (Φ : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (a b : CStarAlg hc μ) : ‖Φ a - Φ b‖ ≤ dist (a : Big hc) (b : Big hc) := by
  rw [← map_sub, dist_eq_norm]
  exact hom_norm_le hc μ Φ (a - b)

theorem ext_adjoin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) (Φ Φ' : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (h : ∀ x (hx : x ∈ NonUnitalStarAlgebra.adjoin ℂ (gens hc μ)),
      Φ ⟨x, adj_le hc μ hx⟩ = Φ' ⟨x, adj_le hc μ hx⟩) :
    Φ = Φ' := by
  refine NonUnitalStarAlgHom.ext fun y => ?_
  have hy : (y : Big hc) ∈ closure (NonUnitalStarAlgebra.adjoin ℂ (gens hc μ) : Set (Big hc)) :=
    y.2
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.1 hy (ε / 2) (half_pos hε)
  have h3 := hom_lip hc μ Φ y ⟨x, adj_le hc μ hx⟩
  have h4 := hom_lip hc μ Φ' y ⟨x, adj_le hc μ hx⟩
  rw [h x hx] at h3
  have h5 : dist (Φ y) (Φ' y) ≤ dist (Φ y) (Φ' ⟨x, adj_le hc μ hx⟩) +
      dist (Φ' y) (Φ' ⟨x, adj_le hc μ hx⟩) := dist_triangle_right _ _ _
  simp only [dist_eq_norm] at h5
  have h6 : dist (y : Big hc) x < ε / 2 := hxy
  change _ ≤ dist (y : Big hc) x at h3 h4
  rw [dist_eq_norm]
  linarith

theorem prop61 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (π : UnitaryRep hc H) :
    ∃! Ψ : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      IsNondegenerate Ψ ∧ Corresponds π Ψ := by
  refine ⟨evalHom hc μ ⟨H, π⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [IsNondegenerate, Metric.dense_iff]
    intro v ε hε
    obtain ⟨f, hf, hfc, hfv⟩ := approx_id (E := E) μ π.π π.cont v hε
    have hmem : genAt hc μ f hf.continuous hfc ∈ CStarAlg hc μ :=
      adj_le hc μ (NonUnitalStarAlgebra.subset_adjoin ℂ (gens hc μ)
        ⟨[], (f, 0), isGen_genAt hc μ f hf hfc⟩)
    refine ⟨evalHom hc μ ⟨H, π⟩ ⟨_, hmem⟩ v, ?_,
      Submodule.subset_span (mem_iUnion.2 ⟨⟨_, hmem⟩, v, rfl⟩)⟩
    rw [mem_ball, dist_eq_norm, evalHom_apply]
    exact hfv
  · intro xs f a ha v
    rw [evalHom_apply]
    exact ha.2.2 ⟨H, π⟩ v
  · rintro Ψ' ⟨-, hcorr'⟩
    apply ext_adjoin hc μ Ψ' (evalHom hc μ ⟨H, π⟩)
    apply agree_adjoin hc μ
    intro x hx
    obtain ⟨xs, f, hgen⟩ := hx
    ext v
    rw [evalHom_apply]
    exact (hcorr' xs f ⟨x, adj_le hc μ (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨xs, f, hgen⟩)⟩
      hgen v).trans (hgen.2.2 ⟨H, π⟩ v).symm

end Gb5


open LieSuperCStar.Correspondence in
theorem solution
    {E G F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hc : HCPair E G F) (μ : Measure G) [μ.IsHaarMeasure]
    (π : UnitaryRep hc H) :
    ∃! Ψ : CStarAlg hc μ →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      IsNondegenerate Ψ ∧ Corresponds π Ψ :=
  Gb5.prop61 hc μ π
