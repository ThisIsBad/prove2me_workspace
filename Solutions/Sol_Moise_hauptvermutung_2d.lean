import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Theorems.Thm_Moise_schoenflies_2d_disk
import Theorems.Thm_JordanCurve_jordan_curve_theorem
import Theorems.Thm_Moise_theta_curve_separation
import Theorems.Thm_Moise_polygonal_arc_in_open_connected_plane
import Theorems.Thm_Moise_injective_pl_image
import Theorems.Thm_Moise_exists_subdivision_mapsTo_simplices
import Theorems.Thm_Moise_isPLMap_comp_finite
import Theorems.Thm_Moise_isPLMap_of_affine_on_subdivision_finite
import Theorems.Thm_Moise_subdivision_isFinite
import Theorems.Thm_Moise_isPLHomeomorph_symm
import Theorems.Thm_Moise_triangulated_manifold2_dim_le_two
import Theorems.Thm_Moise_triangulated_manifold2_edge_cofaces
import Theorems.Thm_Moise_polygonal_2cell_from_loop
import Theorems.Thm_Moise_exists_subdivision_signConst
import Theorems.Thm_Moise_injective_pl_image_dim
import Theorems.Thm_Moise_jordan_curve_two_components
import Theorems.Thm_Moise_subdivision_1complex_points
import Theorems.Thm_Moise_exists_fine_subdivision
import Theorems.Thm_Moise_combEquiv_of_plHomeomorph

section PartR2
open Set Metric Topology Filter

namespace Rado

abbrev Q2 := Fin 2 → ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- a closed disk with open interior -/
structure IsFace {M : Type*} [TopologicalSpace M] (θ : Q2 → M) : Prop where
  cont : ContinuousOn θ (closedBall 0 1)
  inj : InjOn θ (closedBall 0 1)
  op : IsOpen (θ '' ball 0 1)

lemma exists_model : ∃ h : Q2 ≃ₜ E2, h '' ball 0 1 = ball 0 1 ∧ h '' closedBall 0 1 = closedBall 0 1 ∧
    h '' sphere 0 1 = sphere 0 1 := by
  let L : Q2 ≃L[ℝ] E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hc : Convex ℝ (L '' closedBall 0 1) := (convex_closedBall 0 1).is_linear_image L.toLinearMap.isLinear
  have hLh : ∀ s, L.toHomeomorph '' s = L '' s := fun s => rfl
  have hi : interior (L '' closedBall 0 1) = L '' ball 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero, hLh]
  have hcl : closure (L '' closedBall 0 1) = L '' closedBall 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_closure, closure_closedBall, hLh]
  have hf : frontier (L '' closedBall 0 1) = L '' sphere 0 1 := by
    rw [← hLh, ← L.toHomeomorph.image_frontier, frontier_closedBall _ one_ne_zero, hLh]
  obtain ⟨e, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rw [hi]; exact ⟨L 0, 0, by simp, rfl⟩)
    ((isCompact_closedBall (0:Q2) 1).image L.continuous).isBounded
  refine ⟨L.toHomeomorph.trans e, ?_, ?_, ?_⟩
  · rw [← h1, hi, image_image]; rfl
  · rw [← h2, hcl, image_image]; rfl
  · rw [← h3, hf, image_image]; rfl

lemma inv_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨f '' (K ∩ T), ((hK.inter_right hT).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, x, hx, rfl⟩
    have := hi.leftInvOn_invFunOn hx
    rw [mem_preimage, this] at h1; exact h1
  · rintro ⟨⟨x, ⟨hx, hxT⟩, rfl⟩, h⟩
    refine ⟨?_, h⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx]; exact hxT

noncomputable def cE : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

lemma exists_circle : Nonempty (sphere (0:E2) 1 ≃ₜ AddCircle (1:ℝ)) := by
  have h1 : ∀ x : sphere (0:E2) 1, ‖cE.symm x.1‖ = 1 := fun x => by
    rw [LinearIsometryEquiv.norm_map]; simp
  have h2 : ∀ z : Circle, cE (z:ℂ) ∈ sphere (0:E2) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact Circle.norm_coe z
  let e : sphere (0:E2) 1 ≃ₜ Circle :=
    { toFun := fun x => ⟨cE.symm x.1, by simpa [Submonoid.unitSphere] using h1 x⟩
      invFun := fun z => ⟨cE (z:ℂ), h2 z⟩
      left_inv := fun x => by ext1; simp
      right_inv := fun z => by ext1; simp
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact cE.symm.continuous.comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact cE.continuous.comp continuous_subtype_val }
  exact ⟨e.trans (AddCircle.homeomorphCircle one_ne_zero).symm⟩

lemma jordan_face (f : ℝ → ℂ) (hc : ContinuousOn f (Icc 0 1)) (h01 : f 0 = f 1)
    (hi : InjOn f (Ico 0 1)) :
    ∃ θ : Q2 → ℂ, IsFace θ ∧ θ '' sphere 0 1 = f '' Icc 0 1 := by
  obtain ⟨e⟩ := exists_circle
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let F : AddCircle (1:ℝ) → ℂ := AddCircle.liftIco 1 0 f
  have hF : Continuous F := AddCircle.liftIco_zero_continuous h01 hc
  have hFv : ∀ t ∈ Ico (0:ℝ) 1, F t = f t := fun t ht => AddCircle.liftIco_zero_coe_apply ht
  have hrep : ∀ a : AddCircle (1:ℝ), ∃ t ∈ Ico (0:ℝ) 1, (t : AddCircle (1:ℝ)) = a := by
    intro a
    have := (AddCircle.equivIco 1 0 a).2
    exact ⟨_, ⟨this.1, by simpa using this.2⟩, (AddCircle.equivIco 1 0).symm_apply_apply a⟩
  have hFi : Function.Injective F := by
    intro a b hab
    obtain ⟨s, hs, rfl⟩ := hrep a
    obtain ⟨t, ht, rfl⟩ := hrep b
    rw [hFv s hs, hFv t ht] at hab
    rw [hi hs ht hab]
  have hFr : range F = f '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hrep a
      exact ⟨s, ⟨hs.1, hs.2.le⟩, (hFv s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with h | h
      · exact ⟨((0:ℝ) : AddCircle (1:ℝ)), by rw [hFv 0 (by simp), h01, h]⟩
      · exact ⟨s, hFv s ⟨hs.1, h⟩⟩
  let γ : sphere (0:E2) 1 → E2 := fun x => cE (F (e x))
  have hγ : Continuous γ := cE.continuous.comp (hF.comp e.continuous)
  have hγi : Function.Injective γ := cE.injective.comp (hFi.comp e.injective)
  have hγr : range γ = cE '' (f '' Icc 0 1) := by
    rw [← hFr]
    have : γ = cE ∘ F ∘ e := rfl
    rw [this, range_comp, range_comp, e.surjective.range_eq, image_univ]
  obtain ⟨I, O, hIo, hOo, hIc, hOc, hIb, hOb, hd, hu, hfI, hfO⟩ :=
    JordanCurve.jordan_curve_theorem γ hγ hγi
  have hIs : I ⊆ (range γ)ᶜ := hu ▸ subset_union_left
  obtain ⟨φ, hφ⟩ := Moise.schoenflies_2d_disk γ hγ hγi I hIo hIc hIb hfI hIs
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  have hmem : ∀ q ∈ closedBall (0:Q2) 1, h q ∈ closedBall (0:E2) 1 := fun q hq =>
    h2 ▸ mem_image_of_mem h hq
  have hms : ∀ q ∈ closedBall (0:Q2) 1, (h q ∈ sphere (0:E2) 1 ↔ q ∈ sphere (0:Q2) 1) := by
    intro q hq
    rw [← h3]
    exact h.injective.mem_set_image
  classical
  let θ : Q2 → ℂ := fun q => if hq : q ∈ closedBall (0:Q2) 1 then cE.symm (φ ⟨h q, hmem q hq⟩).1 else 0
  have hθ : ∀ q (hq : q ∈ closedBall (0:Q2) 1), θ q = cE.symm (φ ⟨h q, hmem q hq⟩).1 := fun q hq => by
    simp only [θ, dif_pos hq]
  have hθs : ∀ q (hq : q ∈ closedBall (0:Q2) 1), (θ q ∈ f '' Icc 0 1 ↔ q ∈ sphere (0:Q2) 1) := by
    intro q hq
    rw [← hms q hq, hθ q hq]
    have : cE.symm (φ ⟨h q, hmem q hq⟩).1 ∈ f '' Icc 0 1 ↔ (φ ⟨h q, hmem q hq⟩).1 ∈ range γ := by
      rw [hγr]
      constructor
      · intro hh; exact ⟨_, hh, by simp⟩
      · rintro ⟨z, hz, hz'⟩; rw [← hz']; simpa using hz
    rw [this]
    constructor
    · rintro ⟨x, hx⟩
      rw [← hφ x] at hx
      have := φ.injective (Subtype.ext hx)
      have h5 := congrArg Subtype.val this
      simp only at h5
      rw [← h5]; exact x.2
    · intro hs
      exact ⟨⟨h q, hs⟩, (hφ ⟨h q, hs⟩).symm⟩
  have hθsurj : ∀ y ∈ closure I, ∃ q ∈ closedBall (0:Q2) 1, θ q = cE.symm y := by
    intro y hy
    have h5 : (φ.symm ⟨y, hy⟩).1 ∈ h '' closedBall 0 1 := by rw [h2]; exact (φ.symm ⟨y, hy⟩).2
    obtain ⟨q, hq, hq'⟩ := h5
    refine ⟨q, hq, ?_⟩
    rw [hθ q hq]
    congr 1
    have : (⟨h q, hmem q hq⟩ : closedBall (0:E2) 1) = φ.symm ⟨y, hy⟩ := Subtype.ext hq'
    rw [this]; simp
  have hθcl : ∀ q (hq : q ∈ closedBall (0:Q2) 1), cE (θ q) ∈ closure I := by
    intro q hq
    rw [hθ q hq]; simp
  have himS : θ '' sphere 0 1 = f '' Icc 0 1 := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (hθs q (sphere_subset_closedBall hq)).2 hq
    · intro hz
      have h5 : cE z ∈ closure I := by
        apply frontier_subset_closure
        rw [hfI, hγr]; exact ⟨z, hz, rfl⟩
      obtain ⟨q, hq, hq'⟩ := hθsurj _ h5
      rw [LinearIsometryEquiv.symm_apply_apply] at hq'
      exact ⟨q, (hθs q hq).1 (by rw [hq']; exact hz), hq'⟩
  have himB : θ '' ball 0 1 = cE ⁻¹' I := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := ball_subset_closedBall hq
      have h6 : cE (θ q) ∉ frontier I := by
        rw [hfI, hγr]
        rintro ⟨w, hw, hw'⟩
        rw [cE.injective hw', hθs q hq', mem_sphere_iff_norm] at hw
        rw [mem_ball_iff_norm] at hq; linarith
      by_contra h7
      exact h6 ⟨hθcl q hq', by rw [hIo.interior_eq]; exact h7⟩
    · intro hz
      obtain ⟨q, hq, hq'⟩ := hθsurj _ (subset_closure hz)
      rw [LinearIsometryEquiv.symm_apply_apply] at hq'
      refine ⟨q, ?_, hq'⟩
      by_contra h7
      have h8 : q ∈ sphere (0:Q2) 1 := by
        rw [mem_sphere_iff_norm]; rw [mem_ball_iff_norm] at h7; rw [mem_closedBall_iff_norm] at hq
        linarith
      rw [← hθs q hq, hq'] at h8
      exact hIs hz (by rw [hγr]; exact ⟨z, h8, rfl⟩)
  refine ⟨θ, ⟨?_, ?_, ?_⟩, himS⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : domRestrict (closedBall 0 1) θ = fun q : closedBall (0:Q2) 1 =>
        cE.symm (φ ⟨h q.1, hmem q.1 q.2⟩).1 := by
      ext1 q; exact hθ q.1 q.2
    rw [this]
    refine cE.symm.continuous.comp (continuous_subtype_val.comp (φ.continuous.comp ?_))
    exact Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
  · intro q hq q' hq' he
    rw [hθ q hq, hθ q' hq'] at he
    have h5 := congrArg Subtype.val (φ.injective (Subtype.ext (cE.symm.injective he)))
    exact h.injective h5
  · rw [himB]; exact hIo.preimage cE.continuous

lemma exists_log (θ : Q2 → ℂ) (hc : ContinuousOn θ (closedBall 0 1))
    (h0 : ∀ q ∈ closedBall (0:Q2) 1, θ q ≠ 0) :
    ∃ L : Q2 → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ q ∈ closedBall (0:Q2) 1, Complex.exp (L q) = θ q := by
  let r : Q2 → Q2 := fun q => (max 1 ‖q‖)⁻¹ • q
  have hpos : ∀ q : Q2, 0 < max 1 ‖q‖ := fun q => lt_max_of_lt_left one_pos
  have hr : Continuous r := by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun q => (hpos q).ne') continuous_id
  have hrm : ∀ q, r q ∈ closedBall (0:Q2) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos q).le, inv_mul_le_iff₀ (hpos q), mul_one]
    exact le_max_right _ _
  have hrf : ∀ q ∈ closedBall (0:Q2) 1, r q = q := by
    intro q hq
    rw [mem_closedBall_zero_iff] at hq
    simp only [r, max_eq_left hq, inv_one, one_smul]
  let g : C(Q2, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨θ (r q), h0 _ (hrm q)⟩,
    Continuous.subtype_mk (hc.comp_continuous hr hrm) _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0
    (Complex.log (θ (r 0))) (Subtype.ext (Complex.exp_log (h0 _ (hrm 0))))
  refine ⟨F, F.continuous.continuousOn, fun q hq => ?_⟩
  have := congrArg Subtype.val (congrFun hF q)
  simp only [Function.comp, g, ContinuousMap.coe_mk] at this
  rw [this, hrf q hq]

lemma const_of_exp_eq {u v : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (h : ∀ t ∈ Icc a b, Complex.exp (u t) = Complex.exp (v t)) :
    u a - v a = u b - v b := by
  refine isPreconnected_Icc.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * Real.pi * Complex.I) : Set ℂ))
    (f := fun t => u t - v t) ⟨NormedSpace.discreteTopology_zmultiples _⟩ (hu.sub hv) ?_ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  intro t ht
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h t ht)
  simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by rw [hn]; simp⟩

end Rado

end PartR2

section PartR3
open Set Metric Topology Filter

namespace Rado

section face
variable {M : Type*} [TopologicalSpace M] {θ : Q2 → M}

lemma cb_eq : closedBall (0:Q2) 1 = ball 0 1 ∪ sphere 0 1 := ball_union_sphere.symm

lemma IsFace.compact (h : IsFace θ) : IsCompact (θ '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn h.cont


omit [TopologicalSpace M] in
lemma IsFace.union (θ : Q2 → M) : θ '' closedBall 0 1 = θ '' ball 0 1 ∪ θ '' sphere 0 1 := by
  rw [cb_eq, image_union]

lemma IsFace.disj (h : IsFace θ) : Disjoint (θ '' ball 0 1) (θ '' sphere 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have := h.inj (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hxy
  subst this
  rw [mem_ball] at hx; rw [mem_sphere] at hy; linarith

lemma IsFace.subset_closure (h : IsFace θ) : θ '' closedBall 0 1 ⊆ closure (θ '' ball 0 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x ∈ closure (ball (0:Q2) 1) := by rwa [closure_ball _ one_ne_zero]
  have h2 : ContinuousWithinAt θ (ball 0 1) x := (h.cont x hx).mono ball_subset_closedBall
  exact h2.mem_closure_image h1

lemma IsFace.connB (h : IsFace θ) : IsPreconnected (θ '' ball 0 1) :=
  (convex_ball (0:Q2) 1).isPreconnected.image _ (h.cont.mono ball_subset_closedBall)

lemma IsFace.conn_in [T2Space M] (h : IsFace θ) {S : Set M} (hS : IsPreconnected S)
    (hd : Disjoint S (θ '' sphere 0 1)) (hne : (S ∩ θ '' ball 0 1).Nonempty) : S ⊆ θ '' ball 0 1 := by
  refine hS.subset_left_of_subset_union h.op h.compact.isClosed.isOpen_compl ?_ ?_ hne
  · rw [Set.disjoint_left]; intro x hx hx'
    exact hx' (image_mono ball_subset_closedBall hx)
  · intro x hx
    by_cases h1 : x ∈ θ '' closedBall 0 1
    · rw [IsFace.union] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact absurd h1 (Set.disjoint_left.1 hd hx)
    · exact Or.inr h1

end face

lemma no_ray {θ : Q2 → ℂ} (h : IsFace θ) {z d : ℂ} (hz : z ∈ θ '' ball 0 1) (hd : d ≠ 0)
    (hr : ∀ t : ℝ, 0 ≤ t → z + t * d ∉ θ '' sphere 0 1) : False := by
  have h1 : IsPreconnected ((fun t : ℝ => z + t * d) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have h2 := h.conn_in h1 (by
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact hr t ht) ⟨z, ⟨0, by simp, by simp⟩, hz⟩
  have h3 := (h.compact.isBounded).subset (image_mono ball_subset_closedBall)
  obtain ⟨R, hR⟩ := h3.exists_norm_le
  have hdp : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR z hz)
  have h4 := hR _ (h2 ⟨(R + ‖z‖ + 1) / ‖d‖, by
    show (0:ℝ) ≤ _
    positivity, rfl⟩)
  have h5 : ‖(((R + ‖z‖ + 1) / ‖d‖ : ℝ) : ℂ) * d‖ = R + ‖z‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdp.ne']
  have h6 := norm_sub_norm_le ((((R + ‖z‖ + 1) / ‖d‖ : ℝ) : ℂ) * d) (-z)
  rw [sub_neg_eq_add, add_comm _ z, norm_neg, h5] at h6
  linarith



end Rado

end PartR3

section PartR5
open Set Metric Topology Filter

namespace Rado



lemma IsFace.open_image {M : Type*} [TopologicalSpace M] [T2Space M] {θ : Q2 → M} (h : IsFace θ)
    {U : Set Q2} (hU : IsOpen U) (hs : U ⊆ closedBall 0 1) : IsOpen (θ '' U) := by
  have h1 : U ⊆ ball 0 1 := by
    rw [← interior_closedBall (0:Q2) one_ne_zero]; exact hU.subset_interior_iff.2 hs
  have h2 : IsClosed (θ '' (closedBall 0 1 \ U)) :=
    (((isCompact_closedBall (0:Q2) 1).diff hU).image_of_continuousOn (h.cont.mono sdiff_subset)).isClosed
  have h3 : θ '' U = θ '' ball 0 1 ∩ (θ '' (closedBall 0 1 \ U))ᶜ := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨u, h1 hu, rfl⟩, ?_⟩
      rintro ⟨v, hv, hv'⟩
      rw [h.inj hv.1 (hs hu) hv'] at hv
      exact hv.2 hu
    · rintro ⟨⟨u, hu, rfl⟩, hy⟩
      by_contra hh
      exact hy ⟨u, ⟨ball_subset_closedBall hu, fun h' => hh ⟨u, h', rfl⟩⟩, rfl⟩
  rw [h3]; exact h.op.inter h2.isOpen_compl




/-! ### the grid -/





variable {k : ℕ}











/-! ### rescaled faces -/

def sc (c : Q2) (r : ℝ) (z : Q2) : Q2 := c + r • z

lemma sc_dist (c : Q2) {r : ℝ} (hr : 0 < r) (z : Q2) : dist (sc c r z) c = r * ‖z‖ := by
  rw [sc, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]

lemma sc_inj (c : Q2) {r : ℝ} (hr : 0 < r) : Function.Injective (sc c r) := by
  intro x y h
  have := add_left_cancel h
  exact smul_right_injective Q2 hr.ne' this

lemma sc_surj (c : Q2) {r : ℝ} (hr : 0 < r) (x : Q2) : sc c r (r⁻¹ • (x - c)) = x := by
  rw [sc, smul_inv_smul₀ hr.ne', add_sub_cancel]

lemma sc_ball (c : Q2) {r : ℝ} (hr : 0 < r) : sc c r '' ball 0 1 = ball c r := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    rw [mem_ball, sc_dist c hr]; nlinarith
  · intro hx
    refine ⟨_, ?_, sc_surj c hr x⟩
    rw [mem_ball_zero_iff]
    rw [mem_ball, ← sc_surj c hr x, sc_dist c hr] at hx
    by_contra hh; push Not at hh; nlinarith

lemma sc_closedBall (c : Q2) {r : ℝ} (hr : 0 < r) : sc c r '' closedBall 0 1 = closedBall c r := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, sc_dist c hr]; nlinarith
  · intro hx
    refine ⟨_, ?_, sc_surj c hr x⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, ← sc_surj c hr x, sc_dist c hr] at hx
    by_contra hh; push Not at hh; nlinarith


lemma IsFace.sc {M : Type*} [TopologicalSpace M] [T2Space M] {θ : Q2 → M} (h : IsFace θ) {c : Q2} {r : ℝ}
    (hr : 0 < r) (hs : closedBall c r ⊆ closedBall 0 1) : IsFace (θ ∘ sc c r) := by
  have hm : MapsTo (Rado.sc c r) (closedBall 0 1) (closedBall 0 1) := fun x hx =>
    hs (sc_closedBall c hr ▸ mem_image_of_mem _ hx)
  refine ⟨h.cont.comp (by unfold Rado.sc; fun_prop) hm, h.inj.comp (sc_inj c hr).injOn hm, ?_⟩
  rw [image_comp, sc_ball c hr]
  exact h.open_image isOpen_ball (ball_subset_closedBall.trans hs)

end Rado

end PartR5

section PartH1
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

abbrev Dk {M : Type*} (θ : Q2 → M) : Set M := θ '' closedBall 0 1
abbrev Bl {M : Type*} (θ : Q2 → M) : Set M := θ '' ball 0 1
abbrev Sp {M : Type*} (θ : Q2 → M) : Set M := θ '' sphere 0 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

/-- a homeomorphism of closed disks -/
structure FMap (θ : Q2 → M) (θ' : Q2 → M') (Ψ : M → M') : Prop where
  cont : ContinuousOn Ψ (Dk θ)
  inj : InjOn Ψ (Dk θ)
  b : Ψ '' Bl θ = Bl θ'
  s : Ψ '' Sp θ = Sp θ'

lemma FMap.d {θ : Q2 → M} {θ' : Q2 → M'} {Ψ : M → M'} (h : FMap θ θ' Ψ) : Ψ '' Dk θ = Dk θ' := by
  rw [Dk, Dk, IsFace.union, image_union, IsFace.union, h.b, h.s]

lemma Bl_sub (θ : Q2 → M) : Bl θ ⊆ Dk θ := image_mono ball_subset_closedBall
lemma Sp_sub (θ : Q2 → M) : Sp θ ⊆ Dk θ := image_mono sphere_subset_closedBall

lemma Bl_eq {θ : Q2 → M} (h : IsFace θ) : Bl θ = Dk θ \ Sp θ := by
  ext x; constructor
  · intro hx; exact ⟨Bl_sub θ hx, Set.disjoint_left.1 h.disj hx⟩
  · rintro ⟨h1, h2⟩
    rw [Dk, IsFace.union] at h1
    exact h1.resolve_right h2

lemma FMap.mk' {θ : Q2 → M} {θ' : Q2 → M'} {Ψ : M → M'} (hθ : IsFace θ) (hθ' : IsFace θ')
    (hc : ContinuousOn Ψ (Dk θ)) (hi : InjOn Ψ (Dk θ)) (hd : Ψ '' Dk θ = Dk θ') (hs : Ψ '' Sp θ = Sp θ') :
    FMap θ θ' Ψ := by
  refine ⟨hc, hi, ?_, hs⟩
  rw [Bl_eq hθ, Bl_eq hθ', hi.image_sdiff_subset (Sp_sub θ), hd, hs]




/-- Alexander extension -/
lemma ext_disc {θ : Q2 → M} {θ' : Q2 → M'} (hθ : IsFace θ) (hθ' : IsFace θ') {φ : M → M'}
    (hc : ContinuousOn φ (Sp θ)) (hi : InjOn φ (Sp θ)) (hs : φ '' Sp θ = Sp θ') :
    ∃ Ψ, FMap θ θ' Ψ ∧ ∀ x ∈ Sp θ, Ψ x = φ x := by
  have hl' := hθ'.inj.leftInvOn_invFunOn
  have hl := hθ.inj.leftInvOn_invFunOn
  set u : Q2 → Q2 := fun q => Function.invFunOn θ' (closedBall 0 1) (φ (θ q)) with hu
  have hcu : ContinuousOn u (sphere 0 1) := by
    refine (inv_cont (isCompact_closedBall _ _) hθ'.cont hθ'.inj).comp
      (hc.comp (hθ.cont.mono sphere_subset_closedBall) (mapsTo_image _ _)) ?_
    intro q hq
    exact Sp_sub θ' (hs ▸ mem_image_of_mem φ (mem_image_of_mem θ hq))
  have husp : ∀ q ∈ sphere (0:Q2) 1, u q ∈ sphere (0:Q2) 1 ∧ θ' (u q) = φ (θ q) := by
    intro q hq
    have : φ (θ q) ∈ Sp θ' := hs ▸ mem_image_of_mem φ (mem_image_of_mem θ hq)
    obtain ⟨p, hp, hpe⟩ := this
    have : u q = p := by rw [hu]; simp only; rw [← hpe]; exact hl' (sphere_subset_closedBall hp)
    rw [this]; exact ⟨hp, hpe⟩
  have hui : InjOn u (sphere 0 1) := by
    intro p hp q hq h
    have h1 : φ (θ p) = φ (θ q) := by rw [← (husp p hp).2, ← (husp q hq).2, h]
    exact hθ.inj (sphere_subset_closedBall hp) (sphere_subset_closedBall hq)
      (hi (mem_image_of_mem θ hp) (mem_image_of_mem θ hq) h1)
  have huo : ∀ p ∈ sphere (0:Q2) 1, ∃ q ∈ sphere (0:Q2) 1, u q = p := by
    intro p hp
    have : θ' p ∈ φ '' Sp θ := hs ▸ mem_image_of_mem θ' hp
    obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := this
    refine ⟨q, hq, ?_⟩
    rw [hu]; simp only; rw [hqe]; exact hl' (sphere_subset_closedBall hp)
  have hns : ∀ q : Q2, q ≠ 0 → ‖q‖⁻¹ • q ∈ sphere (0:Q2) 1 := by
    intro q hq
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  set c : Q2 → Q2 := fun q => ‖q‖ • u (‖q‖⁻¹ • q) with hcdef
  have hcn : ∀ q, ‖c q‖ = ‖q‖ := by
    intro q
    by_cases hq : q = 0
    · simp [hcdef, hq]
    · have := (husp _ (hns q hq)).1
      rw [mem_sphere_zero_iff_norm] at this
      rw [hcdef]; simp only; rw [norm_smul, norm_norm, this, mul_one]
  have hcc : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q = 0
    · subst hq
      have h0 : c 0 = 0 := by simp [hcdef]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hcn]
      have := (continuous_norm (E := Q2)).tendsto 0
      simpa using this
    · have h1 : ContinuousAt (fun q : Q2 => ‖q‖⁻¹ • q) q :=
        (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_id
      have h2 : ContinuousOn (fun q : Q2 => u (‖q‖⁻¹ • q)) {0}ᶜ := by
        refine hcu.comp ?_ fun q hq => hns q hq
        intro q hq
        exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hq)).smul continuousAt_id).continuousWithinAt
      exact continuousAt_id.norm.smul (h2.continuousAt (isOpen_compl_singleton.mem_nhds hq))
  have hci : Function.Injective c := by
    intro p q h
    have h1 : ‖p‖ = ‖q‖ := by rw [← hcn, ← hcn q, h]
    by_cases hp : p = 0
    · subst hp; rw [norm_zero] at h1; exact (norm_eq_zero.1 h1.symm).symm
    have hq : q ≠ 0 := fun h' => hp (norm_eq_zero.1 (by rw [h1, h', norm_zero]))
    have hp' := norm_ne_zero_iff.2 hp
    simp only [hcdef, ← h1] at h
    have h2 := smul_right_injective Q2 hp' h
    have h3 := hui (hns p hp) (by rw [h1]; exact hns q hq) h2
    exact smul_right_injective Q2 (inv_ne_zero hp') h3
  have hco : ∀ p, ∃ q, c q = p := by
    intro p
    by_cases hp : p = 0
    · exact ⟨0, by simp [hcdef, hp]⟩
    have hp' := norm_ne_zero_iff.2 hp
    obtain ⟨s, hs, hse⟩ := huo _ (hns p hp)
    rw [mem_sphere_zero_iff_norm] at hs
    refine ⟨‖p‖ • s, ?_⟩
    have h1 : ‖‖p‖ • s‖ = ‖p‖ := by rw [norm_smul, norm_norm, hs, mul_one]
    simp only [hcdef, h1]
    rw [smul_smul, inv_mul_cancel₀ hp', one_smul, hse, smul_smul, mul_inv_cancel₀ hp', one_smul]
  have hcs : ∀ q ∈ sphere (0:Q2) 1, c q = u q := by
    intro q hq
    rw [mem_sphere_zero_iff_norm] at hq
    simp only [hcdef, hq, inv_one, one_smul]
  have hccb : c '' closedBall 0 1 = closedBall 0 1 := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; rw [mem_closedBall_zero_iff] at *; rwa [hcn]
    · intro hp; obtain ⟨q, rfl⟩ := hco p
      rw [mem_closedBall_zero_iff, hcn] at hp
      exact ⟨q, mem_closedBall_zero_iff.2 hp, rfl⟩
  have hcsp : c '' sphere 0 1 = sphere 0 1 := by
    ext p; constructor
    · rintro ⟨q, hq, rfl⟩; rw [mem_sphere_zero_iff_norm] at *; rwa [hcn]
    · intro hp; obtain ⟨q, rfl⟩ := hco p
      rw [mem_sphere_zero_iff_norm, hcn] at hp
      exact ⟨q, mem_sphere_zero_iff_norm.2 hp, rfl⟩
  have hmc : MapsTo c (closedBall 0 1) (closedBall 0 1) := fun q hq => hccb ▸ mem_image_of_mem c hq
  have hmi : MapsTo (Function.invFunOn θ (closedBall 0 1)) (Dk θ) (closedBall 0 1) := by
    rintro _ ⟨q, hq, rfl⟩; rw [hl hq]; exact hq
  refine ⟨fun x => θ' (c (Function.invFunOn θ (closedBall 0 1) x)), FMap.mk' hθ hθ' ?_ ?_ ?_ ?_, ?_⟩
  · exact hθ'.cont.comp (hcc.comp_continuousOn (inv_cont (isCompact_closedBall _ _) hθ.cont hθ.inj))
      fun x hx => hmc (hmi hx)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    simp only [hl hp, hl hq] at h
    rw [hci (hθ'.inj (hmc hp) (hmc hq) h)]
  · rw [image_image]
    rw [image_congr (g := fun q => θ' (c q)) fun q hq => by simp only [hl hq]]
    rw [← image_image θ' c, hccb]
  · rw [image_image]
    rw [image_congr (g := fun q => θ' (c q)) fun q hq => by
      simp only [hl (sphere_subset_closedBall hq)]]
    rw [← image_image θ' c, hcsp]
  · rintro _ ⟨q, hq, rfl⟩
    simp only [hl (sphere_subset_closedBall hq), hcs q hq]
    exact (husp q hq).2

/-! concatenation -/
noncomputable def conc {X : Type*} (g₁ g₂ : ℝ → X) : ℝ → X := fun t => if t ≤ 1/2 then g₁ (2*t) else g₂ (2*t-1)

lemma conc_l {X : Type*} {g₁ g₂ : ℝ → X} {t : ℝ} (h : t ≤ 1/2) : conc g₁ g₂ t = g₁ (2*t) := if_pos h
lemma conc_r {X : Type*} {g₁ g₂ : ℝ → X} (he : g₁ 1 = g₂ 0) {t : ℝ} (h : 1/2 ≤ t) :
    conc g₁ g₂ t = g₂ (2*t-1) := by
  rcases h.eq_or_lt with h | h
  · rw [conc_l h.symm.le, ← h]; norm_num [he]
  · exact if_neg (not_le.2 h)

lemma conc_0 {X : Type*} {g₁ g₂ : ℝ → X} : conc g₁ g₂ 0 = g₁ 0 := by rw [conc_l (by norm_num)]; simp
lemma conc_1 {X : Type*} {g₁ g₂ : ℝ → X} : conc g₁ g₂ 1 = g₂ 1 := by
  unfold conc; rw [if_neg (by norm_num)]; norm_num

lemma conc_cont {X : Type*} [TopologicalSpace X] {g₁ g₂ : ℝ → X} (he : g₁ 1 = g₂ 0)
    (h1 : ContinuousOn g₁ (Icc 0 1)) (h2 : ContinuousOn g₂ (Icc 0 1)) : ContinuousOn (conc g₁ g₂) (Icc 0 1) := by
  have hu : Icc (0:ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have : ContinuousOn (fun t => g₁ (2*t)) (Icc 0 (1/2)) :=
      h1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact this.congr fun t ht => conc_l ht.2
  · have : ContinuousOn (fun t => g₂ (2*t-1)) (Icc (1/2) 1) :=
      h2.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact this.congr fun t ht => conc_r he ht.1

lemma conc_image {X : Type*} {g₁ g₂ : ℝ → X} (he : g₁ 1 = g₂ 0) :
    conc g₁ g₂ '' Icc 0 1 = g₁ '' Icc 0 1 ∪ g₂ '' Icc 0 1 := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t (1/2) with h | h
    · left; rw [conc_l h]; exact ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · right; rw [conc_r he h]; exact ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [conc_l (by linarith [ht.2])]; congr 1; ring
    · refine ⟨(t+1)/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [conc_r he (by linarith [ht.1])]; congr 1; ring

lemma conc_inj {X : Type*} {g₁ g₂ : ℝ → X} (he : g₁ 1 = g₂ 0) (h1 : InjOn g₁ (Icc 0 1)) (h2 : InjOn g₂ (Icc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, g₁ s = g₂ t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → conc g₁ g₂ s = conc g₁ g₂ t → s = t ∨ (s = 0 ∧ t = 1) := by
  intro s hs t ht hst hc
  rcases le_total t (1/2) with h3 | h3
  · rw [conc_l h3, conc_l (hst.trans h3)] at hc
    left
    have := h1 ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ hc
    linarith
  · rcases le_total s (1/2) with h4 | h4
    · rw [conc_l h4, conc_r he h3] at hc
      rcases h _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith, by linarith [ht.2]⟩ hc with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · left; linarith
      · right; constructor <;> linarith
    · rw [conc_r he h4, conc_r he h3] at hc
      left
      have := h2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ hc
      linarith

lemma conc_injOn {X : Type*} {g₁ g₂ : ℝ → X} (he : g₁ 1 = g₂ 0) (h1 : InjOn g₁ (Icc 0 1)) (h2 : InjOn g₂ (Icc 0 1))
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, g₁ s = g₂ t → (s = 1 ∧ t = 0)) :
    InjOn (conc g₁ g₂) (Icc 0 1) := by
  have key := conc_inj he h1 h2 fun s hs t ht hst => Or.inl (h s hs t ht hst)
  have h01 : ∀ s t : ℝ, conc g₁ g₂ s = conc g₁ g₂ t → s = 0 → t = 1 → False := by
    rintro s t hc rfl rfl
    rw [conc_0, conc_1] at hc
    have := (h 0 (by simp) 1 (by simp) hc).1
    norm_num at this
  intro s hs t ht hst
  rcases le_total s t with h3 | h3
  · rcases key s hs t ht h3 hst with h4 | h4
    · exact h4
    · exact (h01 s t hst h4.1 h4.2).elim
  · rcases key t ht s hs h3 hst.symm with h4 | h4
    · exact h4.symm
    · exact (h01 t s hst.symm h4.1 h4.2).elim

end Rado

end PartH1

section PartH2
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

structure Split (θ θ₁ θ₂ : Q2 → M) (a : ℝ → M) (J₁ J₂ : Set M) : Prop where
  f1 : IsFace θ₁
  f2 : IsFace θ₂
  s1 : Sp θ₁ = J₁ ∪ a '' Icc 0 1
  s2 : Sp θ₂ = J₂ ∪ a '' Icc 0 1
  sJ : Sp θ = J₁ ∪ J₂
  bl : Bl θ = Bl θ₁ ∪ Bl θ₂ ∪ a '' Ioo 0 1
  dis : Disjoint (Bl θ₁) (Bl θ₂)
  jj : J₁ ∩ J₂ ⊆ {a 0, a 1}

/-- hypotheses for a crosscut -/
structure Cross (θ : Q2 → M) (c : ℝ → M) (s : ℝ) (a : ℝ → M) : Prop where
  cc : ContinuousOn c (Icc 0 1)
  c01 : c 0 = c 1
  ci : InjOn c (Ico 0 1)
  cS : c '' Icc 0 1 = Sp θ
  hs : s ∈ Ioo (0:ℝ) 1
  ac : ContinuousOn a (Icc 0 1)
  ai : InjOn a (Icc 0 1)
  a0 : a 0 = c 0
  a1 : a 1 = c s
  aB : a '' Ioo 0 1 ⊆ Bl θ

lemma Icc01 : Icc (0:ℝ) 1 = Ioo 0 1 ∪ {0, 1} := (Ioo_union_both zero_le_one).symm

lemma im_Icc {X : Type*} (g : ℝ → X) : g '' Icc 0 1 = g '' Ioo 0 1 ∪ {g 0, g 1} := by
  rw [Icc01, image_union, image_pair]


/-- the interior region is not further divided -/
lemma theta_count {a c₁ c₂ : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1)) (h1 : ContinuousOn c₁ (Icc 0 1))
    (h2 : ContinuousOn c₂ (Icc 0 1)) (hai : InjOn a (Icc 0 1)) (hi1 : InjOn c₁ (Icc 0 1)) (hi2 : InjOn c₂ (Icc 0 1))
    (e1 : a 0 = c₁ 0) (e2 : c₁ 0 = c₂ 0) (e3 : a 1 = c₁ 1) (e4 : c₁ 1 = c₂ 1)
    (d1 : Disjoint (a '' Ioo 0 1) (c₁ '' Ioo 0 1)) (d2 : Disjoint (c₁ '' Ioo 0 1) (c₂ '' Ioo 0 1))
    (d3 : Disjoint (a '' Ioo 0 1) (c₂ '' Ioo 0 1))
    (O : Fin 4 → Set ℂ) (hO : ∀ i, IsOpen (O i)) (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hne : ∀ i, (O i).Nonempty)
    (hu : ∀ z, (z ∉ a '' Icc 0 1 ∧ z ∉ c₁ '' Icc 0 1 ∧ z ∉ c₂ '' Icc 0 1) ↔ ∃ i, z ∈ O i) : False := by
  have hcv : ∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 1) → Continuous (fun t : Icc (0:ℝ) 1 => cE (f t.1)) := fun f hf =>
    cE.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hf)
  have hiv : ∀ f : ℝ → ℂ, InjOn f (Icc 0 1) → Function.Injective (fun t : Icc (0:ℝ) 1 => cE (f t.1)) := fun f hf s t hst =>
    Subtype.ext (hf s.2 t.2 (cE.injective hst))
  have him : ∀ f : ℝ → ℂ, (fun t : Icc (0:ℝ) 1 => cE (f t.1)) '' Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ = cE '' (f '' Ioo 0 1) := by
    intro f; ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t.1, ⟨ht.1, ht.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl⟩
  have hran : ∀ f : ℝ → ℂ, range (fun t : Icc (0:ℝ) 1 => cE (f t.1)) = cE '' (f '' Icc 0 1) := by
    intro f; ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t.1, t.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hdj : ∀ {A B : Set ℂ}, Disjoint A B → Disjoint (cE '' A) (cE '' B) := fun h =>
    (disjoint_image_iff cE.injective).2 h
  obtain ⟨U₁, U₂, U₃, o1, o2, o3, k1, k2, k3, -, -, -, hU⟩ :=
    Moise.theta_curve_separation _ _ _ (hcv a ha) (hcv c₁ h1) (hcv c₂ h2) (hiv a hai) (hiv c₁ hi1) (hiv c₂ hi2)
      (by simp only [e1]) (by simp only [e2]) (by simp only [e3]) (by simp only [e4])
      (by rw [him, him]; exact hdj d1) (by rw [him, him]; exact hdj d2) (by rw [him, him]; exact hdj d3)
  rw [hran, hran, hran] at hU
  let U : Fin 3 → Set E2 := ![U₁, U₂, U₃]
  have hUc : ∀ i, IsPreconnected (U i) := by
    intro i; fin_cases i
    · exact k1.isPreconnected
    · exact k2.isPreconnected
    · exact k3.isPreconnected
  have hUm : ∀ z : ℂ, (∃ i, cE z ∈ U i) ↔ ∃ i, z ∈ O i := by
    intro z
    rw [← hu]
    have h1 : (∃ i, cE z ∈ U i) ↔ cE z ∈ U₁ ∪ U₂ ∪ U₃ := by
      simp only [U, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, mem_union]
      simp [or_assoc]
    rw [h1, hU]
    simp only [mem_compl_iff, mem_union, not_or, cE.injective.mem_set_image, and_assoc]
  choose p hp using hne
  have h3 : ∀ j, ∃ i, cE (p j) ∈ U i := fun j => (hUm _).2 ⟨j, hp j⟩
  choose f hf using h3
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hsub : cE.symm '' U (f j) ⊆ O j := by
    refine ((hUc (f j)).image _ cE.symm.continuous.continuousOn).subset_left_of_subset_union
      (v := ⋃ l ∈ {l | l ≠ j}, O l) (hO j) (isOpen_biUnion fun l _ => hO l) ?_ ?_ ⟨p j, ⟨_, hf j, by simp⟩, hp j⟩
    · rw [Set.disjoint_left]; rintro x hx hx'
      simp only [mem_iUnion] at hx'
      obtain ⟨l, hl, hx'⟩ := hx'
      exact Set.disjoint_left.1 (hd l j hl) hx' hx
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := (hUm (cE.symm x)).1 ⟨f j, by simpa using hx⟩
      by_cases hij : i = j
      · subst hij; exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.2 ⟨i, hij, hi⟩)
  have : p k ∈ O j := hsub ⟨_, he ▸ hf k, by simp⟩
  exact Set.disjoint_left.1 (hd j k hjk) this (hp k)

lemma split_C (κ : Q2 ≃L[ℝ] ℂ) {c a : ℝ → ℂ} {s : ℝ} (h : Cross (κ : Q2 → ℂ) c s a) :
    ∃ θ₁ θ₂, Split (κ : Q2 → ℂ) θ₁ θ₂ a (c '' Icc 0 s) (c '' Icc s 1) := by
  obtain ⟨cc, c01, ci, cS, hs, ac, ai, a0, a1, aB⟩ := h
  have hκ : IsFace (κ : Q2 → ℂ) := ⟨κ.continuous.continuousOn, κ.injective.injOn, κ.toHomeomorph.isOpenMap _ isOpen_ball⟩
  have hBS := hκ.disj
  have ha01 : a 0 ≠ a 1 := fun h => by
    have := ai (by simp) (by simp) h; norm_num at this
  have haIoo : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, a t ≠ c u := by
    intro t ht u hu h
    exact Set.disjoint_left.1 hBS (aB ⟨t, ht, rfl⟩) (cS.subset <| ⟨u, hu, h.symm⟩)
  have aci : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, a t = c u → (t = 0 ∧ (u = 0 ∨ u = 1)) ∨ (t = 1 ∧ u = s) := by
    intro t ht u hu h
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact absurd h (haIoo t ht' u hu)
    · left; refine ⟨rfl, ?_⟩
      by_cases hu1 : u = 1
      · exact Or.inr hu1
      · left
        rw [a0] at h
        exact (ci ⟨le_rfl, one_pos⟩ ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ h).symm
    · rw [mem_singleton_iff] at ht'; subst ht'
      right; refine ⟨rfl, ?_⟩
      rw [a1] at h
      by_cases hu1 : u = 1
      · subst hu1; rw [← c01] at h
        have := ci ⟨hs.1.le, hs.2⟩ ⟨le_rfl, one_pos⟩ h
        linarith [hs.1]
      · exact (ci ⟨hs.1.le, hs.2⟩ ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ h).symm
  have hs0 := hs.1
  have hs1 := hs.2
  -- pieces
  set c₁ : ℝ → ℂ := fun t => c (s * t) with hc₁
  set c₂ : ℝ → ℂ := fun t => c (1 - (1 - s) * t) with hc₂
  have m1 : ∀ t ∈ Icc (0:ℝ) 1, s * t ∈ Icc 0 s := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have m2 : ∀ t ∈ Icc (0:ℝ) 1, 1 - (1 - s) * t ∈ Icc s 1 := fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
  have i1 : c₁ '' Icc 0 1 = c '' Icc 0 s := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, m1 t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t / s, ⟨div_nonneg ht.1 hs0.le, div_le_one_of_le₀ ht.2 hs0.le⟩, ?_⟩
      simp only [hc₁]; congr 1; field_simp
  have i2 : c₂ '' Icc 0 1 = c '' Icc s 1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, m2 t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have h1s : 0 < 1 - s := by linarith
      refine ⟨(1 - t) / (1 - s), ⟨div_nonneg (by linarith [ht.2]) h1s.le, div_le_one_of_le₀ (by linarith [ht.1]) h1s.le⟩, ?_⟩
      simp only [hc₂]; congr 1; field_simp; ring
  have cc1 : ContinuousOn c₁ (Icc 0 1) := cc.comp (by fun_prop) fun t ht => ⟨(m1 t ht).1, (m1 t ht).2.trans hs1.le⟩
  have cc2 : ContinuousOn c₂ (Icc 0 1) := cc.comp (by fun_prop) fun t ht => ⟨hs0.le.trans (m2 t ht).1, (m2 t ht).2⟩
  have ci1 : InjOn c₁ (Icc 0 1) := by
    intro t ht u hu h
    have := ci ⟨(m1 t ht).1, (m1 t ht).2.trans_lt hs1⟩ ⟨(m1 u hu).1, (m1 u hu).2.trans_lt hs1⟩ h
    exact mul_left_cancel₀ hs0.ne' this
  have cuv : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v → c u = c v → u = v ∨ (u = 0 ∧ v = 1) := by
    intro u hu v hv huv h
    by_cases hv1 : v = 1
    · subst hv1
      by_cases hu1 : u = 1
      · exact Or.inl hu1
      · right; refine ⟨?_, rfl⟩
        rw [← c01] at h
        exact ci ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩ ⟨le_rfl, one_pos⟩ h
    · have := lt_of_le_of_ne hv.2 hv1
      exact Or.inl (ci ⟨hu.1, huv.trans_lt this⟩ ⟨hv.1, this⟩ h)
  have ci2 : InjOn c₂ (Icc 0 1) := by
    have key : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, t ≤ u → c₂ t = c₂ u → t = u := by
      intro t ht u hu htu h
      have h1s : 0 < 1 - s := by linarith
      have a1 := m2 t ht
      have a2 := m2 u hu
      rcases cuv _ ⟨hs0.le.trans a2.1, a2.2⟩ _ ⟨hs0.le.trans a1.1, a1.2⟩ (by nlinarith) h.symm with h' | h'
      · have : (1 - s) * u = (1 - s) * t := by linarith
        exact (mul_left_cancel₀ h1s.ne' this).symm
      · linarith [a2.1, h'.1]
    intro t ht u hu h
    rcases le_total t u with h' | h'
    · exact key t ht u hu h' h
    · exact (key u hu t ht h' h.symm).symm
  -- the two Jordan curves
  set b : ℝ → ℂ := fun t => a (1 - t) with hb
  have bc : ContinuousOn b (Icc 0 1) := ac.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have bi : InjOn b (Icc 0 1) := by
    intro t ht u hu h
    have := ai ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hu.2], by linarith [hu.1]⟩ h
    linarith
  have bim : b '' Icc 0 1 = a '' Icc 0 1 := by
    ext x; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [hb]⟩
  have e1 : c₁ 1 = b 0 := by simp [hc₁, hb, a1]
  have e2 : c₂ 1 = b 0 := by simp [hc₂, hb, a1]
  have loop : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) → InjOn g (Icc 0 1) → g 1 = b 0 → g 0 = b 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, g t = b u → (t = 1 ∧ u = 0) ∨ (t = 0 ∧ u = 1)) →
      ∃ θ : Q2 → ℂ, IsFace θ ∧ Sp θ = g '' Icc 0 1 ∪ a '' Icc 0 1 := by
    intro g gc gi g1 g0 gb
    have key := conc_inj g1 gi bi gb
    obtain ⟨θ, h1, h2⟩ := jordan_face (conc g b) (conc_cont g1 gc bc) (by rw [conc_0, conc_1, g0]) (by
      intro t ht u hu h
      rcases le_total t u with h3 | h3
      · rcases key t (Ico_subset_Icc_self ht) u (Ico_subset_Icc_self hu) h3 h with h4 | h4
        · exact h4
        · exact absurd h4.2 hu.2.ne
      · rcases key u (Ico_subset_Icc_self hu) t (Ico_subset_Icc_self ht) h3 h.symm with h4 | h4
        · exact h4.symm
        · exact absurd h4.2 ht.2.ne)
    exact ⟨θ, h1, by rw [Sp, h2, conc_image g1, bim]⟩
  obtain ⟨θ₁, f1, s1⟩ := loop c₁ cc1 ci1 e1 (by simp [hc₁, hb, a0]) (by
    intro t ht u hu h
    have h' := m1 t ht
    rcases aci (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨h'.1, h'.2.trans hs1.le⟩ h.symm with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · right; refine ⟨?_, by linarith⟩
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact h3
    · linarith [h'.2]
    · left; refine ⟨?_, by linarith⟩
      have : s * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3 <;> linarith)
  obtain ⟨θ₂, f2, s2⟩ := loop c₂ cc2 ci2 e2 (by simp [hc₂, hb, a0, c01]) (by
    intro t ht u hu h
    have h' := m2 t ht
    have h1s : 0 < 1 - s := by linarith
    rcases aci (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨hs0.le.trans h'.1, h'.2⟩ h.symm with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · linarith [h'.1]
    · right; refine ⟨?_, by linarith⟩
      have : (1 - s) * t = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3 <;> linarith
    · left; refine ⟨?_, by linarith⟩
      have : (1 - s) * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3 <;> linarith)
  rw [i1] at s1; rw [i2] at s2
  have hJ : Sp (κ : Q2 → ℂ) = c '' Icc 0 s ∪ c '' Icc s 1 := by
    rw [← cS, ← image_union, Icc_union_Icc_eq_Icc hs0.le hs1.le]
  have hJ1 : c '' Icc 0 s ⊆ Sp (κ : Q2 → ℂ) := hJ ▸ subset_union_left
  have hJ2 : c '' Icc s 1 ⊆ Sp (κ : Q2 → ℂ) := hJ ▸ subset_union_right
  have haD : a '' Icc 0 1 ⊆ Dk (κ : Q2 → ℂ) := by
    rw [im_Icc]; rintro x (hx | rfl | rfl)
    · exact Bl_sub _ (aB hx)
    · rw [a0]; exact Sp_sub _ (cS.subset <| ⟨0, by simp, rfl⟩)
    · rw [a1]; exact Sp_sub _ (cS.subset <| ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩)
  -- the disc is star shaped
  have hray : ∀ θ : Q2 → ℂ, IsFace θ → Sp θ ⊆ Dk (κ : Q2 → ℂ) → Bl θ ⊆ Bl (κ : Q2 → ℂ) := by
    intro θ hθ hsp
    have h1 : Bl θ ⊆ Dk (κ : Q2 → ℂ) := by
      intro z hz
      by_contra hzD
      have hq : ∀ r : ℝ, 0 ≤ r → z + r * z ∉ Dk (κ : Q2 → ℂ) := by
        rintro r hr ⟨q, hq, hqe⟩
        apply hzD
        refine ⟨κ.symm z, ?_, by simp⟩
        have h1 : κ.symm z = (1 + r)⁻¹ • q := by
          have : z = (1 + r)⁻¹ • κ q := by
            show z = (1 + r)⁻¹ • (κ : Q2 → ℂ) q
            rw [hqe, Complex.real_smul]; push_cast
            have : (1 + r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < 1 + r).ne'
            field_simp
          conv_lhs => rw [this]
          rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
        rw [h1, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 1 + r)]
        rw [mem_closedBall_zero_iff] at hq
        calc (1 + r)⁻¹ * ‖q‖ ≤ 1 * 1 := by
              apply mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) hq (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hz0 : z ≠ 0 := by
        rintro rfl; exact hzD ⟨0, by simp, by simp⟩
      exact no_ray hθ hz hz0 fun t ht h => hq t ht (hsp h)
    have h2 := hθ.op.subset_interior_iff.2 h1
    have h3 : interior (Dk (κ : Q2 → ℂ)) = Bl (κ : Q2 → ℂ) := by
      have := κ.toHomeomorph.image_interior (closedBall (0:Q2) 1)
      rw [interior_closedBall _ one_ne_zero] at this
      exact this.symm
    rw [h3] at h2; exact h2
  have hb1 := hray θ₁ f1 (by rw [s1]; exact union_subset (hJ1.trans (Sp_sub _)) haD)
  have hb2 := hray θ₂ f2 (by rw [s2]; exact union_subset (hJ2.trans (Sp_sub _)) haD)
  have hd12 : Disjoint (Bl θ₁) (Sp θ₂) := by
    rw [Set.disjoint_left]; intro x hx hx'
    rw [s2] at hx'
    rcases hx' with hx' | hx'
    · exact Set.disjoint_left.1 hBS (hb1 hx) (hJ2 hx')
    · exact Set.disjoint_left.1 f1.disj hx (s1.symm.subset <| Or.inr hx')
  have hd21 : Disjoint (Bl θ₂) (Sp θ₁) := by
    rw [Set.disjoint_left]; intro x hx hx'
    rw [s1] at hx'
    rcases hx' with hx' | hx'
    · exact Set.disjoint_left.1 hBS (hb2 hx) (hJ1 hx')
    · exact Set.disjoint_left.1 f2.disj hx (s2.symm.subset <| Or.inr hx')
  have hdis : Disjoint (Bl θ₁) (Bl θ₂) := by
    by_contra hnd
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    have g1 := f2.conn_in f1.connB hd12 ⟨x, hx1, hx2⟩
    have hp : c (s/2) ∈ Dk θ₁ := Sp_sub _ (s1.symm.subset <| Or.inl ⟨s/2, ⟨by linarith, by linarith⟩, rfl⟩)
    have hp2 : c (s/2) ∈ Dk θ₂ :=
      closure_minimal (g1.trans (Bl_sub _)) f2.compact.isClosed (f1.subset_closure hp)
    rw [Dk, IsFace.union] at hp2
    rcases hp2 with hp2 | hp2
    · exact Set.disjoint_left.1 hBS (hb2 hp2) (hJ1 ⟨s/2, ⟨by linarith, by linarith⟩, rfl⟩)
    · have hp3 : c (s/2) ∈ Sp θ₂ := hp2
      rw [s2] at hp3
      rcases hp3 with ⟨u, hu, hue⟩ | ⟨u, hu, hue⟩
      · rcases cuv (s/2) ⟨by linarith, by linarith⟩ u ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1]) hue.symm with h | h
        · linarith [hu.1]
        · linarith [h.1]
      · rcases aci u hu (s/2) ⟨by linarith, by linarith⟩ hue with ⟨-, h | h⟩ | ⟨-, h⟩ <;> linarith
  refine ⟨θ₁, θ₂, f1, f2, s1, s2, hJ, ?_, hdis, ?_⟩
  · refine subset_antisymm ?_ (union_subset (union_subset hb1 hb2) aB)
    by_contra hns
    rw [Set.not_subset] at hns
    obtain ⟨w, hw, hw'⟩ := hns
    simp only [mem_union, not_or] at hw'
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw'
    set W := Bl (κ : Q2 → ℂ) ∩ (Dk θ₁ ∪ Dk θ₂)ᶜ with hW
    have hD1 : Dk θ₁ = Bl θ₁ ∪ Sp θ₁ := IsFace.union _
    have hD2 : Dk θ₂ = Bl θ₂ ∪ Sp θ₂ := IsFace.union _
    have hBa : ∀ x ∈ Bl (κ : Q2 → ℂ), x ∈ a '' Icc 0 1 → x ∈ a '' Ioo 0 1 := by
      intro x hx hxa
      rw [im_Icc] at hxa
      rcases hxa with h | rfl | rfl
      · exact h
      · rw [a0] at hx; exact (Set.disjoint_left.1 hBS hx (cS.subset <| ⟨0, by simp, rfl⟩)).elim
      · rw [a1] at hx; exact (Set.disjoint_left.1 hBS hx (cS.subset <| ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩)).elim
    have hwW : w ∈ W := by
      refine ⟨hw, ?_⟩
      rw [hD1, hD2, s1, s2]
      rintro ((h | h | h) | (h | h | h))
      · exact hw1 h
      · exact Set.disjoint_left.1 hBS hw (hJ1 h)
      · exact hw3 (hBa w hw h)
      · exact hw2 h
      · exact Set.disjoint_left.1 hBS hw (hJ2 h)
      · exact hw3 (hBa w hw h)
    let O : Fin 4 → Set ℂ := ![(Dk (κ : Q2 → ℂ))ᶜ, Bl θ₁, Bl θ₂, W]
    have d01 : Disjoint (Dk (κ : Q2 → ℂ))ᶜ (Bl θ₁) := Set.disjoint_left.2 fun x hx h => hx (Bl_sub _ (hb1 h))
    have d02 : Disjoint (Dk (κ : Q2 → ℂ))ᶜ (Bl θ₂) := Set.disjoint_left.2 fun x hx h => hx (Bl_sub _ (hb2 h))
    have d03 : Disjoint (Dk (κ : Q2 → ℂ))ᶜ W := Set.disjoint_left.2 fun x hx h => hx (Bl_sub _ h.1)
    have d13 : Disjoint (Bl θ₁) W := Set.disjoint_left.2 fun x hx h => h.2 (Or.inl (Bl_sub _ hx))
    have d23 : Disjoint (Bl θ₂) W := Set.disjoint_left.2 fun x hx h => h.2 (Or.inr (Bl_sub _ hx))
    have hB0 : (ball (0:Q2) 1).Nonempty := ⟨0, by simp⟩
    refine theta_count ac cc1 cc2 ai ci1 ci2 (by simp [hc₁, a0]) (by simp [hc₁, hc₂, c01]) (by simp [hc₁, a1])
      (by simp [hc₁, hc₂]) ?_ ?_ ?_ O ?_ ?_ ?_ ?_
    · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
      exact haIoo t ht _ ⟨(m1 u (Ioo_subset_Icc_self hu)).1, (m1 u (Ioo_subset_Icc_self hu)).2.trans hs1.le⟩ hue.symm
    · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
      have x1 := m1 t (Ioo_subset_Icc_self ht)
      have x2 := m2 u (Ioo_subset_Icc_self hu)
      rcases cuv _ ⟨x1.1, x1.2.trans hs1.le⟩ _ ⟨hs0.le.trans x2.1, x2.2⟩ (x1.2.trans x2.1) hue.symm with h | h
      · nlinarith [ht.2, x2.1]
      · nlinarith [ht.1, h.1, mul_pos hs0 ht.1]
    · rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
      exact haIoo t ht _ ⟨hs0.le.trans (m2 u (Ioo_subset_Icc_self hu)).1, (m2 u (Ioo_subset_Icc_self hu)).2⟩ hue.symm
    · intro i; fin_cases i
      · exact hκ.compact.isClosed.isOpen_compl
      · exact f1.op
      · exact f2.op
      · exact hκ.op.inter (f1.compact.union f2.compact).isClosed.isOpen_compl
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact d01
        | exact d02
        | exact d03
        | exact d01.symm
        | exact d02.symm
        | exact d03.symm
        | exact hdis
        | exact hdis.symm
        | exact d13
        | exact d13.symm
        | exact d23
        | exact d23.symm
    · intro i; fin_cases i
      · obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ Q2 1
        refine ⟨κ z, ?_⟩
        rintro ⟨q, hq, hqe⟩
        rw [κ.injective hqe, mem_closedBall_zero_iff] at hq; linarith
      · exact hB0.image _
      · exact hB0.image _
      · exact ⟨w, hwW⟩
    · intro z
      rw [i1, i2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hzD : z ∈ Dk (κ : Q2 → ℂ)
        · by_cases hz1 : z ∈ Bl θ₁
          · exact ⟨1, hz1⟩
          by_cases hz2 : z ∈ Bl θ₂
          · exact ⟨2, hz2⟩
          refine ⟨3, ?_, ?_⟩
          · rw [Dk, IsFace.union] at hzD
            refine hzD.resolve_right fun h => ?_
            have h' : z ∈ Sp (κ : Q2 → ℂ) := h
            rw [hJ] at h'
            exact h'.elim h2 h3
          · rw [hD1, hD2, s1, s2]
            rintro ((h | h | h) | (h | h | h))
            exacts [hz1 h, h2 h, h1 h, hz2 h, h3 h, h1 h]
        · exact ⟨0, hzD⟩
      · rintro ⟨i, hi⟩
        have x1 : ∀ {z}, z ∈ a '' Icc 0 1 ∨ z ∈ c '' Icc 0 s ∨ z ∈ c '' Icc s 1 → z ∈ Dk (κ : Q2 → ℂ) := by
          rintro z (h | h | h)
          exacts [haD h, Sp_sub _ (hJ1 h), Sp_sub _ (hJ2 h)]
        have x2 : ¬(z ∈ a '' Icc 0 1 ∨ z ∈ c '' Icc 0 s ∨ z ∈ c '' Icc s 1) := by
          intro h
          fin_cases i
          · exact hi (x1 h)
          · have hi' : z ∈ Bl θ₁ := hi
            rcases h with h | h | h
            · exact Set.disjoint_left.1 f1.disj hi' (s1.symm.subset <| Or.inr h)
            · exact Set.disjoint_left.1 f1.disj hi' (s1.symm.subset <| Or.inl h)
            · exact Set.disjoint_left.1 hBS (hb1 hi') (hJ2 h)
          · have hi' : z ∈ Bl θ₂ := hi
            rcases h with h | h | h
            · exact Set.disjoint_left.1 f2.disj hi' (s2.symm.subset <| Or.inr h)
            · exact Set.disjoint_left.1 hBS (hb2 hi') (hJ1 h)
            · exact Set.disjoint_left.1 f2.disj hi' (s2.symm.subset <| Or.inl h)
          · have hi' : z ∈ W := hi
            rcases h with h | h | h
            · exact hi'.2 (Or.inl (Sp_sub _ (s1.symm.subset <| Or.inr h)))
            · exact hi'.2 (Or.inl (Sp_sub _ (s1.symm.subset <| Or.inl h)))
            · exact hi'.2 (Or.inr (Sp_sub _ (s2.symm.subset <| Or.inl h)))
        simp only [not_or] at x2
        exact x2
  · rintro _ ⟨⟨t, ht, rfl⟩, ⟨u, hu, hue⟩⟩
    rcases cuv t ⟨ht.1, ht.2.trans hs1.le⟩ u ⟨hs0.le.trans hu.1, hu.2⟩ (ht.2.trans hu.1) hue.symm with h | h
    · right; rw [a1, mem_singleton_iff]; congr 1; linarith [ht.2, hu.1]
    · left; rw [h.1, a0]

/-- crosscuts split a disk -/
lemma split_disc {θ : Q2 → M} (hθ : IsFace θ) {c a : ℝ → M} {s : ℝ} (h : Cross θ c s a) :
    ∃ θ₁ θ₂, Split θ θ₁ θ₂ a (c '' Icc 0 s) (c '' Icc s 1) := by
  let κ : Q2 ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hl := hθ.inj.leftInvOn_invFunOn
  set ι : M → ℂ := fun x => κ (Function.invFunOn θ (closedBall 0 1) x) with hι
  have ιc : ContinuousOn ι (Dk θ) := κ.continuous.comp_continuousOn (inv_cont (isCompact_closedBall _ _) hθ.cont hθ.inj)
  have ιθ : ∀ q ∈ closedBall (0:Q2) 1, ι (θ q) = κ q := fun q hq => by simp only [hι, hl hq]
  have ιi : InjOn ι (Dk θ) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [ιθ p hp, ιθ q hq] at h; rw [κ.injective h]
  have ιB : ι '' Bl θ = Bl (κ : Q2 → ℂ) := by
    rw [image_image]; exact image_congr fun q hq => ιθ q (ball_subset_closedBall hq)
  have ιS : ι '' Sp θ = Sp (κ : Q2 → ℂ) := by
    rw [image_image]; exact image_congr fun q hq => ιθ q (sphere_subset_closedBall hq)
  set τ : ℂ → M := fun z => θ (κ.symm z) with hτ
  have τι : ∀ x ∈ Dk θ, τ (ι x) = x := by
    rintro _ ⟨q, hq, rfl⟩; rw [ιθ q hq]; simp [hτ]
  have cD : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Dk θ := fun t ht => Sp_sub _ (h.cS.subset <| ⟨t, ht, rfl⟩)
  have aD : ∀ t ∈ Icc (0:ℝ) 1, a t ∈ Dk θ := by
    intro t ht
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact Bl_sub _ (h.aB ⟨t, ht', rfl⟩)
    · rw [h.a0]; exact cD 0 (by simp)
    · rw [mem_singleton_iff] at ht'; subst ht'; rw [h.a1]; exact cD s ⟨h.hs.1.le, h.hs.2.le⟩
  obtain ⟨θ₁, θ₂, H⟩ := split_C κ (c := ι ∘ c) (a := ι ∘ a) (s := s)
    ⟨ιc.comp h.cc cD, congrArg ι h.c01, ιi.comp h.ci fun t ht => cD t (Ico_subset_Icc_self ht),
      by rw [image_comp, h.cS, ιS], h.hs, ιc.comp h.ac aD, ιi.comp h.ai aD, congrArg ι h.a0, congrArg ι h.a1,
      by rw [image_comp, ← ιB]; exact image_mono h.aB⟩
  have τκ : τ ∘ (κ : Q2 → ℂ) = θ := by ext q; simp [hτ]
  have hD1 : Dk θ₁ ⊆ Dk (κ : Q2 → ℂ) := by
    have := closure_mono (subset_union_left.trans (subset_union_left.trans H.bl.symm.subset))
    refine H.f1.subset_closure.trans (this.trans (closure_minimal (Bl_sub _) ?_))
    exact ((isCompact_closedBall _ _).image κ.continuous).isClosed
  have hD2 : Dk θ₂ ⊆ Dk (κ : Q2 → ℂ) := by
    have := closure_mono (subset_union_right.trans (subset_union_left.trans H.bl.symm.subset))
    refine H.f2.subset_closure.trans (this.trans (closure_minimal (Bl_sub _) ?_))
    exact ((isCompact_closedBall _ _).image κ.continuous).isClosed
  have τf : ∀ θ' : Q2 → ℂ, IsFace θ' → Dk θ' ⊆ Dk (κ : Q2 → ℂ) → IsFace (τ ∘ θ') := by
    intro θ' h' hD
    have hm : MapsTo (fun q => κ.symm (θ' q)) (closedBall 0 1) (closedBall 0 1) := by
      intro q hq
      obtain ⟨p, hp, hpe⟩ := hD ⟨q, hq, rfl⟩
      simp only [← hpe, ContinuousLinearEquiv.symm_apply_apply]; exact hp
    refine ⟨hθ.cont.comp (κ.symm.continuous.comp_continuousOn h'.cont) hm,
      hθ.inj.comp (κ.symm.injective.comp_injOn h'.inj) hm, ?_⟩
    have : τ ∘ θ' '' ball 0 1 = θ '' (κ.symm '' Bl θ') := by
      rw [image_comp, hτ, ← image_image θ κ.symm]
    rw [this]
    refine hθ.open_image (κ.symm.toHomeomorph.isOpenMap _ h'.op) ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact hm (ball_subset_closedBall hq)
  have τc : ∀ T : Set ℝ, T ⊆ Icc 0 1 → τ '' (ι ∘ c '' T) = c '' T := by
    intro T hT; rw [image_image]; exact image_congr fun t ht => τι _ (cD t (hT ht))
  have τa : ∀ T : Set ℝ, T ⊆ Icc 0 1 → τ '' (ι ∘ a '' T) = a '' T := by
    intro T hT; rw [image_image]; exact image_congr fun t ht => τι _ (aD t (hT ht))
  have τinj : InjOn τ (Dk (κ : Q2 → ℂ)) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    simp only [hτ, ContinuousLinearEquiv.symm_apply_apply] at h
    rw [hθ.inj hp hq h]
  have T1 : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right h.hs.2.le
  have T2 : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left h.hs.1.le
  refine ⟨τ ∘ θ₁, τ ∘ θ₂, τf _ H.f1 hD1, τf _ H.f2 hD2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Sp, image_comp]; show τ '' Sp θ₁ = _
    rw [H.s1, image_union, τc _ T1, τa _ subset_rfl]
  · rw [Sp, image_comp]; show τ '' Sp θ₂ = _
    rw [H.s2, image_union, τc _ T2, τa _ subset_rfl]
  · have := congrArg (image τ) H.sJ
    rw [image_union, τc _ T1, τc _ T2, ← image_comp, τκ] at this; exact this
  · have := congrArg (image τ) H.bl
    rw [image_union, image_union, τa _ Ioo_subset_Icc_self, ← image_comp, ← image_comp, ← image_comp, τκ] at this; exact this
  · rw [Bl, Bl, image_comp, image_comp]
    exact H.dis.image τinj ((Bl_sub _).trans hD1) ((Bl_sub _).trans hD2)
  · rintro x ⟨⟨t, ht, rfl⟩, ⟨u, hu, hue⟩⟩
    have h1 : (ι ∘ c) t ∈ ({(ι ∘ a) 0, (ι ∘ a) 1} : Set ℂ) := H.jj ⟨⟨t, ht, rfl⟩, ⟨u, hu, by simp [hue]⟩⟩
    rcases h1 with h1 | h1
    · left; exact ιi (cD t (T1 ht)) (aD 0 (by simp)) h1
    · right; exact ιi (cD t (T1 ht)) (aD 1 (by simp)) h1

end Rado

end PartH2

section PartR7
open Set Metric Topology Filter

namespace Rado

lemma exists_sigma : ∃ σ : ℝ → Q2, Continuous σ ∧ (∀ t, ∀ n : ℤ, σ (t + n) = σ t) ∧
    (∀ s t, σ s = σ t → ∃ n : ℤ, s = t + n) ∧ range σ = sphere 0 1 := by
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * Complex.I * t)
  have hen : ∀ t, ‖e t‖ = 1 := by
    intro t
    have : (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [e]
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsur : ∀ z : ℂ, ‖z‖ = 1 → ∃ t, e t = z := by
    intro z hz
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    have h4 : (2 * Real.pi * Complex.I * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) : ℂ) = z.arg * Complex.I := by
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    simp only [e]
    rw [h4]
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  refine ⟨fun t => h.symm (cE (e t)), ?_, ?_, ?_, ?_⟩
  · exact h.symm.continuous.comp (cE.continuous.comp (by fun_prop))
  · intro t n
    have : e (t + n) = e t := by
      simp only [e]
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    simp only [this]
  · intro s t hst
    have h5 := cE.injective (h.symm.injective hst)
    simp only [e] at h5
    rw [Complex.exp_eq_exp_iff_exists_int] at h5
    obtain ⟨n, hn⟩ := h5
    refine ⟨n, ?_⟩
    have h6 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h7 : (s : ℂ) = t + n := mul_left_cancel₀ h6 (by rw [hn]; ring)
    exact_mod_cast h7
  · ext q
    constructor
    · rintro ⟨t, rfl⟩
      have : cE (e t) ∈ h '' sphere 0 1 := by
        rw [h3, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hen]
      obtain ⟨q, hq, hq'⟩ := this
      simp only [← hq', Homeomorph.symm_apply_apply]; exact hq
    · intro hq
      have : h q ∈ sphere (0:E2) 1 := h3 ▸ mem_image_of_mem h hq
      obtain ⟨t, ht⟩ := hsur (cE.symm (h q)) (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 this)
      exact ⟨t, by simp [ht]⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]



end Rado

end PartR7

section PartH3
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

lemma circ_param' {θ : Q2 → M} (hθ : IsFace θ) : ∃ a : ℝ → M, Continuous a ∧
      (∀ s t, a s = a t → ∃ n : ℤ, s = t + n) ∧ (∀ t, ∀ n : ℤ, a (t + n) = a t) ∧
      range a = θ '' sphere 0 1 := by
  obtain ⟨σ, hσc, hσp, hσi, hσr⟩ := exists_sigma
  have hσs : ∀ t, σ t ∈ sphere (0:Q2) 1 := fun t => hσr ▸ mem_range_self t
  refine ⟨fun t => θ (σ t), hθ.cont.comp_continuous hσc fun t => sphere_subset_closedBall (hσs _), ?_, ?_, ?_⟩
  · intro s t hst
    exact hσi _ _ (hθ.inj (sphere_subset_closedBall (hσs _)) (sphere_subset_closedBall (hσs _)) hst)
  · intro t n; simp only [hσp]
  · rw [← hσr, ← range_comp]; rfl

/-- a crosscut is a `Cross` for a suitable parametrization of the boundary -/
lemma exists_cross {θ : Q2 → M} (hθ : IsFace θ) {a : ℝ → M} (ac : ContinuousOn a (Icc 0 1)) (ai : InjOn a (Icc 0 1))
    (h0 : a 0 ∈ Sp θ) (h1 : a 1 ∈ Sp θ) (hB : a '' Ioo 0 1 ⊆ Bl θ) : ∃ c s, Cross θ c s a := by
  obtain ⟨p, pc, pi, pp, pr⟩ := circ_param' hθ
  obtain ⟨t0, ht0⟩ : a 0 ∈ range p := pr ▸ h0
  obtain ⟨t1, ht1⟩ : a 1 ∈ range p := pr ▸ h1
  have hne : a 0 ≠ a 1 := fun h => by have := ai (by simp) (by simp) h; norm_num at this
  set c : ℝ → M := fun t => p (t0 + t) with hc
  have hfr : ∀ x, ∃ s ∈ Ico (0:ℝ) 1, c s = p x := by
    intro x
    refine ⟨Int.fract (x - t0), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have h2 := pp x (-⌊x - t0⌋)
    rw [← h2]; simp only [hc]; congr 1
    have := Int.self_sub_floor (x - t0)
    push_cast; linarith
  obtain ⟨s, hs, hsc⟩ := hfr t1
  have c0 : c 0 = a 0 := by simp [hc, ht0]
  refine ⟨c, s, ⟨(pc.comp (by fun_prop)).continuousOn, ?_, ?_, ?_, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, ac, ai, c0.symm, by rw [hsc, ht1], hB⟩⟩
  · simp only [hc]
    have := pp (t0 + 0) 1
    rw [← this]; congr 1; push_cast; ring
  · intro x hx y hy h
    obtain ⟨n, hn⟩ := pi _ _ h
    have h3 : (n:ℝ) < 1 := by linarith [hx.2, hy.1]
    have h4 : (-1:ℝ) < n := by linarith [hx.1, hy.2]
    have h5 : n = 0 := by
      have a1 : n < 1 := by exact_mod_cast h3
      have a2 : -1 < n := by exact_mod_cast h4
      omega
    rw [h5] at hn; push_cast at hn; linarith
  · rw [Sp, ← pr]; ext x; constructor
    · rintro ⟨t, -, rfl⟩; exact mem_range_self _
    · rintro ⟨t, rfl⟩
      obtain ⟨u, hu, hue⟩ := hfr t
      exact ⟨u, Ico_subset_Icc_self hu, hue⟩
  · rintro rfl; exact hne (by rw [← c0, hsc, ht1])

lemma split_sets {θ θ₁ θ₂ : Q2 → M} {a : ℝ → M} {J₁ J₂ : Set M} (hθ : IsFace θ)
    (h : Split θ θ₁ θ₂ a J₁ J₂) (hae : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ) :
    Dk θ = Dk θ₁ ∪ Dk θ₂ ∧ Dk θ₁ ∩ Dk θ₂ ⊆ a '' Icc 0 1 := by
    have hA : a '' Icc 0 1 ⊆ Dk θ := by
      rw [im_Icc]; rintro x (hx | rfl | rfl)
      · exact Bl_sub _ (h.bl.symm.subset (Or.inr hx))
      · exact Sp_sub _ hae.1
      · exact Sp_sub _ hae.2
    have e1 : Dk θ₁ = Bl θ₁ ∪ Sp θ₁ := IsFace.union _
    have e2 : Dk θ₂ = Bl θ₂ ∪ Sp θ₂ := IsFace.union _
    have e : Dk θ = Bl θ ∪ Sp θ := IsFace.union _
    constructor
    · apply subset_antisymm
      · rw [e, e1, e2, h.bl, h.sJ, h.s1, h.s2, im_Icc]
        rintro x (((hx | hx) | hx) | (hx | hx))
        · exact Or.inl (Or.inl hx)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl (Or.inr (Or.inr (Or.inl hx)))
        · exact Or.inl (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inl hx))
      · rw [e1, e2, h.s1, h.s2]
        rintro x ((hx | hx | hx) | (hx | hx | hx))
        · exact Bl_sub _ (h.bl.symm.subset (Or.inl (Or.inl hx)))
        · exact Sp_sub _ (h.sJ.symm.subset (Or.inl hx))
        · exact hA hx
        · exact Bl_sub _ (h.bl.symm.subset (Or.inl (Or.inr hx)))
        · exact Sp_sub _ (h.sJ.symm.subset (Or.inr hx))
        · exact hA hx
    · have b1 : ∀ x ∈ Bl θ₁, x ∈ Sp θ → False := fun x hx hx' =>
        Set.disjoint_left.1 hθ.disj (h.bl.symm.subset (Or.inl (Or.inl hx))) hx'
      have b2 : ∀ x ∈ Bl θ₂, x ∈ Sp θ → False := fun x hx hx' =>
        Set.disjoint_left.1 hθ.disj (h.bl.symm.subset (Or.inl (Or.inr hx))) hx'
      rw [e1, e2]
      rintro x ⟨hx | hx, hx' | hx'⟩
      · exact (Set.disjoint_left.1 h.dis hx hx').elim
      · rw [h.s2] at hx'
        rcases hx' with hx' | hx'
        · exact (b1 x hx (h.sJ.symm.subset (Or.inr hx'))).elim
        · exact hx'
      · rw [h.s1] at hx
        rcases hx with hx | hx
        · exact (b2 x hx' (h.sJ.symm.subset (Or.inl hx))).elim
        · exact hx
      · rw [h.s1] at hx; rw [h.s2] at hx'
        rcases hx with hx | hx
        · rcases hx' with hx' | hx'
          · rcases h.jj ⟨hx, hx'⟩ with rfl | rfl
            · exact ⟨0, by simp, rfl⟩
            · exact ⟨1, by simp, rfl⟩
          · exact hx'
        · exact hx

/-- gluing over a split -/
lemma glue2 {θ θ₁ θ₂ : Q2 → M} {θ' θ₁' θ₂' : Q2 → M'} {a : ℝ → M} {b : ℝ → M'} {J₁ J₂ : Set M} {J₁' J₂' : Set M'}
    (hθ : IsFace θ) (hθ' : IsFace θ')
    (h : Split θ θ₁ θ₂ a J₁ J₂) (h' : Split θ' θ₁' θ₂' b J₁' J₂') {Ψ₁ Ψ₂ : M → M'} (f1 : FMap θ₁ θ₁' Ψ₁) (f2 : FMap θ₂ θ₂' Ψ₂)
    (a1 : ∀ t ∈ Icc (0:ℝ) 1, Ψ₁ (a t) = b t) (a2 : ∀ t ∈ Icc (0:ℝ) 1, Ψ₂ (a t) = b t)
    (j1 : Ψ₁ '' J₁ = J₁') (j2 : Ψ₂ '' J₂ = J₂') (hae : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ) (hbe : b 0 ∈ Sp θ' ∧ b 1 ∈ Sp θ') :
    ∃ Ψ, FMap θ θ' Ψ ∧ (∀ x ∈ Dk θ₁, Ψ x = Ψ₁ x) ∧ ∀ x ∈ Dk θ₂, Ψ x = Ψ₂ x := by
  classical
  obtain ⟨u1, i1⟩ := split_sets hθ h hae
  obtain ⟨u2, i2⟩ := split_sets hθ' h' hbe
  set Ψ : M → M' := fun x => if x ∈ Dk θ₁ then Ψ₁ x else Ψ₂ x with hΨ
  have k1 : ∀ x ∈ Dk θ₁, Ψ x = Ψ₁ x := fun x hx => if_pos hx
  have k2 : ∀ x ∈ Dk θ₂, Ψ x = Ψ₂ x := by
    intro x hx
    by_cases hx1 : x ∈ Dk θ₁
    · obtain ⟨t, ht, rfl⟩ := i1 ⟨hx1, hx⟩
      rw [k1 _ hx1, a1 t ht, a2 t ht]
    · exact if_neg hx1
  have A1 : a '' Icc 0 1 ⊆ Dk θ₁ := subset_union_right.trans (h.s1.symm.subset.trans (Sp_sub _))
  have A2 : a '' Icc 0 1 ⊆ Dk θ₂ := subset_union_right.trans (h.s2.symm.subset.trans (Sp_sub _))
  have key : ∀ x ∈ Dk θ₁, ∀ y ∈ Dk θ₂, Ψ₁ x = Ψ₂ y → x = y := by
    intro x hx y hy hxy
    have p1 : Ψ₁ x ∈ Dk θ₁' := f1.d ▸ mem_image_of_mem Ψ₁ hx
    have p2 : Ψ₁ x ∈ Dk θ₂' := by rw [hxy, ← f2.d]; exact mem_image_of_mem Ψ₂ hy
    obtain ⟨t, ht, hte⟩ := i2 ⟨p1, p2⟩
    have q1 : a t = x := f1.inj (A1 ⟨t, ht, rfl⟩) hx (by rw [a1 t ht, hte])
    have q2 : a t = y := f2.inj (A2 ⟨t, ht, rfl⟩) hy (by rw [a2 t ht, hte, hxy])
    rw [← q1, ← q2]
  refine ⟨Ψ, FMap.mk' hθ hθ' ?_ ?_ ?_ ?_, k1, k2⟩
  · rw [u1]
    exact (f1.cont.congr k1).union_of_isClosed (f2.cont.congr k2) h.f1.compact.isClosed h.f2.compact.isClosed
  · rw [u1]
    rintro x (hx | hx) y (hy | hy) hxy
    · rw [k1 x hx, k1 y hy] at hxy; exact f1.inj hx hy hxy
    · rw [k1 x hx, k2 y hy] at hxy; exact key x hx y hy hxy
    · rw [k2 x hx, k1 y hy] at hxy; exact (key y hy x hx hxy.symm).symm
    · rw [k2 x hx, k2 y hy] at hxy; exact f2.inj hx hy hxy
  · rw [u1, u2, image_union, image_congr k1, image_congr k2, f1.d, f2.d]
  · have s1 : J₁ ⊆ Dk θ₁ := subset_union_left.trans (h.s1.symm.subset.trans (Sp_sub _))
    have s2 : J₂ ⊆ Dk θ₂ := subset_union_left.trans (h.s2.symm.subset.trans (Sp_sub _))
    rw [h.sJ, h'.sJ, image_union, image_congr fun x hx => k1 x (s1 hx), image_congr fun x hx => k2 x (s2 hx), j1, j2]

/-- boundary map for one side -/
lemma bdmap {θ : Q2 → M} {θ' : Q2 → M'} (hθ : IsFace θ) (hθ' : IsFace θ') {g : M → M'} (hg : FMap θ θ' g)
    {a : ℝ → M} {b : ℝ → M'} (ac : ContinuousOn a (Icc 0 1)) (ai : InjOn a (Icc 0 1)) (aB : a '' Ioo 0 1 ⊆ Bl θ)
    (bc : ContinuousOn b (Icc 0 1)) (bi : InjOn b (Icc 0 1)) (bB : b '' Ioo 0 1 ⊆ Bl θ')
    (h0 : b 0 = g (a 0)) (h1 : b 1 = g (a 1)) (hs : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ) {J : Set M} (hJ : IsClosed J) (hJS : J ⊆ Sp θ) :
    ∃ φ : M → M', ContinuousOn φ (J ∪ a '' Icc 0 1) ∧ InjOn φ (J ∪ a '' Icc 0 1) ∧ (∀ x ∈ J, φ x = g x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, φ (a t) = b t) ∧ φ '' (J ∪ a '' Icc 0 1) = g '' J ∪ b '' Icc 0 1 := by
  classical
  have al := ai.leftInvOn_invFunOn
  set φ : M → M' := fun x => if x ∈ a '' Icc 0 1 then b (Function.invFunOn a (Icc 0 1) x) else g x with hφ
  have k2 : ∀ t ∈ Icc (0:ℝ) 1, φ (a t) = b t := by
    intro t ht
    simp only [hφ, if_pos (mem_image_of_mem a ht), al ht]
  have hJa : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, a t = x → t = 0 ∨ t = 1 := by
    intro x hx t ht hte
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | ht'
    · exact (Set.disjoint_left.1 hθ.disj (aB ⟨t, ht', rfl⟩) (hte ▸ hJS hx)).elim
    · exact ht'
  have k1 : ∀ x ∈ J, φ x = g x := by
    intro x hx
    by_cases hxa : x ∈ a '' Icc 0 1
    · obtain ⟨t, ht, rfl⟩ := hxa
      rw [k2 t ht]
      rcases hJa _ hx t ht rfl with rfl | rfl
      · exact h0
      · exact h1
    · exact if_neg hxa
  have hAc : ContinuousOn φ (a '' Icc 0 1) := by
    refine (bc.comp (inv_cont isCompact_Icc ac ai) ?_).congr (f := b ∘ Function.invFunOn a (Icc 0 1)) ?_
    · rintro _ ⟨t, ht, rfl⟩; rw [al ht]; exact ht
    · rintro _ ⟨t, ht, rfl⟩; rw [k2 t ht, Function.comp, al ht]
  have key : ∀ x ∈ J, ∀ t ∈ Icc (0:ℝ) 1, g x = b t → x = a t := by
    intro x hx t ht h
    have hgS : g x ∈ Sp θ' := hg.s ▸ mem_image_of_mem g (hJS hx)
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact (Set.disjoint_left.1 hθ'.disj (bB ⟨t, ht', rfl⟩) (h ▸ hgS)).elim
    · rw [h0] at h; exact hg.inj (Sp_sub _ (hJS hx)) (Sp_sub _ hs.1) h
    · rw [mem_singleton_iff] at ht'; subst ht'
      rw [h1] at h; exact hg.inj (Sp_sub _ (hJS hx)) (Sp_sub _ hs.2) h
  refine ⟨φ, ?_, ?_, k1, k2, ?_⟩
  · exact ((hg.cont.mono (hJS.trans (Sp_sub _))).congr k1).union_of_isClosed hAc hJ
      (isCompact_Icc.image_of_continuousOn ac).isClosed
  · rintro x (hx | ⟨t, ht, rfl⟩) y (hy | ⟨u, hu, rfl⟩) h
    · rw [k1 x hx, k1 y hy] at h; exact hg.inj (Sp_sub _ (hJS hx)) (Sp_sub _ (hJS hy)) h
    · rw [k1 x hx, k2 u hu] at h; exact key x hx u hu h
    · rw [k2 t ht, k1 y hy] at h; exact (key y hy t ht h.symm).symm
    · rw [k2 t ht, k2 u hu] at h; rw [bi ht hu h]
  · rw [image_union, image_congr k1, image_image, image_congr k2]

lemma crosscut {θ : Q2 → M} {θ' : Q2 → M'} (hθ : IsFace θ) (hθ' : IsFace θ') {g : M → M'} (hg : FMap θ θ' g)
    {a : ℝ → M} {b : ℝ → M'} {c : ℝ → M} {s : ℝ} (hc : Cross θ c s a)
    (bc : ContinuousOn b (Icc 0 1)) (bi : InjOn b (Icc 0 1)) (bB : b '' Ioo 0 1 ⊆ Bl θ')
    (h0 : b 0 = g (a 0)) (h1 : b 1 = g (a 1)) :
    ∃ θ₁ θ₂ θ₁' θ₂' Ψ₁ Ψ₂, Split θ θ₁ θ₂ a (c '' Icc 0 s) (c '' Icc s 1) ∧
      Split θ' θ₁' θ₂' b (g '' (c '' Icc 0 s)) (g '' (c '' Icc s 1)) ∧ FMap θ₁ θ₁' Ψ₁ ∧ FMap θ₂ θ₂' Ψ₂ ∧
      (∀ x ∈ c '' Icc 0 s, Ψ₁ x = g x) ∧ (∀ x ∈ c '' Icc s 1, Ψ₂ x = g x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Ψ₁ (a t) = b t) ∧ ∀ t ∈ Icc (0:ℝ) 1, Ψ₂ (a t) = b t := by
  have cS : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Sp θ := fun t ht => hc.cS.subset ⟨t, ht, rfl⟩
  have hs01 : s ∈ Icc (0:ℝ) 1 := ⟨hc.hs.1.le, hc.hs.2.le⟩
  have has : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ := ⟨by rw [hc.a0]; exact cS 0 (by simp), by rw [hc.a1]; exact cS s hs01⟩
  have T1 : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hc.hs.2.le
  have T2 : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hc.hs.1.le
  have hc' : Cross θ' (g ∘ c) s b :=
    ⟨hg.cont.comp hc.cc fun t ht => Sp_sub _ (cS t ht), congrArg g hc.c01,
      hg.inj.comp hc.ci fun t ht => Sp_sub _ (cS t (Ico_subset_Icc_self ht)), by rw [image_comp, hc.cS, hg.s], hc.hs,
      bc, bi, by rw [h0, hc.a0]; rfl, by rw [h1, hc.a1]; rfl, bB⟩
  obtain ⟨θ₁, θ₂, H⟩ := split_disc hθ hc
  obtain ⟨θ₁', θ₂', H'⟩ := split_disc hθ' hc'
  rw [image_comp, image_comp] at H'
  have cl : ∀ {u v : ℝ}, Icc u v ⊆ Icc (0:ℝ) 1 → IsClosed (c '' Icc u v) := fun h =>
    (isCompact_Icc.image_of_continuousOn (hc.cc.mono h)).isClosed
  have cs : ∀ {u v : ℝ}, Icc u v ⊆ Icc (0:ℝ) 1 → c '' Icc u v ⊆ Sp θ := fun h => (image_mono h).trans hc.cS.subset
  obtain ⟨φ₁, p1, p2, p3, p4, p5⟩ := bdmap hθ hθ' hg hc.ac hc.ai hc.aB bc bi bB h0 h1 has (cl T1) (cs T1)
  obtain ⟨φ₂, q1, q2, q3, q4, q5⟩ := bdmap hθ hθ' hg hc.ac hc.ai hc.aB bc bi bB h0 h1 has (cl T2) (cs T2)
  rw [← H.s1] at p1 p2 p5; rw [← H'.s1] at p5
  rw [← H.s2] at q1 q2 q5; rw [← H'.s2] at q5
  obtain ⟨Ψ₁, r1, r2⟩ := ext_disc H.f1 H'.f1 p1 p2 p5
  obtain ⟨Ψ₂, s1, s2⟩ := ext_disc H.f2 H'.f2 q1 q2 q5
  refine ⟨θ₁, θ₂, θ₁', θ₂', Ψ₁, Ψ₂, H, H', r1, s1, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [r2 x (H.s1.symm.subset (Or.inl hx)), p3 x hx]
  · intro x hx; rw [s2 x (H.s2.symm.subset (Or.inl hx)), q3 x hx]
  · intro t ht; rw [r2 _ (H.s1.symm.subset (Or.inr ⟨t, ht, rfl⟩)), p4 t ht]
  · intro t ht; rw [s2 _ (H.s2.symm.subset (Or.inr ⟨t, ht, rfl⟩)), q4 t ht]

/-- one crosscut can be moved to any other with the same end points -/
lemma move_cross {θ : Q2 → M} {θ' : Q2 → M'} (hθ : IsFace θ) (hθ' : IsFace θ') {g : M → M'} (hg : FMap θ θ' g)
    {a : ℝ → M} {b : ℝ → M'} (ac : ContinuousOn a (Icc 0 1)) (ai : InjOn a (Icc 0 1)) (aB : a '' Ioo 0 1 ⊆ Bl θ)
    (as : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ)
    (bc : ContinuousOn b (Icc 0 1)) (bi : InjOn b (Icc 0 1)) (bB : b '' Ioo 0 1 ⊆ Bl θ')
    (h0 : b 0 = g (a 0)) (h1 : b 1 = g (a 1)) :
    ∃ Ψ, FMap θ θ' Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧ ∀ t ∈ Icc (0:ℝ) 1, Ψ (a t) = b t := by
  obtain ⟨c, s, hc⟩ := exists_cross hθ ac ai as.1 as.2 aB
  obtain ⟨θ₁, θ₂, θ₁', θ₂', Ψ₁, Ψ₂, H, H', f1, f2, e1, e2, e3, e4⟩ := crosscut hθ hθ' hg hc bc bi bB h0 h1
  have gs : ∀ x ∈ Sp θ, g x ∈ Sp θ' := fun x hx => hg.s ▸ mem_image_of_mem g hx
  obtain ⟨Ψ, F, k1, k2⟩ := glue2 hθ hθ' H H' f1 f2 e3 e4 (image_congr e1) (image_congr e2) as
    ⟨h0 ▸ gs _ as.1, h1 ▸ gs _ as.2⟩
  refine ⟨Ψ, F, ?_, ?_⟩
  · intro x hx
    rw [H.sJ] at hx
    rcases hx with hx | hx
    · rw [k1 x (Sp_sub _ (H.s1.symm.subset (Or.inl hx))), e1 x hx]
    · rw [k2 x (Sp_sub _ (H.s2.symm.subset (Or.inl hx))), e2 x hx]
  · intro t ht
    rw [k1 _ (Sp_sub _ (H.s1.symm.subset (Or.inr ⟨t, ht, rfl⟩))), e3 t ht]

end Rado

end PartH3

section PartH4
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

structure Ray (θ : Q2 → M) (v : M) (e : ℝ → M) : Prop where
  c : ContinuousOn e (Icc 0 1)
  i : InjOn e (Icc 0 1)
  z : e 0 = v
  s : e 1 ∈ Sp θ
  B : e '' Ioo 0 1 ⊆ Bl θ

lemma Bl_Sp {θ : Q2 → M} (h : IsFace θ) {x : M} (h1 : x ∈ Bl θ) (h2 : x ∈ Sp θ) : False :=
  Set.disjoint_left.1 h.disj h1 h2

lemma side1 {θ θ₁ θ₂ : Q2 → M} {a : ℝ → M} {J₁ J₂ : Set M} (hθ : IsFace θ)
    (h : Split θ θ₁ θ₂ a J₁ J₂) {v : M} {e : ℝ → M} (he : Ray θ v e) (hav : ∀ t ∈ Ioc (0:ℝ) 1, e t ∉ a '' Icc 0 1) :
    Ray θ₁ v e ∨ Ray θ₂ v e := by
  have hc : IsPreconnected (e '' Ioo 0 1) := isPreconnected_Ioo.image _ (he.c.mono Ioo_subset_Icc_self)
  have hsub : e '' Ioo 0 1 ⊆ Bl θ₁ ∪ Bl θ₂ := by
    rintro _ ⟨t, ht, rfl⟩
    have := h.bl.subset (he.B ⟨t, ht, rfl⟩)
    rcases this with h1 | h1
    · exact h1
    · exact (hav t ⟨ht.1, ht.2.le⟩ (image_mono Ioo_subset_Icc_self h1)).elim
  have hne : (e '' Ioo 0 1).Nonempty := ⟨e (1/2), 1/2, by norm_num, rfl⟩
  have hcl : e 1 ∈ closure (e '' Ioo 0 1) := by
    have : ContinuousWithinAt e (Ioo 0 1) 1 := (he.c 1 (by simp)).mono Ioo_subset_Icc_self
    exact this.mem_closure_image (by rw [closure_Ioo zero_ne_one]; simp)
  have fin : ∀ θ' : Q2 → M, IsFace θ' → Bl θ' ⊆ Bl θ → e '' Ioo 0 1 ⊆ Bl θ' → Ray θ' v e := by
    intro θ' h' hB hs
    refine ⟨he.c, he.i, he.z, ?_, hs⟩
    have h1 : e 1 ∈ Dk θ' := closure_minimal (hs.trans (Bl_sub _)) h'.compact.isClosed hcl
    rw [Dk, IsFace.union] at h1
    exact h1.resolve_left fun h2 => Bl_Sp hθ (hB h2) he.s
  obtain ⟨x, hx⟩ := hne
  rcases hsub hx with h1 | h1
  · exact Or.inl (fin θ₁ h.f1 (fun y hy => h.bl.symm.subset (Or.inl (Or.inl hy)))
      (hc.subset_left_of_subset_union h.f1.op h.f2.op h.dis hsub ⟨x, hx, h1⟩))
  · exact Or.inr (fin θ₂ h.f2 (fun y hy => h.bl.symm.subset (Or.inl (Or.inr hy)))
      (hc.subset_right_of_subset_union h.f1.op h.f2.op h.dis hsub ⟨x, hx, h1⟩))

variable {ι : Type*} [DecidableEq ι]

def StarC (θ : Q2 → M) (θ' : Q2 → M') (g : M → M') (I : Finset ι) (e : ι → ℝ → M) (α : ι → ℝ → M') : Prop :=
  ∃ Ψ, FMap θ θ' Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧ ∀ i ∈ I, ∀ t ∈ Icc (0:ℝ) 1, Ψ (e i t) = α i t

lemma star_step {θ : Q2 → M} {θ' : Q2 → M'} (hθ : IsFace θ) (hθ' : IsFace θ') {g : M → M'} (hg : FMap θ θ' g)
    {a : ℝ → M} {b : ℝ → M'} (ac : ContinuousOn a (Icc 0 1)) (ai : InjOn a (Icc 0 1)) (aB : a '' Ioo 0 1 ⊆ Bl θ)
    (as : a 0 ∈ Sp θ ∧ a 1 ∈ Sp θ)
    (bc : ContinuousOn b (Icc 0 1)) (bi : InjOn b (Icc 0 1)) (bB : b '' Ioo 0 1 ⊆ Bl θ')
    (h0 : b 0 = g (a 0)) (h1 : b 1 = g (a 1)) (I : Finset ι) (e : ι → ℝ → M) (α : ι → ℝ → M') {v : M} {v' : M'}
    {tv : ℝ} (htv : tv ∈ Icc (0:ℝ) 1) (hv : a tv = v) (hv' : b tv = v')
    (he : ∀ i ∈ I, Ray θ v (e i)) (hα : ∀ i ∈ I, Ray θ' v' (α i))
    (he' : ∀ i ∈ I, ∀ t ∈ Ioc (0:ℝ) 1, e i t ∉ a '' Icc 0 1) (hα' : ∀ i ∈ I, ∀ t ∈ Ioc (0:ℝ) 1, α i t ∉ b '' Icc 0 1)
    (hend : ∀ i ∈ I, α i 1 = g (e i 1))
    (IH : ∀ (η : Q2 → M) (η' : Q2 → M') (Ψ : M → M') (I₁ : Finset ι), I₁ ⊆ I → IsFace η → IsFace η' → FMap η η' Ψ →
      v ∈ Sp η → Ψ v = v' → (∀ i ∈ I₁, Ray η v (e i)) → (∀ i ∈ I₁, Ray η' v' (α i)) →
      (∀ i ∈ I₁, α i 1 = Ψ (e i 1)) → StarC η η' Ψ I₁ e α) :
    ∃ Ψ, FMap θ θ' Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧ (∀ i ∈ I, ∀ t ∈ Icc (0:ℝ) 1, Ψ (e i t) = α i t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Ψ (a t) = b t := by
  classical
  obtain ⟨c, s, hc⟩ := exists_cross hθ ac ai as.1 as.2 aB
  obtain ⟨θ₁, θ₂, θ₁', θ₂', Ψ₁, Ψ₂, H, H', f1, f2, e1, e2, e3, e4⟩ := crosscut hθ hθ' hg hc bc bi bB h0 h1
  have gs : ∀ x ∈ Sp θ, g x ∈ Sp θ' := fun x hx => hg.s ▸ mem_image_of_mem g hx
  have bs : b 0 ∈ Sp θ' ∧ b 1 ∈ Sp θ' := ⟨h0 ▸ gs _ as.1, h1 ▸ gs _ as.2⟩
  have m1 : (1:ℝ) ∈ Ioc (0:ℝ) 1 := by simp
  -- end points
  have r1 : ∀ i ∈ I, Ray θ₁ v (e i) → e i 1 ∈ c '' Icc 0 s := by
    intro i hi h
    have := h.s; rw [H.s1] at this
    exact this.resolve_right (he' i hi 1 m1)
  have r2 : ∀ i ∈ I, Ray θ₂ v (e i) → e i 1 ∈ c '' Icc s 1 := by
    intro i hi h
    have := h.s; rw [H.s2] at this
    exact this.resolve_right (he' i hi 1 m1)
  have r1' : ∀ i ∈ I, Ray θ₁' v' (α i) → α i 1 ∈ g '' (c '' Icc 0 s) := by
    intro i hi h
    have := h.s; rw [H'.s1] at this
    exact this.resolve_right (hα' i hi 1 m1)
  have r2' : ∀ i ∈ I, Ray θ₂' v' (α i) → α i 1 ∈ g '' (c '' Icc s 1) := by
    intro i hi h
    have := h.s; rw [H'.s2] at this
    exact this.resolve_right (hα' i hi 1 m1)
  have bad : ∀ i ∈ I, α i 1 ∈ g '' (c '' Icc 0 s) → α i 1 ∈ g '' (c '' Icc s 1) → False := by
    intro i hi h h'
    rcases H'.jj ⟨h, h'⟩ with h | h
    · exact hα' i hi 1 m1 ⟨0, by simp, h.symm⟩
    · exact hα' i hi 1 m1 ⟨1, by simp, h.symm⟩
  have D1 : ∀ i ∈ I, Ray θ₁ v (e i) → Ray θ₁' v' (α i) := by
    intro i hi h
    rcases side1 hθ' H' (hα i hi) (hα' i hi) with h' | h'
    · exact h'
    · refine (bad i hi ?_ (r2' i hi h')).elim
      rw [hend i hi]; exact mem_image_of_mem g (r1 i hi h)
  have D2 : ∀ i ∈ I, Ray θ₂ v (e i) → Ray θ₂' v' (α i) := by
    intro i hi h
    rcases side1 hθ' H' (hα i hi) (hα' i hi) with h' | h'
    · refine (bad i hi (r1' i hi h') ?_).elim
      rw [hend i hi]; exact mem_image_of_mem g (r2 i hi h)
    · exact h'
  have A1 : ∀ t ∈ Icc (0:ℝ) 1, a t ∈ Sp θ₁ := fun t ht => H.s1.symm.subset (Or.inr ⟨t, ht, rfl⟩)
  have A2 : ∀ t ∈ Icc (0:ℝ) 1, a t ∈ Sp θ₂ := fun t ht => H.s2.symm.subset (Or.inr ⟨t, ht, rfl⟩)
  obtain ⟨Φ₁, F1, g1, k1⟩ := IH θ₁ θ₁' Ψ₁ (I.filter fun i => Ray θ₁ v (e i)) (Finset.filter_subset _ _) H.f1 H'.f1 f1
    (hv ▸ A1 tv htv) (by rw [← hv, e3 tv htv, hv']) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi => D1 i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2) (fun i hi => by
      obtain ⟨hi, hr⟩ := Finset.mem_filter.1 hi
      rw [hend i hi, e1 _ (r1 i hi hr)])
  obtain ⟨Φ₂, F2, g2, k2⟩ := IH θ₂ θ₂' Ψ₂ (I.filter fun i => Ray θ₂ v (e i)) (Finset.filter_subset _ _) H.f2 H'.f2 f2
    (hv ▸ A2 tv htv) (by rw [← hv, e4 tv htv, hv']) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi => D2 i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2) (fun i hi => by
      obtain ⟨hi, hr⟩ := Finset.mem_filter.1 hi
      rw [hend i hi, e2 _ (r2 i hi hr)])
  have J1 : ∀ x ∈ c '' Icc 0 s, x ∈ Sp θ₁ := fun x hx => H.s1.symm.subset (Or.inl hx)
  have J2 : ∀ x ∈ c '' Icc s 1, x ∈ Sp θ₂ := fun x hx => H.s2.symm.subset (Or.inl hx)
  obtain ⟨Ψ, F, l1, l2⟩ := glue2 hθ hθ' H H' F1 F2 (fun t ht => by rw [g1 _ (A1 t ht), e3 t ht])
    (fun t ht => by rw [g2 _ (A2 t ht), e4 t ht])
    (image_congr fun x hx => by rw [g1 _ (J1 x hx), e1 x hx]) (image_congr fun x hx => by rw [g2 _ (J2 x hx), e2 x hx]) as bs
  refine ⟨Ψ, F, ?_, ?_, ?_⟩
  · intro x hx
    rw [H.sJ] at hx
    rcases hx with hx | hx
    · rw [l1 x (Sp_sub _ (J1 x hx)), g1 _ (J1 x hx), e1 x hx]
    · rw [l2 x (Sp_sub _ (J2 x hx)), g2 _ (J2 x hx), e2 x hx]
  · intro i hi t ht
    have mD : ∀ η : Q2 → M, v ∈ Sp η → Ray η v (e i) → e i t ∈ Dk η := by
      intro η hvη h
      rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
      · exact Bl_sub _ (h.B ⟨t, ht', rfl⟩)
      · rw [h.z]; exact Sp_sub _ hvη
      · rw [mem_singleton_iff] at ht'; subst ht'; exact Sp_sub _ h.s
    rcases side1 hθ H (he i hi) (he' i hi) with h | h
    · rw [l1 _ (mD θ₁ (hv ▸ A1 tv htv) h), k1 i (Finset.mem_filter.2 ⟨hi, h⟩) t ht]
    · rw [l2 _ (mD θ₂ (hv ▸ A2 tv htv) h), k2 i (Finset.mem_filter.2 ⟨hi, h⟩) t ht]
  · intro t ht
    rw [l1 _ (Sp_sub _ (A1 t ht)), g1 _ (A1 t ht), e3 t ht]

/-- disjointness of the arcs of a star -/
def Dj {X : Type*} (I : Finset ι) (e : ι → ℝ → X) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, e i s = e j t → s = 0

theorem star_b (n : ℕ) : ∀ (I : Finset ι) (e : ι → ℝ → M) (α : ι → ℝ → M') (θ : Q2 → M) (θ' : Q2 → M') (g : M → M')
    (v : M) (v' : M'), I.card = n → IsFace θ → IsFace θ' → FMap θ θ' g → v ∈ Sp θ → g v = v' →
    (∀ i ∈ I, Ray θ v (e i)) → (∀ i ∈ I, Ray θ' v' (α i)) → (∀ i ∈ I, α i 1 = g (e i 1)) → Dj I e → Dj I α →
    StarC θ θ' g I e α := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro I e α θ θ' g v v' hn hθ hθ' hg hv hv' he hα hend hde hdα
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · exact ⟨g, hg, fun _ _ => rfl, by simp⟩
  have h0 := he i0 hi0
  have h0' := hα i0 hi0
  obtain ⟨Ψ, F, k1, k2, k3⟩ := star_step hθ hθ' hg h0.c h0.i h0.B ⟨h0.z.symm ▸ hv, h0.s⟩ h0'.c h0'.i h0'.B
    (by rw [h0.z, h0'.z, hv']) (hend i0 hi0) (I.erase i0) e α (tv := 0) (by simp) h0.z h0'.z
    (fun i hi => he i (Finset.mem_of_mem_erase hi)) (fun i hi => hα i (Finset.mem_of_mem_erase hi))
    (fun i hi t ht => by
      rintro ⟨u, hu, hue⟩
      have := hde i (Finset.mem_of_mem_erase hi) i0 hi0 (Finset.ne_of_mem_erase hi) t ⟨ht.1.le, ht.2⟩ u hu hue.symm
      linarith [ht.1])
    (fun i hi t ht => by
      rintro ⟨u, hu, hue⟩
      have := hdα i (Finset.mem_of_mem_erase hi) i0 hi0 (Finset.ne_of_mem_erase hi) t ⟨ht.1.le, ht.2⟩ u hu hue.symm
      linarith [ht.1])
    (fun i hi => hend i (Finset.mem_of_mem_erase hi))
    (fun η η' Ψ I₁ hI hη hη' hΨ hvη hΨv r1 r2 r3 =>
      have hc : I₁.card < n := by
        have := Finset.card_le_card hI
        rw [Finset.card_erase_of_mem hi0, hn] at this
        have : 0 < I.card := Finset.card_pos.2 ⟨i0, hi0⟩
        omega
      IH _ hc I₁ e α η η' Ψ v v' rfl hη hη' hΨ hvη hΨv r1 r2 r3
        (fun i hi j hj => hde i (Finset.mem_of_mem_erase (hI hi)) j (Finset.mem_of_mem_erase (hI hj)))
        (fun i hi j hj => hdα i (Finset.mem_of_mem_erase (hI hi)) j (Finset.mem_of_mem_erase (hI hj))))
  refine ⟨Ψ, F, k1, fun i hi t ht => ?_⟩
  by_cases h : i = i0
  · subst h; exact k3 t ht
  · exact k2 i (Finset.mem_erase.2 ⟨h, hi⟩) t ht

lemma two_inj {N : Type*} {I : Finset ι} {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) (f : ι → ℝ → N)
    (hf : ∀ k ∈ I, InjOn (f k) (Icc 0 1)) (hd : Dj I f) (h0 : f i 0 = f j 0) :
    InjOn (conc (fun t => f i (1 - t)) (f j)) (Icc 0 1) := by
  refine conc_injOn (by simpa using h0) ?_ (hf j hj) ?_
  · intro x hx y hy hxy
    have := hf i hi ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ hxy
    linarith
  · intro s hs t ht hst
    have h1 := hd i hi j hj hij (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht hst
    have h2 := hd j hj i hi hij.symm t ht (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hst.symm
    exact ⟨by linarith, h2⟩

lemma two_B {N : Type*} {i j : ι} (f : ι → ℝ → N) (S : Set N) (h1 : f i '' Ioo 0 1 ⊆ S) (h2 : f j '' Ioo 0 1 ⊆ S)
    (h3 : f i 0 ∈ S) (h4 : f i 0 = f j 0) : conc (fun t => f i (1 - t)) (f j) '' Ioo 0 1 ⊆ S := by
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_trichotomy t (1/2) with h | h | h
  · rw [conc_l h.le]; exact h1 ⟨1 - 2*t, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩
  · rw [conc_l h.le, h]; norm_num; exact h3
  · rw [conc_r (by simpa using h4) h.le]; exact h2 ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

lemma two_c {N : Type*} [TopologicalSpace N] {i j : ι} (f : ι → ℝ → N) (h1 : ContinuousOn (f i) (Icc 0 1))
    (h2 : ContinuousOn (f j) (Icc 0 1)) (h3 : f i 0 = f j 0) :
    ContinuousOn (conc (fun t => f i (1 - t)) (f j)) (Icc 0 1) :=
  conc_cont (by simpa using h3) (h1.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) h2

lemma two_I {N : Type*} {i j : ι} (f : ι → ℝ → N) (h : f i 0 = f j 0) :
    conc (fun t => f i (1 - t)) (f j) '' Icc 0 1 ⊆ f i '' Icc 0 1 ∪ f j '' Icc 0 1 := by
  rw [conc_image (by simpa using h)]
  refine union_subset_union_left _ ?_
  rintro _ ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

theorem star_i (I : Finset ι) (e : ι → ℝ → M) (α : ι → ℝ → M') (θ : Q2 → M) (θ' : Q2 → M') (g : M → M')
    (v : M) (v' : M') (hI : 1 < I.card) (hθ : IsFace θ) (hθ' : IsFace θ') (hg : FMap θ θ' g) (hv : v ∈ Bl θ)
    (hv' : v' ∈ Bl θ') (he : ∀ i ∈ I, Ray θ v (e i)) (hα : ∀ i ∈ I, Ray θ' v' (α i))
    (hend : ∀ i ∈ I, α i 1 = g (e i 1)) (hde : Dj I e) (hdα : Dj I α) :
    StarC θ θ' g I e α := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hI
  have z1 : e i 0 = e j 0 := by rw [(he i hi).z, (he j hj).z]
  have z2 : α i 0 = α j 0 := by rw [(hα i hi).z, (hα j hj).z]
  have mem' : ∀ k ∈ (I.erase i).erase j, k ∈ I ∧ k ≠ i ∧ k ≠ j := by
    intro k hk
    simp only [Finset.mem_erase] at hk
    exact ⟨hk.2.2, hk.2.1, hk.1⟩
  obtain ⟨Ψ, F, k1, k2, k3⟩ := star_step hθ hθ' hg (a := conc (fun t => e i (1 - t)) (e j)) (b := conc (fun t => α i (1 - t)) (α j))
    (two_c e (he i hi).c (he j hj).c z1) (two_inj hi hj hij e (fun k hk => (he k hk).i) hde z1)
    (two_B e _ (he i hi).B (he j hj).B ((he i hi).z ▸ hv) z1)
    ⟨by rw [conc_0]; simpa using (he i hi).s, by rw [conc_1]; exact (he j hj).s⟩
    (two_c α (hα i hi).c (hα j hj).c z2) (two_inj hi hj hij α (fun k hk => (hα k hk).i) hdα z2)
    (two_B α _ (hα i hi).B (hα j hj).B ((hα i hi).z ▸ hv') z2)
    (by rw [conc_0, conc_0]; simpa using hend i hi) (by rw [conc_1, conc_1]; exact hend j hj)
    ((I.erase i).erase j) e α (tv := 1/2) (by norm_num) (by rw [conc_l le_rfl]; simpa using (he i hi).z)
    (by rw [conc_l le_rfl]; simpa using (hα i hi).z)
    (fun k hk => he k (mem' k hk).1) (fun k hk => hα k (mem' k hk).1)
    (fun k hk t ht h => by
      rcases two_I e z1 h with ⟨u, hu, hue⟩ | ⟨u, hu, hue⟩
      · have := hde k (mem' k hk).1 i hi (mem' k hk).2.1 t ⟨ht.1.le, ht.2⟩ u hu hue.symm
        linarith [ht.1]
      · have := hde k (mem' k hk).1 j hj (mem' k hk).2.2 t ⟨ht.1.le, ht.2⟩ u hu hue.symm
        linarith [ht.1])
    (fun k hk t ht h => by
      rcases two_I α z2 h with ⟨u, hu, hue⟩ | ⟨u, hu, hue⟩
      · have := hdα k (mem' k hk).1 i hi (mem' k hk).2.1 t ⟨ht.1.le, ht.2⟩ u hu hue.symm
        linarith [ht.1]
      · have := hdα k (mem' k hk).1 j hj (mem' k hk).2.2 t ⟨ht.1.le, ht.2⟩ u hu hue.symm
        linarith [ht.1])
    (fun k hk => hend k (mem' k hk).1)
    (fun η η' Ψ I₁ hI hη hη' hΨ hvη hΨv r1 r2 r3 =>
      star_b _ I₁ e α η η' Ψ v v' rfl hη hη' hΨ hvη hΨv r1 r2 r3
        (fun k hk l hl => hde k (mem' k (hI hk)).1 l (mem' l (hI hl)).1)
        (fun k hk l hl => hdα k (mem' k (hI hk)).1 l (mem' l (hI hl)).1))
  refine ⟨Ψ, F, k1, fun k hk t ht => ?_⟩
  by_cases h : k = i
  · subst h
    have := k3 ((1 - t)/2) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [conc_l (by linarith [ht.1]), conc_l (by linarith [ht.1])] at this
    have h2 : 1 - 2 * ((1 - t) / 2) = t := by ring
    simp only [h2] at this; exact this
  by_cases h' : k = j
  · subst h'
    have := k3 ((1 + t)/2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [conc_r (by simpa using z1) (by linarith [ht.1]), conc_r (by simpa using z2) (by linarith [ht.1])] at this
    have h2 : 2 * ((1 + t) / 2) - 1 = t := by ring
    simp only [h2] at this; exact this
  · exact k2 k (Finset.mem_erase.2 ⟨h', Finset.mem_erase.2 ⟨h, hk⟩⟩) t ht

end Rado

end PartH4

section PartH5
open Set Metric Topology Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

/-- the identity on a circle does not extend to the disk without the centre -/
lemma no_retract (w : ℂ) (R : ℝ) (hR : 0 < R) (F : ℂ → ℂ) (hF : ContinuousOn F (closedBall w R))
    (hne : ∀ z ∈ closedBall w R, F z ≠ w) (hid : ∀ z ∈ sphere w R, F z = z) : False := by
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  set p : Q2 → ℂ := fun q => w + R * cE.symm (h q) with hp
  have hpc : Continuous p := by
    have := cE.symm.continuous.comp h.continuous
    exact continuous_const.add (continuous_const.mul this)
  have hpm : ∀ q ∈ closedBall (0:Q2) 1, p q ∈ closedBall w R := by
    intro q hq
    have : h q ∈ closedBall (0:E2) 1 := h2 ▸ mem_image_of_mem h hq
    rw [mem_closedBall_zero_iff] at this
    rw [mem_closedBall, dist_eq_norm, hp]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, LinearIsometryEquiv.norm_map]
    nlinarith
  obtain ⟨L, hL, hLe⟩ := exists_log (fun q => F (p q) - w)
    ((hF.comp hpc.continuousOn hpm).sub continuousOn_const) (fun q hq h0 => hne _ (hpm q hq) (sub_eq_zero.1 h0))
  set γ : ℝ → Q2 := fun t => h.symm (cE (Complex.exp (2 * Real.pi * t * Complex.I))) with hγ
  have hγc : Continuous γ := by
    refine h.symm.continuous.comp (cE.continuous.comp ?_)
    fun_prop
  have hexp : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 := by
    intro t
    have : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hγs : ∀ t, γ t ∈ sphere (0:Q2) 1 := by
    intro t
    have h4 : cE (Complex.exp (2 * Real.pi * t * Complex.I)) ∈ h '' sphere (0:Q2) 1 := by
      rw [h3, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hexp]
    obtain ⟨q, hq, hqe⟩ := h4
    simp only [hγ, ← hqe, h.symm_apply_apply]; exact hq
  have hpγ : ∀ t : ℝ, p (γ t) = w + R * Complex.exp (2 * Real.pi * t * Complex.I) := by
    intro t; simp [hp, hγ]
  have hsph : ∀ t : ℝ, p (γ t) ∈ sphere w R := by
    intro t
    rw [hpγ, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, hexp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
  have key := const_of_exp_eq (u := fun t => L (γ t)) (v := fun t => (Real.log R : ℂ) + 2 * Real.pi * t * Complex.I)
    zero_le_one (hL.comp hγc.continuousOn fun t _ => sphere_subset_closedBall (hγs t)) (by fun_prop) (by
      intro t ht
      rw [hLe _ (sphere_subset_closedBall (hγs t)), hid _ (hsph t), hpγ, add_sub_cancel_left, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hR])
  have h01 : γ 0 = γ 1 := by
    simp only [hγ]; congr 2
    rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
  simp only [h01, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.ofReal_one, mul_one] at key
  have h5 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination key
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h5

/-- invariance of domain in the plane, for closed disks -/
lemma iod_C {f : Q2 → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) :
    IsOpen (f '' ball 0 1) := by
  -- the boundary curve
  obtain ⟨σ, hσc, hσp, hσi, hσr⟩ := exists_sigma
  have hσs : ∀ t, σ t ∈ sphere (0:Q2) 1 := fun t => hσr ▸ mem_range_self t
  have him : (fun t => f (σ t)) '' Icc 0 1 = f '' sphere 0 1 := by
    ext x; constructor
    · rintro ⟨t, -, rfl⟩; exact ⟨σ t, hσs t, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [← hσr] at hq; obtain ⟨t, rfl⟩ := hq
      refine ⟨Int.fract t, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have := hσp t (-⌊t⌋)
      show f (σ _) = _
      rw [← this]; congr 2; have := Int.self_sub_floor t; push_cast; linarith
  obtain ⟨η, hη, hηs⟩ := jordan_face (fun t => f (σ t))
    (hc.comp hσc.continuousOn fun t _ => sphere_subset_closedBall (hσs t))
    (by show f (σ 0) = f (σ 1); have := hσp 0 1; rw [← this]; norm_num)
    (by
      intro x hx y hy h
      obtain ⟨n, hn⟩ := hσi _ _ (hi (sphere_subset_closedBall (hσs _)) (sphere_subset_closedBall (hσs _)) h)
      have h3 : (n:ℝ) < 1 := by linarith [hx.2, hy.1]
      have h4 : (-1:ℝ) < n := by linarith [hx.1, hy.2]
      have h5 : n = 0 := by
        have a1 : n < 1 := by exact_mod_cast h3
        have a2 : -1 < n := by exact_mod_cast h4
        omega
      rw [h5] at hn; push_cast at hn; linarith)
  rw [him] at hηs
  have hSp : Sp η = f '' sphere 0 1 := hηs
  have hsub : Bl η ⊆ f '' closedBall 0 1 := by
    intro w hw
    by_contra hwf
    have hfcl : IsCompact (f '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
    obtain ⟨L, hL, hLe⟩ := exists_log (fun q => f q - w) (hc.sub continuousOn_const)
      (fun q hq h0 => hwf ⟨q, hq, sub_eq_zero.1 h0⟩)
    set ℓ : ℂ → ℂ := fun z => L (Function.invFunOn f (closedBall 0 1) z) with hℓ
    have hfl := hi.leftInvOn_invFunOn
    have hℓc : ContinuousOn ℓ (f '' closedBall 0 1) := by
      refine hL.comp (inv_cont (isCompact_closedBall _ _) hc hi) ?_
      rintro _ ⟨q, hq, rfl⟩; rw [hfl hq]; exact hq
    have hℓe : ∀ z ∈ f '' closedBall 0 1, Complex.exp (ℓ z) = z - w := by
      rintro _ ⟨q, hq, rfl⟩; simp only [hℓ, hfl hq]; exact hLe q hq
    let s : Set ℂ := f '' closedBall 0 1
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (Y := ℂ) hfcl.isClosed
      ⟨s.domRestrict ℓ, continuousOn_iff_continuous_domRestrict.1 hℓc⟩
    have hge : ∀ z ∈ f '' closedBall 0 1, g z = ℓ z := fun z hz => by
      have : g z = ℓ z := DFunLike.congr_fun hg ⟨z, hz⟩
      exact this
    classical
    set F : ℂ → ℂ := fun z => if z ∈ Dk η then w + Complex.exp (g z) else z with hFdef
    have hfr : frontier (Dk η) ⊆ Sp η := by
      intro z hz
      rw [hη.compact.isClosed.frontier_eq] at hz
      have h1 : z ∈ η '' ball 0 1 ∪ η '' sphere 0 1 := (IsFace.union η).subset hz.1
      exact h1.resolve_left fun h => hz.2 (interior_maximal (Bl_sub η) hη.op h)
    have hFc : Continuous F := by
      refine Continuous.if (p := fun z => z ∈ Dk η) ?_ (by fun_prop) continuous_id
      intro z hz
      have h1 : z ∈ f '' sphere 0 1 := hSp ▸ hfr hz
      have h2 := image_mono sphere_subset_closedBall h1
      rw [hge z h2, hℓe z h2]; ring
    have hFn : ∀ z, F z ≠ w := by
      intro z
      by_cases hz : z ∈ Dk η
      · simp only [hFdef, if_pos hz]; simp [Complex.exp_ne_zero]
      · simp only [hFdef, if_neg hz]; rintro rfl; exact hz (Bl_sub _ hw)
    obtain ⟨R, hR⟩ := hη.compact.isBounded.subset_ball w
    have hR0 : 0 < R := by
      have := hR (Bl_sub _ hw); rw [mem_ball, dist_self] at this; exact this
    refine no_retract w R hR0 F hFc.continuousOn (fun z _ => hFn z) fun z hz => if_neg fun h => ?_
    have := hR h
    rw [mem_ball] at this; rw [mem_sphere] at hz; linarith
  have hsub2 : Bl η ⊆ f '' ball 0 1 := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := hsub hw
    rw [cb_eq] at hq
    rcases hq with hq | hq
    · exact ⟨q, hq, rfl⟩
    · exact (Bl_Sp hη hw (hSp ▸ ⟨q, hq, rfl⟩)).elim
  have hsub3 : f '' ball 0 1 ⊆ Bl η := by
    refine hη.conn_in ((convex_ball (0:Q2) 1).isPreconnected.image _ (hc.mono ball_subset_closedBall)) ?_ ?_
    · rw [hηs, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have := hi (sphere_subset_closedBall hy) (ball_subset_closedBall hx) hxy
      subst this
      rw [mem_ball] at hx; rw [mem_sphere] at hy; linarith
    · obtain ⟨x, hx⟩ : (Bl η).Nonempty := ⟨η 0, 0, by simp, rfl⟩
      exact ⟨x, hsub2 hx, hx⟩
  rw [subset_antisymm hsub3 hsub2]; exact hη.op

lemma iod_face {θ : Q2 → M} (hθ : IsFace θ) {f : M → E2} (hc : ContinuousOn f (Dk θ)) (hi : InjOn f (Dk θ)) :
    IsFace (f ∘ θ) := by
  have hm : MapsTo θ (closedBall 0 1) (Dk θ) := mapsTo_image _ _
  refine ⟨hc.comp hθ.cont hm, hi.comp hθ.inj hm, ?_⟩
  have h1 : IsOpen ((fun q => cE.symm (f (θ q))) '' ball 0 1) :=
    iod_C (cE.symm.continuous.comp_continuousOn (hc.comp hθ.cont hm))
      (cE.symm.injective.comp_injOn (hi.comp hθ.inj hm))
  have h2 := cE.toHomeomorph.isOpenMap _ h1
  have : f ∘ θ '' ball 0 1 = cE.toHomeomorph '' ((fun q => cE.symm (f (θ q))) '' ball 0 1) := by
    rw [image_image]; exact image_congr fun q _ => by simp
  rw [this]; exact h2

lemma convex_face {C : Set E2} (hC : Convex ℝ C) (hc : IsCompact C) (hne : (interior C).Nonempty) :
    ∃ η : Q2 → E2, IsFace η ∧ Dk η = C ∧ Bl η = interior C ∧ Sp η = frontier C := by
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  obtain ⟨e, e1, e2, e3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hC hne hc.isBounded
  have key : ∀ S : Set Q2, ∀ T : Set E2, ∀ T' : Set E2, h '' S = T → e '' T' = T → (e.symm ∘ h) '' S = T' := by
    rintro S _ T' rfl h'
    rw [image_comp, ← h', ← image_comp]; simp
  have k1 := key _ _ _ h1 e1
  have k2 := key _ _ _ h2 e2
  have k3 := key _ _ _ h3 e3
  rw [hc.isClosed.closure_eq] at k2
  exact ⟨e.symm ∘ h, ⟨(e.symm.continuous.comp h.continuous).continuousOn, (e.symm.injective.comp h.injective).injOn,
    by rw [k1]; exact isOpen_interior⟩, k2, k1, k3⟩

/-- interior points of a surface -/
def Intr (M : Type*) [TopologicalSpace M] : Set M := {x | ∃ θ : Q2 → M, IsFace θ ∧ x ∈ Bl θ}

lemma isOpen_Intr : IsOpen (Intr M) := by
  have : Intr M = ⋃ θ ∈ {θ : Q2 → M | IsFace θ}, Bl θ := by
    ext x; simp [Intr]
  rw [this]; exact isOpen_biUnion fun θ hθ => hθ.op

lemma Bl_Intr {θ : Q2 → M} (hθ : IsFace θ) : Bl θ ⊆ Intr M := fun x hx => ⟨θ, hθ, hx⟩

lemma Intr_map (g : M ≃ₜ M') (x : M) (hx : x ∈ Intr M) : g x ∈ Intr M' := by
  obtain ⟨θ, hθ, hx⟩ := hx
  refine ⟨g ∘ θ, ⟨g.continuous.comp_continuousOn hθ.cont, g.injective.comp_injOn hθ.inj, ?_⟩, ?_⟩
  · rw [image_comp]; exact g.isOpenMap _ hθ.op
  · rw [Bl, image_comp]; exact mem_image_of_mem g hx

lemma Intr_image (g : M ≃ₜ M') (x : M) : g x ∈ Intr M' ↔ x ∈ Intr M :=
  ⟨fun h => by have := Intr_map g.symm _ h; simpa using this, Intr_map g x⟩

end Rado

end PartH5

section PartW1


namespace WC

def mk2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma mk2_apply0 (x y : ℝ) : mk2 x y 0 = x := rfl
lemma mk2_apply1 (x y : ℝ) : mk2 x y 1 = y := rfl


def openStar {n : ℕ} (K : Moise.EuclideanComplex n) (w : EuclideanSpace ℝ (Fin n)) :
    Set K.polyhedron :=
  {x | ∀ σ ∈ K.simplices, x.1 ∈ σ.carrier → w ∈ σ.vertices}

lemma mem_openStar_self {n : ℕ} (K : Moise.EuclideanComplex n)
    {w : EuclideanSpace ℝ (Fin n)} (hw_vert : w ∈ K.vertices)
    (hw : w ∈ K.polyhedron) :
    (⟨w, hw⟩ : K.polyhedron) ∈ openStar K w := by
  intro σ hσ hwσ
  obtain ⟨σ₀, hσ₀, hwσ₀⟩ := Set.mem_iUnion₂.mp hw_vert
  let v₀ : Moise.Simplex n := ⟨{w}, Finset.singleton_nonempty w, by
    refine (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun v : ({w} : Finset _) => (v : EuclideanSpace ℝ (Fin n)))
      ⟨w, Finset.mem_singleton_self w⟩).mpr ?_
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact False.elim (i.2 (Subtype.ext (Finset.mem_singleton.mp i.1.2)))⟩
  have hv₀_face : v₀.IsFace σ₀ := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    exact hu ▸ hwσ₀
  have hv₀_K : v₀ ∈ K.simplices := K.face_closed hσ₀ hv₀_face
  have hw_v₀ : w ∈ v₀.carrier := subset_convexHull ℝ _ (Finset.mem_singleton_self w)
  obtain ⟨ρ, _, hρv₀, hρσ, _⟩ := K.inter_face hv₀_K hσ ⟨w, hw_v₀, hwσ⟩
  obtain ⟨u, hu⟩ := ρ.nonempty
  have huw : u = w := Finset.mem_singleton.mp (hρv₀ hu)
  exact huw ▸ hρσ hu

lemma isOpen_openStar {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) :
    IsOpen (openStar K w) := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨U_lf, hU_lf_nhds, hU_lf_fin⟩ := K.locallyFinite x.1
  obtain ⟨r_lf, hr_lf_pos, hr_lf_sub⟩ := Metric.mem_nhds_iff.mp hU_lf_nhds
  let F_lf : Set K.simplices := {σ : K.simplices | (σ.1.carrier ∩ U_lf).Nonempty}
  have hF_lf_fin : F_lf.Finite := hU_lf_fin
  let F_miss := {σ ∈ F_lf | w ∉ σ.1.vertices}
  have hF_miss_fin : F_miss.Finite := hF_lf_fin.subset (fun _ h => h.1)
  by_cases hne : F_miss.Nonempty
  · have h_each : ∀ σ ∈ F_miss, ∃ d > 0, Disjoint σ.1.carrier (Metric.ball x.1 d) := by
      intro σ hσ
      have hcl : IsClosed σ.1.carrier :=
        (σ.1.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hnot : x.1 ∉ σ.1.carrier := fun hxσ => hσ.2 (hx σ.1 σ.2 hxσ)
      obtain ⟨d, hd_pos, hd_sub⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x.1 hnot
      exact ⟨d, hd_pos, Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ => hd_sub hy2 hy1⟩
    choose d hd_pos hd_disj using h_each
    classical
    let ds : Finset ℝ := hF_miss_fin.toFinset.image (fun σ => if h : σ ∈ F_miss then d σ h else 1)
    have hds_ne : ds.Nonempty := by
      obtain ⟨σ₀, hσ₀⟩ := hne
      exact ⟨_, Finset.mem_image.mpr ⟨σ₀, hF_miss_fin.mem_toFinset.mpr hσ₀, rfl⟩⟩
    let dmin := ds.min' hds_ne
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
      have hσ' := hF_miss_fin.mem_toFinset.mp hσ
      rw [dif_pos hσ']
      exact hd_pos σ hσ'
    refine ⟨min r_lf dmin, lt_min hr_lf_pos hdmin_pos, ?_⟩
    intro y hy σ hσ hyσ
    rw [Metric.mem_ball, Subtype.dist_eq] at hy
    have hyU : y.1 ∈ U_lf := hr_lf_sub (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
    by_contra hw_not
    have hmem : (⟨σ, hσ⟩ : K.simplices) ∈ F_miss := ⟨⟨y.1, hyσ, hyU⟩, hw_not⟩
    have hd_le : dmin ≤ d ⟨σ, hσ⟩ hmem := by
      apply Finset.min'_le
      refine Finset.mem_image.mpr ⟨⟨σ, hσ⟩, hF_miss_fin.mem_toFinset.mpr hmem, ?_⟩
      rw [dif_pos hmem]
    have hyb : y.1 ∈ Metric.ball x.1 (d ⟨σ, hσ⟩ hmem) :=
      Metric.mem_ball.mpr (hy.trans_le ((min_le_right _ _).trans hd_le))
    exact Set.disjoint_left.mp (hd_disj ⟨σ, hσ⟩ hmem) hyσ hyb
  · refine ⟨r_lf, hr_lf_pos, ?_⟩
    intro y hy σ hσ hyσ
    rw [Metric.mem_ball, Subtype.dist_eq] at hy
    by_contra hw_not
    exact hne ⟨⟨σ, hσ⟩, ⟨⟨y.1, hyσ, hr_lf_sub (Metric.mem_ball.mpr hy)⟩, hw_not⟩⟩

lemma starSimplices_finite {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) :
    {σ ∈ K.simplices | w ∈ σ.vertices}.Finite := by
  obtain ⟨U, hU, hfin⟩ := K.locallyFinite w
  have hwU : w ∈ U := mem_of_mem_nhds hU
  have hsub : {σ ∈ K.simplices | w ∈ σ.vertices} ⊆
      Subtype.val '' {σ : K.simplices | (σ.1.carrier ∩ U).Nonempty} := by
    intro σ ⟨hσ, hwσ⟩
    exact ⟨⟨σ, hσ⟩, ⟨w, subset_convexHull ℝ _ hwσ, hwU⟩, rfl⟩
  exact (hfin.image Subtype.val).subset hsub

/-- Any function on the vertices of a simplex `σ` extends to an affine map on `ℝⁿ`. -/
lemma simplex_affine_extension {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Moise.Simplex n) (g : σ.vertices → E) :
    ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] E, ∀ v : σ.vertices, A v = g v := by
  obtain ⟨v₀, hv₀⟩ := σ.nonempty
  let v₀' : σ.vertices := ⟨v₀, hv₀⟩
  have hli : LinearIndependent ℝ (fun i : {v : σ.vertices // v ≠ v₀'} =>
      (i.1 : EuclideanSpace ℝ (Fin n)) - v₀) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun v : σ.vertices => (v : EuclideanSpace ℝ (Fin n))) v₀').mp σ.affineIndep
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range (fun i : {v : σ.vertices // v ≠ v₀'} =>
      (i.1 : EuclideanSpace ℝ (Fin n)) - v₀))
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  haveI : CompleteSpace S := FiniteDimensional.complete ℝ S
  let fS : S →ₗ[ℝ] E := (Finsupp.linearCombination ℝ (fun i => g i.1 - g v₀')).comp hli.repr
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E := fS.comp S.orthogonalProjection.toLinearMap
  let A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] E :=
    { toFun := fun x => g v₀' + L (x - v₀)
      linear := L
      map_vadd' := fun x y => by
        simp only [vadd_eq_add]
        rw [show y + x - v₀ = y + (x - v₀) by abel, map_add]
        abel }
  refine ⟨A, fun v => ?_⟩
  by_cases hv : v = v₀'
  · subst hv; simp [A, v₀']
  · let i : {v : σ.vertices // v ≠ v₀'} := ⟨v, hv⟩
    have hmem : (v : EuclideanSpace ℝ (Fin n)) - v₀ ∈ S :=
      Submodule.subset_span (Set.mem_range_self i)
    have hproj : S.orthogonalProjection ((v : EuclideanSpace ℝ (Fin n)) - v₀) =
        ⟨(v : EuclideanSpace ℝ (Fin n)) - v₀, hmem⟩ :=
      Submodule.orthogonalProjection_mem_subspace_eq_self ⟨_, hmem⟩
    have hrepr : hli.repr ⟨(v : EuclideanSpace ℝ (Fin n)) - v₀, hmem⟩ = Finsupp.single i 1 :=
      hli.repr_eq_single i ⟨(v : EuclideanSpace ℝ (Fin n)) - v₀, hmem⟩ rfl
    calc A v = g v₀' + fS (S.orthogonalProjection ((v : EuclideanSpace ℝ (Fin n)) - v₀)) := rfl
      _ = g v₀' + fS ⟨(v : EuclideanSpace ℝ (Fin n)) - v₀, hmem⟩ := by rw [hproj]
      _ = g v₀' + (Finsupp.linearCombination ℝ (fun i => g i.1 - g v₀')) (Finsupp.single i 1) := by
          simp only [fS, LinearMap.comp_apply, hrepr]
      _ = g v₀' + (g v - g v₀') := by simp [Finsupp.linearCombination_single, i]
      _ = g v := by abel

lemma openStar_segment_mem {n : ℕ} (K : Moise.EuclideanComplex n)
    {w : EuclideanSpace ℝ (Fin n)} (hw_vert : w ∈ K.vertices)
    {x : K.polyhedron} (hx : x ∈ openStar K w)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ hmem : (1 - t) • w + t • x.1 ∈ K.polyhedron,
      (⟨(1 - t) • w + t • x.1, hmem⟩ : K.polyhedron) ∈ openStar K w := by
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp x.2
  have hwσ : w ∈ σ.vertices := hx σ hσ hxσ
  have hconv := convex_convexHull ℝ (σ.vertices : Set (EuclideanSpace ℝ (Fin n)))
  have hpt_σ : (1 - t) • w + t • x.1 ∈ σ.carrier :=
    hconv (subset_convexHull ℝ _ hwσ) hxσ (sub_nonneg.mpr ht1) ht0 (by ring)
  have hmem : (1 - t) • w + t • x.1 ∈ K.polyhedron :=
    Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨hσ, hpt_σ⟩⟩
  refine ⟨hmem, ?_⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact mem_openStar_self K hw_vert (by simpa using hmem)
  · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simp only [sub_self, zero_smul, one_smul, zero_add]
      exact hx
    · intro τ hτ hpt_τ
      by_contra hwτ
      obtain ⟨ρ, _, hρσ, hρτ, hρcar⟩ := K.inter_face hσ hτ ⟨(1 - t) • w + t • x.1, hpt_σ, hpt_τ⟩
      have hwρ : w ∉ ρ.vertices := fun h => hwτ (hρτ h)
      have hpt_ρ : (1 - t) • w + t • x.1 ∈ ρ.carrier := hρcar ▸ ⟨hpt_σ, hpt_τ⟩
      classical
      obtain ⟨A, hA⟩ := simplex_affine_extension σ
        (fun v => if (v : EuclideanSpace ℝ (Fin n)) = w then (1 : ℝ) else 0)
      have hAw : A w = 1 := by simpa using hA ⟨w, hwσ⟩
      have hA_nonneg : ∀ y ∈ σ.carrier, 0 ≤ A y := by
        intro y hy
        have hy_pre : y ∈ A ⁻¹' Set.Ici 0 :=
          (convexHull_min (fun u hu => by
            simp only [Set.mem_preimage, Set.mem_Ici]
            have := hA ⟨u, hu⟩
            split_ifs at this <;> linarith) ((convex_Ici (0 : ℝ)).affine_preimage A)) hy
        exact hy_pre
      have hA_pos : 0 < A ((1 - t) • w + t • x.1) := by
        have hcomb : (1 - t) • w + t • x.1 = AffineMap.lineMap w x.1 t := by
          simp [AffineMap.lineMap_apply_module]
        rw [hcomb, AffineMap.apply_lineMap, hAw]
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_one]
        nlinarith [hA_nonneg x.1 hxσ]
      have hA_zero : A ((1 - t) • w + t • x.1) = 0 := by
        have hsub : ρ.carrier ⊆ A ⁻¹' {0} :=
          convexHull_min (fun u hu => by
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            have huσ : u ∈ σ.vertices := hρσ hu
            have hune : u ≠ w := fun h => hwρ (h ▸ hu)
            simpa [hune] using hA ⟨u, huσ⟩) ((convex_singleton (0 : ℝ)).affine_preimage A)
        exact hsub hpt_ρ
      linarith

lemma openStar_diff_connected {n : ℕ} (K : Moise.EuclideanComplex n)
    (hK : Moise.IsTriangulatedManifold 2 K)
    {w : EuclideanSpace ℝ (Fin n)} (hw_vert : w ∈ K.vertices)
    (hw : w ∈ K.polyhedron) :
    IsConnected (openStar K w \ {⟨w, hw⟩}) := by
  let w₀ : K.polyhedron := ⟨w, hw⟩
  obtain ⟨W, V, hW_open, hw_W, hV_open, ⟨φ⟩⟩ := hK.2.2 w₀
  let S_open := openStar K w
  have hS_open : IsOpen S_open := isOpen_openStar K w
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hW_open.inter hS_open) w₀ ⟨hw_W, mem_openStar_self K hw_vert hw⟩
  let y₀ := φ ⟨w₀, hw_W⟩
  have hcont_symm : ContinuousAt (fun y : {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩} => (φ.symm y).1) y₀ :=
    (continuous_subtype_val.comp φ.symm.continuous).continuousAt
  obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.continuousAt_iff.mp hcont_symm δ hδ_pos
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp hV_open y₀.1 y₀.2.1
  let r := min r₂ r₃
  have hr_pos : 0 < r := lt_min hr₂_pos hr₃_pos
  let B_half : Set {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩} :=
    {y | y.1 ∈ Metric.ball y₀.1 r}
  let p_ref_val := y₀.1 + mk2 (r / 2) 0
  have hp_ref_mem : p_ref_val ∈ V ∧ ∀ h : 0 < 2, 0 ≤ p_ref_val ⟨0, h⟩ := by
    refine ⟨hr₃_sub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hn : ‖mk2 (r / 2) 0‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [mk2, Real.norm_eq_abs, abs_of_pos hr_pos]; rw [Real.sqrt_sq (by positivity)]
      simpa [p_ref_val, hn] using show r / 2 < r₃ by linarith [min_le_right r₂ r₃]), fun h => ?_⟩
    have h0 : (⟨0, h⟩ : Fin 2) = 0 := rfl
    rw [h0]
    have hy0 := y₀.2.2 h
    have hy0' : 0 ≤ y₀.1 0 := hy0
    simp only [p_ref_val, PiLp.add_apply, mk2_apply0]
    linarith
  let p_ref : {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩} := ⟨p_ref_val, hp_ref_mem⟩
  have hp_ref_B : p_ref ∈ B_half \ {y₀} := by
    refine ⟨?_, ?_⟩
    · rw [Set.mem_setOf_eq, Metric.mem_ball, dist_eq_norm]
      have hn : ‖mk2 (r / 2) 0‖ = r / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [mk2, Real.norm_eq_abs, abs_of_pos hr_pos]; rw [Real.sqrt_sq (by positivity)]
      simpa [p_ref, p_ref_val, hn] using show r / 2 < r by linarith
    · intro heq
      have h0 := congrArg (fun z => z.1 0) heq
      simp [p_ref, p_ref_val, mk2_apply0] at h0
      linarith
  -- Every point y ∈ B_half \ {y₀} is joined to p_ref (or via a 2-segment path avoiding y₀) in B_half \ {y₀}
  have hB_conn : IsConnected (B_half \ {y₀}) := by
    refine IsPathConnected.isConnected ⟨p_ref, hp_ref_B, fun y hy => ?_⟩
    -- If y₁ = y₀ 1 and y 0 = y₀ 0, impossible since y ≠ y₀.
    -- Use segment to p_ref if y₀ ∉ [p_ref, y]; otherwise go via y₀ + mk2 0 (r / 2) (if y₀ 1 < y 1 or ...)
    -- Actually, p_ref has p_ref 0 > y₀ 0 and p_ref 1 = y₀ 1.
    -- Any y ∈ B_half \ {y₀} with y ≠ p_ref: if y 1 ≠ y₀ 1, segment [p_ref, y] avoids y₀!
    -- If y 1 = y₀ 1 and y 0 > y₀ 0, segment [p_ref, y] stays on {z 0 > y₀ 0}, avoiding y₀!
    -- Since y 0 ≥ y₀ 0 ALWAYS (by 0 ≤ y 0 and y₀ 0 ≥ 0? Wait: y₀ 0 might be > 0, so y 0 < y₀ 0 is possible!)
    -- If y 1 = y₀ 1 and y 0 < y₀ 0: go y → (y₀ + mk2 0 (r/2)) → p_ref! Both segments avoid y₀!
    have hseg_B : ∀ a b : {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩},
        a ∈ B_half → b ∈ B_half →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a.1 + t • b.1 ≠ y₀.1) →
        JoinedIn (B_half \ {y₀}) a b := by
      intro a b ha hb havoid
      have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∃ h : (1 - t) • a.1 + t • b.1 ∈ V ∧ ∀ h0 : 0 < 2, 0 ≤ ((1 - t) • a.1 + t • b.1) ⟨0, h0⟩,
          (⟨(1 - t) • a.1 + t • b.1, h⟩ : {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩}) ∈ B_half \ {y₀} := by
        intro t ht
        have hball : (1 - t) • a.1 + t • b.1 ∈ Metric.ball y₀.1 r :=
          (convex_ball y₀.1 r) ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
        have hV' : (1 - t) • a.1 + t • b.1 ∈ V :=
          hr₃_sub (Metric.ball_subset_ball (min_le_right r₂ r₃) hball)
        have h0 : ∀ h0 : 0 < 2, 0 ≤ ((1 - t) • a.1 + t • b.1) ⟨0, h0⟩ := fun h0 => by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith [ht.1, ht.2, a.2.2 h0, b.2.2 h0]
        refine ⟨⟨hV', h0⟩, hball, fun heq => havoid t ht (congrArg Subtype.val heq)⟩
      refine ⟨⟨⟨fun t => ⟨(1 - t.1) • a.1 + t.1 • b.1, (hmem t.1 t.2).1⟩,
        Continuous.subtype_mk (by fun_prop) _⟩, ?_, ?_⟩, fun t => (hmem t.1 t.2).2⟩
      · ext i; simp
      · ext i; simp
    by_cases h1 : y.1 1 ≠ y₀.1 1
    · refine hseg_B p_ref y hp_ref_B.1 hy.1 (fun t ht heq => h1 ?_)
      have h1' := congrArg (· 1) heq
      simp only [p_ref, p_ref_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk2_apply1,
        add_zero] at h1'
      have ht0 : t ≠ 0 := fun h => by
        subst h; simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
        have h0' := congrArg (· 0) heq
        simp [p_ref, p_ref_val, mk2_apply0] at h0'; linarith
      have : t * y.1 1 = t * y₀.1 1 := by linarith
      exact mul_left_cancel₀ ht0 this
    · push_neg at h1
      have hy0_ne : y.1 0 ≠ y₀.1 0 := fun h0 => hy.2 (Subtype.ext (by ext i; fin_cases i <;> assumption))
      rcases lt_or_gt_of_ne hy0_ne with hlt0 | hgt0
      · -- y.1 0 < y₀.1 0: go via q_up = y₀ + mk2 0 (r / 2)
        let q_up_val := y₀.1 + mk2 0 (r / 2)
        have hq_up_mem : q_up_val ∈ V ∧ ∀ h : 0 < 2, 0 ≤ q_up_val ⟨0, h⟩ := by
          refine ⟨hr₃_sub (by
            rw [Metric.mem_ball, dist_eq_norm]
            have hn : ‖mk2 0 (r / 2)‖ = r / 2 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
              simp [mk2, Real.norm_eq_abs, abs_of_pos hr_pos]; rw [Real.sqrt_sq (by positivity)]
            simpa [q_up_val, hn] using show r / 2 < r₃ by linarith [min_le_right r₂ r₃]), fun h => ?_⟩
          have h0 : (⟨0, h⟩ : Fin 2) = 0 := rfl
          rw [h0]
          simpa [q_up_val, mk2_apply0] using y₀.2.2 h
        let q_up : {y ∈ V | ∀ h : 0 < 2, 0 ≤ y ⟨0, h⟩} := ⟨q_up_val, hq_up_mem⟩
        have hq_up_B : q_up ∈ B_half := by
          rw [Set.mem_setOf_eq, Metric.mem_ball, dist_eq_norm]
          have hn : ‖mk2 0 (r / 2)‖ = r / 2 := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
            simp [mk2, Real.norm_eq_abs, abs_of_pos hr_pos]; rw [Real.sqrt_sq (by positivity)]
          simpa [q_up, q_up_val, hn] using show r / 2 < r by linarith
        have j1 : JoinedIn (B_half \ {y₀}) p_ref q_up := hseg_B p_ref q_up hp_ref_B.1 hq_up_B (fun t ht heq => by
          have h0' := congrArg (· 0) heq
          have h1' := congrArg (· 1) heq
          simp only [p_ref, p_ref_val, q_up, q_up_val, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, mk2_apply0, mk2_apply1, add_zero] at h0' h1'
          nlinarith [ht.1, ht.2, hr_pos])
        have j2 : JoinedIn (B_half \ {y₀}) q_up y := hseg_B q_up y hq_up_B hy.1 (fun t ht heq => by
          have h0' := congrArg (· 0) heq
          have h1' := congrArg (· 1) heq
          simp only [q_up, q_up_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            mk2_apply0, mk2_apply1, add_zero, h1] at h0' h1'
          nlinarith [ht.1, ht.2, hr_pos])
        exact j1.trans j2
      · exact hseg_B p_ref y hp_ref_B.1 hy.1 (fun t ht heq => by
          have h0' := congrArg (· 0) heq
          simp only [p_ref, p_ref_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk2_apply0] at h0'
          have h1_pos : 0 ≤ (1 - t) * (r / 2) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
          have h2_pos : 0 ≤ t * (y.1 0 - y₀.1 0) := mul_nonneg ht.1 (sub_pos.mpr hgt0).le
          have hsum_eq : (1 - t) * (r / 2) + t * (y.1 0 - y₀.1 0) = 0 := by linarith
          have h1z : (1 - t) * (r / 2) = 0 := by linarith
          have ht1 : t = 1 := by nlinarith
          subst ht1; linarith)
  -- Now map B_half \ {y₀} into S_open \ {w₀} via φ.symm, and join every x ∈ S_open \ {w₀} to it
  let C₀ : Set K.polyhedron := (fun y => (φ.symm y).1) '' (B_half \ {y₀})
  have hC₀_sub : C₀ ⊆ S_open \ {w₀} := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · have hyr : dist y y₀ < r₂ := (hy.1 : dist y.1 y₀.1 < r).trans_le (min_le_left _ _)
      have hdw : dist (φ.symm y).1 w₀ < δ := by
        simpa [y₀] using hr₂_ball hyr
      exact (hδ_sub (Metric.mem_ball.mpr hdw)).2
    · intro heq
      apply hy.2
      have : φ.symm y = ⟨w₀, hw_W⟩ := Subtype.ext heq
      exact φ.symm.injective (this.trans (by simp [y₀]))
  have hC₀_conn : IsConnected C₀ :=
    hB_conn.image _ (continuous_subtype_val.comp φ.symm.continuous).continuousOn
  let q₀ : K.polyhedron := (φ.symm p_ref).1
  have hq₀_C₀ : q₀ ∈ C₀ := ⟨p_ref, hp_ref_B, rfl⟩
  have h_join_C₀ : ∀ x ∈ S_open \ {w₀}, ∃ Sx : Set K.polyhedron,
      Sx ⊆ S_open \ {w₀} ∧ x ∈ Sx ∧ q₀ ∈ Sx ∧ IsConnected Sx := by
    intro x hx
    -- For small t₀ ∈ (0, 1), γ_x(t₀) ∈ C₀
    have hcont_φ : ContinuousAt (fun z : W => (φ z).1) ⟨w₀, hw_W⟩ :=
      (continuous_subtype_val.comp φ.continuous).continuousAt
    obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.continuousAt_iff.mp hcont_φ r hr_pos
    let M_x := ‖x.1 - w‖ + 1
    have hM_x_pos : 0 < M_x := by positivity
    let t₀ := min (1 / 2) (min δ δ' / M_x)
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos (lt_min hδ_pos hδ'_pos) hM_x_pos)
    have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let γ_x : ℝ → K.polyhedron := fun t =>
      if ht : t ∈ Set.Icc t₀ 1 then
        ⟨(1 - t) • w + t • x.1,
         (openStar_segment_mem K hw_vert hx.1 (ht₀_pos.le.trans ht.1) ht.2).1⟩
      else w₀
    have hγ_cont : ContinuousOn γ_x (Set.Icc t₀ 1) := by
      let γ₀ : Set.Icc t₀ 1 → K.polyhedron := fun t =>
        ⟨(1 - t.1) • w + t.1 • x.1,
         (openStar_segment_mem K hw_vert hx.1 (ht₀_pos.le.trans t.2.1) t.2.2).1⟩
      have h0 : Continuous γ₀ := Continuous.subtype_mk (by fun_prop) _
      rw [continuousOn_iff_continuous_restrict]
      exact h0.congr fun t => by dsimp [γ_x, γ₀]; rw [dif_pos t.2]
    have hγ_sub : γ_x '' Set.Icc t₀ 1 ⊆ S_open \ {w₀} := by
      rintro _ ⟨t, ht, rfl⟩
      simp only [γ_x, dif_pos ht]
      refine ⟨(openStar_segment_mem K hw_vert hx.1 (ht₀_pos.le.trans ht.1) ht.2).2, ?_⟩
      intro heq
      have hsub : t • (x.1 - w) = 0 := by
        have := congrArg Subtype.val heq
        calc t • (x.1 - w) = ((1 - t) • w + t • x.1) - w := by module
          _ = 0 := sub_eq_zero.mpr this
      have ht_ne : t ≠ 0 := (ht₀_pos.trans_le ht.1).ne'
      have hx_eq : x.1 = w := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ht_ne)
      exact hx.2 (Subtype.ext hx_eq)
    have hγ_conn : IsConnected (γ_x '' Set.Icc t₀ 1) :=
      (isConnected_Icc ht₀_lt1.le).image γ_x hγ_cont
    have hx_γ : x ∈ γ_x '' Set.Icc t₀ 1 :=
      ⟨1, ⟨ht₀_lt1.le, le_rfl⟩, Subtype.ext (by simp [γ_x, dif_pos (⟨ht₀_lt1.le, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc t₀ 1)])⟩
    have ht₀_C₀ : γ_x t₀ ∈ C₀ := by
      let z₀ := γ_x t₀
      have hz₀_eq : z₀.1 = (1 - t₀) • w + t₀ • x.1 := by
        simp [z₀, γ_x, dif_pos (⟨le_rfl, ht₀_lt1.le⟩ : t₀ ∈ Set.Icc t₀ 1)]
      have hdz : dist z₀ w₀ < min δ δ' := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsub : z₀.1 - w = t₀ • (x.1 - w) := by rw [hz₀_eq]; module
        rw [show w₀.1 = w from rfl, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos]
        have ht₀_le : t₀ ≤ min δ δ' / M_x := min_le_right _ _
        calc t₀ * ‖x.1 - w‖ ≤ (min δ δ' / M_x) * ‖x.1 - w‖ := by gcongr
          _ < (min δ δ' / M_x) * M_x := by gcongr; dsimp [M_x]; linarith
          _ = min δ δ' := div_mul_cancel₀ _ hM_x_pos.ne'
      have hz₀_W : z₀ ∈ W := (hδ_sub (Metric.mem_ball.mpr (hdz.trans_le (min_le_left _ _)))).1
      have hφ_B : φ ⟨z₀, hz₀_W⟩ ∈ B_half \ {y₀} := by
        refine ⟨?_, ?_⟩
        · have hdz' : dist (⟨z₀, hz₀_W⟩ : W) ⟨w₀, hw_W⟩ < δ' := hdz.trans_le (min_le_right _ _)
          simpa [y₀, B_half] using hδ'_ball hdz'
        · intro heq
          have hz_eq : z₀ = w₀ := congrArg (fun u => u.1) (φ.injective heq)
          exact (hγ_sub ⟨t₀, ⟨le_rfl, ht₀_lt1.le⟩, rfl⟩).2 hz_eq
      exact ⟨φ ⟨z₀, hz₀_W⟩, hφ_B, by simp [z₀]⟩
    refine ⟨C₀ ∪ γ_x '' Set.Icc t₀ 1, Set.union_subset hC₀_sub hγ_sub, Or.inr hx_γ, Or.inl hq₀_C₀, ?_⟩
    exact ⟨⟨q₀, Or.inl hq₀_C₀⟩, hC₀_conn.isPreconnected.union'
      ⟨γ_x t₀, ht₀_C₀, ⟨t₀, ⟨le_rfl, ht₀_lt1.le⟩, rfl⟩⟩ hγ_conn.isPreconnected⟩
  choose Sx hSx_sub hx_Sx hq₀_Sx hSx_conn using h_join_C₀
  refine ⟨⟨q₀, hC₀_sub hq₀_C₀⟩, ?_⟩
  have h_eq : S_open \ {w₀} = ⋃ x : ↥(S_open \ {w₀}), Sx x.1 x.2 := by
    ext z; constructor
    · intro hz; exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hx_Sx z hz⟩
    · intro hz; obtain ⟨⟨x, hx⟩, hzx⟩ := Set.mem_iUnion.mp hz; exact hSx_sub x hx hzx
  rw [h_eq]
  exact isPreconnected_iUnion
    ⟨q₀, Set.mem_iInter.mpr fun x => hq₀_Sx x.1 x.2⟩
    (fun x => (hSx_conn x.1 x.2).isPreconnected)

/-- A finite nonempty connected simple graph whose vertices all have degree 1 or 2
is either a single cycle (`k ≥ 3`) or a single path (`k ≥ 2`). -/
lemma connected_deg12_cycle_or_path {α : Type*} [DecidableEq α]
    (V : Finset α) (hV_ne : V.Nonempty) (E : α → α → Prop) [DecidableRel E]
    (hE_symm : ∀ u v, E u v → E v u) (hE_irrefl : ∀ u, ¬ E u u)
    (hE_V : ∀ u v, E u v → u ∈ V ∧ v ∈ V)
    (hdeg : ∀ u ∈ V, 1 ≤ (V.filter (E u)).card ∧ (V.filter (E u)).card ≤ 2)
    (hconn : ∀ A : Finset α, A.Nonempty → A ⊂ V → ∃ u ∈ A, ∃ v ∈ V \ A, E u v) :
    ∃ (L : List α) (isCycle : Bool),
      L.Nodup ∧ (∀ u ∈ L, u ∈ V) ∧ (∀ u ∈ V, u ∈ L) ∧ ∃ hlen : 2 ≤ L.length,
      L.IsChain E ∧
      (if isCycle then 3 ≤ L.length ∧ E (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen))
       else L.length = 2 ∨ ¬ E (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen))) := by
  -- Every valid simple path L has length ≤ V.card
  let IsSimplePath (L : List α) : Prop :=
    L.Nodup ∧ (∀ u ∈ L, u ∈ V) ∧ L.IsChain E ∧ L ≠ []
  have hlen_le : ∀ L, IsSimplePath L → L.length ≤ V.card := by
    intro L ⟨hnod, hsub, _, _⟩
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnod).symm
      _ ≤ V.card := Finset.card_le_card (fun u hu => hsub u (List.mem_toFinset.mp hu))
  -- Take a simple path of maximum length
  have hex_path : ∃ L, IsSimplePath L := by
    obtain ⟨u₀, hu₀⟩ := hV_ne
    exact ⟨[u₀], List.nodup_singleton u₀, fun u hu => by simp_all, List.isChain_singleton u₀, by simp⟩
  classical
  let lens : Finset ℕ := (Finset.range (V.card + 1)).filter (fun k => ∃ L, IsSimplePath L ∧ L.length = k)
  have hlens_ne : lens.Nonempty := by
    obtain ⟨L, hL⟩ := hex_path
    exact ⟨L.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hL)), L, hL, rfl⟩⟩
  let k := lens.max' hlens_ne
  obtain ⟨L, hL, hLk⟩ := (Finset.mem_filter.mp (lens.max'_mem hlens_ne)).2
  have hmax : ∀ L', IsSimplePath L' → L'.length ≤ L.length := by
    intro L' hL'
    rw [hLk]
    exact Finset.le_max' lens L'.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L' hL')), L', hL', rfl⟩)
  -- Any neighbor of L.head or L.getLast must already be in L
  have hhead_nbrs : ∀ v ∈ V, E (L.head hL.2.2.2) v → v ∈ L := by
    intro v hv huv
    by_contra hv_not
    have hL' : IsSimplePath (v :: L) :=
      ⟨List.nodup_cons.mpr ⟨hv_not, hL.1⟩,
       fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hv; exact hL.2.1 x hx',
       by
         cases L with
         | nil => exact absurd rfl hL.2.2.2
         | cons a t => exact List.isChain_cons_cons.mpr ⟨hE_symm _ _ huv, hL.2.2.1⟩,
       by simp⟩
    have := hmax (v :: L) hL'
    simp at this
  have hlast_nbrs : ∀ v ∈ V, E (L.getLast hL.2.2.2) v → v ∈ L := by
    intro v hv huv
    by_contra hv_not
    have hchain' : (L ++ [v]).IsChain E := by
      rw [List.isChain_append]
      refine ⟨hL.2.2.1, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hL.2.2.2, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hx; subst hy; exact huv
    have hL' : IsSimplePath (L ++ [v]) :=
      ⟨List.nodup_append.mpr ⟨hL.1, List.nodup_singleton v, fun x hx y hy => by
         rw [List.mem_singleton] at hy; subst hy; exact fun heq => hv_not (heq ▸ hx)⟩,
       fun x hx => by rcases List.mem_append.mp hx with hx' | hx'; exact hL.2.1 x hx'; rw [List.mem_singleton] at hx'; exact hx' ▸ hv,
       hchain',
       by simp⟩
    have := hmax (L ++ [v]) hL'
    simp at this
  have hlen2 : 2 ≤ L.length := by
    have hhd : L.head hL.2.2.2 ∈ V := hL.2.1 _ (List.head_mem hL.2.2.2)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hdeg _ hhd).1)
    rw [Finset.mem_filter] at hv
    have hvL : v ∈ L := hhead_nbrs v hv.1 hv.2
    have hne : v ≠ L.head hL.2.2.2 := fun h => hE_irrefl v (h ▸ hv.2)
    cases L with
    | nil => exact absurd rfl hL.2.2.2
    | cons a t =>
      cases t with
      | nil => simp only [List.head_cons, List.mem_singleton] at hvL hne; exact absurd hvL hne
      | cons b t' => simp
  -- Every vertex in L has all its V-neighbors inside L
  have hall_nbrs : ∀ u ∈ L, ∀ v ∈ V, E u v → v ∈ L := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    by_cases hi0 : i = 0
    · subst hi0
      exact hhead_nbrs v hv (by simpa [List.head_eq_getElem_zero] using huv)
    · by_cases hilast : i + 1 = L.length
      · have heq : L[i] = L.getLast hL.2.2.2 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hlast_nbrs v hv (heq ▸ huv)
      · -- Interior vertex L[i] has 0 < i and i + 1 < L.length, so L[i-1] and L[i+1] are 2 distinct neighbors
        have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        have hi_lt : i + 1 < L.length := by omega
        have hch := List.isChain_iff_getElem.mp hL.2.2.1
        have hadj1 : E L[i] L[i - 1] := hE_symm _ _
          (by simpa [show i - 1 + 1 = i by omega] using hch (i - 1) (by omega))
        have hadj2 : E L[i] L[i + 1] := hch i hi_lt
        have hmem1 : L[i - 1] ∈ V.filter (E L[i]) :=
          Finset.mem_filter.mpr ⟨hL.2.1 _ (List.getElem_mem _), hadj1⟩
        have hmem2 : L[i + 1] ∈ V.filter (E L[i]) :=
          Finset.mem_filter.mpr ⟨hL.2.1 _ (List.getElem_mem _), hadj2⟩
        have hne12 : L[i - 1] ≠ L[i + 1] := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hL.1) (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, hi_lt⟩) h
          simp only [Fin.ext_iff] at this; omega
        have hcard2 : ({L[i - 1], L[i + 1]} : Finset α).card = 2 := Finset.card_pair hne12
        have hsub2 : ({L[i - 1], L[i + 1]} : Finset α) ⊆ V.filter (E L[i]) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'; exact hmem1; rw [Finset.mem_singleton] at hz'; exact hz' ▸ hmem2
        have hdeg_le := (hdeg L[i] (hL.2.1 _ (List.getElem_mem _))).2
        have heq_set : V.filter (E L[i]) = {L[i - 1], L[i + 1]} :=
          (Finset.eq_of_subset_of_card_le hsub2 (hcard2 ▸ hdeg_le)).symm
        have hv_mem : v ∈ V.filter (E L[i]) := Finset.mem_filter.mpr ⟨hv, huv⟩
        rw [heq_set] at hv_mem
        rcases Finset.mem_insert.mp hv_mem with rfl | hv'
        · exact List.getElem_mem _
        · rw [Finset.mem_singleton] at hv'; exact hv' ▸ List.getElem_mem _
  -- By connectedness, every u ∈ V is in L
  have hall_in_L : ∀ u ∈ V, u ∈ L := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨u_out, hu_outV, hu_outL⟩ := hnot
    have hA_ne : L.toFinset.Nonempty := by
      cases L with
      | nil => exact absurd rfl hL.2.2.2
      | cons a t => exact ⟨a, List.mem_toFinset.mpr (by simp)⟩
    have hA_ssub : L.toFinset ⊂ V := by
      rw [Finset.ssubset_iff_of_subset (fun x hx => hL.2.1 x (List.mem_toFinset.mp hx))]
      exact ⟨u_out, hu_outV, fun h => hu_outL (List.mem_toFinset.mp h)⟩
    obtain ⟨u, huA, v, hvVA, huv⟩ := hconn L.toFinset hA_ne hA_ssub
    rw [Finset.mem_sdiff] at hvVA
    exact hvVA.2 (List.mem_toFinset.mpr (hall_nbrs u (List.mem_toFinset.mp huA) v hvVA.1 huv))
  refine ⟨L, decide (3 ≤ L.length ∧ E (L.getLast hL.2.2.2) (L.head hL.2.2.2)),
    hL.1, hL.2.1, hall_in_L, hlen2, hL.2.2.1, ?_⟩
  by_cases hcyc : 3 ≤ L.length ∧ E (L.getLast hL.2.2.2) (L.head hL.2.2.2)
  · simp [hcyc]
  · simp only [hcyc, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases eq_or_lt_of_le hlen2 with h2 | h3
    · exact Or.inl h2.symm
    · exact Or.inr (fun he => hcyc ⟨h3, he⟩)

/-- Determinant of two vectors in `ℝ²`. -/
def det2 (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a 0 * b 1 - a 1 * b 0

lemma det2_mk2 (x₁ y₁ x₂ y₂ : ℝ) :
    det2 (mk2 x₁ y₁) (mk2 x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  simp [det2, mk2_apply0, mk2_apply1]

lemma det2_pos_of_angles {θ₁ θ₂ : ℝ} (h0 : 0 < θ₂ - θ₁) (hpi : θ₂ - θ₁ < Real.pi) :
    0 < det2 (mk2 (Real.cos θ₁) (Real.sin θ₁)) (mk2 (Real.cos θ₂) (Real.sin θ₂)) := by
  rw [det2_mk2, show Real.cos θ₁ * Real.sin θ₂ - Real.sin θ₁ * Real.cos θ₂ = Real.sin (θ₂ - θ₁) by
    rw [Real.sin_sub]; ring]
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

lemma affineIndependent_0_mk2 {a b : EuclideanSpace ℝ (Fin 2)} (hdet : det2 a b ≠ 0) :
    AffineIndependent ℝ (fun v : ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) =>
      (v : EuclideanSpace ℝ (Fin 2))) := by
  have ha0 : a ≠ 0 := fun h => hdet (by simp [det2, h])
  have hb0 : b ≠ 0 := fun h => hdet (by simp [det2, h])
  have hab : a ≠ b := fun h => hdet (by simp [det2, h]; ring)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, Finset.mem_insert_self _ _⟩]
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  have ha_mem : a ∈ ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) := by simp
  have hb_mem : b ∈ ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) := by simp
  let ia : {v : ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) //
      v ≠ ⟨0, Finset.mem_insert_self _ _⟩} :=
    ⟨⟨a, ha_mem⟩, by simp [Subtype.ext_iff, ha0]⟩
  let ib : {v : ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) //
      v ≠ ⟨0, Finset.mem_insert_self _ _⟩} :=
    ⟨⟨b, hb_mem⟩, by simp [Subtype.ext_iff, hb0]⟩
  have huniv : (Finset.univ : Finset {v : ({(0 : EuclideanSpace ℝ (Fin 2)), a, b} : Finset _) //
      v ≠ ⟨0, Finset.mem_insert_self _ _⟩}) = {ia, ib} := by
    ext ⟨⟨v, hv⟩, hne⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl hne
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · left; rfl
      · right; exact Finset.mem_singleton.mp hv''
  have hiab : ia ≠ ib := by simp [ia, ib, Subtype.ext_iff, hab]
  have hsum2 : g ia • a + g ib • b = 0 := by
    have hsum' : ∑ j ∈ ({ia, ib} : Finset _), g j • ((j.1 : EuclideanSpace ℝ (Fin 2)) - 0) = 0 := by
      simpa [← huniv] using hsum
    rw [Finset.sum_pair hiab] at hsum'
    simpa [ia, ib] using hsum'
  have h0 := congrArg (· 0) hsum2
  have h1 := congrArg (· 1) hsum2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  have hga : g ia = 0 := by
    have : g ia * det2 a b = 0 := by
      dsimp [det2]; linear_combination b 1 * h0 - b 0 * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hgb : g ib = 0 := by
    have : g ib * det2 a b = 0 := by
      dsimp [det2]; linear_combination -a 1 * h0 + a 0 * h1
    exact (mul_eq_zero.mp this).resolve_right hdet
  have hi_mem : i ∈ ({ia, ib} : Finset _) := by rw [← huniv]; exact Finset.mem_univ i
  rcases Finset.mem_insert.mp hi_mem with rfl | hi'
  · exact hga
  · rw [Finset.mem_singleton.mp hi']; exact hgb

lemma unit_of_mem_sector {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (hpi : β - α < Real.pi) (hβ : β ≤ 2 * Real.pi)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ2 : φ < 2 * Real.pi)
    (heq : mk2 (Real.cos φ) (Real.sin φ) =
      a • mk2 (Real.cos α) (Real.sin α) + b • mk2 (Real.cos β) (Real.sin β)) :
    (α ≤ φ ∧ φ ≤ β) ∨ (φ = 0 ∧ β = 2 * Real.pi) := by
  have h1 : 0 ≤ Real.sin (φ - α) := by
    have hdet : det2 (mk2 (Real.cos α) (Real.sin α)) (mk2 (Real.cos φ) (Real.sin φ)) =
        Real.sin (φ - α) := by
      rw [det2_mk2, Real.sin_sub]; ring
    rw [← hdet, heq]
    have hdet2 : det2 (mk2 (Real.cos α) (Real.sin α))
        (a • mk2 (Real.cos α) (Real.sin α) + b • mk2 (Real.cos β) (Real.sin β)) =
        b * det2 (mk2 (Real.cos α) (Real.sin α)) (mk2 (Real.cos β) (Real.sin β)) := by
      simp [det2]; ring
    rw [hdet2]
    exact mul_nonneg hb (det2_pos_of_angles (sub_pos.mpr hαβ) hpi).le
  have h2 : 0 ≤ Real.sin (β - φ) := by
    have hdet : det2 (mk2 (Real.cos φ) (Real.sin φ)) (mk2 (Real.cos β) (Real.sin β)) =
        Real.sin (β - φ) := by
      rw [det2_mk2, Real.sin_sub]; ring
    rw [← hdet, heq]
    have hdet2 : det2 (a • mk2 (Real.cos α) (Real.sin α) + b • mk2 (Real.cos β) (Real.sin β))
        (mk2 (Real.cos β) (Real.sin β)) =
        a * det2 (mk2 (Real.cos α) (Real.sin α)) (mk2 (Real.cos β) (Real.sin β)) := by
      simp [det2]; ring
    rw [hdet2]
    exact mul_nonneg ha (det2_pos_of_angles (sub_pos.mpr hαβ) hpi).le
  -- Note φ - α ∈ (-2π, 2π) and β - φ ∈ (-2π, 2π).
  -- If φ < α: φ - α ∈ (-2π, 0); sin(φ - α) ≥ 0 → φ - α ≤ -π → α - φ ≥ π → β - φ > π.
  -- If β < φ: β - φ ∈ (-2π, 0); sin(β - φ) ≥ 0 → β - φ ≤ -π → φ - β ≥ π → φ - α > π.
  -- Wait: if φ < α and β - φ > π, since β ≤ 2π and φ ≥ 0, β - φ ≤ 2π; sin(β - φ) ≥ 0 with β - φ > π forces β - φ = 2π, so β = 2π and φ = 0!
  -- If β < φ: φ - α ∈ (β - α, 2π); sin(φ - α) ≥ 0 with φ - α > β - α: if φ - α > π, sin(φ - α) < 0 (since φ - α < 2π), contradiction!
  by_cases hle1 : α ≤ φ
  · by_cases hle2 : φ ≤ β
    · exact Or.inl ⟨hle1, hle2⟩
    · exfalso
      have hgt : β < φ := lt_of_not_ge hle2
      have hbf_neg : β - φ < 0 := sub_neg.mpr hgt
      have hbf_gt : -2 * Real.pi < β - φ := by linarith
      have hbf_le : β - φ ≤ -Real.pi := by
        by_contra hlt
        have hlt' : -Real.pi < β - φ := lt_of_not_ge hlt
        have hneg : Real.sin (β - φ) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(β - φ)) (by linarith)
          rw [Real.sin_neg] at this; linarith
        linarith
      have hfa_gt : Real.pi < φ - α := by linarith
      have hfa_lt : φ - α < 2 * Real.pi := by linarith
      have hneg2 : Real.sin (φ - α) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi - (φ - α)) (by linarith)
        have hsin : Real.sin (2 * Real.pi - (φ - α)) = -Real.sin (φ - α) := by
          rw [Real.sin_two_pi_sub]
        linarith
      linarith
  · have hlt : φ < α := lt_of_not_ge hle1
    have hfa_neg : φ - α < 0 := sub_neg.mpr hlt
    have hfa_gt : -2 * Real.pi < φ - α := by linarith
    have hfa_le : φ - α ≤ -Real.pi := by
      by_contra hgt
      have hgt' : -Real.pi < φ - α := lt_of_not_ge hgt
      have hneg : Real.sin (φ - α) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -(φ - α)) (by linarith)
        rw [Real.sin_neg] at this; linarith
      linarith
    have hbf_gt : Real.pi < β - φ := by linarith
    have hbf_le : β - φ ≤ 2 * Real.pi := by linarith
    rcases eq_or_lt_of_le hbf_le with h2pi | hlt2pi
    · right; constructor <;> linarith
    · exfalso
      have hneg2 : Real.sin (β - φ) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi - (β - φ)) (by linarith)
        have hsin : Real.sin (2 * Real.pi - (β - φ)) = -Real.sin (β - φ) := by
          rw [Real.sin_two_pi_sub]
        linarith
      linarith

noncomputable def fanAngle (k : ℕ) (isCycle : Bool) (j : ℕ) : ℝ :=
  if isCycle then 2 * Real.pi * j / k
  else if 3 ≤ k then Real.pi * j / (k - 1)
  else (Real.pi / 2) * j

noncomputable def fanPt (k : ℕ) (isCycle : Bool) (j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mk2 (Real.cos (fanAngle k isCycle j)) (Real.sin (fanAngle k isCycle j))

def fanNumTris (k : ℕ) (isCycle : Bool) : ℕ :=
  if isCycle then k else k - 1

lemma fanAngle_nonneg (k : ℕ) (isCycle : Bool) (j : ℕ) : 0 ≤ fanAngle k isCycle j := by
  dsimp [fanAngle]
  split_ifs with h1 h2
  · positivity
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k)))
  · positivity

lemma fanAngle_lt_succ {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) (j : ℕ) :
    fanAngle k isCycle j < fanAngle k isCycle (j + 1) := by
  dsimp [fanAngle]
  split_ifs with h1 h2
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    push_cast; gcongr; linarith
  · have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    push_cast; gcongr; linarith
  · push_cast; linarith [Real.pi_pos]

lemma fanAngle_succ_sub_lt_pi {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) (j : ℕ) :
    fanAngle k isCycle (j + 1) - fanAngle k isCycle j < Real.pi := by
  dsimp [fanAngle]
  split_ifs with h1 h2
  · have hk3 : 3 ≤ k := hcyc h1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hpi : 2 * Real.pi / k < Real.pi := by
      rw [div_lt_iff₀ hk0]
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      nlinarith [Real.pi_pos]
    convert hpi using 1; push_cast; ring
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h2
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hpi : Real.pi / ((k : ℝ) - 1) < Real.pi := by
      rw [div_lt_iff₀ hk1]; nlinarith [Real.pi_pos]
    convert hpi using 1; push_cast; ring
  · push_cast; linarith [Real.pi_pos]

lemma fanAngle_le_two_pi {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    {j : ℕ} (hj : j ≤ fanNumTris k isCycle) :
    fanAngle k isCycle j ≤ 2 * Real.pi := by
  dsimp [fanAngle]
  dsimp [fanNumTris] at hj
  by_cases h1 : isCycle = true
  · rw [if_pos h1] at hj ⊢
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [div_le_iff₀ hk0]; nlinarith [Real.pi_pos]
  · rw [if_neg h1] at hj ⊢
    by_cases h2 : 3 ≤ k
    · rw [if_pos h2]
      have hj' : (j : ℝ) ≤ (k : ℝ) - 1 := by
        have : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hj
        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h2
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      rw [div_le_iff₀ hk1]; nlinarith [Real.pi_pos]
    · rw [if_neg h2]
      have hk2 : k = 2 := by omega
      subst hk2
      have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
      nlinarith [Real.pi_pos]

lemma unit_circle_angle (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ u = mk2 (Real.cos φ) (Real.sin φ) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hle1 : -1 ≤ u 0 ∧ u 0 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u 1)]
  have hsin_eq : Real.sin (Real.arccos (u 0)) = |u 1| := by
    rw [Real.sin_arccos]
    have : 1 - u 0 ^ 2 = (u 1) ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases h1 : 0 ≤ u 1
  · refine ⟨Real.arccos (u 0), Real.arccos_nonneg _,
      (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos]), ?_⟩
    ext i; fin_cases i
    · simp [mk2_apply0, Real.cos_arccos hle1.1 hle1.2]
    · simp [mk2_apply1, hsin_eq, abs_of_nonneg h1]
  · have h1lt : u 1 < 0 := lt_of_not_ge h1
    have harc_pos : 0 < Real.arccos (u 0) := by
      refine lt_of_le_of_ne (Real.arccos_nonneg _) (fun h => ?_)
      have h0 : u 0 = 1 := by
        have := congrArg Real.cos h.symm
        rwa [Real.cos_zero, Real.cos_arccos hle1.1 hle1.2] at this
      rw [h0, one_pow] at hsq
      nlinarith
    refine ⟨2 * Real.pi - Real.arccos (u 0), by linarith [Real.arccos_le_pi (u 0)],
      by linarith, ?_⟩
    ext i; fin_cases i
    · simp [mk2_apply0, Real.cos_two_pi_sub, Real.cos_arccos hle1.1 hle1.2]
    · simp [mk2_apply1, Real.sin_two_pi_sub, hsin_eq, abs_of_neg h1lt]

noncomputable def fanTri {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) (j : ℕ) : Moise.Simplex 2 where
  vertices := {0, fanPt k isCycle j, fanPt k isCycle (j + 1)}
  nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  affineIndep := affineIndependent_0_mk2 (det2_pos_of_angles
    (sub_pos.mpr (fanAngle_lt_succ hk isCycle j))
    (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)).ne'

lemma simplex_ext_inj {n : ℕ} {σ₁ σ₂ : Moise.Simplex n}
    (h : σ₁.vertices = σ₂.vertices) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp_all

lemma fanFace_decomp {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k)
    (r : ℕ) (σ : Moise.Simplex 2) (hσ : σ.IsFace (fanTri hk isCycle hcyc r))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ σ.carrier) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      y = a • fanPt k isCycle r + b • fanPt k isCycle (r + 1) ∧
      (0 < a → fanPt k isCycle r ∈ σ.vertices) ∧
      (0 < b → fanPt k isCycle (r + 1) ∈ σ.vertices) ∧
      (a + b < 1 → (0 : EuclideanSpace ℝ (Fin 2)) ∈ σ.vertices) := by
  classical
  have hyT : y ∈ (fanTri hk isCycle hcyc r).carrier :=
    convexHull_mono (Finset.coe_subset.mpr hσ) hy
  let p0 := (0 : EuclideanSpace ℝ (Fin 2))
  let p1 := fanPt k isCycle r
  let p2 := fanPt k isCycle (r + 1)
  have hdet : det2 p1 p2 ≠ 0 := (det2_pos_of_angles
    (sub_pos.mpr (fanAngle_lt_succ hk isCycle r))
    (fanAngle_succ_sub_lt_pi hk isCycle hcyc r)).ne'
  have hdet' : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := hdet
  let a := det2 y p2 / det2 p1 p2
  let b := det2 p1 y / det2 p1 p2
  have hy_eq : y = a • p1 + b • p2 := by
    ext idx
    fin_cases idx
    · change y 0 = (a • p1 + b • p2) 0
      simp only [a, b, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff hdet']
      ring
    · change y 1 = (a • p1 + b • p2) 1
      simp only [a, b, det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        div_mul_eq_mul_div, ← add_div]
      rw [eq_div_iff hdet']
      ring
  have h_aff_eval : ∀ (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (a' b' : ℝ),
      L (a' • p1 + b' • p2) = (1 - a' - b') * L p0 + a' * L p1 + b' * L p2 := by
    intro L a' b'
    rw [show a' • p1 + b' • p2 = (a' • p1 + b' • p2) +ᵥ p0 by simp [p0], L.map_vadd]
    simp only [vadd_eq_add, p0, map_add, map_smul, smul_eq_mul]
    have hv1 := L.map_vadd p0 p1
    have hv2 := L.map_vadd p0 p2
    simp only [vadd_eq_add, p0, add_zero] at hv1 hv2
    rw [hv1, hv2]; ring
  have hp1_ne0 : p1 ≠ p0 := fun h => hdet (by simp [h, p0, det2])
  have hp2_ne0 : p2 ≠ p0 := fun h => hdet (by simp [h, p0, det2])
  have hp12_ne : p1 ≠ p2 := fun h => hdet (by simp [h, det2]; ring)
  have hp0_mem : p0 ∈ (fanTri hk isCycle hcyc r).vertices := by simp [fanTri, p0]
  have hp1_mem : p1 ∈ (fanTri hk isCycle hcyc r).vertices := by simp [fanTri, p1]
  have hp2_mem : p2 ∈ (fanTri hk isCycle hcyc r).vertices := by simp [fanTri, p2]
  have h_nonneg : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 := by
    obtain ⟨L1, hL1⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
      (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p1 then (1 : ℝ) else 0)
    obtain ⟨L2, hL2⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
      (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p2 then (1 : ℝ) else 0)
    obtain ⟨L0, hL0⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
      (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p0 then (1 : ℝ) else 0)
    have hL1_y : L1 y = a := by
      have h01 : L1 p0 = 0 := by simpa [hp1_ne0.symm] using hL1 ⟨p0, hp0_mem⟩
      have h11 : L1 p1 = 1 := by simpa using hL1 ⟨p1, hp1_mem⟩
      have h21 : L1 p2 = 0 := by simpa [hp12_ne.symm] using hL1 ⟨p2, hp2_mem⟩
      rw [hy_eq, h_aff_eval L1 a b, h01, h11, h21]; ring
    have hL2_y : L2 y = b := by
      have h02 : L2 p0 = 0 := by simpa [hp2_ne0.symm] using hL2 ⟨p0, hp0_mem⟩
      have h12 : L2 p1 = 0 := by simpa [hp12_ne] using hL2 ⟨p1, hp1_mem⟩
      have h22 : L2 p2 = 1 := by simpa using hL2 ⟨p2, hp2_mem⟩
      rw [hy_eq, h_aff_eval L2 a b, h02, h12, h22]; ring
    have hL0_y : L0 y = 1 - a - b := by
      have h00 : L0 p0 = 1 := by simpa using hL0 ⟨p0, hp0_mem⟩
      have h10 : L0 p1 = 0 := by simpa [hp1_ne0] using hL0 ⟨p1, hp1_mem⟩
      have h20 : L0 p2 = 0 := by simpa [hp2_ne0] using hL0 ⟨p2, hp2_mem⟩
      rw [hy_eq, h_aff_eval L0 a b, h00, h10, h20]; ring
    have h_ge0 : ∀ (L : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ),
        (∀ v ∈ (fanTri hk isCycle hcyc r).vertices, 0 ≤ L v) → 0 ≤ L y := fun L hL =>
      (convexHull_min (fun v hv => hL v hv) ((convex_Ici (0 : ℝ)).affine_preimage L)) hyT
    refine ⟨hL1_y ▸ h_ge0 L1 (fun v hv => by have := hL1 ⟨v, hv⟩; split_ifs at this <;> linarith),
            hL2_y ▸ h_ge0 L2 (fun v hv => by have := hL2 ⟨v, hv⟩; split_ifs at this <;> linarith),
            by linarith [hL0_y ▸ h_ge0 L0 (fun v hv => by have := hL0 ⟨v, hv⟩; split_ifs at this <;> linarith)]⟩
  have h_mem : (0 < a → p1 ∈ σ.vertices) ∧ (0 < b → p2 ∈ σ.vertices) ∧ (a + b < 1 → p0 ∈ σ.vertices) := by
    refine ⟨fun ha => ?_, fun hb => ?_, fun hab => ?_⟩
    · by_contra hnot
      obtain ⟨L1, hL1⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
        (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p1 then (1 : ℝ) else 0)
      have hL1_zero : L1 y = 0 := (convexHull_min (fun v hv => by
        have hne : v ≠ p1 := fun h => hnot (h ▸ hv)
        simpa [hne] using hL1 ⟨v, hσ hv⟩) ((convex_singleton (0 : ℝ)).affine_preimage L1)) hy
      have hL1_a : L1 y = a := by
        have h01 : L1 p0 = 0 := by simpa [hp1_ne0.symm] using hL1 ⟨p0, hp0_mem⟩
        have h11 : L1 p1 = 1 := by simpa using hL1 ⟨p1, hp1_mem⟩
        have h21 : L1 p2 = 0 := by simpa [hp12_ne.symm] using hL1 ⟨p2, hp2_mem⟩
        rw [hy_eq, h_aff_eval L1 a b, h01, h11, h21]; ring
      linarith
    · by_contra hnot
      obtain ⟨L2, hL2⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
        (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p2 then (1 : ℝ) else 0)
      have hL2_zero : L2 y = 0 := (convexHull_min (fun v hv => by
        have hne : v ≠ p2 := fun h => hnot (h ▸ hv)
        simpa [hne] using hL2 ⟨v, hσ hv⟩) ((convex_singleton (0 : ℝ)).affine_preimage L2)) hy
      have hL2_b : L2 y = b := by
        have h02 : L2 p0 = 0 := by simpa [hp2_ne0.symm] using hL2 ⟨p0, hp0_mem⟩
        have h12 : L2 p1 = 0 := by simpa [hp12_ne] using hL2 ⟨p1, hp1_mem⟩
        have h22 : L2 p2 = 1 := by simpa using hL2 ⟨p2, hp2_mem⟩
        rw [hy_eq, h_aff_eval L2 a b, h02, h12, h22]; ring
      linarith
    · by_contra hnot
      obtain ⟨L0, hL0⟩ := simplex_affine_extension (fanTri hk isCycle hcyc r)
        (fun v => if (v : EuclideanSpace ℝ (Fin 2)) = p0 then (1 : ℝ) else 0)
      have hL0_zero : L0 y = 0 := (convexHull_min (fun v hv => by
        have hne : v ≠ p0 := fun h => hnot (h ▸ hv)
        simpa [hne] using hL0 ⟨v, hσ hv⟩) ((convex_singleton (0 : ℝ)).affine_preimage L0)) hy
      have hL0_ab : L0 y = 1 - a - b := by
        have h00 : L0 p0 = 1 := by simpa using hL0 ⟨p0, hp0_mem⟩
        have h10 : L0 p1 = 0 := by simpa [hp1_ne0] using hL0 ⟨p1, hp1_mem⟩
        have h20 : L0 p2 = 0 := by simpa [hp2_ne0] using hL0 ⟨p2, hp2_mem⟩
        rw [hy_eq, h_aff_eval L0 a b, h00, h10, h20]; ring
      linarith
  exact ⟨a, b, h_nonneg.1, h_nonneg.2.1, h_nonneg.2.2, hy_eq, h_mem⟩

lemma fanAngle_mono {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) {r s : ℕ} (hrs : r < s) :
    fanAngle k isCycle r < fanAngle k isCycle s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hrs with hlt | rfl
    · exact (ih hlt).trans (fanAngle_lt_succ hk isCycle s)
    · exact fanAngle_lt_succ hk isCycle r

lemma fanAngle_mono_le {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) {r s : ℕ} (hrs : r ≤ s) :
    fanAngle k isCycle r ≤ fanAngle k isCycle s := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · exact (fanAngle_mono hk isCycle hlt).le

lemma fan_wrap {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) (hcyc : isCycle = true → 3 ≤ k)
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < fanNumTris k isCycle) {φ : ℝ}
    (hs1 : (fanAngle k isCycle r₁ ≤ φ ∧ φ ≤ fanAngle k isCycle (r₁ + 1)) ∨ (φ = 0 ∧ fanAngle k isCycle (r₁ + 1) = 2 * Real.pi))
    (hs2 : (fanAngle k isCycle r₂ ≤ φ ∧ φ ≤ fanAngle k isCycle (r₂ + 1)) ∨ (φ = 0 ∧ fanAngle k isCycle (r₂ + 1) = 2 * Real.pi)) :
    (r₂ = r₁ + 1 ∧ φ = fanAngle k isCycle (r₁ + 1)) ∨
    (isCycle = true ∧ r₁ = 0 ∧ r₂ + 1 = k ∧ φ = 0) := by
  have hr1_lt_2pi : fanAngle k isCycle (r₁ + 1) < 2 * Real.pi :=
    (fanAngle_mono hk isCycle (by omega : r₁ + 1 < r₂ + 1)).trans_le (fanAngle_le_two_pi hk isCycle (by omega))
  have hs1' : fanAngle k isCycle r₁ ≤ φ ∧ φ ≤ fanAngle k isCycle (r₁ + 1) := by
    rcases hs1 with h | ⟨_, h2pi⟩; exact h; linarith
  rcases hs2 with hs2' | ⟨rfl, h2pi⟩
  · have hle : fanAngle k isCycle (r₁ + 1) ≤ fanAngle k isCycle r₂ := fanAngle_mono_le hk isCycle (by omega)
    have hφ_eq : φ = fanAngle k isCycle (r₁ + 1) := le_antisymm hs1'.2 (hle.trans hs2'.1)
    have hr_eq : r₂ = r₁ + 1 := by
      by_contra hne
      have hlt : fanAngle k isCycle (r₁ + 1) < fanAngle k isCycle r₂ := fanAngle_mono hk isCycle (by omega)
      linarith
    exact Or.inl ⟨hr_eq, hφ_eq⟩
  · right
    have hr1_0 : r₁ = 0 := by
      by_contra hne
      have hpos : 0 < fanAngle k isCycle r₁ := by
        have h0 : fanAngle k isCycle 0 = 0 := by dsimp [fanAngle]; split_ifs <;> simp
        rw [← h0]; exact fanAngle_mono hk isCycle (Nat.pos_of_ne_zero hne)
      linarith
    have hisc : isCycle = true ∧ r₂ + 1 = k := by
      dsimp [fanAngle, fanNumTris] at h2pi hr2
      split_ifs at h2pi hr2 with hc h3
      · refine ⟨hc, ?_⟩
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have heq : ((r₂ + 1 : ℕ) : ℝ) = k := by
          have : 2 * Real.pi * ((r₂ + 1 : ℕ) : ℝ) / k = 2 * Real.pi := h2pi
          field_simp [hk0.ne'] at this
          nlinarith [Real.pi_pos]
        exact_mod_cast heq
      · exfalso
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hr2_le : ((r₂ + 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
          have : r₂ + 1 ≤ k - 1 := by omega
          have : ((r₂ + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
        have hle_pi : Real.pi * ((r₂ + 1 : ℕ) : ℝ) / ((k : ℝ) - 1) ≤ Real.pi := by
          rw [div_le_iff₀ hk1]; nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
      · exfalso
        have hk2 : k = 2 := by omega
        subst hk2
        have hr20 : r₂ = 0 := by omega
        subst hr20
        norm_num at h2pi; linarith [Real.pi_pos]
    exact ⟨hisc.1, hr1_0, hisc.2, rfl⟩

lemma fanPt_norm {k : ℕ} (isCycle : Bool) (r : ℕ) : ‖fanPt k isCycle r‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [fanPt, mk2_apply0, mk2_apply1, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma fan_adj_finish {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) (hcyc : isCycle = true → 3 ≤ k)
    {y : EuclideanSpace ℝ (Fin 2)} (hy0 : y ≠ 0) (hnorm_le1 : ‖y‖ ≤ 1)
    {φ : ℝ} (hu_eq : ‖y‖⁻¹ • y = mk2 (Real.cos φ) (Real.sin φ))
    {r₁ r₂ : ℕ} (hr12 : r₁ < r₂) (hr2 : r₂ < fanNumTris k isCycle)
    (hs1 : (fanAngle k isCycle r₁ ≤ φ ∧ φ ≤ fanAngle k isCycle (r₁ + 1)) ∨ (φ = 0 ∧ fanAngle k isCycle (r₁ + 1) = 2 * Real.pi))
    (hs2 : (fanAngle k isCycle r₂ ≤ φ ∧ φ ≤ fanAngle k isCycle (r₂ + 1)) ∨ (φ = 0 ∧ fanAngle k isCycle (r₂ + 1) = 2 * Real.pi))
    (τa τb : Moise.Simplex 2) (a' b' c' d' : ℝ)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hab' : a' + b' ≤ 1)
    (hc' : 0 ≤ c') (hd' : 0 ≤ d') (hcd' : c' + d' ≤ 1)
    (hy1 : y = a' • fanPt k isCycle r₁ + b' • fanPt k isCycle (r₁ + 1))
    (hy2 : y = c' • fanPt k isCycle r₂ + d' • fanPt k isCycle (r₂ + 1))
    (ha1 : 0 < a' → fanPt k isCycle r₁ ∈ τa.vertices)
    (hb1 : 0 < b' → fanPt k isCycle (r₁ + 1) ∈ τa.vertices)
    (h01 : a' + b' < 1 → (0 : EuclideanSpace ℝ (Fin 2)) ∈ τa.vertices)
    (hc2 : 0 < c' → fanPt k isCycle r₂ ∈ τb.vertices)
    (hd2 : 0 < d' → fanPt k isCycle (r₂ + 1) ∈ τb.vertices)
    (h02 : c' + d' < 1 → (0 : EuclideanSpace ℝ (Fin 2)) ∈ τb.vertices) :
    (τa.vertices ∩ τb.vertices).Nonempty ∧
    y ∈ convexHull ℝ ((τa.vertices ∩ τb.vertices : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  rcases fan_wrap hk isCycle hcyc hr12 hr2 hs1 hs2 with ⟨rfl, rfl⟩ | ⟨hisc, rfl, hr2k, rfl⟩
  · have hy_sh : y = ‖y‖ • fanPt k isCycle (r₁ + 1) := by
      have := congrArg (‖y‖ • ·) hu_eq
      simpa [smul_smul, mul_inv_cancel₀ hyn_pos.ne', fanPt] using this
    have hdet1 : det2 (fanPt k isCycle r₁) (fanPt k isCycle (r₁ + 1)) ≠ 0 :=
      (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle r₁))
        (fanAngle_succ_sub_lt_pi hk isCycle hcyc r₁)).ne'
    have hdet2 : det2 (fanPt k isCycle (r₁ + 1)) (fanPt k isCycle (r₁ + 1 + 1)) ≠ 0 :=
      (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle (r₁ + 1)))
        (fanAngle_succ_sub_lt_pi hk isCycle hcyc (r₁ + 1))).ne'
    have ha0 : a' = 0 := by
      have h_eq := hy1.symm.trans hy_sh
      have := congrArg (det2 · (fanPt k isCycle (r₁ + 1))) h_eq
      have hl : det2 (a' • fanPt k isCycle r₁ + b' • fanPt k isCycle (r₁ + 1)) (fanPt k isCycle (r₁ + 1)) =
          a' * det2 (fanPt k isCycle r₁) (fanPt k isCycle (r₁ + 1)) := by simp [det2]; ring
      have hr : det2 (‖y‖ • fanPt k isCycle (r₁ + 1)) (fanPt k isCycle (r₁ + 1)) = 0 := by simp [det2]; ring
      rw [hl, hr] at this
      exact (mul_eq_zero.mp this).resolve_right hdet1
    have hd0 : d' = 0 := by
      have h_eq := hy2.symm.trans hy_sh
      have := congrArg (det2 (fanPt k isCycle (r₁ + 1)) ·) h_eq
      have hl : det2 (fanPt k isCycle (r₁ + 1)) (c' • fanPt k isCycle (r₁ + 1) + d' • fanPt k isCycle (r₁ + 1 + 1)) =
          d' * det2 (fanPt k isCycle (r₁ + 1)) (fanPt k isCycle (r₁ + 1 + 1)) := by simp [det2]; ring
      have hr : det2 (fanPt k isCycle (r₁ + 1)) (‖y‖ • fanPt k isCycle (r₁ + 1)) = 0 := by simp [det2]; ring
      rw [hl, hr] at this
      exact (mul_eq_zero.mp this).resolve_right hdet2
    have hb_pos : 0 < b' := by
      by_contra hle; have hb0 : b' = 0 := le_antisymm (not_lt.mp hle) hb'
      exact hy0 (by simp [hy1, ha0, hb0])
    have hc_pos : 0 < c' := by
      by_contra hle; have hc0 : c' = 0 := le_antisymm (not_lt.mp hle) hc'
      exact hy0 (by simp [hy2, hc0, hd0])
    have hpsh : fanPt k isCycle (r₁ + 1) ∈ τa.vertices ∩ τb.vertices :=
      Finset.mem_inter.mpr ⟨hb1 hb_pos, hc2 hc_pos⟩
    have hb_norm : b' = ‖y‖ := by
      have h_eq := hy1.symm.trans hy_sh
      rw [ha0, zero_smul, zero_add] at h_eq
      have := congrArg norm h_eq
      simpa [norm_smul, abs_of_nonneg hb', abs_of_nonneg hyn_pos.le, fanPt_norm] using this
    have hc_norm : c' = ‖y‖ := by
      have h_eq := hy2.symm.trans hy_sh
      rw [hd0, zero_smul, add_zero] at h_eq
      have := congrArg norm h_eq
      simpa [norm_smul, abs_of_nonneg hc', abs_of_nonneg hyn_pos.le, fanPt_norm] using this
    refine ⟨⟨_, hpsh⟩, ?_⟩
    rcases eq_or_lt_of_le hnorm_le1 with h1 | hlt1
    · rw [hy_sh, h1, one_smul]; exact subset_convexHull ℝ _ hpsh
    · have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τa.vertices ∩ τb.vertices :=
        Finset.mem_inter.mpr ⟨h01 (by linarith), h02 (by linarith)⟩
      rw [hy_sh]
      simpa only [smul_zero, zero_add] using
        (convex_convexHull ℝ (↑(τa.vertices ∩ τb.vertices) : Set (EuclideanSpace ℝ (Fin 2))))
          (subset_convexHull ℝ _ h0m) (subset_convexHull ℝ _ hpsh)
          (sub_nonneg.mpr hlt1.le) hyn_pos.le (by ring)
  · have hp0_eq : fanPt k isCycle 0 = mk2 1 0 := by simp [fanPt, fanAngle, hisc]
    have hpk_eq : fanPt k isCycle (r₂ + 1) = mk2 1 0 := by
      have h2pi : fanAngle k isCycle (r₂ + 1) = 2 * Real.pi := by
        dsimp [fanAngle]; rw [if_pos hisc, hr2k]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      simp [fanPt, h2pi]
    have hy_sh : y = ‖y‖ • fanPt k isCycle 0 := by
      have := congrArg (‖y‖ • ·) hu_eq
      simpa [smul_smul, mul_inv_cancel₀ hyn_pos.ne', hp0_eq] using this
    have hdet1 : det2 (fanPt k isCycle 0) (fanPt k isCycle 1) ≠ 0 :=
      (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle 0))
        (fanAngle_succ_sub_lt_pi hk isCycle hcyc 0)).ne'
    have hdet2 : det2 (fanPt k isCycle r₂) (fanPt k isCycle (r₂ + 1)) ≠ 0 :=
      (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle r₂))
        (fanAngle_succ_sub_lt_pi hk isCycle hcyc r₂)).ne'
    have hb0 : b' = 0 := by
      have h_eq := hy1.symm.trans hy_sh
      have := congrArg (det2 (fanPt k isCycle 0) ·) h_eq
      have hl : det2 (fanPt k isCycle 0) (a' • fanPt k isCycle 0 + b' • fanPt k isCycle 1) =
          b' * det2 (fanPt k isCycle 0) (fanPt k isCycle 1) := by simp [det2]; ring
      have hr : det2 (fanPt k isCycle 0) (‖y‖ • fanPt k isCycle 0) = 0 := by simp [det2]; ring
      rw [hl, hr] at this
      exact (mul_eq_zero.mp this).resolve_right hdet1
    have hc0 : c' = 0 := by
      have h_eq := hy2.symm.trans hy_sh
      rw [hp0_eq, ← hpk_eq] at h_eq
      have := congrArg (det2 · (fanPt k isCycle (r₂ + 1))) h_eq
      have hl : det2 (c' • fanPt k isCycle r₂ + d' • fanPt k isCycle (r₂ + 1)) (fanPt k isCycle (r₂ + 1)) =
          c' * det2 (fanPt k isCycle r₂) (fanPt k isCycle (r₂ + 1)) := by simp [det2]; ring
      have hr : det2 (‖y‖ • fanPt k isCycle (r₂ + 1)) (fanPt k isCycle (r₂ + 1)) = 0 := by
        simp [det2]; ring
      rw [hl, hr] at this
      exact (mul_eq_zero.mp this).resolve_right hdet2
    have ha_pos : 0 < a' := by
      by_contra hle; have ha0 : a' = 0 := le_antisymm (not_lt.mp hle) ha'
      exact hy0 (by simp [hy1, ha0, hb0])
    have hd_pos : 0 < d' := by
      by_contra hle; have hd0 : d' = 0 := le_antisymm (not_lt.mp hle) hd'
      exact hy0 (by simp [hy2, hc0, hd0])
    have hpsh : fanPt k isCycle 0 ∈ τa.vertices ∩ τb.vertices := by
      refine Finset.mem_inter.mpr ⟨ha1 ha_pos, ?_⟩
      rw [hp0_eq, ← hpk_eq]; exact hd2 hd_pos
    have ha_norm : a' = ‖y‖ := by
      have h_eq := hy1.symm.trans hy_sh
      rw [hb0, zero_smul, add_zero] at h_eq
      have := congrArg norm h_eq
      simpa [norm_smul, abs_of_nonneg ha', abs_of_nonneg hyn_pos.le, fanPt_norm] using this
    have hd_norm : d' = ‖y‖ := by
      have h_eq := hy2.symm.trans hy_sh
      rw [hc0, zero_smul, zero_add, hp0_eq, ← hpk_eq] at h_eq
      have := congrArg norm h_eq
      simpa [norm_smul, abs_of_nonneg hd', abs_of_nonneg hyn_pos.le, fanPt_norm] using this
    refine ⟨⟨_, hpsh⟩, ?_⟩
    rcases eq_or_lt_of_le hnorm_le1 with h1 | hlt1
    · rw [hy_sh, h1, one_smul]; exact subset_convexHull ℝ _ hpsh
    · have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τa.vertices ∩ τb.vertices :=
        Finset.mem_inter.mpr ⟨h01 (by linarith), h02 (by linarith)⟩
      rw [hy_sh]
      simpa only [smul_zero, zero_add] using
        (convex_convexHull ℝ (↑(τa.vertices ∩ τb.vertices) : Set (EuclideanSpace ℝ (Fin 2))))
          (subset_convexHull ℝ _ h0m) (subset_convexHull ℝ _ hpsh)
          (sub_nonneg.mpr hlt1.le) hyn_pos.le (by ring)

open Classical in
lemma fanFace_inter_pt {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k)
    {σ₁ σ₂ : Moise.Simplex 2} {i j : ℕ}
    (hi : i < fanNumTris k isCycle) (hj : j < fanNumTris k isCycle)
    (hσ₁ : σ₁.IsFace (fanTri hk isCycle hcyc i))
    (hσ₂ : σ₂.IsFace (fanTri hk isCycle hcyc j))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ σ₁.carrier ∩ σ₂.carrier) :
    (σ₁.vertices ∩ σ₂.vertices).Nonempty ∧
    y ∈ convexHull ℝ ((σ₁.vertices ∩ σ₂.vertices : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      rcases hy with ⟨hy₁, hy₂⟩
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hy_eq1, hmem1⟩ := fanFace_decomp hk isCycle hcyc i σ₁ hσ₁ hy₁
      obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hy_eq2, hmem2⟩ := fanFace_decomp hk isCycle hcyc j σ₂ hσ₂ hy₂
      by_cases hy0 : y = 0
      · have h0_1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ σ₁.vertices := by
          apply hmem1.2.2
          have hdet1 : det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) ≠ 0 :=
            (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle i))
              (fanAngle_succ_sub_lt_pi hk isCycle hcyc i)).ne'
          have ha10 : a₁ = 0 := by
            have := congrArg (det2 · (fanPt k isCycle (i + 1))) hy_eq1
            rw [hy0] at this
            have hdet_lhs : det2 0 (fanPt k isCycle (i + 1)) = 0 := by simp [det2]
            have hdet_rhs : det2 (a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1))
                (fanPt k isCycle (i + 1)) = a₁ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            rw [hdet_lhs, hdet_rhs] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hdet1
          have hb10 : b₁ = 0 := by
            have := congrArg (det2 (fanPt k isCycle i) ·) hy_eq1
            rw [hy0] at this
            have hdet_lhs : det2 (fanPt k isCycle i) 0 = 0 := by simp [det2]
            have hdet_rhs : det2 (fanPt k isCycle i) (a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1)) =
                b₁ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            rw [hdet_lhs, hdet_rhs] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hdet1
          linarith
        have h0_2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ σ₂.vertices := by
          apply hmem2.2.2
          have hdet2 : det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)) ≠ 0 :=
            (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle j))
              (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)).ne'
          have ha20 : a₂ = 0 := by
            have := congrArg (det2 · (fanPt k isCycle (j + 1))) hy_eq2
            rw [hy0] at this
            have hdet_lhs : det2 0 (fanPt k isCycle (j + 1)) = 0 := by simp [det2]
            have hdet_rhs : det2 (a₂ • fanPt k isCycle j + b₂ • fanPt k isCycle (j + 1))
                (fanPt k isCycle (j + 1)) = a₂ * det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)) := by
              simp [det2]; ring
            rw [hdet_lhs, hdet_rhs] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hdet2
          have hb20 : b₂ = 0 := by
            have := congrArg (det2 (fanPt k isCycle j) ·) hy_eq2
            rw [hy0] at this
            have hdet_lhs : det2 (fanPt k isCycle j) 0 = 0 := by simp [det2]
            have hdet_rhs : det2 (fanPt k isCycle j) (a₂ • fanPt k isCycle j + b₂ • fanPt k isCycle (j + 1)) =
                b₂ * det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)) := by
              simp [det2]; ring
            rw [hdet_lhs, hdet_rhs] at this
            exact (mul_eq_zero.mp this.symm).resolve_right hdet2
          linarith
        have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ σ₁.vertices ∩ σ₂.vertices :=
          Finset.mem_inter.mpr ⟨h0_1, h0_2⟩
        exact ⟨⟨0, h0_mem⟩, by rw [hy0]; exact subset_convexHull ℝ _ h0_mem⟩
      · by_cases hij : i = j
        · subst hij
          have hdet1 : det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) ≠ 0 :=
            (det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle i))
              (fanAngle_succ_sub_lt_pi hk isCycle hcyc i)).ne'
          have ha_eq : a₁ = a₂ := by
            have h_eq : a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1) =
                a₂ • fanPt k isCycle i + b₂ • fanPt k isCycle (i + 1) := hy_eq1.symm.trans hy_eq2
            have := congrArg (det2 · (fanPt k isCycle (i + 1))) h_eq
            have h1 : det2 (a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1))
                (fanPt k isCycle (i + 1)) = a₁ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            have h2 : det2 (a₂ • fanPt k isCycle i + b₂ • fanPt k isCycle (i + 1))
                (fanPt k isCycle (i + 1)) = a₂ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            rw [h1, h2] at this
            exact mul_right_cancel₀ hdet1 this
          have hb_eq : b₁ = b₂ := by
            have h_eq : a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1) =
                a₂ • fanPt k isCycle i + b₂ • fanPt k isCycle (i + 1) := hy_eq1.symm.trans hy_eq2
            have := congrArg (det2 (fanPt k isCycle i) ·) h_eq
            have h1 : det2 (fanPt k isCycle i) (a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1)) =
                b₁ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            have h2 : det2 (fanPt k isCycle i) (a₂ • fanPt k isCycle i + b₂ • fanPt k isCycle (i + 1)) =
                b₂ * det2 (fanPt k isCycle i) (fanPt k isCycle (i + 1)) := by
              simp [det2]; ring
            rw [h1, h2] at this
            exact mul_right_cancel₀ hdet1 this
          subst ha_eq; subst hb_eq
          have hne_ab : 0 < a₁ ∨ 0 < b₁ := by
            by_contra hnot
            push_neg at hnot
            have ha0 : a₁ = 0 := le_antisymm hnot.1 ha₁
            have hb0 : b₁ = 0 := le_antisymm hnot.2 hb₁
            exact hy0 (by simp [hy_eq1, ha0, hb0])
          have hne_v : (σ₁.vertices ∩ σ₂.vertices).Nonempty := by
            rcases hne_ab with ha_pos | hb_pos
            · exact ⟨fanPt k isCycle i, Finset.mem_inter.mpr ⟨hmem1.1 ha_pos, hmem2.1 ha_pos⟩⟩
            · exact ⟨fanPt k isCycle (i + 1), Finset.mem_inter.mpr ⟨hmem1.2.1 hb_pos, hmem2.2.1 hb_pos⟩⟩
          refine ⟨hne_v, ?_⟩
          let S_inter := σ₁.vertices ∩ σ₂.vertices
          have hconv := convex_convexHull ℝ (S_inter : Set (EuclideanSpace ℝ (Fin 2)))
          -- Write y as convex combination of vertices in S_inter
          by_cases ha0 : a₁ = 0
          · by_cases hb0 : b₁ = 0
            · exact absurd (by simp [hy_eq1, ha0, hb0]) hy0
            · have hb_pos : 0 < b₁ := lt_of_le_of_ne hb₁ (Ne.symm hb0)
              have hpb : fanPt k isCycle (i + 1) ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.2.1 hb_pos, hmem2.2.1 hb_pos⟩
              rcases eq_or_lt_of_le hab₁ with h1 | hlt1
              · have hb1 : b₁ = 1 := by linarith
                rw [hy_eq1, ha0, zero_smul, zero_add, hb1, one_smul]
                exact subset_convexHull ℝ _ hpb
              · have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.2.2 hlt1, hmem2.2.2 hlt1⟩
                rw [hy_eq1, ha0, zero_smul, zero_add]
                have hpt := hconv (subset_convexHull ℝ _ h0m) (subset_convexHull ℝ _ hpb)
                  (sub_nonneg.mpr hab₁) hb₁ (by linarith)
                rwa [smul_zero, zero_add] at hpt
          · have ha_pos : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha0)
            have hpa : fanPt k isCycle i ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.1 ha_pos, hmem2.1 ha_pos⟩
            by_cases hb0 : b₁ = 0
            · rcases eq_or_lt_of_le hab₁ with h1 | hlt1
              · have ha1 : a₁ = 1 := by linarith
                rw [hy_eq1, ha1, one_smul, hb0, zero_smul, add_zero]
                exact subset_convexHull ℝ _ hpa
              · have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.2.2 hlt1, hmem2.2.2 hlt1⟩
                rw [hy_eq1, hb0, zero_smul, add_zero]
                have hpt := hconv (subset_convexHull ℝ _ h0m) (subset_convexHull ℝ _ hpa)
                  (sub_nonneg.mpr hab₁) ha₁ (by linarith)
                rwa [smul_zero, zero_add] at hpt
            · have hb_pos : 0 < b₁ := lt_of_le_of_ne hb₁ (Ne.symm hb0)
              have hpb : fanPt k isCycle (i + 1) ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.2.1 hb_pos, hmem2.2.1 hb_pos⟩
              have hab_pos : 0 < a₁ + b₁ := by linarith
              have h_ab : (a₁ / (a₁ + b₁)) • fanPt k isCycle i + (b₁ / (a₁ + b₁)) • fanPt k isCycle (i + 1) ∈
                  convexHull ℝ (S_inter : Set (EuclideanSpace ℝ (Fin 2))) :=
                hconv (subset_convexHull ℝ _ hpa) (subset_convexHull ℝ _ hpb)
                  (div_nonneg ha₁ hab_pos.le) (div_nonneg hb₁ hab_pos.le)
                  (by rw [← add_div, div_self hab_pos.ne'])
              rcases eq_or_lt_of_le hab₁ with h1 | hlt1
              · have : y = (a₁ / (a₁ + b₁)) • fanPt k isCycle i + (b₁ / (a₁ + b₁)) • fanPt k isCycle (i + 1) := by
                  simp [hy_eq1, h1]
                rwa [this]
              · have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S_inter := Finset.mem_inter.mpr ⟨hmem1.2.2 hlt1, hmem2.2.2 hlt1⟩
                have hpt := hconv (subset_convexHull ℝ _ h0m) h_ab (sub_nonneg.mpr hab₁) hab_pos.le (by linarith)
                convert hpt using 1
                rw [hy_eq1, smul_zero, zero_add, smul_add, smul_smul, smul_smul,
                  mul_div_cancel₀ _ hab_pos.ne', mul_div_cancel₀ _ hab_pos.ne']
        · -- i ≠ j: project y onto S¹ and use unit_of_mem_sector!
          have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          let u : EuclideanSpace ℝ (Fin 2) := ‖y‖⁻¹ • y
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyn_pos, inv_mul_cancel₀ hyn_pos.ne']
          obtain ⟨φ, hφ0, hφ2, hu_eq⟩ := unit_circle_angle u hu_norm
          have hu1 : mk2 (Real.cos φ) (Real.sin φ) =
              (a₁ / ‖y‖) • fanPt k isCycle i + (b₁ / ‖y‖) • fanPt k isCycle (i + 1) := by
            rw [← hu_eq]; dsimp [u]; rw [hy_eq1, smul_add, smul_smul, smul_smul]
            simp only [div_eq_inv_mul]
          have hu2 : mk2 (Real.cos φ) (Real.sin φ) =
              (a₂ / ‖y‖) • fanPt k isCycle j + (b₂ / ‖y‖) • fanPt k isCycle (j + 1) := by
            rw [← hu_eq]; dsimp [u]; rw [hy_eq2, smul_add, smul_smul, smul_smul]
            simp only [div_eq_inv_mul]
          have hab1_pos : 0 < a₁ / ‖y‖ + b₁ / ‖y‖ := by
            by_contra hle
            have h0 : a₁ / ‖y‖ + b₁ / ‖y‖ = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (div_nonneg ha₁ hyn_pos.le) (div_nonneg hb₁ hyn_pos.le))
            have h1 : a₁ = 0 ∧ b₁ = 0 := by
              have ha' : 0 ≤ a₁ / ‖y‖ := div_nonneg ha₁ hyn_pos.le
              have hb' : 0 ≤ b₁ / ‖y‖ := div_nonneg hb₁ hyn_pos.le
              exact ⟨(div_eq_zero_iff.mp (by linarith)).resolve_right hyn_pos.ne',
                     (div_eq_zero_iff.mp (by linarith)).resolve_right hyn_pos.ne'⟩
            exact hy0 (by simp [hy_eq1, h1.1, h1.2])
          have hab2_pos : 0 < a₂ / ‖y‖ + b₂ / ‖y‖ := by
            by_contra hle
            have h0 : a₂ / ‖y‖ + b₂ / ‖y‖ = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (div_nonneg ha₂ hyn_pos.le) (div_nonneg hb₂ hyn_pos.le))
            have h1 : a₂ = 0 ∧ b₂ = 0 := by
              have ha' : 0 ≤ a₂ / ‖y‖ := div_nonneg ha₂ hyn_pos.le
              have hb' : 0 ≤ b₂ / ‖y‖ := div_nonneg hb₂ hyn_pos.le
              exact ⟨(div_eq_zero_iff.mp (by linarith)).resolve_right hyn_pos.ne',
                     (div_eq_zero_iff.mp (by linarith)).resolve_right hyn_pos.ne'⟩
            exact hy0 (by simp [hy_eq2, h1.1, h1.2])
          have hsec1 := unit_of_mem_sector (div_nonneg ha₁ hyn_pos.le) (div_nonneg hb₁ hyn_pos.le) hab1_pos
            (fanAngle_nonneg k isCycle i) (fanAngle_lt_succ hk isCycle i)
            (fanAngle_succ_sub_lt_pi hk isCycle hcyc i) (fanAngle_le_two_pi hk isCycle (by omega))
            hφ0 hφ2 hu1
          have hsec2 := unit_of_mem_sector (div_nonneg ha₂ hyn_pos.le) (div_nonneg hb₂ hyn_pos.le) hab2_pos
            (fanAngle_nonneg k isCycle j) (fanAngle_lt_succ hk isCycle j)
            (fanAngle_succ_sub_lt_pi hk isCycle hcyc j) (fanAngle_le_two_pi hk isCycle (by omega))
            hφ0 hφ2 hu2
          have hnorm_le1 : ‖y‖ ≤ 1 := by
            calc ‖y‖ = ‖a₁ • fanPt k isCycle i + b₁ • fanPt k isCycle (i + 1)‖ := by rw [hy_eq1]
              _ ≤ ‖a₁ • fanPt k isCycle i‖ + ‖b₁ • fanPt k isCycle (i + 1)‖ := norm_add_le _ _
              _ = a₁ + b₁ := by simp [norm_smul, abs_of_nonneg ha₁, abs_of_nonneg hb₁, fanPt_norm]
              _ ≤ 1 := hab₁
          rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
          · exact fan_adj_finish hk isCycle hcyc hy0 hnorm_le1 hu_eq hij_lt hj hsec1 hsec2
              σ₁ σ₂ a₁ b₁ a₂ b₂ ha₁ hb₁ hab₁ ha₂ hb₂ hab₂
              hy_eq1 hy_eq2 hmem1.1 hmem1.2.1 hmem1.2.2 hmem2.1 hmem2.2.1 hmem2.2.2
          · have hres := fan_adj_finish hk isCycle hcyc hy0 hnorm_le1 hu_eq hji_lt hi hsec2 hsec1
              σ₂ σ₁ a₂ b₂ a₁ b₁ ha₂ hb₂ hab₂ ha₁ hb₁ hab₁
              hy_eq2 hy_eq1 hmem2.1 hmem2.2.1 hmem2.2.2 hmem1.1 hmem1.2.1 hmem1.2.2
            rw [Finset.inter_comm] at hres
            exact hres

open Classical in
lemma simplex_inter_affineIndep {d : ℕ} (s₁ s₂ : Finset (EuclideanSpace ℝ (Fin d)))
    (h : AffineIndependent ℝ (Subtype.val : s₁ → EuclideanSpace ℝ (Fin d))) :
    AffineIndependent ℝ (Subtype.val : ↥(s₁ ∩ s₂) → EuclideanSpace ℝ (Fin d)) := by
  let emb : ↥(s₁ ∩ s₂) ↪ ↥s₁ :=
    ⟨fun v => ⟨v.1, Finset.inter_subset_left v.2⟩,
     fun _ _ h' => Subtype.ext (congrArg (Subtype.val : s₁ → _) h')⟩
  have heq : (Subtype.val : ↥(s₁ ∩ s₂) → EuclideanSpace ℝ (Fin d)) = Subtype.val ∘ emb := rfl
  rw [heq]
  exact h.comp_embedding emb

open Classical in
lemma planarFan_inter_face {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k)
    {σ₁ σ₂ : Moise.Simplex 2}
    (h₁ : ∃ j < fanNumTris k isCycle, σ₁.IsFace (fanTri hk isCycle hcyc j))
    (h₂ : ∃ j < fanNumTris k isCycle, σ₂.IsFace (fanTri hk isCycle hcyc j))
    (hne : (σ₁.carrier ∩ σ₂.carrier).Nonempty) :
    ∃ τ : Moise.Simplex 2,
      (∃ j < fanNumTris k isCycle, τ.IsFace (fanTri hk isCycle hcyc j)) ∧
      τ.IsFace σ₁ ∧ τ.IsFace σ₂ ∧ τ.carrier = σ₁.carrier ∩ σ₂.carrier := by
  rcases h₁ with ⟨i, hi, hσ₁⟩
  rcases h₂ with ⟨j, hj, hσ₂⟩
  rcases hne with ⟨y₀, hy₀₁, hy₀₂⟩
  obtain ⟨hne_v, _⟩ := fanFace_inter_pt hk isCycle hcyc hi hj hσ₁ hσ₂ ⟨hy₀₁, hy₀₂⟩
  let τ : Moise.Simplex 2 := ⟨σ₁.vertices ∩ σ₂.vertices, hne_v, simplex_inter_affineIndep σ₁.vertices σ₂.vertices σ₁.affineIndep⟩
  refine ⟨τ, ⟨i, hi, fun u hu => hσ₁ (Finset.inter_subset_left hu)⟩,
    Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
  apply Set.Subset.antisymm
  · have hsub1 : τ.carrier ⊆ σ₁.carrier :=
      convexHull_min (fun v hv => subset_convexHull ℝ _ (Finset.inter_subset_left hv)) (convex_convexHull ℝ _)
    have hsub2 : τ.carrier ⊆ σ₂.carrier :=
      convexHull_min (fun v hv => subset_convexHull ℝ _ (Finset.inter_subset_right hv)) (convex_convexHull ℝ _)
    exact Set.subset_inter hsub1 hsub2
  · intro y hy
    exact (fanFace_inter_pt hk isCycle hcyc hi hj hσ₁ hσ₂ hy).2

noncomputable def planarFan {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) : Moise.EuclideanComplex 2 where
  simplices := {σ : Moise.Simplex 2 | ∃ j < fanNumTris k isCycle, σ.IsFace (fanTri hk isCycle hcyc j)}
  locallyFinite := fun x => by
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    have hfin_all : ({σ : Moise.Simplex 2 | ∃ j < fanNumTris k isCycle, σ.IsFace (fanTri hk isCycle hcyc j)}).Finite := by
      have heq : {σ : Moise.Simplex 2 | ∃ j < fanNumTris k isCycle, σ.IsFace (fanTri hk isCycle hcyc j)} =
          ⋃ j ∈ (Finset.range (fanNumTris k isCycle) : Set ℕ),
            {σ : Moise.Simplex 2 | σ.IsFace (fanTri hk isCycle hcyc j)} := by
        ext σ; simp [Finset.mem_range]
      rw [heq]
      refine (Finset.finite_toSet (Finset.range (fanNumTris k isCycle))).biUnion fun j _ => ?_
      refine Set.Finite.of_finite_image (f := Moise.Simplex.vertices) ?_ (fun a _ b _ h => simplex_ext_inj h)
      refine (Finset.finite_toSet (fanTri hk isCycle hcyc j).vertices.powerset).subset ?_
      rintro _ ⟨σ, hσ, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hσ)
    have hsub : {σ : {σ : Moise.Simplex 2 | ∃ j < fanNumTris k isCycle,
        σ.IsFace (fanTri hk isCycle hcyc j)} | (σ.1.carrier ∩ Set.univ).Nonempty} ⊆
        Subtype.val ⁻¹' {σ : Moise.Simplex 2 | ∃ j < fanNumTris k isCycle, σ.IsFace (fanTri hk isCycle hcyc j)} :=
      fun σ _ => σ.2
    exact (hfin_all.preimage Subtype.val_injective.injOn).subset hsub
  face_closed := by
    rintro σ τ ⟨j, hj, hσ⟩ hτ
    exact ⟨j, hj, fun u hu => hσ (hτ hu)⟩
  inter_face := fun h₁ h₂ hne => planarFan_inter_face hk isCycle hcyc h₁ h₂ hne

open Classical in
noncomputable def linkVertices {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (starSimplices_finite K w).toFinset.biUnion (fun σ => σ.vertices.erase w)

lemma mem_linkVertices_iff {n : ℕ} (K : Moise.EuclideanComplex n)
    (w u : EuclideanSpace ℝ (Fin n)) :
    u ∈ linkVertices K w ↔ ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ u ∈ σ.vertices ∧ u ≠ w := by
  classical
  simp only [linkVertices, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    Finset.mem_erase]
  constructor
  · rintro ⟨σ, ⟨hσ, hwσ⟩, hne, huσ⟩
    exact ⟨σ, hσ, hwσ, huσ, hne⟩
  · rintro ⟨σ, hσ, hwσ, huσ, hne⟩
    exact ⟨σ, ⟨hσ, hwσ⟩, hne, huσ⟩

lemma linkEdge_simplex_exists {n : ℕ} (K : Moise.EuclideanComplex n)
    {w u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ linkVertices K w) :
    ∃ e ∈ K.simplices, e.vertices = {w, u} ∧ e.dim = 1 := by
  classical
  obtain ⟨σ, hσ, hwσ, huσ, hne⟩ := (mem_linkVertices_iff K w u).mp hu
  have hind : AffineIndependent ℝ (Subtype.val : ({w, u} : Finset _) → EuclideanSpace ℝ (Fin n)) := by
    have heq : (Subtype.val : ({w, u} : Finset _) → EuclideanSpace ℝ (Fin n)) =
        Subtype.val ∘ (⟨fun v => ⟨v.1, by
          rcases Finset.mem_insert.mp v.2 with h1 | h2
          · rw [h1]; exact hwσ
          · rw [Finset.mem_singleton.mp h2]; exact huσ⟩,
          fun _ _ h => Subtype.ext (congrArg (Subtype.val : σ.vertices → _) h)⟩ :
            ({w, u} : Finset _) ↪ σ.vertices) := rfl
    rw [heq]
    exact σ.affineIndep.comp_embedding _
  let e : Moise.Simplex n := ⟨{w, u}, ⟨w, Finset.mem_insert_self _ _⟩, hind⟩
  have he_face : e.IsFace σ := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hwσ
    · exact (Finset.mem_singleton.mp hv') ▸ huσ
  have he_K : e ∈ K.simplices := K.face_closed hσ he_face
  have he_dim : e.dim = 1 := by
    dsimp [Moise.Simplex.dim, e]
    rw [Finset.card_pair hne.symm]
  exact ⟨e, he_K, rfl, he_dim⟩

lemma midpoint_mem_openStar {n : ℕ} (K : Moise.EuclideanComplex n)
    {w u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ linkVertices K w) :
    let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u
    ∃ (hm_poly : m ∈ K.polyhedron), (⟨m, hm_poly⟩ : K.polyhedron) ∈ openStar K w ∧ m ≠ w := by
  classical
  intro m
  obtain ⟨e, he_K, he_verts, _⟩ := linkEdge_simplex_exists K hu
  obtain ⟨_, _, _, _, hne⟩ := (mem_linkVertices_iff K w u).mp hu
  have hw_e : w ∈ e.vertices := by rw [he_verts]; simp
  have hu_e : u ∈ e.vertices := by rw [he_verts]; simp
  have hm_e : m ∈ e.carrier :=
    (convex_convexHull ℝ (e.vertices : Set (EuclideanSpace ℝ (Fin n))))
      (subset_convexHull ℝ _ hw_e) (subset_convexHull ℝ _ hu_e)
      (by norm_num) (by norm_num) (by norm_num)
  have hm_poly : m ∈ K.polyhedron := Set.mem_iUnion₂.mpr ⟨e, he_K, hm_e⟩
  have hm_ne : m ≠ w := by
    intro heq
    have hsub : (1 / 2 : ℝ) • (u - w) = 0 := by
      have h1 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u - w = 0 := sub_eq_zero.mpr heq
      rw [show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u - w = (1 / 2 : ℝ) • (u - w) by module] at h1
      exact h1
    have huw : u - w = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
    exact hne (sub_eq_zero.mp huw)
  refine ⟨hm_poly, fun τ hτ hmτ => ?_, hm_ne⟩
  obtain ⟨ρ, _, hρe, hρτ, hρ_car⟩ := K.inter_face he_K hτ ⟨m, hm_e, hmτ⟩
  have hm_ρ : m ∈ ρ.carrier := hρ_car ▸ ⟨hm_e, hmτ⟩
  by_contra hw_not
  have hρ_sub : ρ.vertices ⊆ {u} := by
    intro v hv
    have hv_e : v ∈ e.vertices := hρe hv
    rw [he_verts] at hv_e
    rcases Finset.mem_insert.mp hv_e with rfl | hv'
    · exact False.elim (hw_not (hρτ hv))
    · exact hv'
  have hm_u : m ∈ convexHull ℝ (({u} : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_mono (Finset.coe_subset.mpr hρ_sub) hm_ρ
  rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hm_u
  have hsub : (1 / 2 : ℝ) • (w - u) = 0 := by
    have h1 : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u - u = 0 := sub_eq_zero.mpr hm_u
    rw [show (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u - u = (1 / 2 : ℝ) • (w - u) by module] at h1
    exact h1
  have hwu : w - u = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  exact hne (sub_eq_zero.mp hwu).symm

def linkEdges {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ≠ v ∧ u ∈ linkVertices K w ∧ v ∈ linkVertices K w ∧
  ∃ τ ∈ K.simplices, τ.vertices = {w, u, v}

lemma linkVertices_nonempty {n : ℕ} (K : Moise.EuclideanComplex n)
    (hK : Moise.IsTriangulatedManifold 2 K) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ K.vertices) :
    (linkVertices K w).Nonempty := by
  have hw_poly : w ∈ K.polyhedron := by
    obtain ⟨σ, hσ, hwσ⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, subset_convexHull ℝ _ hwσ⟩
  obtain ⟨x, hx_star, hx_ne⟩ := (openStar_diff_connected K hK hw hw_poly).nonempty
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp x.2
  have hwσ : w ∈ σ.vertices := hx_star σ hσ hxσ
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hσ_sub : σ.vertices ⊆ {w} := by
    intro u hu
    rw [Finset.mem_singleton]
    by_contra huw
    have hu_link : u ∈ linkVertices K w := (mem_linkVertices_iff K w u).mpr ⟨σ, hσ, hwσ, hu, huw⟩
    rw [h_empty] at hu_link
    exact Finset.notMem_empty u hu_link
  have hx_w : x.1 ∈ convexHull ℝ (({w} : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_mono (Finset.coe_subset.mpr hσ_sub) hxσ
  rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx_w
  exact hx_ne (Subtype.ext hx_w)

lemma link_deg_one_or_two {n : ℕ} (K : Moise.EuclideanComplex n)
    (hK : Moise.IsTriangulatedManifold 2 K) (w : EuclideanSpace ℝ (Fin n)) :
    ∀ u ∈ linkVertices K w,
      letI := Classical.propDecidable
      1 ≤ ((linkVertices K w).filter (linkEdges K w u)).card ∧
      ((linkVertices K w).filter (linkEdges K w u)).card ≤ 2 := by
  classical
  intro u hu
  obtain ⟨e, he_K, he_verts, he_dim⟩ := linkEdge_simplex_exists K hu
  obtain ⟨hS_ne, hS_le⟩ := Moise.triangulated_manifold2_edge_cofaces K hK he_K he_dim
  obtain ⟨_, _, _, _, huw⟩ := (mem_linkVertices_iff K w u).mp hu
  have hS_fin : {τ ∈ K.simplices | e.IsFace τ ∧ τ.dim = 2}.Finite :=
    (starSimplices_finite K w).subset fun τ ⟨hτ, hfe, _⟩ =>
      ⟨hτ, hfe (by rw [he_verts]; simp)⟩
  let nbrs := (linkVertices K w).filter (linkEdges K w u)
  -- Map each τ ∈ S to its third vertex v ∉ {w, u}
  have h_tau_v : ∀ τ ∈ {τ ∈ K.simplices | e.IsFace τ ∧ τ.dim = 2},
      ∃ v ∈ nbrs, τ.vertices = {w, u, v} := by
    intro τ ⟨hτ, heτ, hτ_dim⟩
    have hτ_card : τ.vertices.card = 3 := by
      have := τ.nonempty.card_pos; dsimp [Moise.Simplex.dim] at hτ_dim; omega
    have he_card : (τ.vertices \ {w, u}).card = 1 := by
      have hsub : ({w, u} : Finset _) ⊆ τ.vertices := by rw [← he_verts]; exact heτ
      rw [Finset.card_sdiff_of_subset hsub, hτ_card, Finset.card_pair huw.symm]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp he_card
    have hv_sdiff : v ∈ τ.vertices \ {w, u} := by rw [hv_eq]; simp
    have hv_τ : v ∈ τ.vertices := (Finset.mem_sdiff.mp hv_sdiff).1
    have hv_not : v ∉ ({w, u} : Finset _) := (Finset.mem_sdiff.mp hv_sdiff).2
    have hvw : v ≠ w := fun h => hv_not (by simp [h])
    have huv : u ≠ v := fun h => hv_not (by simp [h])
    have hτ_eq : τ.vertices = {w, u, v} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hzw : z = w; exact Or.inl hzw
        by_cases hzu : z = u; exact Or.inr (Or.inl hzu)
        have hz_sd : z ∈ τ.vertices \ {w, u} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzw, hzu]⟩
        rw [hv_eq, Finset.mem_singleton] at hz_sd
        exact Or.inr (Or.inr hz_sd)
      · rintro (rfl | rfl | rfl)
        · exact heτ (by rw [he_verts]; simp)
        · exact heτ (by rw [he_verts]; simp)
        · exact hv_τ
    have hv_link : v ∈ linkVertices K w := (mem_linkVertices_iff K w v).mpr
      ⟨τ, hτ, heτ (by rw [he_verts]; simp), hv_τ, hvw⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv_link, huv, hu, hv_link, τ, hτ, hτ_eq⟩, hτ_eq⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := hS_ne
    obtain ⟨v, hv, _⟩ := h_tau_v τ hτ
    exact Finset.card_pos.mpr ⟨v, hv⟩
  · have h_v_tau : ∀ v ∈ nbrs, ∃ τ ∈ {τ ∈ K.simplices | e.IsFace τ ∧ τ.dim = 2},
        τ.vertices = {w, u, v} := by
      intro v hv
      obtain ⟨hv_link, huv, _, _, τ, hτ, hτ_eq⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, _, _, _, hvw⟩ := (mem_linkVertices_iff K w v).mp hv_link
      have heτ : e.IsFace τ := by
        intro z hz; rw [he_verts] at hz; rw [hτ_eq]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp
        · simp [Finset.mem_singleton.mp hz']
      have hτ_dim : τ.dim = 2 := by
        dsimp [Moise.Simplex.dim]
        rw [hτ_eq, Finset.card_insert_of_notMem (by simp [huw.symm, hvw.symm]),
          Finset.card_pair huv]
      exact ⟨τ, ⟨hτ, heτ, hτ_dim⟩, hτ_eq⟩
    choose f_tau hf_tau_mem hf_tau_eq using h_v_tau
    have hf_inj : Set.InjOn (fun v : EuclideanSpace ℝ (Fin n) =>
        if h : v ∈ nbrs then f_tau v h else e) (nbrs : Set (EuclideanSpace ℝ (Fin n))) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      rw [dif_pos (Finset.mem_coe.mp hv₁), dif_pos (Finset.mem_coe.mp hv₂)] at heq
      have h1 := hf_tau_eq v₁ hv₁
      have h2 := hf_tau_eq v₂ hv₂
      have hset : ({w, u, v₁} : Finset _) = {w, u, v₂} := by rw [← h1, ← h2, heq]
      have hv1_link := (Finset.mem_filter.mp hv₁).1
      have huv1 := (Finset.mem_filter.mp hv₁).2.1
      obtain ⟨_, _, _, _, hv1w⟩ := (mem_linkVertices_iff K w v₁).mp hv1_link
      have hv1_in : v₁ ∈ ({w, u, v₂} : Finset _) := by rw [← hset]; simp
      rcases Finset.mem_insert.mp hv1_in with h | h
      · exact absurd h hv1w
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd h huv1.symm
        · exact Finset.mem_singleton.mp h
    have hncard_le : (nbrs : Set (EuclideanSpace ℝ (Fin n))).ncard ≤
        {τ ∈ K.simplices | e.IsFace τ ∧ τ.dim = 2}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun v => if h : v ∈ nbrs then f_tau v h else e) ?_ hf_inj hS_fin
      intro v hv
      rw [dif_pos (Finset.mem_coe.mp hv)]
      exact hf_tau_mem v hv
    rw [Set.ncard_coe_finset] at hncard_le
    exact hncard_le.trans hS_le

lemma linkEdges_symm {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∀ u v, linkEdges K w u v → linkEdges K w v u := by
  rintro u v ⟨hne, hu, hv, τ, hτ, hτ_eq⟩
  refine ⟨hne.symm, hv, hu, τ, hτ, ?_⟩
  rw [hτ_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma linkEdges_irrefl {n : ℕ} (K : Moise.EuclideanComplex n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∀ u, ¬ linkEdges K w u u := by
  rintro u ⟨hne, _⟩; exact hne rfl

lemma link_connected {n : ℕ} (K : Moise.EuclideanComplex n)
    (hK : Moise.IsTriangulatedManifold 2 K) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ K.vertices) :
    ∀ A : Finset (EuclideanSpace ℝ (Fin n)), A.Nonempty → A ⊂ linkVertices K w →
      ∃ u ∈ A, ∃ v ∈ linkVertices K w \ A, linkEdges K w u v := by
  classical
  intro A hA_ne hA_ss
  by_contra h_no_edge
  push_neg at h_no_edge
  have hw_poly : w ∈ K.polyhedron := by
    obtain ⟨σ, hσ, hwσ⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, subset_convexHull ℝ _ hwσ⟩
  have hconn := (openStar_diff_connected K hK hw hw_poly).isPreconnected
  -- Every simplex σ containing w has σ.vertices.erase w ⊆ A or ⊆ linkVertices K w \ A
  have hσ_split : ∀ σ ∈ K.simplices, w ∈ σ.vertices →
      σ.vertices.erase w ⊆ A ∨ σ.vertices.erase w ⊆ linkVertices K w \ A := by
    intro σ hσ hwσ
    have hdim := Moise.triangulated_manifold2_dim_le_two K hK σ hσ
    have hcard_le : (σ.vertices.erase w).card ≤ 2 := by
      have hcard := σ.nonempty.card_pos
      dsimp [Moise.Simplex.dim] at hdim
      rw [Finset.card_erase_of_mem hwσ]; omega
    rcases (by omega : (σ.vertices.erase w).card = 0 ∨ (σ.vertices.erase w).card = 1 ∨ (σ.vertices.erase w).card = 2) with h0 | h1 | h2
    · left; rw [Finset.card_eq_zero.mp h0]; exact Finset.empty_subset _
    · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_mem : u ∈ σ.vertices.erase w := by rw [hu_eq]; simp
      have hu_link : u ∈ linkVertices K w := (mem_linkVertices_iff K w u).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hu_mem).2, (Finset.mem_erase.mp hu_mem).1⟩
      by_cases huA : u ∈ A
      · left; rw [hu_eq]; exact Finset.singleton_subset_iff.mpr huA
      · right; rw [hu_eq]; exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hu_link, huA⟩)
    · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
      have hu_mem : u ∈ σ.vertices.erase w := by rw [huv_eq]; simp
      have hv_mem : v ∈ σ.vertices.erase w := by rw [huv_eq]; simp
      have hu_link : u ∈ linkVertices K w := (mem_linkVertices_iff K w u).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hu_mem).2, (Finset.mem_erase.mp hu_mem).1⟩
      have hv_link : v ∈ linkVertices K w := (mem_linkVertices_iff K w v).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hv_mem).2, (Finset.mem_erase.mp hv_mem).1⟩
      have hσ_eq : σ.vertices = {w, u, v} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzw : z = w; exact Or.inl hzw
          have hz' : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
          rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hz'
          exact Or.inr hz'
        · rintro (rfl | rfl | rfl)
          · exact hwσ
          · exact (Finset.mem_erase.mp hu_mem).2
          · exact (Finset.mem_erase.mp hv_mem).2
      have he_uv : linkEdges K w u v := ⟨huv, hu_link, hv_link, σ, hσ, hσ_eq⟩
      by_cases huA : u ∈ A
      · have hvA : v ∈ A := by
          by_contra hv_not
          exact h_no_edge u huA v (Finset.mem_sdiff.mpr ⟨hv_link, hv_not⟩) he_uv
        left; rw [huv_eq]; intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact huA
        · exact (Finset.mem_singleton.mp hz') ▸ hvA
      · have hvA : v ∉ A := by
          intro hv_in
          exact h_no_edge v hv_in u (Finset.mem_sdiff.mpr ⟨hu_link, huA⟩) (linkEdges_symm K w u v he_uv)
        right; rw [huv_eq]; intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_sdiff.mpr ⟨hu_link, huA⟩
        · exact (Finset.mem_singleton.mp hz') ▸ Finset.mem_sdiff.mpr ⟨hv_link, hvA⟩
  -- Define two closed subsets in K.polyhedron covering openStar K w \ {⟨w, hw_poly⟩}
  let SA : Set K.polyhedron :=
    ⋃ σ ∈ {σ ∈ (starSimplices_finite K w).toFinset | (σ.vertices.erase w).Nonempty ∧ σ.vertices.erase w ⊆ A},
      {x : K.polyhedron | x.1 ∈ σ.carrier}
  let SB : Set K.polyhedron :=
    ⋃ σ ∈ {σ ∈ (starSimplices_finite K w).toFinset | (σ.vertices.erase w).Nonempty ∧ σ.vertices.erase w ⊆ linkVertices K w \ A},
      {x : K.polyhedron | x.1 ∈ σ.carrier}
  have hSA_closed : IsClosed SA := by
    refine (Finset.finite_toSet _).isClosed_biUnion fun σ _ => ?_
    exact (σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage continuous_subtype_val
  have hSB_closed : IsClosed SB := by
    refine (Finset.finite_toSet _).isClosed_biUnion fun σ _ => ?_
    exact (σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage continuous_subtype_val
  have hsub_union : openStar K w \ {⟨w, hw_poly⟩} ⊆ SA ∪ SB := by
    intro x ⟨hx_star, hx_ne⟩
    obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp x.2
    have hwσ : w ∈ σ.vertices := hx_star σ hσ hxσ
    have hne_er : (σ.vertices.erase w).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hσ_sub : σ.vertices ⊆ {w} := fun z hz => by
        rw [Finset.mem_singleton]
        by_contra hzw
        have : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
        rw [h_empty] at this; exact Finset.notMem_empty z this
      have hxw := convexHull_mono (Finset.coe_subset.mpr hσ_sub) hxσ
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxw
      exact hx_ne (Subtype.ext hxw)
    rcases hσ_split σ hσ hwσ with hA | hB
    · left; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(starSimplices_finite K w).mem_toFinset.mpr ⟨hσ, hwσ⟩, hne_er, hA⟩) hxσ
    · right; exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(starSimplices_finite K w).mem_toFinset.mpr ⟨hσ, hwσ⟩, hne_er, hB⟩) hxσ
  have h_disj : (openStar K w \ {⟨w, hw_poly⟩}) ∩ (SA ∩ SB) = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false, Set.mem_inter_iff, not_and]
    rintro ⟨hx_star, hx_ne⟩ hxA hxB
    obtain ⟨σ₁, hσ₁_mem, hxσ₁⟩ := Set.mem_iUnion₂.mp hxA
    obtain ⟨σ₂, hσ₂_mem, hxσ₂⟩ := Set.mem_iUnion₂.mp hxB
    have hσ₁ := ((starSimplices_finite K w).mem_toFinset.mp (Finset.mem_filter.mp hσ₁_mem).1).1
    have hσ₂ := ((starSimplices_finite K w).mem_toFinset.mp (Finset.mem_filter.mp hσ₂_mem).1).1
    have hA1 := (Finset.mem_filter.mp hσ₁_mem).2.2
    have hB2 := (Finset.mem_filter.mp hσ₂_mem).2.2
    obtain ⟨ρ, hρK, hρ1, hρ2, hρ_car⟩ := K.inter_face hσ₁ hσ₂ ⟨x.1, hxσ₁, hxσ₂⟩
    have hxρ : x.1 ∈ ρ.carrier := hρ_car ▸ ⟨hxσ₁, hxσ₂⟩
    have hwρ : w ∈ ρ.vertices := hx_star ρ hρK hxρ
    have hne_ρ : (ρ.vertices.erase w).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hρ_sub : ρ.vertices ⊆ {w} := fun z hz => by
        rw [Finset.mem_singleton]
        by_contra hzw
        have : z ∈ ρ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
        rw [h_empty] at this; exact Finset.notMem_empty z this
      have hxw := convexHull_mono (Finset.coe_subset.mpr hρ_sub) hxρ
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxw
      exact hx_ne (Subtype.ext hxw)
    obtain ⟨z, hz⟩ := hne_ρ
    have hz1 : z ∈ σ₁.vertices.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hρ1 (Finset.mem_erase.mp hz).2⟩
    have hz2 : z ∈ σ₂.vertices.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, hρ2 (Finset.mem_erase.mp hz).2⟩
    exact (Finset.mem_sdiff.mp (hB2 hz2)).2 (hA1 hz1)
  have hne_A : ((openStar K w \ {⟨w, hw_poly⟩}) ∩ SA).Nonempty := by
    obtain ⟨u, huA⟩ := hA_ne
    have hu_link : u ∈ linkVertices K w := hA_ss.subset huA
    obtain ⟨hm_poly, hm_star, hm_ne⟩ := midpoint_mem_openStar K hu_link
    obtain ⟨e, he_K, he_verts, _⟩ := linkEdge_simplex_exists K hu_link
    obtain ⟨_, _, _, _, huw⟩ := (mem_linkVertices_iff K w u).mp hu_link
    have hwe : w ∈ e.vertices := by rw [he_verts]; simp
    have hue : u ∈ e.vertices := by rw [he_verts]; simp
    have hm_e : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u ∈ e.carrier :=
      (convex_convexHull ℝ (e.vertices : Set (EuclideanSpace ℝ (Fin n))))
        (subset_convexHull ℝ _ hwe) (subset_convexHull ℝ _ hue)
        (by norm_num) (by norm_num) (by norm_num)
    have he_er : e.vertices.erase w = {u} := by
      rw [he_verts]; ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨h ▸ huw, Or.inr h⟩⟩
    refine ⟨⟨_, hm_poly⟩, ⟨hm_star, fun h => hm_ne (congrArg Subtype.val h)⟩, ?_⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(starSimplices_finite K w).mem_toFinset.mpr
      ⟨he_K, hwe⟩, by rw [he_er]; simp, by rw [he_er]; exact Finset.singleton_subset_iff.mpr huA⟩) hm_e
  have hne_B : ((openStar K w \ {⟨w, hw_poly⟩}) ∩ SB).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.mpr hA_ss.not_subset
    have hv_link : v ∈ linkVertices K w := (Finset.mem_sdiff.mp hv).1
    obtain ⟨hm_poly, hm_star, hm_ne⟩ := midpoint_mem_openStar K hv_link
    obtain ⟨e, he_K, he_verts, _⟩ := linkEdge_simplex_exists K hv_link
    obtain ⟨_, _, _, _, hvw⟩ := (mem_linkVertices_iff K w v).mp hv_link
    have hwe : w ∈ e.vertices := by rw [he_verts]; simp
    have hve : v ∈ e.vertices := by rw [he_verts]; simp
    have hm_e : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • v ∈ e.carrier :=
      (convex_convexHull ℝ (e.vertices : Set (EuclideanSpace ℝ (Fin n))))
        (subset_convexHull ℝ _ hwe) (subset_convexHull ℝ _ hve)
        (by norm_num) (by norm_num) (by norm_num)
    have he_er : e.vertices.erase w = {v} := by
      rw [he_verts]; ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨h ▸ hvw, Or.inr h⟩⟩
    refine ⟨⟨_, hm_poly⟩, ⟨hm_star, fun h => hm_ne (congrArg Subtype.val h)⟩, ?_⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(starSimplices_finite K w).mem_toFinset.mpr
      ⟨he_K, hwe⟩, by rw [he_er]; simp, by rw [he_er]; exact Finset.singleton_subset_iff.mpr hv⟩) hm_e
  have h_compl_sub : openStar K w \ {⟨w, hw_poly⟩} ⊆ SBᶜ ∪ SAᶜ := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    have h_empty : x ∈ (openStar K w \ {⟨w, hw_poly⟩}) ∩ (SA ∩ SB) := ⟨hx, hnot.2, hnot.1⟩
    rw [h_disj] at h_empty
    exact h_empty
  have hne_Bc : ((openStar K w \ {⟨w, hw_poly⟩}) ∩ SBᶜ).Nonempty := by
    obtain ⟨x, hx, hxA⟩ := hne_A
    refine ⟨x, hx, fun hxB => ?_⟩
    have h_empty : x ∈ (openStar K w \ {⟨w, hw_poly⟩}) ∩ (SA ∩ SB) := ⟨hx, hxA, hxB⟩
    rw [h_disj] at h_empty
    exact h_empty
  have hne_Ac : ((openStar K w \ {⟨w, hw_poly⟩}) ∩ SAᶜ).Nonempty := by
    obtain ⟨x, hx, hxB⟩ := hne_B
    refine ⟨x, hx, fun hxA => ?_⟩
    have h_empty : x ∈ (openStar K w \ {⟨w, hw_poly⟩}) ∩ (SA ∩ SB) := ⟨hx, hxA, hxB⟩
    rw [h_disj] at h_empty
    exact h_empty
  obtain ⟨x, hx, hxBc, hxAc⟩ := hconn SBᶜ SAᶜ hSB_closed.isOpen_compl hSA_closed.isOpen_compl
    h_compl_sub hne_Bc hne_Ac
  rcases hsub_union hx with hxA | hxB
  · exact hxAc hxA
  · exact hxBc hxB

lemma fanPt_eq_iff {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ fanNumTris k isCycle) (hr₂ : r₂ ≤ fanNumTris k isCycle) :
    fanPt k isCycle r₁ = fanPt k isCycle r₂ ↔
      r₁ = r₂ ∨ (isCycle = true ∧ ((r₁ = 0 ∧ r₂ = k) ∨ (r₁ = k ∧ r₂ = 0))) := by
  have h_mono : ∀ {a b : ℕ}, a < b → fanAngle k isCycle a < fanAngle k isCycle b :=
    fun hab => fanAngle_mono hk isCycle hab
  have h_inj_angle : ∀ {θ₁ θ₂ : ℝ}, 0 ≤ θ₁ → θ₁ < 2 * Real.pi → 0 ≤ θ₂ → θ₂ < 2 * Real.pi →
      mk2 (Real.cos θ₁) (Real.sin θ₁) = mk2 (Real.cos θ₂) (Real.sin θ₂) → θ₁ = θ₂ := by
    intro θ₁ θ₂ h10 h1p h20 h2p heq
    have hc : Real.cos θ₁ = Real.cos θ₂ := by simpa [mk2] using congrArg (fun v => v 0) heq
    have hs : Real.sin θ₁ = Real.sin θ₂ := by simpa [mk2] using congrArg (fun v => v 1) heq
    rcases le_or_gt θ₁ Real.pi with h1pi | h1pi <;> rcases le_or_gt θ₂ Real.pi with h2pi | h2pi
    · exact Real.injOn_cos ⟨h10, h1pi⟩ ⟨h20, h2pi⟩ hc
    · exfalso
      have hs1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h10 h1pi
      have hs2 : Real.sin θ₂ < 0 := by
        have hpos : 0 < Real.sin (θ₂ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      linarith
    · exfalso
      have hs1 : Real.sin θ₁ < 0 := by
        have hpos : 0 < Real.sin (θ₁ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      have hs2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h20 h2pi
      linarith
    · have h1' : 2 * Real.pi - θ₁ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have h2' : 2 * Real.pi - θ₂ ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
      have hc' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
        rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hc
      have heq' := Real.injOn_cos h1' h2' hc'
      linarith
  constructor
  · intro heq
    by_cases h1k : isCycle = true ∧ r₁ = k
    · rcases h1k with ⟨hisc, hr1_k⟩
      by_cases hr20 : r₂ = 0
      · exact Or.inr ⟨hisc, Or.inr ⟨hr1_k, hr20⟩⟩
      · by_cases hr2k : r₂ = k
        · exact Or.inl (hr1_k.trans hr2k.symm)
        · exfalso
          have hr2_lt : r₂ < k := by dsimp [fanNumTris] at hr₂; rw [if_pos hisc] at hr₂; omega
          have h2pi : fanAngle k true k = 2 * Real.pi := by
            dsimp [fanAngle]
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            field_simp
          have h0_eq : fanPt k true 0 = fanPt k true k := by
            simp only [fanPt, h2pi]; simp [fanAngle]
          rw [hisc, hr1_k, ← h0_eq] at heq
          have hlt2 : fanAngle k true r₂ < 2 * Real.pi := by
            rw [← h2pi]; exact fanAngle_mono hk true hr2_lt
          have h_eq_ang := h_inj_angle (fanAngle_nonneg k true 0) (by simp [fanAngle]; linarith [Real.pi_pos])
            (fanAngle_nonneg k true r₂) hlt2 heq
          have h0_ang : fanAngle k true 0 = 0 := by simp [fanAngle]
          have hpos_ang : 0 < fanAngle k true r₂ := by rw [← h0_ang]; exact fanAngle_mono hk true (Nat.pos_of_ne_zero hr20)
          linarith
    · by_cases h2k : isCycle = true ∧ r₂ = k
      · rcases h2k with ⟨hisc, hr2_k⟩
        by_cases hr10 : r₁ = 0
        · exact Or.inr ⟨hisc, Or.inl ⟨hr10, hr2_k⟩⟩
        · exfalso
          have hr1_lt : r₁ < k := lt_of_le_of_ne (by dsimp [fanNumTris] at hr₁; rw [if_pos hisc] at hr₁; exact hr₁) (fun h => h1k ⟨hisc, h⟩)
          have h2pi : fanAngle k true k = 2 * Real.pi := by
            dsimp [fanAngle]
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            field_simp
          have h0_eq : fanPt k true 0 = fanPt k true k := by
            simp only [fanPt, h2pi]; simp [fanAngle]
          rw [hisc, hr2_k, ← h0_eq] at heq
          have hlt1 : fanAngle k true r₁ < 2 * Real.pi := by
            rw [← h2pi]; exact fanAngle_mono hk true hr1_lt
          have h_eq_ang := h_inj_angle (fanAngle_nonneg k true r₁) hlt1 (fanAngle_nonneg k true 0)
            (by simp [fanAngle]; linarith [Real.pi_pos]) heq
          have h0_ang : fanAngle k true 0 = 0 := by simp [fanAngle]
          have hpos_ang : 0 < fanAngle k true r₁ := by rw [← h0_ang]; exact fanAngle_mono hk true (Nat.pos_of_ne_zero hr10)
          linarith
      · have hlt1 : fanAngle k isCycle r₁ < 2 * Real.pi := by
          dsimp [fanNumTris] at hr₁
          split_ifs at hr₁ with hc
          · have hr1_lt : r₁ < k := lt_of_le_of_ne hr₁ (fun h => h1k ⟨hc, h⟩)
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              dsimp [fanAngle]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            rw [hc]; rw [← h2pi]; exact fanAngle_mono hk true hr1_lt
          · have hc' : isCycle = false := Bool.eq_false_iff.mpr hc
            rw [hc']
            exact (fanAngle_le_two_pi hk false hr₁).lt_of_ne (by
              have : fanAngle k false r₁ ≤ Real.pi := by
                dsimp [fanAngle]; split_ifs with h3
                · have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
                    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                    linarith
                  have hr1_le : (r₁ : ℝ) ≤ (k : ℝ) - 1 := by
                    have : r₁ ≤ k - 1 := by omega
                    have : (r₁ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
                    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
                  rw [div_le_iff₀ hk1]; nlinarith [Real.pi_pos]
                · have hr1_le : (r₁ : ℝ) ≤ 1 := by
                    have : r₁ ≤ 1 := by omega
                    exact_mod_cast this
                  nlinarith [Real.pi_pos]
              linarith [Real.pi_pos])
        have hlt2 : fanAngle k isCycle r₂ < 2 * Real.pi := by
          dsimp [fanNumTris] at hr₂
          split_ifs at hr₂ with hc
          · have hr2_lt : r₂ < k := lt_of_le_of_ne hr₂ (fun h => h2k ⟨hc, h⟩)
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              dsimp [fanAngle]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            rw [hc]; rw [← h2pi]; exact fanAngle_mono hk true hr2_lt
          · have hc' : isCycle = false := Bool.eq_false_iff.mpr hc
            rw [hc']
            exact (fanAngle_le_two_pi hk false hr₂).lt_of_ne (by
              have : fanAngle k false r₂ ≤ Real.pi := by
                dsimp [fanAngle]; split_ifs with h3
                · have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
                    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                    linarith
                  have hr2_le : (r₂ : ℝ) ≤ (k : ℝ) - 1 := by
                    have : r₂ ≤ k - 1 := by omega
                    have : (r₂ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
                    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
                  rw [div_le_iff₀ hk1]; nlinarith [Real.pi_pos]
                · have hr2_le : (r₂ : ℝ) ≤ 1 := by
                    have : r₂ ≤ 1 := by omega
                    exact_mod_cast this
                  nlinarith [Real.pi_pos]
              linarith [Real.pi_pos])
        have h_eq_ang := h_inj_angle (fanAngle_nonneg k isCycle r₁) hlt1 (fanAngle_nonneg k isCycle r₂) hlt2 heq
        left
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exact absurd h_eq_ang (h_mono hlt).ne
        · rfl
        · exact absurd h_eq_ang (h_mono hgt).ne'
  · rintro (rfl | ⟨rfl, ⟨rfl, hk2⟩ | ⟨hk1, rfl⟩⟩)
    · rfl
    · have h2pi : fanAngle k true k = 2 * Real.pi := by
        dsimp [fanAngle]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      rw [hk2]; simp only [fanPt, h2pi]; simp [fanAngle]
    · have h2pi : fanAngle k true k = 2 * Real.pi := by
        dsimp [fanAngle]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      rw [hk1]; simp only [fanPt, h2pi]; simp [fanAngle]

lemma link_edge_consecutive {α : Type*} [DecidableEq α]
    (V : Finset α) (E : α → α → Prop) [DecidableRel E]
    (hE_symm : ∀ u v, E u v → E v u) (hE_irrefl : ∀ u, ¬ E u u)
    (hdeg : ∀ u ∈ V, (V.filter (E u)).card ≤ 2)
    (L : List α) (isCycle : Bool)
    (hL_nodup : L.Nodup) (hL_sub : ∀ u ∈ L, u ∈ V)
    (hlen : 2 ≤ L.length) (hchain : L.IsChain E)
    (hcyc_edge : if isCycle then 3 ≤ L.length ∧ E (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen))
      else L.length = 2 ∨ ¬ E (L.getLast (by intro h; simp [h] at hlen)) (L.head (by intro h; simp [h] at hlen)))
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (hab : E L[a] L[b]) :
    ∃ j, ∃ (hj : j < fanNumTris L.length isCycle),
      have hjL : j < L.length := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
      have hj1L : (j + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      (L[a] = L[j]'hjL ∧ L[b] = L[(j + 1) % L.length]'hj1L) ∨
      (L[b] = L[j]'hjL ∧ L[a] = L[(j + 1) % L.length]'hj1L) := by
  classical
  have hchain_idx : ∀ j, (hj : j + 1 < L.length) → E L[j] L[j + 1] :=
    fun j hj => List.isChain_iff_getElem.mp hchain j hj
  have h_adj : (b = a + 1 ∨ a = b + 1) ∨
      ((a = 0 ∧ b = L.length - 1) ∨ (b = 0 ∧ a = L.length - 1)) := by
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨⟨hba1, hab1⟩, hnot_ends⟩
    have h3_mid : ∀ x (hx0 : 0 < x) (hx1 : x + 1 < L.length) y (hy : y < L.length),
        y ≠ x - 1 → y ≠ x + 1 → E L[x] L[y] → False := by
      intro x hx0 hx1 y hy hy1 hy2 hxy
      have hcard : ({L[x - 1], L[x + 1], L[y]} : Finset α).card ≤ (V.filter (E L[x])).card := by
        refine Finset.card_le_card ?_
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · have h_prev := hE_symm _ _ (hchain_idx (x - 1) (by omega))
          have h_prev' : E L[x] L[x - 1] := by convert h_prev; omega
          exact Finset.mem_filter.mpr ⟨hL_sub _ (List.getElem_mem _), h_prev'⟩
        · exact Finset.mem_filter.mpr ⟨hL_sub _ (List.getElem_mem _), hchain_idx x hx1⟩
        · exact Finset.mem_filter.mpr ⟨hL_sub _ (List.getElem_mem _), hxy⟩
      have hne12 : L[x - 1] ≠ L[x + 1] := fun heq => by
        have hidx := Fin.ext_iff.mp (List.nodup_iff_injective_getElem.mp hL_nodup
          (a₁ := ⟨x - 1, by omega⟩) (a₂ := ⟨x + 1, hx1⟩) heq)
        dsimp at hidx; omega
      have hy_ne_x : y ≠ x := fun heq => by subst heq; exact hE_irrefl _ hxy
      have hne13 : L[x - 1] ≠ L[y] := fun heq => by
        have hidx := Fin.ext_iff.mp (List.nodup_iff_injective_getElem.mp hL_nodup
          (a₁ := ⟨x - 1, by omega⟩) (a₂ := ⟨y, hy⟩) heq)
        dsimp at hidx; exact hy1 hidx.symm
      have hne23 : L[x + 1] ≠ L[y] := fun heq => by
        have hidx := Fin.ext_iff.mp (List.nodup_iff_injective_getElem.mp hL_nodup
          (a₁ := ⟨x + 1, hx1⟩) (a₂ := ⟨y, hy⟩) heq)
        dsimp at hidx; exact hy2 hidx.symm
      have h3 : ({L[x - 1], L[x + 1], L[y]} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      have := hdeg L[x] (hL_sub _ (List.getElem_mem _))
      omega
    by_cases ha_mid : 0 < a ∧ a + 1 < L.length
    · exact h3_mid a ha_mid.1 ha_mid.2 b hb (by omega) (by omega) hab
    · by_cases hb_mid : 0 < b ∧ b + 1 < L.length
      · exact h3_mid b hb_mid.1 hb_mid.2 a ha (by omega) (by omega) (hE_symm _ _ hab)
      · have ha_end : a = 0 ∨ a = L.length - 1 := by omega
        have hb_end : b = 0 ∨ b = L.length - 1 := by omega
        rcases ha_end with rfl | rfl <;> rcases hb_end with rfl | rfl
        · exact hE_irrefl _ hab
        · simp_all
        · simp_all
        · exact hE_irrefl _ hab
  rcases h_adj with (rfl | rfl) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · refine ⟨a, ?_, Or.inl ⟨rfl, by congr 1; rw [Nat.mod_eq_of_lt hb]⟩⟩
    dsimp [fanNumTris]; split_ifs <;> omega
  · refine ⟨b, ?_, Or.inr ⟨rfl, by congr 1; rw [Nat.mod_eq_of_lt ha]⟩⟩
    dsimp [fanNumTris]; split_ifs <;> omega
  · cases hc : isCycle
    · rw [hc] at hcyc_edge; simp only [Bool.false_eq_true, ↓reduceIte] at hcyc_edge
      rcases hcyc_edge with hlen2 | hno
      · refine ⟨0, ?_, Or.inl ⟨rfl, ?_⟩⟩
        · dsimp [fanNumTris]; omega
        · congr 1; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · exfalso
        have hhead : L.head (by intro h; simp [h] at hlen) = L[0] := List.head_eq_getElem_zero _
        have hlast : L.getLast (by intro h; simp [h] at hlen) = L[L.length - 1] := List.getLast_eq_getElem _
        rw [hhead, hlast] at hno
        exact hno (hE_symm _ _ hab)
    · refine ⟨L.length - 1, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · dsimp [fanNumTris]; omega
      · congr 1; rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
  · cases hc : isCycle
    · rw [hc] at hcyc_edge; simp only [Bool.false_eq_true, ↓reduceIte] at hcyc_edge
      rcases hcyc_edge with hlen2 | hno
      · refine ⟨0, ?_, Or.inr ⟨rfl, ?_⟩⟩
        · dsimp [fanNumTris]; omega
        · congr 1; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · exfalso
        have hhead : L.head (by intro h; simp [h] at hlen) = L[0] := List.head_eq_getElem_zero _
        have hlast : L.getLast (by intro h; simp [h] at hlen) = L[L.length - 1] := List.getLast_eq_getElem _
        rw [hhead, hlast] at hno
        exact hno hab
    · refine ⟨L.length - 1, ?_, Or.inl ⟨rfl, ?_⟩⟩
      · dsimp [fanNumTris]; omega
      · congr 1; rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]

open Classical in
lemma affineMap_eqOn_convexHull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →ᵃ[ℝ] F) (S : Set E)
    (hS : ∀ x ∈ S, A x = B x) {y : E} (hy : y ∈ convexHull ℝ S) : A y = B y := by
  have hconv : Convex ℝ {z : E | A z = B z} := by
    intro x₁ hx₁ x₂ hx₂ a b _ _ hab
    simp only [Set.mem_setOf_eq] at hx₁ hx₂ ⊢
    have hcomb : a • x₁ + b • x₂ = (b • (x₂ - x₁)) +ᵥ x₁ := by
      have ha : a = 1 - b := by linarith
      rw [ha, vadd_eq_add]; module
    rw [hcomb, A.map_vadd, B.map_vadd]
    simp only [vadd_eq_add, hx₁, hx₂]
    congr 1
    have hv1 := A.map_vadd x₁ (x₂ - x₁)
    have hv2 := B.map_vadd x₁ (x₂ - x₁)
    have hx21 : (x₂ - x₁) +ᵥ x₁ = x₂ := by simp [vadd_eq_add]
    rw [hx21] at hv1 hv2
    rw [hx₁] at hv1
    rw [← hx₂] at hv2
    have hlin_eq : A.linear (x₂ - x₁) = B.linear (x₂ - x₁) := by
      have := hv1.symm.trans hv2
      simp only [vadd_eq_add] at this
      exact add_right_cancel this
    simp only [map_smul, hlin_eq]
  exact convexHull_min hS hconv hy

open Classical in
lemma vertex_star_pl_chart {n : ℕ} (K : Moise.EuclideanComplex n)
    (hK : Moise.IsTriangulatedManifold 2 K) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ K.vertices) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (isCycle : Bool) (hcyc : isCycle = true → 3 ≤ k)
      (Φ : (planarFan hk isCycle hcyc).polyhedron ≃ₜ
        {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier}),
      (∀ h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (planarFan hk isCycle hcyc).polyhedron,
        (Φ ⟨0, h0⟩).1.1 = w) ∧
      (∀ y : (planarFan hk isCycle hcyc).polyhedron,
        (Φ y).1 ∈ openStar K w ↔
          ∀ j < fanNumTris k isCycle,
            y.1 ∉ convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ j < fanNumTris k isCycle, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ y : (planarFan hk isCycle hcyc).polyhedron,
          y.1 ∈ (fanTri hk isCycle hcyc j).carrier → (Φ y).1.1 = A y.1) ∧
      (∀ σ ∈ K.simplices, w ∈ σ.vertices →
        ∃ j < fanNumTris k isCycle, ∃ B : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
          ∀ x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier},
            x.1.1 ∈ σ.carrier → (Φ.symm x).1 = B x.1.1) := by
  obtain ⟨L, isCycle, hL_nodup, hL_sub, hL_sup, hlen, hchain, hcyc_edge⟩ :=
    connected_deg12_cycle_or_path (linkVertices K w) (linkVertices_nonempty K hK hw)
      (linkEdges K w) (linkEdges_symm K w) (linkEdges_irrefl K w)
      (fun _ _ ⟨_, hu, hv, _⟩ => ⟨hu, hv⟩) (link_deg_one_or_two K hK w) (link_connected K hK hw)
  let k := L.length
  have hk : 2 ≤ k := hlen
  have hcyc : isCycle = true → 3 ≤ k := fun hc => by rw [hc] at hcyc_edge; exact hcyc_edge.1
  have hedge_j : ∀ j, (hj : j < fanNumTris k isCycle) →
      have hjL : j < L.length := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
      have hj1L : (j + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      linkEdges K w (L[j]'hjL) (L[(j + 1) % L.length]'hj1L) := by
    intro j hj
    have hjL : j < L.length := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
    by_cases hj1 : j + 1 < L.length
    · have hch := List.isChain_iff_getElem.mp hchain j hj1
      convert hch using 2; exact Nat.mod_eq_of_lt hj1
    · have hj_last : j = L.length - 1 := by omega
      have hisc : isCycle = true := by
        by_contra hnot
        have hc : isCycle = false := Bool.eq_false_iff.mpr hnot
        dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
      rw [hisc] at hcyc_edge
      have hlast_edge := hcyc_edge.2
      have hhead : L.head (by intro h; simp [h] at hlen) = L[0]'(by omega) := List.head_eq_getElem_zero _
      have hlast : L.getLast (by intro h; simp [h] at hlen) = L[L.length - 1]'(by omega) := List.getLast_eq_getElem _
      rw [hhead, hlast] at hlast_edge
      have h1 : L[j]'hjL = L[L.length - 1]'(by omega) := by congr 1
      have h2 : L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
        congr 1; rw [hj_last, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      convert hlast_edge using 2
  have hτ_ex : ∀ j (hj : j < fanNumTris k isCycle),
      ∃ τ ∈ K.simplices, τ.vertices =
        {w, L[j]'(lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)),
            L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))} := by
    intro j hj
    obtain ⟨_, _, _, τ, hτ, hτ_v⟩ := hedge_j j hj
    exact ⟨τ, hτ, hτ_v⟩
  choose τ_j hτ_j_K hτ_j_verts using hτ_ex
  let vMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin n) := fun z =>
    if z = 0 then w
    else if h : ∃ r : ℕ, ∃ (hr : r < k), z = fanPt k isCycle r then
      L[Classical.choose h]'(Classical.choose_spec h).1
    else w
  have hvMap0 : vMap 0 = w := if_pos rfl
  have hvMap_pt : ∀ r (hr : r < k), vMap (fanPt k isCycle r) = L[r]'hr := by
    intro r hr
    have hne0 : fanPt k isCycle r ≠ 0 := fun h => by
      have := congrArg norm h; rw [fanPt_norm, norm_zero] at this; norm_num at this
    dsimp only [vMap]
    split_ifs with h0 hex
    · exact absurd h0 hne0
    · have hspec := Classical.choose_spec hex
      have hr1_le : r ≤ fanNumTris k isCycle := by
        dsimp [fanNumTris]; split_ifs <;> omega
      have hlt_k : Classical.choose hex < k := hspec.1
      have hr2_le : Classical.choose hex ≤ fanNumTris k isCycle := by
        dsimp [fanNumTris]; split_ifs <;> omega
      have heq := (fanPt_eq_iff hk isCycle hr1_le hr2_le).mp hspec.2
      rcases heq with heq_r | ⟨_, ⟨hr0, hk2⟩ | ⟨hk1, hr0⟩⟩
      · congr 1; exact heq_r.symm
      · omega
      · omega
    · exact absurd ⟨r, hr, rfl⟩ hex
  have hvMap_pt_succ : ∀ j (hj : j < fanNumTris k isCycle),
      vMap (fanPt k isCycle (j + 1)) = L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    by_cases hj1 : j + 1 < k
    · rw [hvMap_pt (j + 1) hj1]; congr 1; exact (Nat.mod_eq_of_lt hj1).symm
    · have hisc : isCycle = true := by
        by_contra hnot; dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
      have hjk : j + 1 = k := by dsimp [fanNumTris] at hj; rw [if_pos hisc] at hj; omega
      have h2pi : fanAngle k true k = 2 * Real.pi := by
        simp only [fanAngle, ↓reduceIte]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp
      have hpt_eq : fanPt k isCycle (j + 1) = fanPt k isCycle 0 := by
        rw [hjk, hisc]; simp only [fanPt, h2pi]; simp [fanAngle]
      rw [hpt_eq, hvMap_pt 0 (by omega)]
      congr 1; rw [hjk, Nat.mod_self]
  have hA_ex : ∀ j (hj : j < fanNumTris k isCycle),
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ v ∈ (fanTri hk isCycle hcyc j).vertices, A v = vMap v := by
    intro j _
    obtain ⟨A, hA⟩ := simplex_affine_extension (fanTri hk isCycle hcyc j) (fun v => vMap v.1)
    exact ⟨A, fun v hv => hA ⟨v, hv⟩⟩
  choose A_j hA_j using hA_ex
  have hA_agree : ∀ j₁ (hj₁ : j₁ < fanNumTris k isCycle) j₂ (hj₂ : j₂ < fanNumTris k isCycle)
      {y : EuclideanSpace ℝ (Fin 2)},
      y ∈ (fanTri hk isCycle hcyc j₁).carrier → y ∈ (fanTri hk isCycle hcyc j₂).carrier →
      A_j j₁ hj₁ y = A_j j₂ hj₂ y := by
    intro j₁ hj₁ j₂ hj₂ y hy₁ hy₂
    obtain ⟨ρ, _, hρ₁, hρ₂, hρ_car⟩ := planarFan_inter_face hk isCycle hcyc
      ⟨j₁, hj₁, fun _ h => h⟩ ⟨j₂, hj₂, fun _ h => h⟩ ⟨y, hy₁, hy₂⟩
    have hyρ : y ∈ ρ.carrier := hρ_car ▸ ⟨hy₁, hy₂⟩
    exact affineMap_eqOn_convexHull (A_j j₁ hj₁) (A_j j₂ hj₂) ↑ρ.vertices
      (fun v hv => (hA_j j₁ hj₁ v (hρ₁ hv)).trans (hA_j j₂ hj₂ v (hρ₂ hv)).symm) hyρ
  -- Inverse map uMap on vertices of τ_j
  let uMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) := fun x =>
    if x = w then 0
    else if h : ∃ r : ℕ, ∃ (hr : r < k), x = L[r]'hr then
      fanPt k isCycle (Classical.choose h)
    else 0
  have huMap_w : uMap w = 0 := if_pos rfl
  have huMap_L : ∀ r (hr : r < k), uMap (L[r]'hr) = fanPt k isCycle r := by
    intro r hr
    have hmem_link : L[r]'hr ∈ linkVertices K w := hL_sub _ (List.getElem_mem _)
    obtain ⟨_, _, _, _, hne_w⟩ := (mem_linkVertices_iff K w (L[r]'hr)).mp hmem_link
    dsimp only [uMap]
    split_ifs with hw_eq hex
    · exact absurd hw_eq hne_w
    · have hspec := Classical.choose_spec hex
      have hidx := Fin.ext_iff.mp (List.nodup_iff_injective_getElem.mp hL_nodup
        (a₁ := ⟨r, hr⟩) (a₂ := ⟨Classical.choose hex, hspec.1⟩) hspec.2)
      dsimp at hidx; congr 1; exact hidx.symm
    · exact absurd ⟨r, hr, rfl⟩ hex
  have hB_ex : ∀ j (hj : j < fanNumTris k isCycle),
      ∃ B : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ v ∈ (τ_j j hj).vertices, B v = uMap v := by
    intro j hj
    obtain ⟨B, hB⟩ := simplex_affine_extension (τ_j j hj) (fun v => uMap v.1)
    exact ⟨B, fun v hv => hB ⟨v, hv⟩⟩
  choose B_j hB_j using hB_ex
  have hB_agree : ∀ j₁ (hj₁ : j₁ < fanNumTris k isCycle) j₂ (hj₂ : j₂ < fanNumTris k isCycle)
      {x : EuclideanSpace ℝ (Fin n)},
      x ∈ (τ_j j₁ hj₁).carrier → x ∈ (τ_j j₂ hj₂).carrier →
      B_j j₁ hj₁ x = B_j j₂ hj₂ x := by
    intro j₁ hj₁ j₂ hj₂ x hx₁ hx₂
    obtain ⟨ρ, _, hρ₁, hρ₂, hρ_car⟩ := K.inter_face (hτ_j_K j₁ hj₁) (hτ_j_K j₂ hj₂) ⟨x, hx₁, hx₂⟩
    have hxρ : x ∈ ρ.carrier := hρ_car ▸ ⟨hx₁, hx₂⟩
    exact affineMap_eqOn_convexHull (B_j j₁ hj₁) (B_j j₂ hj₂) ↑ρ.vertices
      (fun v hv => (hB_j j₁ hj₁ v (hρ₁ hv)).trans (hB_j j₂ hj₂ v (hρ₂ hv)).symm) hxρ
  -- Show A_j maps (fanTri j).carrier into (τ_j j).carrier and B_j maps (τ_j j).carrier into (fanTri j).carrier
  have hA_maps : ∀ j (hj : j < fanNumTris k isCycle) {y : EuclideanSpace ℝ (Fin 2)},
      y ∈ (fanTri hk isCycle hcyc j).carrier → A_j j hj y ∈ (τ_j j hj).carrier := by
    intro j hj y hy
    have hsub : ⇑(A_j j hj) '' (fanTri hk isCycle hcyc j).carrier ⊆ (τ_j j hj).carrier := by
      dsimp only [Moise.Simplex.carrier]
      rw [(A_j j hj).image_convexHull]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨v, hv, rfl⟩
      have hv_fin : v ∈ (fanTri hk isCycle hcyc j).vertices := Finset.mem_coe.mp hv
      rw [hA_j j hj v hv_fin]
      have hv' := hv_fin
      dsimp [fanTri] at hv'
      rw [hτ_j_verts j hj]
      rcases Finset.mem_insert.mp hv' with rfl | hv''
      · rw [hvMap0]; exact subset_convexHull ℝ _ (by simp)
      · rcases Finset.mem_insert.mp hv'' with rfl | hv'''
        · have hjL : j < k := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
          rw [hvMap_pt j hjL]; exact subset_convexHull ℝ _ (by simp)
        · rw [Finset.mem_singleton.mp hv''', hvMap_pt_succ j hj]; exact subset_convexHull ℝ _ (by simp)
    exact hsub ⟨y, hy, rfl⟩
  have hB_maps : ∀ j (hj : j < fanNumTris k isCycle) {x : EuclideanSpace ℝ (Fin n)},
      x ∈ (τ_j j hj).carrier → B_j j hj x ∈ (fanTri hk isCycle hcyc j).carrier := by
    intro j hj x hx
    have hsub : ⇑(B_j j hj) '' (τ_j j hj).carrier ⊆ (fanTri hk isCycle hcyc j).carrier := by
      dsimp only [Moise.Simplex.carrier]
      rw [(B_j j hj).image_convexHull]
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨v, hv, rfl⟩
      have hv_fin : v ∈ (τ_j j hj).vertices := Finset.mem_coe.mp hv
      have hv' := hv_fin
      rw [hB_j j hj v hv_fin]
      rw [hτ_j_verts j hj] at hv'
      rcases Finset.mem_insert.mp hv' with hvw | hv1
      · rw [hvw, huMap_w]; exact subset_convexHull ℝ _ (by simp [fanTri])
      · rcases Finset.mem_insert.mp hv1 with hvj | hvj1
        · have hjL : j < k := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
          rw [hvj, huMap_L j hjL]; exact subset_convexHull ℝ _ (by simp [fanTri])
        · rw [Finset.mem_singleton.mp hvj1, huMap_L ((j + 1) % L.length) (Nat.mod_lt _ (by omega))]
          by_cases hj1 : j + 1 < k
          · have heq : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hj1
            have hpt : fanPt k isCycle ((j + 1) % L.length) = fanPt k isCycle (j + 1) := by rw [heq]
            rw [hpt]; exact subset_convexHull ℝ _ (by simp [fanTri])
          · have hisc : isCycle = true := by
              by_contra hnot; dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
            have hjk : j + 1 = k := by dsimp [fanNumTris] at hj; rw [if_pos hisc] at hj; omega
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            have hpt : fanPt k isCycle ((j + 1) % L.length) = fanPt k isCycle (j + 1) := by
              rw [hjk, Nat.mod_self, hisc]; simp only [fanPt, h2pi]; simp [fanAngle]
            rw [hpt]; exact subset_convexHull ℝ _ (by simp [fanTri])
    exact hsub ⟨x, hx, rfl⟩
  have hBA_id : ∀ j (hj : j < fanNumTris k isCycle) {y : EuclideanSpace ℝ (Fin 2)},
      y ∈ (fanTri hk isCycle hcyc j).carrier → B_j j hj (A_j j hj y) = y := by
    intro j hj y hy
    have hcomp : B_j j hj (A_j j hj y) = (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y := by
      refine affineMap_eqOn_convexHull ((B_j j hj).comp (A_j j hj)) (AffineMap.id ℝ _) _ (fun v hv => ?_) hy
      dsimp only [AffineMap.comp_apply, AffineMap.id_apply]
      have hv_τ : vMap v ∈ (τ_j j hj).vertices := by
        dsimp [fanTri] at hv; rw [hτ_j_verts j hj]
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [hvMap0]; simp
        · rcases Finset.mem_insert.mp hv' with rfl | hv''
          · rw [hvMap_pt j (lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega))]; simp
          · rw [Finset.mem_singleton.mp hv'', hvMap_pt_succ j hj]; simp
      rw [hA_j j hj v hv, hB_j j hj (vMap v) hv_τ]
      dsimp [fanTri] at hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [hvMap0, huMap_w]
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · have hjL : j < k := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
          rw [hvMap_pt j hjL, huMap_L j hjL]
        · rw [Finset.mem_singleton.mp hv'', hvMap_pt_succ j hj, huMap_L ((j + 1) % L.length) (Nat.mod_lt _ (by omega))]
          by_cases hj1 : j + 1 < k
          · rw [Nat.mod_eq_of_lt hj1]
          · have hisc : isCycle = true := by
              by_contra hnot; dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
            have hjk : j + 1 = k := by dsimp [fanNumTris] at hj; rw [if_pos hisc] at hj; omega
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            rw [Nat.mod_eq_zero_of_dvd (by rw [hjk]), hisc]
            have hpt : fanPt k true 0 = fanPt k true (j + 1) := by
              rw [hjk]; simp only [fanPt, h2pi]; simp [fanAngle]
            exact hpt
    exact hcomp
  have hAB_id : ∀ j (hj : j < fanNumTris k isCycle) {x : EuclideanSpace ℝ (Fin n)},
      x ∈ (τ_j j hj).carrier → A_j j hj (B_j j hj x) = x := by
    intro j hj x hx
    have hcomp : A_j j hj (B_j j hj x) = (AffineMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
      refine affineMap_eqOn_convexHull ((A_j j hj).comp (B_j j hj)) (AffineMap.id ℝ _) _ (fun v hv => ?_) hx
      dsimp only [AffineMap.comp_apply, AffineMap.id_apply]
      have hv' := hv; rw [hτ_j_verts j hj] at hv'
      rcases Finset.mem_insert.mp hv' with hvw | hv''
      · rw [hvw] at hv; rw [hvw, hB_j j hj w hv, huMap_w, hA_j j hj 0 (by simp [fanTri]), hvMap0]
      · rcases Finset.mem_insert.mp hv'' with rfl | hv'''
        · have hjL : j < k := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
          rw [hB_j j hj _ hv, huMap_L j hjL, hA_j j hj _ (by simp [fanTri]), hvMap_pt j hjL]
        · rw [Finset.mem_singleton.mp hv'''] at hv ⊢
          rw [hB_j j hj _ hv, huMap_L ((j + 1) % L.length) (Nat.mod_lt _ (by omega))]
          by_cases hj1 : j + 1 < k
          · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hj1
            have h_pt : fanPt k isCycle ((j + 1) % L.length) = fanPt k isCycle (j + 1) := by rw [hmod]
            rw [h_pt, hA_j j hj (fanPt k isCycle (j + 1)) (by simp [fanTri]), hvMap_pt (j + 1) hj1]
            congr 1; exact hmod.symm
          · have hisc : isCycle = true := by
              by_contra hnot; dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
            have hjk : j + 1 = k := by dsimp [fanNumTris] at hj; rw [if_pos hisc] at hj; omega
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            have hpt : fanPt k isCycle ((j + 1) % L.length) = fanPt k isCycle (j + 1) := by
              rw [hjk, Nat.mod_self, hisc]; simp only [fanPt, h2pi]; simp [fanAngle]
            rw [hpt, hA_j j hj _ (by simp [fanTri]), hvMap_pt_succ j hj]
    exact hcomp
  -- Every simplex σ containing w is a face of some τ_j
  have hσ_in_τ : ∀ σ ∈ K.simplices, w ∈ σ.vertices → ∃ j, ∃ (hj : j < fanNumTris k isCycle), σ.IsFace (τ_j j hj) := by
    intro σ hσ hwσ
    have hdim := Moise.triangulated_manifold2_dim_le_two K hK σ hσ
    have hcard_le : (σ.vertices.erase w).card ≤ 2 := by
      have := σ.nonempty.card_pos; dsimp [Moise.Simplex.dim] at hdim
      rw [Finset.card_erase_of_mem hwσ]; omega
    rcases (by omega : (σ.vertices.erase w).card = 0 ∨ (σ.vertices.erase w).card = 1 ∨ (σ.vertices.erase w).card = 2) with h0 | h1 | h2
    · refine ⟨0, by dsimp [fanNumTris]; split_ifs <;> omega, fun z hz => ?_⟩
      by_contra hzw_not
      have hzw : z ≠ w := fun h => hzw_not (by rw [h, hτ_j_verts]; simp)
      have hz_er : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
      rw [Finset.card_eq_zero.mp h0] at hz_er; exact Finset.notMem_empty z hz_er
    · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_er : u ∈ σ.vertices.erase w := by rw [hu_eq]; simp
      have hu_link : u ∈ linkVertices K w := (mem_linkVertices_iff K w u).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hu_er).2, (Finset.mem_erase.mp hu_er).1⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (hL_sup u hu_link)
      by_cases hr_tri : r < fanNumTris k isCycle
      · refine ⟨r, hr_tri, fun z hz => ?_⟩
        by_cases hzw : z = w
        · rw [hzw, hτ_j_verts]; simp
        · have hz_er : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
          rw [hu_eq, Finset.mem_singleton] at hz_er
          rw [hz_er, hτ_j_verts]; simp
      · have hisc : isCycle = false := by
          by_contra hnot; dsimp [fanNumTris] at hr_tri; rw [if_pos (Bool.eq_true_of_not_eq_false (fun h => hnot (by simp [h])))] at hr_tri; omega
        have hr_last : r = k - 1 := by dsimp [fanNumTris] at hr_tri; rw [if_neg (by simp [hisc])] at hr_tri; omega
        have hj0 : k - 2 < fanNumTris k isCycle := by dsimp [fanNumTris]; rw [if_neg (by simp [hisc])]; omega
        refine ⟨k - 2, hj0, fun z hz => ?_⟩
        by_cases hzw : z = w
        · rw [hzw, hτ_j_verts]; simp
        · have hz_er : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
          rw [hu_eq, Finset.mem_singleton] at hz_er
          rw [hz_er, hτ_j_verts]
          have hmod : (k - 2 + 1) % L.length = k - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have heq_L : L[r]'hr = L[(k - 2 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1; omega
          rw [heq_L]; simp
    · obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp h2
      have hu_er : u ∈ σ.vertices.erase w := by rw [huv_eq]; simp
      have hv_er : v ∈ σ.vertices.erase w := by rw [huv_eq]; simp
      have hu_link : u ∈ linkVertices K w := (mem_linkVertices_iff K w u).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hu_er).2, (Finset.mem_erase.mp hu_er).1⟩
      have hv_link : v ∈ linkVertices K w := (mem_linkVertices_iff K w v).mpr
        ⟨σ, hσ, hwσ, (Finset.mem_erase.mp hv_er).2, (Finset.mem_erase.mp hv_er).1⟩
      have hσ_verts : σ.vertices = {w, u, v} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzw : z = w; exact Or.inl hzw
          have hz_er : z ∈ σ.vertices.erase w := Finset.mem_erase.mpr ⟨hzw, hz⟩
          rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hz_er; exact Or.inr hz_er
        · rintro (rfl | rfl | rfl)
          · exact hwσ
          · exact (Finset.mem_erase.mp hu_er).2
          · exact (Finset.mem_erase.mp hv_er).2
      have hedge_uv : linkEdges K w u v := ⟨huv, hu_link, hv_link, σ, hσ, hσ_verts⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp (hL_sup u hu_link)
      obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (hL_sup v hv_link)
      obtain ⟨j, hj, hconsec⟩ := link_edge_consecutive (linkVertices K w) (linkEdges K w)
        (linkEdges_symm K w) (linkEdges_irrefl K w) (fun z hz => (link_deg_one_or_two K hK w z hz).2)
        L isCycle hL_nodup hL_sub hlen hchain hcyc_edge ha hb hedge_uv
      refine ⟨j, hj, fun z hz => ?_⟩
      rw [hσ_verts] at hz; rw [hτ_j_verts j hj]
      rcases hconsec with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · rw [ha_eq]; simp
          · rw [Finset.mem_singleton.mp hz'', hb_eq]; simp
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · rw [ha_eq]; simp
          · rw [Finset.mem_singleton.mp hz'', hb_eq]; simp
  -- Every point in planarFan.polyhedron lies in some fanTri j
  have hy_in_tri : ∀ y : (planarFan hk isCycle hcyc).polyhedron,
      ∃ j, ∃ (hj : j < fanNumTris k isCycle), y.1 ∈ (fanTri hk isCycle hcyc j).carrier := by
    intro y
    obtain ⟨σ, ⟨j, hj, hσ⟩, hyσ⟩ := Set.mem_iUnion₂.mp y.2
    exact ⟨j, hj, convexHull_mono (Finset.coe_subset.mpr hσ) hyσ⟩
  -- Every point in closedStar K w lies in some τ_j
  have hx_in_τ : ∀ x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier},
      ∃ j, ∃ (hj : j < fanNumTris k isCycle), x.1.1 ∈ (τ_j j hj).carrier := by
    rintro ⟨x, σ, hσ, hwσ, hxσ⟩
    obtain ⟨j, hj, hface⟩ := hσ_in_τ σ hσ hwσ
    exact ⟨j, hj, convexHull_mono (Finset.coe_subset.mpr hface) hxσ⟩
  -- Define Φ_toFun and Φ_invFun
  let Φ_toFun : (planarFan hk isCycle hcyc).polyhedron →
      {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} := fun y =>
    let j := Classical.choose (hy_in_tri y)
    let hj : j < fanNumTris k isCycle := (Classical.choose_spec (hy_in_tri y)).1
    let hyj : y.1 ∈ (fanTri hk isCycle hcyc j).carrier := (Classical.choose_spec (hy_in_tri y)).2
    have hA_τ := hA_maps j hj hyj
    ⟨⟨A_j j hj y.1, Set.mem_iUnion₂.mpr ⟨τ_j j hj, hτ_j_K j hj, hA_τ⟩⟩,
      τ_j j hj, hτ_j_K j hj, by rw [hτ_j_verts]; simp, hA_τ⟩
  let Φ_invFun : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} →
      (planarFan hk isCycle hcyc).polyhedron := fun x =>
    let j := Classical.choose (hx_in_τ x)
    let hj : j < fanNumTris k isCycle := (Classical.choose_spec (hx_in_τ x)).1
    let hxj : x.1.1 ∈ (τ_j j hj).carrier := (Classical.choose_spec (hx_in_τ x)).2
    have hB_tri := hB_maps j hj hxj
    ⟨B_j j hj x.1.1, Set.mem_iUnion₂.mpr ⟨fanTri hk isCycle hcyc j, ⟨j, hj, fun _ h => h⟩, hB_tri⟩⟩
  have hΦ_to_eq : ∀ (y : (planarFan hk isCycle hcyc).polyhedron) j (hj : j < fanNumTris k isCycle),
      y.1 ∈ (fanTri hk isCycle hcyc j).carrier → (Φ_toFun y).1.1 = A_j j hj y.1 := by
    intro y j hj hyj
    exact hA_agree _ (Classical.choose_spec (hy_in_tri y)).1 j hj (Classical.choose_spec (hy_in_tri y)).2 hyj
  have hΦ_inv_eq : ∀ (x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier})
      j (hj : j < fanNumTris k isCycle),
      x.1.1 ∈ (τ_j j hj).carrier → (Φ_invFun x).1 = B_j j hj x.1.1 := by
    intro x j hj hxj
    exact hB_agree _ (Classical.choose_spec (hx_in_τ x)).1 j hj (Classical.choose_spec (hx_in_τ x)).2 hxj
  have h_left_inv : Function.LeftInverse Φ_invFun Φ_toFun := by
    intro y
    obtain ⟨j, hj, hyj⟩ := hy_in_tri y
    have hx_eq : (Φ_toFun y).1.1 = A_j j hj y.1 := hΦ_to_eq y j hj hyj
    have hx_τ : (Φ_toFun y).1.1 ∈ (τ_j j hj).carrier := hx_eq ▸ hA_maps j hj hyj
    apply Subtype.ext
    rw [hΦ_inv_eq (Φ_toFun y) j hj hx_τ, hx_eq, hBA_id j hj hyj]
  have h_right_inv : Function.RightInverse Φ_invFun Φ_toFun := by
    intro x
    obtain ⟨j, hj, hxj⟩ := hx_in_τ x
    have hy_eq : (Φ_invFun x).1 = B_j j hj x.1.1 := hΦ_inv_eq x j hj hxj
    have hy_tri : (Φ_invFun x).1 ∈ (fanTri hk isCycle hcyc j).carrier := hy_eq ▸ hB_maps j hj hxj
    apply Subtype.ext; apply Subtype.ext
    rw [hΦ_to_eq (Φ_invFun x) j hj hy_tri, hy_eq, hAB_id j hj hxj]
  have h_cont_to : Continuous Φ_toFun := by
    have h_val : Continuous (fun y : (planarFan hk isCycle hcyc).polyhedron => (Φ_toFun y).1.1) := by
      rw [continuous_iff_isClosed]
      intro s hs
      have h_eq : (fun y : (planarFan hk isCycle hcyc).polyhedron => (Φ_toFun y).1.1) ⁻¹' s =
          ⋃ j : Fin (fanNumTris k isCycle),
            ({y : (planarFan hk isCycle hcyc).polyhedron | y.1 ∈ (fanTri hk isCycle hcyc j.1).carrier} ∩
              (fun y : (planarFan hk isCycle hcyc).polyhedron => A_j j.1 j.2 y.1) ⁻¹' s) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · intro hy
          obtain ⟨j, hj, hyj⟩ := hy_in_tri y
          exact ⟨⟨j, hj⟩, hyj, by rwa [← hΦ_to_eq y j hj hyj]⟩
        · rintro ⟨⟨j, hj⟩, hyj, hyA⟩
          rwa [hΦ_to_eq y j hj hyj]
      rw [h_eq]
      refine isClosed_iUnion_of_finite fun j => ?_
      refine IsClosed.inter ?_ (hs.preimage ((A_j j.1 j.2).continuous_of_finiteDimensional.comp continuous_subtype_val))
      exact ((fanTri hk isCycle hcyc j.1).vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
        continuous_subtype_val
    exact (h_val.subtype_mk _).subtype_mk _
  have h_cont_inv : Continuous Φ_invFun := by
    have h_val : Continuous (fun x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} =>
        (Φ_invFun x).1) := by
      rw [continuous_iff_isClosed]
      intro s hs
      have h_eq : (fun x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} =>
            (Φ_invFun x).1) ⁻¹' s =
          ⋃ j : Fin (fanNumTris k isCycle),
            ({x | x.1.1 ∈ (τ_j j.1 j.2).carrier} ∩
              (fun x : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} =>
                B_j j.1 j.2 x.1.1) ⁻¹' s) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · intro hx
          obtain ⟨j, hj, hxj⟩ := hx_in_τ x
          exact ⟨⟨j, hj⟩, hxj, by rwa [← hΦ_inv_eq x j hj hxj]⟩
        · rintro ⟨⟨j, hj⟩, hxj, hxB⟩
          rwa [hΦ_inv_eq x j hj hxj]
      rw [h_eq]
      refine isClosed_iUnion_of_finite fun j => ?_
      refine IsClosed.inter ?_ (hs.preimage ((B_j j.1 j.2).continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
      exact ((τ_j j.1 j.2).vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    exact h_val.subtype_mk _
  let Φ : (planarFan hk isCycle hcyc).polyhedron ≃ₜ
      {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} :=
    ⟨⟨Φ_toFun, Φ_invFun, h_left_inv, h_right_inv⟩, h_cont_to, h_cont_inv⟩
  refine ⟨k, hk, isCycle, hcyc, Φ, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h0_tri : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (fanTri hk isCycle hcyc 0).carrier :=
      subset_convexHull ℝ _ (by simp [fanTri])
    have hj0 : 0 < fanNumTris k isCycle := by dsimp [fanNumTris]; split_ifs <;> omega
    change (Φ_toFun ⟨0, h0⟩).1.1 = w
    rw [hΦ_to_eq ⟨0, h0⟩ 0 hj0 h0_tri, hA_j 0 hj0 0 (by simp [fanTri]), hvMap0]
  · intro y
    constructor
    · intro hy_star j hj hy_outer
      have h_sub_tri : convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (fanTri hk isCycle hcyc j).carrier :=
        convexHull_mono (by intro z hz; simp [fanTri]; rcases hz with rfl | rfl <;> simp)
      have hy_tri := h_sub_tri hy_outer
      have h_eq := hΦ_to_eq y j hj hy_tri
      have hjL : j < k := lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)
      have hj1L : (j + 1) % L.length < k := Nat.mod_lt _ (by omega)
      have himg : A_j j hj y.1 ∈ convexHull ℝ ({L[j]'hjL, L[(j + 1) % L.length]'hj1L} : Set (EuclideanSpace ℝ (Fin n))) := by
        have himg_eq := (A_j j hj).image_convexHull ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2)))
        have hmem : A_j j hj y.1 ∈ (A_j j hj) '' convexHull ℝ {fanPt k isCycle j, fanPt k isCycle (j + 1)} :=
          ⟨y.1, hy_outer, rfl⟩
        rw [himg_eq] at hmem
        refine convexHull_mono ?_ hmem
        rintro _ ⟨z, hz, rfl⟩
        have hz_tri : z ∈ (fanTri hk isCycle hcyc j).vertices := by
          dsimp [fanTri]; rcases hz with rfl | rfl <;> simp
        rw [hA_j j hj z hz_tri]
        rcases hz with rfl | rfl
        · rw [hvMap_pt j hjL]; simp
        · rw [hvMap_pt_succ j hj]; simp
      have hind_e : AffineIndependent ℝ (Subtype.val : ({L[j]'hjL, L[(j + 1) % L.length]'hj1L} : Finset _) →
          EuclideanSpace ℝ (Fin n)) := by
        have heq_f : (Subtype.val : ({L[j]'hjL, L[(j + 1) % L.length]'hj1L} : Finset _) → EuclideanSpace ℝ (Fin n)) =
            Subtype.val ∘ (⟨fun v => ⟨v.1, by
              rw [hτ_j_verts j hj]
              rcases Finset.mem_insert.mp v.2 with h1 | h2
              · rw [h1]; simp
              · rw [Finset.mem_singleton.mp h2]; simp⟩,
              fun _ _ h' => Subtype.ext (congrArg (Subtype.val : (τ_j j hj).vertices → _) h')⟩ :
                ({L[j]'hjL, L[(j + 1) % L.length]'hj1L} : Finset _) ↪ (τ_j j hj).vertices) := rfl
        rw [heq_f]
        exact (τ_j j hj).affineIndep.comp_embedding _
      let e_out : Moise.Simplex n :=
        ⟨{L[j]'hjL, L[(j + 1) % L.length]'hj1L}, ⟨_, Finset.mem_insert_self _ _⟩, hind_e⟩
      have he_face : e_out.IsFace (τ_j j hj) := by
        intro z hz; rw [hτ_j_verts j hj]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp
        · rw [Finset.mem_singleton.mp hz']; simp
      have he_K : e_out ∈ K.simplices := K.face_closed (hτ_j_K j hj) he_face
      have he_car : (Φ y).1.1 ∈ e_out.carrier := by
        change (Φ_toFun y).1.1 ∈ e_out.carrier
        dsimp only [e_out, Moise.Simplex.carrier]
        rw [Finset.coe_insert, Finset.coe_singleton, h_eq]
        exact himg
      have hw_e : w ∈ e_out.vertices := hy_star e_out he_K he_car
      rcases Finset.mem_insert.mp hw_e with hw1 | hw2
      · obtain ⟨_, _, _, _, hne1⟩ := (mem_linkVertices_iff K w (L[j]'hjL)).mp (hL_sub _ (List.getElem_mem _))
        exact hne1 hw1.symm
      · obtain ⟨_, _, _, _, hne2⟩ := (mem_linkVertices_iff K w (L[(j + 1) % L.length]'hj1L)).mp (hL_sub _ (List.getElem_mem _))
        exact hne2 (Finset.mem_singleton.mp hw2).symm
    · intro hy_not σ hσ hy_σ
      by_contra hw_not
      obtain ⟨j, hj, hy_tri⟩ := hy_in_tri y
      have hy_τ : (Φ y).1.1 ∈ (τ_j j hj).carrier := (hΦ_to_eq y j hj hy_tri) ▸ hA_maps j hj hy_tri
      obtain ⟨ρ, _, hρτ, hρσ, hρ_car⟩ := K.inter_face (hτ_j_K j hj) hσ ⟨(Φ y).1.1, hy_τ, hy_σ⟩
      have hρ_sub : ρ.vertices ⊆ {L[j]'(lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)),
          L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))} := by
        intro z hz
        have hzτ := hρτ hz
        rw [hτ_j_verts j hj] at hzτ
        rcases Finset.mem_insert.mp hzτ with rfl | hz'
        · exact absurd (hρσ hz) hw_not
        · exact hz'
      have hy_ρ : (Φ y).1.1 ∈ ρ.carrier := hρ_car ▸ ⟨hy_τ, hy_σ⟩
      have hy_outer_x : (Φ y).1.1 ∈ convexHull ℝ ({L[j]'(lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)),
          L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← Finset.coe_singleton, ← Finset.coe_insert]
        exact convexHull_mono (by intro z hz; exact Finset.mem_coe.mpr (hρ_sub hz)) hy_ρ
      have hy_outer : y.1 ∈ convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hBA_id j hj hy_tri, ← hΦ_to_eq y j hj hy_tri]
        have himg := (B_j j hj).image_convexHull ({L[j]'(lt_of_lt_of_le hj (by dsimp [fanNumTris]; split_ifs <;> omega)),
          L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))} : Set (EuclideanSpace ℝ (Fin n)))
        have hmem_img : B_j j hj (Φ y).1.1 ∈ (B_j j hj) '' convexHull ℝ _ := ⟨(Φ y).1.1, hy_outer_x, rfl⟩
        rw [himg] at hmem_img
        refine convexHull_mono ?_ hmem_img
        rintro _ ⟨z, hz, rfl⟩
        have hzτ : z ∈ (τ_j j hj).vertices := by rw [hτ_j_verts j hj]; rcases hz with rfl | rfl <;> simp
        rw [hB_j j hj z hzτ]
        rcases hz with rfl | rfl
        · rw [huMap_L j _]; simp
        · rw [huMap_L ((j + 1) % L.length) _]
          by_cases hj1 : j + 1 < k
          · rw [Nat.mod_eq_of_lt hj1]; simp
          · have hisc : isCycle = true := by
              by_contra hnot; dsimp [fanNumTris] at hj; rw [if_neg hnot] at hj; omega
            have hjk : j + 1 = k := by dsimp [fanNumTris] at hj; rw [if_pos hisc] at hj; omega
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]
              have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              field_simp
            rw [Nat.mod_eq_zero_of_dvd (by rw [hjk]), hisc]
            have hpt : fanPt k true 0 = fanPt k true (j + 1) := by
              rw [hjk]; simp only [fanPt, h2pi]; simp [fanAngle]
            rw [hpt]; simp
      exact hy_not j hj hy_outer
  · intro j hj
    exact ⟨A_j j hj, fun y hy => hΦ_to_eq y j hj hy⟩
  · intro σ hσ hwσ
    obtain ⟨j, hj, hface⟩ := hσ_in_τ σ hσ hwσ
    refine ⟨j, hj, B_j j hj, fun x hx => ?_⟩
    exact hΦ_inv_eq x j hj (convexHull_mono (Finset.coe_subset.mpr hface) hx)

lemma mem_fanTri_of_coords {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) (j : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    a • fanPt k isCycle j + b • fanPt k isCycle (j + 1) ∈ (fanTri hk isCycle hcyc j).carrier := by
  have hconv := convex_convexHull ℝ ((fanTri hk isCycle hcyc j).vertices : Set (EuclideanSpace ℝ (Fin 2)))
  have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (fanTri hk isCycle hcyc j).vertices := by simp [fanTri]
  have hp1 : fanPt k isCycle j ∈ (fanTri hk isCycle hcyc j).vertices := by simp [fanTri]
  have hp2 : fanPt k isCycle (j + 1) ∈ (fanTri hk isCycle hcyc j).vertices := by simp [fanTri]
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0, zero_smul, zero_smul, add_zero]
    exact subset_convexHull ℝ _ hp0
  · have h12 : (a / (a + b)) • fanPt k isCycle j + (b / (a + b)) • fanPt k isCycle (j + 1) ∈
        (fanTri hk isCycle hcyc j).carrier :=
      hconv (subset_convexHull ℝ _ hp1) (subset_convexHull ℝ _ hp2)
        (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) (by rw [← add_div, div_self hab_pos.ne'])
    have h012 := hconv (subset_convexHull ℝ _ hp0) h12 (sub_nonneg.mpr hab) hab_pos.le (by linarith)
    have h_eq : (1 - (a + b)) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (a + b) • ((a / (a + b)) • fanPt k isCycle j + (b / (a + b)) • fanPt k isCycle (j + 1)) =
        a • fanPt k isCycle j + b • fanPt k isCycle (j + 1) := by
      rw [smul_zero, zero_add, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hab_pos.ne', mul_div_cancel₀ _ hab_pos.ne']
    rwa [h_eq] at h012

lemma fan_coords_repr {p1 p2 : EuclideanSpace ℝ (Fin 2)} (hdet : det2 p1 p2 ≠ 0)
    (z : EuclideanSpace ℝ (Fin 2)) :
    z = (det2 z p2 / det2 p1 p2) • p1 + (det2 p1 z / det2 p1 p2) • p2 := by
  have hdet' : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := hdet
  ext idx
  fin_cases idx
  · change z 0 = ((det2 z p2 / det2 p1 p2) • p1 + (det2 p1 z / det2 p1 p2) • p2) 0
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    rw [eq_div_iff hdet']; ring
  · change z 1 = ((det2 z p2 / det2 p1 p2) • p1 + (det2 p1 z / det2 p1 p2) • p2) 1
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
    rw [eq_div_iff hdet']; ring

lemma det2_continuous_left (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun z => det2 z p) := by
  dsimp only [det2]
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) := (EuclideanSpace.proj 1).continuous
  fun_prop

lemma det2_continuous_right (p : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun z => det2 p z) := by
  dsimp only [det2]
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) := (EuclideanSpace.proj 1).continuous
  fun_prop

lemma fanAngle_sector_of_mem_Icc {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ_top : φ ≤ fanAngle k isCycle (fanNumTris k isCycle)) :
    ∃ j < fanNumTris k isCycle, fanAngle k isCycle j ≤ φ ∧ φ ≤ fanAngle k isCycle (j + 1) := by
  have hm : 0 < fanNumTris k isCycle := by dsimp [fanNumTris]; split_ifs <;> omega
  have h0 : fanAngle k isCycle 0 = 0 := by dsimp [fanAngle]; split_ifs <;> simp
  generalize hN : fanNumTris k isCycle = N at hm hφ_top ⊢
  clear hN
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨0, Nat.zero_lt_one, by linarith, hφ_top⟩
    · by_cases hle : φ ≤ fanAngle k isCycle m
      · obtain ⟨j, hj, h1, h2⟩ := ih (Nat.pos_of_ne_zero hm0) hle
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, le_of_not_ge hle, hφ_top⟩

lemma det2_smul_left (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    det2 (c • a) b = c * det2 a b := by
  simp [det2]; ring

lemma det2_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    det2 a (c • b) = c * det2 a b := by
  simp [det2]; ring

lemma det2_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 2)) :
    det2 (a₁ + a₂) b = det2 a₁ b + det2 a₂ b := by
  simp [det2]; ring

lemma det2_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 a (b₁ + b₂) = det2 a b₁ + det2 a b₂ := by
  simp [det2]; ring

lemma openStar_fan_convex_nbhd {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) {y : EuclideanSpace ℝ (Fin 2)}
    (hy_poly : y ∈ (planarFan hk isCycle hcyc).polyhedron)
    (hy_inner : ∀ j < fanNumTris k isCycle,
      y ∉ convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ δ > 0,
      Convex ℝ (Metric.ball y δ ∩ (planarFan hk isCycle hcyc).polyhedron) ∧
      ∀ z ∈ Metric.ball y δ ∩ (planarFan hk isCycle hcyc).polyhedron,
        ∀ j < fanNumTris k isCycle,
          z ∉ convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  -- 1. Avoid outer boundary edges
  let O : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ j ∈ (Finset.range (fanNumTris k isCycle) : Set ℕ),
      convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2)))
  have hO_closed : IsClosed O := by
    refine (Finset.finite_toSet _).isClosed_biUnion fun j _ => ?_
    exact (({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hy_not_O : y ∉ O := by
    intro hyO
    obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hyO
    exact hy_inner j (Finset.mem_range.mp hj) hyj
  obtain ⟨δ_O, hδ_O_pos, hδ_O⟩ := Metric.isOpen_iff.mp hO_closed.isOpen_compl y hy_not_O
  -- Special case: k = 2, isCycle = false -> single triangle, so polyhedron is convex!
  by_cases hk2_nc : isCycle = false ∧ k = 2
  · obtain ⟨hc, hk2⟩ := hk2_nc
    refine ⟨δ_O, hδ_O_pos, (convex_ball y δ_O).inter ?_, fun z hz j hj hz_out =>
        (hδ_O hz.1) (Set.mem_biUnion (Finset.mem_range.mpr hj) hz_out)⟩
    have hpoly_eq : (planarFan hk isCycle hcyc).polyhedron = (fanTri hk isCycle hcyc 0).carrier := by
      ext z
      simp only [Moise.EuclideanComplex.polyhedron, Set.mem_iUnion₂]
      constructor
      · rintro ⟨σ, hσ, hzσ⟩
        have hnum : fanNumTris k isCycle = 1 := by dsimp [fanNumTris]; rw [hc, hk2]; rfl
        obtain ⟨j, hj, hσj⟩ := hσ
        rw [hnum] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact convexHull_mono (Finset.coe_subset.mpr hσj) hzσ
      · intro hz0
        have h0_mem : fanTri hk isCycle hcyc 0 ∈ (planarFan hk isCycle hcyc).simplices := by
          refine ⟨0, ?_, fun _ h => h⟩
          dsimp [fanNumTris]; rw [hc, hk2]; exact Nat.zero_lt_one
        exact ⟨fanTri hk isCycle hcyc 0, h0_mem, hz0⟩
    rw [hpoly_eq]
    exact convex_convexHull ℝ _
  have hc_or_3 : isCycle = true ∨ 3 ≤ k := by
    cases isCycle
    · right; by_contra hlt; exact hk2_nc ⟨rfl, by omega⟩
    · left; rfl
  -- Helper: given δ > 0 such that (if isCycle then ball y δ else ball y δ ∩ {z | 0 ≤ z 1}) ⊆ polyhedron
  have h_finish : ∀ δ > 0,
      (∀ z ∈ (if isCycle then Metric.ball y δ else Metric.ball y δ ∩ {z | 0 ≤ z 1}),
        z ∈ (planarFan hk isCycle hcyc).polyhedron) →
      ∃ δ' > 0,
        Convex ℝ (Metric.ball y δ' ∩ (planarFan hk isCycle hcyc).polyhedron) ∧
        ∀ z ∈ Metric.ball y δ' ∩ (planarFan hk isCycle hcyc).polyhedron,
          ∀ j < fanNumTris k isCycle,
            z ∉ convexHull ℝ ({fanPt k isCycle j, fanPt k isCycle (j + 1)} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro δ hδ_pos hδ_sub
    let δ' := min δ δ_O
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ_O_pos
    refine ⟨δ', hδ'_pos, ?_, fun z hz j hj hz_out =>
        (hδ_O (Metric.ball_subset_ball (min_le_right _ _) hz.1)) (Set.mem_biUnion (Finset.mem_range.mpr hj) hz_out)⟩
    by_cases hc : isCycle = true
    · have hsub : Metric.ball y δ' ⊆ (planarFan hk isCycle hcyc).polyhedron := fun z hz =>
        hδ_sub z (by rw [if_pos hc]; exact Metric.ball_subset_ball (min_le_left _ _) hz)
      rw [Set.inter_eq_left.mpr hsub]
      exact convex_ball y δ'
    · have hc' : isCycle = false := Bool.eq_false_iff.mpr hc
      have h3 : 3 ≤ k := hc_or_3.resolve_left hc
      have hpoly_upper : ∀ z ∈ (planarFan hk isCycle hcyc).polyhedron, 0 ≤ z 1 := by
        intro z hz
        obtain ⟨σ, ⟨j, hj, hσ⟩, hzσ⟩ := Set.mem_iUnion₂.mp hz
        have hz_tri := convexHull_mono (Finset.coe_subset.mpr hσ) hzσ
        obtain ⟨a, b, ha, hb, _, hz_eq, _⟩ := fanFace_decomp hk isCycle hcyc j (fanTri hk isCycle hcyc j) (fun _ h => h) hz_tri
        rw [hz_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsin_nn : ∀ m ≤ fanNumTris k isCycle, 0 ≤ (fanPt k isCycle m) 1 := by
          intro m hm
          change 0 ≤ Real.sin (fanAngle k isCycle m)
          refine Real.sin_nonneg_of_nonneg_of_le_pi (fanAngle_nonneg k isCycle m) ?_
          rw [hc']; dsimp [fanAngle]; rw [if_pos h3]
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
            have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          have hm' : m ≤ k - 1 := by dsimp [fanNumTris] at hm; rw [if_neg hc] at hm; exact hm
          have hm_real : (m : ℝ) ≤ (k : ℝ) - 1 := by
            have := (Nat.cast_le (α := ℝ)).mpr hm'
            rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
          rw [div_le_iff₀ hk1]; nlinarith [Real.pi_pos]
        have hj_le : j ≤ fanNumTris k isCycle := hj.le
        have hj1_le : j + 1 ≤ fanNumTris k isCycle := hj
        nlinarith [hsin_nn j hj_le, hsin_nn (j + 1) hj1_le]
      have h_eq : Metric.ball y δ' ∩ (planarFan hk isCycle hcyc).polyhedron = Metric.ball y δ' ∩ {z | 0 ≤ z 1} := by
        ext z
        constructor
        · intro ⟨hzb, hzpoly⟩; exact ⟨hzb, hpoly_upper z hzpoly⟩
        · intro ⟨hzb, hz1⟩
          refine ⟨hzb, hδ_sub z ?_⟩
          rw [if_neg hc]
          exact ⟨Metric.ball_subset_ball (min_le_left _ _) hzb, hz1⟩
      rw [h_eq]
      refine (convex_ball y δ').inter ?_
      intro z₁ hz₁ z₂ hz₂ a b ha hb _
      exact add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
  -- Helper: union of all triangles
  have htri_sub : ∀ j (hj : j < fanNumTris k isCycle),
      (fanTri hk isCycle hcyc j).carrier ⊆ (planarFan hk isCycle hcyc).polyhedron :=
    fun j hj z hz => Set.mem_iUnion₂.mpr ⟨fanTri hk isCycle hcyc j, ⟨j, hj, fun _ h => h⟩, hz⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hm_pos : 0 < fanNumTris k isCycle := by dsimp [fanNumTris]; split_ifs <;> omega
    let dets := (Finset.range (fanNumTris k isCycle)).image
      (fun j => det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)))
    have h_det_min : ∃ d_min > 0, ∀ j < fanNumTris k isCycle,
        d_min ≤ det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)) := by
      have hne : dets.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩⟩
      refine ⟨dets.min' hne, ?_, fun j hj => Finset.min'_le dets _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)⟩
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dets hne)
      rw [← hj_eq]
      exact det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle j)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)
    obtain ⟨d_min, hd_pos, hd_le⟩ := h_det_min
    refine h_finish (d_min / 2) (by positivity) (fun z hz => ?_)
    have hz_norm : ‖z‖ < d_min / 2 := by
      have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (d_min / 2) := by
        split_ifs at hz
        · exact hz
        · exact hz.1
      simpa [Metric.mem_ball, dist_zero_right] using hzb
    by_cases hz0 : z = 0
    · rw [hz0]; exact htri_sub 0 hm_pos (subset_convexHull ℝ _ (by simp [fanTri]))
    · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u : EuclideanSpace ℝ (Fin 2) := ‖z‖⁻¹ • z
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzn_pos, inv_mul_cancel₀ hzn_pos.ne']
      obtain ⟨φ, hφ0, hφ2, hu_eq⟩ := unit_circle_angle u hu_norm
      have hφ_top : φ ≤ fanAngle k isCycle (fanNumTris k isCycle) := by
        by_cases hc : isCycle = true
        · have hnum : fanNumTris k isCycle = k := by dsimp [fanNumTris]; rw [if_pos hc]
          have h2pi : fanAngle k isCycle k = 2 * Real.pi := by
            rw [hc]; simp only [fanAngle, ↓reduceIte]
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            exact mul_div_cancel_right₀ (2 * Real.pi) hk0
          rw [hnum, h2pi]; exact hφ2.le
        · have hz1 : 0 ≤ z 1 := by rw [if_neg hc] at hz; exact hz.2
          have hu1 : 0 ≤ u 1 := by
            simp only [u, PiLp.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr hzn_pos.le) hz1
          have hsin_nonneg : 0 ≤ Real.sin φ := by
            have h1 : u 1 = (mk2 (Real.cos φ) (Real.sin φ)) 1 := congrArg (fun v => v 1) hu_eq
            rw [mk2_apply1] at h1
            rw [← h1]
            exact hu1
          have hφ_le_pi : φ ≤ Real.pi := by
            by_contra hgt
            have hsin_neg : Real.sin φ < 0 := by
              have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : φ - Real.pi < Real.pi)
              rw [Real.sin_sub_pi] at hpos; linarith
            exact absurd hsin_neg (not_lt.mpr hsin_nonneg)
          have hc' : isCycle = false := Bool.eq_false_iff.mpr hc
          have h3 : 3 ≤ k := hc_or_3.resolve_left hc
          have hnum : fanNumTris k isCycle = k - 1 := by dsimp [fanNumTris]; rw [if_neg hc]
          have hpi : fanAngle k isCycle (k - 1) = Real.pi := by
            rw [hc']; dsimp [fanAngle]; rw [if_pos h3]
            have hk1 : (k : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ k := by exact_mod_cast hk
              linarith
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            exact mul_div_cancel_right₀ Real.pi hk1
          rw [hnum, hpi]; exact hφ_le_pi
      obtain ⟨j, hj, hφ_lo, hφ_hi⟩ := fanAngle_sector_of_mem_Icc hk isCycle hφ0 hφ_top
      have hdet_pos : 0 < det2 (fanPt k isCycle j) (fanPt k isCycle (j + 1)) :=
        det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle j)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)
      let p1 := fanPt k isCycle j
      let p2 := fanPt k isCycle (j + 1)
      have hz_repr := fan_coords_repr hdet_pos.ne' z
      let a := det2 z p2 / det2 p1 p2
      let b := det2 p1 z / det2 p1 p2
      have hzu : z = ‖z‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hzn_pos.ne', one_smul]
      have ha_nn : 0 ≤ a := by
        refine div_nonneg ?_ hdet_pos.le
        rw [hzu, hu_eq, det2_smul_left]
        refine mul_nonneg hzn_pos.le ?_
        dsimp only [p1, p2, fanPt]; rw [det2_mk2]
        have hsin : Real.sin (fanAngle k isCycle (j + 1) - φ) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hφ_hi)
            (by linarith [fanAngle_succ_sub_lt_pi hk isCycle hcyc j])
        rw [Real.sin_sub] at hsin; linarith
      have hb_nn : 0 ≤ b := by
        refine div_nonneg ?_ hdet_pos.le
        rw [hzu, hu_eq, det2_smul_right]
        refine mul_nonneg hzn_pos.le ?_
        dsimp only [p1, p2, fanPt]; rw [det2_mk2]
        have hsin : Real.sin (φ - fanAngle k isCycle j) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hφ_lo)
            (by linarith [fanAngle_succ_sub_lt_pi hk isCycle hcyc j])
        rw [Real.sin_sub] at hsin; linarith
      have hab_le : a + b ≤ 1 := by
        have hdet_bound : ∀ (v w : EuclideanSpace ℝ (Fin 2)), ‖w‖ = 1 → |det2 v w| ≤ ‖v‖ := by
          intro v w hw1
          have hcs : (det2 v w) ^ 2 ≤ ‖v‖ ^ 2 := by
            have hn_v : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
              simp [Real.norm_eq_abs, sq_abs]
            have hn_w : w 0 ^ 2 + w 1 ^ 2 = 1 := by
              have := congrArg (· ^ 2) hw1
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)] at this
              simpa [Real.norm_eq_abs, sq_abs] using this
            dsimp [det2]
            nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1)]
          rw [← Real.sqrt_sq (norm_nonneg v)]
          exact Real.abs_le_sqrt hcs
        have ha_le : a ≤ ‖z‖ / det2 p1 p2 := by
          refine div_le_div_of_nonneg_right ?_ hdet_pos.le
          exact (le_abs_self _).trans (hdet_bound z p2 (fanPt_norm isCycle (j + 1)))
        have hb_le : b ≤ ‖z‖ / det2 p1 p2 := by
          refine div_le_div_of_nonneg_right ?_ hdet_pos.le
          rw [show det2 p1 z = - det2 z p1 by dsimp [det2]; ring]
          exact (le_abs_self _).trans (by rw [abs_neg]; exact hdet_bound z p1 (fanPt_norm isCycle j))
        have hdm : d_min ≤ det2 p1 p2 := hd_le j hj
        calc a + b ≤ ‖z‖ / det2 p1 p2 + ‖z‖ / det2 p1 p2 := add_le_add ha_le hb_le
          _ = 2 * ‖z‖ / det2 p1 p2 := by ring
          _ ≤ 2 * (d_min / 2) / det2 p1 p2 := by gcongr
          _ = d_min / det2 p1 p2 := by ring
          _ ≤ 1 := (div_le_one hdet_pos).mpr hdm
      exact htri_sub j hj (by rw [hz_repr]; exact mem_fanTri_of_coords hk isCycle hcyc j ha_nn hb_nn hab_le)
  · -- Case y ≠ 0: pick j with y ∈ (fanTri j).carrier
    obtain ⟨σ, ⟨j, hj, hσ⟩, hyσ⟩ := Set.mem_iUnion₂.mp hy_poly
    have hy_tri := convexHull_mono (Finset.coe_subset.mpr hσ) hyσ
    obtain ⟨a, b, ha, hb, hab, hy_eq, _⟩ := fanFace_decomp hk isCycle hcyc j (fanTri hk isCycle hcyc j) (fun _ h => h) hy_tri
    have hab_lt : a + b < 1 := by
      refine lt_of_le_of_ne hab fun h1 => hy_inner j hj ?_
      rw [hy_eq]
      exact (convex_convexHull ℝ _ ) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ha hb h1
    let p1 := fanPt k isCycle j
    let p2 := fanPt k isCycle (j + 1)
    have hdet_pos : 0 < det2 p1 p2 :=
      det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle j)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)
    let fa : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z p2 / det2 p1 p2
    let fb : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 p1 z / det2 p1 p2
    have hfa_cont : Continuous fa := (det2_continuous_left p2).div_const _
    have hfb_cont : Continuous fb := (det2_continuous_right p1).div_const _
    have hfa_y : fa y = a := by
      dsimp [fa]; rw [hy_eq, det2_add_left, det2_smul_left, det2_smul_left]
      have hself : det2 p2 p2 = 0 := by simp [det2]; ring
      rw [hself, mul_zero, add_zero, mul_div_cancel_right₀ _ hdet_pos.ne']
    have hfb_y : fb y = b := by
      dsimp [fb]; rw [hy_eq, det2_add_right, det2_smul_right, det2_smul_right]
      have hself : det2 p1 p1 = 0 := by simp [det2]; ring
      rw [hself, mul_zero, zero_add, mul_div_cancel_right₀ _ hdet_pos.ne']
    by_cases ha_pos : 0 < a
    · by_cases hb_pos : 0 < b
      · -- Interior of fanTri j!
        have h_open : IsOpen {z | 0 < fa z ∧ 0 < fb z ∧ fa z + fb z < 1} :=
          (isOpen_lt continuous_const hfa_cont).inter
            ((isOpen_lt continuous_const hfb_cont).inter (isOpen_lt (hfa_cont.add hfb_cont) continuous_const))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y ⟨hfa_y ▸ ha_pos, hfb_y ▸ hb_pos, by linarith⟩
        refine h_finish δ hδ_pos (fun z hz => ?_)
        have hzb : z ∈ Metric.ball y δ := by
          split_ifs at hz
          · exact hz
          · exact hz.1
        obtain ⟨hza, hzb', hzsum⟩ := hδ hzb
        exact htri_sub j hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc j hza.le hzb'.le hzsum.le)
      · -- a > 0, b = 0: y = a • p1 with 0 < a < 1!
        have hb0 : b = 0 := le_antisymm (not_lt.mp hb_pos) hb
        have hy_ray : y = a • p1 := by rw [hy_eq, hb0, zero_smul, add_zero]
        by_cases hj0 : j = 0
        · subst hj0
          by_cases hc : isCycle = true
          · -- Adjacent to j_prev = k - 1!
            have hk3 : 3 ≤ k := hcyc hc
            let jp := k - 1
            have hjp : jp < fanNumTris k isCycle := by dsimp [fanNumTris, jp]; rw [if_pos hc]; omega
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]; have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              exact mul_div_cancel_right₀ (2 * Real.pi) hk0
            have hp1_eq : p1 = fanPt k isCycle (jp + 1) := by
              dsimp [p1]; rw [show jp + 1 = k by omega, hc]
              simp only [fanPt, h2pi]; simp [fanAngle]
            have hdet_p_pos : 0 < det2 (fanPt k isCycle jp) p1 := by
              rw [hp1_eq]
              exact det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle jp)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc jp)
            let fap : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z p1 / det2 (fanPt k isCycle jp) p1
            let fbp : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 (fanPt k isCycle jp) z / det2 (fanPt k isCycle jp) p1
            have hfap_y : fap y = 0 := by
              dsimp [fap]; rw [hy_ray, det2_smul_left]
              have hself : det2 p1 p1 = 0 := by simp [det2]; ring
              rw [hself, mul_zero, zero_div]
            have hfbp_y : fbp y = a := by
              dsimp [fbp]; rw [hy_ray, det2_smul_right, mul_div_cancel_right₀ _ hdet_p_pos.ne']
            have hfap_cont : Continuous fap := (det2_continuous_left p1).div_const _
            have hfbp_cont : Continuous fbp := (det2_continuous_right _).div_const _
            have h_open : IsOpen {z | 0 < fa z ∧ fa z + fb z < 1 ∧ 0 < fbp z ∧ fap z + fbp z < 1} :=
              (isOpen_lt continuous_const hfa_cont).inter
                ((isOpen_lt (hfa_cont.add hfb_cont) continuous_const).inter
                  ((isOpen_lt continuous_const hfbp_cont).inter (isOpen_lt (hfap_cont.add hfbp_cont) continuous_const)))
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y
              ⟨hfa_y ▸ ha_pos, by linarith, hfbp_y ▸ ha_pos, by linarith⟩
            refine h_finish δ hδ_pos (fun z hz => ?_)
            have hzb : z ∈ Metric.ball y δ := by rw [if_pos hc] at hz; exact hz
            obtain ⟨hza, hzsum, hzbp, hzsump⟩ := hδ hzb
            by_cases hdetz : 0 ≤ det2 p1 z
            · have hz_b : 0 ≤ fb z := div_nonneg hdetz hdet_pos.le
              exact htri_sub 0 hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc 0 hza.le hz_b hzsum.le)
            · have hz_ap : 0 ≤ fap z := by
                refine div_nonneg ?_ hdet_p_pos.le
                rw [show det2 z p1 = - det2 p1 z by dsimp [det2]; ring]; linarith
              have hz_repr := fan_coords_repr hdet_p_pos.ne' z
              exact htri_sub jp hjp (by
                rw [hz_repr, hp1_eq]
                exact mem_fanTri_of_coords hk isCycle hcyc jp
                  (by simpa [← hp1_eq] using hz_ap)
                  (by simpa [← hp1_eq] using hzbp.le)
                  (by simpa [← hp1_eq] using hzsump.le))
          · -- isCycle = false, j = 0, y = a • p0 with p0 = mk2 1 0!
            have h_open : IsOpen {z | 0 < fa z ∧ fa z + fb z < 1} :=
              (isOpen_lt continuous_const hfa_cont).inter (isOpen_lt (hfa_cont.add hfb_cont) continuous_const)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y ⟨hfa_y ▸ ha_pos, by linarith⟩
            refine h_finish δ hδ_pos (fun z hz => ?_)
            rw [if_neg hc] at hz
            obtain ⟨hza, hzsum⟩ := hδ hz.1
            have hz_b : 0 ≤ fb z := by
              refine div_nonneg ?_ hdet_pos.le
              have hp0_eq : p1 = mk2 1 0 := by dsimp [p1, fanPt]; simp [fanAngle]
              rw [hp0_eq]; dsimp only [det2]; rw [mk2_apply0, mk2_apply1]
              simp only [one_mul, zero_mul, sub_zero]
              exact hz.2
            exact htri_sub 0 hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc 0 hza.le hz_b hzsum.le)
        · -- j > 0, a > 0, b = 0: adjacent to j - 1!
          let jp := j - 1
          have hjp : jp < fanNumTris k isCycle := by omega
          have hjp1 : jp + 1 = j := by omega
          have hdet_p_pos : 0 < det2 (fanPt k isCycle jp) p1 := by
            dsimp [p1]; rw [← hjp1]
            exact det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle jp)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc jp)
          let fap : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z p1 / det2 (fanPt k isCycle jp) p1
          let fbp : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 (fanPt k isCycle jp) z / det2 (fanPt k isCycle jp) p1
          have hfap_y : fap y = 0 := by
            dsimp [fap]; rw [hy_ray, det2_smul_left]
            have hself : det2 p1 p1 = 0 := by simp [det2]; ring
            rw [hself, mul_zero, zero_div]
          have hfbp_y : fbp y = a := by
            dsimp [fbp]; rw [hy_ray, det2_smul_right, mul_div_cancel_right₀ _ hdet_p_pos.ne']
          have hfap_cont : Continuous fap := (det2_continuous_left p1).div_const _
          have hfbp_cont : Continuous fbp := (det2_continuous_right _).div_const _
          have h_open : IsOpen {z | 0 < fa z ∧ fa z + fb z < 1 ∧ 0 < fbp z ∧ fap z + fbp z < 1} :=
            (isOpen_lt continuous_const hfa_cont).inter
              ((isOpen_lt (hfa_cont.add hfb_cont) continuous_const).inter
                ((isOpen_lt continuous_const hfbp_cont).inter (isOpen_lt (hfap_cont.add hfbp_cont) continuous_const)))
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y
            ⟨hfa_y ▸ ha_pos, by linarith, hfbp_y ▸ ha_pos, by linarith⟩
          refine h_finish δ hδ_pos (fun z hz => ?_)
          have hzb : z ∈ Metric.ball y δ := by
            split_ifs at hz
            · exact hz
            · exact hz.1
          obtain ⟨hza, hzsum, hzbp, hzsump⟩ := hδ hzb
          by_cases hdetz : 0 ≤ det2 p1 z
          · have hz_b : 0 ≤ fb z := div_nonneg hdetz hdet_pos.le
            exact htri_sub j hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc j hza.le hz_b hzsum.le)
          · have hz_ap : 0 ≤ fap z := by
              refine div_nonneg ?_ hdet_p_pos.le
              rw [show det2 z p1 = - det2 p1 z by dsimp [det2]; ring]; linarith
            have hz_repr := fan_coords_repr hdet_p_pos.ne' z
            have hp1_eq' : p1 = fanPt k isCycle (jp + 1) := by dsimp [p1]; rw [hjp1]
            exact htri_sub jp hjp (by
              rw [hz_repr, hp1_eq']
              exact mem_fanTri_of_coords hk isCycle hcyc jp
                (by simpa [← hp1_eq'] using hz_ap)
                (by simpa [← hp1_eq'] using hzbp.le)
                (by simpa [← hp1_eq'] using hzsump.le))
    · -- a = 0, so b > 0 (since y ≠ 0): y = b • p2 with 0 < b < 1!
      have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha
      have hb_pos : 0 < b := by
        by_contra hle; have hb0 : b = 0 := le_antisymm (not_lt.mp hle) hb
        exact hy0 (by simp [hy_eq, ha0, hb0])
      have hy_ray : y = b • p2 := by rw [hy_eq, ha0, zero_smul, zero_add]
      by_cases hj_last : j + 1 = fanNumTris k isCycle
      · by_cases hc : isCycle = true
        · -- Adjacent to jn = 0!
          have hjn : 0 < fanNumTris k isCycle := by dsimp [fanNumTris]; rw [if_pos hc]; omega
          have hp2_eq : p2 = fanPt k isCycle 0 := by
            dsimp [p2]; rw [hj_last]; dsimp [fanNumTris]; rw [if_pos hc]
            have h2pi : fanAngle k true k = 2 * Real.pi := by
              simp only [fanAngle, ↓reduceIte]; have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              exact mul_div_cancel_right₀ (2 * Real.pi) hk0
            rw [hc]; simp only [fanPt, h2pi]; simp [fanAngle]
          have hdet_n_pos : 0 < det2 p2 (fanPt k isCycle 1) := by
            rw [hp2_eq, hc]
            exact det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk true 0)) (fanAngle_succ_sub_lt_pi hk true (fun _ => hcyc hc) 0)
          let fan_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z (fanPt k isCycle 1) / det2 p2 (fanPt k isCycle 1)
          let fbn_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 p2 z / det2 p2 (fanPt k isCycle 1)
          have hfan_y : fan_n y = b := by
            dsimp [fan_n]; rw [hy_ray, det2_smul_left, mul_div_cancel_right₀ _ hdet_n_pos.ne']
          have hfbn_y : fbn_n y = 0 := by
            dsimp [fbn_n]; rw [hy_ray, det2_smul_right]
            have hself : det2 p2 p2 = 0 := by simp [det2]; ring
            rw [hself, mul_zero, zero_div]
          have hfan_cont : Continuous fan_n := (det2_continuous_left _).div_const _
          have hfbn_cont : Continuous fbn_n := (det2_continuous_right p2).div_const _
          have h_open : IsOpen {z | 0 < fb z ∧ fa z + fb z < 1 ∧ 0 < fan_n z ∧ fan_n z + fbn_n z < 1} :=
            (isOpen_lt continuous_const hfb_cont).inter
              ((isOpen_lt (hfa_cont.add hfb_cont) continuous_const).inter
                ((isOpen_lt continuous_const hfan_cont).inter (isOpen_lt (hfan_cont.add hfbn_cont) continuous_const)))
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y
            ⟨hfb_y ▸ hb_pos, by linarith, hfan_y ▸ hb_pos, by linarith⟩
          refine h_finish δ hδ_pos (fun z hz => ?_)
          have hzb : z ∈ Metric.ball y δ := by rw [if_pos hc] at hz; exact hz
          obtain ⟨hzb', hzsum, hzan, hzsumn⟩ := hδ hzb
          by_cases hdetz : 0 ≤ det2 z p2
          · have hz_a : 0 ≤ fa z := div_nonneg hdetz hdet_pos.le
            exact htri_sub j hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc j hz_a hzb'.le hzsum.le)
          · have hz_bn : 0 ≤ fbn_n z := by
              refine div_nonneg ?_ hdet_n_pos.le
              rw [show det2 p2 z = - det2 z p2 by dsimp [det2]; ring]; linarith
            have hz_repr := fan_coords_repr hdet_n_pos.ne' z
            exact htri_sub 0 hjn (by
              rw [hz_repr, hp2_eq]
              exact mem_fanTri_of_coords hk isCycle hcyc 0
                (by simpa [← hp2_eq] using hzan.le)
                (by simpa [← hp2_eq] using hz_bn)
                (by simpa [← hp2_eq] using hzsumn.le))
        · -- isCycle = false, j + 1 = k - 1, 3 ≤ k, y = b • mk2 (-1) 0!
          have h3 : 3 ≤ k := hc_or_3.resolve_left hc
          have h_open : IsOpen {z | 0 < fb z ∧ fa z + fb z < 1} :=
            (isOpen_lt continuous_const hfb_cont).inter (isOpen_lt (hfa_cont.add hfb_cont) continuous_const)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y ⟨hfb_y ▸ hb_pos, by linarith⟩
          refine h_finish δ hδ_pos (fun z hz => ?_)
          rw [if_neg hc] at hz
          obtain ⟨hzb', hzsum⟩ := hδ hz.1
          have hz_a : 0 ≤ fa z := by
            refine div_nonneg ?_ hdet_pos.le
            have hc' : isCycle = false := Bool.eq_false_iff.mpr hc
            have hpi : fanAngle k isCycle (j + 1) = Real.pi := by
              rw [hj_last]; dsimp [fanNumTris]; rw [if_neg hc, hc']; dsimp [fanAngle]; rw [if_pos h3]
              have hk1 : (k : ℝ) - 1 ≠ 0 := by
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
                linarith
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              exact mul_div_cancel_right₀ Real.pi hk1
            have hp2_eq : p2 = mk2 (-1) 0 := by dsimp [p2, fanPt]; rw [hpi]; simp
            rw [hp2_eq]; dsimp only [det2]; rw [mk2_apply0, mk2_apply1]
            simp only [mul_zero, zero_sub, mul_neg, mul_one, neg_neg]
            exact hz.2
          exact htri_sub j hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc j hz_a hzb'.le hzsum.le)
      · -- j + 1 < fanNumTris k isCycle: adjacent to jn = j + 1!
        let jn := j + 1
        have hjn : jn < fanNumTris k isCycle := by omega
        let q := fanPt k isCycle (jn + 1)
        have hdet_n_pos : 0 < det2 p2 q := by
          dsimp [p2, q, jn]
          exact det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle (j + 1))) (fanAngle_succ_sub_lt_pi hk isCycle hcyc (j + 1))
        let fan_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z q / det2 p2 q
        let fbn_n : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 p2 z / det2 p2 q
        have hfan_y : fan_n y = b := by
          dsimp [fan_n]; rw [hy_ray, det2_smul_left, mul_div_cancel_right₀ _ hdet_n_pos.ne']
        have hfbn_y : fbn_n y = 0 := by
          dsimp [fbn_n]; rw [hy_ray, det2_smul_right]
          have hself : det2 p2 p2 = 0 := by simp [det2]; ring
          rw [hself, mul_zero, zero_div]
        have hfan_cont : Continuous fan_n := (det2_continuous_left _).div_const _
        have hfbn_cont : Continuous fbn_n := (det2_continuous_right p2).div_const _
        have h_open : IsOpen {z | 0 < fb z ∧ fa z + fb z < 1 ∧ 0 < fan_n z ∧ fan_n z + fbn_n z < 1} :=
          (isOpen_lt continuous_const hfb_cont).inter
            ((isOpen_lt (hfa_cont.add hfb_cont) continuous_const).inter
              ((isOpen_lt continuous_const hfan_cont).inter (isOpen_lt (hfan_cont.add hfbn_cont) continuous_const)))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp h_open y
          ⟨hfb_y ▸ hb_pos, by linarith, hfan_y ▸ hb_pos, by linarith⟩
        refine h_finish δ hδ_pos (fun z hz => ?_)
        have hzb : z ∈ Metric.ball y δ := by
          split_ifs at hz
          · exact hz
          · exact hz.1
        obtain ⟨hzb', hzsum, hzan, hzsumn⟩ := hδ hzb
        by_cases hdetz : 0 ≤ det2 z p2
        · have hz_a : 0 ≤ fa z := div_nonneg hdetz hdet_pos.le
          exact htri_sub j hj (by rw [fan_coords_repr hdet_pos.ne' z]; exact mem_fanTri_of_coords hk isCycle hcyc j hz_a hzb'.le hzsum.le)
        · have hz_bn : 0 ≤ fbn_n z := by
            refine div_nonneg ?_ hdet_n_pos.le
            rw [show det2 p2 z = - det2 z p2 by dsimp [det2]; ring]; linarith
          have hz_repr := fan_coords_repr hdet_n_pos.ne' z
          exact htri_sub jn hjn (by rw [hz_repr]; dsimp [p2, jn]; exact mem_fanTri_of_coords hk isCycle hcyc jn hzan.le hz_bn hzsumn.le)


end WC

end PartW1

section PartW2
open Set
namespace WC

lemma fanTri_nonempty_interior {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool)
    (hcyc : isCycle = true → 3 ≤ k) (j : ℕ) :
    (interior (fanTri hk isCycle hcyc j).carrier).Nonempty := by
  let p1 := fanPt k isCycle j
  let p2 := fanPt k isCycle (j + 1)
  have hdet_pos : 0 < det2 p1 p2 :=
    det2_pos_of_angles (sub_pos.mpr (fanAngle_lt_succ hk isCycle j)) (fanAngle_succ_sub_lt_pi hk isCycle hcyc j)
  let fa : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 z p2 / det2 p1 p2
  let fb : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => det2 p1 z / det2 p1 p2
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < fa z ∧ 0 < fb z ∧ fa z + fb z < 1}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const ((det2_continuous_left p2).div_const _)).inter
      ((isOpen_lt continuous_const ((det2_continuous_right p1).div_const _)).inter
        (isOpen_lt (((det2_continuous_left p2).div_const _).add ((det2_continuous_right p1).div_const _)) continuous_const))
  have hS_sub : S ⊆ (fanTri hk isCycle hcyc j).carrier := by
    intro z ⟨hza, hzb, hzsum⟩
    rw [fan_coords_repr hdet_pos.ne' z]
    exact mem_fanTri_of_coords hk isCycle hcyc j hza.le hzb.le hzsum.le
  let c : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • p1 + (1 / 3 : ℝ) • p2
  have hc_mem : c ∈ S := by
    have hself1 : det2 p1 p1 = 0 := by simp [det2]; ring
    have hself2 : det2 p2 p2 = 0 := by simp [det2]; ring
    have hfa : fa c = 1 / 3 := by
      dsimp [fa, c]; rw [det2_add_left, det2_smul_left, det2_smul_left, hself2, mul_zero, add_zero,
        mul_div_cancel_right₀ _ hdet_pos.ne']
    have hfb : fb c = 1 / 3 := by
      dsimp [fb, c]; rw [det2_add_right, det2_smul_right, det2_smul_right, hself1, mul_zero, zero_add,
        mul_div_cancel_right₀ _ hdet_pos.ne']
    exact ⟨by rw [hfa]; norm_num, by rw [hfb]; norm_num, by rw [hfa, hfb]; norm_num⟩
  exact ⟨c, interior_mono hS_sub (hS_open.interior_eq.symm ▸ hc_mem)⟩

end WC

end PartW2

section PartH6
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- closed star -/
def Cst {n : ℕ} (K : EuclideanComplex n) (w : En n) : Set K.polyhedron :=
  {x | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier}

abbrev Ost {n : ℕ} (K : EuclideanComplex n) (w : En n) : Set K.polyhedron := WC.openStar K w

structure PChart {n : ℕ} (K : EuclideanComplex n) (w : En n) (F : EuclideanComplex 2)
    (φ : K.polyhedron → E2) (ψ : E2 → K.polyhedron) : Prop where
  fin : F.IsFinite
  φc : ContinuousOn φ (Cst K w)
  ψc : ContinuousOn ψ F.polyhedron
  φm : ∀ x ∈ Cst K w, φ x ∈ F.polyhedron ∧ ψ (φ x) = x
  ψm : ∀ z ∈ F.polyhedron, ψ z ∈ Cst K w ∧ φ (ψ z) = z
  φa : ∀ σ ∈ K.simplices, w ∈ σ.vertices → ∃ B : En n →ᵃ[ℝ] E2, ∀ x : K.polyhedron, x.1 ∈ σ.carrier → φ x = B x.1
  ψa : ∀ τ ∈ F.simplices, ∃ A : E2 →ᵃ[ℝ] En n, ∀ z ∈ τ.carrier, (ψ z).1 = A z
  w0 : ∀ h : w ∈ K.polyhedron, φ ⟨w, h⟩ = 0
  conv : ∀ y ∈ Ost K w, ∃ δ > 0, Convex ℝ (ball (φ y) δ ∩ F.polyhedron) ∧
    ∀ z ∈ ball (φ y) δ ∩ F.polyhedron, ψ z ∈ Ost K w
  int : ∀ z ∈ F.polyhedron, z ∈ closure (interior F.polyhedron)

lemma fan_fin {k : ℕ} (hk : 2 ≤ k) (isCycle : Bool) (hcyc : isCycle = true → 3 ≤ k) :
    (WC.planarFan hk isCycle hcyc).IsFinite := by
  have heq : (WC.planarFan hk isCycle hcyc).simplices =
      ⋃ j ∈ (Finset.range (WC.fanNumTris k isCycle) : Set ℕ),
        {σ : Moise.Simplex 2 | σ.IsFace (WC.fanTri hk isCycle hcyc j)} := by
    ext σ; simp [WC.planarFan, Finset.mem_range]
  rw [EuclideanComplex.IsFinite, heq]
  refine (Finset.finite_toSet (Finset.range (WC.fanNumTris k isCycle))).biUnion fun j _ => ?_
  refine Set.Finite.of_finite_image (f := Moise.Simplex.vertices) ?_ (fun a _ b _ h => WC.simplex_ext_inj h)
  refine (Finset.finite_toSet (WC.fanTri hk isCycle hcyc j).vertices.powerset).subset ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hσ)

lemma carrier_compact {n : ℕ} (σ : Simplex n) : IsCompact σ.carrier :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.vertices.finite_toSet

lemma face_sub {n : ℕ} {σ τ : Simplex n} (h : σ.IsFace τ) : σ.carrier ⊆ τ.carrier :=
  convexHull_mono (Finset.coe_subset.mpr h)

lemma carrier_sub {n : ℕ} {K : EuclideanComplex n} {σ : Simplex n} (h : σ ∈ K.simplices) : σ.carrier ⊆ K.polyhedron :=
  fun x hx => mem_iUnion₂.2 ⟨σ, h, hx⟩

lemma poly_compact {n : ℕ} {K : EuclideanComplex n} (h : K.IsFinite) : IsCompact K.polyhedron :=
  Set.Finite.isCompact_biUnion h fun σ _ => carrier_compact σ

lemma Ost_Cst {n : ℕ} (K : EuclideanComplex n) (w : En n) : Ost K w ⊆ Cst K w := by
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 x.2
  exact ⟨σ, hσ, hx σ hσ hxσ, hxσ⟩

lemma exists_pchart {n : ℕ} (K : EuclideanComplex n) (hK : IsTriangulatedManifold 2 K) {w : En n} (hw : w ∈ K.vertices) :
    ∃ F φ ψ, PChart K w F φ ψ := by
  classical
  obtain ⟨k, hk, isC, hcyc, Φ, p0, pst, pA, pB⟩ := WC.vertex_star_pl_chart K hK hw
  have hwP : w ∈ K.polyhedron := by
    obtain ⟨σ, hσ, hwσ⟩ := mem_iUnion₂.1 hw
    exact carrier_sub hσ (subset_convexHull ℝ _ hwσ)
  let F := WC.planarFan hk isC hcyc
  have hCst : ∀ x, x ∈ Cst K w ↔ x ∈ {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier} := fun x => Iff.rfl
  set φ : K.polyhedron → E2 := fun x => if h : x ∈ Cst K w then (Φ.symm ⟨x, h⟩).1 else 0 with hφ
  set ψ : E2 → K.polyhedron := fun z => if h : z ∈ F.polyhedron then (Φ ⟨z, h⟩).1 else ⟨w, hwP⟩ with hψ
  have φe : ∀ x (h : x ∈ Cst K w), φ x = (Φ.symm ⟨x, h⟩).1 := fun x h => dif_pos h
  have ψe : ∀ z (h : z ∈ F.polyhedron), ψ z = (Φ ⟨z, h⟩).1 := fun z h => dif_pos h
  have φm : ∀ x ∈ Cst K w, φ x ∈ F.polyhedron ∧ ψ (φ x) = x := by
    intro x hx
    have h1 : φ x ∈ F.polyhedron := by rw [φe x hx]; exact (Φ.symm ⟨x, hx⟩).2
    refine ⟨h1, ?_⟩
    rw [ψe _ h1]
    have : (⟨φ x, h1⟩ : F.polyhedron) = Φ.symm ⟨x, hx⟩ := Subtype.ext (φe x hx)
    rw [this, Φ.apply_symm_apply]
  have ψm : ∀ z ∈ F.polyhedron, ψ z ∈ Cst K w ∧ φ (ψ z) = z := by
    intro z hz
    have h1 : ψ z ∈ Cst K w := by rw [ψe z hz]; exact (Φ ⟨z, hz⟩).2
    refine ⟨h1, ?_⟩
    rw [φe _ h1]
    have : (⟨ψ z, h1⟩ : {x : K.polyhedron | ∃ σ ∈ K.simplices, w ∈ σ.vertices ∧ x.1 ∈ σ.carrier}) = Φ ⟨z, hz⟩ :=
      Subtype.ext (ψe z hz)
    rw [this, Φ.symm_apply_apply]
  refine ⟨F, φ, ψ, fan_fin hk isC hcyc, ?_, ?_, φm, ψm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.symm.continuous).congr fun x => (φe x.1 x.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.continuous).congr fun x => (ψe x.1 x.2).symm
  · intro σ hσ hwσ
    obtain ⟨j, hj, B, hB⟩ := pB σ hσ hwσ
    refine ⟨B, fun x hx => ?_⟩
    have h1 : x ∈ Cst K w := ⟨σ, hσ, hwσ, hx⟩
    rw [φe x h1]; exact hB ⟨x, h1⟩ hx
  · rintro τ ⟨j, hj, hτ⟩
    obtain ⟨A, hA⟩ := pA j hj
    refine ⟨A, fun z hz => ?_⟩
    have h1 : z ∈ F.polyhedron := carrier_sub (K := F) ⟨j, hj, hτ⟩ hz
    rw [ψe z h1]; exact hA ⟨z, h1⟩ (face_sub hτ hz)
  · intro h
    have h0 : (0 : E2) ∈ F.polyhedron := by
      have hn : 0 < WC.fanNumTris k isC := by
        unfold WC.fanNumTris; split_ifs <;> omega
      refine carrier_sub (K := F) (σ := WC.fanTri hk isC hcyc 0) ⟨0, hn, subset_rfl⟩ (subset_convexHull ℝ _ ?_)
      exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    have h1 : ψ 0 = ⟨w, h⟩ := by rw [ψe 0 h0]; exact Subtype.ext (p0 h0)
    rw [← h1]; exact (ψm 0 h0).2
  · intro y hy
    have hyC := Ost_Cst K w hy
    have h1 := (φm y hyC)
    have h2 : (Φ ⟨φ y, h1.1⟩).1 = y := by rw [← ψe _ h1.1]; exact h1.2
    obtain ⟨δ, hδ, hc, hs⟩ := WC.openStar_fan_convex_nbhd hk isC hcyc h1.1 ((pst ⟨φ y, h1.1⟩).1 (by rw [h2]; exact hy))
    refine ⟨δ, hδ, hc, fun z hz => ?_⟩
    rw [ψe z hz.2]
    exact (pst ⟨z, hz.2⟩).2 (hs z hz)
  · intro z hz
    obtain ⟨τ, ⟨j, hj, hτ⟩, hzτ⟩ := mem_iUnion₂.1 hz
    have h1 := face_sub hτ hzτ
    have h2 := (convex_convexHull ℝ ((WC.fanTri hk isC hcyc j).vertices : Set E2)).closure_interior_eq_closure_of_nonempty_interior
      (WC.fanTri_nonempty_interior hk isC hcyc j)
    have h3 : z ∈ closure (interior (WC.fanTri hk isC hcyc j).carrier) := by
      show z ∈ closure (interior (convexHull ℝ _)); rw [h2]; exact subset_closure h1
    exact closure_mono (interior_mono (carrier_sub (K := F) ⟨j, hj, subset_rfl⟩)) h3

end Rado

end PartH6

section PartH7
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {n : ℕ} {K : EuclideanComplex n} {w : En n} {F : EuclideanComplex 2} {φ : K.polyhedron → E2} {ψ : E2 → K.polyhedron}

lemma Ost_open (K : EuclideanComplex n) (w : En n) : IsOpen (Ost K w) := WC.isOpen_openStar K w

lemma PChart.φi (h : PChart K w F φ ψ) : InjOn φ (Cst K w) := fun x hx y hy hxy => by
  rw [← (h.φm x hx).2, ← (h.φm y hy).2, hxy]

lemma PChart.ψi (h : PChart K w F φ ψ) : InjOn ψ F.polyhedron := fun x hx y hy hxy => by
  rw [← (h.ψm x hx).2, ← (h.ψm y hy).2, hxy]

lemma PChart.nh (h : PChart K w F φ ψ) {x : K.polyhedron} (hx : x ∈ Ost K w) {U : Set E2} (hU : U ∈ 𝓝 (φ x)) :
    φ ⁻¹' U ∩ Ost K w ∈ 𝓝 x := by
  have h1 : ContinuousAt φ x := h.φc.continuousAt (mem_of_superset ((Ost_open K w).mem_nhds hx) (Ost_Cst K w))
  exact inter_mem (h1 hU) ((Ost_open K w).mem_nhds hx)

lemma pc_face (h : PChart K w F φ ψ) {η : Q2 → E2} (hη : IsFace η) (h1 : Dk η ⊆ F.polyhedron)
    (h2 : ∀ z ∈ Bl η, ψ z ∈ Ost K w) : IsFace (ψ ∘ η) := by
  have hm : MapsTo η (closedBall 0 1) F.polyhedron := fun q hq => h1 ⟨q, hq, rfl⟩
  refine ⟨h.ψc.comp hη.cont hm, h.ψi.comp hη.inj hm, ?_⟩
  have h3 : ψ ∘ η '' ball 0 1 = Ost K w ∩ φ ⁻¹' (η '' ball 0 1) := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨h2 (η q) ⟨q, hq, rfl⟩, ?_⟩
      show φ (ψ (η q)) ∈ η '' ball 0 1
      rw [(h.ψm _ (hm (ball_subset_closedBall hq))).2]; exact ⟨q, hq, rfl⟩
    · rintro ⟨hx, q, hq, hqe⟩
      refine ⟨q, hq, ?_⟩
      show ψ (η q) = x
      rw [hqe]; exact (h.φm x (Ost_Cst K w hx)).2
  rw [h3]
  exact (h.φc.mono (Ost_Cst K w)).isOpen_inter_preimage (Ost_open K w) hη.op

lemma pc_int (h : PChart K w F φ ψ) {y : K.polyhedron} (hy : y ∈ Ost K w) :
    y ∈ Intr K.polyhedron ↔ φ y ∈ interior F.polyhedron := by
  constructor
  · rintro ⟨θ, hθ, q, hq, rfl⟩
    have hU : ball (0:Q2) 1 ∩ θ ⁻¹' (Ost K w) ∈ 𝓝 q :=
      ((hθ.cont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball (Ost_open K w)).mem_nhds ⟨hq, hy⟩
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    have hθ' := hθ.sc hr (fun x hx => ball_subset_closedBall (hrs hx).1)
    have hD : Dk (θ ∘ Rado.sc q r) ⊆ Ost K w := by
      rw [Dk, image_comp, sc_closedBall q hr]
      rintro _ ⟨x, hx, rfl⟩; exact (hrs hx).2
    have h1 := iod_face hθ' (f := φ) (h.φc.mono (hD.trans (Ost_Cst K w))) (h.φi.mono (hD.trans (Ost_Cst K w)))
    refine mem_interior.2 ⟨_, ?_, h1.op, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.φm _ (Ost_Cst K w (hD ⟨x, ball_subset_closedBall hx, rfl⟩))).1
    · have : q ∈ Rado.sc q r '' ball 0 1 := by rw [sc_ball q hr]; exact mem_ball_self hr
      obtain ⟨p, hp, hpe⟩ := this
      exact ⟨p, hp, by show φ (θ (Rado.sc q r p)) = _; rw [hpe]⟩
  · intro hi
    obtain ⟨δ, hδ, hc, hs⟩ := h.conv y hy
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (isOpen_interior.mem_nhds hi) (ball_mem_nhds (φ y) hδ))
    obtain ⟨η, hη, e1, e2, e3⟩ := convex_face (convex_closedBall (φ y) r) (isCompact_closedBall _ _)
      (by rw [interior_closedBall _ hr.ne']; exact ⟨φ y, mem_ball_self hr⟩)
    have h1 : Dk η ⊆ F.polyhedron := by rw [e1]; exact fun z hz => interior_subset (hrs hz).1
    refine ⟨ψ ∘ η, pc_face h hη h1 ?_, ?_⟩
    · intro z hz; have hz' := Bl_sub _ hz; exact hs z ⟨(hrs (e1.subset hz')).2, h1 hz'⟩
    · rw [Bl, image_comp]
      refine ⟨φ y, ?_, (h.φm y (Ost_Cst K w hy)).2⟩
      show φ y ∈ Bl η
      rw [e2, interior_closedBall _ hr.ne']; exact mem_ball_self hr

lemma pc_seg (h : PChart K w F φ ψ) {y : K.polyhedron} (hy : y ∈ Ost K w) {δ : ℝ} (hδ : 0 < δ)
    (hc : Convex ℝ (ball (φ y) δ ∩ F.polyhedron)) (hs : ∀ z ∈ ball (φ y) δ ∩ F.polyhedron, ψ z ∈ Ost K w)
    {p : E2} (hp : p ∈ ball (φ y) δ) (hpi : p ∈ interior F.polyhedron) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    φ y + t • (p - φ y) ∈ interior F.polyhedron ∧ ψ (φ y + t • (p - φ y)) ∈ Ost K w ∩ Intr K.polyhedron := by
  have hy1 : φ y ∈ ball (φ y) δ ∩ F.polyhedron := ⟨mem_ball_self hδ, (h.φm y (Ost_Cst K w hy)).1⟩
  have hp' : p ∈ interior (ball (φ y) δ ∩ F.polyhedron) := by
    rw [interior_inter, interior_eq_iff_isOpen.2 isOpen_ball]; exact ⟨hp, hpi⟩
  have h1 := hc.add_smul_sub_mem_interior hy1 hp' ht
  have h2 := interior_subset h1
  have h3 : φ y + t • (p - φ y) ∈ interior F.polyhedron := interior_mono inter_subset_right h1
  refine ⟨h3, hs _ h2, ?_⟩
  rw [pc_int h (hs _ h2), (h.ψm _ h2.2).2]; exact h3

/-! edges -/
noncomputable def mkp (K : EuclideanComplex n) [Nonempty K.polyhedron] (x : En n) : K.polyhedron := by
  classical exact if h : x ∈ K.polyhedron then ⟨x, h⟩ else Classical.arbitrary _

lemma mkp_val [Nonempty K.polyhedron] {x : En n} (h : x ∈ K.polyhedron) : (mkp K x).1 = x := by
  unfold mkp; rw [dif_pos h]

lemma mkp_eq [Nonempty K.polyhedron] (x : K.polyhedron) : mkp K x.1 = x := Subtype.ext (mkp_val x.2)

lemma mkp_cont [Nonempty K.polyhedron] : ContinuousOn (mkp K) K.polyhedron := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_id.congr fun x => (mkp_eq x).symm

def sg (v w : En n) (t : ℝ) : En n := v + t • (w - v)

lemma sg0 (v w : En n) : sg v w 0 = v := by simp [sg]
lemma sg1 (v w : En n) : sg v w 1 = w := by simp [sg]
lemma sg_cont (v w : En n) : Continuous (sg v w) := by unfold sg; fun_prop
lemma sg_inj {v w : En n} (h : v ≠ w) : Function.Injective (sg v w) := by
  intro s t hst
  have h1 : (s - t) • (w - v) = 0 := by
    have : v + s • (w - v) = v + t • (w - v) := hst
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel this
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact absurd (sub_eq_zero.1 h2).symm h
lemma sg_symm (v w : En n) (t : ℝ) : sg v w (1 - t) = sg w v t := by unfold sg; module
lemma sg_affine {m : ℕ} (A : En n →ᵃ[ℝ] En m) (v w : En n) (t : ℝ) : A (sg v w t) = sg (A v) (A w) t := by
  have h1 : sg v w t = AffineMap.lineMap v w t := by simp [sg, AffineMap.lineMap_apply, add_comm]
  have h2 : sg (A v) (A w) t = AffineMap.lineMap (A v) (A w) t := by simp [sg, AffineMap.lineMap_apply, add_comm]
  rw [h1, h2, AffineMap.apply_lineMap]

/-- `[v,w]` is an edge of `K` -/
def IsE (K : EuclideanComplex n) (v w : En n) : Prop := v ≠ w ∧ ∃ e ∈ K.simplices, e.vertices = {v, w}

lemma IsE.symm {v w : En n} (h : IsE K v w) : IsE K w v := by
  obtain ⟨h1, e, he, hv⟩ := h
  exact ⟨h1.symm, e, he, by rw [hv, Finset.pair_comm]⟩

lemma seg_sg {v w : En n} : segment ℝ v w = sg v w '' Icc 0 1 := by
  rw [segment_eq_image']; rfl

lemma pair_carrier {e : Simplex n} {v w : En n} (hv : e.vertices = {v, w}) : e.carrier = sg v w '' Icc 0 1 := by
  rw [← seg_sg, Simplex.carrier, hv, Finset.coe_pair, convexHull_pair]

lemma single_carrier {e : Simplex n} {v : En n} (hv : e.vertices = {v}) : e.carrier = {v} := by
  rw [Simplex.carrier, hv, Finset.coe_singleton, convexHull_singleton]

lemma IsE.mem {v w : En n} (h : IsE K v w) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : sg v w t ∈ K.polyhedron := by
  obtain ⟨h1, e, he, hv⟩ := h
  exact carrier_sub he (by rw [pair_carrier hv]; exact ⟨t, ht, rfl⟩)

lemma fpair {X : Type*} [DecidableEq X] {s : Finset X} {a b : X} (h : s ⊆ {a, b}) : s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a, b} := by
  have h1 : (s : Set X) ⊆ {a, b} := by simpa using Finset.coe_subset.2 h
  rcases Set.subset_pair_iff_eq.1 h1 with h | h | h | h
  · left; exact Finset.coe_eq_empty.1 h
  · right; left; exact Finset.coe_injective (by simpa using h)
  · right; right; left; exact Finset.coe_injective (by simpa using h)
  · right; right; right; exact Finset.coe_injective (by simpa using h)

/-- a simplex containing an inner point of an edge contains the edge -/
lemma edge_in {v w : En n} {e σ : Simplex n} (hvw : v ≠ w) (he : e ∈ K.simplices) (hv : e.vertices = {v, w}) (hσ : σ ∈ K.simplices)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : sg v w t ∈ σ.carrier) : v ∈ σ.vertices ∧ w ∈ σ.vertices := by
  have h1 : sg v w t ∈ e.carrier := by rw [pair_carrier hv]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  obtain ⟨τ, hτ, hτe, hτσ, hτc⟩ := K.inter_face he hσ ⟨_, h1, h⟩
  have h2 : sg v w t ∈ τ.carrier := hτc ▸ ⟨h1, h⟩
  have h3 : τ.vertices = {v, w} := by
    have h4 : τ.vertices ⊆ {v, w} := hv ▸ hτe
    rcases fpair h4 with h5 | h5 | h5 | h5
    · exact absurd h5 τ.nonempty.ne_empty
    · rw [single_carrier h5, mem_singleton_iff] at h2
      have := sg_inj hvw (h2.trans (sg0 v w).symm); linarith [ht.1]
    · rw [single_carrier h5, mem_singleton_iff] at h2
      have := sg_inj hvw (h2.trans (sg1 v w).symm); linarith [ht.2]
    · exact h5
  constructor
  · exact hτσ (by rw [h3]; simp)
  · exact hτσ (by rw [h3]; simp)

variable [Nonempty K.polyhedron]

noncomputable def eg (K : EuclideanComplex n) [Nonempty K.polyhedron] (v w : En n) (t : ℝ) : K.polyhedron := mkp K (sg v w t)

lemma IsE.val {v w : En n} (h : IsE K v w) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (eg K v w t).1 = sg v w t := mkp_val (h.mem ht)

lemma IsE.cont {v w : En n} (h : IsE K v w) : ContinuousOn (eg K v w) (Icc 0 1) :=
  mkp_cont.comp (sg_cont v w).continuousOn fun t ht => h.mem ht

lemma IsE.inj {v w : En n} (h : IsE K v w) : InjOn (eg K v w) (Icc 0 1) := by
  intro s hs t ht hst
  have := congrArg Subtype.val hst
  rw [h.val hs, h.val ht] at this
  exact sg_inj h.1 this

lemma eg_symm (v w : En n) (t : ℝ) : eg K v w (1 - t) = eg K w v t := by unfold eg; rw [sg_symm]

lemma IsE.Ost {v w : En n} (h : IsE K v w) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : eg K v w t ∈ Ost K v := by
  intro σ hσ hx
  rw [h.val (Ico_subset_Icc_self ht)] at hx
  obtain ⟨h1, e, he, hv⟩ := h
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, sg0] at hx
    -- `v` is a vertex of `K`
    have hve : v ∈ e.vertices := by rw [hv]; simp
    let vs : Simplex n := ⟨{v}, by simp, by
      have := e.affineIndep.mono (s := (({v} : Finset (En n)) : Set (En n))) (t := (e.vertices : Set (En n)))
        (by simpa using hve)
      exact this⟩
    have hvs : vs ∈ K.simplices := K.face_closed he (by simpa [Simplex.IsFace, vs] using hve)
    obtain ⟨τ, hτ, hτv, hτσ, hτc⟩ := K.inter_face hvs hσ ⟨v, by rw [single_carrier (v := v) rfl]; rfl, hx⟩
    have : τ.vertices = {v} := by
      rcases Finset.subset_singleton_iff.1 hτv with h | h
      · exact absurd h τ.nonempty.ne_empty
      · exact h
    exact hτσ (by rw [this]; simp)
  · exact (edge_in h1 he hv hσ ⟨h0, ht.2⟩ hx).1

/-- an edge is either interior or contained in the boundary -/
lemma edge_int (hK : IsTriangulatedManifold 2 K) {v w : En n} (h : IsE K v w) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0:ℝ) 1)
    (hi : eg K v w t₀ ∈ Intr K.polyhedron) : ∀ t ∈ Ioo (0:ℝ) 1, eg K v w t ∈ Intr K.polyhedron := by
  have hvV : v ∈ K.vertices := by
    obtain ⟨h1, e, he, hv⟩ := h
    exact mem_iUnion₂.2 ⟨e, he, by rw [hv]; simp⟩
  obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K hK hvV
  have hec : ContinuousOn (eg K v w) (Ioo 0 1) := h.cont.mono Ioo_subset_Icc_self
  set T := {t ∈ Ioo (0:ℝ) 1 | eg K v w t ∈ Intr K.polyhedron} with hT
  have hTo : IsOpen T := hec.isOpen_inter_preimage isOpen_Ioo isOpen_Intr
  obtain ⟨B, hB⟩ : ∃ B : En n →ᵃ[ℝ] E2, ∀ t ∈ Icc (0:ℝ) 1, φ (eg K v w t) = sg (B v) (B w) t := by
    obtain ⟨h1, e, he, hv⟩ := h
    obtain ⟨B, hB⟩ := hP.φa e he (by rw [hv]; simp)
    refine ⟨B, fun t ht => ?_⟩
    have hval : (eg K v w t).1 = sg v w t := IsE.val ⟨h1, e, he, hv⟩ ht
    rw [hB _ (by rw [hval, pair_carrier hv]; exact ⟨t, ht, rfl⟩), hval, sg_affine]
  have hTc : IsOpen (Ioo (0:ℝ) 1 \ T) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hy : eg K v w t ∈ Ost K v := h.Ost ⟨ht.1.1.le, ht.1.2⟩
    obtain ⟨δ, hδ, hc, hs⟩ := hP.conv _ hy
    have hev : ∀ᶠ s in 𝓝 t, φ (eg K v w s) ∈ ball (φ (eg K v w t)) δ ∧ s ∈ Ioo (0:ℝ) 1 := by
      refine Filter.Eventually.and ?_ (isOpen_Ioo.mem_nhds ht.1)
      have h1 : ContinuousAt (eg K v w) t := hec.continuousAt (isOpen_Ioo.mem_nhds ht.1)
      have h2 := h1 (hP.nh hy (ball_mem_nhds _ hδ))
      filter_upwards [h2] with s hs using hs.1
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    refine Metric.mem_nhds_iff.2 ⟨ρ, hρ, fun s hs' => ?_⟩
    have hs1 := hρs hs'
    refine ⟨hs1.2, fun hsT => ht.2 ⟨ht.1, ?_⟩⟩
    -- `t` lies between `s` and `2t - s`
    have hs2 := hρs (y := 2 * t - s) (by
      rw [mem_ball] at hs'; rw [Real.dist_eq] at *
      have : 2 * t - s - t = -(s - t) := by ring
      rw [this, abs_neg]; exact hs')
    have mm : ∀ u ∈ Ioo (0:ℝ) 1, φ (eg K v w u) ∈ F.polyhedron := fun u hu =>
      (hP.φm _ (Ost_Cst K v (h.Ost ⟨hu.1.le, hu.2⟩))).1
    have h3 : φ (eg K v w s) ∈ interior (ball (φ (eg K v w t)) δ ∩ F.polyhedron) := by
      rw [interior_inter, interior_eq_iff_isOpen.2 isOpen_ball]
      exact ⟨hs1.1, (pc_int hP (h.Ost ⟨hs1.2.1.le, hs1.2.2⟩)).1 hsT.2⟩
    have h4 := hc.add_smul_sub_mem_interior (t := 1/2) ⟨hs2.1, mm _ hs2.2⟩ h3 (by norm_num)
    have h5 : φ (eg K v w (2*t-s)) + (1/2:ℝ) • (φ (eg K v w s) - φ (eg K v w (2*t-s))) = φ (eg K v w t) := by
      rw [hB _ (Ioo_subset_Icc_self hs2.2), hB _ (Ioo_subset_Icc_self hs1.2), hB _ (Ioo_subset_Icc_self ht.1)]
      unfold sg; module
    rw [h5] at h4
    exact (pc_int hP hy).2 (interior_mono inter_subset_right h4)
  intro t ht
  have h1 := isPreconnected_Ioo.subset_left_of_subset_union (s := Ioo (0:ℝ) 1) hTo hTc disjoint_sdiff_right
    (fun s hs => by by_cases h' : s ∈ T; exacts [Or.inl h', Or.inr ⟨hs, h'⟩]) ⟨t₀, ht₀, ht₀, hi⟩
  exact (h1 ht).2

end Rado

end PartH7

section PartH8
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {n m : ℕ} {K : EuclideanComplex n} [Nonempty K.polyhedron]

lemma Dk_comp {X Y : Type*} (f : X → Y) (θ : Q2 → X) : Dk (f ∘ θ) = f '' Dk θ := image_comp f θ _
lemma Bl_comp {X Y : Type*} (f : X → Y) (θ : Q2 → X) : Bl (f ∘ θ) = f '' Bl θ := image_comp f θ _
lemma Sp_comp {X Y : Type*} (f : X → Y) (θ : Q2 → X) : Sp (f ∘ θ) = f '' Sp θ := image_comp f θ _

lemma link_IsE {v w : En n} : w ∈ WC.linkVertices K v ↔ IsE K v w := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hv, hw, hne⟩ := (WC.mem_linkVertices_iff K v w).1 h
    obtain ⟨e, he, hev, -⟩ := WC.linkEdge_simplex_exists K h
    exact ⟨hne.symm, e, he, hev⟩
  · rintro ⟨hne, e, he, hv⟩
    exact (WC.mem_linkVertices_iff K v w).2 ⟨e, he, by rw [hv]; simp, by rw [hv]; simp, hne.symm⟩

lemma two_edges (hK : IsTriangulatedManifold 2 K) {v : En n} (hv : v ∈ K.vertices) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ IsE K v w₁ ∧ IsE K v w₂ := by
  classical
  obtain ⟨w, hw⟩ := WC.linkVertices_nonempty K hK hv
  obtain ⟨hne, e, he, hev⟩ := link_IsE.1 hw
  have hdim : e.dim = 1 := by rw [Simplex.dim, hev, Finset.card_pair hne]
  obtain ⟨τ, hτ, hτe, hτd⟩ := (triangulated_manifold2_edge_cofaces K hK he hdim).1
  have hc : τ.vertices.card = 3 := by rw [Simplex.dim] at hτd; omega
  have h1 : ∃ x ∈ τ.vertices, x ∉ ({v, w} : Finset (En n)) := by
    by_contra h; push Not at h
    have := Finset.card_le_card (show τ.vertices ⊆ {v, w} from h)
    rw [Finset.card_pair hne] at this; omega
  obtain ⟨x, hx, hx'⟩ := h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
  refine ⟨w, x, fun h => hx'.2 h.symm, ⟨hne, e, he, hev⟩, link_IsE.1 ((WC.mem_linkVertices_iff K v x).2 ⟨τ, hτ, hτe ?_, hx, hx'.1⟩)⟩
  rw [hev]; simp

/-- interior edges -/
def IntE (K : EuclideanComplex n) [Nonempty K.polyhedron] (v w : En n) : Prop :=
  IsE K v w ∧ ∀ t ∈ Ioo (0:ℝ) 1, eg K v w t ∈ Intr K.polyhedron

lemma IntE.symm {v w : En n} (h : IntE K v w) : IntE K w v :=
  ⟨h.1.symm, fun t ht => by rw [← eg_symm]; exact h.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

lemma eg0 {v w : En n} (h : IsE K v w) {vh : K.polyhedron} (hv : vh.1 = v) : eg K v w 0 = vh :=
  Subtype.ext (by rw [h.val (by simp), sg0, hv])

lemma intE_of_vert (hK : IsTriangulatedManifold 2 K) {v w : En n} (h : IsE K v w) {vh : K.polyhedron} (hv : vh.1 = v)
    (hi : vh ∈ Intr K.polyhedron) : IntE K v w := by
  have h1 : ContinuousWithinAt (eg K v w) (Icc 0 1) 0 := h.cont 0 (by simp)
  have h2 : ∀ᶠ t in 𝓝[Icc 0 1] (0:ℝ), eg K v w t ∈ Intr K.polyhedron :=
    h1.eventually (by rw [eg0 h hv]; exact isOpen_Intr.mem_nhds hi)
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), eg K v w t ∈ Intr K.polyhedron := by
    have : 𝓝[>] (0:ℝ) = 𝓝[Ioo 0 1] 0 := (nhdsWithin_Ioo_eq_nhdsGT zero_lt_one).symm
    rw [this]; exact h2.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
  obtain ⟨t, ht, ht'⟩ := (h3.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨h, edge_int hK h ht' ht⟩

lemma vert_nbhd (hK : IsTriangulatedManifold 2 K) {v : En n} (hvV : v ∈ K.vertices) {vh : K.polyhedron} (hv : vh.1 = v)
    {W : Set K.polyhedron} (hW : W ∈ 𝓝 vh) :
    ∃ θ : Q2 → K.polyhedron, IsFace θ ∧ Dk θ ⊆ W ∩ Ost K v ∧ (vh ∈ Bl θ ∨ vh ∈ Sp θ) ∧
      (∃ W₁ ∈ 𝓝 vh, ∀ x ∈ W₁, x ∈ Dk θ ∧ (x ∈ Sp θ → x ∉ Intr K.polyhedron)) ∧
      ∀ w, IntE K v w → ∃ s ∈ Ioo (0:ℝ) 1, Ray θ vh fun t => eg K v w (s * t) := by
  obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K hK hvV
  have hvO : vh ∈ Ost K v := by
    subst hv; exact WC.mem_openStar_self K hvV vh.2
  have hvC := Ost_Cst K v hvO
  have hφv : φ vh = 0 := by subst hv; exact hP.w0 vh.2
  have h0F : (0:E2) ∈ F.polyhedron := hφv ▸ (hP.φm vh hvC).1
  have hψ0 : ψ 0 = vh := by rw [← hφv]; exact (hP.φm vh hvC).2
  obtain ⟨δ, hδ, hc, hs⟩ := hP.conv vh hvO
  rw [hφv] at hc hs
  -- small radius
  have h1 : ψ ⁻¹' W ∈ 𝓝[F.polyhedron] (0:E2) := (hP.ψc 0 h0F).preimage_mem_nhdsWithin (by rw [hψ0]; exact hW)
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r := min (r₀/2) (δ/2) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hrr : r < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (by linarith)
  have hFc : IsCompact F.polyhedron := poly_compact hP.fin
  have hC : Convex ℝ (closedBall (0:E2) r ∩ F.polyhedron) := by
    have : closedBall (0:E2) r ∩ F.polyhedron = closedBall 0 r ∩ (ball 0 δ ∩ F.polyhedron) := by
      ext z; constructor
      · rintro ⟨a, b⟩; exact ⟨a, closedBall_subset_ball hrδ a, b⟩
      · rintro ⟨a, b⟩; exact ⟨a, b.2⟩
    rw [this]; exact (convex_closedBall _ _).inter hc
  have hCc : IsCompact (closedBall (0:E2) r ∩ F.polyhedron) := hFc.inter_left isClosed_closedBall
  have hCi : interior (closedBall (0:E2) r ∩ F.polyhedron) = ball 0 r ∩ interior F.polyhedron := by
    rw [interior_inter, interior_closedBall _ hr0.ne']
  obtain ⟨η, hη, e1, e2, e3⟩ := convex_face hC hCc (by
    rw [hCi]
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 (hP.int 0 h0F) (ball 0 r) (ball_mem_nhds _ hr0)
    exact ⟨z, hz, hz'⟩)
  have hDF : Dk η ⊆ F.polyhedron := by rw [e1]; exact inter_subset_right
  have hDO : ∀ z ∈ Dk η, ψ z ∈ Ost K v := by
    intro z hz; rw [e1] at hz
    exact hs z ⟨closedBall_subset_ball hrδ hz.1, hz.2⟩
  have hθ := pc_face hP hη hDF fun z hz => hDO z (Bl_sub _ hz)
  have hD : Dk (ψ ∘ η) = ψ '' (closedBall (0:E2) r ∩ F.polyhedron) := by rw [Dk_comp, e1]
  have hB : Bl (ψ ∘ η) = ψ '' (ball 0 r ∩ interior F.polyhedron) := by rw [Bl_comp, ← hCi, ← e2]
  have hS : Sp (ψ ∘ η) = ψ '' (frontier (closedBall (0:E2) r ∩ F.polyhedron)) := by rw [Sp_comp, ← e3]
  have hfr : ∀ z ∈ closedBall (0:E2) r ∩ F.polyhedron, z ∉ ball (0:E2) r ∩ interior F.polyhedron →
      z ∈ frontier (closedBall (0:E2) r ∩ F.polyhedron) := by
    intro z h1 h2; rw [hCc.isClosed.frontier_eq, hCi]; exact ⟨h1, h2⟩
  refine ⟨ψ ∘ η, hθ, ?_, ?_, ⟨φ ⁻¹' (ball 0 r) ∩ Ost K v, hP.nh hvO (by rw [hφv]; exact ball_mem_nhds _ hr0), ?_⟩, ?_⟩
  · rw [hD]; rintro _ ⟨z, hz, rfl⟩
    exact ⟨hr₀s ⟨closedBall_subset_ball hrr hz.1, hz.2⟩, hs z ⟨closedBall_subset_ball hrδ hz.1, hz.2⟩⟩
  · have h0 : vh ∈ Dk (ψ ∘ η) := by rw [hD]; exact ⟨0, ⟨mem_closedBall_self hr0.le, h0F⟩, hψ0⟩
    rwa [Dk, IsFace.union] at h0
  · rintro x ⟨hx1, hx2⟩
    have hxm := hP.φm x (Ost_Cst K v hx2)
    refine ⟨?_, ?_⟩
    · rw [hD]; exact ⟨φ x, ⟨ball_subset_closedBall hx1, hxm.1⟩, hxm.2⟩
    · intro hxS hxI
      have h2 : x ∈ Bl (ψ ∘ η) := by
        rw [hB]; exact ⟨φ x, ⟨hx1, (pc_int hP hx2).1 hxI⟩, hxm.2⟩
      exact Bl_Sp hθ h2 hxS
  · intro w hw
    obtain ⟨hE, hI⟩ := hw
    obtain ⟨B, hB'⟩ : ∃ p : E2, ∀ t ∈ Icc (0:ℝ) 1, φ (eg K v w t) = t • p := by
      obtain ⟨h1, e, he, hev⟩ := hE
      obtain ⟨B, hB⟩ := hP.φa e he (by rw [hev]; simp)
      have hh : ∀ t ∈ Icc (0:ℝ) 1, φ (eg K v w t) = sg (B v) (B w) t := by
        intro t ht
        have hval : (eg K v w t).1 = sg v w t := IsE.val ⟨h1, e, he, hev⟩ ht
        rw [hB _ (by rw [hval, pair_carrier hev]; exact ⟨t, ht, rfl⟩), hval, sg_affine]
      have h0 : B v = 0 := by
        have := hh 0 (by simp)
        rw [sg0, eg0 ⟨h1, e, he, hev⟩ hv, hφv] at this; exact this.symm
      refine ⟨B w, fun t ht => ?_⟩
      rw [hh t ht, h0]; simp [sg]
    have hpos : ∀ t ∈ Icc (0:ℝ) 1, eg K v w t ∈ Cst K v := by
      intro t ht
      obtain ⟨h1, e, he, hev⟩ := hE
      have hval : (eg K v w t).1 = sg v w t := IsE.val ⟨h1, e, he, hev⟩ ht
      exact ⟨e, he, by rw [hev]; simp, by rw [hval, pair_carrier hev]; exact ⟨t, ht, rfl⟩⟩
    have hBδ : δ ≤ ‖B‖ := by
      by_contra hlt
      push Not at hlt
      have h1 := hB' 1 (by simp)
      rw [one_smul] at h1
      have h2 := hP.φm _ (hpos 1 (by simp))
      have h3 := hs (φ (eg K v w 1)) ⟨by rw [h1, mem_ball_zero_iff]; exact hlt, h2.1⟩
      rw [h2.2] at h3
      -- `w` is not in the open star of `v`
      obtain ⟨hne, e, he, hev⟩ := hE.symm
      have := hE.symm.Ost (t := 0) (by simp)
      have hwe : eg K v w 1 = eg K w v 0 := by rw [← eg_symm]; norm_num
      -- vertex simplex
      have hwv : w ∈ e.vertices := by rw [hev]; simp
      let vs : Simplex n := ⟨{w}, by simp, by
        have := e.affineIndep.mono (s := (({w} : Finset (En n)) : Set (En n))) (t := (e.vertices : Set (En n)))
          (by simpa using hwv)
        exact this⟩
      have hvs : vs ∈ K.simplices := K.face_closed he (by simpa [Simplex.IsFace, vs] using hwv)
      have h4 := h3 vs hvs (by rw [hE.val (by simp), sg1, single_carrier (v := w) rfl]; rfl)
      exact hne.symm (by simpa [vs] using h4)
    have hBp : 0 < ‖B‖ := hδ.trans_le hBδ
    have hs1 : r / ‖B‖ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr0 hBp, by rw [div_lt_one hBp]; linarith⟩
    have hst : ∀ t ∈ Icc (0:ℝ) 1, r / ‖B‖ * t ∈ Ico (0:ℝ) 1 := fun t ht =>
      ⟨mul_nonneg hs1.1.le ht.1, by nlinarith [hs1.1, hs1.2, ht.2, ht.1]⟩
    have hval : ∀ t ∈ Icc (0:ℝ) 1, φ (eg K v w (r / ‖B‖ * t)) = (r / ‖B‖ * t) • B := fun t ht =>
      hB' _ (Ico_subset_Icc_self (hst t ht))
    have hnorm : ∀ t ∈ Icc (0:ℝ) 1, ‖φ (eg K v w (r / ‖B‖ * t))‖ = r * t := by
      intro t ht
      rw [hval t ht, norm_smul, Real.norm_of_nonneg (hst t ht).1]; field_simp
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, φ (eg K v w (r / ‖B‖ * t)) ∈ closedBall (0:E2) r ∩ F.polyhedron ∧
        ψ (φ (eg K v w (r / ‖B‖ * t))) = eg K v w (r / ‖B‖ * t) := by
      intro t ht
      have := hP.φm _ (hpos _ (Ico_subset_Icc_self (hst t ht)))
      refine ⟨⟨?_, this.1⟩, this.2⟩
      rw [mem_closedBall_zero_iff, hnorm t ht]; nlinarith [ht.2]
    refine ⟨r / ‖B‖, hs1, ?_, ?_, ?_, ?_, ?_⟩
    · exact hE.cont.comp (by fun_prop) fun t ht => Ico_subset_Icc_self (hst t ht)
    · intro s hs t ht hst'
      have := hE.inj (Ico_subset_Icc_self (hst s hs)) (Ico_subset_Icc_self (hst t ht)) hst'
      exact mul_left_cancel₀ hs1.1.ne' this
    · simp only [mul_zero]; exact eg0 hE hv
    · rw [hS]
      have h1m : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
      refine ⟨_, hfr _ (hmem 1 h1m).1 ?_, (hmem 1 h1m).2⟩
      rintro ⟨h2, -⟩
      rw [mem_ball_zero_iff, hnorm 1 h1m] at h2; linarith
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Icc_self ht
      rw [hB]
      refine ⟨_, ⟨?_, ?_⟩, (hmem t ht').2⟩
      · rw [mem_ball_zero_iff, hnorm t ht']; nlinarith [ht.2]
      · have hpos' : 0 < r / ‖B‖ * t := mul_pos hs1.1 ht.1
        exact (pc_int hP (hE.Ost (hst t ht'))).1 (hI _ ⟨hpos', (hst t ht').2⟩)

/-- last exit from a small ball -/
lemma last_exit {c : ℝ → E2} (hc : ContinuousOn c (Icc 0 1)) {q : E2} {r : ℝ} (hr : 0 < r) (h0 : c 0 = q)
    (h1 : r < ‖c 1 - q‖) : ∃ τ ∈ Ioo (0:ℝ) 1, ‖c τ - q‖ = r ∧ ∀ t ∈ Ioc τ 1, r < ‖c t - q‖ := by
  have hf : ContinuousOn (fun t => ‖c t - q‖) (Icc 0 1) := (hc.sub continuousOn_const).norm
  have hcl : IsCompact (Icc (0:ℝ) 1 ∩ (fun t => ‖c t - q‖) ⁻¹' Iic r) :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨τ, hτ, hmax⟩ := hcl.exists_isGreatest ⟨0, by simp, by simp [h0, hr.le]⟩
  have hgt : ∀ t ∈ Ioc τ 1, r < ‖c t - q‖ := by
    intro t ht
    by_contra h; push Not at h
    have := hmax ⟨⟨hτ.1.1.trans ht.1.le, ht.2⟩, h⟩
    linarith [ht.1]
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτ.1.2 ?_
    rintro rfl; have : ‖c 1 - q‖ ≤ r := hτ.2; linarith
  have hge : r ≤ ‖c τ - q‖ := by
    have h2 : Tendsto (fun t => ‖c t - q‖) (𝓝[Ioc τ 1] τ) (𝓝 ‖c τ - q‖) :=
      (hf τ hτ.1).mono fun t ht => ⟨hτ.1.1.trans ht.1.le, ht.2⟩
    haveI : (𝓝[Ioc τ 1] τ).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hτ1]; infer_instance
    exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun t ht => (hgt t ht).le)
  have he : ‖c τ - q‖ = r := le_antisymm hτ.2 hge
  refine ⟨τ, ⟨lt_of_le_of_ne hτ.1.1 ?_, hτ1⟩, he, hgt⟩
  rintro rfl; rw [h0, sub_self, norm_zero] at he; linarith

noncomputable def rad (c : ℝ → E2) (q : E2) (τ : ℝ) : ℝ → E2 := fun t => if t ≤ τ then q + (t/τ) • (c τ - q) else c t

lemma rad_l {c : ℝ → E2} {q : E2} {τ t : ℝ} (h : t ≤ τ) : rad c q τ t = q + (t/τ) • (c τ - q) := if_pos h
lemma rad_r {c : ℝ → E2} {q : E2} {τ t : ℝ} (hτ : 0 < τ) (h : τ ≤ t) : rad c q τ t = c t := by
  rcases h.eq_or_lt with h | h
  · rw [rad_l h.symm.le, ← h, div_self hτ.ne', one_smul]; abel
  · exact if_neg (not_le.2 h)

lemma rad_cont {c : ℝ → E2} {q : E2} {τ : ℝ} (hc : ContinuousOn c (Icc 0 1)) (hτ : τ ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (rad c q τ) (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc hτ.1.le hτ.2.le]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have : ContinuousOn (fun t : ℝ => q + (t/τ) • (c τ - q)) (Icc 0 τ) := by fun_prop
    exact this.congr fun t ht => rad_l ht.2
  · exact (hc.mono (Icc_subset_Icc_left hτ.1.le)).congr fun t ht => rad_r hτ.1 ht.1

lemma rad_norm {c : ℝ → E2} {q : E2} {τ t r : ℝ} (hτ : 0 < τ) (hr : ‖c τ - q‖ = r) (h : t ≤ τ) (h0 : 0 ≤ t) :
    ‖rad c q τ t - q‖ = t/τ * r := by
  rw [rad_l h, add_sub_cancel_left, norm_smul, hr, Real.norm_of_nonneg (div_nonneg h0 hτ.le)]

lemma rad_inj {c : ℝ → E2} {q : E2} {τ r : ℝ} (hi : InjOn c (Icc 0 1)) (hτ : τ ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (h1 : ‖c τ - q‖ = r) (h2 : ∀ t ∈ Ioc τ 1, r < ‖c t - q‖) : InjOn (rad c q τ) (Icc 0 1) := by
  have key : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → rad c q τ s = rad c q τ t → s = t := by
    intro s hs t ht hst h
    rcases le_or_gt t τ with h3 | h3
    · have h4 := rad_norm hτ.1 h1 (hst.trans h3) hs.1
      rw [h, rad_norm hτ.1 h1 h3 ht.1] at h4
      have h5 := mul_right_cancel₀ hr.ne' h4
      have := hτ.1.ne'
      field_simp at h5; exact h5.symm
    · rcases le_or_gt s τ with h4 | h4
      · have h5 := rad_norm hτ.1 h1 h4 hs.1
        rw [h, rad_r hτ.1 h3.le] at h5
        have h6 := h2 t ⟨h3, ht.2⟩
        have h7 : s / τ ≤ 1 := div_le_one_of_le₀ h4 hτ.1.le
        nlinarith
      · rw [rad_r hτ.1 h3.le, rad_r hτ.1 h4.le] at h; exact hi hs ht h
  intro s hs t ht h
  rcases le_total s t with h' | h'
  · exact key s hs t ht h' h
  · exact (key t ht s hs h' h.symm).symm

end Rado

end PartH8

section PartH9
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {n m : ℕ} {K₁ : EuclideanComplex n} {K₂ : EuclideanComplex m} [Nonempty K₁.polyhedron] [Nonempty K₂.polyhedron]

lemma homeo_face {M M' : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace M'] [T2Space M'] (g : M ≃ₜ M')
    {θ : Q2 → M} (hθ : IsFace θ) : IsFace (g ∘ θ) ∧ FMap θ (g ∘ θ) g := by
  refine ⟨⟨g.continuous.comp_continuousOn hθ.cont, g.injective.comp_injOn hθ.inj, ?_⟩,
    g.continuous.continuousOn, g.injective.injOn, (Bl_comp _ _).symm, (Sp_comp _ _).symm⟩
  rw [image_comp]; exact g.isOpenMap _ hθ.op

lemma mul_Icc {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : s * t ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hs.1.le ht.1, by nlinarith [hs.1, hs.2, ht.2, ht.1]⟩

lemma edges_dj {v w w' : En n} (h : IsE K₁ v w) (h' : IsE K₁ v w') (hne : w ≠ w') {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (he : eg K₁ v w s = eg K₁ v w' t) : s = 0 := by
  by_contra h0
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), hs.2⟩
  have h1 := congrArg Subtype.val he
  rw [h.val (Ico_subset_Icc_self hs), h'.val ht] at h1
  obtain ⟨hne1, e, hee, hev⟩ := h
  obtain ⟨hne2, e', hee', hev'⟩ := h'
  have h2 := (edge_in hne1 hee hev hee' hs' (by rw [h1, pair_carrier hev']; exact ⟨t, ht, rfl⟩)).2
  rw [hev'] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h2 | h2
  · exact hne1 h2.symm
  · exact hne h2

theorem stage0_local (hK₁ : IsTriangulatedManifold 2 K₁) (hK₂ : IsTriangulatedManifold 2 K₂)
    (g : K₁.polyhedron ≃ₜ K₂.polyhedron) {v : En n} (hvV : v ∈ K₁.vertices) {vh : K₁.polyhedron} (hv : vh.1 = v)
    {u : En m} {F : EuclideanComplex 2} {φ : K₂.polyhedron → E2} {ψ : E2 → K₂.polyhedron} (hP : PChart K₂ u F φ ψ)
    (hgu : g vh ∈ Ost K₂ u) {W : Set K₁.polyhedron} (hW : W ∈ 𝓝 vh) :
    ∃ (θ : Q2 → K₁.polyhedron) (Ψ : K₁.polyhedron → K₂.polyhedron), IsFace θ ∧ Dk θ ⊆ W ∩ Ost K₁ v ∧
      FMap θ (g ∘ θ) Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧ Ψ vh = g vh ∧
      ∀ w, IntE K₁ v w → ∃ s ∈ Ioo (0:ℝ) 1, ∃ d : E2, ∀ t ∈ Icc 0 s, eg K₁ v w t ∈ Dk θ ∧
        φ (g vh) + t • d ∈ F.polyhedron ∧ Ψ (eg K₁ v w t) = ψ (φ (g vh) + t • d) := by
  classical
  have hW' : W ∩ g ⁻¹' (Ost K₂ u) ∈ 𝓝 vh := inter_mem hW (g.continuous.continuousAt ((Ost_open K₂ u).mem_nhds hgu))
  obtain ⟨θ, hθ, hθW, hvθ, ⟨W₁, hW₁, hW₁s⟩, hray⟩ := vert_nbhd hK₁ hvV hv hW'
  obtain ⟨hθ', hg⟩ := homeo_face g hθ
  set y := g vh with hy
  set q := φ y with hq
  have hgO : ∀ x ∈ Dk θ, g x ∈ Ost K₂ u := fun x hx => (hθW hx).1.2
  have hgF : ∀ x ∈ Dk θ, φ (g x) ∈ F.polyhedron ∧ ψ (φ (g x)) = g x := fun x hx => hP.φm _ (Ost_Cst K₂ u (hgO x hx))
  have hqF : q ∈ F.polyhedron ∧ ψ q = y := hP.φm _ (Ost_Cst K₂ u hgu)
  have hvD : vh ∈ Dk θ := by rw [Dk, IsFace.union]; exact hvθ
  -- the interior edges at `v`
  set I : Finset (En n) := (WC.linkVertices K₁ v).filter fun w => IntE K₁ v w with hI
  have mI : ∀ w, w ∈ I ↔ IntE K₁ v w := fun w => by
    rw [hI, Finset.mem_filter, link_IsE]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  choose! s hs hsr using hray
  set e : En n → ℝ → K₁.polyhedron := fun w t => eg K₁ v w (s w * t) with he
  have her : ∀ w ∈ I, Ray θ vh (e w) := fun w hw => hsr w ((mI w).1 hw)
  have heD : ∀ w ∈ I, ∀ t ∈ Icc (0:ℝ) 1, e w t ∈ Dk θ := by
    intro w hw t ht
    have h := her w hw
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact Bl_sub _ (h.B ⟨t, ht', rfl⟩)
    · rw [h.z]; exact hvD
    · rw [mem_singleton_iff] at ht'; subst ht'; exact Sp_sub _ h.s
  have hde : Dj I e := by
    intro w hw w' hw' hne a ha b hb hab
    have h1 := edges_dj ((mI w).1 hw).1 ((mI w').1 hw').1 hne (mul_Icc (hs w ((mI w).1 hw)) ha)
      (Ico_subset_Icc_self (mul_Icc (hs w' ((mI w').1 hw')) hb)) hab
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (hs w ((mI w).1 hw)).1.ne'
    · exact h2
  -- the curves in the chart
  set c : En n → ℝ → E2 := fun w t => φ (g (e w t)) with hc
  have cc : ∀ w ∈ I, ContinuousOn (c w) (Icc 0 1) := fun w hw =>
    (hP.φc.mono (Ost_Cst K₂ u)).comp (g.continuous.comp_continuousOn (her w hw).c) fun t ht => hgO _ (heD w hw t ht)
  have gφ : ∀ x ∈ Dk θ, ∀ x' ∈ Dk θ, φ (g x) = φ (g x') → x = x' := fun x hx x' hx' h =>
    g.injective (hP.φi (Ost_Cst K₂ u (hgO x hx)) (Ost_Cst K₂ u (hgO x' hx')) h)
  have ci : ∀ w ∈ I, InjOn (c w) (Icc 0 1) := fun w hw a ha b hb hab =>
    (her w hw).i ha hb (gφ _ (heD w hw a ha) _ (heD w hw b hb) hab)
  have c0 : ∀ w ∈ I, c w 0 = q := fun w hw => by simp only [hc]; rw [(her w hw).z]
  have c1 : ∀ w ∈ I, 0 < ‖c w 1 - q‖ := by
    intro w hw
    rw [norm_pos_iff, sub_ne_zero, ← c0 w hw]
    intro h; have := ci w hw (by simp) (by simp) h; norm_num at this
  -- the radius
  obtain ⟨δ, hδ, hcv, hcs⟩ := hP.conv y hgu
  have hgW₁ : g '' W₁ ∈ 𝓝 y := g.isOpenMap.image_mem_nhds hW₁
  have h1 : ψ ⁻¹' (g '' W₁) ∈ 𝓝[F.polyhedron] q := (hP.ψc q hqF.1).preimage_mem_nhdsWithin (by rw [hqF.2]; exact hgW₁)
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r₁, hr₁, hr₁s⟩ : ∃ r₁ > 0, ∀ w ∈ I, r₁ < ‖c w 1 - q‖ := by
    rcases I.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨w, hw, hw'⟩ := I.exists_min_image (fun w => ‖c w 1 - q‖) h
      exact ⟨‖c w 1 - q‖ / 2, by linarith [c1 w hw], fun w' h' => by linarith [hw' w' h', c1 w hw]⟩
  set r := min (min (r₀/2) (δ/2)) r₁ with hr
  have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) hr₁
  have hrr : r < r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrδ : r < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hr1 : ∀ w ∈ I, r < ‖c w 1 - q‖ := fun w hw => (min_le_right _ _).trans_lt (hr₁s w hw)
  have hτ : ∀ w ∈ I, ∃ τ ∈ Ioo (0:ℝ) 1, ‖c w τ - q‖ = r ∧ ∀ t ∈ Ioc τ 1, r < ‖c w t - q‖ := fun w hw =>
    last_exit (cc w hw) hr0 (c0 w hw) (hr1 w hw)
  choose! τ hτ0 hτ1 hτ2 using hτ
  set β : En n → ℝ → E2 := fun w => rad (c w) q (τ w) with hβ
  -- position of `β`
  have hin : ∀ w ∈ I, ∀ t ∈ Ioo (0:ℝ) 1, c w t ∈ interior F.polyhedron := by
    intro w hw t ht
    have h2 := (her w hw).B ⟨t, ht, rfl⟩
    exact (pc_int hP (hgO _ (Bl_sub _ h2))).1 (Intr_map g _ (Bl_Intr hθ h2))
  have hβl : ∀ w ∈ I, ∀ t ∈ Ioc (0:ℝ) (τ w), β w t ∈ F.polyhedron ∧ ψ (β w t) ∈ g '' Bl θ := by
    intro w hw t ht
    have h2 : t / τ w ∈ Ioc (0:ℝ) 1 := ⟨div_pos ht.1 (hτ0 w hw).1, div_le_one_of_le₀ ht.2 (hτ0 w hw).1.le⟩
    have h3 := pc_seg hP hgu hδ hcv hcs (p := c w (τ w)) (by rw [mem_ball, dist_eq_norm, hτ1 w hw]; exact hrδ)
      (hin w hw _ (hτ0 w hw)) h2
    have h4 : β w t = q + (t / τ w) • (c w (τ w) - q) := rad_l ht.2
    rw [h4]
    refine ⟨interior_subset h3.1, ?_⟩
    have h5 : q + (t / τ w) • (c w (τ w) - q) ∈ ball q r₀ ∩ F.polyhedron := by
      refine ⟨?_, interior_subset h3.1⟩
      rw [mem_ball, dist_eq_norm, ← h4, rad_norm (hτ0 w hw).1 (hτ1 w hw) ht.2 ht.1.le]
      nlinarith [h2.1, h2.2]
    obtain ⟨x, hx, hxe⟩ := hr₀s h5
    refine ⟨x, ?_, hxe⟩
    obtain ⟨h6, h7⟩ := hW₁s x hx
    rw [Dk, IsFace.union] at h6
    refine h6.resolve_right fun h8 => h7 h8 ?_
    rw [← Intr_image g, hxe]; exact h3.2.2
  have hβr : ∀ w ∈ I, ∀ t, τ w ≤ t → β w t = c w t := fun w hw t ht => rad_r (hτ0 w hw).1 ht
  have hβ0 : ∀ w ∈ I, β w 0 = q := by
    intro w hw; show rad (c w) q (τ w) 0 = q
    rw [rad_l (hτ0 w hw).1.le]; simp
  have hβF : ∀ w ∈ I, ∀ t ∈ Icc (0:ℝ) 1, β w t ∈ F.polyhedron := by
    intro w hw t ht
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2, hβ0 w hw]; exact hqF.1
    · rcases le_total t (τ w) with h3 | h3
      · exact (hβl w hw t ⟨h2, h3⟩).1
      · rw [hβr w hw t h3]; exact (hgF _ (heD w hw t ht)).1
  set α : En n → ℝ → K₂.polyhedron := fun w t => ψ (β w t) with hα
  have hαc : ∀ w ∈ I, ∀ t ∈ Icc (0:ℝ) 1, τ w ≤ t → α w t = g (e w t) := by
    intro w hw t ht h2; simp only [hα]; rw [hβr w hw t h2]; exact (hgF _ (heD w hw t ht)).2
  have hαr : ∀ w ∈ I, Ray (g ∘ θ) y (α w) := by
    intro w hw
    refine ⟨hP.ψc.comp (rad_cont (cc w hw) (hτ0 w hw)) (hβF w hw), ?_, ?_, ?_, ?_⟩
    · exact hP.ψi.comp (rad_inj (ci w hw) (hτ0 w hw) hr0 (hτ1 w hw) (hτ2 w hw)) (hβF w hw)
    · simp only [hα]; rw [hβ0 w hw, hqF.2]
    · rw [hαc w hw 1 (by simp) (hτ0 w hw).2.le, Sp_comp]; exact mem_image_of_mem g (her w hw).s
    · rintro _ ⟨t, ht, rfl⟩
      rw [Bl_comp]
      rcases le_total t (τ w) with h3 | h3
      · exact (hβl w hw t ⟨ht.1, h3⟩).2
      · rw [hαc w hw t (Ioo_subset_Icc_self ht) h3]
        exact mem_image_of_mem g ((her w hw).B ⟨t, ht, rfl⟩)
  have hdα : Dj I α := by
    intro w hw w' hw' hne a ha b hb hab
    have h2 : β w a = β w' b := hP.ψi (hβF w hw a ha) (hβF w' hw' b hb) hab
    have hw0 := (hτ0 w hw)
    have hw0' := (hτ0 w' hw')
    rcases le_or_gt a (τ w) with h3 | h3
    · have n1 := rad_norm hw0.1 (hτ1 w hw) h3 ha.1
      rcases le_or_gt b (τ w') with h4 | h4
      · have n2 := rad_norm hw0'.1 (hτ1 w' hw') h4 hb.1
        have h5 : a / τ w = b / τ w' := by
          have : a / τ w * r = b / τ w' * r := by
            rw [← n1, ← n2]; exact congrArg (fun z => ‖z - q‖) h2
          exact mul_right_cancel₀ hr0.ne' this
        by_contra h0
        have h6 : a / τ w ≠ 0 := div_ne_zero h0 hw0.1.ne'
        have h7 : β w a = q + (a / τ w) • (c w (τ w) - q) := rad_l h3
        have h8 : β w' b = q + (b / τ w') • (c w' (τ w') - q) := rad_l h4
        rw [h7, h8, ← h5] at h2
        have h9 := smul_right_injective E2 h6 (add_left_cancel h2)
        have h10 : c w (τ w) = c w' (τ w') := sub_left_injective h9
        have h11 := gφ _ (heD w hw _ (Ioo_subset_Icc_self hw0)) _ (heD w' hw' _ (Ioo_subset_Icc_self hw0')) h10
        have := hde w hw w' hw' hne _ (Ioo_subset_Icc_self hw0) _ (Ioo_subset_Icc_self hw0') h11
        linarith [hw0.1]
      · exfalso
        have n2 := hτ2 w' hw' b ⟨h4, hb.2⟩
        rw [← hβr w' hw' b h4.le, ← h2] at n2
        have h5 : a / τ w ≤ 1 := div_le_one_of_le₀ h3 hw0.1.le
        have n1' : ‖β w a - q‖ = a / τ w * r := n1
        rw [n1'] at n2; nlinarith
    · rcases le_or_gt b (τ w') with h4 | h4
      · exfalso
        have n2 := hτ2 w hw a ⟨h3, ha.2⟩
        rw [← hβr w hw a h3.le, h2] at n2
        have n1 : ‖β w' b - q‖ = b / τ w' * r := rad_norm hw0'.1 (hτ1 w' hw') h4 hb.1
        have h5 : b / τ w' ≤ 1 := div_le_one_of_le₀ h4 hw0'.1.le
        rw [n1] at n2; nlinarith
      · rw [hβr w hw a h3.le, hβr w' hw' b h4.le] at h2
        exact hde w hw w' hw' hne a ha b hb (gφ _ (heD w hw a ha) _ (heD w' hw' b hb) h2)
  have hend : ∀ w ∈ I, α w 1 = g (e w 1) := fun w hw => hαc w hw 1 (by simp) (hτ0 w hw).2.le
  -- apply the star lemma
  have hS : StarC θ (g ∘ θ) g I e α ∧ (vh ∈ Sp θ ∨ I.Nonempty) := by
    rcases hvθ with hvB | hvS
    · obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := two_edges hK₁ hvV
      have i1 := (mI _).2 (intE_of_vert hK₁ hw₁ hv (Bl_Intr hθ hvB))
      have i2 := (mI _).2 (intE_of_vert hK₁ hw₂ hv (Bl_Intr hθ hvB))
      exact ⟨star_i I e α θ (g ∘ θ) g vh y (Finset.one_lt_card.2 ⟨w₁, i1, w₂, i2, hne⟩) hθ hθ' hg hvB
        (by rw [Bl_comp]; exact mem_image_of_mem g hvB) her hαr hend hde hdα, Or.inr ⟨_, i1⟩⟩
    · exact ⟨star_b _ I e α θ (g ∘ θ) g vh y rfl hθ hθ' hg hvS rfl her hαr hend hde hdα, Or.inl hvS⟩
  obtain ⟨⟨Ψ, hΨ, k1, k2⟩, hv0⟩ := hS
  refine ⟨θ, Ψ, hθ, fun x hx => ⟨(hθW hx).1.1, (hθW hx).2⟩, hΨ, k1, ?_, ?_⟩
  · rcases hv0 with h | ⟨w, hw⟩
    · exact k1 _ h
    · have := k2 w hw 0 (by simp)
      rw [(her w hw).z, (hαr w hw).z] at this; exact this
  · intro w hw
    have hw' := (mI w).2 hw
    have h0 := hs w hw
    have h1 := hτ0 w hw'
    refine ⟨s w * τ w, ⟨mul_pos h0.1 h1.1, by nlinarith [h0.1, h0.2, h1.1, h1.2]⟩, (s w)⁻¹ • ((τ w)⁻¹ • (c w (τ w) - q)), ?_⟩
    intro t ht
    have h2 : t / s w ∈ Icc 0 (τ w) := ⟨div_nonneg ht.1 h0.1.le, by rw [div_le_iff₀ h0.1]; linarith [ht.2]⟩
    have h3 : t / s w ∈ Icc (0:ℝ) 1 := ⟨h2.1, h2.2.trans h1.2.le⟩
    have h4 : e w (t / s w) = eg K₁ v w t := by
      simp only [he]; rw [mul_div_cancel₀ t h0.1.ne']
    have h5 : β w (t / s w) = q + t • ((s w)⁻¹ • ((τ w)⁻¹ • (c w (τ w) - q))) := by
      show rad (c w) q (τ w) _ = _
      rw [rad_l h2.2, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    refine ⟨by rw [← h4]; exact heD w hw' _ h3, by rw [← h5]; exact hβF w hw' _ h3, ?_⟩
    rw [← h4, k2 w hw' _ h3]; simp only [hα]; rw [h5]

end Rado

end PartH9

section PartB1
open Set Moise
noncomputable section
namespace BT
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
lemma exists_affine_extend {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (S : Finset E) (hS : AffineIndependent ℝ (fun v : S => (v : E)))
    (g : E → F) : ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ S, A v = g v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨AffineMap.const ℝ E (0 : F), by simp⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨v₀, hv₀⟩ : S)).1 hS
  set f := fun i : {x : S // x ≠ ⟨v₀, hv₀⟩} => ((i.1 : E) -ᵥ v₀ : E) with hf
  have hW : LinearIndepOn ℝ id (range f) := (linearIndepOn_id_range_iff hli.injective).2 hli
  let B := Module.Basis.extend hW
  let L : E →ₗ[ℝ] F :=
    B.constr ℝ (fun i => if (i : E) ∈ range f then g (i + v₀) - g v₀ else 0)
  refine ⟨⟨fun x => L (x - v₀) + g v₀, L, fun p v => ?_⟩, fun v hv => ?_⟩
  · show L (v + p - v₀) + g v₀ = L v + (L (p - v₀) + g v₀)
    rw [add_sub_assoc, map_add]
    abel
  · show L (v - v₀) + g v₀ = g v
    by_cases hvv : v = v₀
    · subst hvv; simp
    have hmem : v - v₀ ∈ range f := ⟨⟨⟨v, hv⟩, fun h => hvv (congrArg Subtype.val h)⟩, rfl⟩
    have hB : B ⟨v - v₀, Module.Basis.subset_extend hW hmem⟩ = v - v₀ := by simp [B]
    rw [← hB, Module.Basis.constr_basis]
    simp [hmem]

/-- Affine maps commute with affine combinations. -/
lemma affine_sum {m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : En m →ᵃ[ℝ] F) {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → En m)
    (hw : ∑ i ∈ s, w i = 1) : A (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i • A (p i) := by
  rw [A.decomp]
  simp only [Pi.add_apply, map_sum, map_smul]
  conv_lhs => rw [← one_smul ℝ (A 0), ← hw, Finset.sum_smul, ← Finset.sum_add_distrib]
  simp [smul_add]

lemma affine_line {m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : En m →ᵃ[ℝ] F) (x y : En m) (t : ℝ) :
    A (t • (y - x) + x) = t • (A y - A x) + A x := by
  have h := A.apply_lineMap x y t
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at h
  exact h

lemma affine_line_real {m : ℕ} (A : En m →ᵃ[ℝ] ℝ) (x y : En m) (t : ℝ) :
    A (t • (y - x) + x) = t * (A y - A x) + A x := by
  rw [affine_line]; rfl

variable {m : ℕ}

/-! ### Barycentric coordinates of a simplex -/

/-- The barycentric coordinate of `σ` belonging to `v`, extended affinely to all of `ℝᵐ`. -/
def bary (σ : Simplex m) (v : En m) : En m →ᵃ[ℝ] ℝ :=
  (exists_affine_extend σ.vertices σ.affineIndep
    (fun w => if w = v then (1 : ℝ) else 0)).choose

lemma bary_vertex (σ : Simplex m) (v : En m) {w : En m} (hw : w ∈ σ.vertices) :
    bary σ v w = if w = v then 1 else 0 :=
  (exists_affine_extend σ.vertices σ.affineIndep
    (fun w => if w = v then (1 : ℝ) else 0)).choose_spec w hw

lemma bary_of_weights (σ : Simplex m) (w : En m → ℝ) (hw : ∑ y ∈ σ.vertices, w y = 1)
    {u : En m} (hu : u ∈ σ.vertices) :
    bary σ u (∑ y ∈ σ.vertices, w y • y) = w u := by
  classical
  rw [affine_sum _ _ _ _ hw]
  rw [Finset.sum_congr rfl (fun y hy => by rw [bary_vertex σ u hy])]
  simp [hu]

lemma mem_carrier_of_weights (σ : Simplex m) (w : En m → ℝ) (h0 : ∀ y ∈ σ.vertices, 0 ≤ w y)
    (hw : ∑ y ∈ σ.vertices, w y = 1) : ∑ y ∈ σ.vertices, w y • y ∈ σ.carrier :=
  Finset.mem_convexHull'.mpr ⟨w, h0, hw, rfl⟩

lemma repr (σ : Simplex m) {p : En m} (hp : p ∈ σ.carrier) :
    (∀ u ∈ σ.vertices, 0 ≤ bary σ u p) ∧ ∑ u ∈ σ.vertices, bary σ u p = 1 ∧
      ∑ u ∈ σ.vertices, bary σ u p • u = p := by
  obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.mp hp
  have hb : ∀ u ∈ σ.vertices, bary σ u (∑ y ∈ σ.vertices, w y • y) = w u :=
    fun u hu => bary_of_weights σ w h1 hu
  refine ⟨fun u hu => by rw [hb u hu]; exact h0 u hu, ?_, ?_⟩
  · rw [Finset.sum_congr rfl hb]; exact h1
  · exact Finset.sum_congr rfl (fun u hu => by rw [hb u hu])

/-- Affine combinations of points of `σ` with nonnegative coordinates stay in `σ`. -/
lemma mem_of_line (σ : Simplex m) {p q : En m} (hp : p ∈ σ.carrier) (hq : q ∈ σ.carrier)
    (s : ℝ) (h : ∀ u ∈ σ.vertices, 0 ≤ s * (bary σ u p - bary σ u q) + bary σ u q) :
    s • (p - q) + q ∈ σ.carrier := by
  obtain ⟨-, hp1, hp2⟩ := repr σ hp
  obtain ⟨-, hq1, hq2⟩ := repr σ hq
  have key : ∑ u ∈ σ.vertices, (s * (bary σ u p - bary σ u q) + bary σ u q) • u =
      s • (p - q) + q := by
    simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib]
    rw [hp2, hq2]
  rw [← key]
  refine mem_carrier_of_weights σ _ h ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp1, hq1]
  ring

lemma indep_insert {S : Finset (En m)} {b : En m}
    (hS : AffineIndependent ℝ (fun v : S => (v : En m)))
    (hb : b ∉ affineSpan ℝ (S : Set (En m))) :
    AffineIndependent ℝ (fun v : (insert b S : Finset (En m)) => (v : En m)) := by
  classical
  let i : (insert b S : Finset (En m)) := ⟨b, Finset.mem_insert_self _ _⟩
  have hmemS : ∀ y : (insert b S : Finset (En m)), y ≠ i → y.1 ∈ S := by
    intro y hy
    rcases Finset.mem_insert.mp y.2 with h | h
    · exact absurd (Subtype.ext h) hy
    · exact h
  refine AffineIndependent.affineIndependent_of_notMem_span (i := i) ?_ ?_
  · let e : {y : (insert b S : Finset (En m)) // y ≠ i} ↪ S :=
      ⟨fun y => ⟨y.1.1, hmemS y.1 y.2⟩, fun y z h => by
        have := congrArg (fun w : S => (w : En m)) h
        exact Subtype.ext (Subtype.ext this)⟩
    exact hS.comp_embedding e
  · intro hmem
    apply hb
    refine affineSpan_mono ℝ ?_ hmem
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.mem_coe.mpr (hmemS y hy)

lemma indep_sub (σ : Simplex m) {S : Finset (En m)} (h : S ⊆ σ.vertices) :
    AffineIndependent ℝ (fun v : S => (v : En m)) :=
  σ.affineIndep.mono (s := (S : Set (En m))) (t := (σ.vertices : Set (En m)))
    (Finset.coe_subset.mpr h)

def sub (σ : Simplex m) (S : Finset (En m)) (h : S ⊆ σ.vertices) (hne : S.Nonempty) :
    Simplex m := ⟨S, hne, indep_sub σ h⟩

theorem sx_ext {σ τ : Simplex m} (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ; cases τ; cases h; rfl

theorem vmem {ρ : Simplex m} {v : En m} (h : v ∈ ρ.vertices) : v ∈ ρ.carrier :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr h)

/-- membership in a face via barycentric coordinates -/
lemma face_mem (ω : Simplex m) {κ : Finset (En m)} (hκ : κ ⊆ ω.vertices) {x : En m} (hx : x ∈ ω.carrier) :
    x ∈ convexHull ℝ (κ : Set (En m)) ↔ ∀ u ∈ ω.vertices, u ∉ κ → bary ω u x = 0 := by
  classical
  constructor
  · intro h u hu huκ
    have h2 : (κ : Set (En m)) ⊆ {y | bary ω u y = 0} := by
      intro v hv
      show bary ω u v = 0
      rw [bary_vertex ω u (hκ hv), if_neg]; rintro rfl; exact huκ hv
    have hconv : Convex ℝ {y : En m | bary ω u y = 0} := by
      have := (convex_singleton (0 : ℝ)).affine_preimage (bary ω u)
      simpa [Set.preimage, Set.mem_singleton_iff] using this
    exact convexHull_min h2 hconv h
  · intro h
    obtain ⟨h0, h1, h2⟩ := repr ω hx
    refine Finset.mem_convexHull'.mpr ⟨fun u => bary ω u x, fun u hu => h0 u (hκ hu), ?_, ?_⟩
    · rw [Finset.sum_subset hκ (fun u hu hn => h u hu hn)]; exact h1
    · rw [Finset.sum_subset hκ (fun u hu hn => by show bary ω u x • u = 0; rw [h u hu hn, zero_smul])]; exact h2

lemma face_ext (ω : Simplex m) {κ : Finset (En m)} (hκ : κ ⊆ ω.vertices) {p y : En m} (hp : p ∈ ω.carrier)
    (hy : y ∈ ω.carrier) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (h : t • (y - p) + p ∈ convexHull ℝ (κ : Set (En m))) :
    p ∈ convexHull ℝ (κ : Set (En m)) := by
  have hx : t • (y - p) + p ∈ ω.carrier := convexHull_mono (Finset.coe_subset.2 hκ) h
  rw [face_mem ω hκ hx] at h
  rw [face_mem ω hκ hp]
  intro u hu hn
  have h1 := h u hu hn
  rw [affine_line_real] at h1
  have h2 := (repr ω hp).1 u hu
  have h3 := (repr ω hy).1 u hu
  nlinarith

/-- `τ₀` is in the link of `p` -/
def Lk (S : EuclideanComplex m) (p : En m) (τ₀ : Finset (En m)) : Prop :=
  ∃ ω ∈ S.simplices, τ₀ ⊆ ω.vertices ∧ p ∈ ω.carrier ∧ p ∉ convexHull ℝ (τ₀ : Set (En m))

variable {S : EuclideanComplex m} {p : En m}


lemma Lk.mono {τ₀ τ₁ : Finset (En m)} (h : Lk S p τ₀) (h1 : τ₁ ⊆ τ₀) : Lk S p τ₁ := by
  obtain ⟨ω, a, b, c, d⟩ := h
  exact ⟨ω, a, h1.trans b, c, fun h => d (convexHull_mono (Finset.coe_subset.2 h1) h)⟩

lemma Lk.indep {τ₀ : Finset (En m)} (h : Lk S p τ₀) :
    AffineIndependent ℝ (fun v : (insert p τ₀ : Finset (En m)) => (v : En m)) := by
  classical
  obtain ⟨ω, hω, hs, hp, hn⟩ := h
  refine indep_insert (indep_sub ω hs) fun hpa => hn ?_
  rw [face_mem ω hs hp]
  intro u hu hnu
  have h1 : ∀ x ∈ affineSpan ℝ (τ₀ : Set (En m)), bary ω u x = 0 := by
    intro x hx
    refine affineSpan_induction (p := fun x => bary ω u x = 0) hx ?_ ?_
    · intro v hv
      show bary ω u v = 0
      rw [bary_vertex ω u (hs hv), if_neg]
      rintro rfl; exact hnu hv
    · intro c a b d ha hb hd
      show bary ω u (c • (a -ᵥ b) +ᵥ d) = 0
      rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub, ha, hb, hd]; simp
  exact h1 p hpa

lemma cone_mem {τ₀ : Finset (En m)} {x : En m} (hx : x ≠ p) :
    x ∈ convexHull ℝ ((insert p τ₀ : Finset (En m)) : Set (En m)) ↔
      ∃ y ∈ convexHull ℝ (τ₀ : Set (En m)), ∃ t ∈ Ioc (0:ℝ) 1, x = t • (y - p) + p := by
  classical
  rw [Finset.coe_insert]
  rcases τ₀.eq_empty_or_nonempty with h | h
  · subst h; simp [hx]
  · rw [convexHull_insert (by simpa using h)]
    simp only [convexJoin_singleton_left, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [segment_eq_image'] at hxy
      obtain ⟨t, ht, rfl⟩ := hxy
      refine ⟨y, hy, t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, by abel⟩
      rintro rfl; simp at hx
    · rintro ⟨y, hy, t, ht, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [segment_eq_image']
      exact ⟨t, ⟨ht.1.le, ht.2⟩, by simp only []; abel⟩

lemma exit {ω : Simplex m} (hω : ω ∈ S.simplices) (hp : p ∈ ω.carrier) {x : En m} (hx : x ∈ ω.carrier) (hne : x ≠ p) :
    ∃ τ₀, Lk S p τ₀ ∧ τ₀ ⊆ ω.vertices ∧ x ∈ convexHull ℝ ((insert p τ₀ : Finset (En m)) : Set (En m)) := by
  classical
  obtain ⟨p0, p1, p2⟩ := repr ω hp
  obtain ⟨x0, x1, x2⟩ := repr ω hx
  set f : En m → ℝ := fun u => (bary ω u p - bary ω u x) / bary ω u p with hf
  obtain ⟨u₀, hu₀, hmax⟩ := ω.vertices.exists_max_image f ω.nonempty
  have hex : ∃ u ∈ ω.vertices, bary ω u x < bary ω u p := by
    by_contra h; push Not at h
    have h3 := (Finset.sum_eq_sum_iff_of_le h).1 (by rw [p1, x1])
    exact hne (by rw [← x2, ← p2]; exact Finset.sum_congr rfl fun u hu => by rw [h3 u hu])
  obtain ⟨u₁, hu₁, h1⟩ := hex
  have ht0 : 0 < f u₀ := lt_of_lt_of_le (div_pos (by linarith) (by linarith [x0 u₁ hu₁])) (hmax u₁ hu₁)
  have hpu : 0 < bary ω u₀ p := by
    rcases (p0 u₀ hu₀).eq_or_lt with h | h
    · simp [hf, ← h] at ht0
    · exact h
  have ht1 : f u₀ ≤ 1 := by
    simp only [hf]; rw [div_le_one hpu]; linarith [x0 u₀ hu₀]
  set t := f u₀ with ht
  have hy : t⁻¹ • (x - p) + p ∈ ω.carrier := by
    refine mem_of_line ω hx hp _ fun u hu => ?_
    rcases (p0 u hu).eq_or_lt with h | h
    · rw [← h]; have := x0 u hu; have := inv_pos.2 ht0; simp; positivity
    · have h2 := hmax u hu
      have h3 : bary ω u p - bary ω u x ≤ t * bary ω u p := by
        rw [← div_le_iff₀ h]; exact h2
      have h4 : t⁻¹ * (bary ω u p - bary ω u x) ≤ bary ω u p := by
        rw [inv_mul_le_iff₀ ht0]; exact h3
      linarith
  have hy0 : bary ω u₀ (t⁻¹ • (x - p) + p) = 0 := by
    rw [affine_line_real, ht]; simp only [hf]
    have h5 : bary ω u₀ p - bary ω u₀ x ≠ 0 := by
      intro h; simp only [ht, hf, h, zero_div] at ht0; exact lt_irrefl _ ht0
    field_simp; ring
  have hsub : ω.vertices.erase u₀ ⊆ ω.vertices := Finset.erase_subset _ _
  refine ⟨ω.vertices.erase u₀, ⟨ω, hω, hsub, hp, fun h => ?_⟩, hsub, ?_⟩
  · rw [face_mem ω hsub hp] at h
    exact hpu.ne' (h u₀ hu₀ (by simp))
  · rw [cone_mem hne]
    refine ⟨t⁻¹ • (x - p) + p, ?_, t, ⟨ht0, ht1⟩, ?_⟩
    · rw [face_mem ω hsub hy]
      intro u hu hn
      have : u = u₀ := by simpa [hu] using hn
      rw [this]; exact hy0
    · rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel

lemma hull_int {ω₁ ω₂ : Simplex m} (h1 : ω₁ ∈ S.simplices) (h2 : ω₂ ∈ S.simplices) {τ₁ τ₂ : Finset (En m)}
    (s1 : τ₁ ⊆ ω₁.vertices) (s2 : τ₂ ⊆ ω₂.vertices) {x : En m} (hx1 : x ∈ convexHull ℝ (τ₁ : Set (En m)))
    (hx2 : x ∈ convexHull ℝ (τ₂ : Set (En m))) : 
    ∃ κ ∈ S.simplices, κ.vertices ⊆ τ₁ ∧ κ.vertices ⊆ τ₂ ∧ x ∈ κ.carrier ∧
      κ.carrier = convexHull ℝ (τ₁ : Set (En m)) ∩ convexHull ℝ (τ₂ : Set (En m)) := by
  have n1 : τ₁.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hx1
  have n2 : τ₂.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hx2
  obtain ⟨κ, hκ, k1, k2, k3⟩ := S.inter_face (S.face_closed h1 (τ := sub ω₁ τ₁ s1 n1) s1)
    (S.face_closed h2 (τ := sub ω₂ τ₂ s2 n2) s2) ⟨x, hx1, hx2⟩
  exact ⟨κ, hκ, k1, k2, k3 ▸ ⟨hx1, hx2⟩, k3⟩

/-- a proper point of a cone over the link that lies in a simplex avoiding `p` is in the base -/
lemma base_of {τ₁ : Finset (En m)} (h1 : Lk S p τ₁) {ω₂ : Simplex m} (h2 : ω₂ ∈ S.simplices) {τ₂ : Finset (En m)}
    (s2 : τ₂ ⊆ ω₂.vertices) (hp2 : p ∉ convexHull ℝ (τ₂ : Set (En m))) {y : En m} (hy : y ∈ convexHull ℝ (τ₁ : Set (En m)))
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (hx : t • (y - p) + p ∈ convexHull ℝ (τ₂ : Set (En m))) : t = 1 := by
  obtain ⟨ω₁, hω₁, s1, hp1, -⟩ := h1
  by_contra hne
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 hne
  have hy1 : y ∈ ω₁.carrier := convexHull_mono (Finset.coe_subset.2 s1) hy
  have hx1 : t • (y - p) + p ∈ ω₁.carrier := by
    have := (convex_convexHull ℝ (ω₁.vertices : Set (En m))).add_smul_sub_mem hp1 hy1 ⟨ht.1.le, ht.2⟩
    rwa [add_comm] at this
  obtain ⟨κ, -, k1, k2, k3, -⟩ := hull_int hω₁ h2 subset_rfl s2 hx1 hx
  exact hp2 (convexHull_mono (Finset.coe_subset.2 k2) (face_ext ω₁ k1 hp1 hy1 ht.1.le ht1 k3))

lemma same_ray {τ₁ τ₂ : Finset (En m)} (h1 : Lk S p τ₁) (h2 : Lk S p τ₂) {y z : En m}
    (hy : y ∈ convexHull ℝ (τ₁ : Set (En m))) (hz : z ∈ convexHull ℝ (τ₂ : Set (En m))) {t s : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Ioc (0:ℝ) 1) (hst : s ≤ t) (he : t • (y - p) + p = s • (z - p) + p) : y = z := by
  obtain ⟨ω₁, hω₁, s1, hp1, hn1⟩ := h1
  have h3 : (s / t) • (z - p) + p = y := by
    have := add_right_cancel he
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]; abel
  have h4 := base_of h2 hω₁ s1 hn1 hz (t := s / t) ⟨div_pos hs.1 ht.1, div_le_one_of_le₀ hst ht.1.le⟩ (h3 ▸ hy)
  rw [← h3, h4, one_smul]; abel

theorem add_vertex (S : EuclideanComplex m) (hS : S.IsFinite) {p : En m} (hp : p ∈ S.polyhedron) :
    ∃ S' : EuclideanComplex m, S'.IsFinite ∧ S'.IsSubdivision S ∧ S'.vertices = insert p S.vertices := by
  classical
  let Old : Set (Simplex m) := {τ | τ ∈ S.simplices ∧ p ∉ τ.carrier}
  let New : Set (Simplex m) := {τ | ∃ τ₀, Lk S p τ₀ ∧ τ.vertices = insert p τ₀}
  have mkN : ∀ τ₀, Lk S p τ₀ → ∃ τ ∈ New, τ.vertices = insert p τ₀ := fun τ₀ h =>
    ⟨⟨insert p τ₀, Finset.insert_nonempty _ _, h.indep⟩, ⟨τ₀, h, rfl⟩, rfl⟩
  obtain ⟨ω₀, hω₀, hpω₀⟩ := mem_iUnion₂.1 hp
  have lk0 : Lk S p ∅ := ⟨ω₀, hω₀, Finset.empty_subset _, hpω₀, by simp⟩
  have hfin : (Old ∪ New).Finite := by
    refine Set.Finite.union (hS.subset fun τ h => h.1) ?_
    refine Set.Finite.of_finite_image (f := Simplex.vertices) ?_ (fun a _ b _ h => sx_ext h)
    refine ((hS.biUnion fun ω _ => (ω.vertices.powerset.finite_toSet)).image (fun τ₀ => insert p τ₀)).subset ?_
    rintro _ ⟨τ, ⟨τ₀, ⟨ω, hω, h1, -, -⟩, h⟩, rfl⟩
    exact ⟨τ₀, mem_iUnion₂.2 ⟨ω, hω, Finset.mem_coe.2 (Finset.mem_powerset.2 h1)⟩, h.symm⟩
  have newsub : ∀ τ ∈ New, ∃ ω ∈ S.simplices, τ.carrier ⊆ ω.carrier := by
    rintro τ ⟨τ₀, ⟨ω, hω, h1, h2, -⟩, h⟩
    refine ⟨ω, hω, ?_⟩
    unfold Simplex.carrier; rw [h, Finset.coe_insert]
    refine convexHull_min (insert_subset h2 ?_) (convex_convexHull ℝ _)
    exact (Finset.coe_subset.2 h1).trans (subset_convexHull ℝ _)
  -- old against new
  have hON : ∀ ρ₁ ∈ New, ∀ ρ₂ ∈ Old, (ρ₁.carrier ∩ ρ₂.carrier).Nonempty →
      ∃ τ ∈ Old, τ.IsFace ρ₁ ∧ τ.IsFace ρ₂ ∧ τ.carrier = ρ₁.carrier ∩ ρ₂.carrier := by
    rintro ρ₁ ⟨τ₁, h1, hv⟩ ρ₂ ⟨h2, hp2⟩ ⟨x₀, hx₀⟩
    have key : ∀ x ∈ ρ₁.carrier ∩ ρ₂.carrier, x ∈ convexHull ℝ (τ₁ : Set (En m)) := by
      rintro x ⟨hx1, hx2⟩
      have hxp : x ≠ p := by rintro rfl; exact hp2 hx2
      unfold Simplex.carrier at hx1; rw [hv, cone_mem hxp] at hx1
      obtain ⟨y, hy, t, ht, rfl⟩ := hx1
      have := base_of h1 h2 subset_rfl hp2 hy ht hx2
      rw [this, one_smul]; simpa using hy
    obtain ⟨ω₁, hω₁, s1, hp1, hn1⟩ := h1
    obtain ⟨κ, hκ, k1, k2, k3, k4⟩ := hull_int hω₁ h2 s1 subset_rfl (key x₀ hx₀) hx₀.2
    refine ⟨κ, ⟨hκ, fun h => hp2 (convexHull_mono (Finset.coe_subset.2 k2) h)⟩, ?_, k2, ?_⟩
    · show κ.vertices ⊆ ρ₁.vertices
      rw [hv]; exact k1.trans (Finset.subset_insert _ _)
    · rw [k4]
      refine subset_antisymm (inter_subset_inter_left _ ?_) fun x hx => ⟨key x hx, hx.2⟩
      unfold Simplex.carrier; rw [hv]
      exact convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have hNN : ∀ ρ₁ ∈ New, ∀ ρ₂ ∈ New,
      ∃ τ ∈ New, τ.IsFace ρ₁ ∧ τ.IsFace ρ₂ ∧ τ.carrier = ρ₁.carrier ∩ ρ₂.carrier := by
    rintro ρ₁ ⟨τ₁, h1, hv1⟩ ρ₂ ⟨τ₂, h2, hv2⟩
    obtain ⟨τ, hτ, hτv⟩ := mkN (τ₁ ∩ τ₂) (h1.mono Finset.inter_subset_left)
    have f1 : τ.vertices ⊆ ρ₁.vertices := by
      rw [hτv, hv1]; exact Finset.insert_subset_insert _ Finset.inter_subset_left
    have f2 : τ.vertices ⊆ ρ₂.vertices := by
      rw [hτv, hv2]; exact Finset.insert_subset_insert _ Finset.inter_subset_right
    refine ⟨τ, hτ, f1, f2, subset_antisymm (subset_inter (convexHull_mono (Finset.coe_subset.2 f1))
      (convexHull_mono (Finset.coe_subset.2 f2))) ?_⟩
    rintro x ⟨hx1, hx2⟩
    by_cases hxp : x = p
    · subst hxp; exact vmem (by rw [hτv]; simp)
    unfold Simplex.carrier at hx1 hx2 ⊢
    rw [hv1, cone_mem hxp] at hx1
    rw [hv2, cone_mem hxp] at hx2
    rw [hτv, cone_mem hxp]
    obtain ⟨y, hy, t, ht, hxy⟩ := hx1
    obtain ⟨z, hz, s, hs, hxz⟩ := hx2
    have hyz : y = z := by
      rcases le_total s t with h | h
      · exact same_ray h1 h2 hy hz ht hs h (hxy ▸ hxz)
      · exact (same_ray h2 h1 hz hy hs ht h (hxz ▸ hxy)).symm
    subst hyz
    obtain ⟨ω₁, hω₁, s1, -, -⟩ := h1
    obtain ⟨ω₂, hω₂, s2, -, -⟩ := h2
    obtain ⟨κ, hκ, k1, k2, k3, k4⟩ := hull_int hω₁ hω₂ s1 s2 hy hz
    exact ⟨y, convexHull_mono (Finset.coe_subset.2 (Finset.subset_inter k1 k2)) k3, t, ht, hxy⟩
  let S' : EuclideanComplex m :=
    { simplices := Old ∪ New
      locallyFinite := by
        haveI := hfin.to_subtype
        exact locallyFinite_of_finite _
      face_closed := by
        rintro σ τ (⟨h1, h2⟩ | ⟨τ₀, h1, h2⟩) hf
        · exact Or.inl ⟨S.face_closed h1 hf, fun h => h2 (convexHull_mono (Finset.coe_subset.2 hf) h)⟩
        · have hf' : τ.vertices ⊆ insert p τ₀ := h2 ▸ hf
          by_cases hpt : p ∈ τ.vertices
          · refine Or.inr ⟨τ.vertices.erase p, h1.mono (Finset.subset_insert_iff.1 hf'), (Finset.insert_erase hpt).symm⟩
          · have hs : τ.vertices ⊆ τ₀ := (Finset.subset_insert_iff_of_notMem hpt).1 hf'
            obtain ⟨ω, hω, a, b, c⟩ := h1
            exact Or.inl ⟨S.face_closed hω (hs.trans a), fun h => c (convexHull_mono (Finset.coe_subset.2 hs) h)⟩
      inter_face := by
        rintro ρ₁ ρ₂ (h1 | h1) (h2 | h2) hne
        · obtain ⟨κ, hκ, k1, k2, k3⟩ := S.inter_face h1.1 h2.1 hne
          exact ⟨κ, Or.inl ⟨hκ, fun h => h1.2 (convexHull_mono (Finset.coe_subset.2 k1) h)⟩, k1, k2, k3⟩
        · obtain ⟨κ, hκ, k1, k2, k3⟩ := hON ρ₂ h2 ρ₁ h1 (by rwa [inter_comm])
          exact ⟨κ, Or.inl hκ, k2, k1, by rw [k3, inter_comm]⟩
        · obtain ⟨κ, hκ, k1, k2, k3⟩ := hON ρ₁ h1 ρ₂ h2 hne
          exact ⟨κ, Or.inl hκ, k1, k2, k3⟩
        · obtain ⟨κ, hκ, k⟩ := hNN ρ₁ h1 ρ₂ h2
          exact ⟨κ, Or.inr hκ, k⟩ }
  refine ⟨S', hfin, ⟨?_, ?_⟩, ?_⟩
  · refine subset_antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro τ (h | h)
      · exact fun x hx => mem_iUnion₂.2 ⟨τ, h.1, hx⟩
      · obtain ⟨ω, hω, h⟩ := newsub τ h
        exact fun x hx => mem_iUnion₂.2 ⟨ω, hω, h hx⟩
    · intro x hx
      obtain ⟨ω, hω, hxω⟩ := mem_iUnion₂.1 hx
      by_cases hpω : p ∈ ω.carrier
      · by_cases hxp : x = p
        · obtain ⟨τ, hτ, hτv⟩ := mkN ∅ lk0
          exact mem_iUnion₂.2 ⟨τ, Or.inr hτ, vmem (by rw [hτv, hxp]; simp)⟩
        · obtain ⟨τ₀, h1, -, h2⟩ := exit hω hpω hxω hxp
          obtain ⟨τ, hτ, hτv⟩ := mkN τ₀ h1
          exact mem_iUnion₂.2 ⟨τ, Or.inr hτ, by unfold Simplex.carrier; rw [hτv]; exact h2⟩
      · exact mem_iUnion₂.2 ⟨ω, Or.inl ⟨hω, hpω⟩, hxω⟩
  · rintro τ (h | h)
    · exact ⟨τ, h.1, subset_rfl⟩
    · exact newsub τ h
  · refine subset_antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro τ (h | ⟨τ₀, ⟨ω, hω, h1, -, -⟩, h2⟩) v hv
      · exact Or.inr (mem_iUnion₂.2 ⟨τ, h.1, hv⟩)
      · rw [h2, Finset.coe_insert] at hv
        rcases hv with rfl | hv
        · exact Or.inl rfl
        · exact Or.inr (mem_iUnion₂.2 ⟨ω, hω, h1 hv⟩)
    · rintro v (rfl | hv)
      · obtain ⟨τ, hτ, hτv⟩ := mkN ∅ lk0
        exact mem_iUnion₂.2 ⟨τ, Or.inr hτ, by rw [hτv]; simp⟩
      · by_cases hvp : v = p
        · obtain ⟨τ, hτ, hτv⟩ := mkN ∅ lk0
          exact mem_iUnion₂.2 ⟨τ, Or.inr hτ, by rw [hτv, hvp]; simp⟩
        · obtain ⟨ω, hω, hvω⟩ := mem_iUnion₂.1 hv
          have hs : ({v} : Finset (En m)) ⊆ ω.vertices := by simpa using hvω
          refine mem_iUnion₂.2 ⟨sub ω {v} hs (by simp), Or.inl ⟨S.face_closed hω hs, ?_⟩, by simp [sub]⟩
          intro h
          rw [Simplex.carrier] at h; simp [sub] at h; exact hvp h.symm

/-- adding finitely many vertices -/
theorem add_vertices (S : EuclideanComplex m) (hS : S.IsFinite) (P : Finset (En m)) (hP : (P : Set (En m)) ⊆ S.polyhedron) :
    ∃ S' : EuclideanComplex m, S'.IsFinite ∧ S'.IsSubdivision S ∧ S'.vertices = ↑P ∪ S.vertices := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨S, hS, ⟨rfl, fun σ h => ⟨σ, h, subset_rfl⟩⟩, by simp⟩
  | insert p P hp ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hP
    obtain ⟨S₁, h1, h2, h3⟩ := ih hP.2
    obtain ⟨S₂, k1, k2, k3⟩ := add_vertex S₁ h1 (p := p) (h2.1 ▸ hP.1)
    refine ⟨S₂, k1, ⟨k2.1.trans h2.1, fun σ hσ => ?_⟩, by rw [k3, h3, Finset.coe_insert, insert_union]⟩
    obtain ⟨τ, hτ, h4⟩ := k2.2 σ hσ
    obtain ⟨τ', hτ', h5⟩ := h2.2 τ hτ
    exact ⟨τ', hτ', h4.trans h5⟩

end BT

end
end PartB1

section PartA1
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {n : ℕ}

lemma vtx_in {S : EuclideanComplex n} {v : En n} (hv : v ∈ S.vertices) {ρ : Simplex n} (hρ : ρ ∈ S.simplices)
    (h : v ∈ ρ.carrier) : v ∈ ρ.vertices := by
  obtain ⟨ω, hω, hvω⟩ := mem_iUnion₂.1 hv
  have h1 : v ∈ convexHull ℝ ((({v} : Finset (En n))) : Set (En n)) := by simp
  obtain ⟨κ, hκ, k1, k2, k3, -⟩ := BT.hull_int hω hρ (τ₁ := {v}) (by simpa using hvω) subset_rfl h1 h
  obtain ⟨u, hu⟩ := κ.nonempty
  have := k1 hu
  rw [Finset.mem_singleton] at this
  exact k2 (this ▸ hu)

lemma vtx_sing {S : EuclideanComplex n} {v : En n} (hv : v ∈ S.vertices) {τ : Simplex n} (h : τ.vertices = {v}) :
    τ ∈ S.simplices := by
  obtain ⟨ω, hω, hvω⟩ := mem_iUnion₂.1 hv
  exact S.face_closed hω (by show τ.vertices ⊆ _; rw [h]; simpa using hvω)

lemma vtx_of {S : EuclideanComplex n} {ρ : Simplex n} (hρ : ρ ∈ S.simplices) {v : En n} (hv : v ∈ ρ.vertices) :
    v ∈ S.vertices := mem_iUnion₂.2 ⟨ρ, hρ, hv⟩

lemma sg_seg (a b : En n) {s t : ℝ} (hst : s ≤ t) : segment ℝ (sg a b s) (sg a b t) = sg a b '' Icc s t := by
  have h1 : sg a b = AffineMap.lineMap (k := ℝ) a b := by
    funext x; simp [sg, AffineMap.lineMap_apply, add_comm]
  rw [← segment_eq_Icc hst, h1]
  exact (image_segment ℝ (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] En n) s t).symm

/-- a simplex in a segment is a point or a segment -/
lemma seg_simplex {τ : Simplex n} {a b : En n} (h : τ.carrier ⊆ sg a b '' Icc 0 1) :
    ∃ s t, s ∈ Icc (0:ℝ) 1 ∧ t ∈ Icc (0:ℝ) 1 ∧ s ≤ t ∧ τ.vertices = {sg a b s, sg a b t} := by
  classical
  have h1 : ∀ v ∈ τ.vertices, ∃ s ∈ Icc (0:ℝ) 1, sg a b s = v := fun v hv => h (BT.vmem hv)
  choose! π hπ hπ' using h1
  obtain ⟨p, hp, hpm⟩ := τ.vertices.exists_min_image π τ.nonempty
  obtain ⟨q, hq, hqm⟩ := τ.vertices.exists_max_image π τ.nonempty
  refine ⟨π p, π q, hπ p hp, hπ q hq, hpm q hq, ?_⟩
  rw [hπ' p hp, hπ' q hq]
  refine Finset.Subset.antisymm (fun v hv => ?_) (Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩)
  have h2 : ({p, q} : Finset (En n)) ⊆ τ.vertices := Finset.insert_subset_iff.2 ⟨hp, Finset.singleton_subset_iff.2 hq⟩
  have h3 : v ∈ convexHull ℝ (({p, q} : Finset (En n)) : Set (En n)) := by
    rw [Finset.coe_pair, convexHull_pair, ← hπ' p hp, ← hπ' q hq, sg_seg a b (hpm q hq)]
    exact ⟨π v, ⟨hpm v hv, hqm v hv⟩, hπ' v hv⟩
  by_contra hn
  have h4 := (BT.face_mem τ h2 (BT.vmem hv)).1 h3 v hv hn
  rw [BT.bary_vertex τ v hv] at h4; simp at h4

/-- uniqueness of one dimensional subdivisions with prescribed vertices -/
lemma oneD {S S' : EuclideanComplex n} {a b : En n}
    (hv : ∀ v ∈ sg a b '' Icc 0 1, (v ∈ S.vertices ↔ v ∈ S'.vertices))
    (hc : ∀ x ∈ sg a b '' Icc 0 1, ∃ ρ ∈ S'.simplices, x ∈ ρ.carrier ∧ ρ.carrier ⊆ sg a b '' Icc 0 1)
    {τ : Simplex n} (hτ : τ ∈ S.simplices) (hτs : τ.carrier ⊆ sg a b '' Icc 0 1) : τ ∈ S'.simplices := by
  classical
  obtain ⟨s, t, hs, ht, hst, hτv⟩ := seg_simplex hτs
  have vm : ∀ {T : EuclideanComplex n} {ρ : Simplex n} {x : En n}, ρ ∈ T.simplices → x ∈ ρ.vertices → x ∈ T.vertices :=
    fun h1 h2 => vtx_of h1 h2
  by_cases hab : sg a b s = sg a b t
  · rw [hab, Finset.pair_eq_singleton] at hτv
    exact vtx_sing ((hv _ ⟨t, ht, rfl⟩).1 (vm hτ (by rw [hτv]; simp))) hτv
  have hne : a ≠ b := by rintro rfl; simp [sg] at hab
  have hinj := sg_inj hne
  have hst' : s < t := lt_of_le_of_ne hst fun h => hab (h ▸ rfl)
  set m := (s + t) / 2 with hm
  have hmI : m ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  obtain ⟨ρ, hρ, hmρ, hρs⟩ := hc _ ⟨m, hmI, rfl⟩
  obtain ⟨s', t', hs', ht', hst2, hρv⟩ := seg_simplex hρs
  have car : ∀ {ρ : Simplex n} {s t : ℝ}, s ≤ t → ρ.vertices = {sg a b s, sg a b t} → ρ.carrier = sg a b '' Icc s t := by
    intro ρ s t h h'
    rw [Simplex.carrier, h', Finset.coe_pair, convexHull_pair, sg_seg a b h]
  have cρ := car hst2 hρv
  have cτ := car hst hτv
  rw [cρ] at hmρ
  obtain ⟨m', hm', hme⟩ := hmρ
  have := hinj hme; subst this
  -- vertices of one are not interior to the other
  have no1 : ∀ x ∈ Icc (0:ℝ) 1, sg a b x ∈ S'.vertices → x ∈ Icc s t → x = s ∨ x = t := by
    intro x hx hxv hxI
    have := vtx_in ((hv _ ⟨x, hx, rfl⟩).2 hxv) hτ (by rw [cτ]; exact ⟨x, hxI, rfl⟩)
    rw [hτv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.imp (fun h => hinj h) (fun h => hinj h)
  have no2 : ∀ x ∈ Icc (0:ℝ) 1, sg a b x ∈ S.vertices → x ∈ Icc s' t' → x = s' ∨ x = t' := by
    intro x hx hxv hxI
    have := vtx_in ((hv _ ⟨x, hx, rfl⟩).1 hxv) hρ (by rw [cρ]; exact ⟨x, hxI, rfl⟩)
    rw [hρv, Finset.mem_insert, Finset.mem_singleton] at this
    exact this.imp (fun h => hinj h) (fun h => hinj h)
  have v1 : sg a b s ∈ S.vertices := vm hτ (by rw [hτv]; simp)
  have v2 : sg a b t ∈ S.vertices := vm hτ (by rw [hτv]; simp)
  have v3 : sg a b s' ∈ S'.vertices := vm hρ (by rw [hρv]; simp)
  have v4 : sg a b t' ∈ S'.vertices := vm hρ (by rw [hρv]; simp)
  have w1 : s' ≠ m := by
    intro h; rcases no1 s' hs' v3 ⟨by rw [h]; linarith, by rw [h]; linarith⟩ with h | h <;> linarith
  have w2 : t' ≠ m := by
    intro h; rcases no1 t' ht' v4 ⟨by rw [h]; linarith, by rw [h]; linarith⟩ with h | h <;> linarith
  have w1' : s' < m := lt_of_le_of_ne hm'.1 w1
  have w2' : m < t' := lt_of_le_of_ne hm'.2 w2.symm
  have e1 : s = s' := by
    rcases lt_trichotomy s s' with h | h | h
    · rcases no1 s' hs' v3 ⟨h.le, by linarith⟩ with h' | h' <;> linarith
    · exact h
    · rcases no2 s hs v1 ⟨h.le, by linarith⟩ with h' | h' <;> linarith
  have e2 : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · rcases no2 t ht v2 ⟨by linarith, h.le⟩ with h' | h' <;> linarith
    · exact h
    · rcases no1 t' ht' v4 ⟨by linarith, h.le⟩ with h' | h' <;> linarith
  have : τ = ρ := BT.sx_ext (by rw [hτv, hρv, e1, e2])
  rw [this]; exact hρ

/-- the trace of a subdivided simplex on a face -/
lemma trace {S : EuclideanComplex n} {σ τ₀ : Simplex n} (hS : S.polyhedron = σ.carrier) (hf : τ₀.IsFace σ)
    {ρ : Simplex n} (hρ : ρ ∈ S.simplices) {x : En n} (hx : x ∈ ρ.carrier) (hx0 : x ∈ τ₀.carrier) :
    ∃ ρ' ∈ S.simplices, ρ'.IsFace ρ ∧ ρ'.carrier = ρ.carrier ∩ τ₀.carrier := by
  classical
  have hρσ : ρ.carrier ⊆ σ.carrier := hS ▸ carrier_sub hρ
  -- vertices of `ρ` in the face
  set V := ρ.vertices.filter fun v => v ∈ τ₀.carrier with hV
  have key : ∀ y ∈ ρ.carrier ∩ τ₀.carrier, y ∈ convexHull ℝ (V : Set (En n)) := by
    rintro y ⟨hy, hy0⟩
    have hVs : V ⊆ ρ.vertices := Finset.filter_subset _ _
    rw [BT.face_mem ρ hVs hy]
    intro u hu hnu
    have hu0 : u ∉ τ₀.carrier := fun h => hnu (Finset.mem_filter.2 ⟨hu, h⟩)
    have hu0' := mt (BT.face_mem σ hf (hρσ (BT.vmem hu))).2 hu0
    push Not at hu0'
    obtain ⟨w, hw, hw0, hwu⟩ := hu0'
    have h1 : BT.bary σ w y = 0 := (BT.face_mem σ hf (hρσ hy)).1 hy0 w hw hw0
    obtain ⟨a0, a1, a2⟩ := BT.repr ρ hy
    have h2 := BT.affine_sum (BT.bary σ w) ρ.vertices (fun v => BT.bary ρ v y) id a1
    simp only [id, smul_eq_mul] at h2
    rw [a2, h1] at h2
    have h3 : ∀ v ∈ ρ.vertices, 0 ≤ BT.bary ρ v y * BT.bary σ w v := fun v hv =>
      mul_nonneg (a0 v hv) ((BT.repr σ (hρσ (BT.vmem hv))).1 w hw)
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg h3).1 h2.symm u hu)).resolve_right hwu
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have := key x ⟨hx, hx0⟩; rw [h] at this; simp at this
  refine ⟨BT.sub ρ V (Finset.filter_subset _ _) hne, S.face_closed hρ (Finset.filter_subset _ _), Finset.filter_subset _ _, ?_⟩
  refine subset_antisymm (subset_inter (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) ?_) key
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro v hv; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2

lemma lf_compact (L : EuclideanComplex n) {C : Set (En n)} (hC : IsCompact C) :
    {σ | σ ∈ L.simplices ∧ (σ.carrier ∩ C).Nonempty}.Finite := by
  have h := L.locallyFinite.finite_nonempty_inter_compact hC
  refine (h.image Subtype.val).subset ?_
  rintro σ ⟨h1, h2⟩; exact ⟨⟨σ, h1⟩, h2, rfl⟩

theorem assemble (L : EuclideanComplex n) (hdim : ∀ σ ∈ L.simplices, σ.dim ≤ 2)
    (hpure : ∀ τ ∈ L.simplices, ∃ σ ∈ L.simplices, σ.dim = 2 ∧ τ.IsFace σ)
    (M : Simplex n → EuclideanComplex n) (hM : ∀ σ ∈ L.simplices, σ.dim = 2 → (M σ).IsFinite ∧ (M σ).polyhedron = σ.carrier) :
    ∃ K' : EuclideanComplex n, K'.IsSubdivision L ∧ ∀ ρ ∈ K'.simplices, ∃ σ ∈ L.simplices, σ.dim = 2 ∧
      ∃ ρ' ∈ (M σ).simplices, ρ.carrier ⊆ ρ'.carrier := by
  classical
  set T : Set (Simplex n) := {σ | σ ∈ L.simplices ∧ σ.dim = 2} with hT
  set 𝒱 : Set (En n) := {p | ∃ σ ∈ T, p ∈ (M σ).vertices} with h𝒱
  have vfin : ∀ σ ∈ T, (M σ).vertices.Finite := fun σ hσ =>
    (hM σ hσ.1 hσ.2).1.biUnion fun τ _ => τ.vertices.finite_toSet
  have vsub : ∀ σ ∈ T, (M σ).vertices ⊆ σ.carrier := by
    intro σ hσ v hv
    obtain ⟨τ, hτ, hv⟩ := mem_iUnion₂.1 hv
    exact (hM σ hσ.1 hσ.2).2 ▸ carrier_sub hτ (BT.vmem hv)
  have h1 : ∀ σ ∈ T, (𝒱 ∩ σ.carrier).Finite := by
    intro σ hσ
    have hf : {σ' | σ' ∈ T ∧ (σ'.carrier ∩ σ.carrier).Nonempty}.Finite :=
      (lf_compact L (carrier_compact σ)).subset fun σ' h => ⟨h.1.1, h.2⟩
    refine (hf.biUnion fun σ' h => vfin σ' h.1).subset ?_
    rintro p ⟨⟨σ', hσ', hp⟩, hpσ⟩
    exact mem_iUnion₂.2 ⟨σ', ⟨hσ', p, vsub σ' hσ' hp, hpσ⟩, hp⟩
  have h2 : ∀ σ ∈ T, ∃ S : EuclideanComplex n, S.IsFinite ∧ S.IsSubdivision (M σ) ∧ S.vertices = 𝒱 ∩ σ.carrier := by
    intro σ hσ
    obtain ⟨S, a, b, c⟩ := BT.add_vertices (M σ) (hM σ hσ.1 hσ.2).1 (h1 σ hσ).toFinset (by
      rw [Finite.coe_toFinset, (hM σ hσ.1 hσ.2).2]; exact inter_subset_right)
    refine ⟨S, a, b, ?_⟩
    rw [c, Finite.coe_toFinset]
    exact union_eq_left.2 fun v hv => ⟨⟨σ, hσ, hv⟩, vsub σ hσ hv⟩
  have : Nonempty (EuclideanComplex n) := ⟨L⟩
  choose! S Sf Ssub Sv using h2
  have Sp' : ∀ σ ∈ T, (S σ).polyhedron = σ.carrier := fun σ hσ => (Ssub σ hσ).1.trans (hM σ hσ.1 hσ.2).2
  have Sc : ∀ σ ∈ T, ∀ ρ ∈ (S σ).simplices, ρ.carrier ⊆ σ.carrier := fun σ hσ ρ hρ => Sp' σ hσ ▸ carrier_sub hρ
  -- compatibility
  have compat : ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → ∀ τ₀ : Simplex n, τ₀.IsFace σ₁ → τ₀.IsFace σ₂ →
      ∀ τ ∈ (S σ₁).simplices, τ.carrier ⊆ τ₀.carrier → τ ∈ (S σ₂).simplices := by
    intro σ₁ h₁ σ₂ h₂ hne τ₀ f₁ f₂ τ hτ hs
    have c1 : σ₁.vertices.card = 3 := by have := h₁.2; have := σ₁.nonempty.card_pos; rw [Simplex.dim] at *; omega
    have c2 : σ₂.vertices.card = 3 := by have := h₂.2; have := σ₂.nonempty.card_pos; rw [Simplex.dim] at *; omega
    have hcard : τ₀.vertices.card < 3 := by
      by_contra hc; push Not at hc
      have e1 := Finset.eq_of_subset_of_card_le f₁ (by omega)
      have e2 := Finset.eq_of_subset_of_card_le f₂ (by omega)
      exact hne (BT.sx_ext (e1.symm.trans e2))
    have hab : ∃ a b, τ₀.vertices = {a, b} := by
      have := τ₀.nonempty.card_pos
      rcases (by omega : τ₀.vertices.card = 1 ∨ τ₀.vertices.card = 2) with h | h
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h; exact ⟨a, a, by simp [ha]⟩
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h; exact ⟨a, b, hab⟩
    obtain ⟨a, b, hab⟩ := hab
    have hc := pair_carrier hab
    refine oneD (S := S σ₁) (a := a) (b := b) ?_ ?_ hτ (hc ▸ hs)
    · intro v hv
      rw [← hc] at hv
      rw [Sv σ₁ h₁, Sv σ₂ h₂]
      exact ⟨fun h => ⟨h.1, face_sub f₂ hv⟩, fun h => ⟨h.1, face_sub f₁ hv⟩⟩
    · intro x hx
      rw [← hc] at hx ⊢
      have : x ∈ (S σ₂).polyhedron := Sp' σ₂ h₂ ▸ face_sub f₂ hx
      obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 this
      obtain ⟨ρ', a1, -, a3⟩ := trace (Sp' σ₂ h₂) f₂ hρ hxρ hx
      exact ⟨ρ', a1, a3 ▸ ⟨hxρ, hx⟩, a3 ▸ inter_subset_right⟩
  let Ls : Set (Simplex n) := {ρ | ∃ σ ∈ T, ρ ∈ (S σ).simplices}
  have hlf : LocallyFinite (fun σ : Ls => σ.1.carrier) := by
    intro x
    obtain ⟨t, ht, hfin⟩ := L.locallyFinite x
    refine ⟨t, ht, ?_⟩
    have hfin' : {σ | σ ∈ T ∧ (σ.carrier ∩ t).Nonempty}.Finite := by
      refine (hfin.image Subtype.val).subset ?_
      rintro σ ⟨h1, h2⟩; exact ⟨⟨σ, h1.1⟩, h2, rfl⟩
    have hbig : (⋃ σ ∈ {σ | σ ∈ T ∧ (σ.carrier ∩ t).Nonempty}, (S σ).simplices).Finite :=
      hfin'.biUnion fun σ hσ => Sf σ hσ.1
    refine (hbig.preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨ρ, σ, hσ, hρ⟩ ⟨y, hyρ, hyt⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, ⟨hσ, y, Sc σ hσ ρ hρ hyρ, hyt⟩, hρ⟩
  let K' : EuclideanComplex n :=
    { simplices := Ls
      locallyFinite := hlf
      face_closed := by
        rintro ρ τ ⟨σ, hσ, hρ⟩ hf
        exact ⟨σ, hσ, (S σ).face_closed hρ hf⟩
      inter_face := by
        rintro ρ₁ ρ₂ ⟨σ₁, h₁, r₁⟩ ⟨σ₂, h₂, r₂⟩ hne
        by_cases he : σ₁ = σ₂
        · subst he
          obtain ⟨κ, a, b, c, d⟩ := (S σ₁).inter_face r₁ r₂ hne
          exact ⟨κ, ⟨σ₁, h₁, a⟩, b, c, d⟩
        obtain ⟨τ₀, -, f₁, f₂, hc⟩ := L.inter_face h₁.1 h₂.1 (hne.mono (inter_subset_inter (Sc _ h₁ _ r₁) (Sc _ h₂ _ r₂)))
        have hsub : ρ₁.carrier ∩ ρ₂.carrier ⊆ τ₀.carrier := by
          rw [hc]; exact inter_subset_inter (Sc _ h₁ _ r₁) (Sc _ h₂ _ r₂)
        obtain ⟨x, hx⟩ := hne
        obtain ⟨ρ', a1, a2, a3⟩ := trace (Sp' σ₁ h₁) f₁ r₁ hx.1 (hsub hx)
        have hρ' := compat σ₁ h₁ σ₂ h₂ he τ₀ f₁ f₂ ρ' a1 (a3 ▸ inter_subset_right)
        have heq : ρ'.carrier ∩ ρ₂.carrier = ρ₁.carrier ∩ ρ₂.carrier := by
          rw [a3]; ext y
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h⟩, h.2⟩⟩
        obtain ⟨ζ, b1, b2, b3, b4⟩ := (S σ₂).inter_face hρ' r₂ (by rw [heq]; exact ⟨x, hx⟩)
        exact ⟨ζ, ⟨σ₂, h₂, b1⟩, b2.trans a2, b3, b4.trans heq⟩ }
  refine ⟨K', ⟨subset_antisymm ?_ ?_, ?_⟩, ?_⟩
  · refine iUnion₂_subset ?_
    rintro ρ ⟨σ, hσ, hρ⟩
    exact (Sc σ hσ ρ hρ).trans (carrier_sub hσ.1)
  · intro x hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hx
    obtain ⟨σ, h1, h2, h3⟩ := hpure τ hτ
    have : x ∈ (S σ).polyhedron := Sp' σ ⟨h1, h2⟩ ▸ face_sub h3 hxτ
    obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 this
    exact mem_iUnion₂.2 ⟨ρ, ⟨σ, ⟨h1, h2⟩, hρ⟩, hxρ⟩
  · rintro ρ ⟨σ, hσ, hρ⟩; exact ⟨σ, hσ.1, Sc σ hσ ρ hρ⟩
  · rintro ρ ⟨σ, hσ, hρ⟩
    obtain ⟨ρ', a, b⟩ := (Ssub σ hσ).2 ρ hρ
    exact ⟨σ, hσ.1, hσ.2, ρ', a, b⟩

end Rado

end PartA1

section PartH10
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

section glue
variable {M : Type*} [TopologicalSpace M] [T2Space M] {M' : Type*} [TopologicalSpace M'] [T2Space M']

lemma glue_cont {ι : Type*} {g : M → M'} (hg : Continuous g) (Q O : ι → Set M) (hQ : ∀ i, IsClosed (Q i))
    (hlf : LocallyFinite Q) (hO : IsOpen (⋃ i, O i))
    (hdis : ∀ i j, i ≠ j → Disjoint (O i) (Q j)) (Ψ : ι → M → M') (hc : ∀ i, ContinuousOn (Ψ i) (Q i))
    (he : ∀ i, ∀ x ∈ Q i, x ∉ O i → Ψ i x = g x) (hOQ : ∀ i, O i ⊆ Q i) :
    ∃ G : M → M', Continuous G ∧ (∀ i, ∀ x ∈ Q i, G x = Ψ i x) ∧ ∀ x, (∀ i, x ∉ O i) → G x = g x := by
  classical
  set G : M → M' := fun x => if h : ∃ i, x ∈ O i then Ψ h.choose x else g x with hG
  have h1 : ∀ i, ∀ x ∈ Q i, G x = Ψ i x := by
    intro i x hx
    by_cases h : ∃ j, x ∈ O j
    · have : h.choose = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hdis _ _ hne) h.choose_spec hx
      simp only [hG, dif_pos h, this]
    · simp only [hG, dif_neg h]
      exact (he i x hx fun h' => h ⟨i, h'⟩).symm
  have h2 : ∀ x, (∀ i, x ∉ O i) → G x = g x := fun x hx => dif_neg fun ⟨i, hi⟩ => hx i hi
  refine ⟨G, ?_, h1, h2⟩
  let f : Option ι → Set M := fun o => o.elim (⋃ i, O i)ᶜ Q
  have hf : LocallyFinite f := by
    intro x
    obtain ⟨t, ht, hfin⟩ := hlf x
    refine ⟨t, ht, ((hfin.image some).union (finite_singleton none)).subset ?_⟩
    rintro (_ | i) hi
    · exact Or.inr rfl
    · exact Or.inl ⟨i, hi, rfl⟩
  refine hf.continuous ?_ ?_ ?_
  · rw [eq_univ_iff_forall]; intro x
    by_cases h : x ∈ ⋃ i, O i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, hOQ i hi⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  · rintro (_ | i)
    · exact hO.isClosed_compl
    · exact hQ i
  · rintro (_ | i)
    · refine hg.continuousOn.congr fun x hx => h2 x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
    · exact (hc i).congr (h1 i)

lemma glue_homeo {ι : Type*} (g : M ≃ₜ M') (Q O : ι → Set M) (hQ : ∀ i, IsCompact (Q i))
    (hlf : LocallyFinite Q) (hO : IsOpen (⋃ i, O i))
    (hdis : ∀ i j, i ≠ j → Disjoint (O i) (Q j)) (hOQ : ∀ i, O i ⊆ Q i) (Ψ : ι → M → M') (hc : ∀ i, ContinuousOn (Ψ i) (Q i))
    (hi : ∀ i, InjOn (Ψ i) (Q i)) (him : ∀ i, Ψ i '' Q i = g '' Q i)
    (he : ∀ i, ∀ x ∈ Q i, x ∉ O i → Ψ i x = g x) :
    ∃ G : M ≃ₜ M', (∀ i, ∀ x ∈ Q i, G x = Ψ i x) ∧ ∀ x, (∀ i, x ∉ O i) → G x = g x := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨g, fun i x => (IsEmpty.false x).elim, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨G, Gc, G1, G2⟩ := glue_cont g.continuous Q O (fun i => (hQ i).isClosed) hlf hO hdis Ψ hc he hOQ
  have hio : ∀ i, Ψ i '' O i = g '' O i := by
    intro i
    have h1 : Ψ i '' (Q i \ O i) = g '' (Q i \ O i) := image_congr fun x hx => he i x hx.1 hx.2
    have h2 : Ψ i '' (Q i \ (Q i \ O i)) = g '' (Q i \ (Q i \ O i)) := by
      rw [(hi i).image_sdiff_subset sdiff_subset, g.injective.injOn.image_sdiff_subset sdiff_subset, him i, h1]
    rwa [sdiff_sdiff_cancel_left (hOQ i)] at h2
  set Ψ' : ι → M' → M := fun i => Function.invFunOn (Ψ i) (Q i) with hΨ'
  have hl : ∀ i, LeftInvOn (Ψ' i) (Ψ i) (Q i) := fun i => (hi i).leftInvOn_invFunOn
  obtain ⟨H, Hc, H1, H2⟩ := glue_cont g.symm.continuous (fun i => g '' Q i) (fun i => g '' O i)
    (fun i => ((hQ i).image g.continuous).isClosed)
    (by
      have := hlf.preimage_continuous g.symm.continuous
      refine this.subset fun i => ?_
      rintro _ ⟨x, hx, rfl⟩; simpa using hx)
    (by rw [← image_iUnion]; exact g.isOpenMap _ hO)
    (fun i j hij => (disjoint_image_iff g.injective).2 (hdis i j hij)) Ψ'
    (fun i => by rw [← him i]; exact inv_cont (hQ i) (hc i) (hi i))
    (by
      rintro i _ ⟨x, hx, rfl⟩ hn
      have hxO : x ∉ O i := fun h => hn ⟨x, h, rfl⟩
      rw [← he i x hx hxO, hl i hx, he i x hx hxO, g.symm_apply_apply])
    (fun i => image_mono (hOQ i))
  have hHG : ∀ x, H (G x) = x := by
    intro x
    by_cases h : ∃ i, x ∈ O i
    · obtain ⟨i, hx⟩ := h
      rw [G1 i x (hOQ i hx), H1 i _ (him i ▸ mem_image_of_mem _ (hOQ i hx)), hl i (hOQ i hx)]
    · push Not at h
      rw [G2 x h, H2 _ (fun i => by rintro ⟨y, hy, hxy⟩; exact h i (g.injective hxy ▸ hy)), g.symm_apply_apply]
  have hGH : ∀ y, G (H y) = y := by
    intro y
    by_cases h : ∃ i, y ∈ g '' O i
    · obtain ⟨i, hy⟩ := h
      rw [← hio i] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [H1 i _ (him i ▸ mem_image_of_mem _ (hOQ i hx)), hl i (hOQ i hx), G1 i x (hOQ i hx)]
    · push Not at h
      rw [H2 y h, G2 _ (fun i hi' => h i ⟨_, hi', by simp⟩), g.apply_symm_apply]
  exact ⟨⟨⟨G, H, hHG, hGH⟩, Gc, Hc⟩, G1, G2⟩

/-- the case of faces -/
lemma glue_faces {ι : Type*} (g : M ≃ₜ M') (θ : ι → Q2 → M) (hθ : ∀ i, IsFace (θ i))
    (hlf : LocallyFinite fun i => Dk (θ i)) (hdis : ∀ i j, i ≠ j → Disjoint (Bl (θ i)) (Dk (θ j))) (Ψ : ι → M → M')
    (hΨ : ∀ i, FMap (θ i) (g ∘ θ i) (Ψ i)) (he : ∀ i, ∀ x ∈ Sp (θ i), Ψ i x = g x) :
    ∃ G : M ≃ₜ M', (∀ i, ∀ x ∈ Dk (θ i), G x = Ψ i x) ∧ ∀ x, (∀ i, x ∉ Bl (θ i)) → G x = g x := by
  refine glue_homeo g (fun i => Dk (θ i)) (fun i => Bl (θ i)) (fun i => (hθ i).compact) hlf
    (isOpen_iUnion fun i => (hθ i).op) hdis (fun i => Bl_sub _) Ψ (fun i => (hΨ i).cont) (fun i => (hΨ i).inj)
    (fun i => by rw [(hΨ i).d, Dk_comp]) fun i x hx hn => he i x ?_
  rw [Dk, IsFace.union] at hx
  exact hx.resolve_left hn

end glue

variable {n : ℕ} {K : EuclideanComplex n}

/-- an injective disk in a star is a face -/
lemma face_of_inj (hK : IsTriangulatedManifold 2 K) {v : En n} (hvV : v ∈ K.vertices) {f : Q2 → K.polyhedron}
    (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) (h1 : Dk f ⊆ Cst K v) (h2 : Bl f ⊆ Ost K v) :
    IsFace f := by
  obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K hK hvV
  refine ⟨hc, hi, ?_⟩
  have hm : MapsTo f (closedBall 0 1) (Cst K v) := fun q hq => h1 ⟨q, hq, rfl⟩
  have h3 : IsOpen ((fun q => cE.symm (φ (f q))) '' ball 0 1) :=
    iod_C (cE.symm.continuous.comp_continuousOn (hP.φc.comp hc hm)) (cE.symm.injective.comp_injOn (hP.φi.comp hi hm))
  have h4 : IsOpen ((fun q => φ (f q)) '' ball 0 1) := by
    have h5 := cE.toHomeomorph.isOpenMap _ h3
    have h6 : (fun q => φ (f q)) '' ball 0 1 = cE.toHomeomorph '' ((fun q => cE.symm (φ (f q))) '' ball 0 1) := by
      rw [image_image]; exact image_congr fun q _ => (cE.apply_symm_apply _).symm
    rw [h6]; exact h5
  have h5 : f '' ball 0 1 = Ost K v ∩ φ ⁻¹' ((fun q => φ (f q)) '' ball 0 1) := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨h2 ⟨q, hq, rfl⟩, q, hq, rfl⟩
    · rintro ⟨hx, q, hq, hqe⟩
      exact ⟨q, hq, hP.φi (hm (ball_subset_closedBall hq)) (Ost_Cst K v hx) hqe⟩
  rw [h5]
  exact (hP.φc.mono (Ost_Cst K v)).isOpen_inter_preimage (Ost_open K v) h4

/-- positivity of a barycentric coordinate -/
lemma Ost_of_pos {v : En n} {σ : Simplex n} (hσ : σ ∈ K.simplices) (hv : v ∈ σ.vertices) {x : K.polyhedron}
    (hx : x.1 ∈ σ.carrier) (hp : 0 < BT.bary σ v x.1) : x ∈ Ost K v := by
  intro ω hω hxω
  obtain ⟨κ, hκ, k1, k2, k3, -⟩ := BT.hull_int hσ hω subset_rfl subset_rfl hx hxω
  by_contra hn
  have := (BT.face_mem σ k1 hx).1 k3 v hv fun h => hn (k2 h)
  exact hp.ne' this

lemma Ost_pos {v : En n} {σ : Simplex n} (hσ : σ ∈ K.simplices) {x : K.polyhedron}
    (hx : x.1 ∈ σ.carrier) (h : x ∈ Ost K v) : 0 < BT.bary σ v x.1 := by
  classical
  have hv := h σ hσ hx
  refine lt_of_le_of_ne ((BT.repr σ hx).1 v hv) fun h0 => ?_
  have hs : σ.vertices.erase v ⊆ σ.vertices := Finset.erase_subset _ _
  have h1 : x.1 ∈ convexHull ℝ ((σ.vertices.erase v : Finset (En n)) : Set (En n)) := by
    rw [BT.face_mem σ hs hx]
    intro u hu hn
    have : u = v := by simpa [hu] using hn
    rw [this]; exact h0.symm
  have hne : (σ.vertices.erase v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h'; rw [h'] at h1; simp at h1
  have := h _ (K.face_closed hσ (τ := BT.sub σ _ hs hne) hs) h1
  simp [BT.sub] at this

lemma lf_aux {ι : Type*} (Q : ι → Set K.polyhedron) (R : Simplex n → Set ι) (hR : ∀ σ, (R σ).Finite)
    (h : ∀ i, ∀ y ∈ Q i, ∃ σ ∈ K.simplices, y.1 ∈ σ.carrier ∧ i ∈ R σ) : LocallyFinite Q := by
  intro x
  obtain ⟨t, ht, hfin⟩ := K.locallyFinite x.1
  refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt ht, ?_⟩
  refine (hfin.biUnion fun σ _ => hR σ.1).subset ?_
  rintro i ⟨y, hy, hyt⟩
  obtain ⟨σ, hσ, h1, h2⟩ := h i y hy
  exact mem_iUnion₂.2 ⟨⟨σ, hσ⟩, ⟨y.1, h1, hyt⟩, h2⟩

/-- small disjoint neighbourhoods of the vertices -/
def Wv (K : EuclideanComplex n) (v : En n) : Set K.polyhedron :=
  {x | x ∈ Ost K v ∧ ∀ σ ∈ K.simplices, x.1 ∈ σ.carrier → 1/2 < BT.bary σ v x.1}

lemma Wv_nhds {v : En n} (hvV : v ∈ K.vertices) {vh : K.polyhedron} (hv : vh.1 = v) : Wv K v ∈ 𝓝 vh := by
  have hvO : vh ∈ Ost K v := by subst hv; exact WC.mem_openStar_self K hvV vh.2
  have hfin : {σ | σ ∈ K.simplices ∧ v ∈ σ.vertices}.Finite := by
    refine (lf_compact K (isCompact_singleton (x := v))).subset ?_
    rintro σ ⟨h1, h2⟩; exact ⟨h1, v, BT.vmem h2, rfl⟩
  have h1 : ∀ σ ∈ {σ | σ ∈ K.simplices ∧ v ∈ σ.vertices}, {x : K.polyhedron | 1/2 < BT.bary σ v x.1} ∈ 𝓝 vh := by
    rintro σ ⟨h1, h2⟩
    have hc : Continuous fun x : K.polyhedron => BT.bary σ v x.1 :=
      (AffineMap.continuous_of_finiteDimensional _).comp continuous_subtype_val
    refine (isOpen_lt continuous_const hc).mem_nhds ?_
    show 1/2 < BT.bary σ v vh.1
    rw [hv, BT.bary_vertex σ v h2]; norm_num
  filter_upwards [(Ost_open K v).mem_nhds hvO, (biInter_mem hfin).2 h1] with x hx1 hx2
  exact ⟨hx1, fun σ hσ hxσ => mem_iInter₂.1 hx2 σ ⟨hσ, hx1 σ hσ hxσ⟩⟩

lemma Wv_dis {v w : En n} (hne : v ≠ w) : Disjoint (Wv K v) (Wv K w) := by
  classical
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  obtain ⟨σ, hσ, hx⟩ := mem_iUnion₂.1 x.2
  have a := h2 σ hσ hx
  have b := h4 σ hσ hx
  obtain ⟨r0, r1, -⟩ := BT.repr σ hx
  have hs : ({v, w} : Finset (En n)) ⊆ σ.vertices := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact h1 σ hσ hx
    · exact h3 σ hσ hx
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => BT.bary σ u x.1) hs (fun u hu _ => r0 u hu)
  rw [r1, Finset.sum_pair hne] at this
  linarith

/-- the nonempty faces -/
lemma faces_fin (σ : Simplex n) : {τ : Simplex n | τ.IsFace σ}.Finite := by
  refine Set.Finite.of_finite_image (f := Simplex.vertices) ?_ (fun a _ b _ h => BT.sx_ext h)
  refine (σ.vertices.powerset.finite_toSet).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ)


end Rado

end PartH10

section PartD1
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

/-! planar models -/
def DF : Set E2 := {z | |z 0| + |z 1| ≤ 1}
def DH : Set E2 := {z | |z 0| + |z 1| ≤ 1 ∧ 0 ≤ z 1}
noncomputable def pt (x y : ℝ) : E2 := WC.mk2 x y

lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl
lemma pt_ext {z z' : E2} (h0 : z 0 = z' 0) (h1 : z 1 = z' 1) : z = z' := by
  ext i; fin_cases i; exacts [h0, h1]
lemma co_cont (i : Fin 2) : Continuous fun z : E2 => z i := by fun_prop

lemma DF_closed : IsClosed DF := isClosed_le ((co_cont 0).abs.add (co_cont 1).abs) continuous_const
lemma DF_convex : Convex ℝ DF := by
  intro x hx y hy a b ha hb hab
  simp only [DF, mem_ofPred_eq] at *
  have h1 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h2 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h1, h2]
  have k1 := abs_add_le (a * x 0) (b * y 0)
  have k2 := abs_add_le (a * x 1) (b * y 1)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at k1 k2
  nlinarith
lemma DF_compact : IsCompact DF := by
  refine (isCompact_closedBall (0:E2) 2).of_isClosed_subset DF_closed fun z hz => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
  have hz' : |z 0| + |z 1| ≤ 1 := hz
  have a0 := abs_nonneg (z 0)
  have a1 := abs_nonneg (z 1)
  simp only [Real.norm_eq_abs]
  nlinarith
lemma DH_eq : DH = DF ∩ {z | 0 ≤ z 1} := rfl
lemma DH_convex : Convex ℝ DH := by
  rw [DH_eq]; refine DF_convex.inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at *
  have h2 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
  rw [h2]; positivity
lemma DH_compact : IsCompact DH := DF_compact.inter_right (isClosed_le continuous_const (co_cont 1))

lemma nudge {D : Set E2} {z d : E2} (hz : z ∈ interior D) : ∃ ε > 0, z + (ε:ℝ) • d ∈ D := by
  have hc : ContinuousAt (fun r : ℝ => z + r • d) 0 := by fun_prop
  have h3 : ∀ᶠ r : ℝ in 𝓝 0, z + r • d ∈ interior D := hc (isOpen_interior.mem_nhds (by simpa using hz))
  have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0, z + r • d ∈ interior D := h3.filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr'⟩ := (h4.and self_mem_nhdsWithin).exists
  exact ⟨r, hr', interior_subset hr⟩

lemma DF_int {z : E2} (hz : z ∈ interior DF) : |z 0| + |z 1| < 1 := by
  obtain ⟨ε, hε, h⟩ := nudge (d := z) hz
  have hz' : |z 0| + |z 1| ≤ 1 := (interior_subset hz : z ∈ DF)
  have h1 : z + ε • z = (1 + ε) • z := by rw [add_smul, one_smul]
  rw [h1] at h
  have h2 : |((1 + ε) • z) 0| + |((1 + ε) • z) 1| ≤ 1 := h
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (show 0 < 1 + ε by linarith)] at h2
  nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]

lemma DH_int {z : E2} (hz : z ∈ interior DH) : |z 0| + |z 1| < 1 ∧ 0 < z 1 := by
  refine ⟨DF_int (interior_mono (fun _ h => h.1) hz), ?_⟩
  obtain ⟨ε, hε, h⟩ := nudge (d := pt 0 (-1)) hz
  have h2 : 0 ≤ (z + ε • pt 0 (-1)) 1 := h.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt1] at h2
  linarith

lemma DF_int' {z : E2} (hz : |z 0| + |z 1| < 1) : z ∈ interior DF :=
  mem_interior.2 ⟨{z | |z 0| + |z 1| < 1}, fun z hz => (le_of_lt hz : |z 0| + |z 1| ≤ 1), isOpen_lt ((co_cont 0).abs.add (co_cont 1).abs) continuous_const, hz⟩
lemma DH_int' {z : E2} (hz : |z 0| + |z 1| < 1) (h : 0 < z 1) : z ∈ interior DH :=
  mem_interior.2 ⟨{z | |z 0| + |z 1| < 1} ∩ {z | 0 < z 1}, fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩,
    (isOpen_lt ((co_cont 0).abs.add (co_cont 1).abs) continuous_const).inter (isOpen_lt continuous_const (co_cont 1)), hz, h⟩

/-! the parametrization -/
variable {n : ℕ} {K : EuclideanComplex n}

noncomputable def tri (v w c : En n) (X Y : ℝ) : En n := ((1 - Y - X)/2) • v + ((1 - Y + X)/2) • w + Y • c
noncomputable def dm (v w c c' : En n) (z : E2) : En n :=
  ((1 - |z 1| - z 0)/2) • v + ((1 - |z 1| + z 0)/2) • w + (max (z 1) 0) • c + (max (-z 1) 0) • c'

lemma dm_pos {v w c c' : En n} {z : E2} (h : 0 ≤ z 1) : dm v w c c' z = tri v w c (z 0) (z 1) := by
  unfold dm tri; rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; simp
lemma dm_neg {v w c c' : En n} {z : E2} (h : z 1 ≤ 0) : dm v w c c' z = tri v w c' (z 0) (-z 1) := by
  unfold dm tri; rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; simp
lemma dm_cont (v w c c' : En n) : Continuous (dm v w c c') := by
  unfold dm
  have h0 := co_cont 0
  have h1 := co_cont 1
  fun_prop

lemma aff3 {F : Type*} [AddCommGroup F] [Module ℝ F] (A : En n →ᵃ[ℝ] F) (v w c : En n) {p q r : ℝ} (h : p + q + r = 1) :
    A (p • v + q • w + r • c) = p • A v + q • A w + r • A c := by
  have := BT.affine_sum A (Finset.univ : Finset (Fin 3)) ![p, q, r] ![v, w, c] (by simp [Fin.sum_univ_three, h])
  simpa [Fin.sum_univ_three] using this

structure Tri (K : EuclideanComplex n) (σ : Simplex n) (v w x : En n) : Prop where
  mem : σ ∈ K.simplices
  vs : σ.vertices = {v, w, x}
  vw : v ≠ w
  xv : x ≠ v
  xw : x ≠ w

/-- `c` is a symmetric point of the triangle -/
structure Sy (σ : Simplex n) (v w x c : En n) (α γ : ℝ) : Prop where
  bv : BT.bary σ v c = α
  bw : BT.bary σ w c = α
  bx : BT.bary σ x c = γ
  m : c ∈ σ.carrier
  g : 0 < γ

variable {σ σ' : Simplex n} {v w x x' c c' : En n} {α γ α' γ' : ℝ}

lemma Tri.hv (h : Tri K σ v w x) : v ∈ σ.vertices := by rw [h.vs]; simp
lemma Tri.hw (h : Tri K σ v w x) : w ∈ σ.vertices := by rw [h.vs]; simp
lemma Tri.hx (h : Tri K σ v w x) : x ∈ σ.vertices := by rw [h.vs]; simp
lemma Tri.cases (h : Tri K σ v w x) {u : En n} (hu : u ∈ σ.vertices) : u = v ∨ u = w ∨ u = x := by
  rw [h.vs] at hu; simpa using hu

lemma Tri.sum (h : Tri K σ v w x) {E : Type*} [AddCommMonoid E] (f : En n → E) : ∑ u ∈ σ.vertices, f u = f v + f w + f x := by
  rw [h.vs, Finset.sum_insert, Finset.sum_pair h.xw.symm, add_assoc]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h.vw, h.xv.symm⟩

lemma Tri.repr (h : Tri K σ v w x) {p : En n} (hp : p ∈ σ.carrier) : 0 ≤ BT.bary σ v p ∧ 0 ≤ BT.bary σ w p ∧ 0 ≤ BT.bary σ x p ∧
    BT.bary σ v p + BT.bary σ w p + BT.bary σ x p = 1 ∧ BT.bary σ v p • v + BT.bary σ w p • w + BT.bary σ x p • x = p := by
  obtain ⟨h0, h1, h2⟩ := BT.repr σ hp
  rw [h.sum] at h1 h2
  exact ⟨h0 _ h.hv, h0 _ h.hw, h0 _ h.hx, h1, h2⟩

lemma tri_co (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (X Y : ℝ) :
    BT.bary σ v (tri v w c X Y) = (1 - Y - X)/2 + α * Y ∧ BT.bary σ w (tri v w c X Y) = (1 - Y + X)/2 + α * Y ∧
      BT.bary σ x (tri v w c X Y) = γ * Y := by
  have hs : (1 - Y - X)/2 + (1 - Y + X)/2 + Y = 1 := by ring
  unfold tri
  rw [aff3 _ _ _ _ hs, aff3 _ _ _ _ hs, aff3 _ _ _ _ hs, hc.bv, hc.bw, hc.bx,
    BT.bary_vertex σ v h.hv, BT.bary_vertex σ v h.hw, BT.bary_vertex σ w h.hv, BT.bary_vertex σ w h.hw,
    BT.bary_vertex σ x h.hv, BT.bary_vertex σ x h.hw, if_neg h.vw, if_neg h.vw.symm, if_neg h.xv.symm, if_neg h.xw.symm]
  simp only [if_true, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> ring

lemma tri_mem (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) {X Y : ℝ} (hXY : |X| + Y ≤ 1) (hY : 0 ≤ Y) : tri v w c X Y ∈ σ.carrier := by
  have hcv : Convex ℝ σ.carrier := convex_convexHull ℝ _
  have := abs_le.1 (show |X| ≤ 1 - Y by linarith)
  have h1 := hcv.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![(1 - Y - X)/2, (1 - Y + X)/2, Y]) (z := ![v, w, c])
    (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i; exacts [BT.vmem h.hv, BT.vmem h.hw, hc.m])
  simpa [Fin.sum_univ_three, tri] using h1

lemma tri_inj (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) {X Y X' Y' : ℝ} (he : tri v w c X Y = tri v w c X' Y') : X = X' ∧ Y = Y' := by
  obtain ⟨a1, a2, a3⟩ := tri_co h hc X Y
  obtain ⟨b1, b2, b3⟩ := tri_co h hc X' Y'
  rw [he] at a1 a2 a3
  have h1 : Y = Y' := mul_left_cancel₀ hc.g.ne' (a3.symm.trans b3)
  subst h1
  exact ⟨by linarith, rfl⟩

lemma tri_surj (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) {p : En n} (hp : p ∈ σ.carrier) {X Y : ℝ}
    (h1 : BT.bary σ v p = (1 - Y - X)/2 + α * Y) (h2 : BT.bary σ w p = (1 - Y + X)/2 + α * Y) (h3 : BT.bary σ x p = γ * Y)
    (hXY : |X| + Y ≤ 1) (hY : 0 ≤ Y) : tri v w c X Y = p := by
  obtain ⟨a1, a2, a3⟩ := tri_co h hc X Y
  have h4 := (h.repr (tri_mem h hc hXY hY)).2.2.2.2
  rw [a1, a2, a3, ← h1, ← h2, ← h3, (h.repr hp).2.2.2.2] at h4
  exact h4.symm

lemma cross_ne (h : Tri K σ v w x) (h' : Tri K σ' v w x') (hne : σ ≠ σ') [Nonempty K.polyhedron] {p : En n} (hp : p ∈ σ.carrier) (hp' : p ∈ σ'.carrier)
    (hpos : 0 < BT.bary σ x p) : False := by
  have h1 : (⟨p, carrier_sub h.mem hp⟩ : K.polyhedron) ∈ Ost K x := Ost_of_pos h.mem h.hx hp hpos
  have h2 := h1 σ' h'.mem hp'
  rcases h'.cases h2 with h3 | h3 | h3
  · exact h.xv h3
  · exact h.xw h3
  · exact hne (BT.sx_ext (by rw [h.vs, h'.vs, h3]))

lemma dm_mem (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ') {z : E2} (hz : z ∈ DF) :
    (0 ≤ z 1 ∧ dm v w c c' z ∈ σ.carrier) ∨ (z 1 ≤ 0 ∧ dm v w c c' z ∈ σ'.carrier) := by
  have hz' : |z 0| + |z 1| ≤ 1 := hz
  rcases le_total 0 (z 1) with h1 | h1
  · left; refine ⟨h1, ?_⟩; rw [dm_pos h1]; rw [abs_of_nonneg h1] at hz'; exact tri_mem h hc hz' h1
  · right; refine ⟨h1, ?_⟩; rw [dm_neg h1]; rw [abs_of_nonpos h1] at hz'; exact tri_mem h' hc' hz' (by linarith)

lemma dm_ost [Nonempty K.polyhedron] (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ') (ha : 0 ≤ α) (ha' : 0 ≤ α') {z : E2} (hz : |z 0| + |z 1| < 1) :
    mkp K (dm v w c c' z) ∈ Ost K v ∧ mkp K (dm v w c c' z) ∈ Ost K w := by
  rcases dm_mem h hc h' hc' (le_of_lt hz) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := mkp_val (carrier_sub h.mem h2)
    rw [abs_of_nonneg h1] at hz
    have h3 := abs_lt.1 (show |z 0| < 1 - z 1 by linarith)
    have hco := tri_co h hc (z 0) (z 1)
    rw [← dm_pos (c' := c') h1] at hco
    constructor
    · refine Ost_of_pos h.mem h.hv (by rw [hv]; exact h2) ?_
      rw [hv, hco.1]; nlinarith
    · refine Ost_of_pos h.mem h.hw (by rw [hv]; exact h2) ?_
      rw [hv, hco.2.1]; nlinarith
  · have hv := mkp_val (carrier_sub h'.mem h2)
    rw [abs_of_nonpos h1] at hz
    have h3 := abs_lt.1 (show |z 0| < 1 - (-z 1) by linarith)
    have hco := tri_co h' hc' (z 0) (-z 1)
    rw [← dm_neg (c := c) h1] at hco
    constructor
    · refine Ost_of_pos h'.mem h'.hv (by rw [hv]; exact h2) ?_
      rw [hv, hco.1]; nlinarith
    · refine Ost_of_pos h'.mem h'.hw (by rw [hv]; exact h2) ?_
      rw [hv, hco.2.1]; nlinarith

lemma dm_inj [Nonempty K.polyhedron] (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ') {D : Set E2} (hD : D ⊆ DF)
    (hs : (∀ z ∈ D, 0 ≤ z 1) ∨ σ ≠ σ') : InjOn (dm v w c c') D := by
  have pp : ∀ z ∈ D, ∀ z' ∈ D, 0 ≤ z 1 → 0 ≤ z' 1 → dm v w c c' z = dm v w c c' z' → z = z' := by
    intro z _ z' _ h1 h2 he
    rw [dm_pos h1, dm_pos h2] at he
    obtain ⟨a, b⟩ := tri_inj h hc he; exact pt_ext a b
  rcases hs with hs | hs
  · exact fun z hz z' hz' he => pp z hz z' hz' (hs z hz) (hs z' hz') he
  have pn : ∀ z ∈ D, ∀ z' ∈ D, 0 < z 1 → z' 1 ≤ 0 → dm v w c c' z = dm v w c c' z' → False := by
    intro z hz z' hz' h1 h2 he
    have m1 : dm v w c c' z ∈ σ.carrier := by
      have := hD hz; have h3 : |z 0| + |z 1| ≤ 1 := this
      rw [abs_of_nonneg h1.le] at h3
      rw [dm_pos h1.le]; exact tri_mem h hc h3 h1.le
    have m2 : dm v w c c' z' ∈ σ'.carrier := by
      have := hD hz'; have h3 : |z' 0| + |z' 1| ≤ 1 := this
      rw [abs_of_nonpos h2] at h3
      rw [dm_neg h2]; exact tri_mem h' hc' h3 (by linarith)
    refine cross_ne h h' hs m1 (he ▸ m2) ?_
    rw [dm_pos h1.le, (tri_co h hc _ _).2.2]; exact mul_pos hc.g h1
  intro z hz z' hz' he
  rcases lt_or_ge 0 (z 1) with h1 | h1
  · rcases lt_or_ge 0 (z' 1) with h2 | h2
    · exact pp z hz z' hz' h1.le h2.le he
    · exact (pn z hz z' hz' h1 h2 he).elim
  · rcases lt_or_ge 0 (z' 1) with h2 | h2
    · exact (pn z' hz' z hz h2 h1 he.symm).elim
    · rw [dm_neg h1, dm_neg h2] at he
      obtain ⟨a, b⟩ := tri_inj h' hc' he; exact pt_ext a (by linarith)

lemma dm_face [Nonempty K.polyhedron] (hK : IsTriangulatedManifold 2 K) (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ')
    (ha : 0 ≤ α) (ha' : 0 ≤ α') {D : Set E2} (hD : D ⊆ DF) (hDc : IsCompact D) (hDx : Convex ℝ D) (hDi : (interior D).Nonempty)
    (hs : (∀ z ∈ D, 0 ≤ z 1) ∨ σ ≠ σ') :
    ∃ θ : Q2 → K.polyhedron, IsFace θ ∧ Dk θ = (fun z => mkp K (dm v w c c' z)) '' D ∧
      Bl θ = (fun z => mkp K (dm v w c c' z)) '' interior D ∧ Sp θ = (fun z => mkp K (dm v w c c' z)) '' frontier D := by
  obtain ⟨η, hη, e1, e2, e3⟩ := convex_face hDx hDc hDi
  set f : E2 → K.polyhedron := fun z => mkp K (dm v w c c' z) with hf
  have hmem : ∀ z ∈ D, ∃ τ ∈ K.simplices, v ∈ τ.vertices ∧ dm v w c c' z ∈ τ.carrier := by
    intro z hz
    rcases dm_mem h hc h' hc' (hD hz) with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ⟨σ, h.mem, h.hv, h2⟩
    · exact ⟨σ', h'.mem, h'.hv, h2⟩
  have hP : ∀ z ∈ D, dm v w c c' z ∈ K.polyhedron := fun z hz => by
    obtain ⟨τ, a, -, b⟩ := hmem z hz; exact carrier_sub a b
  have hηD : MapsTo η (closedBall 0 1) D := fun q hq => e1 ▸ mem_image_of_mem η hq
  have fc : ContinuousOn f D := mkp_cont.comp (dm_cont v w c c').continuousOn hP
  have fi : InjOn f D := by
    intro z hz z' hz' he
    have := congrArg Subtype.val he
    simp only [hf] at this
    rw [mkp_val (hP z hz), mkp_val (hP z' hz')] at this
    exact dm_inj h hc h' hc' hD hs hz hz' this
  refine ⟨f ∘ η, face_of_inj hK (vtx_of h.mem h.hv) (fc.comp hη.cont hηD) (fi.comp hη.inj hηD) ?_ ?_, by rw [Dk_comp, e1],
    by rw [Bl_comp, e2], by rw [Sp_comp, e3]⟩
  · rw [Dk_comp, e1]; rintro _ ⟨z, hz, rfl⟩
    obtain ⟨τ, a, b, c⟩ := hmem z hz
    exact ⟨τ, a, b, by simp only [hf]; rw [mkp_val (hP z hz)]; exact c⟩
  · rw [Bl_comp, e2]; rintro _ ⟨z, hz, rfl⟩
    exact (dm_ost h hc h' hc' ha ha' (DF_int (interior_mono hD hz))).1

end Rado

end PartD1

section PartP1
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

def PAon (γ : ℝ → E) (a b : ℝ) : Prop := ∃ T : Finset ℝ, ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ r ∈ T, r ∉ Ioo u v) →
  ∃ A : ℝ →ᵃ[ℝ] E, ∀ t ∈ Icc u v, γ t = A t

lemma PA_ind (Q : ℝ → ℝ → Prop) (T : Finset ℝ) {a b : ℝ}
    (base : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ r ∈ T, r ∉ Ioo u v) → Q u v)
    (step : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b → Q s t → Q t u → Q s u) :
    ∀ u v, a ≤ u → u ≤ v → v ≤ b → Q u v := by
  classical
  have key : ∀ N : ℕ, ∀ u v, a ≤ u → u ≤ v → v ≤ b → (T.filter fun r => r ∈ Ioo u v).card ≤ N → Q u v := by
    intro N
    induction N with
    | zero =>
      intro u v h1 h2 h3 h4
      refine base u v h1 h2 h3 fun r hr hr' => ?_
      have := Finset.card_eq_zero.1 (Nat.le_zero.1 h4)
      have h5 : r ∈ T.filter fun r => r ∈ Ioo u v := Finset.mem_filter.2 ⟨hr, hr'⟩
      rw [this] at h5; simp at h5
    | succ N ih =>
      intro u v h1 h2 h3 h4
      by_cases h : ∃ r ∈ T, r ∈ Ioo u v
      · obtain ⟨r, hr, hr'⟩ := h
        have hlt : ∀ S : Finset ℝ, S ⊆ (T.filter fun r => r ∈ Ioo u v) → r ∉ S → S.card ≤ N := by
          intro S hS hrS
          have : S.card < (T.filter fun r => r ∈ Ioo u v).card :=
            Finset.card_lt_card ((Finset.ssubset_iff_of_subset hS).2 ⟨r, Finset.mem_filter.2 ⟨hr, hr'⟩, hrS⟩)
          omega
        refine step u r v h1 hr'.1.le hr'.2.le h3 (ih u r h1 hr'.1.le (by linarith [hr'.2]) (hlt _ ?_ ?_))
          (ih r v (by linarith [hr'.1]) hr'.2.le h3 (hlt _ ?_ ?_))
        · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans hr'.2⟩
        · simp
        · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hr'.1.trans hx.2.1, hx.2.2⟩
        · simp
      · push Not at h; exact base u v h1 h2 h3 h
  intro u v h1 h2 h3
  exact key _ u v h1 h2 h3 le_rfl


lemma PAon.congr {γ γ' : ℝ → E} {a b : ℝ} (h : PAon γ a b) (he : ∀ t ∈ Icc a b, γ' t = γ t) : PAon γ' a b := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun u v a1 a2 a3 a4 => ?_⟩
  obtain ⟨A, hA⟩ := hT u v a1 a2 a3 a4
  exact ⟨A, fun t ht => by rw [he t ⟨a1.trans ht.1, ht.2.trans a3⟩, hA t ht]⟩

lemma PAon.concat {γ : ℝ → E} {a b c : ℝ} (h : PAon γ a b) (h' : PAon γ b c) : PAon γ a c := by
  classical
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  refine ⟨insert b (T ∪ T'), fun u v a1 a2 a3 a4 => ?_⟩
  have hb := a4 b (by simp)
  by_cases h1 : v ≤ b
  · exact hT u v a1 a2 h1 fun r hr => a4 r (by simp [hr])
  · by_cases h2 : b ≤ u
    · exact hT' u v h2 a2 a3 fun r hr => a4 r (by simp [hr])
    · push Not at h1 h2; exact absurd ⟨h2, h1⟩ hb

lemma PAon.affine {γ : ℝ → E} {a b : ℝ} (A : ℝ →ᵃ[ℝ] E) (h : ∀ t ∈ Icc a b, γ t = A t) : PAon γ a b :=
  ⟨∅, fun u v a1 a2 a3 _ => ⟨A, fun t ht => h t ⟨a1.trans ht.1, ht.2.trans a3⟩⟩⟩

lemma piece {A : ℝ →ᵃ[ℝ] E} {a b : ℝ} {ι : Type*} (I : Set ι) (hI : I.Finite) (C : ι → Set E)
    (hC : ∀ i ∈ I, IsClosed (C i) ∧ Convex ℝ (C i)) (hcov : ∀ t ∈ Icc a b, ∃ i ∈ I, A t ∈ C i) :
    ∃ T : Finset ℝ, ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ r ∈ T, r ∉ Ioo u v) → ∃ i ∈ I, ∀ t ∈ Icc u v, A t ∈ C i := by
  classical
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  set P : ι → Set ℝ := fun i => Icc a b ∩ A ⁻¹' C i with hP
  have hPc : ∀ i ∈ I, IsCompact (P i) := fun i hi => isCompact_Icc.inter_right ((hC i hi).1.preimage hAc)
  have hPx : ∀ i ∈ I, Convex ℝ (P i) := fun i hi => (convex_Icc a b).inter ((hC i hi).2.affine_preimage A)
  refine ⟨(hI.image fun i => sInf (P i)).toFinset ∪ (hI.image fun i => sSup (P i)).toFinset, fun u v h1 h2 h3 h4 => ?_⟩
  obtain ⟨i, hi, hiC⟩ := hcov ((u+v)/2) ⟨by linarith, by linarith⟩
  have hm : (u+v)/2 ∈ P i := ⟨⟨by linarith, by linarith⟩, hiC⟩
  have hne : (P i).Nonempty := ⟨_, hm⟩
  have m1 := (hPc i hi).sInf_mem hne
  have m2 := (hPc i hi).sSup_mem hne
  have b1 : sInf (P i) ≤ (u+v)/2 := csInf_le (hPc i hi).bddBelow hm
  have b2 : (u+v)/2 ≤ sSup (P i) := le_csSup (hPc i hi).bddAbove hm
  have c1 : sInf (P i) ≤ u := by
    by_contra h; push Not at h
    refine h4 (sInf (P i)) (Finset.mem_union_left _ ((Finite.mem_toFinset _).2 ⟨i, hi, rfl⟩)) ⟨h, ?_⟩
    rcases h2.eq_or_lt with h' | h'
    · rw [h'] at b1 h; linarith
    · linarith
  have c2 : v ≤ sSup (P i) := by
    by_contra h; push Not at h
    refine h4 (sSup (P i)) (Finset.mem_union_right _ ((Finite.mem_toFinset _).2 ⟨i, hi, rfl⟩)) ⟨?_, h⟩
    rcases h2.eq_or_lt with h' | h'
    · rw [h'] at b2; linarith
    · linarith
  refine ⟨i, hi, fun t ht => ?_⟩
  exact ((hPx i hi).ordConnected.out m1 m2 ⟨c1.trans ht.1, ht.2.trans c2⟩).2

lemma PAon.comp {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (h : PAon γ a b) {ι : Type*} (I : Set ι) (hI : I.Finite) (C : ι → Set E)
    (hC : ∀ i ∈ I, IsClosed (C i) ∧ Convex ℝ (C i)) (hcov : ∀ t ∈ Icc a b, ∃ i ∈ I, γ t ∈ C i)
    {f : E → E'} (hf : ∀ i ∈ I, ∃ B : E →ᵃ[ℝ] E', ∀ x ∈ C i, f x = B x) : PAon (fun t => f (γ t)) a b := by
  obtain ⟨T, hT⟩ := h
  refine PA_ind (fun u v => PAon (fun t => f (γ t)) u v) T ?_ ?_ a b le_rfl hab le_rfl
  · intro u v h1 h2 h3 h4
    obtain ⟨A, hA⟩ := hT u v h1 h2 h3 h4
    obtain ⟨T', hT'⟩ := piece (A := A) (a := u) (b := v) I hI C hC (fun t ht => by
      rw [← hA t ht]; exact hcov t ⟨h1.trans ht.1, ht.2.trans h3⟩)
    refine ⟨T', fun u' v' a1 a2 a3 a4 => ?_⟩
    obtain ⟨i, hi, hiC⟩ := hT' u' v' a1 a2 a3 a4
    obtain ⟨B, hB⟩ := hf i hi
    refine ⟨B.comp A, fun t ht => ?_⟩
    show f (γ t) = B (A t)
    rw [hA t ⟨a1.trans ht.1, ht.2.trans a3⟩, hB _ (hiC t ht)]
  · intro s t u _ _ _ _ h1 h2; exact h1.concat h2

lemma PAon.rescale {γ : ℝ → E} {a b a' b' c d : ℝ} (h : PAon γ a b) (hc : 0 < c) (h1 : a ≤ c * a' + d) (h2 : c * b' + d ≤ b) :
    PAon (fun t => γ (c * t + d)) a' b' := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image fun r => (r - d) / c, fun u v a1 a2 a3 a4 => ?_⟩
  obtain ⟨A, hA⟩ := hT (c*u+d) (c*v+d) (by nlinarith) (by nlinarith) (by nlinarith) (by
    intro r hr hr'
    refine a4 _ (Finset.mem_image_of_mem _ hr) ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hc]; linarith [hr'.1]
    · rw [div_lt_iff₀ hc]; linarith [hr'.2])
  refine ⟨A.comp (AffineMap.lineMap d (c + d)), fun t ht => ?_⟩
  show γ (c * t + d) = A (AffineMap.lineMap d (c + d) t)
  rw [hA _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
  congr 1; simp [AffineMap.lineMap_apply]; ring

lemma PAon.rev {γ : ℝ → E} (h : PAon γ 0 1) : PAon (fun t => γ (1 - t)) 0 1 := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨T.image fun r => 1 - r, fun u v a1 a2 a3 a4 => ?_⟩
  obtain ⟨A, hA⟩ := hT (1-v) (1-u) (by linarith) (by linarith) (by linarith) (by
    intro r hr hr'
    exact a4 _ (Finset.mem_image_of_mem _ hr) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩)
  refine ⟨A.comp (AffineMap.lineMap 1 0), fun t ht => ?_⟩
  show γ (1 - t) = A (AffineMap.lineMap 1 0 t)
  rw [hA _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  congr 1; simp [AffineMap.lineMap_apply]; ring

lemma PAon.conc {g₁ g₂ : ℝ → E} (h1 : PAon g₁ 0 1) (h2 : PAon g₂ 0 1) (he : g₁ 1 = g₂ 0) : PAon (conc g₁ g₂) 0 1 := by
  refine PAon.concat (b := 1/2) ?_ ?_
  · refine (h1.rescale (c := 2) (d := 0) (a' := 0) (b' := 1/2) (by norm_num) (by norm_num) (by norm_num)).congr ?_
    intro t ht; rw [conc_l ht.2, add_zero]
  · refine (h2.rescale (c := 2) (d := -1) (a' := 1/2) (b' := 1) (by norm_num) (by norm_num) (by norm_num)).congr ?_
    intro t ht; rw [conc_r he ht.1]; rfl

lemma PAon.germ {γ : ℝ → E} {a b : ℝ} (h : PAon γ a b) (hab : a < b) :
    ∃ s ∈ Ioc a b, ∃ A : ℝ →ᵃ[ℝ] E, ∀ t ∈ Icc a s, γ t = A t := by
  classical
  obtain ⟨T, hT⟩ := h
  set T' := insert b (T.filter fun r => r ∈ Ioo a b) with hT'
  have hne : T'.Nonempty := Finset.insert_nonempty _ _
  have hm := T'.min'_mem hne
  have h1 : T'.min' hne ∈ Ioc a b := by
    have hm' : ∀ x ∈ T', x = b ∨ x ∈ T ∧ x ∈ Ioo a b := fun x hx => by
      rwa [hT', Finset.mem_insert, Finset.mem_filter] at hx
    rcases hm' _ hm with h | h
    · rw [h]; exact ⟨hab, le_rfl⟩
    · exact Ioo_subset_Ioc_self h.2
  refine ⟨_, h1, hT a _ le_rfl h1.1.le h1.2 fun r hr hr' => ?_⟩
  have : T'.min' hne ≤ r := T'.min'_le r (by
    rw [hT', Finset.mem_insert, Finset.mem_filter]; exact Or.inr ⟨hr, hr'.1, hr'.2.trans_le h1.2⟩)
  linarith [hr'.2]

/-- the two chart transitions -/
lemma PA_ψ {n : ℕ} {K : EuclideanComplex n} {w : En n} {F : EuclideanComplex 2} {φ : K.polyhedron → E2} {ψ : E2 → K.polyhedron}
    (h : PChart K w F φ ψ) {γ : ℝ → E2} {a b : ℝ} (hab : a ≤ b) (hγ : PAon γ a b) (hm : ∀ t ∈ Icc a b, γ t ∈ F.polyhedron) :
    PAon (fun t => (ψ (γ t)).1) a b := by
  refine hγ.comp hab (f := fun z => (ψ z).1) F.simplices h.fin (fun τ => τ.carrier)
    (fun τ _ => ⟨(carrier_compact τ).isClosed, convex_convexHull ℝ _⟩) ?_ h.ψa
  intro t ht
  obtain ⟨τ, hτ, h⟩ := mem_iUnion₂.1 (hm t ht); exact ⟨τ, hτ, h⟩

lemma star_fin {n : ℕ} (K : EuclideanComplex n) (w : En n) : {σ | σ ∈ K.simplices ∧ w ∈ σ.vertices}.Finite := by
  have h := K.locallyFinite.finite_nonempty_inter_compact (isCompact_singleton (x := w))
  refine (h.image Subtype.val).subset ?_
  rintro σ ⟨h1, h2⟩; exact ⟨⟨σ, h1⟩, ⟨w, subset_convexHull ℝ _ h2, rfl⟩, rfl⟩

lemma PA_φ {n : ℕ} {K : EuclideanComplex n} [Nonempty K.polyhedron] {w : En n} {F : EuclideanComplex 2} {φ : K.polyhedron → E2} {ψ : E2 → K.polyhedron}
    (h : PChart K w F φ ψ) {γ : ℝ → K.polyhedron} {a b : ℝ} (hab : a ≤ b) (hγ : PAon (fun t => (γ t).1) a b) (hm : ∀ t ∈ Icc a b, γ t ∈ Cst K w) :
    PAon (fun t => φ (γ t)) a b := by
  refine (hγ.comp hab (f := fun x => φ (mkp K x)) {σ | σ ∈ K.simplices ∧ w ∈ σ.vertices} (star_fin K w) (fun τ => τ.carrier)
    (fun τ _ => ⟨(carrier_compact τ).isClosed, convex_convexHull ℝ _⟩) ?_ ?_).congr fun t _ => by rw [mkp_eq]
  · intro t ht
    obtain ⟨σ, h1, h2, h3⟩ := hm t ht; exact ⟨σ, ⟨h1, h2⟩, h3⟩
  · rintro σ ⟨h1, h2⟩
    obtain ⟨B, hB⟩ := h.φa σ h1 h2
    refine ⟨B, fun x hx => ?_⟩
    have hv := mkp_val (K := K) (carrier_sub h1 hx)
    rw [hB _ (by rw [hv]; exact hx), hv]

end Rado

end PartP1

section PartD2
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {n : ℕ} {K : EuclideanComplex n} {σ σ' ω : Simplex n} {v w x x' c c' : En n} {α γ α' γ' : ℝ}

lemma bary_face (hf : σ.vertices ⊆ ω.vertices) {p : En n} (hp : p ∈ σ.carrier) {u : En n} (hu : u ∈ σ.vertices) :
    BT.bary ω u p = BT.bary σ u p := by
  classical
  obtain ⟨-, h1, h2⟩ := BT.repr σ hp
  have h3 := BT.affine_sum (BT.bary ω u) σ.vertices (fun y => BT.bary σ y p) id h1
  simp only [id] at h3
  rw [h2] at h3
  rw [h3, Finset.sum_congr rfl fun y hy => by rw [BT.bary_vertex ω u (hf hy)]]
  simp [hu]

def QE (K : EuclideanComplex n) (v w : En n) : Set K.polyhedron :=
  {p | ∃ ω ∈ K.simplices, v ∈ ω.vertices ∧ w ∈ ω.vertices ∧ p.1 ∈ ω.carrier ∧ ∀ u ∈ ω.vertices, u ≠ v → u ≠ w →
    BT.bary ω u p.1 ≤ BT.bary ω v p.1 ∧ BT.bary ω u p.1 ≤ BT.bary ω w p.1}

def OE (K : EuclideanComplex n) (v w : En n) : Set K.polyhedron :=
  {p | p ∈ Ost K v ∧ p ∈ Ost K w ∧ ∀ ω ∈ K.simplices, p.1 ∈ ω.carrier → ∀ u ∈ ω.vertices, u ≠ v → u ≠ w →
    BT.bary ω u p.1 < BT.bary ω v p.1 ∧ BT.bary ω u p.1 < BT.bary ω w p.1}

lemma OE_QE_dis {v' w' : En n} (h : v ≠ w) (h' : v' ≠ w') (hne : ({v, w} : Finset (En n)) ≠ {v', w'}) :
    Disjoint (OE K v w) (QE K v' w') := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, h2, h3⟩ ⟨ω, hω, k1, k2, k3, k4⟩
  have hv := h1 ω hω k3
  have hw := h2 ω hω k3
  have hc : ({v, w} : Finset (En n)).card = ({v', w'} : Finset (En n)).card := by
    rw [Finset.card_pair h, Finset.card_pair h']
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ ({v, w} : Finset (En n)), z ∉ ({v', w'} : Finset (En n)) := by
    by_contra hh; push Not at hh
    exact hne (Finset.eq_of_subset_of_card_le hh hc.ge)
  obtain ⟨u, hu, hu'⟩ : ∃ z ∈ ({v', w'} : Finset (En n)), z ∉ ({v, w} : Finset (En n)) := by
    by_contra hh; push Not at hh
    exact hne (Finset.eq_of_subset_of_card_le hh hc.le).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hz' hu hu'
  have hzω : z ∈ ω.vertices := by rcases hz with rfl | rfl <;> assumption
  have huω : u ∈ ω.vertices := by rcases hu with rfl | rfl <;> assumption
  have a := h3 ω hω k3 u huω hu'.1 hu'.2
  have b := k4 z hzω hz'.1 hz'.2
  rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;> linarith [a.1, a.2, b.1, b.2]

lemma OE_open (v w : En n) : IsOpen (OE K v w) := by
  classical
  have hbc : ∀ (ω : Simplex n) (u : En n), Continuous fun p : K.polyhedron => BT.bary ω u p.1 := fun ω u =>
    (AffineMap.continuous_of_finiteDimensional _).comp continuous_subtype_val
  -- the bad closed sets
  set I : Set (Simplex n) := {ω | ω ∈ K.simplices ∧ v ∈ ω.vertices} with hI
  set B : Simplex n → Set K.polyhedron := fun ω => ⋃ u ∈ {u | u ∈ ω.vertices ∧ u ≠ v ∧ u ≠ w},
    {p | p.1 ∈ ω.carrier ∧ (BT.bary ω v p.1 ≤ BT.bary ω u p.1 ∨ BT.bary ω w p.1 ≤ BT.bary ω u p.1)} with hB
  have hBc : ∀ ω, IsClosed (B ω) := by
    intro ω
    refine Set.Finite.isClosed_biUnion ((ω.vertices.finite_toSet).subset fun u hu => hu.1) fun u _ => ?_
    refine ((carrier_compact ω).isClosed.preimage continuous_subtype_val).inter
      ((isClosed_le (hbc ω v) (hbc ω u)).union (isClosed_le (hbc ω w) (hbc ω u)))
  have he : OE K v w = (Ost K v ∩ Ost K w) ∩ (⋃ ω ∈ I, B ω)ᶜ := by
    ext p; constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun hp => ?_⟩
      obtain ⟨ω, ⟨hω, -⟩, hp⟩ := mem_iUnion₂.1 hp
      obtain ⟨u, ⟨a1, a2, a3⟩, a4, a5⟩ := mem_iUnion₂.1 hp
      have := h3 ω hω a4 u a1 a2 a3
      rcases a5 with a5 | a5 <;> linarith [this.1, this.2]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun ω hω hp u hu hu1 hu2 => ?_⟩
      by_contra hn
      refine h3 (mem_iUnion₂.2 ⟨ω, ⟨hω, h1 ω hω hp⟩, mem_iUnion₂.2 ⟨u, ⟨hu, hu1, hu2⟩, hp, ?_⟩⟩)
      by_contra hn'; push Not at hn'; exact hn ⟨hn'.1, hn'.2⟩
  rw [he]
  exact ((Ost_open K v).inter (Ost_open K w)).inter (Set.Finite.isClosed_biUnion (star_fin K v) fun ω _ => hBc ω).isOpen_compl

variable [Nonempty K.polyhedron]

lemma dm_QE (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ')
    (ha : γ ≤ α) (ha' : γ' ≤ α') {z : E2} (hz : z ∈ DF) : mkp K (dm v w c c' z) ∈ QE K v w := by
  have hz' : |z 0| + |z 1| ≤ 1 := hz
  rcases dm_mem h hc h' hc' hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := mkp_val (carrier_sub h.mem h2)
    rw [abs_of_nonneg h1] at hz'
    have h3 := abs_le.1 (show |z 0| ≤ 1 - z 1 by linarith)
    have hco := tri_co h hc (z 0) (z 1)
    rw [← dm_pos (c' := c') h1] at hco
    refine ⟨σ, h.mem, h.hv, h.hw, by rw [hv]; exact h2, fun u hu hu1 hu2 => ?_⟩
    have : u = x := by rcases h.cases hu with h | h | h; exacts [absurd h hu1, absurd h hu2, h]
    rw [this, hv, hco.1, hco.2.1, hco.2.2]
    constructor <;> nlinarith
  · have hv := mkp_val (carrier_sub h'.mem h2)
    rw [abs_of_nonpos h1] at hz'
    have h3 := abs_le.1 (show |z 0| ≤ 1 - (-z 1) by linarith)
    have hco := tri_co h' hc' (z 0) (-z 1)
    rw [← dm_neg (c := c) h1] at hco
    refine ⟨σ', h'.mem, h'.hv, h'.hw, by rw [hv]; exact h2, fun u hu hu1 hu2 => ?_⟩
    have : u = x' := by rcases h'.cases hu with h | h | h; exacts [absurd h hu1, absurd h hu2, h]
    rw [this, hv, hco.1, hco.2.1, hco.2.2]
    constructor <;> nlinarith

/-- strictness criterion -/
lemma OE_of (h : Tri K σ v w x) {p : K.polyhedron} (hp : p.1 ∈ σ.carrier) (h1 : BT.bary σ x p.1 < BT.bary σ v p.1)
    (h2 : BT.bary σ x p.1 < BT.bary σ w p.1) : p ∈ OE K v w := by
  have h0 := (h.repr hp).2.2.1
  have hv : p ∈ Ost K v := Ost_of_pos h.mem h.hv hp (by linarith)
  have hw : p ∈ Ost K w := Ost_of_pos h.mem h.hw hp (by linarith)
  refine ⟨hv, hw, fun ω hω hpω u hu hu1 hu2 => ?_⟩
  have p1 := Ost_pos hω hpω hv
  have p2 := Ost_pos hω hpω hw
  rcases ((BT.repr ω hpω).1 u hu).eq_or_lt with h3 | h3
  · rw [← h3]; exact ⟨p1, p2⟩
  · have h4 := Ost_of_pos hω hu hpω h3
    have h5 : u = x := by rcases h.cases (h4 σ h.mem hp) with h | h | h; exacts [absurd h hu1, absurd h hu2, h]
    subst h5
    have hf : σ.vertices ⊆ ω.vertices := by
      intro y hy
      rcases h.cases hy with rfl | rfl | rfl
      · exact hv ω hω hpω
      · exact hw ω hω hpω
      · exact hu
    rw [bary_face hf hp h.hv, bary_face hf hp h.hw, bary_face hf hp h.hx]; exact ⟨h1, h2⟩

lemma dm_OE (h : Tri K σ v w x) (hc : Sy σ v w x c α γ) (h' : Tri K σ' v w x') (hc' : Sy σ' v w x' c' α' γ')
    (ha : γ ≤ α) (ha' : γ' ≤ α') {z : E2} (hz : |z 0| + |z 1| < 1) : mkp K (dm v w c c' z) ∈ OE K v w := by
  have hz' := hz
  rcases dm_mem h hc h' hc' (le_of_lt hz) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv := mkp_val (carrier_sub h.mem h2)
    rw [abs_of_nonneg h1] at hz'
    have h3 := abs_lt.1 (show |z 0| < 1 - z 1 by linarith)
    have hco := tri_co h hc (z 0) (z 1)
    rw [← dm_pos (c' := c') h1] at hco
    refine OE_of h (by rw [hv]; exact h2) ?_ ?_
    · rw [hv, hco.1, hco.2.2]; nlinarith
    · rw [hv, hco.2.1, hco.2.2]; nlinarith
  · have hv := mkp_val (carrier_sub h'.mem h2)
    rw [abs_of_nonpos h1] at hz'
    have h3 := abs_lt.1 (show |z 0| < 1 - (-z 1) by linarith)
    have hco := tri_co h' hc' (z 0) (-z 1)
    rw [← dm_neg (c := c) h1] at hco
    refine OE_of h' (by rw [hv]; exact h2) ?_ ?_
    · rw [hv, hco.1, hco.2.2]; nlinarith
    · rw [hv, hco.2.1, hco.2.2]; nlinarith

/-- the vertex as symmetric point -/
lemma Tri.apex (h : Tri K σ v w x) : Sy σ v w x x 0 1 :=
  ⟨by rw [BT.bary_vertex σ v h.hx, if_neg h.xv], by rw [BT.bary_vertex σ w h.hx, if_neg h.xw],
    by rw [BT.bary_vertex σ x h.hx, if_pos rfl], BT.vmem h.hx, one_pos⟩

lemma Tri.cen (h : Tri K σ v w x) : ∃ c, Sy σ v w x c (1/3) (1/3) := by
  have hs : (1/3 : ℝ) + 1/3 + 1/3 = 1 := by norm_num
  refine ⟨(1/3:ℝ) • v + (1/3:ℝ) • w + (1/3:ℝ) • x, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [aff3 _ _ _ _ hs, BT.bary_vertex σ v h.hv, BT.bary_vertex σ v h.hw, BT.bary_vertex σ v h.hx, if_pos rfl, if_neg h.vw.symm, if_neg h.xv]; simp
  · rw [aff3 _ _ _ _ hs, BT.bary_vertex σ w h.hv, BT.bary_vertex σ w h.hw, BT.bary_vertex σ w h.hx, if_pos rfl, if_neg h.vw, if_neg h.xw]; simp
  · rw [aff3 _ _ _ _ hs, BT.bary_vertex σ x h.hv, BT.bary_vertex σ x h.hw, BT.bary_vertex σ x h.hx, if_pos rfl, if_neg h.xv.symm, if_neg h.xw.symm]; simp
  · have hcv : Convex ℝ σ.carrier := convex_convexHull ℝ _
    have h1 := hcv.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![1/3, 1/3, 1/3]) (z := ![v, w, x])
      (by intro i _; fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
      (by intro i _; fin_cases i; exacts [BT.vmem h.hv, BT.vmem h.hw, BT.vmem h.hx])
    simpa [Fin.sum_univ_three] using h1

lemma tri_of (hσ : σ ∈ K.simplices) (hd : σ.dim = 2) : ∃ v w x, Tri K σ v w x := by
  have hc : σ.vertices.card = 3 := by have := σ.nonempty.card_pos; rw [Simplex.dim] at hd; omega
  obtain ⟨v, w, x, h1, h2, h3, h4⟩ := Finset.card_eq_three.1 hc
  exact ⟨v, w, x, hσ, h4, h1, h2.symm, h3.symm⟩

lemma tri_of' (hσ : σ ∈ K.simplices) (hd : σ.dim = 2) (hvw : v ≠ w) (hv : v ∈ σ.vertices) (hw : w ∈ σ.vertices) : ∃ x, Tri K σ v w x := by
  classical
  have hc : σ.vertices.card = 3 := by have := σ.nonempty.card_pos; rw [Simplex.dim] at hd; omega
  have h1 : ((σ.vertices.erase v).erase w).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hvw.symm, hw⟩), Finset.card_erase_of_mem hv, hc]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
  have hx' : x ∈ (σ.vertices.erase v).erase w := by rw [hx]; simp
  simp only [Finset.mem_erase] at hx'
  refine ⟨x, hσ, ?_, hvw, hx'.2.1, hx'.1⟩
  rw [← Finset.insert_erase hv, ← Finset.insert_erase (Finset.mem_erase.2 ⟨hvw.symm, hw⟩), hx]

lemma DF_half : DH ⊆ DF := fun _ h => h.1
lemma DH_ne : (interior DH).Nonempty := ⟨pt 0 (1/2), DH_int' (by simp only [pt0, pt1]; norm_num [abs_of_pos]) (by simp only [pt1]; norm_num)⟩
lemma DF_ne : (interior DF).Nonempty := ⟨pt 0 (1/2), DF_int' (by simp only [pt0, pt1]; norm_num [abs_of_pos])⟩

/-- closed triangles are faces -/
lemma tri_face (hK : IsTriangulatedManifold 2 K) (hσ : σ ∈ K.simplices) (hd : σ.dim = 2) :
    ∃ θ : Q2 → K.polyhedron, IsFace θ ∧ Dk θ = {p | p.1 ∈ σ.carrier} ∧
      Bl θ = {p | p.1 ∈ σ.carrier ∧ ∀ u ∈ σ.vertices, 0 < BT.bary σ u p.1} := by
  obtain ⟨v, w, x, h⟩ := tri_of hσ hd
  have ha := h.apex
  obtain ⟨θ, h1, h2, h3, -⟩ := dm_face hK h ha h ha le_rfl le_rfl DF_half DH_compact DH_convex DH_ne (Or.inl fun z hz => hz.2)
  have hv : ∀ z ∈ DH, dm v w x x z = tri v w x (z 0) (z 1) ∧ tri v w x (z 0) (z 1) ∈ σ.carrier := by
    intro z hz
    have hz' : |z 0| + |z 1| ≤ 1 := hz.1
    rw [abs_of_nonneg hz.2] at hz'
    exact ⟨dm_pos hz.2, tri_mem h ha hz' hz.2⟩
  have hval : ∀ z ∈ DH, (mkp K (dm v w x x z)).1 = tri v w x (z 0) (z 1) := by
    intro z hz; obtain ⟨a, b⟩ := hv z hz
    rw [a, mkp_val (carrier_sub hσ b)]
  have hsur : ∀ p : K.polyhedron, p.1 ∈ σ.carrier → ∃ z, z 0 = BT.bary σ w p.1 - BT.bary σ v p.1 ∧ z 1 = BT.bary σ x p.1 ∧ z ∈ DH ∧ mkp K (dm v w x x z) = p := by
    intro p hp
    obtain ⟨a1, a2, a3, a4, -⟩ := h.repr hp
    have hD : pt (BT.bary σ w p.1 - BT.bary σ v p.1) (BT.bary σ x p.1) ∈ DH := by
      refine ⟨?_, a3⟩
      show |BT.bary σ w p.1 - BT.bary σ v p.1| + |BT.bary σ x p.1| ≤ 1
      rw [abs_of_nonneg a3]
      have : |BT.bary σ w p.1 - BT.bary σ v p.1| ≤ BT.bary σ w p.1 + BT.bary σ v p.1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    refine ⟨_, rfl, rfl, hD, Subtype.ext ?_⟩
    rw [hval _ hD]
    have hD1 : |BT.bary σ w p.1 - BT.bary σ v p.1| + |BT.bary σ x p.1| ≤ 1 := hD.1
    rw [abs_of_nonneg a3] at hD1
    refine tri_surj h ha hp ?_ ?_ ?_ hD1 a3
    · show _ = (1 - BT.bary σ x p.1 - (BT.bary σ w p.1 - BT.bary σ v p.1))/2 + 0 * _; linarith
    · show _ = (1 - BT.bary σ x p.1 + (BT.bary σ w p.1 - BT.bary σ v p.1))/2 + 0 * _; linarith
    · show _ = 1 * _; rw [one_mul]; rfl
  refine ⟨θ, h1, ?_, ?_⟩
  · rw [h2]; ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      show (mkp K (dm v w x x z)).1 ∈ σ.carrier
      rw [hval z hz]; exact (hv z hz).2
    · intro hp
      obtain ⟨z, -, -, hz, he⟩ := hsur p hp; exact ⟨z, hz, he⟩
  · rw [h3]; ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := interior_subset hz
      obtain ⟨i1, i2⟩ := DH_int hz
      show (mkp K (dm v w x x z)).1 ∈ σ.carrier ∧ ∀ u ∈ σ.vertices, 0 < BT.bary σ u (mkp K (dm v w x x z)).1
      rw [hval z hz']
      refine ⟨(hv z hz').2, fun u hu => ?_⟩
      obtain ⟨c1, c2, c3⟩ := tri_co h ha (z 0) (z 1)
      rw [abs_of_pos i2] at i1
      have := abs_lt.1 (show |z 0| < 1 - z 1 by linarith)
      rcases h.cases hu with rfl | rfl | rfl
      · rw [c1]; linarith
      · rw [c2]; linarith
      · rw [c3]; linarith
    · rintro ⟨hp, hpos⟩
      obtain ⟨z, e0, e1, hz, he⟩ := hsur p hp
      refine ⟨z, DH_int' ?_ (e1 ▸ hpos x h.hx), he⟩
      have p1 := hpos v h.hv
      have p2 := hpos w h.hw
      have p3 := hpos x h.hx
      have p4 := (h.repr hp).2.2.2.1
      rw [e0, e1, abs_of_pos p3]
      have : |BT.bary σ w p.1 - BT.bary σ v p.1| < BT.bary σ w p.1 + BT.bary σ v p.1 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith

/-- outside the interior one is in the 1-skeleton -/
lemma skel_of (hK : IsTriangulatedManifold 2 K) {p : K.polyhedron} (hp : p ∉ Intr K.polyhedron) :
    ∃ τ ∈ K.simplices, τ.dim ≤ 1 ∧ p.1 ∈ τ.carrier := by
  classical
  obtain ⟨σ, hσ, hpσ⟩ := mem_iUnion₂.1 p.2
  by_cases hd : σ.dim ≤ 1
  · exact ⟨σ, hσ, hd, hpσ⟩
  have hd2 : σ.dim = 2 := by have := triangulated_manifold2_dim_le_two K hK σ hσ; omega
  obtain ⟨θ, h1, -, h3⟩ := tri_face hK hσ hd2
  have : ∃ u ∈ σ.vertices, BT.bary σ u p.1 ≤ 0 := by
    by_contra h; push Not at h
    exact hp ⟨θ, h1, h3 ▸ ⟨hpσ, h⟩⟩
  obtain ⟨u, hu, hu0⟩ := this
  have hs : σ.vertices.erase u ⊆ σ.vertices := Finset.erase_subset _ _
  have h4 : p.1 ∈ convexHull ℝ ((σ.vertices.erase u : Finset (En n)) : Set (En n)) := by
    rw [BT.face_mem σ hs hpσ]
    intro y hy hn
    have : y = u := by simpa [hy] using hn
    rw [this]; exact le_antisymm hu0 ((BT.repr σ hpσ).1 u hu)
  have hc : σ.vertices.card = 3 := by have := σ.nonempty.card_pos; rw [Simplex.dim] at hd2; omega
  have hc' : (σ.vertices.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hc]
  exact ⟨BT.sub σ _ hs (Finset.card_pos.1 (by omega)), K.face_closed hσ hs, by simp [BT.sub, Simplex.dim, hc'], h4⟩

end Rado

end PartD2

section PartD3
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {m : ℕ} {K : EuclideanComplex m} [Nonempty K.polyhedron]

/-- reparametrizing an arc piecewise linearly on `[s,u]` -/
def Rep (c : ℝ → K.polyhedron) (s u : ℝ) : Prop := ∃ b : ℝ → K.polyhedron, ContinuousOn b (Icc s u) ∧ InjOn b (Icc s u) ∧
  b '' Icc s u = c '' Icc s u ∧ b s = c s ∧ b u = c u ∧ PAon (fun t => (b t).1) s u

lemma Rep.step {c : ℝ → K.polyhedron} (hi : InjOn c (Icc 0 1)) {s t u : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ 1)
    (ha : Rep c s t) (hb : Rep c t u) : Rep c s u := by
  classical
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := hb
  set f : ℝ → K.polyhedron := fun r => if r ≤ t then a r else b r with hf
  have fa : ∀ r ∈ Icc s t, f r = a r := fun r hr => if_pos hr.2
  have fb : ∀ r ∈ Icc t u, f r = b r := by
    intro r hr
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, fa t ⟨h1, le_rfl⟩, a5, b4]
    · exact if_neg (not_le.2 h)
  have hu : Icc s u = Icc s t ∪ Icc t u := (Icc_union_Icc_eq_Icc h1 h2).symm
  have ia : f '' Icc s t = c '' Icc s t := by rw [← a3]; exact image_congr fa
  have ib : f '' Icc t u = c '' Icc t u := by rw [← b3]; exact image_congr fb
  have cross : ∀ x ∈ Icc s t, ∀ y ∈ Icc t u, f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨x', hx', hxe⟩ := ia ▸ mem_image_of_mem f hx
    obtain ⟨y', hy', hye⟩ := ib ▸ mem_image_of_mem f hy
    have h4 : x' = y' := hi ⟨h0.trans hx'.1, hx'.2.trans (h2.trans h3)⟩ ⟨(h0.trans h1).trans hy'.1, hy'.2.trans h3⟩ (by rw [hxe, hye, hxy])
    have h5 : x' = t := le_antisymm hx'.2 (h4 ▸ hy'.1)
    have h6 : f x = c t := by rw [← hxe, h5]
    have h7 : x = t := a2 hx ⟨h1, le_rfl⟩ (by rw [← fa x hx, h6, a5])
    have h8 : y = t := b2 hy ⟨le_rfl, h2⟩ (by rw [← fb y hy, ← hxy, h6, b4])
    rw [h7, h8]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; exact (a1.congr fa).union_of_isClosed (b1.congr fb) isClosed_Icc isClosed_Icc
  · rw [hu]
    rintro x (hx | hx) y (hy | hy) hxy
    · exact a2 hx hy (by rw [← fa x hx, ← fa y hy, hxy])
    · exact cross x hx y hy hxy
    · exact (cross y hy x hx hxy.symm).symm
    · exact b2 hx hy (by rw [← fb x hx, ← fb y hy, hxy])
  · rw [hu, image_union, image_union, ia, ib]
  · rw [fa s ⟨le_rfl, h1⟩, a4]
  · rw [fb u ⟨h2, le_rfl⟩, b5]
  · exact (a6.congr fun r hr => by rw [fa r hr]).concat (b6.congr fun r hr => by rw [fb r hr])

lemma edge_params {f : Simplex m} (hd : f.dim = 1) : ∃ a b, a ≠ b ∧ f.vertices = {a, b} := by
  have hc : f.vertices.card = 2 := by have := f.nonempty.card_pos; rw [Simplex.dim] at hd; omega
  exact Finset.card_eq_two.1 hc

/-- the base case : the arc stays in one edge -/
lemma Rep.base {c : ℝ → K.polyhedron} {s u : ℝ} (hsu : s ≤ u) (hc : ContinuousOn c (Icc s u)) (hi : InjOn c (Icc s u))
    (h1 : ∀ t ∈ Ioo s u, ∃ τ ∈ K.simplices, τ.dim ≤ 1 ∧ (c t).1 ∈ τ.carrier) (h2 : ∀ t ∈ Ioo s u, (c t).1 ∉ K.vertices) : Rep c s u := by
  classical
  rcases hsu.eq_or_lt with rfl | hlt
  · refine ⟨c, hc, hi, rfl, rfl, rfl, PAon.affine (AffineMap.const ℝ ℝ (c s).1) fun t ht => ?_⟩
    have : t = s := le_antisymm ht.2 ht.1
    simp [this]
  have hE : ∀ t ∈ Ioo s u, ∃ τ ∈ K.simplices, (∃ a b, a ≠ b ∧ τ.vertices = {a, b}) ∧ (c t).1 ∈ τ.carrier := by
    intro t ht
    obtain ⟨τ, hτ, hd, hct⟩ := h1 t ht
    refine ⟨τ, hτ, ?_, hct⟩
    by_cases h0 : τ.dim = 1
    · exact edge_params h0
    · exfalso
      have hc1 : τ.vertices.card = 1 := by have := τ.nonempty.card_pos; rw [Simplex.dim] at hd h0; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc1
      rw [single_carrier ha, mem_singleton_iff] at hct
      exact h2 t ht (hct ▸ vtx_of hτ (by rw [ha]; simp))
  -- points in the inner part of an edge
  have hO : ∀ t ∈ Ioo s u, ∀ τ ∈ K.simplices, ∀ a b, a ≠ b → τ.vertices = {a, b} → (c t).1 ∈ τ.carrier → c t ∈ Ost K a ∧ c t ∈ Ost K b := by
    intro t ht τ hτ a b hab hv hct
    have hr : ∀ y ∈ τ.vertices, BT.bary τ y (c t).1 ≠ 0 := by
      intro y hy h0
      apply h2 t ht
      obtain ⟨-, r1, r2⟩ := BT.repr τ hct
      rw [hv, Finset.sum_pair hab] at r1 r2
      rw [hv, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · rw [h0, zero_add] at r1; rw [h0, r1, zero_smul, zero_add, one_smul] at r2
        exact r2 ▸ vtx_of hτ (by rw [hv]; simp)
      · rw [h0, add_zero] at r1; rw [h0, r1, zero_smul, add_zero, one_smul] at r2
        exact r2 ▸ vtx_of hτ (by rw [hv]; simp)
    have ha : a ∈ τ.vertices := by rw [hv]; simp
    have hb : b ∈ τ.vertices := by rw [hv]; simp
    exact ⟨Ost_of_pos hτ ha hct (lt_of_le_of_ne ((BT.repr τ hct).1 a ha) (hr a ha).symm),
      Ost_of_pos hτ hb hct (lt_of_le_of_ne ((BT.repr τ hct).1 b hb) (hr b hb).symm)⟩
  obtain ⟨t₀, ht₀⟩ : (Ioo s u).Nonempty := nonempty_Ioo.2 hlt
  obtain ⟨τ, hτ, ⟨a, b, hab, hv⟩, hct₀⟩ := hE t₀ ht₀
  have hcI : ContinuousOn c (Ioo s u) := hc.mono Ioo_subset_Icc_self
  -- all in the same edge
  have hall : ∀ t ∈ Ioo s u, (c t).1 ∈ τ.carrier := by
    set A := {t | t ∈ Ioo s u ∧ (c t).1 ∈ τ.carrier} with hA
    have hAo : A = Ioo s u ∩ c ⁻¹' (Ost K a ∩ Ost K b) := by
      ext t; constructor
      · rintro ⟨ht, h⟩; exact ⟨ht, hO t ht τ hτ a b hab hv h⟩
      · rintro ⟨ht, h3, h4⟩
        obtain ⟨τ', hτ', ⟨a', b', hab', hv'⟩, hct⟩ := hE t ht
        have i1 := h3 τ' hτ' hct
        have i2 := h4 τ' hτ' hct
        have : τ.vertices = τ'.vertices := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hv, hv', Finset.card_pair hab, Finset.card_pair hab'])
          rw [hv]; exact Finset.insert_subset_iff.2 ⟨i1, Finset.singleton_subset_iff.2 i2⟩
        exact ⟨ht, BT.sx_ext this ▸ hct⟩
    have o1 : IsOpen A := by
      rw [hAo]; exact hcI.isOpen_inter_preimage isOpen_Ioo ((Ost_open K a).inter (Ost_open K b))
    have o2 : IsOpen (Ioo s u \ A) := by
      have : Ioo s u \ A = Ioo s u ∩ c ⁻¹' {p | p.1 ∈ τ.carrier}ᶜ := by
        ext t; exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.2⟩⟩
      rw [this]
      exact hcI.isOpen_inter_preimage isOpen_Ioo ((carrier_compact τ).isClosed.preimage continuous_subtype_val).isOpen_compl
    have := isPreconnected_Ioo.subset_left_of_subset_union o1 o2 disjoint_sdiff_right
      (fun t ht => by by_cases h' : t ∈ A; exacts [Or.inl h', Or.inr ⟨ht, h'⟩]) ⟨t₀, ht₀, ht₀, hct₀⟩
    exact fun t ht => (this ht).2
  have hall' : ∀ t ∈ Icc s u, (c t).1 ∈ τ.carrier := by
    have hcl : IsClosed {p : K.polyhedron | p.1 ∈ τ.carrier} := (carrier_compact τ).isClosed.preimage continuous_subtype_val
    have h3 : MapsTo c (closure (Ioo s u)) (closure {p : K.polyhedron | p.1 ∈ τ.carrier}) := by
      refine MapsTo.closure_of_continuousOn (fun t ht => hall t ht) ?_
      rw [closure_Ioo hlt.ne]; exact hc
    rw [closure_Ioo hlt.ne, hcl.closure_eq] at h3
    exact h3
  -- the coordinate along the edge
  have ha : a ∈ τ.vertices := by rw [hv]; simp
  have hb : b ∈ τ.vertices := by rw [hv]; simp
  set π : ℝ → ℝ := fun t => BT.bary τ b (c t).1 with hπ
  have hπc : ContinuousOn π (Icc s u) :=
    (AffineMap.continuous_of_finiteDimensional (BT.bary τ b)).comp_continuousOn (continuous_subtype_val.comp_continuousOn hc)
  have hrep : ∀ t ∈ Icc s u, (c t).1 = sg a b (π t) := by
    intro t ht
    obtain ⟨-, r1, r2⟩ := BT.repr τ (hall' t ht)
    rw [hv, Finset.sum_pair hab] at r1 r2
    have r3 : BT.bary τ a (c t).1 = 1 - π t := by simp only [hπ]; linarith
    have r4 : BT.bary τ b (c t).1 = π t := rfl
    rw [r3, r4] at r2
    rw [← r2]; unfold sg; module
  have hπi : InjOn π (Icc s u) := by
    intro x hx y hy hxy
    exact hi hx hy (Subtype.ext (by rw [hrep x hx, hrep y hy, hxy]))
  have hsm : s ∈ Icc s u := ⟨le_rfl, hsu⟩
  have hum : u ∈ Icc s u := ⟨hsu, le_rfl⟩
  have himg : π '' Icc s u = uIcc (π s) (π u) := by
    refine subset_antisymm ?_ (by have := intermediate_value_uIcc (a := s) (b := u) (f := π) (by rwa [uIcc_of_le hsu]); rwa [uIcc_of_le hsu] at this)
    rintro _ ⟨t, ht, rfl⟩
    rcases hπc.strictMonoOn_of_injOn_Icc' hsu hπi with hm | hm
    · exact mem_uIcc_of_le (hm.monotoneOn hsm ht ht.1) (hm.monotoneOn ht hum ht.2)
    · exact mem_uIcc_of_ge (hm.antitoneOn ht hum ht.2) (hm.antitoneOn hsm ht ht.1)
  -- the linear reparametrization
  set ℓ : ℝ → ℝ := fun t => π s + (t - s) / (u - s) * (π u - π s) with hℓ
  have hus : 0 < u - s := by linarith
  have hne : π u - π s ≠ 0 := by
    intro h; have := hπi hum hsm (by linarith); linarith
  have hℓs : ℓ s = π s := by simp [hℓ]
  have hℓu : ℓ u = π u := by simp [hℓ, div_self hus.ne']
  have hℓc : Continuous ℓ := by simp only [hℓ]; fun_prop
  have hℓi : Function.Injective ℓ := by
    intro x y hxy
    have h3 : (x - s) / (u - s) = (y - s) / (u - s) := mul_right_cancel₀ hne (add_left_cancel hxy)
    have := (div_left_inj' hus.ne').1 h3; linarith
  have hℓm : ℓ '' Icc s u = uIcc (π s) (π u) := by
    refine subset_antisymm ?_ (by have := intermediate_value_uIcc (a := s) (b := u) (f := ℓ) hℓc.continuousOn; rwa [uIcc_of_le hsu, hℓs, hℓu] at this)
    rintro _ ⟨t, ht, rfl⟩
    have k0 : 0 ≤ (t - s) / (u - s) := div_nonneg (by linarith [ht.1]) hus.le
    have k1 : (t - s) / (u - s) ≤ 1 := div_le_one_of_le₀ (by linarith [ht.2]) hus.le
    rcases le_total (π s) (π u) with h | h
    · exact mem_uIcc_of_le (by simp only [hℓ]; nlinarith) (by simp only [hℓ]; nlinarith)
    · exact mem_uIcc_of_ge (by simp only [hℓ]; nlinarith) (by simp only [hℓ]; nlinarith)
  have hsub : ∀ t ∈ Icc s u, ∃ t' ∈ Icc s u, sg a b (ℓ t) = (c t').1 := by
    intro t ht
    have : ℓ t ∈ π '' Icc s u := by rw [himg, ← hℓm]; exact mem_image_of_mem _ ht
    obtain ⟨t', ht', he⟩ := this
    exact ⟨t', ht', by rw [hrep t' ht', he]⟩
  have hpol : ∀ t ∈ Icc s u, sg a b (ℓ t) ∈ K.polyhedron := fun t ht => by
    obtain ⟨t', -, he⟩ := hsub t ht; rw [he]; exact (c t').2
  refine ⟨fun t => mkp K (sg a b (ℓ t)), mkp_cont.comp ((sg_cont a b).comp hℓc).continuousOn hpol, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have := congrArg Subtype.val hxy
    simp only [mkp_val (hpol x hx), mkp_val (hpol y hy)] at this
    exact hℓi (sg_inj hab this)
  · ext p; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨t', ht', he⟩ := hsub t ht
      exact ⟨t', ht', by simp only [he, mkp_eq]⟩
    · rintro ⟨t, ht, rfl⟩
      have : π t ∈ ℓ '' Icc s u := by rw [hℓm, ← himg]; exact mem_image_of_mem _ ht
      obtain ⟨t', ht', he⟩ := this
      exact ⟨t', ht', by simp only [he, ← hrep t ht, mkp_eq]⟩
  · simp only [hℓs, ← hrep s hsm, mkp_eq]
  · simp only [hℓu, ← hrep u hum, mkp_eq]
  · refine PAon.affine ((AffineMap.lineMap a b : ℝ →ᵃ[ℝ] En m).comp (AffineMap.lineMap (π s - s / (u - s) * (π u - π s)) (π s - s / (u - s) * (π u - π s) + (π u - π s) / (u - s)))) fun t ht => ?_
    simp only [mkp_val (hpol t ht)]
    have h3 : (AffineMap.lineMap (π s - s / (u - s) * (π u - π s)) (π s - s / (u - s) * (π u - π s) + (π u - π s) / (u - s)) t : ℝ) = ℓ t := by
      simp only [AffineMap.lineMap_apply, hℓ, vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
    show _ = (AffineMap.lineMap a b : ℝ →ᵃ[ℝ] En m) (AffineMap.lineMap _ _ t)
    rw [h3]; simp [sg, AffineMap.lineMap_apply, add_comm]

lemma bd_arc {c : ℝ → K.polyhedron} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1))
    (h1 : ∀ t ∈ Ioo (0:ℝ) 1, ∃ τ ∈ K.simplices, τ.dim ≤ 1 ∧ (c t).1 ∈ τ.carrier) : Rep c 0 1 := by
  classical
  have hcc : IsCompact (c '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  -- finitely many vertices are met
  have hVf : {v | v ∈ K.vertices ∧ v ∈ Subtype.val '' (c '' Icc 0 1)}.Finite := by
    refine ((lf_compact K (hcc.image continuous_subtype_val)).biUnion fun σ _ => σ.vertices.finite_toSet).subset ?_
    rintro v ⟨h1, h2⟩
    obtain ⟨σ, hσ, hv⟩ := mem_iUnion₂.1 h1
    exact mem_iUnion₂.2 ⟨σ, ⟨hσ, v, BT.vmem hv, h2⟩, hv⟩
  have hTf : {t | t ∈ Icc (0:ℝ) 1 ∧ (c t).1 ∈ K.vertices}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => (c t).1) (hVf.subset ?_) ?_
    · rintro _ ⟨t, ⟨ht, hv⟩, rfl⟩; exact ⟨hv, _, ⟨t, ht, rfl⟩, rfl⟩
    · intro x hx y hy hxy; exact hi hx.1 hy.1 (Subtype.ext hxy)
  refine PA_ind (Rep c) hTf.toFinset (a := 0) (b := 1) ?_ (fun s t u a1 a2 a3 a4 => Rep.step hi a1 a2 a3 a4) 0 1 le_rfl zero_le_one le_rfl
  intro s u a1 a2 a3 a4
  have hs : Icc s u ⊆ Icc 0 1 := Icc_subset_Icc a1 a3
  refine Rep.base a2 (hc.mono hs) (hi.mono hs) (fun t ht => h1 t ⟨a1.trans_lt ht.1, ht.2.trans_le a3⟩) fun t ht hv => ?_
  exact a4 t ((Finite.mem_toFinset _).2 ⟨hs (Ioo_subset_Icc_self ht), hv⟩) ht

end Rado

end PartD3

section PartH11
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

variable {n m : ℕ} {K : EuclideanComplex n}

lemma exists_star (K : EuclideanComplex n) (x : K.polyhedron) : ∃ w ∈ K.vertices, x ∈ Ost K w := by
  classical
  obtain ⟨σ, hσ, hx⟩ := mem_iUnion₂.1 x.2
  obtain ⟨r0, r1, -⟩ := BT.repr σ hx
  have : ∃ v ∈ σ.vertices, 0 < BT.bary σ v x.1 := by
    by_contra h; push Not at h
    have := Finset.sum_nonpos h; rw [r1] at this; linarith
  obtain ⟨v, hv, hp⟩ := this
  exact ⟨v, vtx_of hσ hv, Ost_of_pos hσ hv hx hp⟩

theorem stage0 {K₂ : EuclideanComplex m} [Nonempty K.polyhedron] [Nonempty K₂.polyhedron]
    (hK₁ : IsTriangulatedManifold 2 K) (hK₂ : IsTriangulatedManifold 2 K₂) (g : K.polyhedron ≃ₜ K₂.polyhedron) :
    ∃ g₀ : K.polyhedron ≃ₜ K₂.polyhedron,
      (∀ x : K.polyhedron, ∃ x' : K.polyhedron, g₀ x = g x' ∧ ∀ σ ∈ K.simplices, x.1 ∈ σ.carrier →
        ∃ σ' ∈ K.simplices, (σ.carrier ∩ σ'.carrier).Nonempty ∧ x'.1 ∈ σ'.carrier) ∧
      ∀ v w, IntE K v w → ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, (g₀ (eg K v w t)).1 = A t := by
  classical
  have hvp : ∀ v ∈ K.vertices, v ∈ K.polyhedron := by
    intro v hv; obtain ⟨σ, hσ, h⟩ := mem_iUnion₂.1 hv; exact carrier_sub hσ (BT.vmem h)
  have h1 : ∀ v : K.vertices, ∃ (θ : Q2 → K.polyhedron) (Ψ : K.polyhedron → K₂.polyhedron), IsFace θ ∧ Dk θ ⊆ Wv K v ∧
      FMap θ (g ∘ θ) Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧
      ∀ w, IntE K v w → ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, eg K v w t ∈ Dk θ ∧ (Ψ (eg K v w t)).1 = A t := by
    rintro ⟨v, hv⟩
    obtain ⟨u, hu, hgu⟩ := exists_star K₂ (g ⟨v, hvp v hv⟩)
    obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K₂ hK₂ hu
    obtain ⟨θ, Ψ, a1, a2, a3, a4, -, a6⟩ := stage0_local hK₁ hK₂ g hv (vh := ⟨v, hvp v hv⟩) rfl hP hgu (Wv_nhds hv rfl)
    refine ⟨θ, Ψ, a1, fun x hx => (a2 hx).1, a3, a4, fun w hw => ?_⟩
    obtain ⟨s, hs, d, hd⟩ := a6 w hw
    have hpa : PAon (fun t => (ψ (φ (g ⟨v, hvp v hv⟩) + t • d)).1) 0 s := by
      refine PA_ψ hP hs.1.le (PAon.affine (AffineMap.lineMap (φ (g ⟨v, hvp v hv⟩)) (φ (g ⟨v, hvp v hv⟩) + d)) fun t _ => ?_)
        fun t ht => (hd t ht).2.1
      simp [AffineMap.lineMap_apply, add_comm]
    obtain ⟨s', hs', A, hA⟩ := hpa.germ hs.1
    refine ⟨s', ⟨hs'.1, hs'.2.trans hs.2.le⟩, A, fun t ht => ?_⟩
    have := hd t ⟨ht.1, ht.2.trans hs'.2⟩
    exact ⟨this.1, by rw [this.2.2, ← hA t ht]⟩
  choose θ Ψ hθ hW hΨ hS hg using h1
  have hlf : LocallyFinite fun v : K.vertices => Dk (θ v) := by
    refine lf_aux _ (fun σ => {v | v.1 ∈ σ.vertices}) (fun σ => ?_) ?_
    · exact (σ.vertices.finite_toSet).preimage Subtype.val_injective.injOn
    · intro v y hy
      obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 y.2
      exact ⟨σ, hσ, hyσ, (hW v hy).1 σ hσ hyσ⟩
  obtain ⟨g₀, G1, G2⟩ := glue_faces g θ hθ hlf (fun v w hne => (Wv_dis fun h => hne (Subtype.ext h)).mono
    ((Bl_sub _).trans (hW v)) (hW w)) Ψ hΨ hS
  refine ⟨g₀, ?_, ?_⟩
  · intro x
    by_cases h : ∃ v, x ∈ Bl (θ v)
    · obtain ⟨v, hx⟩ := h
      have hx' := Bl_sub _ hx
      have h2 : g₀ x ∈ g '' Dk (θ v) := by
        rw [G1 v x hx', ← Dk_comp, ← (hΨ v).d]; exact mem_image_of_mem _ hx'
      obtain ⟨x', hx'2, he⟩ := h2
      refine ⟨x', he.symm, fun σ hσ hxσ => ?_⟩
      obtain ⟨σ', hσ', hxσ'⟩ := mem_iUnion₂.1 x'.2
      exact ⟨σ', hσ', ⟨v, BT.vmem ((hW v hx').1 σ hσ hxσ), BT.vmem ((hW v hx'2).1 σ' hσ' hxσ')⟩, hxσ'⟩
    · push Not at h
      exact ⟨x, G2 x h, fun σ hσ hxσ => ⟨σ, hσ, ⟨x.1, hxσ, hxσ⟩, hxσ⟩⟩
  · intro v w hvw
    have hv : v ∈ K.vertices := by
      obtain ⟨-, e, he, hev⟩ := hvw.1; exact vtx_of he (by rw [hev]; simp)
    obtain ⟨s, hs, A, hA⟩ := hg ⟨v, hv⟩ w hvw
    exact ⟨s, hs, A, fun t ht => by rw [G1 ⟨v, hv⟩ _ (hA t ht).1]; exact (hA t ht).2⟩

end Rado

end PartH11

section PartP2
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

lemma attach {U : Set E2} {γ : ℝ → E2} (γc : ContinuousOn γ (Icc 0 1)) (γi : InjOn γ (Icc 0 1)) (γp : PAon γ 0 1)
    (γU : ∀ t ∈ Ioc (0:ℝ) 1, γ t ∈ U) {Q d : E2} (hS : ∀ r ∈ Ioc (0:ℝ) 1, Q + r • d ∈ U) (hQ : Q ∉ U)
    (h1 : γ 1 = Q + d) (h0 : ∀ r ∈ Icc (0:ℝ) 1, γ 0 ≠ Q + r • d) :
    ∃ δ : ℝ → E2, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ PAon δ 0 1 ∧ δ 0 = γ 0 ∧ δ 1 = Q ∧
      ∀ t ∈ Ioo (0:ℝ) 1, δ t ∈ U := by
  have hd : d ≠ 0 := by
    rintro rfl; apply hQ; simpa using hS 1 (by simp)
  set S : ℝ → E2 := fun r => Q + r • d with hSd
  have Sc : Continuous S := by fun_prop
  have Si : ∀ r r', S r = S r' → r = r' := by
    intro r r' h
    exact smul_left_injective ℝ hd (add_left_cancel h)
  have hcl : IsCompact (Icc (0:ℝ) 1 ∩ γ ⁻¹' (S '' Icc 0 1)) :=
    isCompact_Icc.of_isClosed_subset (γc.preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image Sc).isClosed) inter_subset_left
  obtain ⟨s, hs, hmin⟩ := hcl.exists_isLeast ⟨1, by simp, 1, by simp, by simp [hSd, h1]⟩
  obtain ⟨r, hr, hrs⟩ := hs.2
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1.1 ?_
    rintro rfl; exact h0 r hr hrs.symm
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 ?_
    rintro rfl
    have := γU s ⟨hs0, hs.1.2⟩
    rw [← hrs] at this; apply hQ; simpa [hSd] using this
  set g₁ : ℝ → E2 := fun t => γ (s * t) with hg₁
  set g₂ : ℝ → E2 := fun t => S (r * (1 - t)) with hg₂
  have he : g₁ 1 = g₂ 0 := by simp only [hg₁, hg₂, mul_one, sub_zero]; exact hrs.symm
  have m1 : ∀ t ∈ Icc (0:ℝ) 1, s * t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hs0.le ht.1, by nlinarith [ht.1, ht.2, hs.1.2]⟩
  refine ⟨conc g₁ g₂, conc_cont he (γc.comp (by fun_prop) m1) (Sc.comp (by fun_prop)).continuousOn,
    conc_injOn he ?_ ?_ ?_, PAon.conc ?_ ?_ he, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact mul_left_cancel₀ hs0.ne' (γi (m1 a ha) (m1 b hb) hab)
  · intro a ha b hb hab
    have := mul_left_cancel₀ hr0.ne' (Si _ _ hab); linarith
  · intro a ha b hb hab
    have h2 : s ≤ s * a := hmin ⟨m1 a ha, by
      show γ (s * a) ∈ S '' Icc 0 1
      have : γ (s * a) = S (r * (1 - b)) := hab
      rw [this]; exact ⟨_, ⟨mul_nonneg hr0.le (by linarith [hb.2]), by nlinarith [hb.1, hb.2, hr.2]⟩, rfl⟩⟩
    have h3 : a = 1 := by
      have : s * 1 ≤ s * a := by linarith
      exact le_antisymm ha.2 (le_of_mul_le_mul_left this hs0)
    subst h3
    have h4 : g₂ 0 = g₂ b := he ▸ hab
    have h5 := mul_left_cancel₀ hr0.ne' (Si _ _ h4)
    exact ⟨rfl, by linarith⟩
  · refine (γp.rescale (c := s) (d := 0) (a' := 0) (b' := 1) hs0 (by simp) (by simpa using hs.1.2)).congr ?_
    intro t _; simp [hg₁]
  · refine PAon.affine (AffineMap.lineMap (Q + r • d) Q) fun t _ => ?_
    simp only [hg₂, hSd, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  · rw [conc_0]; simp [hg₁]
  · rw [conc_1]; simp [hg₂, hSd]
  · intro t ht
    rcases le_total t (1/2) with h | h
    · rw [conc_l h]
      exact γU _ ⟨mul_pos hs0 (by linarith [ht.1]), by nlinarith [hs.1.2, ht.1]⟩
    · rw [conc_r he h]
      exact hS _ ⟨mul_pos hr0 (by linarith [ht.2]), by nlinarith [hr.2, ht.2]⟩

lemma path_U {U : Set E2} (hU : IsOpen U) (hUc : IsPreconnected U) {P Q d e : E2} (hPQ : P ≠ Q) (hP : P ∉ U) (hQ : Q ∉ U)
    (h1 : ∀ r ∈ Ioc (0:ℝ) 1, P + r • d ∈ U) (h2 : ∀ r ∈ Ioc (0:ℝ) 1, Q + r • e ∈ U) :
    ∃ β : ℝ → E2, ContinuousOn β (Icc 0 1) ∧ InjOn β (Icc 0 1) ∧ PAon β 0 1 ∧ β 0 = P ∧ β 1 = Q ∧
      ∀ t ∈ Ioo (0:ℝ) 1, β t ∈ U := by
  set S : Set E2 := (fun r : ℝ => P + r • d) '' Icc 0 1 with hS
  have hSc : IsClosed S := (isCompact_Icc.image (by fun_prop)).isClosed
  have hQS : Q ∉ S := by
    rintro ⟨r, hr, hrQ⟩
    rcases hr.1.eq_or_lt with h | h
    · apply hPQ; simpa [← h] using hrQ
    · exact hQ (hrQ ▸ h1 r ⟨h, hr.2⟩)
  obtain ⟨ρ, hρ, hρS⟩ : ∃ ρ ∈ Ioc (0:ℝ) 1, Q + ρ • e ∉ S := by
    have hc : ContinuousAt (fun r : ℝ => Q + r • e) 0 := by fun_prop
    have h3 : ∀ᶠ r : ℝ in 𝓝 0, Q + r • e ∈ Sᶜ := hc (hSc.isOpen_compl.mem_nhds (by simpa using hQS))
    have h4 : ∀ᶠ r : ℝ in 𝓝[>] 0, Q + r • e ∈ Sᶜ := h3.filter_mono nhdsWithin_le_nhds
    obtain ⟨r, hr, hr'⟩ := (h4.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨r, ⟨hr'.1, hr'.2.le⟩, hr⟩
  have hQ' : Q + ρ • e ∈ U := h2 ρ hρ
  have hP' : P + d ∈ U := by simpa using h1 1 (by simp)
  obtain ⟨β, b0, b1, bc, bi, bU, bT⟩ := polygonal_arc_in_open_connected_plane U hU hUc hQ' hP' (by
    intro h; apply hρS; rw [h]; exact ⟨1, by simp, by simp⟩)
  obtain ⟨δ, dc, di, dp, d0, d1, dU⟩ := attach (γ := β) bc bi bT (fun t ht => bU t (Ioc_subset_Icc_self ht)) h1 hP b1 (by
    intro r hr h; rw [b0] at h; exact hρS ⟨r, hr, h.symm⟩)
  have rI : ∀ t ∈ Icc (0:ℝ) 1, 1 - t ∈ Icc (0:ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨δ', a1, a2, a3, a4, a5, a6⟩ := attach (γ := fun t => δ (1 - t)) (U := U) (Q := Q) (d := ρ • e)
    (dc.comp (by fun_prop) rI) (fun a ha b hb hab => by have := di (rI a ha) (rI b hb) hab; linarith) dp.rev
    (by
      intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h]; norm_num; rw [d0, b0]; exact hQ'
      · exact dU _ ⟨by linarith, by linarith [ht.1]⟩)
    (fun r hr => by rw [smul_smul]; exact h2 _ ⟨mul_pos hr.1 hρ.1, by nlinarith [hr.1, hr.2, hρ.1, hρ.2]⟩) hQ
    (by norm_num; rw [d0, b0])
    (by
      intro r hr h
      norm_num at h; rw [d1] at h
      rcases hr.1.eq_or_lt with h' | h'
      · apply hPQ; simpa [← h'] using h
      · apply hP; rw [h, smul_smul]; exact h2 _ ⟨mul_pos h' hρ.1, by nlinarith [hr.1, hr.2, hρ.1, hρ.2]⟩)
  exact ⟨δ', a1, a2, a3, a4.trans (by norm_num [d1]), a5, a6⟩

variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m} [Nonempty K.polyhedron] [Nonempty K₂.polyhedron]

/-- straight initial pieces in the chart -/
lemma chart_germ {u : En m} {F : EuclideanComplex 2} {φ : K₂.polyhedron → E2} {ψ : E2 → K₂.polyhedron} (hP : PChart K₂ u F φ ψ)
    {c : ℝ → K₂.polyhedron} (hc : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Cst K₂ u) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) {A : ℝ →ᵃ[ℝ] En m}
    (hA : ∀ t ∈ Icc 0 s, (c t).1 = A t) {U : Set E2} (hU : ∀ t ∈ Ioo (0:ℝ) 1, φ (c t) ∈ U) :
    ∃ d : E2, ∀ r ∈ Ioc (0:ℝ) 1, φ (c 0) + r • d ∈ U := by
  have h1 : PAon (fun t => (c t).1) 0 s := PAon.affine A hA
  obtain ⟨s', hs', B, hB⟩ := (PA_φ hP hs.1.le h1 fun t ht => hc t ⟨ht.1, ht.2.trans hs.2⟩).germ hs.1
  refine ⟨B (s'/2) - B 0, fun r hr => ?_⟩
  have h2 : φ (c 0) = B 0 := hB 0 ⟨le_rfl, hs'.1.le⟩
  have h3 : φ (c 0) + r • (B (s'/2) - B 0) = B (r * (s'/2)) := by
    have := B.apply_lineMap 0 (s'/2) r
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at this
    simp only [vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul] at this
    rw [this, h2]; abel
  have h4 : 0 < r * (s'/2) := mul_pos hr.1 (by linarith [hs'.1])
  have h5 : r * (s'/2) < s' := by nlinarith [hr.2, hs'.1]
  rw [h3, ← hB _ ⟨h4.le, h5.le⟩]
  exact hU _ ⟨h4, by linarith [hs'.2, hs.2]⟩

lemma edge_local (hK₂ : IsTriangulatedManifold 2 K₂) (g : K.polyhedron ≃ₜ K₂.polyhedron) {v w : En n} (hE : IsE K v w)
    {u : En m} (hu : u ∈ K₂.vertices) {θ : Q2 → K.polyhedron} (hθ : IsFace θ) (hθu : ∀ x ∈ Dk θ, g x ∈ Ost K₂ u)
    (h0 : eg K v w 0 ∈ Sp θ) (h1 : eg K v w 1 ∈ Sp θ) (hB : eg K v w '' Ioo 0 1 ⊆ Bl θ)
    (g1 : ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, (g (eg K v w t)).1 = A t)
    (g2 : ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, (g (eg K w v t)).1 = A t) :
    ∃ Ψ, FMap θ (g ∘ θ) Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧ PAon (fun t => (Ψ (eg K v w t)).1) 0 1 := by
  obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K₂ hK₂ hu
  obtain ⟨hθ', hg⟩ := homeo_face g hθ
  have hD : Dk (g ∘ θ) ⊆ Ost K₂ u := by rw [Dk_comp]; rintro _ ⟨x, hx, rfl⟩; exact hθu x hx
  have hθ'' := iod_face hθ' (f := φ) (hP.φc.mono (hD.trans (Ost_Cst K₂ u))) (hP.φi.mono (hD.trans (Ost_Cst K₂ u)))
  set U := Bl (φ ∘ (g ∘ θ)) with hU
  have hUe : U = φ '' (g '' Bl θ) := by rw [hU, Bl_comp, Bl_comp]
  have hUo : IsOpen U := hθ''.op
  have hUc : IsPreconnected U := (convex_ball (0:Q2) 1).isPreconnected.image _ (hθ''.cont.mono ball_subset_closedBall)
  have hem : ∀ t ∈ Icc (0:ℝ) 1, eg K v w t ∈ Dk θ := by
    intro t ht
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact Bl_sub _ (hB ⟨t, ht', rfl⟩)
    · exact Sp_sub _ h0
    · rw [mem_singleton_iff] at ht'; subst ht'; exact Sp_sub _ h1
  have hC : ∀ t ∈ Icc (0:ℝ) 1, g (eg K v w t) ∈ Cst K₂ u := fun t ht => Ost_Cst K₂ u (hθu _ (hem t ht))
  have hin : ∀ t ∈ Ioo (0:ℝ) 1, φ (g (eg K v w t)) ∈ U := fun t ht => by
    rw [hUe]; exact mem_image_of_mem _ (mem_image_of_mem _ (hB ⟨t, ht, rfl⟩))
  have hout : ∀ x ∈ Sp θ, φ (g x) ∉ U := by
    intro x hx hxU
    refine Bl_Sp hθ'' hxU ?_
    rw [Sp_comp, Sp_comp]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  obtain ⟨s, hs, A, hA⟩ := g1
  obtain ⟨d, hd⟩ := chart_germ hP hC hs hA hin
  obtain ⟨s', hs', A', hA'⟩ := g2
  have hsy : ∀ t, eg K w v t = eg K v w (1 - t) := fun t => (eg_symm v w t).symm
  obtain ⟨d', hd'⟩ := chart_germ hP (c := fun t => g (eg K w v t)) (U := U) (fun t ht => by
      simp only [hsy]; exact hC _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) hs' hA' (fun t ht => by
      simp only [hsy]; exact hin _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hw0 : eg K w v 0 = eg K v w 1 := by rw [hsy]; norm_num
  rw [hw0] at hd'
  have hne : φ (g (eg K v w 0)) ≠ φ (g (eg K v w 1)) := by
    intro h
    have := hE.inj (by simp) (by simp) (g.injective (hP.φi (hC 0 (by simp)) (hC 1 (by simp)) h))
    norm_num at this
  obtain ⟨β, b1, b2, b3, b4, b5, b6⟩ := path_U hUo hUc hne (hout _ h0) (hout _ h1) hd hd'
  have hUF : U ⊆ F.polyhedron := by
    rw [hUe]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hP.φm _ (Ost_Cst K₂ u (hθu x (Bl_sub _ hx)))).1
  have hβF : ∀ t ∈ Icc (0:ℝ) 1, β t ∈ F.polyhedron := by
    intro t ht
    rcases (Icc01 ▸ ht : t ∈ Ioo (0:ℝ) 1 ∪ {0, 1}) with ht' | rfl | ht'
    · exact hUF (b6 t ht')
    · rw [b4]; exact (hP.φm _ (hC 0 (by simp))).1
    · rw [mem_singleton_iff] at ht'; subst ht'; rw [b5]; exact (hP.φm _ (hC 1 (by simp))).1
  obtain ⟨Ψ, k1, k2, k3⟩ := move_cross hθ hθ' hg (a := eg K v w) (b := fun t => ψ (β t)) hE.cont hE.inj hB ⟨h0, h1⟩
    (hP.ψc.comp b1 hβF) (hP.ψi.comp b2 hβF) (by
      rintro _ ⟨t, ht, rfl⟩
      have := b6 t ht
      rw [hUe] at this
      obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := this
      show ψ (β t) ∈ _
      rw [← hxe, (hP.φm _ (Ost_Cst K₂ u (hθu x (Bl_sub _ hx)))).2, Bl_comp]
      exact mem_image_of_mem _ hx)
    (by show ψ (β 0) = _; rw [b4]; exact (hP.φm _ (hC 0 (by simp))).2)
    (by show ψ (β 1) = _; rw [b5]; exact (hP.φm _ (hC 1 (by simp))).2)
  exact ⟨Ψ, k1, k2, (PA_ψ hP zero_le_one b3 hβF).congr fun t ht => by rw [k3 t ht]⟩

end Rado

end PartP2

section PartD4
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m} [Nonempty K.polyhedron] [Nonempty K₂.polyhedron]
  {v w : En n}

lemma cofaces (hK : IsTriangulatedManifold 2 K) (hE : IsE K v w) :
    (∃ σ σ' x x', σ ≠ σ' ∧ Tri K σ v w x ∧ Tri K σ' v w x') ∨
    ∃ σ x, Tri K σ v w x ∧ ∀ ω ∈ K.simplices, v ∈ ω.vertices → w ∈ ω.vertices → ω.vertices ⊆ σ.vertices := by
  classical
  obtain ⟨hne, e, he, hev⟩ := hE
  have hd : e.dim = 1 := by rw [Simplex.dim, hev, Finset.card_pair hne]
  obtain ⟨σ, hσ, hσe, hσd⟩ := (triangulated_manifold2_edge_cofaces K hK he hd).1
  have hve : ∀ {ω : Simplex n}, e.IsFace ω → v ∈ ω.vertices ∧ w ∈ ω.vertices := fun h =>
    ⟨h (by rw [hev]; simp), h (by rw [hev]; simp)⟩
  obtain ⟨x, hx⟩ := tri_of' hσ hσd hne (hve hσe).1 (hve hσe).2
  by_cases h : ∃ σ' ∈ K.simplices, σ'.dim = 2 ∧ v ∈ σ'.vertices ∧ w ∈ σ'.vertices ∧ σ ≠ σ'
  · obtain ⟨σ', h1, h2, h3, h4, h5⟩ := h
    obtain ⟨x', hx'⟩ := tri_of' h1 h2 hne h3 h4
    exact Or.inl ⟨σ, σ', x, x', h5, hx, hx'⟩
  · push Not at h
    refine Or.inr ⟨σ, x, hx, fun ω hω h1 h2 => ?_⟩
    have hsub : ({v, w} : Finset (En n)) ⊆ ω.vertices := Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have hd2 := triangulated_manifold2_dim_le_two K hK ω hω
    rw [Simplex.dim] at hd2
    rcases (by omega : ω.vertices.card = 2 ∨ ω.vertices.card = 3) with h3 | h3
    · rw [← Finset.eq_of_subset_of_card_le hsub (by rw [h3, Finset.card_pair hne])]
      exact Finset.insert_subset_iff.2 ⟨hx.hv, Finset.singleton_subset_iff.2 hx.hw⟩
    · rw [h ω hω (by rw [Simplex.dim, h3]) h1 h2]

lemma dm_e (v w c c' : En n) (t : ℝ) : dm v w c c' (pt (2*t-1) 0) = sg v w t := by
  rw [dm_pos (by rw [pt1])]
  simp only [pt0, pt1, tri, sg]; module

lemma pte_DH {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : pt (2*t-1) 0 ∈ DH := by
  refine ⟨?_, le_rfl⟩
  show |2*t-1| + |(0:ℝ)| ≤ 1
  rw [abs_zero, add_zero, abs_le]; constructor <;> linarith [ht.1, ht.2]

lemma f_e (v w c c' : En n) (t : ℝ) : mkp K (dm v w c c' (pt (2*t-1) 0)) = eg K v w t := by
  rw [dm_e]; rfl

/-- an edge with one coface is in the boundary -/
lemma not_int (hK : IsTriangulatedManifold 2 K) (hE : IsE K v w) {σ : Simplex n} {x : En n} (h : Tri K σ v w x)
    (hu : ∀ ω ∈ K.simplices, v ∈ ω.vertices → w ∈ ω.vertices → ω.vertices ⊆ σ.vertices) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    eg K v w t ∉ Intr K.polyhedron := by
  intro hi
  have ht' := Ioo_subset_Icc_self ht
  set p := eg K v w t with hp
  have hv0 : p ∈ Ost K v := hE.Ost ⟨ht.1.le, ht.2⟩
  have hw0 : p ∈ Ost K w := by
    rw [hp, ← eg_symm]; exact hE.symm.Ost ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpσ : p.1 ∈ σ.carrier := by
    rw [hp, hE.val ht', ← mem_preimage]
    have : segment ℝ v w ⊆ σ.carrier := (convex_convexHull ℝ _).segment_subset (BT.vmem h.hv) (BT.vmem h.hw)
    exact this (seg_sg ▸ ⟨t, ht', rfl⟩)
  have hbx : BT.bary σ x p.1 = 0 := by
    have hs : ({v, w} : Finset (En n)) ⊆ σ.vertices := Finset.insert_subset_iff.2 ⟨h.hv, Finset.singleton_subset_iff.2 h.hw⟩
    refine (BT.face_mem σ hs hpσ).1 ?_ x h.hx (by simp [h.xv, h.xw])
    rw [Finset.coe_pair, convexHull_pair, hp, hE.val ht', seg_sg]; exact ⟨t, ht', rfl⟩
  obtain ⟨F, φ, ψ, hP⟩ := exists_pchart K hK (vtx_of h.mem h.hv)
  have hpF := (pc_int hP hv0).1 hi
  obtain ⟨B, hB⟩ := hP.φa σ h.mem h.hv
  have hpm := hP.φm p (Ost_Cst K v hv0)
  -- near `φ p` everything comes from `σ`
  have hN : ∀ᶠ z in 𝓝 (φ p), z ∈ F.polyhedron ∧ (ψ z).1 ∈ σ.carrier := by
    have h1 : F.polyhedron ∈ 𝓝 (φ p) := mem_interior_iff_mem_nhds.1 hpF
    have h2 : ContinuousAt ψ (φ p) := hP.ψc.continuousAt h1
    have h3 : Ost K v ∩ Ost K w ∈ 𝓝 (ψ (φ p)) := by
      rw [hpm.2]; exact ((Ost_open K v).inter (Ost_open K w)).mem_nhds ⟨hv0, hw0⟩
    filter_upwards [h1, h2 h3] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    obtain ⟨ω, hω, hz⟩ := mem_iUnion₂.1 (ψ z).2
    exact convexHull_mono (Finset.coe_subset.2 (hu ω hω (hz2.1 ω hω hz) (hz2.2 ω hω hz))) hz
  have hxP : x ∈ K.polyhedron := carrier_sub h.mem (BT.vmem h.hx)
  have hc : ContinuousAt (fun ε : ℝ => φ p + ε • (φ p - B x)) 0 := by fun_prop
  have h4 : ∀ᶠ ε : ℝ in 𝓝 0, φ p + ε • (φ p - B x) ∈ {z | z ∈ F.polyhedron ∧ (ψ z).1 ∈ σ.carrier} :=
    hc.eventually (by simpa using hN)
  have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, φ p + ε • (φ p - B x) ∈ {z | z ∈ F.polyhedron ∧ (ψ z).1 ∈ σ.carrier} := h4.filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hz1, hz2⟩, hε⟩ := (h5.and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  set q := ψ (φ p + ε • (φ p - B x)) with hq
  have hφq : B q.1 = φ p + ε • (φ p - B x) := by
    rw [← hB q hz2]; exact (hP.ψm _ hz1).2
  have hφp : φ p = B p.1 := hB p hpσ
  -- the combination of `q` and `x`
  set r : ℝ := ε / (1 + ε) with hr
  have h1ε : 0 < 1 + ε := by linarith
  have hr01 : r ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [hr, div_le_one h1ε]; linarith⟩
  have hrpos : 0 < r := by positivity
  have hyσ : sg q.1 x r ∈ σ.carrier := by
    have : segment ℝ q.1 x ⊆ σ.carrier := (convex_convexHull ℝ _).segment_subset hz2 (BT.vmem h.hx)
    exact this (seg_sg ▸ ⟨r, hr01, rfl⟩)
  have hyB : B (sg q.1 x r) = B p.1 := by
    rw [sg_affine, hφq, hφp]; unfold sg
    have h6 : (1 - r) * (1 + ε) = 1 := by rw [hr]; field_simp; ring
    have h7 : (1 - r) * ε = r := by rw [hr]; field_simp; ring
    have h8 : B p.1 + ε • (B p.1 - B x) + r • (B x - (B p.1 + ε • (B p.1 - B x))) =
      ((1 - r) * (1 + ε)) • B p.1 - ((1 - r) * ε) • B x + r • B x := by module
    rw [h8, h6, h7]; module
  have hyp : (⟨sg q.1 x r, carrier_sub h.mem hyσ⟩ : K.polyhedron) = p := by
    refine hP.φi ⟨σ, h.mem, h.hv, hyσ⟩ (Ost_Cst K v hv0) ?_
    rw [hB _ hyσ, hφp]; exact hyB
  have h9 : BT.bary σ x (sg q.1 x r) = 0 := by
    have := congrArg Subtype.val hyp; simp only at this; rw [this]; exact hbx
  have h10 : BT.bary σ x (sg q.1 x r) = (1 - r) * BT.bary σ x q.1 + r := by
    have hl : sg q.1 x r = AffineMap.lineMap q.1 x r := by simp [sg, AffineMap.lineMap_apply, add_comm]
    rw [hl, AffineMap.apply_lineMap, BT.bary_vertex σ x h.hx, if_pos rfl]
    simp [AffineMap.lineMap_apply]; ring
  have h11 := (BT.repr σ hz2).1 x h.hx
  rw [h10] at h9
  nlinarith [hr01.2]

theorem edge_piece (hK : IsTriangulatedManifold 2 K) (hK₂ : IsTriangulatedManifold 2 K₂) (g : K.polyhedron ≃ₜ K₂.polyhedron)
    (hE : IsE K v w) {u : En m} (hu : u ∈ K₂.vertices)
    (hgu : ∀ ω ∈ K.simplices, v ∈ ω.vertices → w ∈ ω.vertices → ∀ p : K.polyhedron, p.1 ∈ ω.carrier → g p ∈ Ost K₂ u)
    (hgerm : ∀ a b, IntE K a b → ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, (g (eg K a b t)).1 = A t) :
    ∃ (Q O : Set K.polyhedron) (Ψ : K.polyhedron → K₂.polyhedron), IsCompact Q ∧ Q ⊆ QE K v w ∧ IsOpen O ∧ O ⊆ Q ∧
      O ⊆ OE K v w ∧ ContinuousOn Ψ Q ∧ InjOn Ψ Q ∧ Ψ '' Q = g '' Q ∧ (∀ x ∈ Q, x ∉ O → Ψ x = g x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, eg K v w t ∈ Q) ∧ PAon (fun t => (Ψ (eg K v w t)).1) 0 1 := by
  classical
  rcases cofaces hK hE with ⟨σ, σ', x, x', hne, h, h'⟩ | ⟨σ, x, h, huq⟩
  · obtain ⟨c, hc⟩ := h.cen
    obtain ⟨c', hc'⟩ := h'.cen
    obtain ⟨θ, hθ, e1, e2, e3⟩ := dm_face hK h hc h' hc' (by norm_num) (by norm_num) subset_rfl DF_compact DF_convex DF_ne (Or.inr hne)
    have hQ : Dk θ ⊆ QE K v w := by
      rw [e1]; rintro _ ⟨z, hz, rfl⟩; exact dm_QE h hc h' hc' le_rfl le_rfl hz
    have hB : eg K v w '' Ioo 0 1 ⊆ Bl θ := by
      rw [e2]; rintro _ ⟨t, ht, rfl⟩
      refine ⟨pt (2*t-1) 0, DF_int' ?_, f_e v w c c' t⟩
      rw [pt0, pt1, abs_zero, add_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hI : IntE K v w := ⟨hE, fun t ht => Bl_Intr hθ (hB ⟨t, ht, rfl⟩)⟩
    have hends : ∀ t ∈ Icc (0:ℝ) 1, |2*t-1| = 1 → eg K v w t ∈ Sp θ := by
      intro t ht h1
      rw [e3]
      refine ⟨pt (2*t-1) 0, ?_, f_e v w c c' t⟩
      rw [DF_closed.frontier_eq]
      refine ⟨DF_half (pte_DH ht), fun hi => ?_⟩
      have := DF_int hi
      rw [pt0, pt1, abs_zero, add_zero, h1] at this; exact lt_irrefl _ this
    obtain ⟨Ψ, k1, k2, k3⟩ := edge_local hK₂ g hE hu hθ (fun y hy => by
        obtain ⟨ω, hω, a1, a2, a3, -⟩ := hQ hy; exact hgu ω hω a1 a2 y a3)
      (hends 0 (by simp) (by norm_num)) (hends 1 (by simp) (by norm_num)) hB (hgerm v w hI) (hgerm w v hI.symm)
    refine ⟨Dk θ, Bl θ, Ψ, hθ.compact, hQ, hθ.op, Bl_sub _, ?_, k1.cont, k1.inj, by rw [k1.d, Dk_comp], ?_, ?_, k3⟩
    · rw [e2]; rintro _ ⟨z, hz, rfl⟩; exact dm_OE h hc h' hc' le_rfl le_rfl (DF_int hz)
    · intro y hy hn
      rw [Dk, IsFace.union] at hy
      exact k2 y (hy.resolve_left hn)
    · intro t ht
      rw [e1]; exact ⟨_, DF_half (pte_DH ht), f_e v w c c' t⟩
  · obtain ⟨c, hc⟩ := h.cen
    obtain ⟨θ, hθ, e1, e2, e3⟩ := dm_face hK h hc h hc (by norm_num) (by norm_num) DF_half DH_compact DH_convex DH_ne (Or.inl fun z hz => hz.2)
    obtain ⟨hθ', hg⟩ := homeo_face g hθ
    set f : E2 → K.polyhedron := fun z => mkp K (dm v w c c z) with hf
    have hzP : ∀ z ∈ DH, dm v w c c z ∈ K.polyhedron := by
      intro z hz
      rcases dm_mem h hc h hc hz.1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> exact carrier_sub h.mem h2
    have hfi : InjOn f DH := by
      intro z hz z' hz' he
      have := congrArg Subtype.val he
      simp only [hf] at this
      rw [mkp_val (hzP z hz), mkp_val (hzP z' hz')] at this
      exact dm_inj h hc h hc DF_half (Or.inl fun z hz => hz.2) hz hz' this
    have hfc : ContinuousOn f DH := mkp_cont.comp (dm_cont v w c c).continuousOn hzP
    have hfe : ∀ t, f (pt (2*t-1) 0) = eg K v w t := f_e v w c c
    set A := eg K v w '' Icc 0 1 with hA
    set J := f '' (DH ∩ {z | |z 0| + |z 1| = 1}) with hJ
    have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hE.cont
    have hJc : IsCompact J := (DH_compact.inter_right (isClosed_eq ((co_cont 0).abs.add (co_cont 1).abs) continuous_const)).image_of_continuousOn (hfc.mono inter_subset_left)
    have hSp : Sp θ = A ∪ J := by
      rw [e3, DH_compact.isClosed.frontier_eq]
      ext p; constructor
      · rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
        by_cases h1 : |z 0| + |z 1| = 1
        · exact Or.inr ⟨z, ⟨hz, h1⟩, rfl⟩
        · have h2 : |z 0| + |z 1| < 1 := lt_of_le_of_ne hz.1 h1
          have h3 : z 1 = 0 := by
            by_contra h3; exact hzi (DH_int' h2 (lt_of_le_of_ne hz.2 (Ne.symm h3)))
          rw [h3, abs_zero, add_zero] at h2
          have h4 := abs_lt.1 h2
          refine Or.inl ⟨(z 0 + 1)/2, ⟨by linarith, by linarith⟩, ?_⟩
          rw [← hfe]; congr 1
          exact pt_ext (by rw [pt0]; ring) (by rw [pt1, h3])
      · rintro (⟨t, ht, rfl⟩ | ⟨z, ⟨hz, h1⟩, rfl⟩)
        · refine ⟨pt (2*t-1) 0, ⟨pte_DH ht, fun hi => ?_⟩, hfe t⟩
          have := (DH_int hi).2; rw [pt1] at this; exact lt_irrefl _ this
        · refine ⟨z, ⟨hz, fun hi => ?_⟩, rfl⟩
          have := (DH_int hi).1; rw [h1] at this; exact lt_irrefl _ this
    have hAJ : ∀ t ∈ Icc (0:ℝ) 1, eg K v w t ∈ J → t = 0 ∨ t = 1 := by
      rintro t ht ⟨z, ⟨hz, h1⟩, hze⟩
      rw [← hfe] at hze
      have h2 := hfi hz (pte_DH ht) hze
      subst h2
      have h1' : |2*t-1| + |(0:ℝ)| = 1 := h1
      rw [abs_zero, add_zero] at h1'
      rcases (abs_eq zero_le_one).1 h1' with h3 | h3
      · right; linarith
      · left; linarith
    -- the boundary arc
    obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := bd_arc (K := K₂) (c := fun t => g (eg K v w t))
      (g.continuous.comp_continuousOn hE.cont) (g.injective.comp_injOn hE.inj)
      (fun t ht => skel_of hK₂ (by rw [Intr_image]; exact not_int hK hE h huq ht))
    have hgA : (fun t => g (eg K v w t)) '' Icc 0 1 = g '' A := by rw [hA, image_image]
    rw [hgA] at b3
    set ι : K.polyhedron → ℝ := Function.invFunOn (eg K v w) (Icc 0 1) with hι
    have hιe : ∀ t ∈ Icc (0:ℝ) 1, ι (eg K v w t) = t := fun t ht => hE.inj.leftInvOn_invFunOn ht
    set φ₁ : K.polyhedron → K₂.polyhedron := fun p => if p ∈ A then b (ι p) else g p with hφ₁
    have φA : ∀ t ∈ Icc (0:ℝ) 1, φ₁ (eg K v w t) = b t := by
      intro t ht; simp only [hφ₁]; rw [if_pos ⟨t, ht, rfl⟩, hιe t ht]
    have φJ : ∀ p ∈ J, φ₁ p = g p := by
      intro p hp
      by_cases hpA : p ∈ A
      · obtain ⟨t, ht, rfl⟩ := hpA
        rw [φA t ht]
        rcases hAJ t ht hp with rfl | rfl
        · exact b4
        · exact b5
      · exact if_neg hpA
    have imA : φ₁ '' A = g '' A := by
      rw [← b3, hA, image_image]; exact image_congr φA
    have imJ : φ₁ '' J = g '' J := image_congr φJ
    obtain ⟨Ψ, k1, k2⟩ := ext_disc hθ hθ' (φ := φ₁) (by
        rw [hSp]
        refine ContinuousOn.union_of_isClosed ?_ (g.continuous.continuousOn.congr φJ) hAc.isClosed hJc.isClosed
        have h1 : ContinuousOn ι A := inv_cont isCompact_Icc hE.cont hE.inj
        refine (b1.comp h1 ?_).congr fun p hp => if_pos hp
        rintro _ ⟨t, ht, rfl⟩; rw [hιe t ht]; exact ht)
      (by
        rw [hSp]
        have hoff : ∀ p, p ∉ A → φ₁ p = g p := fun p hp => if_neg hp
        have hon : ∀ p ∈ A, ∀ q ∉ A, φ₁ p ≠ φ₁ q := by
          intro p hp q hq he
          have h1 := mem_image_of_mem φ₁ hp
          rw [imA, he, hoff q hq] at h1
          obtain ⟨y, hy, hye⟩ := h1
          exact hq (g.injective hye ▸ hy)
        intro p _ q _ he
        by_cases hp : p ∈ A
        · by_cases hq : q ∈ A
          · obtain ⟨t, ht, rfl⟩ := hp
            obtain ⟨s, hs, rfl⟩ := hq
            rw [φA t ht, φA s hs] at he
            rw [b2 ht hs he]
          · exact (hon p hp q hq he).elim
        · by_cases hq : q ∈ A
          · exact (hon q hq p hp he.symm).elim
          · rw [hoff p hp, hoff q hq] at he; exact g.injective he)
      (by rw [Sp_comp, hSp, image_union, image_union, imA, imJ])
    refine ⟨Dk θ, OE K v w, Ψ, hθ.compact, ?_, OE_open v w, ?_, subset_rfl, k1.cont, k1.inj, by rw [k1.d, Dk_comp], ?_, ?_, ?_⟩
    · rw [e1]; rintro _ ⟨z, hz, rfl⟩; exact dm_QE h hc h hc le_rfl le_rfl hz.1
    · intro p hp
      obtain ⟨ω, hω, hpω⟩ := mem_iUnion₂.1 p.2
      have hpσ : p.1 ∈ σ.carrier := convexHull_mono (Finset.coe_subset.2 (huq ω hω (hp.1 ω hω hpω) (hp.2.1 ω hω hpω))) hpω
      obtain ⟨h1, h2⟩ := hp.2.2 σ h.mem hpσ x h.hx h.xv h.xw
      obtain ⟨a1, a2, a3, a4, -⟩ := h.repr hpσ
      have hab : |BT.bary σ w p.1 - BT.bary σ v p.1| + 3 * BT.bary σ x p.1 ≤ 1 := by
        have : |BT.bary σ w p.1 - BT.bary σ v p.1| ≤ 1 - 3 * BT.bary σ x p.1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      have hz : pt (BT.bary σ w p.1 - BT.bary σ v p.1) (3 * BT.bary σ x p.1) ∈ DH := by
        refine ⟨?_, by rw [pt1]; linarith⟩
        rw [pt0, pt1, abs_of_nonneg (show (0:ℝ) ≤ 3 * BT.bary σ x p.1 by linarith)]; exact hab
      rw [e1]
      refine ⟨_, hz, Subtype.ext ?_⟩
      show (mkp K _).1 = _
      rw [mkp_val (hzP _ hz), dm_pos hz.2]
      exact tri_surj h hc hpσ (by rw [pt0, pt1]; linarith) (by rw [pt0, pt1]; linarith) (by rw [pt1]; ring) (by rw [pt0, pt1]; exact hab) hz.2
    · intro y hy hn
      rw [e1] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have h1 : |z 0| + |z 1| = 1 := by
        refine le_antisymm hz.1 (not_lt.1 fun h2 => hn (dm_OE h hc h hc le_rfl le_rfl h2))
      have h3 : f z ∈ J := ⟨z, ⟨hz, h1⟩, rfl⟩
      rw [k2 _ (hSp ▸ Or.inr h3)]; exact φJ _ h3
    · intro t ht
      rw [e1]; exact ⟨_, pte_DH ht, hfe t⟩
    · refine b6.congr fun t ht => ?_
      rw [k2 _ (hSp ▸ Or.inl ⟨t, ht, rfl⟩), φA t ht]

end Rado

end PartD4

section PartS1
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m} [Nonempty K.polyhedron] [Nonempty K₂.polyhedron]

theorem stage1 (hK : IsTriangulatedManifold 2 K) (hK₂ : IsTriangulatedManifold 2 K₂) (g : K.polyhedron ≃ₜ K₂.polyhedron)
    (hstar : ∀ e ∈ K.simplices, ∃ u ∈ K₂.vertices, ∀ ω ∈ K.simplices, (e.carrier ∩ ω.carrier).Nonempty →
      ∀ p : K.polyhedron, p.1 ∈ ω.carrier → g p ∈ Ost K₂ u)
    (hgerm : ∀ a b, IntE K a b → ∃ s ∈ Ioc (0:ℝ) 1, ∃ A : ℝ →ᵃ[ℝ] En m, ∀ t ∈ Icc 0 s, (g (eg K a b t)).1 = A t) :
    ∃ g₁ : K.polyhedron ≃ₜ K₂.polyhedron,
      (∀ x : K.polyhedron, ∃ x' : K.polyhedron, g₁ x = g x' ∧ ∀ σ ∈ K.simplices, x.1 ∈ σ.carrier →
        ∃ σ' ∈ K.simplices, (σ.carrier ∩ σ'.carrier).Nonempty ∧ x'.1 ∈ σ'.carrier) ∧
      ∀ v w, IsE K v w → PAon (fun t => (g₁ (eg K v w t)).1) 0 1 := by
  classical
  let ι := {e : Simplex n // e ∈ K.simplices ∧ e.dim = 1}
  have hab : ∀ e : ι, ∃ v w, v ≠ w ∧ e.1.vertices = {v, w} := fun e => edge_params e.2.2
  choose v w hvw hev using hab
  have hE : ∀ e : ι, IsE K (v e) (w e) := fun e => ⟨hvw e, e.1, e.2.1, hev e⟩
  have hve : ∀ e : ι, v e ∈ e.1.vertices := fun e => by rw [hev e]; simp
  have hwe : ∀ e : ι, w e ∈ e.1.vertices := fun e => by rw [hev e]; simp
  have h1 : ∀ e : ι, ∃ (Q O : Set K.polyhedron) (Ψ : K.polyhedron → K₂.polyhedron), IsCompact Q ∧ Q ⊆ QE K (v e) (w e) ∧ IsOpen O ∧ O ⊆ Q ∧
      O ⊆ OE K (v e) (w e) ∧ ContinuousOn Ψ Q ∧ InjOn Ψ Q ∧ Ψ '' Q = g '' Q ∧ (∀ x ∈ Q, x ∉ O → Ψ x = g x) ∧
      (∀ t ∈ Icc (0:ℝ) 1, eg K (v e) (w e) t ∈ Q) ∧ PAon (fun t => (Ψ (eg K (v e) (w e) t)).1) 0 1 := by
    intro e
    obtain ⟨u, hu, hu'⟩ := hstar e.1 e.2.1
    exact edge_piece hK hK₂ g (hE e) hu (fun ω hω a1 a2 p hp =>
      hu' ω hω ⟨v e, BT.vmem (hve e), BT.vmem a1⟩ p hp) hgerm
  choose Q O Ψ q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 using h1
  have hlf : LocallyFinite Q := by
    refine lf_aux Q (fun σ => {e | e.1.IsFace σ}) (fun σ => (faces_fin σ).preimage Subtype.val_injective.injOn) ?_
    intro e y hy
    obtain ⟨ω, hω, a1, a2, a3, -⟩ := q2 e hy
    refine ⟨ω, hω, a3, ?_⟩
    show e.1.vertices ⊆ ω.vertices
    rw [hev e]; exact Finset.insert_subset_iff.2 ⟨a1, Finset.singleton_subset_iff.2 a2⟩
  obtain ⟨g₁, G1, G2⟩ := glue_homeo g Q O q1 hlf (isOpen_iUnion q3)
    (fun e e' hne => (OE_QE_dis (hvw e) (hvw e') (fun h => hne (Subtype.ext (BT.sx_ext (by rw [hev e, hev e', h]))))).mono (q5 e) (q2 e'))
    q4 Ψ q6 q7 q8 q9
  refine ⟨g₁, ?_, ?_⟩
  · intro x
    by_cases h : ∃ e, x ∈ O e
    · obtain ⟨e, hx⟩ := h
      have hx' := q4 e hx
      have h2 : g₁ x ∈ g '' Q e := by rw [G1 e x hx', ← q8 e]; exact mem_image_of_mem _ hx'
      obtain ⟨x', hx'2, he⟩ := h2
      refine ⟨x', he.symm, fun σ hσ hxσ => ?_⟩
      obtain ⟨ω, hω, a1, -, a3, -⟩ := q2 e hx'2
      exact ⟨ω, hω, ⟨v e, BT.vmem ((q5 e hx).1 σ hσ hxσ), BT.vmem a1⟩, a3⟩
    · push Not at h
      exact ⟨x, G2 x h, fun σ hσ hxσ => ⟨σ, hσ, ⟨x.1, hxσ, hxσ⟩, hxσ⟩⟩
  · intro a b hAB
    obtain ⟨hne, e, he, hev'⟩ := hAB
    let e' : ι := ⟨e, he, by rw [Simplex.dim, hev', Finset.card_pair hne]⟩
    have hP : PAon (fun t => (g₁ (eg K (v e') (w e') t)).1) 0 1 := (q11 e').congr fun t ht => by rw [G1 e' _ (q10 e' t ht)]
    have h2 : ({v e', w e'} : Finset (En n)) = {a, b} := by rw [← hev e', ← hev']
    have h3 : (v e' = a ∧ w e' = b) ∨ (v e' = b ∧ w e' = a) := by
      have i1 : v e' ∈ ({a, b} : Finset (En n)) := by rw [← h2]; simp
      have i2 : w e' ∈ ({a, b} : Finset (En n)) := by rw [← h2]; simp
      have i3 := hvw e'
      simp only [Finset.mem_insert, Finset.mem_singleton] at i1 i2
      rcases i1 with i1 | i1 <;> rcases i2 with i2 | i2
      · exact absurd (i1.trans i2.symm) i3
      · exact Or.inl ⟨i1, i2⟩
      · exact Or.inr ⟨i1, i2⟩
      · exact absurd (i1.trans i2.symm) i3
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4] at hP; exact hP
    · rw [h3, h4] at hP
      refine hP.rev.congr fun t _ => ?_
      rw [eg_symm]

end Rado

end PartS1

section PartS2
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado

lemma iod_E2 {f : Q2 → E2} (hc : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1)) : IsFace f := by
  refine ⟨hc, hi, ?_⟩
  have h1 : IsOpen ((fun q => cE.symm (f q)) '' ball 0 1) :=
    iod_C (cE.symm.continuous.comp_continuousOn hc) (cE.symm.injective.comp_injOn hi)
  have h2 := cE.toHomeomorph.isOpenMap _ h1
  have : f '' ball 0 1 = cE.toHomeomorph '' ((fun q => cE.symm (f q)) '' ball 0 1) := by
    rw [image_image]; exact image_congr fun q _ => (cE.apply_symm_apply _).symm
  rw [this]; exact h2

/-- a face in the plane is determined by its boundary -/
lemma face_unique {θ θ' : Q2 → E2} (hθ : IsFace θ) (hθ' : IsFace θ') (hs : Sp θ = Sp θ') : Dk θ = Dk θ' := by
  obtain ⟨h, h1, h2, h3⟩ := exists_model
  set γ : sphere (0:E2) 1 → E2 := fun q => θ (h.symm q.1) with hγ
  have hm : ∀ q ∈ sphere (0:E2) 1, h.symm q ∈ sphere (0:Q2) 1 := by
    intro q hq; rw [← h3] at hq; obtain ⟨p, hp, rfl⟩ := hq; rwa [h.symm_apply_apply]
  have hγc : Continuous γ := by
    have : ContinuousOn (fun q => θ (h.symm q)) (sphere (0:E2) 1) :=
      hθ.cont.comp h.symm.continuous.continuousOn fun q hq => sphere_subset_closedBall (hm q hq)
    exact continuousOn_iff_continuous_domRestrict.1 this
  have hγi : Function.Injective γ := by
    intro a b hab
    exact Subtype.ext (h.symm.injective (hθ.inj (sphere_subset_closedBall (hm _ a.2)) (sphere_subset_closedBall (hm _ b.2)) hab))
  have hr : range γ = Sp θ := by
    ext x; constructor
    · rintro ⟨q, rfl⟩; exact ⟨_, hm _ q.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨h p, h3 ▸ mem_image_of_mem h hp⟩, by simp [hγ]⟩
  obtain ⟨U, V, hU, hV, hUc, hVc, hUb, hVb, hUV, hcomp, -, -⟩ := jordan_curve_two_components γ hγc hγi
  rw [hr] at hcomp
  have key : ∀ {η : Q2 → E2}, IsFace η → Sp η = Sp θ → Bl η = U := by
    intro η hη hηs
    have hBn : (Bl η).Nonempty := ⟨η 0, 0, by simp, rfl⟩
    have hBd : Bl η ⊆ U ∪ V := by
      rw [← hcomp, ← hηs]; exact fun x hx hx' => Bl_Sp hη hx hx'
    have hUd : Disjoint U (Sp η) := by
      rw [Set.disjoint_left]; intro x hx hx'
      have : x ∈ (Sp θ)ᶜ := hcomp.symm.subset (Or.inl hx)
      exact this (hηs ▸ hx')
    have hVd : Disjoint V (Sp η) := by
      rw [Set.disjoint_left]; intro x hx hx'
      have : x ∈ (Sp θ)ᶜ := hcomp.symm.subset (Or.inr hx)
      exact this (hηs ▸ hx')
    have hnV : ¬ (V ∩ Bl η).Nonempty := by
      intro hne
      exact hVb ((hη.compact.isBounded).subset ((hη.conn_in hVc.isPreconnected hVd hne).trans (Bl_sub _)))
    have hBU : Bl η ⊆ U := fun x hx => (hBd hx).resolve_right fun hv => hnV ⟨x, hv, hx⟩
    obtain ⟨x, hx⟩ := hBn
    exact subset_antisymm hBU (hη.conn_in hUc.isPreconnected hUd ⟨x, hBU hx, hx⟩)
  rw [Dk, Dk, IsFace.union, IsFace.union]
  have := (key hθ rfl).trans (key hθ' hs.symm).symm
  exact congrArg₂ _ this hs

variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m}

lemma lf_of_finite {S : Set (Simplex n)} (h : S.Finite) : LocallyFinite fun σ : S => σ.1.carrier := by
  have := h.to_subtype
  exact locallyFinite_of_finite _

/-- the complex of faces -/
def faceCx (σ : Simplex n) : EuclideanComplex n where
  simplices := {τ | τ.IsFace σ}
  locallyFinite := lf_of_finite (faces_fin σ)
  face_closed := fun h h' => Finset.Subset.trans h' h
  inter_face := by
    classical
    intro ρ₁ ρ₂ h₁ h₂ hne
    have hI := σ.affineIndep.convexHull_inter h₁ h₂
    have hne' : (ρ₁.vertices ∩ ρ₂.vertices).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      obtain ⟨x, hx⟩ := hne
      have : x ∈ convexHull ℝ ((ρ₁.vertices : Set (En n)) ∩ ρ₂.vertices) := by rw [hI]; exact hx
      rw [← Finset.coe_inter, hc, Finset.coe_empty, convexHull_empty] at this
      exact this
    refine ⟨BT.sub σ _ (Finset.inter_subset_left.trans h₁) hne', Finset.inter_subset_left.trans h₁, Finset.inter_subset_left,
      Finset.inter_subset_right, ?_⟩
    show convexHull ℝ (((ρ₁.vertices ∩ ρ₂.vertices : Finset (En n))) : Set (En n)) = _
    rw [Finset.coe_inter]; exact hI

lemma faceCx_poly (σ : Simplex n) : (faceCx σ).polyhedron = σ.carrier :=
  subset_antisymm (iUnion₂_subset fun τ h => face_sub h) (carrier_sub (K := faceCx σ) (Finset.Subset.refl _))

/-- the finite star complex -/
def starCx (K : EuclideanComplex n) (u : En n) : EuclideanComplex n where
  simplices := {τ | ∃ ω ∈ K.simplices, u ∈ ω.vertices ∧ τ.IsFace ω}
  locallyFinite := lf_of_finite (by
    refine ((star_fin K u).biUnion fun ω _ => faces_fin ω).subset ?_
    rintro τ ⟨ω, h1, h2, h3⟩; exact mem_iUnion₂.2 ⟨ω, ⟨h1, h2⟩, h3⟩)
  face_closed := by
    rintro σ τ ⟨ω, h1, h2, h3⟩ h; exact ⟨ω, h1, h2, Finset.Subset.trans h h3⟩
  inter_face := by
    rintro ρ₁ ρ₂ ⟨ω, h1, h2, h3⟩ ⟨ω', h1', h2', h3'⟩ hne
    obtain ⟨κ, a, b, c, d⟩ := K.inter_face (K.face_closed h1 h3) (K.face_closed h1' h3') hne
    exact ⟨κ, ⟨ω, h1, h2, Finset.Subset.trans b h3⟩, b, c, d⟩

lemma starCx_fin (K : EuclideanComplex n) (u : En n) : (starCx K u).IsFinite := by
  refine ((star_fin K u).biUnion fun ω _ => faces_fin ω).subset ?_
  rintro τ ⟨ω, h1, h2, h3⟩; exact mem_iUnion₂.2 ⟨ω, ⟨h1, h2⟩, h3⟩

lemma starCx_poly {u : En n} {p : K.polyhedron} (h : p ∈ Cst K u) : p.1 ∈ (starCx K u).polyhedron := by
  obtain ⟨ω, h1, h2, h3⟩ := h
  exact carrier_sub (K := starCx K u) ⟨ω, h1, h2, Finset.Subset.refl _⟩ h3

/-- a function that is piecewise affine on the edges of a triangle is affine on a subdivision -/
lemma skel_sub (σ : Simplex n) (F : En n → E2) 
    (hF : ∀ a ∈ σ.vertices, ∀ b ∈ σ.vertices, a ≠ b → PAon (fun t => F (sg a b t)) 0 1) :
    ∃ M : EuclideanComplex n, M.IsSubdivision ((faceCx σ).skeleton 1) ∧ (∀ ρ ∈ M.simplices, ρ.dim ≤ 1) ∧
      ∀ ρ ∈ M.simplices, ∃ A : En n →ᵃ[ℝ] E2, ∀ x ∈ ρ.carrier, F x = A x := by
  classical
  unfold PAon at hF
  choose! T hT using hF
  set S : Set (En n) := ⋃ a ∈ σ.vertices, ⋃ b ∈ σ.vertices, sg a b '' {t | t ∈ T a b ∧ t ∈ Icc (0:ℝ) 1 ∧ a ≠ b} with hS
  have hSf : S.Finite := by
    refine (Finset.finite_toSet σ.vertices).biUnion fun a _ => (Finset.finite_toSet σ.vertices).biUnion fun b _ => ?_
    exact ((T a b).finite_toSet.subset fun t ht => ht.1).image _
  have hfin : ((faceCx σ).skeleton 1).IsFinite := (faces_fin σ).subset fun τ h => h.1
  have pairs : ∀ a ∈ σ.vertices, ∀ b ∈ σ.vertices, a ≠ b → ∃ τ ∈ ((faceCx σ).skeleton 1).simplices, τ.vertices = {a, b} := by
    intro a ha b hb hab
    have hs : ({a, b} : Finset (En n)) ⊆ σ.vertices := Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
    exact ⟨BT.sub σ _ hs (by simp), ⟨hs, by simp [BT.sub, Simplex.dim, Finset.card_pair hab]⟩, rfl⟩
  have hSK : S ⊆ ((faceCx σ).skeleton 1).polyhedron := by
    rintro x hx
    obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨b, hb, t, ⟨-, ht, hab⟩, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨τ, hτ, hv⟩ := pairs a ha b hb hab
    exact carrier_sub hτ (by rw [pair_carrier hv]; exact ⟨t, ht, rfl⟩)
  obtain ⟨M, m1, m2, m3, m4⟩ := subdivision_1complex_points _ hfin (fun τ h => h.2) S hSf hSK
  refine ⟨M, m2, m3, fun ρ hρ => ?_⟩
  obtain ⟨τ, ⟨hτ, hτd⟩, hρτ⟩ := m2.2 ρ hρ
  have hcard := τ.nonempty.card_pos
  rw [Simplex.dim] at hτd
  rcases (by omega : τ.vertices.card = 1 ∨ τ.vertices.card = 2) with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    refine ⟨AffineMap.const ℝ _ (F a), fun x hx => ?_⟩
    have := hρτ hx
    rw [single_carrier ha, mem_singleton_iff] at this
    rw [this]; rfl
  · obtain ⟨a, b, hab, hv⟩ := Finset.card_eq_two.1 h
    have ha : a ∈ σ.vertices := hτ (by rw [hv]; simp)
    have hb : b ∈ σ.vertices := hτ (by rw [hv]; simp)
    rw [pair_carrier hv] at hρτ
    obtain ⟨s, t, hs, ht, hst, hρv⟩ := seg_simplex hρτ
    have hρc : ρ.carrier = sg a b '' Icc s t := by
      rw [Simplex.carrier, hρv, Finset.coe_pair, convexHull_pair, sg_seg a b hst]
    obtain ⟨A, hA⟩ := hT a ha b hb hab s t hs.1 hst ht.2 (by
      intro r hr hr'
      have hrS : sg a b r ∈ S := mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2 ⟨b, hb, r, ⟨hr, ⟨hs.1.trans hr'.1.le, hr'.2.le.trans ht.2⟩, hab⟩, rfl⟩⟩
      have h1 := vtx_in (m4 hrS) hρ (by rw [hρc]; exact ⟨r, Ioo_subset_Icc_self hr', rfl⟩)
      rw [hρv, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1
      · have := sg_inj hab h1; linarith [hr'.1]
      · have := sg_inj hab h1; linarith [hr'.2])
    refine ⟨A.comp (BT.bary τ b), fun x hx => ?_⟩
    rw [hρc] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have h2 : BT.bary τ b (sg a b r) = r := by
      have hl : sg a b r = AffineMap.lineMap a b r := by simp [sg, AffineMap.lineMap_apply, add_comm]
      rw [hl, AffineMap.apply_lineMap, BT.bary_vertex τ b (by rw [hv]; simp), BT.bary_vertex τ b (by rw [hv]; simp), if_neg hab, if_pos rfl]
      simp [AffineMap.lineMap_apply]
    show F (sg a b r) = A (BT.bary τ b (sg a b r))
    rw [h2]; exact hA r hr

lemma skel_poly {σ : Simplex n} (hd : σ.dim = 2) : ((faceCx σ).skeleton 1).polyhedron = {x | x ∈ σ.carrier ∧ ∃ u ∈ σ.vertices, BT.bary σ u x = 0} := by
  classical
  have hc : σ.vertices.card = 3 := by have := σ.nonempty.card_pos; rw [Simplex.dim] at hd; omega
  ext x; constructor
  · intro hx
    obtain ⟨τ, ⟨hτ, hτd⟩, hxτ⟩ := mem_iUnion₂.1 hx
    refine ⟨face_sub hτ hxτ, ?_⟩
    have hcard := τ.nonempty.card_pos
    rw [Simplex.dim] at hτd
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ σ.vertices, u ∉ τ.vertices := by
      by_contra h; push Not at h
      have := Finset.card_le_card (show σ.vertices ⊆ τ.vertices from h); omega
    exact ⟨u, hu, (BT.face_mem σ hτ (face_sub hτ hxτ)).1 hxτ u hu hu'⟩
  · rintro ⟨hx, u, hu, h0⟩
    have hs : σ.vertices.erase u ⊆ σ.vertices := Finset.erase_subset _ _
    have hc' : (σ.vertices.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hc]
    refine carrier_sub (K := (faceCx σ).skeleton 1) (σ := BT.sub σ _ hs (Finset.card_pos.1 (by omega))) ⟨hs, by simp [BT.sub, Simplex.dim, hc']⟩ ?_
    show x ∈ convexHull ℝ ((σ.vertices.erase u : Finset (En n)) : Set (En n))
    rw [BT.face_mem σ hs hx]
    intro y hy hn
    have : y = u := by simpa [hy] using hn
    rw [this]; exact h0

end Rado

end PartS2

section PartS3
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m} [Nonempty K.polyhedron] [Nonempty K₂.polyhedron]

theorem stage2_local (hK : IsTriangulatedManifold 2 K) (hK₂ : IsTriangulatedManifold 2 K₂) (g : K.polyhedron ≃ₜ K₂.polyhedron)
    (hPA : ∀ v w, IsE K v w → PAon (fun t => (g (eg K v w t)).1) 0 1)
    {σ : Simplex n} (hσ : σ ∈ K.simplices) (hd : σ.dim = 2) {u : En m} (hu : u ∈ K₂.vertices)
    (hgu : ∀ p : K.polyhedron, p.1 ∈ σ.carrier → g p ∈ Ost K₂ u)
    {θ : Q2 → K.polyhedron} (hθ : IsFace θ) (e1 : Dk θ = {p | p.1 ∈ σ.carrier})
    (e2 : Bl θ = {p | p.1 ∈ σ.carrier ∧ ∀ u ∈ σ.vertices, 0 < BT.bary σ u p.1}) :
    ∃ (Ψ : K.polyhedron → K₂.polyhedron) (M : EuclideanComplex n), FMap θ (g ∘ θ) Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g x) ∧
      M.IsFinite ∧ M.polyhedron = σ.carrier ∧ ∀ ρ ∈ M.simplices, ∃ A : En n →ᵃ[ℝ] En m, ∃ τ ∈ K₂.simplices,
        ∀ p : K.polyhedron, p.1 ∈ ρ.carrier → (Ψ p).1 = A p.1 ∧ (Ψ p).1 ∈ τ.carrier := by
  classical
  obtain ⟨FF, φ, ψ, hP⟩ := exists_pchart K₂ hK₂ hu
  have hσP : σ.carrier ⊆ K.polyhedron := carrier_sub hσ
  have mv : ∀ {x : En n}, x ∈ σ.carrier → (mkp K x).1 = x := fun hx => mkp_val (hσP hx)
  have hgC : ∀ x ∈ σ.carrier, g (mkp K x) ∈ Cst K₂ u := fun x hx => Ost_Cst K₂ u (hgu _ (by rw [mv hx]; exact hx))
  set F : En n → E2 := fun x => φ (g (mkp K x)) with hF
  have hFψ : ∀ x ∈ σ.carrier, F x ∈ FF.polyhedron ∧ ψ (F x) = g (mkp K x) := fun x hx => hP.φm _ (hgC x hx)
  have hFi : InjOn F σ.carrier := by
    intro x hx y hy hxy
    have h1 := g.injective (hP.φi (hgC x hx) (hgC y hy) hxy)
    rw [← mv hx, ← mv hy, h1]
  have hSp : Sp θ = {p | p.1 ∈ ((faceCx σ).skeleton 1).polyhedron} := by
    rw [skel_poly hd]
    ext p; constructor
    · intro hp
      have h1 : p.1 ∈ σ.carrier := e1.subset (Sp_sub _ hp)
      refine ⟨h1, ?_⟩
      by_contra h2; push Not at h2
      refine Bl_Sp hθ (e2 ▸ ⟨h1, fun v hv => lt_of_le_of_ne ((BT.repr σ h1).1 v hv) (h2 v hv).symm⟩) hp
    · rintro ⟨h1, v, hv, h0⟩
      have h2 : p ∈ Dk θ := e1 ▸ h1
      rw [Dk, IsFace.union] at h2
      refine h2.resolve_left fun h3 => ?_
      have : p ∈ Bl θ := h3
      rw [e2] at this
      exact (this.2 v hv).ne' h0
  -- the boundary map is piecewise linear
  have hEdge : ∀ a ∈ σ.vertices, ∀ b ∈ σ.vertices, a ≠ b → PAon (fun t => F (sg a b t)) 0 1 := by
    intro a ha b hb hab
    have hs : ({a, b} : Finset (En n)) ⊆ σ.vertices := Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩
    have hE : IsE K a b := ⟨hab, BT.sub σ _ hs (by simp), K.face_closed hσ hs, rfl⟩
    refine PA_φ hP zero_le_one (hPA a b hE) fun t ht => hgC _ ?_
    have : segment ℝ a b ⊆ σ.carrier := (convex_convexHull ℝ _).segment_subset (BT.vmem ha) (BT.vmem hb)
    exact this (seg_sg ▸ ⟨t, ht, rfl⟩)
  obtain ⟨M₀, a1, a2, a3⟩ := skel_sub σ F hEdge
  have hfin1 : ((faceCx σ).skeleton 1).IsFinite := (faces_fin σ).subset fun τ h => h.1
  have hskσ : ((faceCx σ).skeleton 1).polyhedron ⊆ σ.carrier := by rw [skel_poly hd]; exact fun x hx => hx.1
  obtain ⟨P, f, p1, p2, p3, p4⟩ := injective_pl_image_dim _ hfin1 M₀ a1 F a3 (hFi.mono hskσ)
  obtain ⟨C, c1, c2, c3, c4, Φ, c5, c6⟩ := polygonal_2cell_from_loop σ hd (faceCx σ) rfl P p1
    (fun τ hτ => by obtain ⟨ρ, hρ, h⟩ := p4 τ hτ; rw [h]; exact a2 ρ hρ) f p2
  have hcx : ∀ {x}, x ∈ σ.carrier → x ∈ (faceCx σ).polyhedron := fun hx => (faceCx_poly σ).symm.subset hx
  -- the extension as a map on the ambient space
  set G : En n → E2 := fun x => if h : x ∈ (faceCx σ).polyhedron then (Φ ⟨x, h⟩).1 else 0 with hG
  have Ge : ∀ x (h : x ∈ (faceCx σ).polyhedron), G x = (Φ ⟨x, h⟩).1 := fun x h => dif_pos h
  have Gc : ContinuousOn G σ.carrier := by
    rw [← faceCx_poly σ, continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp Φ.continuous).congr fun x => (Ge x.1 x.2).symm
  have Gi : InjOn G σ.carrier := by
    intro x hx y hy hxy
    rw [Ge x (hcx hx), Ge y (hcx hy)] at hxy
    exact congrArg Subtype.val (Φ.injective (Subtype.ext hxy))
  have Gim : G '' σ.carrier = C.polyhedron := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; rw [Ge x (hcx hx)]; exact (Φ _).2
    · intro hz
      refine ⟨(Φ.symm ⟨z, hz⟩).1, (faceCx_poly σ).subset (Φ.symm ⟨z, hz⟩).2, ?_⟩
      rw [Ge _ (Φ.symm ⟨z, hz⟩).2]; simp
  have GF : ∀ x ∈ ((faceCx σ).skeleton 1).polyhedron, G x = F x := by
    intro x hx
    rw [Ge x (hcx (hskσ hx)), c6 ⟨x, hx⟩, p3 ⟨x, hx⟩]
  -- both are disks with the same boundary
  have hθv : MapsTo (fun q => (θ q).1) (closedBall 0 1) σ.carrier := fun q hq => e1.subset ⟨q, hq, rfl⟩
  have θvc : ContinuousOn (fun q => (θ q).1) (closedBall 0 1) := continuous_subtype_val.comp_continuousOn hθ.cont
  have θvi : InjOn (fun q => (θ q).1) (closedBall 0 1) := Subtype.val_injective.comp_injOn hθ.inj
  have Fc : ContinuousOn F σ.carrier := by
    refine hP.φc.comp (g.continuous.comp_continuousOn (mkp_cont.mono hσP)) hgC
  have f1 : IsFace (fun q => G (θ q).1) := iod_E2 (Gc.comp θvc hθv) (Gi.comp θvi hθv)
  have f2 : IsFace (fun q => F (θ q).1) := iod_E2 (Fc.comp θvc hθv) (hFi.comp θvi hθv)
  have him : ∀ (H : En n → E2) (S : Set Q2), (fun q => H (θ q).1) '' S = H '' (Subtype.val '' (θ '' S)) := fun H S => by
    rw [image_image, image_image]
  have hvσ : Subtype.val '' Dk θ = σ.carrier := by
    rw [e1]; ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro hx; exact ⟨⟨x, hσP hx⟩, hx, rfl⟩
  have hCF : C.polyhedron = F '' σ.carrier := by
    have h1 := face_unique f1 f2 (by
      rw [Sp, Sp]
      refine image_congr fun q hq => GF _ ?_
      exact hSp.subset ⟨q, hq, rfl⟩)
    rw [Dk, Dk, him, him] at h1
    change G '' (Subtype.val '' Dk θ) = F '' (Subtype.val '' Dk θ) at h1
    rwa [hvσ, Gim] at h1
  have hCFF : ∀ x ∈ σ.carrier, G x ∈ FF.polyhedron := by
    intro x hx
    have : G x ∈ C.polyhedron := Gim ▸ mem_image_of_mem G hx
    rw [hCF] at this
    obtain ⟨y, hy, hye⟩ := this
    rw [← hye]; exact (hFψ y hy).1
  -- the new map
  set Ψ : K.polyhedron → K₂.polyhedron := fun p => ψ (G p.1) with hΨ
  have hθ' := (homeo_face g hθ).1
  have hDm : MapsTo Subtype.val (Dk θ) σ.carrier := fun p hp => e1.subset hp
  have hbd : ∀ x ∈ Sp θ, Ψ x = g x := by
    intro x hx
    have h1 := hSp.subset hx
    show ψ (G x.1) = g x
    rw [GF _ h1, (hFψ _ (hskσ h1)).2, mkp_eq]
  have hmap : FMap θ (g ∘ θ) Ψ := by
    refine FMap.mk' hθ hθ' ?_ ?_ ?_ ?_
    · exact hP.ψc.comp (Gc.comp continuous_subtype_val.continuousOn hDm) fun p hp => hCFF _ (hDm hp)
    · exact hP.ψi.comp (Gi.comp Subtype.val_injective.injOn hDm) fun p hp => hCFF _ (hDm hp)
    · have h1 : Ψ '' Dk θ = ψ '' (G '' (Subtype.val '' Dk θ)) := by
        ext y; constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
      rw [h1, hvσ, Gim, hCF, Dk_comp, ← hvσ, ← image_comp, ← image_comp]
      refine image_congr fun p hp => ?_
      show ψ (F p.1) = g p
      rw [(hFψ _ (hDm hp)).2, mkp_eq]
    · rw [Sp_comp]; exact image_congr hbd
  -- the subdivision
  obtain ⟨-, L₁, L₂, l1, l2, l3⟩ := c5
  have L1f : L₁.IsFinite := subdivision_isFinite L₁ (faceCx σ) (faces_fin σ) l1
  have L1p : L₁.polyhedron = σ.carrier := l1.1.trans (faceCx_poly σ)
  have L1a : ∀ ρ ∈ L₁.simplices, ∃ A : En n →ᵃ[ℝ] E2, ∀ x ∈ ρ.carrier, G x = A x := by
    intro ρ hρ
    obtain ⟨τ, -, A, -, hA⟩ := l3 ρ hρ
    refine ⟨A, fun x hx => ?_⟩
    have hx1 : x ∈ L₁.polyhedron := carrier_sub hρ hx
    have := hA ⟨x, hx1⟩ hx
    rw [Ge x (l1.1.subset hx1)]; exact this
  obtain ⟨M₁, m1, m2, m3⟩ := exists_subdivision_mapsTo_simplices L₁ L1f FF hP.fin G L1a
    (fun x hx => hCFF x (L1p ▸ hx))
  set H : En n → En m := fun x => (ψ (G x)).1 with hH
  have M1a : ∀ ρ ∈ M₁.simplices, ∃ A : En n →ᵃ[ℝ] En m, ∀ x ∈ ρ.carrier, H x = A x := by
    intro ρ hρ
    obtain ⟨ρ', hρ', hs⟩ := m2.2 ρ hρ
    obtain ⟨A, hA⟩ := L1a ρ' hρ'
    obtain ⟨τ, hτ, hm⟩ := m3 ρ hρ
    obtain ⟨B, hB⟩ := hP.ψa τ hτ
    refine ⟨B.comp A, fun x hx => ?_⟩
    show (ψ (G x)).1 = B (A x)
    rw [hB _ (hm x hx), hA x (hs hx)]
  have M1p : M₁.polyhedron = σ.carrier := m2.1.trans L1p
  obtain ⟨M₂, k1, k2, k3⟩ := exists_subdivision_mapsTo_simplices M₁ m1 (starCx K₂ u) (starCx_fin K₂ u) H M1a
    (fun x hx => starCx_poly (hP.ψm _ (hCFF x (M1p ▸ hx))).1)
  refine ⟨Ψ, M₂, hmap, hbd, k1, k2.1.trans M1p, fun ρ hρ => ?_⟩
  obtain ⟨ρ', hρ', hs⟩ := k2.2 ρ hρ
  obtain ⟨A, hA⟩ := M1a ρ' hρ'
  obtain ⟨τ, ⟨ω, hω, -, hτω⟩, hm⟩ := k3 ρ hρ
  exact ⟨A, τ, K₂.face_closed hω hτω, fun p hp => ⟨hA p.1 (hs hp), hm p.1 hp⟩⟩

end Rado

end PartS3

section PartZ1
open Set Metric Topology Filter Moise

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Rado
variable {n m : ℕ} {K : EuclideanComplex n} {K₂ : EuclideanComplex m}

lemma pure2 (hK : IsTriangulatedManifold 2 K) {τ : Simplex n} (hτ : τ ∈ K.simplices) :
    ∃ σ ∈ K.simplices, σ.dim = 2 ∧ τ.IsFace σ := by
  classical
  have h2 := triangulated_manifold2_dim_le_two K hK τ hτ
  rcases (by omega : τ.dim = 2 ∨ τ.dim = 1 ∨ τ.dim = 0) with h | h | h
  · exact ⟨τ, hτ, h, Finset.Subset.refl _⟩
  · obtain ⟨σ, a, b, c⟩ := (triangulated_manifold2_edge_cofaces K hK hτ h).1
    exact ⟨σ, a, c, b⟩
  · have hc : τ.vertices.card = 1 := by have := τ.nonempty.card_pos; rw [Simplex.dim] at h; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hc
    have : Nonempty K.polyhedron := ⟨⟨v, carrier_sub hτ (BT.vmem (by rw [hv]; simp))⟩⟩
    obtain ⟨w, -, -, ⟨hne, e, he, hev⟩, -⟩ := two_edges hK (vtx_of hτ (show v ∈ τ.vertices by rw [hv]; simp))
    obtain ⟨σ, a, b, c⟩ := (triangulated_manifold2_edge_cofaces K hK he (by rw [Simplex.dim, hev, Finset.card_pair hne])).1
    refine ⟨σ, a, c, Finset.Subset.trans ?_ b⟩
    rw [hv, hev]; simp

lemma lebesgue_star (g : K.polyhedron ≃ₜ K₂.polyhedron) (τ : Simplex n) :
    ∃ l > 0, ∀ x : K.polyhedron, x.1 ∈ τ.carrier → ∃ u ∈ K₂.vertices, ∀ y : K.polyhedron, dist y.1 x.1 < l → g y ∈ Ost K₂ u := by
  have hc : IsCompact {p : K.polyhedron | p.1 ∈ τ.carrier ∩ K.polyhedron} := by
    rw [Subtype.isCompact_iff]
    have : Subtype.val '' {p : K.polyhedron | p.1 ∈ τ.carrier ∩ K.polyhedron} = τ.carrier ∩ K.polyhedron := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hx; exact ⟨⟨x, hx.2⟩, hx, rfl⟩
    rw [this]
    refine (carrier_compact τ).inter_right ?_
    have h2 : K.polyhedron = ⋃ σ : K.simplices, σ.1.carrier := by rw [EuclideanComplex.polyhedron, biUnion_eq_iUnion]
    rw [h2]
    exact K.locallyFinite.isClosed_iUnion fun σ => (carrier_compact σ.1).isClosed
  obtain ⟨l, hl, h⟩ := lebesgue_number_lemma_of_metric (c := fun u : K₂.vertices => g ⁻¹' Ost K₂ u.1) hc
    (fun u => (Ost_open K₂ u.1).preimage g.continuous) (by
      intro p _
      obtain ⟨u, hu, h⟩ := exists_star K₂ (g p)
      exact mem_iUnion.2 ⟨⟨u, hu⟩, h⟩)
  refine ⟨l, hl, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := h x ⟨hx, x.2⟩
  exact ⟨u.1, u.2, fun y hy => hu hy⟩

lemma nbr_fin (K : EuclideanComplex n) (τ : Simplex n) : {ω | ω ∈ K.simplices ∧ (ω.carrier ∩ τ.carrier).Nonempty}.Finite :=
  lf_compact K (carrier_compact τ)

/-- a subdivision whose second order stars are mapped into open stars -/
lemma fine_L (hK : IsTriangulatedManifold 2 K) (g : K.polyhedron ≃ₜ K₂.polyhedron) :
    ∃ L : EuclideanComplex n, L.IsSubdivision K ∧ ∀ σ ∈ L.simplices, ∃ u ∈ K₂.vertices, ∀ σ' ∈ L.simplices, ∀ σ'' ∈ L.simplices,
      (σ.carrier ∩ σ'.carrier).Nonempty → (σ'.carrier ∩ σ''.carrier).Nonempty → ∀ p : K.polyhedron, p.1 ∈ σ''.carrier → g p ∈ Ost K₂ u := by
  classical
  choose l hl hl' using lebesgue_star (K := K) (K₂ := K₂) g
  set N : Simplex n → Set (Simplex n) := fun τ => ⋃ τ' ∈ {ω | ω ∈ K.simplices ∧ (ω.carrier ∩ τ.carrier).Nonempty},
    {ω | ω ∈ K.simplices ∧ (ω.carrier ∩ τ'.carrier).Nonempty} with hN
  have hNf : ∀ τ, (N τ).Finite := fun τ => (nbr_fin K τ).biUnion fun τ' _ => nbr_fin K τ'
  set δ : Simplex n → ℝ := fun τ => sInf (insert 1 (l '' N τ)) / 3 with hδ
  have hfin : ∀ τ, (insert 1 (l '' N τ)).Finite := fun τ => ((hNf τ).image l).insert 1
  have hδp : ∀ τ, 0 < δ τ := by
    intro τ
    have h1 := (insert_nonempty 1 (l '' N τ)).csInf_mem (hfin τ)
    have : 0 < sInf (insert 1 (l '' N τ)) := by
      rcases h1 with h1 | ⟨ω, -, h1⟩
      · rw [h1]; exact one_pos
      · rw [← h1]; exact hl ω
    exact div_pos this (by norm_num)
  have hδl : ∀ τ, ∀ ω ∈ N τ, δ τ ≤ l ω / 3 := by
    intro τ ω hω
    have : sInf (insert 1 (l '' N τ)) ≤ l ω := csInf_le (hfin τ).bddBelow (Or.inr ⟨ω, hω, rfl⟩)
    simp only [hδ]; linarith
  obtain ⟨L, hL, hLd⟩ := exists_fine_subdivision K (triangulated_manifold2_dim_le_two K hK) δ fun τ _ => hδp τ
  refine ⟨L, hL, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hs⟩ := hL.2 σ hσ
  obtain ⟨x, hx⟩ := σ.nonempty
  have hxσ := BT.vmem hx
  obtain ⟨u, hu, hu'⟩ := hl' τ ⟨x, carrier_sub hτ (hs hxσ)⟩ (hs hxσ)
  refine ⟨u, hu, fun σ' hσ' σ'' hσ'' h1 h2 p hp => hu' p ?_⟩
  obtain ⟨τ', hτ', hs'⟩ := hL.2 σ' hσ'
  obtain ⟨τ'', hτ'', hs''⟩ := hL.2 σ'' hσ''
  obtain ⟨a, ha, ha'⟩ := h1
  obtain ⟨b, hb, hb'⟩ := h2
  have hne : ∀ ω : Simplex n, (ω.carrier ∩ ω.carrier).Nonempty := fun ω => by
    obtain ⟨y, hy⟩ := ω.nonempty; exact ⟨y, BT.vmem hy, BT.vmem hy⟩
  have d1 := (hLd σ hσ τ hτ hs a ha x hxσ).trans_le (hδl τ τ (mem_iUnion₂.2 ⟨τ, ⟨hτ, hne τ⟩, hτ, hne τ⟩))
  have d2 := (hLd σ' hσ' τ' hτ' hs' b hb a ha').trans_le (hδl τ' τ (mem_iUnion₂.2 ⟨τ', ⟨hτ', hne τ'⟩, hτ, ⟨a, hs ha, hs' ha'⟩⟩))
  have d3 := (hLd σ'' hσ'' τ'' hτ'' hs'' p.1 hp b hb').trans_le (hδl τ'' τ (mem_iUnion₂.2 ⟨τ', ⟨hτ', ⟨b, hs' hb, hs'' hb'⟩⟩, hτ, ⟨a, hs ha, hs' ha'⟩⟩))
  have t1 := dist_triangle p.1 b x
  have t2 := dist_triangle b a x
  show dist p.1 x < l τ
  linarith

/-- the main step for a fine triangulation -/
theorem straighten [Nonempty K.polyhedron] [Nonempty K₂.polyhedron] (hK : IsTriangulatedManifold 2 K) (hK₂ : IsTriangulatedManifold 2 K₂)
    (g : K.polyhedron ≃ₜ K₂.polyhedron)
    (hfine : ∀ σ ∈ K.simplices, ∃ u ∈ K₂.vertices, ∀ σ' ∈ K.simplices, ∀ σ'' ∈ K.simplices,
      (σ.carrier ∩ σ'.carrier).Nonempty → (σ'.carrier ∩ σ''.carrier).Nonempty → ∀ p : K.polyhedron, p.1 ∈ σ''.carrier → g p ∈ Ost K₂ u) :
    ∃ (f : K.polyhedron ≃ₜ K₂.polyhedron) (M : EuclideanComplex n), M.IsSubdivision K ∧ ∀ ρ ∈ M.simplices,
      (∃ A : En n →ᵃ[ℝ] En m, ∀ x : K.polyhedron, x.1 ∈ ρ.carrier → (f x).1 = A x.1) ∧
        ∃ τ ∈ K₂.simplices, ∀ x : K.polyhedron, x.1 ∈ ρ.carrier → (f x).1 ∈ τ.carrier := by
  classical
  obtain ⟨g₀, a1, a2⟩ := stage0 hK hK₂ g
  obtain ⟨g₁, b1, b2⟩ := stage1 hK hK₂ g₀ (by
    intro e he
    obtain ⟨u, hu, hu'⟩ := hfine e he
    refine ⟨u, hu, fun ω hω hne p hp => ?_⟩
    obtain ⟨x', h1, h2⟩ := a1 p
    obtain ⟨σ', hσ', h3, h4⟩ := h2 ω hω hp
    rw [h1]; exact hu' ω hω σ' hσ' hne h3 x' h4) a2
  let ι := {σ : Simplex n // σ ∈ K.simplices ∧ σ.dim = 2}
  have hloc : ∀ σ : ι, ∃ (θ : Q2 → K.polyhedron) (Ψ : K.polyhedron → K₂.polyhedron) (M : EuclideanComplex n), IsFace θ ∧
      Dk θ = {p | p.1 ∈ σ.1.carrier} ∧ Bl θ = {p | p.1 ∈ σ.1.carrier ∧ ∀ u ∈ σ.1.vertices, 0 < BT.bary σ.1 u p.1} ∧
      FMap θ (g₁ ∘ θ) Ψ ∧ (∀ x ∈ Sp θ, Ψ x = g₁ x) ∧
      M.IsFinite ∧ M.polyhedron = σ.1.carrier ∧ ∀ ρ ∈ M.simplices, ∃ A : En n →ᵃ[ℝ] En m, ∃ τ ∈ K₂.simplices,
        ∀ p : K.polyhedron, p.1 ∈ ρ.carrier → (Ψ p).1 = A p.1 ∧ (Ψ p).1 ∈ τ.carrier := by
    rintro ⟨σ, hσ, hd⟩
    obtain ⟨θ, c1, c2, c3⟩ := tri_face hK hσ hd
    obtain ⟨u, hu, hu'⟩ := hfine σ hσ
    obtain ⟨Ψ, M, d⟩ := stage2_local hK hK₂ g₁ b2 hσ hd hu (by
      intro p hp
      obtain ⟨x', h1, h2⟩ := b1 p
      obtain ⟨σ', hσ', h3, h4⟩ := h2 σ hσ hp
      obtain ⟨x'', h5, h6⟩ := a1 x'
      obtain ⟨σ'', hσ'', h7, h8⟩ := h6 σ' hσ' h4
      rw [h1, h5]; exact hu' σ' hσ' σ'' hσ'' h3 h7 x'' h8) c1 c2 c3
    exact ⟨θ, Ψ, M, c1, c2, c3, d⟩
  choose θ Ψ M c1 c2 c3 c4 c5 c6 c7 c8 using hloc
  obtain ⟨f, f1, -⟩ := glue_faces g₁ θ c1
    (lf_aux _ (fun σ => {τ | τ.1.IsFace σ}) (fun σ => (faces_fin σ).preimage Subtype.val_injective.injOn) (by
      intro σ y hy
      rw [c2 σ] at hy
      exact ⟨σ.1, σ.2.1, hy, Finset.Subset.refl _⟩))
    (by
      intro σ σ' hne
      rw [Set.disjoint_left]
      intro p hp hp'
      rw [c3 σ] at hp
      rw [c2 σ'] at hp'
      apply hne
      have hs : σ.1.vertices ⊆ σ'.1.vertices := fun u hu =>
        (Ost_of_pos σ.2.1 hu hp.1 (hp.2 u hu)) σ'.1 σ'.2.1 hp'
      have k1 := σ.2.2
      have k2 := σ'.2.2
      have k3 := σ.1.nonempty.card_pos
      have k4 := σ'.1.nonempty.card_pos
      rw [Simplex.dim] at k1 k2
      exact Subtype.ext (BT.sx_ext (Finset.eq_of_subset_of_card_le hs (by omega))))
    Ψ c4 c5
  let M' : Simplex n → EuclideanComplex n := fun σ => if h : σ ∈ K.simplices ∧ σ.dim = 2 then M ⟨σ, h⟩ else K
  have hM' : ∀ σ (h : σ ∈ K.simplices ∧ σ.dim = 2), M' σ = M ⟨σ, h⟩ := fun σ h => dif_pos h
  obtain ⟨K', e1, e2⟩ := assemble K (triangulated_manifold2_dim_le_two K hK) (fun τ hτ => pure2 hK hτ) M'
    (fun σ hσ hd => by rw [hM' σ ⟨hσ, hd⟩]; exact ⟨c6 _, c7 _⟩)
  refine ⟨f, K', e1, fun ρ hρ => ?_⟩
  obtain ⟨σ, hσ, hd, ρ', hρ', hs⟩ := e2 ρ hρ
  rw [hM' σ ⟨hσ, hd⟩] at hρ'
  obtain ⟨A, τ, hτ, h⟩ := c8 ⟨σ, hσ, hd⟩ ρ' hρ'
  have hfΨ : ∀ x : K.polyhedron, x.1 ∈ ρ.carrier → f x = Ψ ⟨σ, hσ, hd⟩ x := fun x hx => by
    refine f1 ⟨σ, hσ, hd⟩ x ?_
    rw [c2]
    show x.1 ∈ σ.carrier
    rw [← c7 ⟨σ, hσ, hd⟩]; exact carrier_sub hρ' (hs hx)
  exact ⟨⟨A, fun x hx => by rw [hfΨ x hx]; exact (h x (hs hx)).1⟩, τ, hτ, fun x hx => by rw [hfΨ x hx]; exact (h x (hs hx)).2⟩

theorem pw_affine (h₁ : IsTriangulatedManifold 2 K) (h₂ : IsTriangulatedManifold 2 K₂)
    (hhomeo : Nonempty (K.polyhedron ≃ₜ K₂.polyhedron)) :
    ∃ (f : K.polyhedron ≃ₜ K₂.polyhedron) (M : EuclideanComplex n), M.IsSubdivision K ∧ ∀ ρ ∈ M.simplices,
      (∃ A : En n →ᵃ[ℝ] En m, ∀ x : K.polyhedron, x.1 ∈ ρ.carrier → (f x).1 = A x.1) ∧
        ∃ τ ∈ K₂.simplices, ∀ x : K.polyhedron, x.1 ∈ ρ.carrier → (f x).1 ∈ τ.carrier := by
  obtain ⟨g⟩ := hhomeo
  rcases isEmpty_or_nonempty K.polyhedron with hE | hE
  · refine ⟨g, K, ⟨rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩⟩, fun ρ hρ => ?_⟩
    obtain ⟨v, hv⟩ := ρ.nonempty
    exact (hE.false ⟨v, carrier_sub hρ (BT.vmem hv)⟩).elim
  have hE₂ : Nonempty K₂.polyhedron := hE.map g
  obtain ⟨L, hL, hLf⟩ := fine_L h₁ g
  have hLm : IsTriangulatedManifold 2 L := by
    unfold IsTriangulatedManifold; rw [hL.1]; exact h₁
  let i : L.polyhedron ≃ₜ K.polyhedron := Homeomorph.setCongr hL.1
  have hi : ∀ x, (i x).1 = x.1 := fun x => rfl
  have hLn : Nonempty L.polyhedron := hE.map i.symm
  obtain ⟨f, M, hM, hf⟩ := straighten hLm h₂ (i.trans g) (by
    intro σ hσ
    obtain ⟨u, hu, hu'⟩ := hLf σ hσ
    exact ⟨u, hu, fun σ' hσ' σ'' hσ'' a b p hp => hu' σ' hσ' σ'' hσ'' a b (i p) hp⟩)
  refine ⟨i.symm.trans f, M, ⟨hM.1.trans hL.1, fun σ hσ => ?_⟩, fun ρ hρ => ?_⟩
  · obtain ⟨τ, hτ, h⟩ := hM.2 σ hσ
    obtain ⟨τ', hτ', h'⟩ := hL.2 τ hτ
    exact ⟨τ', hτ', h.trans h'⟩
  · obtain ⟨⟨A, hA⟩, τ, hτ, h⟩ := hf ρ hρ
    exact ⟨⟨A, fun x hx => hA (i.symm x) hx⟩, τ, hτ, fun x hx => h (i.symm x) hx⟩

end Rado

end PartZ1

section PartPLH

/-!
# Homeomorphic triangulated 2-manifolds are PL homeomorphic

By `homeomorph_2manifold_piecewise_affine` there are a homeomorphism `f` and a subdivision `M`
of `K₁` such that `f` is affine on each `ρ ∈ M` with `f(ρ)` inside a simplex of `K₂`. The image
simplices `f(ρ)` form a locally finite complex `K₂''` subdividing `K₂`, and `f` is simplicial
`M → K₂''`, so `f` is a PL homeomorphism.
-/

open Set

namespace MoisePLHExists

open Moise

abbrev En (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Affine independence of a finite set of points, in linear form -/

theorem indep_iff {m : ℕ} (S : Finset (En m)) :
    AffineIndependent ℝ (fun v : S => (v : En m)) ↔
      ∀ w : En m → ℝ, ∑ v ∈ S, w v = 0 → ∑ v ∈ S, w v • v = 0 → ∀ v ∈ S, w v = 0 := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro h w h0 h1 v hv
    have h0' : ∑ i : S, w i = 0 := by rw [Finset.sum_coe_sort S w]; exact h0
    have := h (fun i => w i) h0' (by
      rw [Finset.weightedVSub_eq_linear_combination _ h0',
        Finset.sum_coe_sort S (fun v => w v • v)]
      exact h1) ⟨v, hv⟩
    exact this
  · intro h w h0 h1 i
    set w' : En m → ℝ := fun v => if hv : v ∈ S then w ⟨v, hv⟩ else 0 with hw'def
    have hw : ∀ i : S, w' i = w i := fun i => by simp [w', i.2]
    have e0 : ∑ v ∈ S, w' v = 0 := by
      rw [← Finset.sum_coe_sort S w']
      simpa [hw] using h0
    have e1 : ∑ v ∈ S, w' v • v = 0 := by
      rw [← Finset.sum_coe_sort S (fun v => w' v • v)]
      rw [Finset.weightedVSub_eq_linear_combination _ h0] at h1
      simpa [hw] using h1
    have := h w' e0 e1 i i.2
    rwa [hw] at this

theorem affine_lin {m n : ℕ} (A : En m →ᵃ[ℝ] En n) (S : Finset (En m)) (c : En m → ℝ)
    (hc : ∑ v ∈ S, c v = 0) : A.linear (∑ v ∈ S, c v • v) = ∑ v ∈ S, c v • A v := by
  have hA : ∀ v, A v = A.linear v + A 0 := fun v => by
    have := A.map_vadd 0 v
    simpa using this
  rw [map_sum]
  have h : ∀ v ∈ S, A.linear (c v • v) = c v • A v - c v • A 0 := by
    intro v _
    rw [map_smul, hA v, smul_add, add_sub_cancel_right]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, zero_smul, sub_zero]

/-- The image of an affinely independent set under an affine map injective on its convex hull
is affinely independent. -/
theorem image_indep {m n : ℕ} (S : Finset (En m))
    (hS : AffineIndependent ℝ (fun v : S => (v : En m)))
    (A : En m →ᵃ[ℝ] En n) (hA : InjOn A (convexHull ℝ (S : Set (En m)))) :
    AffineIndependent ℝ (fun v : S.image A => (v : En n)) := by
  have hAS : InjOn A S := hA.mono (subset_convexHull ℝ _)
  rw [indep_iff] at hS ⊢
  intro w h0 h1
  rw [Finset.sum_image hAS] at h0
  rw [Finset.sum_image hAS] at h1
  set d : En m → ℝ := fun v => w (A v) with hddef
  have hlin : A.linear (∑ v ∈ S, d v • v) = 0 := by rw [affine_lin A S d h0]; exact h1
  have hd : ∀ v ∈ S, d v = 0 := by
    apply hS d h0
    set P : En m → ℝ := fun v => max (d v) 0 with hP
    set N : En m → ℝ := fun v => max (-d v) 0 with hN
    have hPN : ∀ v, d v = P v - N v := fun v => (max_zero_sub_eq_self (d v)).symm
    have hP0 : ∀ v ∈ S, 0 ≤ P v := fun v _ => le_max_right _ _
    have hN0 : ∀ v ∈ S, 0 ≤ N v := fun v _ => le_max_right _ _
    have hsum : ∑ v ∈ S, P v = ∑ v ∈ S, N v := by
      have : ∑ v ∈ S, (P v - N v) = 0 := by rw [← h0]; exact Finset.sum_congr rfl fun v _ => (hPN v).symm
      rw [Finset.sum_sub_distrib] at this
      linarith
    by_cases hs : ∑ v ∈ S, P v = 0
    · have hPz := (Finset.sum_eq_zero_iff_of_nonneg hP0).mp hs
      have hNz := (Finset.sum_eq_zero_iff_of_nonneg hN0).mp (hsum ▸ hs)
      exact Finset.sum_eq_zero fun v hv => by rw [hPN v, hPz v hv, hNz v hv]; simp
    · have hpos : 0 < ∑ v ∈ S, P v := lt_of_le_of_ne (Finset.sum_nonneg hP0) (Ne.symm hs)
      have hposN : 0 < ∑ v ∈ S, N v := hsum ▸ hpos
      have hx := S.centerMass_mem_convexHull hP0 hpos (z := id) (fun v hv => Finset.mem_coe.mpr hv)
      have hy := S.centerMass_mem_convexHull hN0 hposN (z := id) (fun v hv => Finset.mem_coe.mpr hv)
      have hdiff : S.centerMass P id - S.centerMass N id =
          (∑ v ∈ S, P v)⁻¹ • ∑ v ∈ S, d v • v := by
        rw [Finset.centerMass, Finset.centerMass, ← hsum, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [id, ← sub_smul, ← hPN]
      have hxy : S.centerMass P id = S.centerMass N id := by
        apply hA hx hy
        rw [← vsub_eq_zero_iff_eq, ← AffineMap.linearMap_vsub, vsub_eq_sub, hdiff, map_smul,
          hlin, smul_zero]
      rw [← sub_eq_zero, hdiff, smul_eq_zero] at hxy
      rcases hxy with h | h
      · exact absurd (inv_eq_zero.mp h) hs
      · exact h
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact hd v hv

theorem sx_ext {m : ℕ} {σ τ : Simplex m} (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ; cases τ; cases h; rfl

theorem carrier_isCompact {m : ℕ} (σ : Simplex m) : IsCompact σ.carrier :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) σ.vertices.finite_toSet

/-- An affinely independent finite set: any vertex assignment extends to an affine map. -/
lemma exists_affine_extend {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (S : Finset E) (hS : AffineIndependent ℝ (fun v : S => (v : E)))
    (g : E → F) : ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ S, A v = g v := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨AffineMap.const ℝ E (0 : F), by simp⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨v₀, hv₀⟩ : S)).1 hS
  set f := fun i : {x : S // x ≠ ⟨v₀, hv₀⟩} => ((i.1 : E) -ᵥ v₀ : E) with hf
  have hW : LinearIndepOn ℝ id (range f) := (linearIndepOn_id_range_iff hli.injective).2 hli
  let B := Module.Basis.extend hW
  let L : E →ₗ[ℝ] F :=
    B.constr ℝ (fun i => if (i : E) ∈ range f then g (i + v₀) - g v₀ else 0)
  refine ⟨⟨fun x => L (x - v₀) + g v₀, L, fun p v => ?_⟩, fun v hv => ?_⟩
  · show L (v + p - v₀) + g v₀ = L v + (L (p - v₀) + g v₀)
    rw [add_sub_assoc, map_add]
    abel
  · show L (v - v₀) + g v₀ = g v
    by_cases hvv : v = v₀
    · subst hvv; simp
    have hmem : v - v₀ ∈ range f := ⟨⟨⟨v, hv⟩, fun h => hvv (congrArg Subtype.val h)⟩, rfl⟩
    have hB : B ⟨v - v₀, Module.Basis.subset_extend hW hmem⟩ = v - v₀ := by simp [B]
    rw [← hB, Module.Basis.constr_basis]
    simp [hmem]


theorem polyhedron_isClosed {m : ℕ} (K : EuclideanComplex m) : IsClosed K.polyhedron := by
  have : K.polyhedron = ⋃ σ : K.simplices, σ.1.carrier := by
    rw [EuclideanComplex.polyhedron, biUnion_eq_iUnion]
  rw [this]
  exact K.locallyFinite.isClosed_iUnion fun σ => (carrier_isCompact σ.1).isClosed

end MoisePLHExists

open MoisePLHExists in
theorem hv_plh_exists {n m : ℕ}
    (K₁ : Moise.EuclideanComplex n) (K₂ : Moise.EuclideanComplex m)
    (hm₁ : Moise.IsTriangulatedManifold 2 K₁) (hm₂ : Moise.IsTriangulatedManifold 2 K₂)
    (hhomeo : Nonempty (K₁.polyhedron ≃ₜ K₂.polyhedron)) :
    ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron, Moise.IsPLHomeomorph K₁ K₂ f := by
  classical
  obtain ⟨f, K₁', h₁, hρM⟩ := Rado.pw_affine (K := K₁) (K₂ := K₂) hm₁ hm₂ hhomeo
  let F : En n → En m := fun x => if hx : x ∈ K₁.polyhedron then (f ⟨x, hx⟩).1 else 0
  have hFf : ∀ x (hx : x ∈ K₁.polyhedron), F x = (f ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have hsubK : ∀ ρ ∈ K₁'.simplices, ρ.carrier ⊆ K₁.polyhedron := fun ρ hρ x hx => by
    rw [← h₁.1]; exact mem_iUnion₂.mpr ⟨ρ, hρ, hx⟩
  have hinj : InjOn F K₁.polyhedron := fun x hx y hy hxy => by
    rw [hFf x hx, hFf y hy] at hxy
    exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
  have hvc : ∀ (ρ : Moise.Simplex n) {v}, v ∈ ρ.vertices → v ∈ ρ.carrier :=
    fun ρ v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
  have hA0 : ∀ ρ ∈ K₁'.simplices, ∃ A : En n →ᵃ[ℝ] En m,
      (∃ τ' ∈ K₂.simplices, ∀ x ∈ ρ.carrier, F x ∈ τ'.carrier) ∧
        ∀ x ∈ ρ.carrier, F x = A x := by
    intro ρ hρ
    obtain ⟨⟨A, hA⟩, τ', hτ', hin⟩ := hρM ρ hρ
    refine ⟨A, ⟨τ', hτ', fun x hxρ => ?_⟩, fun x hxρ => ?_⟩
    · rw [hFf x (hsubK ρ hρ hxρ)]; exact hin ⟨x, hsubK ρ hρ hxρ⟩ hxρ
    · rw [hFf x (hsubK ρ hρ hxρ)]; exact hA ⟨x, hsubK ρ hρ hxρ⟩ hxρ
  choose A hAτ hA using hA0
  -- the image simplices
  have himg : ∀ ρ ∈ K₁'.simplices, ∃ τ : Moise.Simplex m, τ.vertices = ρ.vertices.image F := by
    intro ρ hρ
    have hinjA : InjOn (A ρ hρ) (convexHull ℝ (ρ.vertices : Set (En n))) := by
      intro x hx y hy hxy
      apply hinj (hsubK ρ hρ hx) (hsubK ρ hρ hy)
      rw [hA ρ hρ x hx, hA ρ hρ y hy, hxy]
    have heq : ρ.vertices.image F = ρ.vertices.image (A ρ hρ) :=
      Finset.image_congr fun v hv => hA ρ hρ v (hvc ρ hv)
    exact ⟨⟨ρ.vertices.image F, ρ.nonempty.image _,
      heq ▸ image_indep _ ρ.affineIndep _ hinjA⟩, rfl⟩
  have hcarrA : ∀ ρ (hρ : ρ ∈ K₁'.simplices), F '' ρ.carrier = A ρ hρ '' ρ.carrier :=
    fun ρ hρ => Set.image_congr fun x hx => hA ρ hρ x hx
  have hcarr : ∀ ρ ∈ K₁'.simplices, ∀ τ : Moise.Simplex m, τ.vertices = ρ.vertices.image F →
      τ.carrier = F '' ρ.carrier := by
    intro ρ hρ τ hτ
    have h2 : F '' (ρ.vertices : Set (En n)) = A ρ hρ '' (ρ.vertices : Set (En n)) :=
      Set.image_congr fun x hx => hA ρ hρ x (hvc ρ hx)
    rw [hcarrA ρ hρ]
    unfold Moise.Simplex.carrier
    rw [AffineMap.image_convexHull, ← h2, hτ, Finset.coe_image]
  have hrange : ∀ ρ ∈ K₁'.simplices, F '' ρ.carrier ⊆ K₂.polyhedron := by
    rintro ρ hρ _ ⟨x, hx, rfl⟩
    rw [hFf x (hsubK ρ hρ hx)]
    exact Subtype.property _
  set Ssimp : Set (Moise.Simplex m) :=
    {τ | ∃ ρ ∈ K₁'.simplices, τ.vertices = ρ.vertices.image F} with hSsimp
  have hSsub : ∀ τ ∈ Ssimp, τ.carrier ⊆ K₂.polyhedron := by
    rintro τ ⟨ρ, hρ, hτ⟩
    rw [hcarr ρ hρ τ hτ]; exact hrange ρ hρ
  have hK₂closed := polyhedron_isClosed K₂
  let K₂'' : Moise.EuclideanComplex m :=
    { simplices := Ssimp
      locallyFinite := by
        intro y
        by_cases hy : y ∈ K₂.polyhedron
        · set x := f.symm ⟨y, hy⟩ with hxdef
          have hx1 : x.1 ∈ K₁'.polyhedron := h₁.1.symm.subset x.2
          obtain ⟨W, hW, hWfin⟩ := K₁'.locallyFinite x.1
          have hopen : IsOpen ((fun z : K₂.polyhedron => (f.symm z).1) ⁻¹' interior W) :=
            (continuous_subtype_val.comp f.symm.continuous).isOpen_preimage _ isOpen_interior
          obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hopen
          refine ⟨V, hVo.mem_nhds ?_, ?_⟩
          · have : (⟨y, hy⟩ : K₂.polyhedron) ∈ Subtype.val ⁻¹' V := by
              rw [hVeq]
              exact mem_interior_iff_mem_nhds.mpr hW
            exact this
          · set T := {σ : K₁'.simplices | (σ.1.carrier ∩ W).Nonempty} with hT
            refine Set.Finite.of_finite_image (f := fun τ : Ssimp => τ.1.vertices) ?_
              (fun τ _ τ' _ h => Subtype.ext (sx_ext h))
            refine (hWfin.image fun σ : K₁'.simplices => σ.1.vertices.image F).subset ?_
            rintro _ ⟨⟨τ, ρ, hρ, hτ⟩, ⟨z, hzτ, hzV⟩, rfl⟩
            refine ⟨⟨ρ, hρ⟩, ?_, hτ.symm⟩
            have hzτ' : z ∈ τ.carrier := hzτ
            rw [hcarr ρ hρ τ hτ] at hzτ'
            obtain ⟨x', hx'ρ, rfl⟩ := hzτ'
            have hx'K : x' ∈ K₁.polyhedron := hsubK ρ hρ hx'ρ
            have hzK : F x' ∈ K₂.polyhedron := hrange ρ hρ ⟨x', hx'ρ, rfl⟩
            have hmem : (⟨F x', hzK⟩ : K₂.polyhedron) ∈ Subtype.val ⁻¹' V := hzV
            rw [hVeq] at hmem
            have hfx : f ⟨x', hx'K⟩ = ⟨F x', hzK⟩ := Subtype.ext (hFf x' hx'K).symm
            have : f.symm ⟨F x', hzK⟩ = ⟨x', hx'K⟩ := by rw [← hfx, f.symm_apply_apply]
            have hx'W : x' ∈ interior W := by
              have := hmem
              simp only [mem_preimage] at this
              rwa [‹f.symm ⟨F x', hzK⟩ = ⟨x', hx'K⟩›] at this
            exact ⟨x', hx'ρ, interior_subset hx'W⟩
        · refine ⟨K₂.polyhedronᶜ, hK₂closed.isOpen_compl.mem_nhds hy, ?_⟩
          refine Set.finite_empty.subset ?_
          rintro ⟨τ, hτ⟩ ⟨z, hz1, hz2⟩
          exact absurd (hSsub τ hτ hz1) hz2
      face_closed := by
        rintro τ τ' ⟨ρ, hρ, hτv⟩ hface
        set Vs := ρ.vertices.filter (fun v => F v ∈ τ'.vertices) with hVs
        have hVsub : Vs ⊆ ρ.vertices := Finset.filter_subset _ _
        have hVne : Vs.Nonempty := by
          obtain ⟨u, hu⟩ := τ'.nonempty
          have := hface hu
          rw [hτv, Finset.mem_image] at this
          obtain ⟨v, hv, rfl⟩ := this
          exact ⟨v, Finset.mem_filter.mpr ⟨hv, hu⟩⟩
        let ρ' : Moise.Simplex n := ⟨Vs, hVne, ρ.affineIndep.mono
          (s := (Vs : Set (En n))) (t := (ρ.vertices : Set (En n))) (Finset.coe_subset.mpr hVsub)⟩
        refine ⟨ρ', K₁'.face_closed hρ hVsub, ?_⟩
        ext u
        constructor
        · intro hu
          have := hface hu
          rw [hτv, Finset.mem_image] at this
          obtain ⟨v, hv, rfl⟩ := this
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hu⟩, rfl⟩
        · intro hu
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          exact (Finset.mem_filter.mp hv).2
      inter_face := by
        rintro τ₁ τ₂ ⟨ρ₁, hρ₁, h₁'⟩ ⟨ρ₂, hρ₂, h₂'⟩ hne
        have hint : τ₁.carrier ∩ τ₂.carrier = F '' (ρ₁.carrier ∩ ρ₂.carrier) := by
          rw [hcarr ρ₁ hρ₁ τ₁ h₁', hcarr ρ₂ hρ₂ τ₂ h₂']
          exact (hinj.mono (union_subset (hsubK ρ₁ hρ₁) (hsubK ρ₂ hρ₂))).image_inter
            subset_union_left subset_union_right |>.symm
        rw [hint] at hne
        obtain ⟨θ, hθ, hθ₁, hθ₂, hθc⟩ := K₁'.inter_face hρ₁ hρ₂ (Set.image_nonempty.mp hne)
        obtain ⟨τ, hτ⟩ := himg θ hθ
        refine ⟨τ, ⟨θ, hθ, hτ⟩, ?_, ?_, ?_⟩
        · show τ.vertices ⊆ τ₁.vertices
          rw [hτ, h₁']; exact Finset.image_subset_image hθ₁
        · show τ.vertices ⊆ τ₂.vertices
          rw [hτ, h₂']; exact Finset.image_subset_image hθ₂
        · rw [hint, hcarr θ hθ τ hτ, hθc] }
  have hpoly : K₂''.polyhedron = K₂.polyhedron := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.mp hy
      exact hSsub τ hτ hyτ
    · intro y hy
      set x := f.symm ⟨y, hy⟩
      have hx1 : x.1 ∈ K₁'.polyhedron := h₁.1.symm.subset x.2
      obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.mp hx1
      obtain ⟨τ, hτ⟩ := himg ρ hρ
      refine mem_iUnion₂.mpr ⟨τ, ⟨ρ, hρ, hτ⟩, ?_⟩
      rw [hcarr ρ hρ τ hτ]
      refine ⟨x.1, hxρ, ?_⟩
      rw [hFf x.1 x.2]
      show (f x).1 = y
      rw [f.apply_symm_apply]
  have hsubd : K₂''.IsSubdivision K₂ := by
    refine ⟨hpoly, ?_⟩
    rintro τ ⟨ρ, hρ, hτ⟩
    obtain ⟨τ', hτ', hin⟩ := hAτ ρ hρ
    refine ⟨τ', hτ', ?_⟩
    rw [hcarr ρ hρ τ hτ]
    rintro _ ⟨x, hx, rfl⟩
    exact hin x hx
  refine ⟨f, f.continuous, K₁', K₂'', h₁, hsubd, ?_⟩
  intro ρ hρ
  obtain ⟨τ, hτ⟩ := himg ρ hρ
  refine ⟨τ, ⟨ρ, hρ, hτ⟩, A ρ hρ, fun v hv => ?_, fun x hx => ?_⟩
  · rw [← hA ρ hρ v (hvc ρ hv), hτ]; exact Finset.mem_image_of_mem F hv
  · show (f ⟨x.1, h₁.1.subset x.2⟩).1 = A ρ hρ x.1
    rw [← hFf x.1 (h₁.1.subset x.2)]
    exact hA ρ hρ x.1 hx

end PartPLH

open Moise in
theorem solution {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : IsTriangulatedManifold 2 K₁) (h₂ : IsTriangulatedManifold 2 K₂)
    (hhomeo : Nonempty (K₁.polyhedron ≃ₜ K₂.polyhedron)) :
    IsCombinatoriallyEquivalent K₁ K₂ := by
  obtain ⟨f, hf⟩ := hv_plh_exists K₁ K₂ h₁ h₂ hhomeo
  exact combEquiv_of_plHomeomorph K₁ K₂ f hf
