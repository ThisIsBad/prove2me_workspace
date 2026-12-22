import Mathlib
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Theorems.Thm_Moise_pl_approx_1complex_plane_finite
import Theorems.Thm_Moise_injective_pl_image
import Theorems.Thm_Moise_isPLMap_of_affine_on_subdivision_finite
import Theorems.Thm_Moise_plHomeomorph_simplex2_boundary_extends
import Theorems.Thm_Moise_exists_subdivision_mapsTo_simplices
import Theorems.Thm_Moise_common_subdivision_of_eq_polyhedron
import Theorems.Thm_Moise_exists_subdivision_mesh_lt
import Theorems.Thm_Moise_isPLHomeomorph_symm
import Theorems.Thm_Moise_subdivision_isFinite
import Theorems.Thm_Moise_jordan_curve_two_components
import Theorems.Thm_Moise_polygonal_schoenflies_2d_disk

open Set Module Moise

namespace M7

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma mem_carrier {n : ℕ} (σ : Simplex n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ σ.carrier ↔ ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v ∈ σ.vertices, 0 ≤ w v) ∧
      ∑ v ∈ σ.vertices, w v = 1 ∧ ∑ v ∈ σ.vertices, w v • v = x := by
  unfold Simplex.carrier
  exact Finset.mem_convexHull' (R := ℝ) (s := σ.vertices)

lemma simplex_ext {n : ℕ} {σ τ : Simplex n} (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ; cases τ; cases h; rfl

lemma mem_poly {n : ℕ} {K : EuclideanComplex n} {x : E n} :
    x ∈ K.polyhedron ↔ ∃ σ ∈ K.simplices, x ∈ σ.carrier := by
  simp [EuclideanComplex.polyhedron]

lemma carrier_sub {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n} (hσ : σ ∈ K.simplices) :
    σ.carrier ⊆ K.polyhedron := fun _ hx => mem_poly.2 ⟨σ, hσ, hx⟩

lemma carrier_compact {n : ℕ} (σ : Simplex n) : IsCompact σ.carrier :=
  (Finset.finite_toSet σ.vertices).isCompact_convexHull ℝ

lemma poly_compact {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) : IsCompact K.polyhedron :=
  hK.isCompact_biUnion fun σ _ => carrier_compact σ

lemma face_carrier {n : ℕ} {σ τ : Simplex n} (h : τ.IsFace σ) : τ.carrier ⊆ σ.carrier :=
  convexHull_mono (by exact_mod_cast h)

lemma vertex_mem {n : ℕ} {σ : Simplex n} {v : E n} (h : v ∈ σ.vertices) : v ∈ σ.carrier :=
  subset_convexHull ℝ _ (by exact_mod_cast h)

lemma carrier_nonempty {n : ℕ} (σ : Simplex n) : σ.carrier.Nonempty :=
  let ⟨v, hv⟩ := σ.nonempty; ⟨v, vertex_mem hv⟩

lemma fin_of_compact {n : ℕ} (K : EuclideanComplex n) (hK : IsCompact K.polyhedron) : K.IsFinite := by
  have := K.locallyFinite.finite_nonempty_inter_compact hK
  have h2 : {σ : K.simplices | (σ.1.carrier ∩ K.polyhedron).Nonempty} = Set.univ := by
    ext σ; simp only [mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨x, hx⟩ := carrier_nonempty σ.1
    exact ⟨x, hx, carrier_sub K σ.2 hx⟩
  rw [h2] at this
  exact Set.finite_univ_iff.1 this

def AffOn {n m : ℕ} (F : E n → E m) (S : Set (E n)) : Prop :=
  ∃ A : E n →ᵃ[ℝ] E m, ∀ x ∈ S, F x = A x

def PA {n m : ℕ} (S : Set (E n)) (F : E n → E m) : Prop :=
  ∃ L : EuclideanComplex n, L.IsFinite ∧ L.polyhedron = S ∧ ∀ ρ ∈ L.simplices, AffOn F ρ.carrier

lemma AffOn.mono {n m : ℕ} {F : E n → E m} {S T : Set (E n)} (h : AffOn F T) (hs : S ⊆ T) : AffOn F S :=
  let ⟨A, hA⟩ := h; ⟨A, fun x hx => hA x (hs hx)⟩

lemma sub_trans {n : ℕ} {K L M : EuclideanComplex n} (h1 : K.IsSubdivision L) (h2 : L.IsSubdivision M) :
    K.IsSubdivision M := by
  refine ⟨h1.1.trans h2.1, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, h⟩ := h1.2 σ hσ
  obtain ⟨ρ, hρ, h'⟩ := h2.2 τ hτ
  exact ⟨ρ, hρ, h.trans h'⟩

lemma sub_refl {n : ℕ} (K : EuclideanComplex n) : K.IsSubdivision K := ⟨rfl, fun σ h => ⟨σ, h, Subset.rfl⟩⟩

lemma PA.congr {n m : ℕ} {S : Set (E n)} {F G : E n → E m} (h : PA S F) (hG : ∀ x ∈ S, G x = F x) : PA S G := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, h1, h2, fun ρ hρ => ?_⟩
  obtain ⟨A, hA⟩ := h3 ρ hρ
  exact ⟨A, fun x hx => by rw [hG x (h2 ▸ carrier_sub L hρ hx), hA x hx]⟩

lemma PA.sub {n m : ℕ} {S : Set (E n)} {F : E n → E m} (h : PA S F) (K : EuclideanComplex n) (hK : K.IsFinite)
    (hs : K.polyhedron ⊆ S) :
    ∃ M : EuclideanComplex n, M.IsFinite ∧ M.IsSubdivision K ∧ ∀ ρ ∈ M.simplices, AffOn F ρ.carrier := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨M, m1, m2, m3⟩ := Moise.exists_subdivision_mapsTo_simplices K hK L h1 id
    (fun σ _ => ⟨AffineMap.id ℝ _, fun x _ => rfl⟩) (fun x hx => h2 ▸ hs hx)
  refine ⟨M, m1, m2, fun ρ hρ => ?_⟩
  obtain ⟨τ, hτ, h⟩ := m3 ρ hρ
  exact (h3 τ hτ).mono h

lemma PA.mono {n m : ℕ} {S : Set (E n)} {F : E n → E m} (h : PA S F) (K : EuclideanComplex n) (hK : K.IsFinite)
    (hs : K.polyhedron ⊆ S) : PA K.polyhedron F := by
  obtain ⟨M, h1, h2, h3⟩ := h.sub K hK hs
  exact ⟨M, h1, h2.1, h3⟩

lemma PA.comp {n m k : ℕ} {S : Set (E n)} {T : Set (E m)} {F : E n → E m} {G : E m → E k}
    (h : PA S F) (hG : PA T G) (hm : MapsTo F S T) : PA S (G ∘ F) := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', k1, k2, k3⟩ := hG
  obtain ⟨M, m1, m2, m3⟩ := Moise.exists_subdivision_mapsTo_simplices L h1 L' k1 F
    h3 (fun x hx => k2 ▸ hm (h2 ▸ hx))
  refine ⟨M, m1, m2.1.trans h2, fun ρ hρ => ?_⟩
  obtain ⟨τ, hτ, h⟩ := m3 ρ hρ
  obtain ⟨σ, hσ, h'⟩ := m2.2 ρ hρ
  obtain ⟨A, hA⟩ := h3 σ hσ
  obtain ⟨B, hB⟩ := k3 τ hτ
  exact ⟨B.comp A, fun x hx => by
    simp only [Function.comp, AffineMap.comp_apply]
    rw [hB _ (h x hx), hA _ (h' hx)]⟩

lemma pa_of_pl {n m : ℕ} {K₁ : EuclideanComplex n} {K₂ : EuclideanComplex m} (hK : K₁.IsFinite)
    {f : K₁.polyhedron → K₂.polyhedron} (hf : IsPLMap K₁ K₂ f) (F : E n → E m)
    (hF : ∀ x : K₁.polyhedron, F x.1 = (f x).1) : PA K₁.polyhedron F := by
  obtain ⟨_, K, K', h1, h2, h3⟩ := hf
  refine ⟨K, Moise.subdivision_isFinite K K₁ hK h1, h1.1, fun ρ hρ => ?_⟩
  obtain ⟨τ, _, A, _, hA⟩ := h3 ρ hρ
  refine ⟨A, fun x hx => ?_⟩
  have hx' := carrier_sub K hρ hx
  rw [← hA ⟨x, hx'⟩ hx]
  exact hF ⟨x, h1.1 ▸ hx'⟩

lemma pl_of_pa {n m : ℕ} {K₁ : EuclideanComplex n} {K₂ : EuclideanComplex m} (hK : K₁.IsFinite) (hK₂ : K₂.IsFinite)
    {f : K₁.polyhedron → K₂.polyhedron} (hc : Continuous f) {F : E n → E m} (h : PA K₁.polyhedron F)
    (hF : ∀ x : K₁.polyhedron, F x.1 = (f x).1) : IsPLMap K₁ K₂ f := by
  obtain ⟨M, h1, h2, h3⟩ := h.sub K₁ hK Subset.rfl
  refine Moise.isPLMap_of_affine_on_subdivision_finite K₁ K₂ hK hK₂ f hc M h2 fun ρ hρ => ?_
  obtain ⟨A, hA⟩ := h3 ρ hρ
  exact ⟨A, fun x hx => by rw [← hF, hA _ hx]⟩

open Classical in
noncomputable def ext {n m : ℕ} {S : Set (E n)} {T : Set (E m)} (f : S → T) (x : E n) : E m :=
  if h : x ∈ S then (f ⟨x, h⟩).1 else 0

lemma ext_eq {n m : ℕ} {S : Set (E n)} {T : Set (E m)} (f : S → T) (x : S) : ext f x.1 = (f x).1 := by
  simp [ext]

lemma ext_eq' {n m : ℕ} {S : Set (E n)} {T : Set (E m)} (f : S → T) {x : E n} (h : x ∈ S) : ext f x = (f ⟨x, h⟩).1 := by
  simp [ext, h]

/-- injective PA maps give complexes and PL homeomorphisms -/
lemma PA.image {n m : ℕ} {S : Set (E n)} {F : E n → E m} (h : PA S F) (K : EuclideanComplex n) (hK : K.IsFinite)
    (hs : K.polyhedron ⊆ S) (hi : InjOn F K.polyhedron) :
    ∃ (K₂ : EuclideanComplex m) (f : K.polyhedron ≃ₜ K₂.polyhedron),
      K₂.IsFinite ∧ IsPLHomeomorph K K₂ f ∧ (∀ x : K.polyhedron, (f x).1 = F x.1) ∧ K₂.polyhedron = F '' K.polyhedron := by
  obtain ⟨M, h1, h2, h3⟩ := h.sub K hK hs
  obtain ⟨K₂, f, a, b, c⟩ := Moise.injective_pl_image K hK M h2 F h3 hi
  refine ⟨K₂, f, a, b, c, ?_⟩
  ext y; constructor
  · intro hy
    refine ⟨(f.symm ⟨y, hy⟩).1, (f.symm ⟨y, hy⟩).2, ?_⟩
    rw [← c]; simp
  · rintro ⟨x, hx, rfl⟩
    rw [← c ⟨x, hx⟩]; exact (f _).2

lemma PA.inv {n m : ℕ} {S : Set (E n)} {F : E n → E m} (h : PA S F) (hi : InjOn F S) {G : E m → E n}
    (hG : ∀ x ∈ S, G (F x) = x) : PA (F '' S) G := by
  have h0 := h
  obtain ⟨L, h1, rfl, h3⟩ := h
  obtain ⟨K₂, f, a, b, c, d⟩ := h0.image L h1 Subset.rfl hi
  rw [← d]
  refine pa_of_pl a (Moise.isPLHomeomorph_symm _ _ f b) G fun x => ?_
  have := hG (f.symm x).1 (f.symm x).2
  rw [← c] at this; simpa using this

lemma PA.continuousOn {n m : ℕ} {S : Set (E n)} {F : E n → E m} (h : PA S F) : ContinuousOn F S := by
  obtain ⟨L, h1, rfl, h3⟩ := h
  have : Finite L.simplices := h1
  have := LocallyFinite.continuousOn_iUnion (f := fun σ : L.simplices => σ.1.carrier) (g := F)
    (locallyFinite_of_finite _) (fun σ => (carrier_compact _).isClosed) (fun σ => by
      obtain ⟨A, hA⟩ := h3 σ.1 σ.2
      exact (A.continuous_of_finiteDimensional.continuousOn).congr hA)
  refine this.mono ?_
  intro x hx
  obtain ⟨σ, hσ, hx⟩ := mem_poly.1 hx
  exact mem_iUnion.2 ⟨⟨σ, hσ⟩, hx⟩

/-- affine map with prescribed vertex values -/
lemma exists_aff {n m : ℕ} (σ : Simplex n) (r : E n → E m) :
    ∃ A : E n →ᵃ[ℝ] E m, ∀ v ∈ σ.vertices, A v = r v := by
  classical
  obtain ⟨p, hp⟩ := σ.nonempty
  have hl := (affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨p, hp⟩ : σ.vertices)).1 σ.affineIndep
  let b := Basis.extend hl.linearIndepOn_id
  let c : _ → E m := fun x => r ((x : E n) + p) - r p
  let T : E n →ₗ[ℝ] E m := b.constr ℝ (fun x => c x.1)
  refine ⟨(T.toAffineMap.comp (AffineMap.id ℝ (E n) - AffineMap.const ℝ _ p)) + AffineMap.const ℝ _ (r p), fun v hv => ?_⟩
  by_cases hvp : v = p
  · subst hvp; simp
  · have hmem : v - p ∈ hl.linearIndepOn_id.extend (subset_univ _) := by
      apply hl.linearIndepOn_id.subset_extend
      exact ⟨⟨⟨v, hv⟩, by simpa [Subtype.ext_iff] using hvp⟩, by simp⟩
    have h1 : T (v - p) = c (v - p) := by
      have := b.constr_basis ℝ (fun x => c x.1) ⟨v - p, hmem⟩
      rwa [show b ⟨v - p, hmem⟩ = v - p from Basis.extend_apply_self _ _] at this
    have : T v - T p = r v - r p := by rw [← map_sub, h1]; simp [c]
    simp [this]

lemma aff_eq {n m : ℕ} (σ : Simplex n) {A B : E n →ᵃ[ℝ] E m} (h : ∀ v ∈ σ.vertices, A v = B v) :
    ∀ x ∈ σ.carrier, A x = B x := by
  intro x hx
  have : Set.EqOn A B (affineSpan ℝ (σ.vertices : Set (E n))) := by
    exact AffineMap.eqOn_affineSpan fun v hv => h v hv
  exact this (convexHull_subset_affineSpan _ hx)

lemma simp_ext {n m : ℕ} (K : EuclideanComplex n) (r : E n → E m) :
    ∃ F : E n → E m, ∀ ρ ∈ K.simplices, ∃ A : E n →ᵃ[ℝ] E m, (∀ v ∈ ρ.vertices, A v = r v) ∧
      ∀ x ∈ ρ.carrier, F x = A x := by
  classical
  choose A hA using fun σ : Simplex n => exists_aff (m := m) σ r
  refine ⟨fun x => if h : ∃ σ ∈ K.simplices, x ∈ σ.carrier then A h.choose x else 0, fun ρ hρ => ⟨A ρ, hA ρ, ?_⟩⟩
  intro x hx
  have h : ∃ σ ∈ K.simplices, x ∈ σ.carrier := ⟨ρ, hρ, hx⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨τ, _, t1, t2, t3⟩ := K.inter_face h1 hρ ⟨x, h2, hx⟩
  refine aff_eq τ (fun v hv => ?_) x (t3 ▸ ⟨h2, hx⟩)
  rw [hA _ v (t1 hv), hA _ v (t2 hv)]

lemma collapse {n : ℕ} (K : EuclideanComplex n) (σ : Simplex n) (hσ : σ ∈ K.simplices) :
    ∃ F : E n → E n, (∀ ρ ∈ K.simplices, AffOn F ρ.carrier) ∧ (∀ x ∈ K.polyhedron, F x ∈ σ.carrier) ∧
      ∀ x ∈ σ.carrier, F x = x := by
  classical
  obtain ⟨p, hp⟩ := σ.nonempty
  obtain ⟨F, hF⟩ := simp_ext (m := n) K (fun v => if v ∈ σ.vertices then v else p)
  refine ⟨F, fun ρ hρ => let ⟨A, _, h⟩ := hF ρ hρ; ⟨A, h⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨ρ, hρ, hx⟩ := mem_poly.1 hx
    obtain ⟨A, h1, h2⟩ := hF ρ hρ
    rw [h2 x hx]
    have : A x ∈ A '' ρ.carrier := ⟨x, hx, rfl⟩
    unfold Simplex.carrier at this
    rw [AffineMap.image_convexHull] at this
    refine convexHull_mono ?_ this
    rintro _ ⟨v, hv, rfl⟩
    rw [h1 v hv]; split_ifs with h
    · exact h
    · exact hp
  · obtain ⟨A, h1, h2⟩ := hF σ hσ
    rw [h2 x hx]
    exact aff_eq σ (B := AffineMap.id ℝ _) (fun v hv => by rw [h1 v hv, if_pos hv]; rfl) x hx

lemma common_sub {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) {ι : Type*} (s : Finset ι)
    (M : ι → EuclideanComplex n) (hf : ∀ i ∈ s, (M i).IsFinite) (hM : ∀ i ∈ s, (M i).IsSubdivision K) :
    ∃ N : EuclideanComplex n, N.IsFinite ∧ N.IsSubdivision K ∧ ∀ i ∈ s, N.IsSubdivision (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨K, hK, sub_refl K, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, h1, h2, h3⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    obtain ⟨N', k1, k2, k3⟩ := Moise.common_subdivision_of_eq_polyhedron N (M a) h1 (hf a (Finset.mem_insert_self _ _))
      (h2.1.trans (hM a (Finset.mem_insert_self _ _)).1.symm)
    refine ⟨N', k1, sub_trans k2 h2, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact k3
    · exact sub_trans k2 (h3 i hi)

lemma glue {n m : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) (F : E n → E m)
    (h : ∀ κ ∈ K.simplices, ∃ σ ∈ K.simplices, κ.carrier ⊆ σ.carrier ∧ PA σ.carrier F) : PA K.polyhedron F := by
  classical
  let s := hK.toFinset.filter fun σ => PA σ.carrier F
  have key : ∀ σ : Simplex n, ∃ M : EuclideanComplex n, σ ∈ s → M.IsFinite ∧ M.IsSubdivision K ∧
      ∀ ρ ∈ M.simplices, AffOn F (ρ.carrier ∩ σ.carrier) := by
    intro σ
    by_cases hσ : σ ∈ s
    swap
    · exact ⟨K, fun h => absurd h hσ⟩
    obtain ⟨h1, L, h2, h3, h4⟩ := Finset.mem_filter.1 hσ
    obtain ⟨R, r1, r2, r3⟩ := collapse K σ (hK.mem_toFinset.1 h1)
    obtain ⟨M, m1, m2, m3⟩ := Moise.exists_subdivision_mapsTo_simplices K hK L h2 R r1 (fun x hx => h3 ▸ r2 x hx)
    refine ⟨M, fun _ => ⟨m1, m2, fun ρ hρ => ?_⟩⟩
    obtain ⟨τ, hτ, ht⟩ := m3 ρ hρ
    exact (h4 τ hτ).mono fun x hx => r3 x hx.2 ▸ ht x hx.1
  choose M hM using key
  obtain ⟨N, n1, n2, n3⟩ := common_sub K hK s M (fun i hi => (hM i hi).1) (fun i hi => (hM i hi).2.1)
  refine ⟨N, n1, n2.1, fun ρ hρ => ?_⟩
  obtain ⟨κ, hκ, k1⟩ := n2.2 ρ hρ
  obtain ⟨σ, hσ, s1, s2⟩ := h κ hκ
  have hs : σ ∈ s := Finset.mem_filter.2 ⟨hK.mem_toFinset.2 hσ, s2⟩
  obtain ⟨μ, hμ, u1⟩ := (n3 σ hs).2 ρ hρ
  exact ((hM σ hs).2.2 μ hμ).mono (subset_inter u1 (k1.trans s1))

end M7

open Set Module Moise Metric

namespace M7

lemma ifn {X : Type*} [TopologicalSpace X] {t s : Set X} (ht : IsPreconnected t) (h1 : (t ∩ s).Nonempty)
    (h2 : ∃ y ∈ t, y ∉ s) : (t ∩ frontier s).Nonempty := by
  by_contra hcon
  obtain ⟨y, hy, hys⟩ := h2
  obtain ⟨x, hx, hxs⟩ := h1
  have key : ∀ z ∈ t, z ∈ interior s ∨ z ∈ (closure s)ᶜ := by
    intro z hz
    by_contra hh
    push Not at hh
    exact hcon ⟨z, hz, not_not.1 hh.2, hh.1⟩
  have hx' : x ∈ interior s := (key x hx).resolve_right fun h => h (subset_closure hxs)
  have hy' : y ∈ (closure s)ᶜ := (key y hy).resolve_left fun h => hys (interior_subset h)
  obtain ⟨z, _, h3, h4⟩ := ht _ _ isOpen_interior isClosed_closure.isOpen_compl key ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
  exact h4 (subset_closure (interior_subset h3))

lemma face_trans {n : ℕ} {a b c : Simplex n} (h1 : a.IsFace b) (h2 : b.IsFace c) : a.IsFace c :=
  Finset.Subset.trans h1 h2

lemma faces_inter {n : ℕ} (σ a b : Simplex n) (ha : a.IsFace σ) (hb : b.IsFace σ) (h : (a.carrier ∩ b.carrier).Nonempty) :
    ∃ τ : Simplex n, τ.IsFace a ∧ τ.IsFace b ∧ τ.carrier = a.carrier ∩ b.carrier := by
  classical
  have key := σ.affineIndep.convexHull_inter (t₁ := a.vertices) (t₂ := b.vertices) ha hb
  have hne : (a.vertices ∩ b.vertices).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    obtain ⟨x, hx⟩ := h
    have : x ∈ convexHull ℝ ((a.vertices ∩ b.vertices : Finset (E n)) : Set (E n)) := by
      rw [Finset.coe_inter, key]; exact hx
    rw [h0] at this; simp at this
  refine ⟨⟨a.vertices ∩ b.vertices, hne, a.affineIndep.mono (by exact_mod_cast Finset.inter_subset_left)⟩,
    Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
  unfold Simplex.carrier
  rw [← key, Finset.coe_inter]

/-- the complex of faces of a simplex -/
def fc {n : ℕ} (σ : Simplex n) : EuclideanComplex n where
  simplices := {τ | τ.IsFace σ}
  locallyFinite := by
    have : Finite {τ : Simplex n | τ.IsFace σ} := by
      apply Set.Finite.of_finite_image (f := fun τ => τ.vertices)
      · exact (Finset.finite_toSet σ.vertices.powerset).subset (by
          rintro _ ⟨τ, hτ, rfl⟩; exact Finset.mem_coe.2 (Finset.mem_powerset.2 hτ))
      · intro a _ b _ h; exact simplex_ext h
    exact locallyFinite_of_finite _
  face_closed := fun h1 h2 => face_trans h2 h1
  inter_face := by
    intro a b ha hb h
    obtain ⟨τ, h1, h2, h3⟩ := faces_inter σ a b ha hb h
    exact ⟨τ, face_trans h1 ha, h1, h2, h3⟩

lemma fc_fin {n : ℕ} (σ : Simplex n) : (fc σ).IsFinite := by
  apply Set.Finite.of_finite_image (f := fun τ => τ.vertices)
  · exact (Finset.finite_toSet σ.vertices.powerset).subset (by
      rintro _ ⟨τ, hτ, rfl⟩; exact Finset.mem_coe.2 (Finset.mem_powerset.2 hτ))
  · intro a _ b _ h; exact simplex_ext h

lemma fc_poly {n : ℕ} (σ : Simplex n) : (fc σ).polyhedron = σ.carrier := by
  ext x; rw [mem_poly]; constructor
  · rintro ⟨τ, h, hx⟩; exact face_carrier h hx
  · intro h; exact ⟨σ, Finset.Subset.refl _, h⟩

lemma sk_fin {n : ℕ} (K : EuclideanComplex n) (h : K.IsFinite) (d : ℕ) : (K.skeleton d).IsFinite :=
  h.subset fun _ h => h.1

lemma dim_card {n : ℕ} (σ : Simplex n) : σ.vertices.card = σ.dim + 1 := by
  have := σ.nonempty.card_pos
  unfold Simplex.dim; omega

/-- vertices of a complex in a carrier are vertices -/
lemma vert_in {n : ℕ} (K : EuclideanComplex n) {σ ρ : Simplex n} (hσ : σ ∈ K.simplices) (hρ : ρ ∈ K.simplices)
    {v : E n} (hv : v ∈ ρ.vertices) (h : v ∈ σ.carrier) : v ∈ σ.vertices := by
  have hai : AffineIndependent ℝ (fun u : ({v} : Finset (E n)) => (u : E n)) := by
    have : Subsingleton ({v} : Finset (E n)) := ⟨fun a b => by
      have h1 := a.2; have h2 := b.2; rw [Finset.mem_singleton] at h1 h2; ext1; rw [h1, h2]⟩
    exact affineIndependent_of_subsingleton ℝ _
  let s : Simplex n := ⟨{v}, Finset.singleton_nonempty v, hai⟩
  have hs : s ∈ K.simplices := K.face_closed hρ (Finset.singleton_subset_iff.2 hv)
  obtain ⟨τ, _, h1, h2, _⟩ := K.inter_face hs hσ ⟨v, vertex_mem (Finset.mem_singleton_self v), h⟩
  obtain ⟨u, hu⟩ := τ.nonempty
  have := h1 hu
  rw [show u = v from Finset.mem_singleton.1 this] at hu
  exact h2 hu

noncomputable def bas (σ : Simplex 2) (h : σ.dim = 2) : AffineBasis σ.vertices ℝ (E 2) :=
  ⟨fun v => v, σ.affineIndep, by
    rw [σ.affineIndep.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, dim_card, h]
    simp⟩

lemma bas_range (σ : Simplex 2) (h : σ.dim = 2) : range (bas σ h) = (σ.vertices : Set (E 2)) := by
  change range (fun v : σ.vertices => (v : E 2)) = _
  exact Subtype.range_coe

lemma bd_eq (σ : Simplex 2) (h : σ.dim = 2) : ((fc σ).skeleton 1).polyhedron = frontier σ.carrier := by
  classical
  have hcl : IsClosed σ.carrier := (carrier_compact σ).isClosed
  have hint : interior σ.carrier = {x | ∀ i, 0 < (bas σ h).coord i x} := by
    rw [← AffineBasis.interior_convexHull, bas_range]; rfl
  have hcar : σ.carrier = {x | ∀ i, 0 ≤ (bas σ h).coord i x} := by
    rw [← AffineBasis.convexHull_eq_nonneg_coord, bas_range]; rfl
  rw [hcl.frontier_eq]
  ext x; rw [mem_poly]; constructor
  · rintro ⟨τ, ⟨h1, h2⟩, hx⟩
    have h1 : τ.vertices ⊆ σ.vertices := h1
    refine ⟨face_carrier h1 hx, fun hi => ?_⟩
    rw [hint] at hi
    obtain ⟨v, hv, hvt⟩ : ∃ v ∈ σ.vertices, v ∉ τ.vertices := by
      by_contra hcon; push Not at hcon
      have := Finset.card_le_card (show σ.vertices ⊆ τ.vertices from hcon)
      rw [dim_card, dim_card] at this; omega
    have h3 := hi ⟨v, hv⟩
    have h4 : (bas σ h).coord ⟨v, hv⟩ x = 0 := by
      have : Set.EqOn ((bas σ h).coord ⟨v, hv⟩) (AffineMap.const ℝ _ 0) (affineSpan ℝ (τ.vertices : Set (E 2))) := by
        refine AffineMap.eqOn_affineSpan fun u hu => ?_
        have := (bas σ h).coord_apply_ne (i := ⟨v, hv⟩) (j := ⟨u, h1 hu⟩) (by
          intro h; apply hvt; rw [Subtype.ext_iff] at h; rw [show v = u from h]; exact hu)
        exact this
      exact this (convexHull_subset_affineSpan _ hx)
    linarith
  · rintro ⟨h1, h2⟩
    rw [hint] at h2; rw [hcar] at h1
    simp only [mem_ofPred_eq, not_forall, not_lt] at h1 h2
    obtain ⟨⟨v, hv⟩, h3⟩ := h2
    have h0 := le_antisymm h3 (h1 _)
    have hne : (σ.vertices.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv, dim_card]; omega
    let τ : Simplex 2 := ⟨σ.vertices.erase v, hne, σ.affineIndep.mono (by exact_mod_cast Finset.erase_subset _ _)⟩
    refine ⟨τ, ⟨Finset.erase_subset _ _, ?_⟩, ?_⟩
    · show (σ.vertices.erase v).card - 1 ≤ 1
      rw [Finset.card_erase_of_mem hv, dim_card]; omega
    · rw [mem_carrier]
      let w : E 2 → ℝ := fun u => if hu : u ∈ σ.vertices then (bas σ h).coord ⟨u, hu⟩ x else 0
      have hs1 : ∑ u ∈ σ.vertices, w u = 1 := by
        rw [← (bas σ h).sum_coord_apply_eq_one x, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun i _ => by simp [w]
      have hs2 : ∑ u ∈ σ.vertices, w u • u = x := by
        conv_rhs => rw [← (bas σ h).linear_combination_coord_eq_self x]
        rw [← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun i _ => by simp [w]; rfl
      have hwv : w v = 0 := by simp [w, hv, h0]
      refine ⟨w, fun u hu => ?_, ?_, ?_⟩
      · simp only [w]; split_ifs; exacts [h1 _, le_rfl]
      · show ∑ u ∈ σ.vertices.erase v, w u = 1
        rw [← hs1, ← Finset.add_sum_erase _ _ hv, hwv, zero_add]
      · show ∑ u ∈ σ.vertices.erase v, w u • u = x
        rw [← Finset.add_sum_erase _ _ hv, hwv, zero_smul, zero_add] at hs2; exact hs2

lemma int_ne (σ : Simplex 2) (h : σ.dim = 2) : (interior σ.carrier).Nonempty := by
  unfold Simplex.carrier
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, ← bas_range σ h]
  exact (bas σ h).tot

lemma conv (n : ℕ) (σ : Simplex n) : Convex ℝ σ.carrier := convex_convexHull _ _

lemma sph (σ : Simplex 2) (h : σ.dim = 2) : ∃ h : E 2 ≃ₜ E 2, h '' interior σ.carrier = ball 0 1 ∧
    h '' frontier σ.carrier = sphere 0 1 := by
  obtain ⟨g, h1, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (conv 2 σ) (int_ne σ h)
    (carrier_compact σ).isBounded
  exact ⟨g, h1, h3⟩

/-- a bounded set is inside any ball containing its frontier -/
lemma inside_ball {I : Set (E 2)} (hb : Bornology.IsBounded I) {c : E 2} {r : ℝ} (hr : 0 ≤ r)
    (hf : frontier I ⊆ closedBall c r) : I ⊆ closedBall c r := by
  intro x hx
  by_contra hxb
  rw [mem_closedBall, not_le, dist_eq_norm] at hxb
  let f : ℝ → E 2 := fun t => c + t • (x - c)
  have hconn : IsPreconnected (f '' Ici 1) := isPreconnected_Ici.image _ (by fun_prop)
  have hsub : f '' Ici 1 ⊆ I := by
    by_contra hcon
    obtain ⟨y, hy, hyI⟩ := not_subset.1 hcon
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := ifn hconn (s := I) ⟨x, ⟨1, by simp, by simp [f]⟩, hx⟩ ⟨y, hy, hyI⟩
    have := hf hz
    rw [mem_closedBall, dist_eq_norm] at this
    simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
    have ht : (1:ℝ) ≤ t := ht
    rw [abs_of_pos (by linarith)] at this
    nlinarith
  obtain ⟨R, hR⟩ := hb.subset_closedBall c
  have hp : 0 < ‖x - c‖ := by linarith
  have := hR (hsub ⟨max 1 ((|R| + 1) / ‖x - c‖), by simp, rfl⟩)
  rw [mem_closedBall, dist_eq_norm] at this
  simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
  rw [abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))] at this
  have h2 : (|R| + 1) / ‖x - c‖ * ‖x - c‖ ≤ max 1 ((|R| + 1) / ‖x - c‖) * ‖x - c‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at h2
  linarith [le_abs_self R]

end M7

open Set Module Moise Metric

namespace M7

lemma ind3 (a b c : E 2) (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ∃ σ : Simplex 2, (σ.vertices : Set (E 2)) = {a, b, c} ∧ σ.dim = 2 := by
  classical
  have hab : a ≠ b := by rintro rfl; apply h; ring
  have hac : a ≠ c := by rintro rfl; apply h; ring
  have hbc : b ≠ c := by rintro rfl; apply h; ring
  have hai : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h0
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at h0
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at h0 hw
    have e0 := congrArg (fun x : E 2 => x 0) h0
    have e1 := congrArg (fun x : E 2 => x 1) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    have h2 : w 2 = 0 := by
      have : w 2 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
        have hw0 : w 0 = - w 1 - w 2 := by linarith
        rw [hw0] at e0 e1
        linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0
      exact (mul_eq_zero.1 this).resolve_right h
    have h1 : w 1 = 0 := by
      have : w 1 * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
        have hw0 : w 0 = - w 1 - w 2 := by linarith
        rw [hw0] at e0 e1
        linear_combination (c 1 - a 1) * e0 - (c 0 - a 0) * e1
      exact (mul_eq_zero.1 this).resolve_right h
    intro i; fin_cases i
    · show w 0 = 0; linarith
    · exact h1
    · exact h2
  have hr := hai.range
  have hset : range ![a, b, c] = (({a, b, c} : Finset (E 2)) : Set (E 2)) := by
    simp [Matrix.range_cons, Matrix.range_empty]; ext; simp; tauto
  rw [hset] at hr
  refine ⟨⟨{a, b, c}, by simp, hr⟩, by simp, ?_⟩
  show ({a, b, c} : Finset (E 2)).card - 1 = 2
  rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]

lemma jor (σ : Simplex 2) (hσ : σ.dim = 2) (ψ : E 2 → E 2) (hc : ContinuousOn ψ (frontier σ.carrier))
    (hi : InjOn ψ (frontier σ.carrier)) :
    ∃ I O : Set (E 2), IsOpen I ∧ IsOpen O ∧ IsConnected I ∧ IsConnected O ∧ Bornology.IsBounded I ∧
      ¬ Bornology.IsBounded O ∧ Disjoint I O ∧ (ψ '' frontier σ.carrier)ᶜ = I ∪ O ∧ frontier I = ψ '' frontier σ.carrier := by
  obtain ⟨g, _, hg⟩ := sph σ hσ
  have hgs : ∀ s : sphere (0 : E 2) 1, g.symm s.1 ∈ frontier σ.carrier := by
    intro s
    obtain ⟨x, hx, h⟩ : s.1 ∈ g '' frontier σ.carrier := hg.symm ▸ s.2
    rw [← h]; simpa using hx
  have hr : range (fun s : sphere (0 : E 2) 1 => ψ (g.symm s.1)) = ψ '' frontier σ.carrier := by
    ext y; constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, hgs s, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨g x, hg ▸ ⟨x, hx, rfl⟩⟩, by simp⟩
  obtain ⟨I, O, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := Moise.jordan_curve_two_components
    (fun s => ψ (g.symm s.1)) (hc.comp_continuous (by fun_prop) hgs) (fun s t h => by
      have := hi (hgs s) (hgs t) h
      exact Subtype.ext (g.symm.injective this))
  rw [hr] at h8 h9
  exact ⟨I, O, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

lemma sep {h : E 2 → E 2} {U : Set (E 2)} (hc : ContinuousOn h U) (hi : InjOn h U)
    (hop : ∀ W ⊆ U, IsOpen W → IsOpen (h '' W)) (σ : Simplex 2) (hσ : σ.dim = 2) (hσU : σ.carrier ⊆ U)
    {v : E 2} (hv : v ∈ U) (hvσ : v ∉ σ.carrier) :
    ∃ δ > 0, ∀ φ : E 2 → E 2, (∀ x ∈ frontier σ.carrier, dist (φ x) (h x) < δ) → ∀ I : Set (E 2),
      IsOpen I → Bornology.IsBounded I → frontier I = φ '' frontier σ.carrier → h v ∉ I := by
  have hcl : IsClosed σ.carrier := (carrier_compact σ).isClosed
  have hfs : frontier σ.carrier ⊆ σ.carrier := hcl.frontier_subset
  have his : interior σ.carrier ⊆ σ.carrier := interior_subset
  have hS : IsCompact (h '' σ.carrier) := (carrier_compact σ).image_of_continuousOn (hc.mono hσU)
  obtain ⟨I, O, i1, o1, i2, o2, i3, o3, d, u, f⟩ := jor σ hσ h (hc.mono (hfs.trans hσU)) (hi.mono (hfs.trans hσU))
  have hdec : ∀ x ∈ σ.carrier, x ∈ interior σ.carrier ∨ x ∈ frontier σ.carrier := by
    intro x hx; by_cases h : x ∈ interior σ.carrier
    · exact Or.inl h
    · exact Or.inr (hcl.frontier_eq ▸ ⟨hx, h⟩)
  have hJo : IsOpen (h '' interior σ.carrier) := hop _ (his.trans hσU) isOpen_interior
  have hJc : IsPreconnected (h '' interior σ.carrier) :=
    (conv 2 σ).interior.isPreconnected.image _ (hc.mono (his.trans hσU))
  have hJsub : h '' interior σ.carrier ⊆ I ∪ O := by
    rw [← u]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hi (hσU (hfs hy)) (hσU (his hx)) hxy
    subst this
    exact disjoint_left.1 disjoint_interior_frontier hx hy
  -- clopen argument
  have clop : ∀ Z : Set (E 2), IsConnected Z → Z ⊆ I ∪ O → (h '' interior σ.carrier ∩ Z).Nonempty →
      Z ⊆ h '' interior σ.carrier := by
    intro Z hZ hZs hne
    by_contra hcon
    obtain ⟨z, hz, hzn⟩ := not_subset.1 hcon
    obtain ⟨y, hy, hyf⟩ := ifn hZ.isPreconnected (s := h '' interior σ.carrier)
      (by rwa [inter_comm] at hne) ⟨z, hz, hzn⟩
    have h1 : y ∈ h '' σ.carrier := by
      have : closure (h '' interior σ.carrier) ⊆ h '' σ.carrier := closure_minimal (image_mono his) hS.isClosed
      exact this (frontier_subset_closure hyf)
    obtain ⟨x, hx, rfl⟩ := h1
    rcases hdec x hx with h2 | h2
    · rw [hJo.frontier_eq] at hyf; exact hyf.2 ⟨x, h2, rfl⟩
    · have := hZs hy; rw [← u] at this; exact this ⟨x, h2, rfl⟩
  have hJb : Bornology.IsBounded (h '' interior σ.carrier) := hS.isBounded.subset (image_mono his)
  obtain ⟨x0, hx0⟩ := int_ne σ hσ
  have hnO : Disjoint (h '' interior σ.carrier) O := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hne => o3 (hJb.subset (clop O o2 subset_union_right hne))
  have hIJ : I ⊆ h '' interior σ.carrier := clop I i2 subset_union_left (by
    refine ⟨h x0, ⟨x0, hx0, rfl⟩, ?_⟩
    rcases hJsub ⟨x0, hx0, rfl⟩ with h' | h'
    · exact h'
    · exact absurd h' (disjoint_left.1 hnO ⟨x0, hx0, rfl⟩))
  have hvO : h v ∈ O := by
    have : h v ∈ I ∪ O := by
      rw [← u]; rintro ⟨y, hy, hyv⟩
      exact hvσ (hi (hσU (hfs hy)) hv hyv ▸ hfs hy)
    rcases this with h' | h'
    · obtain ⟨y, hy, hyv⟩ := hIJ h'
      exact absurd (hi (hσU (his hy)) hv hyv ▸ his hy) hvσ
    · exact h'
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  obtain ⟨q, hq, hqR⟩ : ∃ q ∈ O, q ∉ closedBall (0 : E 2) (|R| + 1) := by
    by_contra hcon; push Not at hcon
    exact o3 (isBounded_closedBall.subset hcon)
  have hpc := o1.isConnected_iff_isPathConnected.1 o2
  obtain ⟨γ, hγ⟩ := hpc.joinedIn (h v) hvO q hq
  have hP : IsCompact (range γ) := isCompact_range γ.continuous
  have hF : IsCompact (h '' frontier σ.carrier) := ((carrier_compact σ).of_isClosed_subset isClosed_frontier hfs).image_of_continuousOn
    (hc.mono (hfs.trans hσU))
  have hdisj : Disjoint (range γ) (h '' frontier σ.carrier) := by
    rw [disjoint_left]; rintro _ ⟨t, rfl⟩ hy
    have h1 : γ t ∈ I ∪ O := Or.inr (hγ t)
    rw [← u] at h1; exact h1 hy
  obtain ⟨δ, hδ, hd⟩ := hdisj.exists_thickenings hP hF.isClosed
  refine ⟨min δ 1, lt_min hδ one_pos, fun φ hφ I' ho hb hf hvI => ?_⟩
  have hball : frontier I' ⊆ closedBall 0 (|R| + 1) := by
    rw [hf]; rintro _ ⟨x, hx, rfl⟩
    have h1 := hR ⟨x, hfs hx, rfl⟩
    have h2 := (hφ x hx).trans_le (min_le_right _ _)
    rw [mem_closedBall] at h1 ⊢
    linarith [dist_triangle (φ x) (h x) 0, le_abs_self R]
  have hqI : q ∉ I' := fun h => hqR (inside_ball hb (by positivity) hball h)
  obtain ⟨y, ⟨t, rfl⟩, hyf⟩ := ifn (isPreconnected_range γ.continuous) (s := I')
    ⟨h v, ⟨0, by simp⟩, hvI⟩ ⟨q, ⟨1, by simp⟩, hqI⟩
  rw [hf] at hyf
  obtain ⟨x, hx, hxy⟩ := hyf
  refine disjoint_left.1 hd (self_subset_thickening hδ _ ⟨t, rfl⟩) ?_
  rw [mem_thickening_iff]
  exact ⟨h x, ⟨x, hx, rfl⟩, by rw [← hxy]; exact (hφ x hx).trans_le (min_le_left _ _)⟩

lemma cell (σ : Simplex 2) (hσ : σ.dim = 2) (φ : E 2 → E 2) (hφ : PA (frontier σ.carrier) φ)
    (hi : InjOn φ (frontier σ.carrier)) (I : Set (E 2)) (hIo : IsOpen I) (hIc : IsConnected I)
    (hIb : Bornology.IsBounded I) (hIf : frontier I = φ '' frontier σ.carrier) :
    ∃ G : E 2 → E 2, PA σ.carrier G ∧ InjOn G σ.carrier ∧ (∀ x ∈ frontier σ.carrier, G x = φ x) ∧
      ∀ x ∈ interior σ.carrier, G x ∈ I := by
  have hcl : IsClosed σ.carrier := (carrier_compact σ).isClosed
  have hfs : frontier σ.carrier ⊆ σ.carrier := hcl.frontier_subset
  have hsk := bd_eq σ hσ
  have hskf : ((fc σ).skeleton 1).IsFinite := sk_fin _ (fc_fin σ) 1
  -- the polygon
  obtain ⟨P, f, p1, _, p3, p4⟩ := hφ.image _ hskf hsk.le (hsk ▸ hi)
  rw [hsk, ← hIf] at p4
  have hPd : ∀ τ ∈ P.simplices, τ.dim ≤ 1 := by
    intro τ hτ
    by_contra hcon
    have h2 : τ.dim = 2 := by
      have : τ.dim ≤ 2 := by
        have := τ.affineIndep.card_le_finrank_succ
        rw [Fintype.card_coe, dim_card] at this
        have h3 := Submodule.finrank_le (vectorSpan ℝ (range fun v : τ.vertices => (v : E 2)))
        simp only [finrank_euclideanSpace, Fintype.card_fin] at h3
        omega
      omega
    obtain ⟨x, hx⟩ := int_ne τ h2
    have : x ∈ interior (frontier I) := interior_mono (p4 ▸ carrier_sub P hτ) hx
    rw [← frontier_compl, interior_frontier hIo.isClosed_compl] at this
    exact this
  obtain ⟨g0, _, hg0⟩ := sph σ hσ
  have hS1 : Nonempty (P.polyhedron ≃ₜ sphere (0 : E 2) 1) :=
    ⟨f.symm.trans ((Homeomorph.setCongr hsk).trans ((g0.image _).trans (Homeomorph.setCongr hg0)))⟩
  obtain ⟨Ki, KΔ, k1, k2, g, k3, k4⟩ := Moise.polygonal_schoenflies_2d_disk P p1 hPd hS1 I hIo hIc hIb p4.symm (by
    rw [p4]; intro x hx hxf; rw [hIo.frontier_eq] at hxf; exact hxf.2 hx)
  set p : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] with hp
  set q : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] with hq
  obtain ⟨Δ, t1, t2⟩ := ind3 0 p q (by simp [hp, hq])
  have t3 : convexHull ℝ {(0 : E 2), p, q} = Δ.carrier := by unfold Simplex.carrier; rw [t1]
  rw [t3] at k2 k4
  have hKif : Ki.IsFinite := fin_of_compact _ (k1 ▸ (hIb.isCompact_closure))
  have hKΔf : KΔ.IsFinite := fin_of_compact _ (k2 ▸ carrier_compact Δ)
  have hΔf : ((fc Δ).skeleton 1).IsFinite := sk_fin _ (fc_fin Δ) 1
  have hskΔ := bd_eq Δ t2
  have hg := pa_of_pl hKif k3 (M7.ext g) (fun x => ext_eq g x)
  have hgs := pa_of_pl hKΔf (Moise.isPLHomeomorph_symm _ _ g k3) (M7.ext g.symm) (fun x => ext_eq g.symm x)
  have hgm : ∀ x ∈ Ki.polyhedron, M7.ext g x ∈ KΔ.polyhedron := fun x hx => by
    rw [ext_eq' g hx]; exact (g _).2
  have hgl : ∀ x ∈ Ki.polyhedron, M7.ext g.symm (M7.ext g x) = x := fun x hx => by
    rw [ext_eq' g hx, ext_eq g.symm]; simp
  have hgr : ∀ x ∈ KΔ.polyhedron, M7.ext g.symm x ∈ Ki.polyhedron := fun x hx => by
    rw [ext_eq' g.symm hx]; exact (g.symm _).2
  have hgrr : ∀ x ∈ KΔ.polyhedron, M7.ext g (M7.ext g.symm x) = x := fun x hx => by
    rw [ext_eq' g.symm hx, ext_eq g]; simp
  have hmφ : ∀ x ∈ frontier σ.carrier, φ x ∈ Ki.polyhedron := fun x hx => by
    rw [k1]; exact frontier_subset_closure (hIf ▸ ⟨x, hx, rfl⟩)
  have hF1 : PA (frontier σ.carrier) (M7.ext g ∘ φ) := hφ.comp hg hmφ
  have hF1i : InjOn (M7.ext g ∘ φ) (frontier σ.carrier) := by
    intro x hx y hy hxy
    have := congrArg (M7.ext g.symm) hxy
    simp only [Function.comp] at this
    rw [hgl _ (hmφ x hx), hgl _ (hmφ y hy)] at this
    exact hi hx hy this
  have him : (M7.ext g ∘ φ) '' frontier σ.carrier = frontier Δ.carrier := by
    rw [← k4, image_comp, ← hIf, ← p4]
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Ki.polyhedron := by rw [k1]; exact frontier_subset_closure (p4 ▸ hx)
      exact ⟨g ⟨x, hx'⟩, ⟨⟨x, hx'⟩, hx, rfl⟩, (ext_eq' g hx').symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, hx, ext_eq g x⟩
  obtain ⟨K₂', f1, _, _, q3, q4⟩ := hF1.image _ hskf hsk.le (hsk ▸ hF1i)
  have q5 : K₂'.polyhedron = ((fc Δ).skeleton 1).polyhedron := by rw [q4, hsk, him, hskΔ]
  let f2 := f1.trans (Homeomorph.setCongr q5)
  have hf2 : ∀ x, (f2 x).1 = (M7.ext g ∘ φ) x.1 := q3
  have hf2pl : IsPLHomeomorph ((fc σ).skeleton 1) ((fc Δ).skeleton 1) f2 :=
    pl_of_pa hskf hΔf f2.continuous (hsk.symm ▸ hF1) (fun x => (hf2 x).symm)
  obtain ⟨F0, r1, r2⟩ := Moise.plHomeomorph_simplex2_boundary_extends (fc σ) σ hσ rfl (fc Δ) Δ t2 rfl f2 hf2pl
  have r3 := pa_of_pl (fc_fin σ) r1 (M7.ext F0) (fun x => ext_eq F0 x)
  have r4 : ∀ x ∈ (fc σ).polyhedron, M7.ext F0 x ∈ KΔ.polyhedron := fun x hx => by
    rw [ext_eq' F0 hx, k2, ← fc_poly Δ]; exact (F0 _).2
  have hfr : ∀ x ∈ frontier σ.carrier, (M7.ext g.symm ∘ M7.ext F0) x = φ x := by
    intro x hx
    have hx' : x ∈ (fc σ).polyhedron := by rw [fc_poly]; exact hfs hx
    have hx'' : x ∈ ((fc σ).skeleton 1).polyhedron := by rw [hsk]; exact hx
    simp only [Function.comp]
    rw [ext_eq' F0 hx', r2 ⟨x, hx''⟩ hx', hf2]
    exact hgl _ (hmφ x hx)
  have hinj : InjOn (M7.ext g.symm ∘ M7.ext F0) σ.carrier := by
    rw [← fc_poly σ]
    intro x hx y hy hxy
    have := congrArg (M7.ext g) hxy
    simp only [Function.comp] at this
    rw [hgrr _ (r4 x hx), hgrr _ (r4 y hy), ext_eq' F0 hx, ext_eq' F0 hy] at this
    exact congrArg Subtype.val (F0.injective (Subtype.ext this))
  refine ⟨M7.ext g.symm ∘ M7.ext F0, ?_, hinj, hfr, ?_⟩
  · rw [← fc_poly σ]; exact r3.comp hgs r4
  · intro x hx
    have hxσ : x ∈ σ.carrier := interior_subset hx
    have h1 : (M7.ext g.symm ∘ M7.ext F0) x ∈ closure I := by
      rw [← k1]; exact hgr _ (r4 x (by rw [fc_poly]; exact hxσ))
    by_contra hcon
    have h2 : (M7.ext g.symm ∘ M7.ext F0) x ∈ frontier I := by
      rw [hIo.frontier_eq]; exact ⟨h1, hcon⟩
    rw [hIf] at h2
    obtain ⟨y, hy, hxy⟩ := h2
    rw [← hfr y hy] at hxy
    have := hinj (hfs hy) hxσ hxy
    subst this
    exact disjoint_left.1 disjoint_interior_frontier hx hy

end M7

open Set Module Moise Metric

namespace M7

lemma dim_le2 (τ : Simplex 2) : τ.dim ≤ 2 := by
  have := τ.affineIndep.card_le_finrank_succ
  rw [Fintype.card_coe, dim_card] at this
  have h3 := Submodule.finrank_le (vectorSpan ℝ (range fun v : τ.vertices => (v : E 2)))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h3
  omega

/-- subcomplex generated by a set of simplices -/
def sc {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) (P : Simplex n → Prop) : EuclideanComplex n where
  simplices := {κ | κ ∈ K.simplices ∧ ∃ σ ∈ K.simplices, P σ ∧ κ.IsFace σ}
  locallyFinite := by
    have : Finite {κ | κ ∈ K.simplices ∧ ∃ σ ∈ K.simplices, P σ ∧ κ.IsFace σ} := hK.subset fun _ h => h.1
    exact locallyFinite_of_finite _
  face_closed := fun ⟨h1, σ, h2, h3, h4⟩ h => ⟨K.face_closed h1 h, σ, h2, h3, face_trans h h4⟩
  inter_face := by
    rintro a b ⟨h1, σ, h2, h3, h4⟩ ⟨hb, _⟩ hne
    obtain ⟨τ, t1, t2, t3, t4⟩ := K.inter_face h1 hb hne
    exact ⟨τ, ⟨t1, σ, h2, h3, face_trans t2 h4⟩, t2, t3, t4⟩

section
variable (K : EuclideanComplex 2)

lemma fr_sk {σ : Simplex 2} (hσ : σ ∈ K.simplices) (h : σ.dim = 2) :
    frontier σ.carrier ⊆ (K.skeleton 1).polyhedron := by
  rw [← bd_eq σ h]
  intro x hx
  obtain ⟨τ, ⟨h1, h2⟩, hx⟩ := mem_poly.1 hx
  exact mem_poly.2 ⟨τ, ⟨K.face_closed hσ h1, h2⟩, hx⟩

lemma sk_sub : (K.skeleton 1).polyhedron ⊆ K.polyhedron := by
  intro x hx
  obtain ⟨τ, ⟨h1, h2⟩, hx⟩ := mem_poly.1 hx
  exact mem_poly.2 ⟨τ, h1, hx⟩

lemma face_fr {σ τ : Simplex 2} (h : σ.dim = 2) (ht : τ.IsFace σ) (hd : τ.dim ≤ 1) :
    τ.carrier ⊆ frontier σ.carrier := by
  rw [← bd_eq σ h]; exact fun x hx => mem_poly.2 ⟨τ, ⟨ht, hd⟩, hx⟩

lemma face_dim {n : ℕ} {σ τ : Simplex n} (ht : τ.IsFace σ) (hd : σ.dim ≤ τ.dim) : τ = σ :=
  simplex_ext (Finset.eq_of_subset_of_card_le ht (by rw [dim_card, dim_card]; omega))

lemma int_unique {σ τ : Simplex 2} (hσ : σ ∈ K.simplices) (hτ : τ ∈ K.simplices) (h : τ.dim = 2)
    {x : E 2} (hx : x ∈ interior τ.carrier) (hxσ : x ∈ σ.carrier) : σ = τ := by
  obtain ⟨ρ, _, h1, h2, h3⟩ := K.inter_face hσ hτ ⟨x, hxσ, interior_subset hx⟩
  have hρ : ρ = τ := by
    by_contra hne
    have : ρ.dim ≤ 1 := by
      by_contra hcon
      exact hne (face_dim h2 (by omega))
    have h4 := face_fr h h2 this (by rw [h3]; exact ⟨hxσ, interior_subset hx⟩)
    exact disjoint_left.1 disjoint_interior_frontier hx h4
  subst hρ
  exact (face_dim h1 (by rw [h]; exact dim_le2 σ)).symm

/-- skeleton points off a 2-simplex are not mapped into the inside -/
lemma skel_out {φ : E 2 → E 2} (hc : ContinuousOn φ (K.skeleton 1).polyhedron) (hi : InjOn φ (K.skeleton 1).polyhedron)
    {σ : Simplex 2} (hσ : σ ∈ K.simplices) (h : σ.dim = 2) {I : Set (E 2)}
    (hf : frontier I = φ '' frontier σ.carrier)
    (hv : ∀ v ∈ K.vertices, v ∉ σ.carrier → φ v ∉ I) {y : E 2} (hy : y ∈ (K.skeleton 1).polyhedron)
    (hyσ : y ∉ frontier σ.carrier) : φ y ∉ I := by
  classical
  obtain ⟨ρ, ⟨h1, h2⟩, hyρ⟩ := mem_poly.1 hy
  have hsub : ρ.carrier ⊆ (K.skeleton 1).polyhedron := carrier_sub (K.skeleton 1) ⟨h1, h2⟩
  by_cases hall : ∀ v ∈ ρ.vertices, v ∈ σ.vertices
  · exact absurd (face_fr h hall h2 hyρ) hyσ
  push Not at hall
  obtain ⟨v, hvρ, hvσ⟩ := hall
  have hvσ' : v ∉ σ.carrier := fun hh => hvσ (vert_in K hσ h1 hvρ hh)
  have hvK : v ∈ K.vertices := by
    simp only [EuclideanComplex.vertices, mem_iUnion]; exact ⟨ρ, h1, hvρ⟩
  have hseg : segment ℝ v y ⊆ ρ.carrier := (conv 2 ρ).segment_subset (vertex_mem hvρ) hyρ
  have hoff : ∀ z ∈ segment ℝ v y, z ∉ frontier σ.carrier := by
    intro z hz hzf
    have hzσ := (carrier_compact σ).isClosed.frontier_subset hzf
    obtain ⟨τ, _, t1, t2, t3⟩ := K.inter_face h1 hσ ⟨z, hseg hz, hzσ⟩
    obtain ⟨A, hA⟩ := exists_aff (m := 1) ρ (fun u => if u = v then EuclideanSpace.single 0 1 else 0)
    let B : E 2 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.toAffineMap.comp A
    have hB : ∀ u ∈ ρ.vertices, B u = if u = v then 1 else 0 := by
      intro u hu
      show (A u) 0 = _
      rw [hA u hu]; split_ifs <;> simp
    have hBn : ∀ u ∈ ρ.carrier, 0 ≤ B u := by
      intro u hu
      have : ρ.carrier ⊆ {u | 0 ≤ B u} := convexHull_min (fun u hu => by
        show 0 ≤ B u
        rw [hB u hu]; split_ifs <;> norm_num) ((convex_Ici (0:ℝ)).affine_preimage B)
      exact this hu
    have hB0 : ∀ u ∈ τ.carrier, B u = 0 := by
      intro u hu
      have : τ.carrier ⊆ {u | B u = 0} := convexHull_min (fun u hu => by
        show B u = 0
        rw [hB u (t1 hu), if_neg]; rintro rfl; exact hvσ (t2 hu)) ((convex_singleton (0:ℝ)).affine_preimage B)
      exact this hu
    have hz0 : B z = 0 := hB0 z (t3.symm ▸ (⟨hseg hz, hzσ⟩ : z ∈ ρ.carrier ∩ σ.carrier))
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ⟨t0, t1'⟩, rfl⟩ := hz
    rw [AffineMap.apply_lineMap, hB v hvρ, if_pos rfl, AffineMap.lineMap_apply_module] at hz0
    have := hBn y hyρ
    simp only [smul_eq_mul, mul_one] at hz0
    have ht : t = 1 := by nlinarith
    subst ht
    simp only [AffineMap.lineMap_apply_one] at hzf
    exact hyσ hzf
  intro hyI
  have hcn : IsPreconnected (φ '' segment ℝ v y) :=
    (convex_segment v y).isPreconnected.image _ (hc.mono (hseg.trans hsub))
  obtain ⟨w, ⟨z, hz, rfl⟩, hwf⟩ := ifn hcn (s := I) ⟨φ y, ⟨y, right_mem_segment _ _ _, rfl⟩, hyI⟩
    ⟨φ v, ⟨v, left_mem_segment _ _ _, rfl⟩, hv v hvK hvσ'⟩
  rw [hf] at hwf
  obtain ⟨x, hx, hxz⟩ := hwf
  have := hi (fr_sk K hσ h hx) (hsub (hseg hz)) hxz
  exact hoff z hz (this ▸ hx)

theorem main {h : E 2 → E 2} {U V : Set (E 2)} (hc : ContinuousOn h U) (hi : InjOn h U)
    (hop : ∀ W ⊆ U, IsOpen W → IsOpen (h '' W)) (hK : K.IsFinite) (hKU : K.polyhedron ⊆ U)
    (hpure : ∀ κ ∈ K.simplices, ∃ σ ∈ K.simplices, σ.dim = 2 ∧ κ.IsFace σ) {η : ℝ} (hη : 0 < η)
    (hmesh : ∀ σ ∈ K.simplices, ∀ x ∈ σ.carrier, ∀ y ∈ σ.carrier, dist (h x) (h y) < η)
    (hV : ∀ x ∈ K.polyhedron, ∀ y, dist y (h x) < 4 * η → y ∈ V) :
    ∃ (K₂ : EuclideanComplex 2) (f : K.polyhedron ≃ₜ K₂.polyhedron), K₂.IsFinite ∧ K₂.polyhedron ⊆ V ∧
      IsPLHomeomorph K K₂ f ∧ ∀ x : K.polyhedron, dist (f x).1 (h x.1) < 4 * η := by
  classical
  set S := (K.skeleton 1).polyhedron with hS
  have hSK : S ⊆ K.polyhedron := sk_sub K
  have hskf : (K.skeleton 1).IsFinite := sk_fin _ hK 1
  have hSc : IsCompact S := poly_compact _ hskf
  have hvS : ∀ v ∈ K.vertices, v ∈ (K.skeleton 1).vertices ∧ v ∈ S := by
    intro v hv
    simp only [EuclideanComplex.vertices, mem_iUnion] at hv
    obtain ⟨ρ, hρ, hv⟩ := hv
    have hai : AffineIndependent ℝ (fun u : ({v} : Finset (E 2)) => (u : E 2)) :=
      ρ.affineIndep.mono (by simpa using hv)
    let s : Simplex 2 := ⟨{v}, Finset.singleton_nonempty v, hai⟩
    have hs : s ∈ (K.skeleton 1).simplices := ⟨K.face_closed hρ (Finset.singleton_subset_iff.2 hv), by
      show ({v} : Finset (E 2)).card - 1 ≤ 1; simp⟩
    constructor
    · simp only [EuclideanComplex.vertices, mem_iUnion]; exact ⟨s, hs, by simp [s]⟩
    · exact carrier_sub _ hs (vertex_mem (Finset.mem_singleton_self v))
  have hvfin : K.vertices.Finite := hK.biUnion fun σ _ => Finset.finite_toSet _
  -- separation constants
  have h1 : ∀ p : Simplex 2 × E 2, ∃ δ > 0, p.1 ∈ K.simplices → p.1.dim = 2 → p.2 ∈ K.vertices → p.2 ∉ p.1.carrier →
      ∀ φ : E 2 → E 2, (∀ x ∈ frontier p.1.carrier, dist (φ x) (h x) < δ) → ∀ I : Set (E 2),
      IsOpen I → Bornology.IsBounded I → frontier I = φ '' frontier p.1.carrier → h p.2 ∉ I := by
    rintro ⟨σ, v⟩
    by_cases hh : σ ∈ K.simplices ∧ σ.dim = 2 ∧ v ∈ K.vertices ∧ v ∉ σ.carrier
    · obtain ⟨a, b, c, d⟩ := hh
      obtain ⟨δ, h1, h2⟩ := sep hc hi hop σ b ((carrier_sub K a).trans hKU) (hKU (hSK (hvS v c).2)) d
      exact ⟨δ, h1, fun _ _ _ _ => h2⟩
    · exact ⟨1, one_pos, fun a b c d => absurd ⟨a, b, c, d⟩ hh⟩
  choose δ hδ0 hδ using h1
  obtain ⟨ε, hε0, hεη, hε⟩ : ∃ ε > 0, ε ≤ η ∧ ∀ p ∈ hK.toFinset ×ˢ hvfin.toFinset, ε ≤ δ p := by
    let s := hK.toFinset ×ˢ hvfin.toFinset
    rcases s.eq_empty_or_nonempty with hs | hs
    · exact ⟨η, hη, le_rfl, fun p hp => by have : p ∈ s := hp; rw [hs] at this; simp at this⟩
    · refine ⟨min η (s.inf' hs δ), lt_min hη ((Finset.lt_inf'_iff hs).2 fun p _ => hδ0 p), min_le_left _ _,
        fun p hp => (min_le_right _ _).trans (Finset.inf'_le _ hp)⟩
  -- approximate the skeleton
  have hemb : Topology.IsEmbedding (fun x : (K.skeleton 1).polyhedron => h x.1) :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (hc.comp_continuous continuous_subtype_val fun x => hKU (hSK x.2))
      (fun x y hxy => Subtype.ext (hi (hKU (hSK x.2)) (hKU (hSK y.2)) hxy))
      (by
        have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
        exact (hc.comp_continuous continuous_subtype_val fun x => hKU (hSK x.2)).isClosedMap)).isEmbedding
  obtain ⟨P, f, f1, f2, f3⟩ := Moise.pl_approx_1complex_plane_finite (K.skeleton 1) hskf (fun σ h => h.2) _ hemb hε0
  set φ : E 2 → E 2 := M7.ext f with hφ
  have hφS : ∀ x : S, φ x.1 = (f x).1 := fun x => ext_eq f x
  have hφpa : PA S φ := pa_of_pl hskf f1 φ hφS
  have hφi : InjOn φ S := by
    intro x hx y hy hxy
    rw [hφS ⟨x, hx⟩, hφS ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (f.injective (Subtype.ext hxy))
  have hφc := hφpa.continuousOn
  have hφd : ∀ x ∈ S, dist (φ x) (h x) < ε := fun x hx => by rw [hφS ⟨x, hx⟩]; exact f2 ⟨x, hx⟩
  have hφv : ∀ v ∈ K.vertices, φ v = h v := fun v hv => by
    rw [hφS ⟨v, (hvS v hv).2⟩]; exact f3 v (hvS v hv).1 (hvS v hv).2
  -- cells
  have hcell : ∀ σ : Simplex 2, ∃ (I : Set (E 2)) (G : E 2 → E 2), σ ∈ K.simplices → σ.dim = 2 →
      IsOpen I ∧ IsConnected I ∧ Bornology.IsBounded I ∧ frontier I = φ '' frontier σ.carrier ∧
      PA σ.carrier G ∧ InjOn G σ.carrier ∧ (∀ x ∈ frontier σ.carrier, G x = φ x) ∧ ∀ x ∈ interior σ.carrier, G x ∈ I := by
    intro σ
    by_cases hh : σ ∈ K.simplices ∧ σ.dim = 2
    · obtain ⟨a, b⟩ := hh
      have hfr := fr_sk K a b
      obtain ⟨I, O, i1, _, i2, _, i3, _, _, _, i4⟩ := jor σ b φ (hφc.mono hfr) (hφi.mono hfr)
      have hpa : PA (frontier σ.carrier) φ := by
        rw [← bd_eq σ b]
        exact hφpa.mono _ (sk_fin _ (fc_fin σ) 1) (by rw [bd_eq σ b]; exact hfr)
      obtain ⟨G, hG⟩ := cell σ b φ hpa (hφi.mono hfr) I i1 i2 i3 i4
      exact ⟨I, G, fun _ _ => ⟨i1, i2, i3, i4, hG⟩⟩
    · exact ⟨∅, id, fun a b => absurd ⟨a, b⟩ hh⟩
  choose I G hIG using hcell
  have hout : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ y ∈ S, y ∉ frontier σ.carrier → φ y ∉ I σ := by
    intro σ hσ hd y hy hyσ
    obtain ⟨i1, i2, i3, i4, _⟩ := hIG σ hσ hd
    refine skel_out K hφc hφi hσ hd i4 (fun v hv hvσ => ?_) hy hyσ
    rw [hφv v hv]
    refine hδ (σ, v) hσ hd hv hvσ φ (fun x hx => ?_) (I σ) i1 i3 i4
    exact (hφd x (fr_sk K hσ hd hx)).trans_le (hε (σ, v) (Finset.mem_product.2
      ⟨hK.mem_toFinset.2 hσ, hvfin.mem_toFinset.2 hv⟩))
  have hout' : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ y ∈ S, φ y ∉ I σ := by
    intro σ hσ hd y hy
    by_cases hyσ : y ∈ frontier σ.carrier
    · obtain ⟨i1, i2, i3, i4, _⟩ := hIG σ hσ hd
      have : φ y ∈ frontier (I σ) := i4 ▸ ⟨y, hyσ, rfl⟩
      rw [i1.frontier_eq] at this; exact this.2
    · exact hout σ hσ hd y hy hyσ
  have hsub : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ τ ∈ K.simplices, τ.dim = 2 → (I σ ∩ I τ).Nonempty → I σ ⊆ I τ := by
    intro σ hσ hd τ hτ hd' hne
    obtain ⟨i1, i2, i3, i4, _⟩ := hIG σ hσ hd
    obtain ⟨j1, j2, j3, j4, _⟩ := hIG τ hτ hd'
    by_contra hcon
    obtain ⟨z, hz, hzn⟩ := not_subset.1 hcon
    obtain ⟨y, hy, hyf⟩ := ifn i2.isPreconnected hne ⟨z, hz, hzn⟩
    rw [j4] at hyf
    obtain ⟨x, hx, rfl⟩ := hyf
    exact hout' σ hσ hd x (fr_sk K hτ hd' hx) hy
  have hdisj : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ τ ∈ K.simplices, τ.dim = 2 → (I σ ∩ I τ).Nonempty → σ = τ := by
    intro σ hσ hd τ hτ hd' hne
    have he : I σ = I τ := (hsub σ hσ hd τ hτ hd' hne).antisymm (hsub τ hτ hd' σ hσ hd (by rwa [inter_comm]))
    obtain ⟨_, _, _, i4, _⟩ := hIG σ hσ hd
    obtain ⟨_, _, _, j4, _⟩ := hIG τ hτ hd'
    rw [he, j4] at i4
    have hff : frontier σ.carrier ⊆ frontier τ.carrier := by
      intro x hx
      have : φ x ∈ φ '' frontier τ.carrier := i4 ▸ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := this
      exact hφi (fr_sk K hτ hd' hy) (fr_sk K hσ hd hx) hxy ▸ hy
    refine face_dim (fun v hv => ?_) (by rw [hd, hd'])
    refine vert_in K hτ hσ hv ((carrier_compact τ).isClosed.frontier_subset (hff ?_))
    have hai : AffineIndependent ℝ (fun u : ({v} : Finset (E 2)) => (u : E 2)) :=
      σ.affineIndep.mono (by simpa using hv)
    let s : Simplex 2 := ⟨{v}, Finset.singleton_nonempty v, hai⟩
    exact face_fr hd (τ := s) (Finset.singleton_subset_iff.2 hv) (by
      show ({v} : Finset (E 2)).card - 1 ≤ 1; simp) (vertex_mem (Finset.mem_singleton_self v))
  -- the global map
  let F : E 2 → E 2 := fun x => if hx : ∃ σ ∈ K.simplices, σ.dim = 2 ∧ x ∈ interior σ.carrier then G hx.choose x else φ x
  have hFi : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ x ∈ interior σ.carrier, F x = G σ x := by
    intro σ hσ hd x hx
    have hh : ∃ σ ∈ K.simplices, σ.dim = 2 ∧ x ∈ interior σ.carrier := ⟨σ, hσ, hd, hx⟩
    simp only [F, dif_pos hh]
    obtain ⟨a, b, c⟩ := hh.choose_spec
    rw [int_unique K a hσ hd hx (interior_subset c)]
  have hFS : ∀ x ∈ S, F x = φ x := by
    intro x hx
    have hh : ¬ ∃ σ ∈ K.simplices, σ.dim = 2 ∧ x ∈ interior σ.carrier := by
      rintro ⟨σ, a, b, c⟩
      obtain ⟨ρ, ⟨r1, r2⟩, hxρ⟩ := mem_poly.1 hx
      have := int_unique K r1 a b c hxρ
      subst this; omega
    simp only [F, dif_neg hh]
  have hFσ : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ x ∈ σ.carrier, F x = G σ x := by
    intro σ hσ hd x hx
    by_cases hxi : x ∈ interior σ.carrier
    · exact hFi σ hσ hd x hxi
    · have hxf : x ∈ frontier σ.carrier := by rw [(carrier_compact σ).isClosed.frontier_eq]; exact ⟨hx, hxi⟩
      obtain ⟨_, _, _, _, _, _, i7, _⟩ := hIG σ hσ hd
      rw [i7 x hxf]; exact hFS x (fr_sk K hσ hd hxf)
  have hFpa : PA K.polyhedron F := by
    refine glue K hK F fun κ hκ => ?_
    obtain ⟨σ, hσ, hd, hf⟩ := hpure κ hκ
    obtain ⟨_, _, _, _, i5, _⟩ := hIG σ hσ hd
    exact ⟨σ, hσ, face_carrier hf, i5.congr (hFσ σ hσ hd)⟩
  have hcase : ∀ x ∈ K.polyhedron, x ∈ S ∨ ∃ σ ∈ K.simplices, σ.dim = 2 ∧ x ∈ interior σ.carrier := by
    intro x hx
    obtain ⟨κ, hκ, hx⟩ := mem_poly.1 hx
    obtain ⟨σ, hσ, hd, hf⟩ := hpure κ hκ
    by_cases hxi : x ∈ interior σ.carrier
    · exact Or.inr ⟨σ, hσ, hd, hxi⟩
    · exact Or.inl (fr_sk K hσ hd (by
        rw [(carrier_compact σ).isClosed.frontier_eq]; exact ⟨face_carrier hf hx, hxi⟩))
  have hFinI : ∀ σ ∈ K.simplices, σ.dim = 2 → ∀ x ∈ interior σ.carrier, F x ∈ I σ := by
    intro σ hσ hd x hx
    obtain ⟨_, _, _, _, _, _, _, i8⟩ := hIG σ hσ hd
    rw [hFi σ hσ hd x hx]; exact i8 x hx
  have hFinj : InjOn F K.polyhedron := by
    intro x hx y hy hxy
    rcases hcase x hx with hx' | ⟨σ, hσ, hd, hx'⟩ <;> rcases hcase y hy with hy' | ⟨τ, hτ, hd', hy'⟩
    · rw [hFS x hx', hFS y hy'] at hxy; exact hφi hx' hy' hxy
    · have := hFinI τ hτ hd' y hy'
      rw [← hxy, hFS x hx'] at this
      exact absurd this (hout' τ hτ hd' x hx')
    · have := hFinI σ hσ hd x hx'
      rw [hxy, hFS y hy'] at this
      exact absurd this (hout' σ hσ hd y hy')
    · have h1 := hFinI σ hσ hd x hx'
      have h2 := hFinI τ hτ hd' y hy'
      rw [← hxy] at h2
      have := hdisj σ hσ hd τ hτ hd' ⟨_, h1, h2⟩
      subst this
      obtain ⟨_, _, _, _, _, i6, _, _⟩ := hIG σ hσ hd
      rw [hFi σ hσ hd x hx', hFi σ hσ hd y hy'] at hxy
      exact i6 (interior_subset hx') (interior_subset hy') hxy
  have hFd : ∀ x ∈ K.polyhedron, dist (F x) (h x) < 4 * η := by
    intro x hx
    rcases hcase x hx with hx' | ⟨σ, hσ, hd, hx'⟩
    · rw [hFS x hx']; linarith [hφd x hx']
    · obtain ⟨v, hv⟩ := carrier_nonempty σ
      obtain ⟨_, _, i3, i4, _⟩ := hIG σ hσ hd
      have hb : I σ ⊆ closedBall (h v) (2 * η) := by
        refine inside_ball i3 (by positivity) ?_
        rw [i4]; rintro _ ⟨y, hy, rfl⟩
        have h1 := hφd y (fr_sk K hσ hd hy)
        have h2 := hmesh σ hσ y ((carrier_compact σ).isClosed.frontier_subset hy) v hv
        rw [mem_closedBall]
        linarith [dist_triangle (φ y) (h y) (h v)]
      have h1 := hb (hFinI σ hσ hd x hx')
      have h2 := hmesh σ hσ v hv x (interior_subset hx')
      rw [mem_closedBall] at h1
      linarith [dist_triangle (F x) (h v) (h x)]
  obtain ⟨K₂, f', a1, a2, a3, a4⟩ := hFpa.image K hK Subset.rfl hFinj
  refine ⟨K₂, f', a1, ?_, a2, fun x => by rw [a3]; exact hFd x.1 x.2⟩
  rw [a4]; rintro _ ⟨x, hx, rfl⟩
  exact hV x hx _ (hFd x hx)
end

/-- small pure complexes around a compact set -/
lemma pure_nbhd (C : Set (E 2)) (hC : IsCompact C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : EuclideanComplex 2, K.IsFinite ∧ C ⊆ K.polyhedron ∧ (∀ x ∈ K.polyhedron, ∃ c ∈ C, dist x c < δ) ∧
      (∀ κ ∈ K.simplices, ∃ σ ∈ K.simplices, σ.dim = 2 ∧ κ.IsFace σ) ∧
      ∀ σ ∈ K.simplices, ∀ x ∈ σ.carrier, ∀ y ∈ σ.carrier, dist x y < δ := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  set M := |R| + 1 with hM
  have hMp : 0 < M := by positivity
  set a : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-M, -M] with ha
  set b : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 * M, -M] with hb
  set c : E 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-M, 3 * M] with hc
  obtain ⟨T, t1, t2⟩ := ind3 a b c (by simp [ha, hb, hc]; linarith)
  have hCT : C ⊆ T.carrier := by
    intro x hx
    have h1 := hR hx
    rw [mem_closedBall_zero_iff] at h1
    have h2 : ∀ i, |x i| ≤ M := fun i => by
      have := PiLp.norm_apply_le x i
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self R]
    have h3 := abs_le.1 (h2 0); have h4 := abs_le.1 (h2 1)
    unfold Simplex.carrier
    rw [t1]
    have key := (convex_convexHull ℝ ({a, b, c} : Set (E 2))).sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![(2 * M - x 0 - x 1) / (4 * M), (x 0 + M) / (4 * M), (x 1 + M) / (4 * M)]) (z := ![a, b, c])
      (by
        intro i _; fin_cases i
        · exact div_nonneg (by linarith) (by positivity)
        · exact div_nonneg (by linarith) (by positivity)
        · exact div_nonneg (by linarith) (by positivity))
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp; ring)
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    convert key using 1
    ext i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [ha, hb, hc]; field_simp; ring
    · simp [ha, hb, hc]; field_simp; ring
  obtain ⟨K', k1, k2, k3⟩ := Moise.exists_subdivision_mesh_lt (fc T) (fc_fin T) hδ
  have hKT : K'.polyhedron = T.carrier := k2.1.trans (fc_poly T)
  -- purity
  have hpure : ∀ x ∈ T.carrier, ∃ σ ∈ K'.simplices, σ.dim = 2 ∧ x ∈ σ.carrier := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed (⋃ σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim = 2}, σ.carrier) :=
      (k1.subset fun σ h => h.1).isClosed_biUnion fun σ _ => (carrier_compact σ).isClosed
    have hx' : x ∈ closure (interior T.carrier) := by
      rw [(conv 2 T).closure_interior_eq_closure_of_nonempty_interior (int_ne T t2)]; exact subset_closure hx
    have hxo : x ∈ (⋃ σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim = 2}, σ.carrier)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]; exact fun σ h hxs => hcon σ h.1 h.2 hxs
    obtain ⟨y, hy⟩ := mem_closure_iff.1 hx' _ hcl.isOpen_compl hxo
    set W := (⋃ σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim = 2}, σ.carrier)ᶜ ∩ interior T.carrier with hW
    have hWo : IsOpen W := hcl.isOpen_compl.inter isOpen_interior
    have hWs : W ⊆ ⋃ σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim ≤ 1}, σ.carrier := by
      rintro z ⟨hz1, hz2⟩
      have : z ∈ K'.polyhedron := hKT ▸ interior_subset hz2
      obtain ⟨σ, hσ, hz⟩ := mem_poly.1 this
      refine mem_biUnion (show σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim ≤ 1} from ⟨hσ, ?_⟩) hz
      by_contra hcon'
      exact hz1 (mem_biUnion (show σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim = 2} from ⟨hσ, by have := dim_le2 σ; omega⟩) hz)
    have hnull : MeasureTheory.volume (⋃ σ ∈ {σ | σ ∈ K'.simplices ∧ σ.dim ≤ 1}, σ.carrier) = 0 := by
      rw [MeasureTheory.measure_biUnion_null_iff (k1.subset fun σ h => h.1).countable]
      rintro σ ⟨_, hd⟩
      refine MeasureTheory.measure_mono_null (convexHull_subset_affineSpan _)
        (MeasureTheory.Measure.addHaar_affineSubspace _ _ fun htop => ?_)
      have h1 : affineSpan ℝ (range fun v : σ.vertices => (v : E 2)) = ⊤ := by
        rw [show range (fun v : σ.vertices => (v : E 2)) = (σ.vertices : Set (E 2)) from Subtype.range_coe]; exact htop
      rw [σ.affineIndep.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, dim_card] at h1
      simp at h1; omega
    have := (hWo.measure_eq_zero_iff MeasureTheory.volume).1 (MeasureTheory.measure_mono_null hWs hnull)
    rw [this] at hy; exact hy
  have hdist : ∀ σ ∈ K'.simplices, ∀ x ∈ σ.carrier, ∀ y ∈ σ.carrier, dist x y < δ := fun σ hσ x hx y hy =>
    (dist_le_diam_of_mem (carrier_compact σ).isBounded hx hy).trans_lt (k3 σ hσ)
  refine ⟨sc K' k1 fun σ => σ.dim = 2 ∧ (σ.carrier ∩ C).Nonempty, k1.subset fun _ h => h.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨σ, hσ, hd, hxσ⟩ := hpure x (hCT hx)
    exact mem_poly.2 ⟨σ, ⟨hσ, σ, hσ, ⟨hd, x, hxσ, hx⟩, Finset.Subset.refl _⟩, hxσ⟩
  · intro x hx
    obtain ⟨κ, ⟨_, σ, hσ, ⟨hd, c, hcσ, hcC⟩, hf⟩, hx⟩ := mem_poly.1 hx
    exact ⟨c, hcC, hdist σ hσ x (face_carrier hf hx) c hcσ⟩
  · rintro κ ⟨hκ, σ, hσ, ⟨hd, hh⟩, hf⟩
    exact ⟨σ, ⟨hσ, σ, hσ, ⟨hd, hh⟩, Finset.Subset.refl _⟩, hd, hf⟩
  · exact fun σ hσ => hdist σ hσ.1

end M7

theorem solution
    (U V : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) (hV : IsOpen V)
    (h : U ≃ₜ V) (C : Set (EuclideanSpace ℝ (Fin 2)))
    (hC_compact : IsCompact C) (hCU : C ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₁ K₂ : EuclideanComplex 2) (hK₁U : K₁.polyhedron ⊆ U),
      K₁.IsFinite ∧ K₂.IsFinite ∧ C ⊆ K₁.polyhedron ∧ K₂.polyhedron ⊆ V ∧
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧
        ∀ x : K₁.polyhedron, x.1 ∈ C →
          dist (f x).1 (h ⟨x.1, hK₁U x.2⟩).1 < ε := by
  set H := M7.ext h with hH
  have hHU : ∀ x (hx : x ∈ U), H x = (h ⟨x, hx⟩).1 := fun x hx => M7.ext_eq' h hx
  have hc : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict H = fun x => (h x).1 := by ext1 x; exact M7.ext_eq h x
    rw [this]; exact continuous_subtype_val.comp h.continuous
  have hi : InjOn H U := by
    intro x hx y hy hxy
    rw [hHU x hx, hHU y hy] at hxy
    exact congrArg Subtype.val (h.injective (Subtype.ext hxy))
  have hop : ∀ W ⊆ U, IsOpen W → IsOpen (H '' W) := by
    intro W hW hWo
    have : H '' W = Subtype.val '' (h '' (Subtype.val ⁻¹' W)) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨h ⟨x, hW hx⟩, ⟨_, hx, rfl⟩, (hHU x _).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, hx, hHU x.1 x.2⟩
    rw [this]
    exact hV.isOpenMap_subtype_val _ (h.isOpenMap _ (hWo.preimage continuous_subtype_val))
  obtain ⟨r, hr, hrU⟩ := hC_compact.exists_cthickening_subset_open hU hCU
  have hD : IsCompact (cthickening r C) := hC_compact.cthickening
  have hHD : IsCompact (H '' cthickening r C) := hD.image_of_continuousOn (hc.mono hrU)
  obtain ⟨s, hs, hsV⟩ := hHD.exists_cthickening_subset_open hV (by
    rintro _ ⟨x, hx, rfl⟩; rw [hHU x (hrU hx)]; exact (h _).2)
  set η := min ε s / 4 with hη
  have hη0 : 0 < η := by have := lt_min hε hs; positivity
  have huc := hD.uniformContinuousOn_of_continuous (hc.mono hrU)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδη⟩ := huc η hη0
  obtain ⟨K, k1, k2, k3, k4, k5⟩ := M7.pure_nbhd C hC_compact (lt_min hδ hr)
  have hKD : K.polyhedron ⊆ cthickening r C := by
    intro x hx
    obtain ⟨c, hc, hd⟩ := k3 x hx
    exact mem_cthickening_of_dist_le x c r C hc (hd.le.trans (min_le_right _ _))
  have hKU := hKD.trans hrU
  have h4 : 4 * η = min ε s := by rw [hη]; ring
  obtain ⟨K₂, f, a1, a2, a3, a4⟩ := M7.main K (V := V) hc hi hop k1 hKU k4 hη0 (fun σ hσ x hx y hy =>
    hδη x (hKD (M7.carrier_sub K hσ hx)) y (hKD (M7.carrier_sub K hσ hy)) ((k5 σ hσ x hx y hy).trans_le (min_le_left _ _)))
    (fun x hx y hy => hsV (mem_cthickening_of_dist_le y (H x) s _ ⟨x, hKD hx, rfl⟩
      (by rw [h4] at hy; exact hy.le.trans (min_le_right _ _))))
  refine ⟨K, K₂, hKU, k1, a1, k2, a2, f, a3, fun x _ => ?_⟩
  rw [← hHU]; exact (a4 x).trans_le (by rw [h4]; exact min_le_left _ _)
