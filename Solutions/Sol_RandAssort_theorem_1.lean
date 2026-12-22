import Mathlib
import Definitions.Def_RandAssort_Model
import Definitions.Def_RandAssort_RevenueVectors

open MeasureTheory

namespace RandAssortSol
open RandAssort

/-- Weak separation of the origin from a nonempty convex set in finite dimension. -/
lemma weak_sep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : Convex ℝ C) (hne : C.Nonempty) (h0 : (0 : V) ∉ C) :
    ∃ l : V →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ x ∈ C, 0 ≤ l x := by
  by_cases hint : (interior C).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior
      (fun h => h0 (interior_subset h))
    refine ⟨-(f : V →ₗ[ℝ] ℝ), ?_, ?_⟩
    · intro h
      obtain ⟨a, ha⟩ := hint
      have h1 := hf a ha
      have h2 : (-(f : V →ₗ[ℝ] ℝ)) a = 0 := by rw [h]; rfl
      simp at h1 h2
      linarith
    · intro x hx
      have hcl : x ∈ closure (interior C) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior hint]
        exact subset_closure hx
      have : closure (interior C) ⊆ {y | f y ≤ 0} := by
        refine closure_minimal ?_ (isClosed_le f.continuous continuous_const)
        intro y hy
        have := hf y hy
        simp at this
        exact this.le
      have h3 : f x ≤ 0 := this hcl
      simpa using h3
  · have hspan : affineSpan ℝ C ≠ ⊤ := fun h =>
      hint ((hC.interior_nonempty_iff_affineSpan_eq_top).2 h)
    obtain ⟨x0, hx0⟩ := hne
    have hx0' : x0 ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx0
    have hdir : (affineSpan ℝ C).direction ≠ ⊤ := fun h =>
      hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x0, hx0'⟩).1 h)
    obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hdir)
    have hconst : ∀ x ∈ C, l x = l x0 := by
      intro x hx
      have h1 : x -ᵥ x0 ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) hx0'
      have h2 : l (x - x0) = 0 := hker h1
      rw [map_sub] at h2
      linarith
    rcases le_total 0 (l x0) with h | h
    · exact ⟨l, hl, fun x hx => by rw [hconst x hx]; exact h⟩
    · exact ⟨-l, neg_ne_zero.2 hl, fun x hx => by
        rw [LinearMap.neg_apply, hconst x hx]; linarith⟩

universe v
/-- A barycenter lies in every convex set containing all values (no closedness), finite dimension:
version with zero mean. -/
lemma zero_mem_of_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ (d : ℕ) (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = d → ∀ (f : Ω → V) (C : Set V), Convex ℝ C → (∀ ω, f ω ∈ C) →
      Integrable f μ → ∫ ω, f ω ∂μ = 0 → (0 : V) ∈ C := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hd f C hC hfC hf hmean
  by_contra h0
  have hΩ : Nonempty Ω := μ.nonempty_of_neZero
  obtain ⟨l, hl0, hl⟩ := weak_sep hC (hΩ.elim fun ω => ⟨f ω, hfC ω⟩) h0
  let L : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap l
  have hLint : ∫ ω, L (f ω) ∂μ = 0 := by
    rw [L.integral_comp_comm hf, hmean, map_zero]
  have hae : (fun ω => L (f ω)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => hl _ (hfC ω)) (L.integrable_comp hf)).1 hLint
  obtain ⟨ω0, hω0⟩ := hae.exists
  have hω0' : f ω0 ∈ LinearMap.ker l := hω0
  classical
  let g : Ω → LinearMap.ker l := fun ω =>
    if h : f ω ∈ LinearMap.ker l then ⟨f ω, h⟩ else ⟨f ω0, hω0'⟩
  have hgf : (fun ω => ((g ω : LinearMap.ker l) : V)) =ᵐ[μ] f := by
    filter_upwards [hae] with ω hω
    have : f ω ∈ LinearMap.ker l := hω
    simp only [g, dif_pos this]
  have hgint' : Integrable (fun ω => ((g ω : LinearMap.ker l) : V)) μ := hf.congr hgf.symm
  have hcl : IsClosed ((LinearMap.ker l : Submodule ℝ V) : Set V) :=
    Submodule.closed_of_finiteDimensional _
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LinearMap.ker l)
  let π : V →L[ℝ] LinearMap.ker l :=
    LinearMap.toContinuousLinearMap (Submodule.linearProjOfIsCompl _ P hP)
  have hπ : ∀ x : LinearMap.ker l, π x = x := fun x =>
    Submodule.linearProjOfIsCompl_apply_left hP x
  have hgint : Integrable g μ := by
    have := π.integrable_comp hgint'
    simpa [hπ] using this
  have hgmean : ∫ ω, g ω ∂μ = 0 := by
    have h1 := π.integral_comp_comm hgint'
    simp only [hπ] at h1
    rw [h1, integral_congr_ae hgf, hmean, map_zero]
  have hlt : Module.finrank ℝ (LinearMap.ker l) < d := by
    rw [← hd]
    refine Submodule.finrank_lt ?_
    exact fun h => hl0 (LinearMap.ker_eq_top.1 h)
  have := ih _ hlt (LinearMap.ker l) rfl g ((LinearMap.ker l).subtype ⁻¹' C)
    (hC.linear_preimage _) (fun ω => by
      by_cases h : f ω ∈ LinearMap.ker l
      · simp only [g, h, dif_pos, Set.mem_preimage]; exact hfC ω
      · simp only [g, h, dif_neg, Set.mem_preimage, not_false_iff]; exact hfC ω0) hgint hgmean
  exact h0 (by simpa using this)

lemma integral_mem_convex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : Ω → V) (C : Set V) (hC : Convex ℝ C) (hfC : ∀ ω, f ω ∈ C) (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ ∈ C := by
  have := zero_mem_of_integral μ _ V rfl (fun ω => f ω - ∫ ω, f ω ∂μ)
    ((fun x => x + ∫ ω, f ω ∂μ) ⁻¹' C) (hC.translate_preimage_left _)
    (fun ω => by simpa using hfC ω) (hf.sub (integrable_const _))
    (by rw [integral_sub hf (integrable_const _)]; simp)
  simpa using this

lemma sum_ext_emb {ι κ W : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid W] (e : ι ↪ κ)
    (F : κ → W) (hF : ∀ j, j ∉ Set.range e → F j = 0) : ∑ j, F j = ∑ i, F (e i) := by
  rw [← Finset.sum_map Finset.univ e F]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hF j ?_)
  rintro ⟨i, rfl⟩
  exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ _))

/-- Carathéodory with a fixed number of points, for the convex hull of a range. -/
lemma carath {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} [Nonempty X] (z : X → V) {x : V} (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ (w : Fin (Module.finrank ℝ V + 1) → ℝ) (u : Fin (Module.finrank ℝ V + 1) → X),
      w ∈ stdSimplex ℝ (Fin (Module.finrank ℝ V + 1)) ∧ ∑ j, w j • z (u j) = x := by
  classical
  obtain ⟨ι, _, y, w, hy, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (Module.finrank ℝ V + 1)) := by
    rw [Fintype.card_fin]
    exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose t ht using fun i => hy ⟨i, rfl⟩
  have hE : ∀ i, Function.extend e w 0 (e i) = w i := fun i => e.injective.extend_apply _ _ _
  have hE0 : ∀ j, j ∉ Set.range e → Function.extend e w 0 j = 0 := fun j hj =>
    Function.extend_apply' _ _ _ hj
  refine ⟨Function.extend e w 0, Function.extend e t (fun _ => Classical.arbitrary X),
    ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [hE]; exact (hw i).le
    · rw [hE0 j hj]
  · have := sum_ext_emb e (Function.extend e w 0) hE0
    rw [this]; simpa [hE] using hw1
  · have := sum_ext_emb e (fun j => Function.extend e w 0 j •
      z (Function.extend e t (fun _ => Classical.arbitrary X) j)) (fun j hj => by
        simp [hE0 j hj])
    rw [this, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hE, e.injective.extend_apply]
    rw [ht]

lemma conv_ref {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (I : Instance n E) (hI : I.IsValid) (c : ℝ) :
    (∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
        Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
        ∫ u, I.R S u ∂(Q : Measure I.U) ≤ c) ↔
      ∃ R' ∈ convexHull ℝ I.revSet, ∀ S : I.S, R' S ≤ c := by
  constructor
  · rintro ⟨Q, hQ⟩
    have hint : Integrable (fun u : I.U => fun S : I.S => I.R S u) (Q : Measure I.U) :=
      Integrable.of_eval fun S : I.S => (hQ S S.2).1
    refine ⟨∫ u, (fun S : I.S => I.R S u) ∂(Q : Measure I.U),
      integral_mem_convex _ _ _ (convex_convexHull ℝ _)
        (fun u => subset_convexHull ℝ _ ⟨u, rfl⟩) hint, fun S => ?_⟩
    rw [eval_integral (fun S : I.S => (hQ S S.2).1)]
    exact (hQ S S.2).2
  · rintro ⟨R', hR', hc⟩
    have : Nonempty I.U := hI.U_nonempty.to_subtype
    obtain ⟨w, u, hw, hsum⟩ := carath _ hR'
    let μ : Measure I.U := ∑ j, ENNReal.ofReal (w j) • Measure.dirac (u j)
    have hμ : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw.1 j), hw.2, ENNReal.ofReal_one]
    have hi : ∀ (S : I.S) (j), Integrable (fun u : I.U => I.R S u)
        (ENNReal.ofReal (w j) • Measure.dirac (u j)) := fun S j =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨⟨μ, hμ⟩, fun S hS => ⟨?_, ?_⟩⟩
    · change Integrable (fun u : I.U => I.R S u) μ
      exact integrable_finsetSum_measure.2 fun j _ => hi ⟨S, hS⟩ j
    · change ∫ u, I.R S u ∂μ ≤ c
      rw [integral_finsetSum_measure fun j _ => hi ⟨S, hS⟩ j]
      have h1 := hc ⟨S, hS⟩
      rw [← hsum] at h1
      refine le_of_eq_of_le ?_ h1
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw.1 j)]
      rfl

lemma R_nonneg {n : ℕ} {E : Type*} [TopologicalSpace E] (I : Instance n E) (hI : I.IsValid)
    (S : I.S) (u : I.U) : 0 ≤ I.R S u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hI.r_pos i).le (hI.C_nonneg S S.2 u u.2 _)

/-- The worst case value of `p` is below `p ⬝ R'` for every `R' ∈ conv ℛ`. -/
lemma RstarP_le {n : ℕ} {E : Type*} [TopologicalSpace E] (I : Instance n E) (hI : I.IsValid)
    (p : stdSimplex ℝ I.S) {R' : I.S → ℝ} (hR' : R' ∈ convexHull ℝ I.revSet) :
    I.RstarP p ≤ ∑ S : I.S, (p : I.S → ℝ) S * R' S := by
  have hb : BddBelow (Set.range fun u : I.U => I.Rp p u) := ⟨0, by
    rintro _ ⟨u, rfl⟩
    exact Finset.sum_nonneg fun S _ => mul_nonneg (p.2.1 S) (R_nonneg I hI S u)⟩
  have hconv : Convex ℝ {R : I.S → ℝ | I.RstarP p ≤ ∑ S : I.S, (p : I.S → ℝ) S * R S} := by
    refine convex_halfSpace_ge (f := fun R : I.S → ℝ => ∑ S : I.S, (p : I.S → ℝ) S * R S) ?_ _
    constructor
    · intro x y; simp [mul_add, Finset.sum_add_distrib]
    · intro a x; simp [Finset.mul_sum, mul_left_comm]
  refine convexHull_min ?_ hconv hR'
  rintro _ ⟨u, rfl⟩
  exact ciInf_le hb u

lemma simplex_sum_le {ι : Type*} [Fintype ι] (p : stdSimplex ℝ ι) {x : ι → ℝ} {c : ℝ}
    (h : ∀ i, x i ≤ c) : ∑ i, (p : ι → ℝ) i * x i ≤ c := by
  calc ∑ i, (p : ι → ℝ) i * x i ≤ ∑ i, (p : ι → ℝ) i * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.2.1 i)
    _ = c := by
        have h1 : ∑ i, (p : ι → ℝ) i = 1 := p.2.2
        rw [← Finset.sum_mul, h1, one_mul]

lemma Rrand_le {n : ℕ} {E : Type*} [TopologicalSpace E] (I : Instance n E) (hI : I.IsValid)
    {R' : I.S → ℝ} (hR' : R' ∈ convexHull ℝ I.revSet) {c : ℝ} (hc : ∀ S, R' S ≤ c) :
    I.Rrand ≤ c := by
  classical
  have : Nonempty I.S := hI.S_nonempty.to_subtype
  have : Nonempty (stdSimplex ℝ I.S) :=
    ⟨⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I.S)⟩⟩
  exact ciSup_le fun p => (RstarP_le I hI p hR').trans (simplex_sum_le p hc)

lemma lsc_mul {X : Type*} [TopologicalSpace X] {w r : X → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (hr : LowerSemicontinuous r) :
    LowerSemicontinuous fun x => w x * r x := by
  intro x y hy
  have hy' : y < w x * r x := hy
  have hcont : Filter.Tendsto (fun s => w x * s) (nhdsWithin (r x) (Set.Iio (r x)))
      (nhds (w x * r x)) :=
    ((continuous_const.mul continuous_id).tendsto (r x)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2⟩ := ((hcont.eventually (lt_mem_nhds hy')).and self_mem_nhdsWithin).exists
  have h1 : ∀ᶠ x' in nhds x, y < w x' * s :=
    ((hw.mul continuous_const).tendsto x).eventually (lt_mem_nhds hs1)
  filter_upwards [h1, hr x s hs2] with x' ha hb
  exact ha.trans_le (mul_le_mul_of_nonneg_left hb.le (hw0 x'))

/-- The minimum over `conv ℛ` of the maximal coordinate is attained. -/
lemma exists_min {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Instance n E) (hI : I.IsValid)
    (hlsc : ∀ S ∈ I.S, LowerSemicontinuousOn (fun u => I.R S u) I.U) :
    ∃ R₀ ∈ convexHull ℝ I.revSet, ∀ R ∈ convexHull ℝ I.revSet,
      (⨆ S : I.S, R₀ S) ≤ ⨆ S : I.S, R S := by
  have : Nonempty I.U := hI.U_nonempty.to_subtype
  have : Nonempty I.S := hI.S_nonempty.to_subtype
  have : CompactSpace I.U := isCompact_iff_compactSpace.1 hI.U_compact
  let J := Fin (Module.finrank ℝ (I.S → ℝ) + 1)
  have : CompactSpace (stdSimplex ℝ J) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ J)
  have : Nonempty (stdSimplex ℝ J) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : J)⟩⟩
  let G : stdSimplex ℝ J × (J → I.U) → I.S → ℝ :=
    fun x => ∑ j, (x.1 : J → ℝ) j • fun S : I.S => I.R S (x.2 j)
  have hG : ∀ x, G x ∈ convexHull ℝ I.revSet := fun x =>
    (convex_convexHull ℝ _).sum_mem (fun j _ => x.1.2.1 j) x.1.2.2
      fun j _ => subset_convexHull ℝ _ ⟨x.2 j, rfl⟩
  have hGl : LowerSemicontinuous fun x => ⨆ S : I.S, G x S := by
    refine lowerSemicontinuous_ciSup (fun x => Set.finite_range _ |>.bddAbove) fun S => ?_
    have : (fun x => G x S) = fun x => ∑ j, (x.1 : J → ℝ) j * I.R S (x.2 j) := by
      funext x; simp [G, Finset.sum_apply]
    rw [this]
    refine lowerSemicontinuous_sum fun j _ => ?_
    refine lsc_mul ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))
      (fun x => x.1.2.1 j) ?_
    have h1 : LowerSemicontinuous fun u : I.U => I.R S u := by
      intro u y hy
      exact (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
        Filter.Eventually.of_forall fun x : I.U => x.2⟩).eventually (hlsc S S.2 u u.2 y hy)
    exact h1.comp ((continuous_apply j).comp continuous_snd)
  obtain ⟨x0, -, hx0⟩ := LowerSemicontinuousOn.exists_isMinOn
    (s := Set.univ) Set.univ_nonempty isCompact_univ (hGl.lowerSemicontinuousOn _)
  refine ⟨G x0, hG x0, fun R hR => ?_⟩
  obtain ⟨w, u, hw, hsum⟩ := carath _ hR
  rw [← hsum]
  exact hx0 (Set.mem_univ ((⟨w, hw⟩, u) : stdSimplex ℝ J × (J → I.U)))

/-- Separation: if every vector of a nonempty convex set has a coordinate `≥ m`, some `p` in the
simplex has `p ⬝ R ≥ m` on the set. -/
lemma exists_weights {ι : Type*} [Fintype ι] [Nonempty ι] {K : Set (ι → ℝ)} (hK : Convex ℝ K)
    (hne : K.Nonempty) {m : ℝ} (h : ∀ R ∈ K, ∃ i, m ≤ R i) :
    ∃ p : stdSimplex ℝ ι, ∀ R ∈ K, m ≤ ∑ i, (p : ι → ℝ) i * R i := by
  classical
  have hKo : IsOpen (Set.pi Set.univ (fun _ : ι => Set.Iio m)) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
  have hdisj : Disjoint (Set.pi Set.univ (fun _ : ι => Set.Iio m)) K := by
    rw [Set.disjoint_left]
    intro v hv hvK
    obtain ⟨i, hi⟩ := h v hvK
    exact absurd (hv i (Set.mem_univ _)) (not_lt.2 hi)
  obtain ⟨l, c, hl1, hl2⟩ := geometric_hahn_banach_open
    (convex_pi fun _ _ => convex_Iio m) hKo hK hdisj
  let a : ι → ℝ := fun i => l (Pi.single i 1)
  have hexp : ∀ v, l v = ∑ i, a i * v i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  obtain ⟨R1, hR1⟩ := hne
  have hle : ∀ v : ι → ℝ, (∀ i, v i < m) → l v < c := fun v hv => hl1 v fun i _ => hv i
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    by_contra hneg
    rw [not_le] at hneg
    have hs : 0 ≤ |c - l (fun _ => m - 1)| / (-a i) := by
      have : 0 < -a i := by linarith
      positivity
    have h1 := hle ((fun _ => m - 1) + (-(|c - l (fun _ => m - 1)| / (-a i))) • Pi.single i 1)
      (fun j => by
        by_cases hj : j = i
        · subst hj; simp; linarith
        · simp [hj])
    rw [map_add, map_smul, smul_eq_mul] at h1
    have h2 : -(|c - l (fun _ => m - 1)| / (-a i)) * l (Pi.single i 1)
        = |c - l (fun _ => m - 1)| := by
      change -(|c - l (fun _ => m - 1)| / (-a i)) * a i = _
      rw [neg_mul, div_neg, neg_mul, neg_neg, div_mul_cancel₀ _ hneg.ne]
    rw [h2] at h1
    have := le_abs_self (c - l (fun _ => m - 1))
    linarith
  set s := ∑ i, a i with hs
  have hconst : ∀ t : ℝ, l (fun _ => t) = s * t := by
    intro t; rw [hexp, hs, Finset.sum_mul]
  have hspos : 0 < s := by
    rcases (Finset.sum_nonneg fun i _ => ha i : 0 ≤ s).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hz : ∀ i, a i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 (hs ▸ h0.symm) i (Finset.mem_univ i)
      have h1 := hle (fun _ => m - 1) (fun _ => by linarith)
      have h2 := hl2 R1 hR1
      rw [hexp] at h1 h2
      simp only [hz, zero_mul, Finset.sum_const_zero] at h1 h2
      linarith
  have hsm : s * m ≤ c := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h1 := hle (fun _ => m - ε / s) (fun _ => by linarith [div_pos hε hspos])
    rw [hconst, mul_sub, mul_div_cancel₀ _ hspos.ne'] at h1
    linarith
  refine ⟨⟨fun i => a i / s, fun i => div_nonneg (ha i) hspos.le, ?_⟩, fun R hR => ?_⟩
  · rw [← Finset.sum_div, ← hs, div_self hspos.ne']
  · have h1 := hl2 R hR
    rw [hexp] at h1
    have h2 : ∑ i, a i / s * R i = (∑ i, a i * R i) / s := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    change m ≤ ∑ i, a i / s * R i
    rw [h2, le_div_iff₀ hspos]
    linarith

lemma sup_simplex {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → ℝ) :
    ⨆ p : stdSimplex ℝ ι, ∑ i, (p : ι → ℝ) i * R i = ⨆ i, R i := by
  classical
  have : Nonempty (stdSimplex ℝ ι) := ⟨⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩⟩
  have hb : BddAbove (Set.range R) := (Set.finite_range R).bddAbove
  have hle : ∀ p : stdSimplex ℝ ι, ∑ i, (p : ι → ℝ) i * R i ≤ ⨆ i, R i := fun p =>
    simplex_sum_le p fun i => le_ciSup hb i
  apply le_antisymm (ciSup_le hle)
  refine ciSup_le fun i => ?_
  have := le_ciSup (f := fun p : stdSimplex ℝ ι => ∑ i, (p : ι → ℝ) i * R i)
    ⟨_, by rintro _ ⟨p, rfl⟩; exact hle p⟩ ⟨_, single_mem_stdSimplex ℝ i⟩
  simpa [Pi.single_apply] using this

/-- Core of strong duality. -/
lemma duality {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Instance n E) (hI : I.IsValid)
    (hlsc : ∀ S ∈ I.S, LowerSemicontinuousOn (fun u => I.R S u) I.U) :
    ∃ R₀ ∈ convexHull ℝ I.revSet, (⨆ S : I.S, R₀ S) = I.Rrand ∧
      (∀ R ∈ convexHull ℝ I.revSet, I.Rrand ≤ ⨆ S : I.S, R S) ∧
      (∃ p : stdSimplex ℝ I.S, I.RstarP p = I.Rrand) ∧
      ∀ p : stdSimplex ℝ I.S, I.RstarP p ≤ I.Rrand := by
  have : Nonempty I.U := hI.U_nonempty.to_subtype
  have : Nonempty I.S := hI.S_nonempty.to_subtype
  obtain ⟨R₀, h0, hmin⟩ := exists_min I hI hlsc
  have hb : ∀ R : I.S → ℝ, BddAbove (Set.range R) := fun R => (Set.finite_range R).bddAbove
  obtain ⟨p, hp⟩ := exists_weights (convex_convexHull ℝ I.revSet) ⟨R₀, h0⟩
    (m := ⨆ S : I.S, R₀ S) (fun R hR => by
      obtain ⟨S, hS⟩ := exists_eq_ciSup_of_finite (f := R)
      exact ⟨S, hS ▸ hmin R hR⟩)
  have hpm : (⨆ S : I.S, R₀ S) ≤ I.RstarP p :=
    le_ciInf fun u => hp _ (subset_convexHull ℝ _ ⟨u, rfl⟩)
  have hup : ∀ q : stdSimplex ℝ I.S, I.RstarP q ≤ ⨆ S : I.S, R₀ S := fun q =>
    (RstarP_le I hI q h0).trans (simplex_sum_le q fun S => le_ciSup (hb R₀) S)
  have hrle : ∀ q : stdSimplex ℝ I.S, I.RstarP q ≤ I.Rrand := fun q =>
    le_ciSup (f := fun p : stdSimplex ℝ I.S => I.RstarP p)
      ⟨_, by rintro _ ⟨q, rfl⟩; exact hup q⟩ q
  have hreq : (⨆ S : I.S, R₀ S) = I.Rrand :=
    le_antisymm (hpm.trans (hrle p)) (Rrand_le I hI h0 fun S => le_ciSup (hb R₀) S)
  exact ⟨R₀, h0, hreq, fun R hR => hreq ▸ hmin R hR,
    ⟨p, le_antisymm (hrle p) (hreq ▸ hpm)⟩, hrle⟩

end RandAssortSol

open RandAssort RandAssortSol

theorem solution {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (I : Instance n E) (hI : I.IsValid) :
    ((∀ S ∈ I.S, LowerSemicontinuousOn (fun u => I.R S u) I.U) →
      (I.RandomizationProof ↔
        ∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
          Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
          ∫ u, I.R S u ∂(Q : Measure I.U) ≤ I.Rdet)) ∧
    ((∃ Q : ProbabilityMeasure I.U, ∀ S ∈ I.S,
        Integrable (fun u : I.U => I.R S u) (Q : Measure I.U) ∧
        ∫ u, I.R S u ∂(Q : Measure I.U) ≤ I.Rdet) →
      I.RandomizationProof) := by
  rw [conv_ref I hI I.Rdet]
  have hif : (∃ R' ∈ convexHull ℝ I.revSet, ∀ S : I.S, R' S ≤ I.Rdet) →
      I.RandomizationProof := by
    rintro ⟨R', hR', hc⟩
    exact not_lt.2 (Rrand_le I hI hR' hc)
  refine ⟨fun hlsc => ⟨fun hproof => ?_, hif⟩, hif⟩
  obtain ⟨R₀, h0, heq, -⟩ := duality I hI hlsc
  exact ⟨R₀, h0, fun S =>
    ((le_ciSup (Set.finite_range R₀).bddAbove S).trans_eq heq).trans (not_lt.1 hproof)⟩
