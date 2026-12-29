import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P41

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Filter
open scoped Topology BigOperators Matrix ComplexConjugate ComplexOrder

namespace Gb1
open QAlgorithms

section gen
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Dens (I : Type*) [Fintype I] : Set (Matrix I I ℂ) := {A | A.PosSemidef ∧ A.trace = 1}

lemma isClosed_psd : IsClosed {A : Matrix I I ℂ | A.PosSemidef} := by
  have : {A : Matrix I I ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : I → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · apply isClosed_iInter; intro x
    let _ := Complex.orderClosedTopology
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

lemma density_entry {A : Matrix I I ℂ} (h : A.PosSemidef) (ht : A.trace = 1) (i j : I) :
    ‖A i j‖ ≤ 1 := by
  have h0 : ∀ k, 0 ≤ (A k k).re ∧ (A k k).im = 0 := by
    intro k
    have a := h.diag_nonneg (i := k)
    rw [Complex.nonneg_iff] at a
    exact ⟨a.1, a.2.symm⟩
  have dg : ∀ k, (A k k).re ≤ 1 := by
    intro k
    have : ∑ i, (A i i).re = 1 := by
      have := congrArg Complex.re ht
      simpa [Matrix.trace] using this
    rw [← this]
    exact Finset.single_le_sum (f := fun i => (A i i).re) (fun i _ => (h0 i).1) (Finset.mem_univ k)
  have hd := (h.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hji : A j i = star (A i j) := (h.isHermitian.apply j i).symm
  rw [hji, Complex.nonneg_iff] at hd
  obtain ⟨hi0, hii⟩ := h0 i
  obtain ⟨hj0, hjj⟩ := h0 j
  have hi1 := dg i
  have hj1 := dg j
  have hre := hd.1
  simp only [Complex.sub_re, Complex.mul_re, hii, hjj, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hre
  have hns : Complex.normSq (A i j) ≤ 1 := by
    rw [Complex.normSq_apply]
    nlinarith [mul_le_mul hi1 hj1 hj0 zero_le_one]
  have := Complex.normSq_eq_norm_sq (A i j)
  nlinarith [norm_nonneg (A i j)]

lemma isCompact_dens : IsCompact (Dens I) := by
  have hbox : IsCompact (Set.univ.pi fun _ : I => Set.univ.pi fun _ : I =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_psd.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact density_entry hA.1 hA.2 i j

def ent (x : ℝ) : ℝ := x * Real.logb 2 x

lemma ent_cont : Continuous ent := by
  have h : ent = fun x => x * Real.log x / Real.log 2 := by
    funext x; simp [ent, Real.logb, mul_div_assoc]
  rw [h]
  exact Real.continuous_mul_log.div_const _

lemma ent_zero : ent 0 = 0 := by simp [ent]

lemma vn_eq (ρ : Matrix I I ℂ) : vnEntropy ρ = -(cfc ent ρ).trace.re := rfl

open scoped Matrix.Norms.L2Operator in
lemma contOn_cfc {Y : Type*} [TopologicalSpace Y] {t : Set Y} {a : Y → Matrix I I ℂ}
    (f : ℝ → ℝ) (hf : Continuous f) (ha : ContinuousOn a t)
    (hsa : ∀ y ∈ t, IsSelfAdjoint (a y)) : ContinuousOn (fun y => cfc f (a y)) t :=
  ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem ha hsa hf.continuousOn

lemma contOn_vn {Y : Type*} [TopologicalSpace Y] {t : Set Y} {a : Y → Matrix I I ℂ}
    (ha : ContinuousOn a t) (hsa : ∀ y ∈ t, IsSelfAdjoint (a y)) :
    ContinuousOn (fun y => vnEntropy (a y)) t := by
  have h := contOn_cfc ent ent_cont ha hsa
  exact (Complex.continuous_re.comp_continuousOn
    ((Continuous.matrix_trace continuous_id).comp_continuousOn h)).neg

lemma contOn_rootFid {Y : Type*} [TopologicalSpace Y] {t : Set Y} {a b : Y → Matrix I I ℂ}
    (ha : ContinuousOn a t) (hb : ContinuousOn b t)
    (hsa : ∀ y ∈ t, IsSelfAdjoint (a y)) (hsb : ∀ y ∈ t, IsSelfAdjoint (b y)) :
    ContinuousOn (fun y => rootFidelity (a y) (b y)) t := by
  have hq := contOn_cfc Real.sqrt Real.continuous_sqrt ha hsa
  have hm : ContinuousOn (fun y => cfc Real.sqrt (a y) * b y * cfc Real.sqrt (a y)) t :=
    (hq.mul hb).mul hq
  have hsm : ∀ y ∈ t, IsSelfAdjoint (cfc Real.sqrt (a y) * b y * cfc Real.sqrt (a y)) := by
    intro y hy
    have h1 : IsSelfAdjoint (cfc Real.sqrt (a y)) := cfc_predicate _ _
    have := (hsb y hy).conjugate (cfc Real.sqrt (a y))
    rwa [h1.star_eq] at this
  have h2 := contOn_cfc Real.sqrt Real.continuous_sqrt hm hsm
  exact Complex.continuous_re.comp_continuousOn
    ((Continuous.matrix_trace continuous_id).comp_continuousOn h2)

lemma vn_bound : ∃ B, ∀ ρ ∈ Dens I, |vnEntropy ρ| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_dens (I := I)).exists_bound_of_continuousOn
    (contOn_vn (a := id) continuousOn_id (fun ρ hρ => hρ.1.1))
  exact ⟨B, fun ρ hρ => by simpa [Real.norm_eq_abs] using hB ρ hρ⟩

lemma fid_bound : ∃ B, ∀ σ ∈ Dens I, ∀ τ ∈ Dens I, |rootFidelity σ τ| ≤ B := by
  have hc : IsCompact (Dens I ×ˢ Dens I) := isCompact_dens.prod isCompact_dens
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (contOn_rootFid (a := Prod.fst) (b := Prod.snd) continuousOn_fst continuousOn_snd
      (fun p hp => hp.1.1.1) (fun p hp => hp.2.1.1))
  exact ⟨B, fun σ hσ τ hτ => by simpa [Real.norm_eq_abs] using hB (σ, τ) ⟨hσ, hτ⟩⟩

lemma dens_sum {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q] [DecidableEq q]
    (N : ι → Matrix p q ℂ) (hN : ∑ i, (N i)ᴴ * N i = 1) {ρ : Matrix q q ℂ} (hρ : ρ ∈ Dens q) :
    (∑ i, N i * ρ * (N i)ᴴ) ∈ Dens p := by
  constructor
  · exact Matrix.posSemidef_sum _ (fun i _ => hρ.1.mul_mul_conjTranspose_same (N i))
  · rw [Matrix.trace_sum]
    have : ∀ i, (N i * ρ * (N i)ᴴ).trace = ((N i)ᴴ * N i * ρ).trace := fun i => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [this, ← Matrix.trace_sum, ← Finset.sum_mul, hN, Matrix.one_mul]
    exact hρ.2

lemma psd_sum {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    (N : ι → Matrix p q ℂ) {ρ : Matrix q q ℂ} (hρ : ρ.PosSemidef) :
    (∑ i, N i * ρ * (N i)ᴴ).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => hρ.mul_mul_conjTranspose_same (N i))

lemma pure_norm_sum {φ : EuclideanSpace ℂ I} (h : ‖φ‖ = 1) :
    ∑ c, φ c * conj (φ c) = 1 := by
  have h2 := EuclideanSpace.norm_sq_eq φ
  rw [h, one_pow] at h2
  have : ∀ c, φ c * conj (φ c) = ((‖φ c‖ ^ 2 : ℝ) : ℂ) := fun c => by
    rw [RCLike.mul_conj]; push_cast; rfl
  simp_rw [this]
  rw [← Complex.ofReal_sum, ← h2]; simp

lemma pure_psd (φ : EuclideanSpace ℂ I) : (pureDensity φ).PosSemidef := by
  have : pureDensity φ = Matrix.vecMulVec (fun a => φ a) (star (fun a => φ a)) := by
    ext a b; simp [pureDensity, Matrix.vecMulVec_apply]
  rw [this]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma pure_dens {φ : EuclideanSpace ℂ I} (h : ‖φ‖ = 1) : pureDensity φ ∈ Dens I := by
  refine ⟨pure_psd φ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
  exact pure_norm_sum h

lemma pure_sa (φ : EuclideanSpace ℂ I) : IsSelfAdjoint (pureDensity φ) := (pure_psd φ).1

lemma pure_idem {φ : EuclideanSpace ℂ I} (h : ‖φ‖ = 1) :
    pureDensity φ * pureDensity φ = pureDensity φ := by
  ext a b
  simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply]
  have e : ∀ c, φ a * conj (φ c) * (φ c * conj (φ b)) = (φ a * conj (φ b)) * (φ c * conj (φ c)) :=
    fun c => by ring
  simp_rw [e, ← Finset.mul_sum, pure_norm_sum h, mul_one]

lemma cfc_sqrt_idem {P : Matrix I I ℂ} (hP : IsSelfAdjoint P) (hPP : P * P = P) :
    cfc Real.sqrt P = P := by
  have hsp : spectrum ℝ P ⊆ {0, 1} := IsIdempotentElem.spectrum_subset ℝ hPP
  rw [cfc_congr (g := fun x => x) (fun x hx => ?_)]
  · exact cfc_id' ℝ P hP
  · rcases hsp hx with h | h
    · simp [h]
    · simp only [Set.mem_singleton_iff] at h; simp [h]

lemma rootFid_pure_self {φ : EuclideanSpace ℂ I} (h : ‖φ‖ = 1) :
    rootFidelity (pureDensity φ) (pureDensity φ) = 1 := by
  unfold rootFidelity
  rw [cfc_sqrt_idem (pure_sa φ) (pure_idem h), pure_idem h, pure_idem h,
    cfc_sqrt_idem (pure_sa φ) (pure_idem h), (pure_dens h).2]
  simp

/-! isometric conjugation -/

noncomputable def isoConj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m n ℂ) (hK : Kᴴ * K = 1) :
    Matrix n n ℂ →⋆ₙₐ[ℂ] Matrix m m ℂ where
  toFun X := K * X * Kᴴ
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    calc K * (X * Y) * Kᴴ = K * X * (Kᴴ * K) * Y * Kᴴ := by
          rw [hK]; simp [Matrix.mul_assoc]
      _ = K * X * Kᴴ * (K * Y * Kᴴ) := by simp [Matrix.mul_assoc]
  map_star' X := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma cfc_isoConj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m n ℂ) (hK : Kᴴ * K = 1) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) (hf : Continuous f) :
    cfc f (K * X * Kᴴ) = K * cfc f X * Kᴴ := by
  have hφa : IsSelfAdjoint (K * X * Kᴴ) := by
    have hX' : Xᴴ = X := hX
    show (K * X * Kᴴ)ᴴ = K * X * Kᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hX', Matrix.mul_assoc]
  have hcont : Continuous (isoConj K hK) := by
    show Continuous (fun X : Matrix n n ℂ => K * X * Kᴴ)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h := NonUnitalStarAlgHom.map_cfcₙ (isoConj K hK) f X hf.continuousOn hf0 hcont hX hφa
  rw [cfcₙ_eq_cfc hf.continuousOn hf0, cfcₙ_eq_cfc hf.continuousOn hf0] at h
  exact h.symm

lemma trace_isoConj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (K : Matrix m n ℂ) (hK : Kᴴ * K = 1) (Y : Matrix n n ℂ) :
    (K * Y * Kᴴ).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hK, Matrix.one_mul]

lemma vn_iso {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (K : Matrix m n ℂ) (hK : Kᴴ * K = 1) (X : Matrix n n ℂ) (hX : IsSelfAdjoint X) :
    vnEntropy (K * X * Kᴴ) = vnEntropy X := by
  rw [vn_eq, vn_eq, cfc_isoConj K hK ent ent_zero X hX ent_cont, trace_isoConj K hK]

/-! kronecker lift -/

def liftA {α β β' : Type*} [DecidableEq α] (K : Matrix β β' ℂ) : Matrix (α × β) (α × β') ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) K

lemma liftA_sum {α β β' : Type*} [Fintype α] [Fintype β'] [DecidableEq α]
    (K : Matrix β β' ℂ) (f : α × β' → ℂ) (a : α) (b : β) :
    ∑ q, liftA K (a, b) q * f q = ∑ u, K b u * f (a, u) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [liftA, Matrix.kroneckerMap_apply]
  · intro a1 _ h
    simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma sum_liftA_star {α β β' : Type*} [Fintype α] [Fintype β'] [DecidableEq α]
    (K : Matrix β β' ℂ) (f : α × β' → ℂ) (a : α) (b : β) :
    ∑ q, f q * star (liftA K (a, b) q) = ∑ u, f (a, u) * star (K b u) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [liftA, Matrix.kroneckerMap_apply]
  · intro a1 _ h
    simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma liftA_iso {α β β' : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β']
    (K : Matrix β β' ℂ) (hK : Kᴴ * K = 1) : (liftA (α := α) K)ᴴ * liftA (α := α) K = 1 := by
  unfold liftA
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, hK, Matrix.one_kronecker_one]

lemma traceLeft_liftA {α β β' : Type*} [Fintype α] [Fintype β] [Fintype β'] [DecidableEq α]
    (K : Matrix β β' ℂ) (L : Matrix (α × β') (α × β') ℂ) :
    traceLeft (liftA (α := α) K * L * (liftA (α := α) K)ᴴ) = K * traceLeft L * Kᴴ := by
  ext b b'
  simp only [traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [sum_liftA_star, liftA_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

/-! averages -/

lemma avg_summable {X ι : Type} (law : QAlgorithms.Papers.Independent.Renew46.P44.DiscreteInputLaw X)
    (T : X → Matrix ι ι ℂ) (hT : ∀ x i j, ‖T x i j‖ ≤ 1) (i j : ι) :
    Summable fun x => (law.weight x : ℂ) * T x i j := by
  refine Summable.of_norm_bounded law.summable (fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (law.nonnegative x)]
  exact mul_le_of_le_one_right (law.nonnegative x) (hT x i j)

lemma avg_conj {X ι κ : Type} [Fintype ι] [Fintype κ]
    (law : QAlgorithms.Papers.Independent.Renew46.P44.DiscreteInputLaw X)
    (T : X → Matrix ι ι ℂ) (hT : ∀ x i j, ‖T x i j‖ ≤ 1) (K : Matrix κ ι ℂ) :
    QAlgorithms.Papers.Independent.Renew46.P44.discreteStateAverage (fun x => K * T x * Kᴴ) law =
      K * QAlgorithms.Papers.Independent.Renew46.P44.discreteStateAverage T law * Kᴴ := by
  ext i j
  simp only [QAlgorithms.Papers.Independent.Renew46.P44.discreteStateAverage, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  have hs := avg_summable law T hT
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      have : ∀ x, (law.weight x : ℂ) * (K i u * T x u l * star (K j l)) =
          K i u * ((law.weight x : ℂ) * T x u l) * star (K j l) := fun x => by ring
      simp_rw [this]
      rw [tsum_mul_right, tsum_mul_left]
    · intro u _
      have : (fun x => (law.weight x : ℂ) * (K i u * T x u l * star (K j l))) =
          fun x => (K i u * star (K j l)) * ((law.weight x : ℂ) * T x u l) := by
        funext x; ring
      rw [this]; exact (hs u l).mul_left _
  · intro l _
    have : (fun x => ∑ u, (law.weight x : ℂ) * (K i u * T x u l * star (K j l))) =
        fun x => ∑ u, (K i u * star (K j l)) * ((law.weight x : ℂ) * T x u l) := by
      funext x; refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [this]
    exact summable_sum fun u _ => (hs u l).mul_left _

lemma avg_sa {X ι : Type} [Fintype ι]
    (law : QAlgorithms.Papers.Independent.Renew46.P44.DiscreteInputLaw X)
    (T : X → Matrix ι ι ℂ) (hT : ∀ x, IsSelfAdjoint (T x)) :
    IsSelfAdjoint (QAlgorithms.Papers.Independent.Renew46.P44.discreteStateAverage T law) := by
  show Matrix.conjTranspose _ = _
  ext i j
  simp only [QAlgorithms.Papers.Independent.Renew46.P44.discreteStateAverage,
    Matrix.conjTranspose_apply]
  rw [tsum_star]
  refine tsum_congr fun x => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact (hT x).isHermitian.apply i j

end gen

end Gb1

attribute [local instance] Classical.propDecidable Classical.decEq

namespace Gb1
open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P41

section LA

lemma exists_J {k : ℕ} {ι : Type*} [Fintype ι] (m : ι → (Fin k → ℂ)) :
    ∃ r ≤ Fintype.card ι, ∃ J : Matrix (Fin k) (Fin r) ℂ, Jᴴ * J = 1 ∧
      ∀ u, J *ᵥ (Jᴴ *ᵥ m u) = m u := by
  let E := EuclideanSpace ℂ (Fin k)
  let v : ι → E := fun u => WithLp.toLp 2 (m u)
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  let b := stdOrthonormalBasis ℂ S
  refine ⟨Module.finrank ℂ S, finrank_range_le_card v,
    Matrix.of fun w i => ((b i : S) : E) w, ?_, ?_⟩
  · ext i i'
    have h := orthonormal_iff_ite.mp b.orthonormal i i'
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun w _ => by
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.inner_apply']; rfl
  · intro u
    have hx : v u ∈ S := Submodule.subset_span (Set.mem_range_self u)
    have h := b.sum_repr' ⟨v u, hx⟩
    have h' := congrArg (fun z : S => (z : E)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    simp_rw [Submodule.coe_inner] at h'
    funext w
    have h2 := congrArg (fun z : E => inner ℂ (EuclideanSpace.single w (1:ℂ)) z) h'
    simp only [inner_sum, inner_smul_right, EuclideanSpace.inner_single_left, map_one,
      one_mul] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hv : ∀ w', (v u) w' = m u w' := fun w' => rfl
    rw [← hv w, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (mul_comm _ _).trans ?_
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [RCLike.inner_apply']; rfl

end LA

section P41
variable {X A C : Type} [Fintype A] [Fintype C]

lemma nonempty_X (s : ProductPureSource X A C) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := s.law.total
  rw [tsum_empty] at this
  exact zero_ne_one this

lemma nonempty_of_state {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι} (h : ‖ψ‖ = 1) :
    Nonempty ι := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have h2 := EuclideanSpace.norm_sq_eq ψ
  rw [h, Finset.univ_eq_empty, Finset.sum_empty] at h2
  norm_num at h2

lemma tensor_norm {ι κ : Type*} [Fintype ι] [Fintype κ] {ψ : EuclideanSpace ℂ ι}
    {φ : EuclideanSpace ℂ κ} (h1 : ‖ψ‖ = 1) (h2 : ‖φ‖ = 1) : ‖tensorVec ψ φ‖ = 1 := by
  have e := EuclideanSpace.norm_sq_eq (tensorVec ψ φ)
  have e1 := EuclideanSpace.norm_sq_eq ψ
  have e2 := EuclideanSpace.norm_sq_eq φ
  rw [h1, one_pow] at e1
  rw [h2, one_pow] at e2
  have : ‖tensorVec ψ φ‖ ^ 2 = 1 := by
    rw [e, Fintype.sum_prod_type]
    simp only [tensorVec, PiLp.toLp_apply, norm_mul, mul_pow]
    simp_rw [← Finset.mul_sum, ← e2, mul_one, ← e1]
  have hn := norm_nonneg (tensorVec ψ φ)
  nlinarith

variable (s : ProductPureSource X A C)

lemma joint_norm (hs : s.Valid) (x : X) : ‖s.joint x‖ = 1 :=
  tensor_norm (hs.2.1 x) (hs.2.2 x)

lemma joint_dens (hs : s.Valid) (x : X) : pureDensity (s.joint x) ∈ Dens (A × C) :=
  pure_dens (joint_norm s hs x)

def rhoL {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    Matrix (C × Fin k) (C × Fin k) ℂ :=
  traceLeft (conjSuperop M (pureDensity (s.joint x)))

def retM {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    Matrix (A × C) (A × C) ℂ :=
  fun a b => ∑ w, conjSuperop M (pureDensity (s.joint x)) (a.1, (a.2, w)) (b.1, (b.2, w))

def fidF {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) : ℝ :=
  ∑' x, s.law.weight x * rootFidelity (pureDensity (s.joint x)) (retM s M x)

def objF {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) : ℝ :=
  vnEntropy (Accepted.discreteStateAverage (rhoL s M) s.law) -
    ∑' x, s.law.weight x * vnEntropy (rhoL s M x)

def Iso (A C : Type) [Fintype A] [Fintype C] (k : ℕ) :
    Set (Matrix (A × (C × Fin k)) (A × C) ℂ) := {M | Mᴴ * M = 1}

def Na {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (a : A) :
    Matrix (C × Fin k) (A × C) ℂ := fun cw j => M (a, cw) j

def Mw {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (w : Fin k) :
    Matrix (A × C) (A × C) ℂ := fun ac j => M (ac.1, (ac.2, w)) j

lemma rhoL_eq {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    rhoL s M x = ∑ a, Na M a * pureDensity (s.joint x) * (Na M a)ᴴ := by
  ext cw cw'
  simp [rhoL, traceLeft, conjSuperop, Matrix.mul_apply, Matrix.sum_apply, Na,
    Matrix.conjTranspose_apply]

lemma sumNa {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) :
    ∑ a, (Na M a)ᴴ * Na M a = Mᴴ * M := by
  ext j l
  simp [Matrix.mul_apply, Matrix.sum_apply, Na, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

lemma retM_eq {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    retM s M x = ∑ w, Mw M w * pureDensity (s.joint x) * (Mw M w)ᴴ := by
  ext ac bc
  simp [retM, conjSuperop, Matrix.mul_apply, Matrix.sum_apply, Mw, Matrix.conjTranspose_apply]

lemma sumMw {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) :
    ∑ w, (Mw M w)ᴴ * Mw M w = Mᴴ * M := by
  ext j l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Mw, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma rhoL_psd {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    (rhoL s M x).PosSemidef := by
  rw [rhoL_eq]; exact psd_sum _ (pure_psd _)

lemma retM_psd {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ) (x : X) :
    (retM s M x).PosSemidef := by
  rw [retM_eq]; exact psd_sum _ (pure_psd _)

lemma rhoL_dens (hs : s.Valid) {k : ℕ} {M : Matrix (A × (C × Fin k)) (A × C) ℂ}
    (hM : M ∈ Iso A C k) (x : X) : rhoL s M x ∈ Dens (C × Fin k) := by
  rw [rhoL_eq]
  exact dens_sum _ (by rw [sumNa]; exact hM) (joint_dens s hs x)

lemma retM_dens (hs : s.Valid) {k : ℕ} {M : Matrix (A × (C × Fin k)) (A × C) ℂ}
    (hM : M ∈ Iso A C k) (x : X) : retM s M x ∈ Dens (A × C) := by
  rw [retM_eq]
  exact dens_sum _ (by rw [sumMw]; exact hM) (joint_dens s hs x)

lemma cont_conj {k : ℕ} (P : Matrix (A × C) (A × C) ℂ) :
    Continuous fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => conjSuperop M P := by
  show Continuous fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => M * P * Mᴴ
  exact (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose

lemma cont_rhoL {k : ℕ} (x : X) :
    Continuous fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => rhoL s M x := by
  apply continuous_matrix
  intro i j
  simp only [rhoL, traceLeft, Matrix.of_apply]
  exact continuous_finset_sum _ fun a _ => ((cont_conj _).matrix_elem _ _)

lemma cont_retM {k : ℕ} (x : X) :
    Continuous fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => retM s M x := by
  apply continuous_matrix
  intro i j
  simp only [retM]
  exact continuous_finset_sum _ fun w _ => ((cont_conj _).matrix_elem _ _)

lemma contOn_fid (hs : s.Valid) (k : ℕ) :
    ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => fidF s M) (Iso A C k) := by
  obtain ⟨B, hB⟩ := fid_bound (I := A × C)
  unfold fidF
  refine continuousOn_tsum (u := fun x => s.law.weight x * B) (fun x => ?_)
    (s.law.summable.mul_right B) (fun x M hM => ?_)
  · exact continuousOn_const.mul (contOn_rootFid continuousOn_const (cont_retM s x).continuousOn
      (fun _ _ => pure_sa _) (fun M _ => (retM_psd s M x).1))
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (s.law.nonnegative x)]
    exact mul_le_mul_of_nonneg_left (hB _ (joint_dens s hs x) _ (retM_dens s hs hM x))
      (s.law.nonnegative x)

lemma avgF_entry_cont (hs : s.Valid) (k : ℕ) (i j : C × Fin k) :
    ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ =>
      Accepted.discreteStateAverage (rhoL s M) s.law i j) (Iso A C k) := by
  show ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ =>
    ∑' x, (s.law.weight x : ℂ) * rhoL s M x i j) (Iso A C k)
  refine continuousOn_tsum (u := s.law.weight) (fun x => ?_) s.law.summable (fun x M hM => ?_)
  · exact (continuous_const.mul ((cont_rhoL s x).matrix_elem i j)).continuousOn
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (s.law.nonnegative x)]
    exact mul_le_of_le_one_right (s.law.nonnegative x)
      (density_entry (rhoL_dens s hs hM x).1 (rhoL_dens s hs hM x).2 i j)

lemma avgF_cont (hs : s.Valid) (k : ℕ) :
    ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ =>
      Accepted.discreteStateAverage (rhoL s M) s.law) (Iso A C k) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_matrix
  intro i j
  exact continuousOn_iff_continuous_restrict.mp (avgF_entry_cont s hs k i j)

lemma contOn_obj (hs : s.Valid) (k : ℕ) :
    ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ => objF s M) (Iso A C k) := by
  obtain ⟨B, hB⟩ := vn_bound (I := C × Fin k)
  have h1 : ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ =>
      vnEntropy (Accepted.discreteStateAverage (rhoL s M) s.law)) (Iso A C k) :=
    contOn_vn (avgF_cont s hs k) (fun M _ => avg_sa s.law _ (fun x => (rhoL_psd s M x).1))
  have h2 : ContinuousOn (fun M : Matrix (A × (C × Fin k)) (A × C) ℂ =>
      ∑' x, s.law.weight x * vnEntropy (rhoL s M x)) (Iso A C k) := by
    refine continuousOn_tsum (u := fun x => s.law.weight x * B) (fun x => ?_)
      (s.law.summable.mul_right B) (fun x M hM => ?_)
    · exact continuousOn_const.mul
        (contOn_vn (cont_rhoL s x).continuousOn (fun M _ => (rhoL_psd s M x).1))
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (s.law.nonnegative x)]
      exact mul_le_mul_of_nonneg_left (hB _ (rhoL_dens s hs hM x)) (s.law.nonnegative x)
  exact h1.sub h2

lemma iso_entry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {M : Matrix m n ℂ}
    (hM : Mᴴ * M = 1) (i : m) (j : n) : ‖M i j‖ ≤ 1 := by
  have h := congrFun (congrFun hM j) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have e : ∀ i, star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, RCLike.conj_mul]; push_cast; rfl
  simp_rw [e] at h
  rw [← Complex.ofReal_sum] at h
  have h2 : ∑ i, ‖M i j‖ ^ 2 = 1 := by exact_mod_cast h
  have h3 : ‖M i j‖ ^ 2 ≤ 1 := h2 ▸ Finset.single_le_sum (f := fun i => ‖M i j‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (M i j)]

lemma isCompact_iso (k : ℕ) : IsCompact (Iso A C k) := by
  have hbox : IsCompact (Set.univ.pi fun _ : A × (C × Fin k) => Set.univ.pi fun _ : A × C =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const
  · intro M hM
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
    intro i j; exact iso_entry hM i j

def eqv0 (A C : Type) : A × (C × Fin 1) ≃ A × C :=
  Equiv.prodCongr (Equiv.refl A) (Equiv.prodUnique C (Fin 1))

def M0 (A C : Type) [Fintype A] [Fintype C] : Matrix (A × (C × Fin 1)) (A × C) ℂ :=
  (1 : Matrix (A × C) (A × C) ℂ).submatrix (eqv0 A C) id

lemma M0_iso : M0 A C ∈ Iso A C 1 := by
  show (M0 A C)ᴴ * M0 A C = 1
  unfold M0
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  simp

lemma retM_M0 (x : X) : retM s (M0 A C) x = pureDensity (s.joint x) := by
  rw [retM_eq, Fin.sum_univ_one]
  have : Mw (M0 A C) 0 = 1 := by
    ext ac j
    rfl
  rw [this]; simp

lemma fid_M0 (hs : s.Valid) : fidF s (M0 A C) = 1 := by
  unfold fidF
  calc ∑' x, s.law.weight x * rootFidelity (pureDensity (s.joint x)) (retM s (M0 A C) x)
      = ∑' x, s.law.weight x := tsum_congr fun x => by
        rw [retM_M0, rootFid_pure_self (joint_norm s hs x), mul_one]
    _ = 1 := s.law.total

lemma trW_expand {k : ℕ} (M : Matrix (A × (C × Fin k)) (A × C) ℂ)
    (P : Matrix (A × C) (A × C) ℂ) (a b : A × C) :
    ∑ w, (M * P * Mᴴ) (a.1, (a.2, w)) (b.1, (b.2, w)) =
      ∑ j, ∑ l, P j l * ∑ w, M (a.1, (a.2, w)) j * star (M (b.1, (b.2, w)) l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc ∑ w, ∑ l, ∑ j, M (a.1, (a.2, w)) j * P j l * star (M (b.1, (b.2, w)) l)
      = ∑ l, ∑ w, ∑ j, M (a.1, (a.2, w)) j * P j l * star (M (b.1, (b.2, w)) l) :=
        Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ w, M (a.1, (a.2, w)) j * P j l * star (M (b.1, (b.2, w)) l) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ w, M (a.1, (a.2, w)) j * P j l * star (M (b.1, (b.2, w)) l) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun w _ => by ring

lemma compress (hs : s.Valid) (V : Extraction A C) :
    ∃ U : Extraction A C, U.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
      U.fidelity s = V.fidelity s ∧ U.objective s = V.objective s := by
  obtain ⟨k, hk, M, hM⟩ := V
  have hM' : Mᴴ * M = 1 := hM
  obtain ⟨x0⟩ := nonempty_X s
  haveI : Nonempty A := nonempty_of_state (hs.2.1 x0)
  haveI : Nonempty C := nonempty_of_state (hs.2.2 x0)
  let m : A × C × (A × C) → (Fin k → ℂ) := fun u w => M (u.1, (u.2.1, w)) u.2.2
  obtain ⟨r, hr, J, hJ, hJm⟩ := exists_J m
  let U : Matrix (A × (C × Fin r)) (A × C) ℂ := fun p j => (Jᴴ *ᵥ m (p.1, p.2.1, j)) p.2.2
  have hMe : ∀ a c w j, M (a, (c, w)) j = ∑ i, J w i * U (a, (c, i)) j := by
    intro a c w j
    have := congrFun (hJm (a, c, j)) w
    simp only [Matrix.mulVec, dotProduct] at this
    exact this.symm
  have hUe : ∀ a c i j, U (a, (c, i)) j = ∑ w, star (J w i) * M (a, (c, w)) j := by
    intro a c i j
    simp [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, m]
  have hstar : ∀ a c b c' j l, ∑ i, U (a, (c, i)) j * star (U (b, (c', i)) l) =
      ∑ w, M (a, (c, w)) j * star (M (b, (c', w)) l) := by
    intro a c b c' j l
    simp_rw [hMe a c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hUe b c' i l, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [star_mul, star_star]; ring
  have hUU : Uᴴ * U = 1 := by
    rw [← hM']
    ext j l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    calc ∑ i, star (U (a, (c, i)) j) * U (a, (c, i)) l
        = ∑ i, U (a, (c, i)) l * star (U (a, (c, i)) j) :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ w, M (a, (c, w)) l * star (M (a, (c, w)) j) := hstar a c a c l j
      _ = ∑ w, star (M (a, (c, w)) j) * M (a, (c, w)) l :=
          Finset.sum_congr rfl fun w _ => mul_comm _ _
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      obtain ⟨j⟩ := (inferInstance : Nonempty (A × C))
      have hjj := congrFun (congrFun hUU j) j
      haveI : IsEmpty (Fin r) := by rw [h0]; exact Fin.isEmpty'
      simp [Matrix.mul_apply, Fintype.sum_prod_type] at hjj
    · exact h0
  have hrD : r ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 := by
    calc r ≤ _ := hr
      _ = _ := by simp only [Fintype.card_prod]; ring
  have hret : ∀ x, retM s U x = retM s M x := by
    intro x; ext ac bc
    simp only [retM, conjSuperop]
    rw [trW_expand, trW_expand]
    simp_rw [hstar]
  let K : Matrix (C × Fin k) (C × Fin r) ℂ := liftA J
  have hK : Kᴴ * K = 1 := liftA_iso J hJ
  have hMKU : M = liftA (α := A) K * U := by
    ext ⟨a, c, w⟩ j
    rw [Matrix.mul_apply, liftA_sum K (fun q => U q j) a (c, w)]
    rw [liftA_sum J (fun q => U (a, q) j) c w]
    exact hMe a c w j
  have hrho : ∀ x, rhoL s M x = K * rhoL s U x * Kᴴ := by
    intro x
    simp only [rhoL, conjSuperop]
    rw [← traceLeft_liftA]
    congr 1
    conv_lhs => rw [hMKU]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hrhoU : ∀ x, rhoL s U x ∈ Dens (C × Fin r) := rhoL_dens s hs hUU
  have havg : Accepted.discreteStateAverage (rhoL s M) s.law =
      K * Accepted.discreteStateAverage (rhoL s U) s.law * Kᴴ := by
    rw [show rhoL s M = fun x => K * rhoL s U x * Kᴴ from funext hrho]
    exact avg_conj s.law _ (fun x i j => density_entry (hrhoU x).1 (hrhoU x).2 i j) K
  refine ⟨⟨r, hr0, U, hUU⟩, hrD, ?_, ?_⟩
  · show fidF s U = fidF s M
    unfold fidF
    simp_rw [hret]
  · show objF s U = objF s M
    unfold objF
    rw [havg, vn_iso K hK _ (avg_sa s.law _ (fun x => (rhoL_psd s U x).1))]
    congr 1
    refine tsum_congr fun x => ?_
    rw [hrho x, vn_iso K hK _ (rhoL_psd s U x).1]

theorem main [Countable X] (hs : s.Valid) (eps : ℝ) (heps : 0 ≤ eps) :
    (extractionValues s eps).Nonempty ∧ BddAbove (extractionValues s eps) ∧
    (∃ V : Extraction A C,
      V.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
      1 - eps ≤ V.fidelity s ∧ V.objective s = extractionInformation s eps) ∧
    (∀ V : Extraction A C, 1 - eps ≤ V.fidelity s →
      ∃ U : Extraction A C,
        U.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
        U.fidelity s = V.fidelity s ∧ U.objective s = V.objective s) := by
  obtain ⟨x0⟩ := nonempty_X s
  haveI : Nonempty A := nonempty_of_state (hs.2.1 x0)
  haveI : Nonempty C := nonempty_of_state (hs.2.2 x0)
  have hD1 : 1 ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 := by
    have h1 : 0 < Fintype.card A := Fintype.card_pos
    have h2 : 0 < Fintype.card C := Fintype.card_pos
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let F : (k : ℕ) → Set (Matrix (A × (C × Fin k)) (A × C) ℂ) :=
    fun k => Iso A C k ∩ (fun M => fidF s M) ⁻¹' Set.Ici (1 - eps)
  have hF : ∀ k, IsCompact (F k) := fun k =>
    (isCompact_iso k).of_isClosed_subset
      ((contOn_fid s hs k).preimage_isClosed_of_isClosed (isCompact_iso k).isClosed isClosed_Ici)
      Set.inter_subset_left
  let T : Set ℝ := ⋃ k ∈ Finset.Icc 1 (Fintype.card A ^ 2 * Fintype.card C ^ 2),
    (fun M => objF s M) '' F k
  have hT : IsCompact T := Finset.isCompact_biUnion _ fun k _ =>
    (hF k).image_of_continuousOn ((contOn_obj s hs k).mono Set.inter_subset_left)
  have hEq : extractionValues s eps = T := by
    ext v
    constructor
    · rintro ⟨⟨k, hk, M, hM⟩, hkD, hfid, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hkD⟩, M, ⟨hM, hfid⟩, rfl⟩
    · intro hv
      obtain ⟨k, hk, M, ⟨hM, hfid⟩, rfl⟩ := Set.mem_iUnion₂.mp hv
      exact ⟨⟨k, (Finset.mem_Icc.mp hk).1, M, hM⟩, (Finset.mem_Icc.mp hk).2, hfid, rfl⟩
  have hne : T.Nonempty := ⟨objF s (M0 A C), Set.mem_iUnion₂.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩, M0 A C,
      ⟨M0_iso, show 1 - eps ≤ fidF s (M0 A C) by rw [fid_M0 s hs]; linarith⟩, rfl⟩⟩
  refine ⟨hEq ▸ hne, hEq ▸ hT.bddAbove, ?_, fun V _ => compress s hs V⟩
  have hmem := hT.sSup_mem hne
  rw [← hEq] at hmem
  obtain ⟨V, hV1, hV2, hV3⟩ := hmem
  exact ⟨V, hV1, hV2, hV3.symm⟩

end P41
end Gb1

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P41 in
/-- Definition 4, PDF p.3: nonempty bounded optimization, actual maximum,
and w.l.o.g. environment compression preserving both fidelity and objective. -/
theorem solution {X A C : Type} [Fintype A] [Fintype C] [Countable X]
    (s : ProductPureSource X A C) (hs : s.Valid)
    (eps : ℝ) (heps : 0 ≤ eps) :
    (extractionValues s eps).Nonempty ∧ BddAbove (extractionValues s eps) ∧
    (∃ V : Extraction A C,
      V.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
      1 - eps ≤ V.fidelity s ∧ V.objective s = extractionInformation s eps) ∧
    (∀ V : Extraction A C, 1 - eps ≤ V.fidelity s →
      ∃ U : Extraction A C,
        U.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
        U.fidelity s = V.fidelity s ∧ U.objective s = V.objective s) :=
  Gb1.main s hs eps heps
