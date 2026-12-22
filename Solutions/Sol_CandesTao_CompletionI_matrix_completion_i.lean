import Mathlib
import Definitions.Def_matrix_completion_basic
import Definitions.Def_CandesTao_Shared_StrongIncoherence
import Definitions.Def_matrix_completion_bernoulli
import Definitions.Def_matrix_completion_tangent
import Definitions.Def_matrix_completion_neumann
import Definitions.Def_CandesTao_CompletionI_AdmissiblePair
import Definitions.Def_CandesTao_CompletionI_MomentMatrix

section Part0

set_option autoImplicit false
open MatrixCompletion
open scoped Classical BigOperators
theorem ctamp_prod_ins_out {α : Type*} [DecidableEq α] (p q : ℝ) {s t : Finset α} {x : α}
    (hx : x ∉ s) (ht : t ⊆ s) :
    (∏ y ∈ insert x s, if y ∈ t then p else q) = q * ∏ y ∈ s, if y ∈ t then p else q := by
  rw [Finset.prod_insert hx]
  have : x ∉ t := fun h => hx (ht h)
  simp [this]

theorem ctamp_prod_ins_in {α : Type*} [DecidableEq α] (p q : ℝ) {s t : Finset α} {x : α}
    (hx : x ∉ s) :
    (∏ y ∈ insert x s, if y ∈ insert x t then p else q) = p * ∏ y ∈ s, if y ∈ t then p else q := by
  rw [Finset.prod_insert hx]
  simp only [Finset.mem_insert, true_or, if_true]
  congr 1
  refine Finset.prod_congr rfl (fun y hy => ?_)
  have hyx : y ≠ x := fun h => hx (h ▸ hy)
  simp [hyx]

theorem ctamp_mass {α : Type*} [DecidableEq α] (p : ℝ) (s : Finset α) :
    (∑ t ∈ s.powerset, ∏ y ∈ s, if y ∈ t then p else 1 - p) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_powerset_insert hx]
    have h1 : (∑ t ∈ s.powerset, ∏ y ∈ insert x s, if y ∈ t then p else 1 - p)
        = (1 - p) * ∑ t ∈ s.powerset, ∏ y ∈ s, if y ∈ t then p else 1 - p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      exact ctamp_prod_ins_out p (1 - p) hx (Finset.mem_powerset.mp ht)
    have h2 : (∑ t ∈ s.powerset, ∏ y ∈ insert x s, if y ∈ insert x t then p else 1 - p)
        = p * ∑ t ∈ s.powerset, ∏ y ∈ s, if y ∈ t then p else 1 - p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      exact ctamp_prod_ins_in p (1 - p) hx
    rw [h1, h2, ih]; ring

theorem ctamp_weight_eq {n₁ n₂ : ℕ} (p : ℝ) (Ω : Finset (Fin n₁ × Fin n₂)) :
    bernoulliObservationWeight p Ω =
      ∏ y ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)), if y ∈ Ω then p else 1 - p := by
  unfold bernoulliObservationWeight
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · congr 1; ext y; simp
  · rw [Finset.filter_not, Finset.card_sdiff]
    simp [Finset.card_univ]

theorem ctamp_eventProb_eq {n₁ n₂ : ℕ} (p : ℝ) (E : Finset (Fin n₁ × Fin n₂) → Prop) :
    bernoulliEventProb p E =
      ∑ t ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)).powerset,
        (∏ y ∈ (Finset.univ : Finset (Fin n₁ × Fin n₂)), if y ∈ t then p else 1 - p) *
          (if E t then 1 else 0) := by
  unfold bernoulliEventProb
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [ctamp_weight_eq]
  split_ifs <;> simp

theorem ctamp_nonneg {n₁ n₂ : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Finset (Fin n₁ × Fin n₂) → Prop) : 0 ≤ bernoulliEventProb p E := by
  rw [ctamp_eventProb_eq]
  refine Finset.sum_nonneg (fun t _ => mul_nonneg ?_ ?_)
  · exact Finset.prod_nonneg (fun y _ => by split_ifs <;> linarith)
  · split_ifs <;> norm_num

theorem ctamp_sum4_comm {n r : ℕ} (H : Fin n → Fin n → Fin r → Fin r → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, H i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, H i j k l := by
  calc (∑ i, ∑ j, ∑ k, ∑ l, H i j k l) = ∑ i, ∑ k, ∑ j, ∑ l, H i j k l :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ k, ∑ l, ∑ j, H i j k l :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
    _ = ∑ k, ∑ i, ∑ l, ∑ j, H i j k l := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, H i j k l := Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

theorem ctamp_mu_sq {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (μ : ℝ)
    (hA : A1 S μ) (hn : 0 < n) (hr : 0 < r) : 1 ≤ μ ^ 2 := by
  have hE : ∀ i j, signMatrix S i j = ∑ k, S.u k i * S.v k j := by
    intro i j
    simp [signMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hsum : (∑ i, ∑ j, (signMatrix S i j) ^ 2) = (r : ℝ) := by
    calc (∑ i, ∑ j, (signMatrix S i j) ^ 2)
        = ∑ i, ∑ j, ∑ k, ∑ l, (S.u k i * S.u l i) * (S.v k j * S.v l j) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [hE, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          ring
      _ = ∑ k, ∑ l, ∑ i, ∑ j, (S.u k i * S.u l i) * (S.v k j * S.v l j) :=
          ctamp_sum4_comm _
      _ = ∑ k : Fin r, ∑ l : Fin r, (if k = l then (1 : ℝ) else 0) * (if k = l then 1 else 0) := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
          rw [← Finset.sum_mul_sum, S.u_orthonormal k l, S.v_orthonormal k l]
      _ = (r : ℝ) := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : ∀ i j, (signMatrix S i j) ^ 2 ≤ μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))) := by
    intro i j
    have h1 := hA i j
    have h0 : 0 ≤ (r : ℝ) / ((n : ℝ) * (n : ℝ)) := by positivity
    have hs := Real.sq_sqrt h0
    have habs : |signMatrix S i j| ^ 2 ≤ (μ * Real.sqrt ((r : ℝ) / ((n : ℝ) * (n : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, hs] at habs
    exact habs
  have htot : (∑ i, ∑ j, (signMatrix S i j) ^ 2) ≤
      ∑ _i : Fin n, ∑ _j : Fin n, μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hbound i j))
  rw [hsum] at htot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have : (n : ℝ) * ((n : ℝ) * (μ ^ 2 * ((r : ℝ) / ((n : ℝ) * (n : ℝ))))) = μ ^ 2 * r := by
    field_simp
  rw [this] at htot
  nlinarith

/-! ## G1: golfing recursion (sequential union bound via the 2-set coupling) -/
/-! ## from fc5b8bdf_g4.lean -/
theorem g4_spec_add {n1 n2 : ℕ} (X Y : RealMatrix n1 n2) :
    spectralNorm (X + Y) ≤ spectralNorm X + spectralNorm Y := by
  unfold MatrixCompletion.spectralNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

theorem g4_spec_nonneg {n1 n2 : ℕ} (X : RealMatrix n1 n2) : 0 ≤ MatrixCompletion.spectralNorm X := norm_nonneg _

theorem g4_frobSq_nonneg {n1 n2 : ℕ} (X : RealMatrix n1 n2) : 0 ≤ frobeniusNormSq X := by
  unfold frobeniusNormSq; positivity

theorem g4_spec_le_frob {n1 n2 : ℕ} (X : RealMatrix n1 n2) : MatrixCompletion.spectralNorm X ≤ frobeniusNorm X := by
  unfold MatrixCompletion.spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
  rw [LinearMap.coe_toContinuousLinearMap']
  rw [← sq_le_sq₀ (norm_nonneg _) (by unfold frobeniusNorm; positivity)]
  rw [mul_pow, frobeniusNorm, Real.sq_sqrt (g4_frobSq_nonneg X), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.mulVec, dotProduct, PiLp.toLp_apply]
  unfold frobeniusNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem g4_frob_eq_norm {n1 n2 : ℕ} (X : RealMatrix n1 n2) :
    frobeniusNorm X = @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup).toNorm X := by
  letI : NormedAddCommGroup (Matrix (Fin n1) (Fin n2) ℝ) := Matrix.frobeniusNormedAddCommGroup
  rw [Matrix.frobenius_norm_def, frobeniusNorm, frobeniusNormSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

theorem g4_frob_add {n1 n2 : ℕ} (X Y : RealMatrix n1 n2) :
    frobeniusNorm (X + Y) ≤ frobeniusNorm X + frobeniusNorm Y := by
  rw [g4_frob_eq_norm, g4_frob_eq_norm, g4_frob_eq_norm]
  letI : NormedAddCommGroup (Matrix (Fin n1) (Fin n2) ℝ) := Matrix.frobeniusNormedAddCommGroup
  exact norm_add_le X Y

theorem g4_frob_smul {n1 n2 : ℕ} (c : ℝ) (X : RealMatrix n1 n2) :
    frobeniusNorm (c • X) = |c| * frobeniusNorm X := by
  unfold frobeniusNorm frobeniusNormSq
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

theorem g4_frob_nonneg {n1 n2 : ℕ} (X : RealMatrix n1 n2) : 0 ≤ frobeniusNorm X := Real.sqrt_nonneg _

theorem g4_frob_sub_comm {n1 n2 : ℕ} (X Y : RealMatrix n1 n2) :
    frobeniusNorm (X - Y) = frobeniusNorm (Y - X) := by
  have h : X - Y = (-1 : ℝ) • (Y - X) := by module
  rw [h, g4_frob_smul]; simp

theorem g4_frob_eq_zero {n1 n2 : ℕ} (H : RealMatrix n1 n2) (h : frobeniusNorm H = 0) : H = 0 := by
  unfold frobeniusNorm at h
  rw [Real.sqrt_eq_zero (g4_frobSq_nonneg H)] at h
  unfold frobeniusNormSq at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 j (Finset.mem_univ _)
  simpa using h2

/-! ## from fc5b8bdf_g2.lean -/
theorem g2_weight_nonneg {n1 n2 : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Ω : Finset (Fin n1 × Fin n2)) : 0 ≤ bernoulliObservationWeight p Ω := by
  unfold bernoulliObservationWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem g2_mono {n1 n2 : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E F : Finset (Fin n1 × Fin n2) → Prop) (h : ∀ t, E t → F t) :
    bernoulliEventProb p E ≤ bernoulliEventProb p F := by
  unfold bernoulliEventProb
  refine Finset.sum_le_sum (fun t _ => ?_)
  by_cases hE : E t
  · simp [hE, h t hE]
  · by_cases hF : F t
    · simp [hE, hF, g2_weight_nonneg p hp0 hp1 t]
    · simp [hE, hF]

theorem g2_union {n1 n2 : ℕ} {ι : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset ι)
    (E : ι → Finset (Fin n1 × Fin n2) → Prop) :
    bernoulliEventProb p (fun t => ∃ i ∈ s, E i t) ≤ ∑ i ∈ s, bernoulliEventProb p (E i) := by
  unfold bernoulliEventProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun t _ => ?_)
  have hnn : ∀ j ∈ s, 0 ≤ (if E j t then bernoulliObservationWeight p t else 0) := by
    intro j _
    split_ifs
    · exact g2_weight_nonneg p hp0 hp1 t
    · exact le_refl 0
  split_ifs with h
  · obtain ⟨i, hi, hEi⟩ := h
    have hle := Finset.single_le_sum
      (f := fun j => if E j t then bernoulliObservationWeight p t else 0) hnn hi
    simpa [hEi] using hle
  · exact Finset.sum_nonneg hnn

theorem g2_cf_apply {n1 n2 : ℕ} (Ω : Finset (Fin n1 × Fin n2)) (q : ℝ) (X : RealMatrix n1 n2)
    (i : Fin n1) (j : Fin n2) :
    centeredSamplingFluctuation Ω q X i j = q⁻¹ * ((if (i, j) ∈ Ω then X i j else 0) - q * X i j) :=
  rfl

theorem g2_entry_nonneg {n1 n2 : ℕ} (X : RealMatrix n1 n2) : 0 ≤ entrySupNorm X := by
  unfold entrySupNorm
  exact Real.iSup_nonneg (fun i => Real.iSup_nonneg (fun j => abs_nonneg _))

/-! ## from fc5b8bdf_g5.lean -/
theorem g5_rho {N r : ℕ} (u : Fin r → (Fin N → ℝ)) (μ : ℝ) (h : CandesTao.Shared.ProjectionIncoherent u μ)
    (a a' : Fin N) :
    |∑ k, u k a * u k a'| ≤ (r : ℝ) / N + μ * Real.sqrt r / N := by
  have h1 := h a a'
  have h2 : |(if a = a' then (r : ℝ) / (N : ℝ) else 0)| ≤ (r : ℝ) / N := by
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
    · simp; positivity
  calc |∑ k, u k a * u k a'|
      = |((∑ k, u k a * u k a') - (if a = a' then (r : ℝ) / (N : ℝ) else 0))
          + (if a = a' then (r : ℝ) / (N : ℝ) else 0)| := by ring_nf
    _ ≤ |(∑ k, u k a * u k a') - (if a = a' then (r : ℝ) / (N : ℝ) else 0)|
          + |(if a = a' then (r : ℝ) / (N : ℝ) else 0)| := abs_add_le _ _
    _ ≤ μ * Real.sqrt r / N + (r : ℝ) / N := add_le_add h1 h2
    _ = (r : ℝ) / N + μ * Real.sqrt r / N := by ring

/-! ## Core: golfing => unique recovery, Bernoulli failure bound -/
theorem g6_spec_zero {n1 n2 : ℕ} : MatrixCompletion.spectralNorm (0 : RealMatrix n1 n2) = 0 := by
  unfold MatrixCompletion.spectralNorm
  rw [map_zero, map_zero, norm_zero]

theorem g3_and {n1 n2 : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Finset (Fin n1 × Fin n2) → Prop) :
    bernoulliEventProb p (fun t => ¬ (A t ∧ B t))
      ≤ bernoulliEventProb p (fun t => ¬ A t) + bernoulliEventProb p (fun t => ¬ B t) := by
  unfold bernoulliEventProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun t _ => ?_)
  have hw := g2_weight_nonneg p hp0 hp1 t
  by_cases hA : A t <;> by_cases hB : B t <;> simp [hA, hB, hw]

/-! ## square-case projection algebra (copied from scratch/probe/38087c24_g26t.lean) -/
namespace FCRP
/-! ## Projection algebra (copied from scratch/decomp/429b6866 and 0363db4b) -/
noncomputable def projM {n r : ℕ} (u : Fin r → Fin n → ℝ) : RealMatrix n n :=
  fun i a => ∑ k, u k i * u k a

noncomputable def PU {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : RealMatrix n n :=
  projM SV.u

noncomputable def PV {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : RealMatrix n n :=
  projM SV.v

lemma orth_idem {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : ∀ k l, ∑ i, u k i * u l i = if k = l then 1 else 0) :
    projM u * projM u = projM u := by
  ext i c
  simp only [Matrix.mul_apply, projM]
  have h1 : ∀ a, (∑ k, u k i * u k a) * (∑ l, u l a * u l c) =
      ∑ k, ∑ l, u k i * u l c * (u k a * u l a) := by
    intro a
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  have h2 : ∀ l, ∑ a, u k i * u l c * (u k a * u l a) =
      u k i * u l c * (if k = l then 1 else 0) := by
    intro l
    rw [← Finset.mul_sum, hu]
  simp_rw [h2]
  simp

lemma PU_idem {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : PU SV * PU SV = PU SV :=
  orth_idem SV.u SV.u_orthonormal

lemma PV_idem {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) : PV SV * PV SV = PV SV :=
  orth_idem SV.v SV.v_orthonormal

lemma projM_transpose {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix.transpose (projM u) = projM u := by
  ext i a
  simp only [Matrix.transpose_apply, projM]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma tangent_eq {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X : RealMatrix n n) :
    tangentProjection SV X = PU SV * X + X * PV SV - PU SV * X * PV SV := by
  ext i j
  simp only [tangentProjection, leftSingularProjection, rightSingularProjection,
    twoSidedSingularProjection, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, PU, PV, projM]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul]

lemma tangent_add {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X Y : RealMatrix n n) :
    tangentProjection SV (X + Y) = tangentProjection SV X + tangentProjection SV Y := by
  simp only [tangent_eq, Matrix.mul_add, Matrix.add_mul]
  abel

lemma tangent_sub {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X Y : RealMatrix n n) :
    tangentProjection SV (X - Y) = tangentProjection SV X - tangentProjection SV Y := by
  simp only [tangent_eq, Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma tangent_smul {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (c : ℝ) (X : RealMatrix n n) :
    tangentProjection SV (c • X) = c • tangentProjection SV X := by
  simp only [tangent_eq, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

lemma tangent_idem {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X : RealMatrix n n) :
    tangentProjection SV (tangentProjection SV X) = tangentProjection SV X := by
  have hA := PU_idem SV
  have hB := PV_idem SV
  have hB' : ∀ Y : RealMatrix n n, Y * PV SV * PV SV = Y * PV SV := by
    intro Y; rw [Matrix.mul_assoc, hB]
  simp only [tangent_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, hA, hB']
  abel

lemma projM_mul_vmv {n r : ℕ} (u : Fin r → Fin n → ℝ)
    (hu : ∀ k l, ∑ i, u k i * u l i = if k = l then 1 else 0) (k : Fin r) (w : Fin n → ℝ) :
    projM u * Matrix.vecMulVec (u k) w = Matrix.vecMulVec (u k) w := by
  ext i j
  simp only [Matrix.mul_apply, projM, Matrix.vecMulVec_apply]
  have h1 : ∀ a, (∑ l, u l i * u l a) * (u k a * w j) = ∑ l, u l i * w j * (u l a * u k a) := by
    intro a
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hu]
  simp

lemma vmv_mul_projM {n r : ℕ} (v : Fin r → Fin n → ℝ)
    (hv : ∀ k l, ∑ i, v k i * v l i = if k = l then 1 else 0) (k : Fin r) (w : Fin n → ℝ) :
    Matrix.vecMulVec w (v k) * projM v = Matrix.vecMulVec w (v k) := by
  ext i j
  simp only [Matrix.mul_apply, projM, Matrix.vecMulVec_apply]
  have h1 : ∀ b, w i * v k b * (∑ l, v l b * v l j) = ∑ l, w i * v l j * (v k b * v l b) := by
    intro b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hv]
  simp

lemma PU_mul_sign {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) :
    PU SV * signMatrix SV = signMatrix SV := by
  unfold signMatrix PU
  rw [Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => projM_mul_vmv SV.u SV.u_orthonormal k (SV.v k))

lemma sign_mul_PV {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) :
    signMatrix SV * PV SV = signMatrix SV := by
  unfold signMatrix PV
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => vmv_mul_projM SV.v SV.v_orthonormal k (SV.u k))

lemma normal_eq {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X : RealMatrix n n) :
    normalProjection SV X = (1 - PU SV) * X * (1 - PV SV) := by
  simp only [normalProjection, tangent_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one]
  abel

lemma normal_add {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X Y : RealMatrix n n) :
    normalProjection SV (X + Y) = normalProjection SV X + normalProjection SV Y := by
  simp only [normalProjection, tangent_add]
  abel

/-! ## Norm facts -/
open scoped Matrix.Norms.L2Operator in
lemma spec_eq {n : ℕ} (X : RealMatrix n n) : MatrixCompletion.spectralNorm X = ‖X‖ := rfl

open scoped Matrix.Norms.L2Operator in
lemma proj_norm_le {n : ℕ} (P : RealMatrix n n) (hP : P * P = P)
    (hT : Matrix.transpose P = P) : ‖(1 - P : RealMatrix n n)‖ ≤ 1 := by
  have hQ : (1 - P : RealMatrix n n) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP]
    abel
  have hH : Matrix.conjTranspose (1 - P : RealMatrix n n) = 1 - P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, hT]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 - P : RealMatrix n n)
  rw [hH, hQ] at h
  have h0 : 0 ≤ ‖(1 - P : RealMatrix n n)‖ := norm_nonneg _
  nlinarith

open scoped Matrix.Norms.L2Operator in
lemma spectral_normal_le {n r : ℕ} {L0 : RealMatrix n n} (SV : SVD L0 r) (X : RealMatrix n n) :
    MatrixCompletion.spectralNorm (normalProjection SV X) ≤ MatrixCompletion.spectralNorm X := by
  rw [spec_eq, spec_eq, normal_eq]
  have hU := proj_norm_le (PU SV) (PU_idem SV) (projM_transpose SV.u)
  have hV := proj_norm_le (PV SV) (PV_idem SV) (projM_transpose SV.v)
  calc ‖(1 - PU SV) * X * (1 - PV SV)‖ ≤ ‖(1 - PU SV) * X‖ * ‖(1 - PV SV)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(1 - PU SV)‖ * ‖X‖) * ‖(1 - PV SV)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X‖) * 1 := by
        apply mul_le_mul _ hV (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hU (norm_nonneg _)
    _ = ‖X‖ := by ring

end FCRP
/-! ## self-adjointness (square case) and the TSC kernel fact, proved locally -/
theorem g7_mi_trace {n : ℕ} (X Y : RealMatrix n n) :
    matrixInner X Y = Matrix.trace (Matrix.transpose X * Y) := by
  unfold matrixInner Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem g7_hsa {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (A B : RealMatrix n n) :
    matrixInner (tangentProjection S A) B = matrixInner A (tangentProjection S B) := by
  rw [g7_mi_trace, g7_mi_trace, FCRP.tangent_eq, FCRP.tangent_eq]
  have hU : Matrix.transpose (FCRP.PU S) = FCRP.PU S := FCRP.projM_transpose S.u
  have hV : Matrix.transpose (FCRP.PV S) = FCRP.PV S := FCRP.projM_transpose S.v
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hU, hV,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Matrix.mul_assoc]
  have h1 : Matrix.trace (FCRP.PV S * (Matrix.transpose A * B))
      = Matrix.trace (Matrix.transpose A * (B * FCRP.PV S)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : Matrix.trace (FCRP.PV S * (Matrix.transpose A * (FCRP.PU S * B)))
      = Matrix.trace (Matrix.transpose A * (FCRP.PU S * (B * FCRP.PV S))) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2]

/-! ## Square case: golf_core with every structural fact discharged; only probabilistic tails and
numerics remain as hypotheses. -/
/-! ## G5/G6 numerics (relay 3) -/
theorem fin_tp_r0 {n1 n2 : ℕ} {M : RealMatrix n1 n2} (S : SVD M 0) (X : RealMatrix n1 n2) :
    tangentProjection S X = 0 := by
  unfold tangentProjection
  ext i j
  simp [leftSingularProjection, rightSingularProjection, twoSidedSingularProjection]

theorem fin_sign_r0 {n1 n2 : ℕ} {M : RealMatrix n1 n2} (S : SVD M 0) : signMatrix S = 0 := by
  simp [signMatrix]

theorem fin_entry_le {n1 n2 : ℕ} (X : RealMatrix n1 n2) (B : ℝ) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h : ∀ i j, |X i j| ≤ B) : entrySupNorm X ≤ B := by
  haveI : Nonempty (Fin n1) := ⟨⟨0, hn1⟩⟩
  haveI : Nonempty (Fin n2) := ⟨⟨0, hn2⟩⟩
  exact ciSup_le fun i => ciSup_le fun j => h i j

theorem fin_one_le (μ : ℝ) (h0 : 0 < μ) (h : 1 ≤ μ ^ 2) : 1 ≤ μ := by nlinarith

end Part0

section Part1

/-!
C1 — von Neumann / matrix trace-duality inequality:
  `matrixInner A B ≤ spectralNorm A * nuclearNorm B`.

Source: Candès–Recht 2009 (arXiv:0805.4471), §3 Lemma 3.2 first inequality
(von Neumann's trace inequality, 1937; see also Mirsky 1975).

Proof outline (built from Mathlib's self-adjoint spectral theorem; the SVD
reconstruction `B = Σ σ_k u_k v_k^T` is NOT available ready-made in this env's
Mathlib, so it is constructed here):
  * `T := toEuclideanLin B`, `G := Tᵀ∘T` symmetric and PSD.
  * `v_k := eigenvectorBasis G` orthonormal, eigenvalues `μ_k ≥ 0`,
    `σ_k = √μ_k = singularValues T k`.
  * `⟪T v_i, T v_j⟫ = ⟪G v_i, v_j⟫ = μ_i δ_ij`, so `‖T v_k‖ = σ_k`.
  * Frobenius inner product = Hilbert–Schmidt inner `∑_j ⟪S e_j, T e_j⟫`,
    which is `trace(Sᵀ∘T)` — basis-independent — hence `= ∑_k ⟪S v_k, T v_k⟫`.
  * `⟪S v_k, T v_k⟫ ≤ ‖S v_k‖·‖T v_k‖ ≤ ‖S‖·1·σ_k`; sum gives `‖S‖·Σσ_k`.
  * `Σ σ_k = nuclearNorm B`, `‖S‖ = spectralNorm A`.
-/
open Module InnerProductSpace LinearMap Matrix
open scoped BigOperators
/-! ### Operator-level SVD reconstruction & von Neumann inequality. -/
namespace SVDProbe
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
noncomputable abbrev gram (T : E →ₗ[ℝ] F) : E →ₗ[ℝ] E := adjoint T ∘ₗ T

theorem gram_symm (T : E →ₗ[ℝ] F) : (gram T).IsSymmetric :=
  T.isSymmetric_adjoint_comp_self

noncomputable def rsv (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) :
    OrthonormalBasis (Fin n) ℝ E :=
  (gram_symm T).eigenvectorBasis hn

noncomputable def evals (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) : Fin n → ℝ :=
  (gram_symm T).eigenvalues hn

theorem inner_Tv (T : E →ₗ[ℝ] F) (a b : E) :
    inner ℝ (T a) (T b) = inner ℝ (gram T a) b := by
  unfold gram
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]

theorem inner_Tv_eig (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (i j : Fin n) :
    inner ℝ (T (rsv T hn i)) (T (rsv T hn j))
      = if i = j then evals T hn i else 0 := by
  rw [inner_Tv]
  unfold gram rsv evals
  rw [show (adjoint T ∘ₗ T) ((gram_symm T).eigenvectorBasis hn i)
        = (gram T) ((gram_symm T).eigenvectorBasis hn i) from rfl]
  rw [(gram_symm T).apply_eigenvectorBasis hn i]
  rw [inner_smul_left]
  rw [orthonormal_iff_ite.mp ((gram_symm T).eigenvectorBasis hn).orthonormal i j]
  simp only [conj_trivial]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, mul_one, RCLike.ofReal_real_eq_id]; rfl
  · rw [if_neg h, if_neg h, mul_zero]

noncomputable def sval (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) : ℝ :=
  T.singularValues k

theorem sval_nonneg (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    0 ≤ sval T hn k := T.singularValues_nonneg k

theorem sval_sq (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    sval T hn k ^ 2 = evals T hn k := by
  unfold sval evals
  rw [T.sq_singularValues_fin hn k]

theorem norm_Tv (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    ‖T (rsv T hn k)‖ = sval T hn k := by
  have heig : inner ℝ (T (rsv T hn k)) (T (rsv T hn k)) = evals T hn k := by
    have h := inner_Tv_eig T hn k k
    rw [if_pos rfl] at h
    exact h
  have h2 : ‖T (rsv T hn k)‖ ^ 2 = sval T hn k ^ 2 := by
    rw [@norm_sq_eq_re_inner ℝ, heig, sval_sq, RCLike.re_to_real]
  have hnn := sval_nonneg T hn k
  nlinarith [norm_nonneg (T (rsv T hn k)), h2, hnn]

theorem hsInner_eq_trace {ι : Type*} [Fintype ι] (S T : E →ₗ[ℝ] F) (b : OrthonormalBasis ι ℝ E) :
    (∑ j, inner ℝ (S (b j)) (T (b j))) = (adjoint S ∘ₗ T).trace ℝ E := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right S (b j) (T (b j))]

theorem hsInner_basis_indep {ι : Type*} [Fintype ι] (S T : E →ₗ[ℝ] F)
    (b : OrthonormalBasis ι ℝ E) {n : ℕ} (hn : finrank ℝ E = n) :
    (∑ j, inner ℝ (S (b j)) (T (b j)))
      = ∑ k, inner ℝ (S (rsv T hn k)) (T (rsv T hn k)) := by
  rw [hsInner_eq_trace S T b, hsInner_eq_trace S T (rsv T hn)]

theorem vonNeumann_op {ι : Type*} [Fintype ι] (S : E →L[ℝ] F) (T : E →ₗ[ℝ] F)
    (b : OrthonormalBasis ι ℝ E) {n : ℕ} (hn : finrank ℝ E = n) :
    (∑ j, inner ℝ ((S : E →ₗ[ℝ] F) (b j)) (T (b j))) ≤ ‖S‖ * ∑ k, sval T hn k := by
  rw [hsInner_basis_indep (S : E →ₗ[ℝ] F) T b hn]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hSle : ‖(S : E →ₗ[ℝ] F) (rsv T hn k)‖ ≤ ‖S‖ * ‖(rsv T hn k : E)‖ := S.le_opNorm _
  calc inner ℝ ((S : E →ₗ[ℝ] F) (rsv T hn k)) (T (rsv T hn k))
      ≤ ‖(S : E →ₗ[ℝ] F) (rsv T hn k)‖ * ‖T (rsv T hn k)‖ := real_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖(rsv T hn k : E)‖) * ‖T (rsv T hn k)‖ := by
          apply mul_le_mul_of_nonneg_right hSle (norm_nonneg _)
    _ = ‖S‖ * sval T hn k := by
          rw [(rsv T hn).orthonormal.1 k, norm_Tv]; ring

end SVDProbe
/-! ### Matrix specialization to the platform statement. -/
namespace MatrixCompletion
open SVDProbe
variable {n1 n2 : ℕ}
theorem matrixInner_eq_hsInner (A B : RealMatrix n1 n2) :
    matrixInner A B
      = ∑ j, inner ℝ ((toEuclideanLin A) (EuclideanSpace.basisFun (Fin n2) ℝ j))
                      ((toEuclideanLin B) (EuclideanSpace.basisFun (Fin n2) ℝ j)) := by
  unfold matrixInner
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply]
  simp only [toEuclideanLin_apply]
  have hcol : ∀ (C : RealMatrix n1 n2),
      (C *ᵥ (EuclideanSpace.single j (1:ℝ)).ofLp) i = C i j := by
    intro C
    simp only [Matrix.mulVec, EuclideanSpace.ofLp_single, dotProduct_single, mul_one]
  rw [hcol A, hcol B]
  rw [show (⟪A i j, B i j⟫_ℝ : ℝ) = B i j * (starRingEnd ℝ) (A i j) from RCLike.inner_apply _ _,
      conj_trivial]; ring

theorem nuclearNorm_eq_sum_sval (B : RealMatrix n1 n2)
    (hn : finrank ℝ (EuclideanSpace ℝ (Fin n2)) = n2) :
    nuclearNorm B = ∑ k, sval (toEuclideanLin B) hn k := by
  unfold nuclearNorm sval
  set T := toEuclideanLin B
  rw [Finsupp.sum_of_support_subset T.singularValues
      (s := Finset.range n2) ?_ (fun _ x => x) (by intro _ _; rfl)]
  · rw [Finset.sum_range fun k => T.singularValues k]
  · intro k hk
    rw [Finset.mem_range]
    by_contra hge
    push_neg at hge
    have hz : T.singularValues k = 0 := by
      apply T.singularValues_of_finrank_le
      rw [hn]; exact hge
    rw [Finsupp.mem_support_iff] at hk
    exact hk hz

theorem trace_duality_C1 (A B : RealMatrix n1 n2) :
    matrixInner A B ≤ spectralNorm A * nuclearNorm B := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n2)) = n2 := finrank_euclideanSpace_fin
  rw [matrixInner_eq_hsInner A B, nuclearNorm_eq_sum_sval B hn]
  show (∑ j, inner ℝ ((toEuclideanLin A) (EuclideanSpace.basisFun (Fin n2) ℝ j))
                     ((toEuclideanLin B) (EuclideanSpace.basisFun (Fin n2) ℝ j)))
      ≤ spectralNorm A * ∑ k, sval (toEuclideanLin B) hn k
  unfold spectralNorm
  exact vonNeumann_op (LinearMap.toContinuousLinearMap (toEuclideanLin A))
    (toEuclideanLin B) (EuclideanSpace.basisFun (Fin n2) ℝ) hn

end MatrixCompletion
open MatrixCompletion
open scoped BigOperators
/-- C1 — von Neumann / matrix trace-duality inequality.
Source: Candès–Recht 2009 (arXiv:0805.4471), §3 Lemma 3.2, first inequality
(von Neumann's trace inequality 1937; Mirsky 1975). -/
theorem td_trace_duality {n₁ n₂ : ℕ} (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    matrixInner A B ≤ spectralNorm A * nuclearNorm B :=
  MatrixCompletion.trace_duality_C1 A B

end Part1

section Part2

/-!
L1 — `sign_matrix_inner_eq_nuclear_norm`:  `⟨E, M⟩ = ‖M‖_*`  (Candès–Recht 2009, eq.(3.3), p.15).
Easy half (orthonormality):  `⟨E, M⟩ = ∑_k σ_k`.
Deep half (SVD uniqueness):  `∑_k σ_k = nuclearNorm M` (eigenvalue-multiset / charpoly argument).
-/
namespace MatrixCompletion
open scoped Classical BigOperators
open Matrix LinearMap Module InnerProductSpace Polynomial WithLp
variable {n1 n2 r : Nat} {M : RealMatrix n1 n2}
open scoped Classical BigOperators
open Matrix LinearMap Module InnerProductSpace Polynomial WithLp
variable {n1 n2 r : Nat} {M : RealMatrix n1 n2}
/-- The Gram matrix `Mᵀ * M`. -/
noncomputable abbrev gramMat (M : RealMatrix n1 n2) : Matrix (Fin n2) (Fin n2) ℝ := Mᵀ * M

/-- `Mᵀ M = ∑_k σ_k² • (v_k v_kᵀ)` (using orthonormality of the left vectors `u`). -/
theorem gramMat_eq_sum (S : SVD M r) :
    gramMat M = ∑ k, (S.sigma k ^ 2) • Matrix.vecMulVec (S.v k) (S.v k) := by
  ext a b
  -- entrywise:  (Mᵀ M) a b = ∑_i M i a * M i b
  show (Mᵀ * M) a b = _
  rw [Matrix.mul_apply]
  have hMia : ∀ i a, M i a = ∑ l, S.sigma l * (S.u l i * S.v l a) := by
    intro i a
    have := congrFun (congrFun S.decomp i) a
    rw [this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  -- RHS entry
  have hRHS : (∑ k, (S.sigma k ^ 2) • Matrix.vecMulVec (S.v k) (S.v k)) a b
      = ∑ k, (S.sigma k ^ 2) * (S.v k a * S.v k b) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [hRHS]
  -- expand LHS
  have hLHS : (∑ i, Mᵀ a i * M i b) = ∑ i, M i a * M i b := by
    apply Finset.sum_congr rfl; intro i _; rw [Matrix.transpose_apply]
  rw [hLHS]
  calc (∑ i, M i a * M i b)
      = ∑ i, (∑ l, S.sigma l * (S.u l i * S.v l a)) * (∑ m, S.sigma m * (S.u m i * S.v m b)) := by
        apply Finset.sum_congr rfl; intro i _; rw [hMia i a, hMia i b]
    _ = ∑ i, ∑ l, ∑ m,
          (S.sigma l * S.sigma m) * (S.v l a * S.v m b) * (S.u l i * S.u m i) := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro m _
        ring
    _ = ∑ l, ∑ m, (S.sigma l * S.sigma m) * (S.v l a * S.v m b) * (∑ i, S.u l i * S.u m i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]
    _ = ∑ l, (S.sigma l ^ 2) * (S.v l a * S.v l b) := by
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_eq_single l]
        · rw [S.u_orthonormal l l, if_pos rfl]; ring
        · intro m _ hml
          rw [S.u_orthonormal l m, if_neg (fun h => hml h.symm)]; ring
        · intro h; exact absurd (Finset.mem_univ l) h

/-! ## Operator-level setup. -/
/-- `T = toEuclideanLin M`. -/
noncomputable abbrev Top (M : RealMatrix n1 n2) : EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n1) :=
  Matrix.toEuclideanLin M

/-- `G = adjoint T ∘ₗ T`, the Gram operator. -/
noncomputable abbrev Gop (M : RealMatrix n1 n2) : EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n2) :=
  LinearMap.adjoint (Top M) ∘ₗ (Top M)

theorem Gop_symm (M : RealMatrix n1 n2) : (Gop M).IsSymmetric :=
  (Top M).isSymmetric_adjoint_comp_self

/-- `G = toEuclideanLin (Mᵀ M)`. -/
theorem Gop_eq_toEuclideanLin (M : RealMatrix n1 n2) :
    Gop M = Matrix.toEuclideanLin (Mᵀ * M) := by
  have hadj : LinearMap.adjoint (Top M) = Matrix.toEuclideanLin Mᵀ := by
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (M)
    rw [show Mᵀ = Mᴴ from ?_]
    · exact h.symm
    · ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, hadj]
  -- toEuclideanLin Mᵀ (toEuclideanLin M x) = toEuclideanLin (Mᵀ * M) x
  apply (WithLp.equiv 2 (Fin n2 → ℝ)).injective
  simp only [WithLp.equiv_apply]
  rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
    Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]

/-- The right singular vector `vv k` as a point of Euclidean space. -/
noncomputable def vv (S : SVD M r) (k : Fin r) : EuclideanSpace ℝ (Fin n2) :=
  toLp 2 (S.v k)

theorem vv_ofLp (S : SVD M r) (k : Fin r) : ofLp (vv S k) = S.v k := rfl

/-- Orthonormality of the `vv k` in EuclideanSpace. -/
theorem vv_orthonormal (S : SVD M r) : Orthonormal ℝ (vv S) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [PiLp.inner_apply]
  simp only [vv, WithLp.ofLp_toLp]
  have := S.v_orthonormal k l
  rw [show (∑ x, (inner ℝ (S.v k x) (S.v l x)) ) = ∑ j, S.v k j * S.v l j from
    Finset.sum_congr rfl (fun x _ => by rw [show (inner ℝ (S.v k x) (S.v l x) : ℝ)
      = S.v l x * S.v k x from rfl, mul_comm])]
  rw [this]

/-- The matrix eigenvalue equation `(Mᵀ M) *ᵥ v_k = σ_k² • v_k`. -/
theorem gramMat_mulVec_v (S : SVD M r) (k : Fin r) :
    (Mᵀ * M) *ᵥ S.v k = (S.sigma k ^ 2) • S.v k := by
  have hg : (Mᵀ * M) = ∑ l, (S.sigma l ^ 2) • Matrix.vecMulVec (S.v l) (S.v l) :=
    gramMat_eq_sum S
  rw [hg]
  funext a
  simp only [Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct]
  -- ∑_b (∑_l σ_l² v_l a v_l b) v_k b = σ_k² v_k a
  rw [show (∑ b, (∑ l, S.sigma l ^ 2 * (S.v l a * S.v l b)) * S.v k b)
        = ∑ l, S.sigma l ^ 2 * S.v l a * (∑ b, S.v l b * S.v k b) from ?_]
  · rw [Finset.sum_eq_single k]
    · rw [S.v_orthonormal k k, if_pos rfl]; ring
    · intro l _ hlk
      rw [S.v_orthonormal l k, if_neg hlk]; ring
    · intro h; exact absurd (Finset.mem_univ k) h
  · have step1 : (∑ b, (∑ l, S.sigma l ^ 2 * (S.v l a * S.v l b)) * S.v k b)
          = ∑ b, ∑ l, (S.sigma l ^ 2 * S.v l a) * (S.v l b * S.v k b) := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [step1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]

/-- Eigenvector equation:  `G (vv k) = σ_k² • vv k`. -/
theorem Gop_vv (S : SVD M r) (k : Fin r) :
    Gop M (vv S k) = (S.sigma k ^ 2) • vv S k := by
  rw [Gop_eq_toEuclideanLin]
  apply (WithLp.equiv 2 (Fin n2 → ℝ)).injective
  simp only [WithLp.equiv_apply]
  rw [Matrix.ofLp_toEuclideanLin_apply, vv_ofLp, WithLp.ofLp_smul, vv_ofLp,
    gramMat_mulVec_v S k]

/-- The real inner `⟪vv_k, x⟫ = ∑_b v_k b · (ofLp x) b`. -/
theorem inner_vv (S : SVD M r) (k : Fin r) (x : EuclideanSpace ℝ (Fin n2)) :
    (inner ℝ (vv S k) x : ℝ) = ∑ b, S.v k b * (ofLp x) b := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro b _
  rw [show (inner ℝ ((ofLp (vv S k)) b) ((ofLp x) b) : ℝ) = (ofLp x) b * (ofLp (vv S k)) b from rfl,
    vv_ofLp]
  ring

/-- Operator form of the Gram operator: `G x = ∑_k σ_k² ⟪vv_k, x⟫ vv_k`. -/
theorem Gop_apply_eq_sum (S : SVD M r) (x : EuclideanSpace ℝ (Fin n2)) :
    Gop M x = ∑ k, (S.sigma k ^ 2 * (inner ℝ (vv S k) x)) • vv S k := by
  rw [Gop_eq_toEuclideanLin]
  apply (WithLp.equiv 2 (Fin n2 → ℝ)).injective
  simp only [WithLp.equiv_apply]
  have hg : (Mᵀ * M) = ∑ l, (S.sigma l ^ 2) • Matrix.vecMulVec (S.v l) (S.v l) :=
    gramMat_eq_sum S
  rw [Matrix.ofLp_toEuclideanLin_apply, hg, WithLp.ofLp_sum]
  funext a
  rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [WithLp.ofLp_smul]
  simp only [Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, dotProduct,
    Pi.smul_apply, smul_eq_mul]
  rw [inner_vv S k x, vv_ofLp, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b _
  ring

/-! ## Eigenbasis construction. -/
theorem r_le_n2 (S : SVD M r) : r ≤ n2 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n2)) = n2 := finrank_euclideanSpace_fin
  have hli := (vv_orthonormal S).linearIndependent
  have := hli.fintype_card_le_finrank (M := EuclideanSpace ℝ (Fin n2))
  simpa [hfin] using this

/-- Inclusion `Fin r ↪ Fin n2`. -/
noncomputable def incl (S : SVD M r) : Fin r → Fin n2 := fun k => Fin.castLE (r_le_n2 S) k

theorem incl_injective (S : SVD M r) : Function.Injective (incl S) := by
  intro a b h
  exact Fin.castLE_injective (r_le_n2 S) h

/-- The total extension of `vv` to `Fin n2 → E` (junk `0` off the range). -/
noncomputable def vext (S : SVD M r) : Fin n2 → EuclideanSpace ℝ (Fin n2) :=
  Function.extend (incl S) (vv S) 0

theorem vext_incl (S : SVD M r) (k : Fin r) : vext S (incl S k) = vv S k := by
  unfold vext
  rw [(incl_injective S).extend_apply]

/-- `Fin r ≃ range (incl S)`, used to index the restricted family without
building subtype elements whose membership proof is only type-correct at
default transparency. -/
noncomputable def inclEquiv (S : SVD M r) : Fin r ≃ Set.range (incl S) :=
  Equiv.ofInjective (incl S) (incl_injective S)

theorem vext_restrict_inclEquiv (S : SVD M r) (k : Fin r) :
    (Set.range (incl S)).restrict (vext S) (inclEquiv S k) = vv S k := vext_incl S k

theorem vext_orthonormal_restrict (S : SVD M r) :
    Orthonormal ℝ ((Set.range (incl S)).restrict (vext S)) := by
  rw [orthonormal_iff_ite]
  intro i j
  obtain ⟨ki, rfl⟩ := (inclEquiv S).surjective i
  obtain ⟨kj, rfl⟩ := (inclEquiv S).surjective j
  rw [vext_restrict_inclEquiv, vext_restrict_inclEquiv,
    orthonormal_iff_ite.mp (vv_orthonormal S) ki kj]
  by_cases h : ki = kj
  · subst h; simp
  · rw [if_neg h, if_neg (fun hc => h ((inclEquiv S).injective hc))]

/-- The extended orthonormal basis whose first `r` vectors are the `vv k`. -/
noncomputable def bb (S : SVD M r) : OrthonormalBasis (Fin n2) ℝ (EuclideanSpace ℝ (Fin n2)) :=
  (vext_orthonormal_restrict S).exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) |>.choose

theorem bb_spec (S : SVD M r) : ∀ i ∈ Set.range (incl S), bb S i = vext S i :=
  (vext_orthonormal_restrict S).exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin]) |>.choose_spec

theorem bb_incl (S : SVD M r) (k : Fin r) : bb S (incl S k) = vv S k := by
  rw [bb_spec S (incl S k) (Set.mem_range_self k), vext_incl]

/-- The diagonal eigenvalue function: `σ_k²` on `incl k`, `0` elsewhere. -/
noncomputable def dvec (S : SVD M r) : Fin n2 → ℝ :=
  fun i => if h : ∃ k, incl S k = i then S.sigma h.choose ^ 2 else 0

theorem dvec_incl (S : SVD M r) (k : Fin r) : dvec S (incl S k) = S.sigma k ^ 2 := by
  unfold dvec
  have hex : ∃ k', incl S k' = incl S k := ⟨k, rfl⟩
  rw [dif_pos hex]
  have : hex.choose = k := incl_injective S hex.choose_spec
  rw [this]

theorem dvec_not_range (S : SVD M r) (i : Fin n2) (hi : ¬ ∃ k, incl S k = i) :
    dvec S i = 0 := by
  unfold dvec; rw [dif_neg hi]

/-- `bb i` for `i` outside the range of `incl` is orthogonal to every `vv k`. -/
theorem bb_orthogonal_vv (S : SVD M r) (i : Fin n2) (hi : ¬ ∃ k, incl S k = i) (k : Fin r) :
    (inner ℝ (vv S k) (bb S i) : ℝ) = 0 := by
  rw [← bb_incl S k]
  have hne : incl S k ≠ i := fun h => hi ⟨k, h⟩
  have := (bb S).orthonormal
  rw [orthonormal_iff_ite] at this
  rw [this (incl S k) i, if_neg hne]

/-- Key eigen-equation in the extended basis: `G (bb i) = dvec i • bb i`. -/
theorem Gop_bb (S : SVD M r) (i : Fin n2) :
    Gop M (bb S i) = dvec S i • bb S i := by
  by_cases hi : ∃ k, incl S k = i
  · obtain ⟨k, rfl⟩ := hi
    rw [bb_incl, Gop_vv, dvec_incl]
  · -- i outside range: G (bb i) = 0 and dvec i = 0
    rw [dvec_not_range S i hi, zero_smul]
    rw [Gop_apply_eq_sum S]
    apply Finset.sum_eq_zero
    intro k _
    rw [bb_orthogonal_vv S i hi k, mul_zero, zero_smul]

/-! ## Charpoly and the eigenvalue multiset. -/
/-- `G` is diagonal (with diagonal `dvec`) in the basis `bb`. -/
theorem toMatrix_bb_diagonal (S : SVD M r) :
    LinearMap.toMatrix (bb S).toBasis (bb S).toBasis (Gop M) = Matrix.diagonal (dvec S) := by
  ext i j
  rw [LinearMap.toMatrix_apply, (bb S).coe_toBasis, Gop_bb S j, map_smul, Finsupp.smul_apply,
    (bb S).coe_toBasis_repr_apply, (bb S).repr_self, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [EuclideanSpace.single_apply, if_neg h, if_neg h, smul_zero]

/-- `charpoly G = ∏_i (X - C (dvec i))`. -/
theorem charpoly_Gop (S : SVD M r) :
    (Gop M).charpoly = ∏ i, (Polynomial.X - Polynomial.C (dvec S i)) := by
  rw [← (Gop M).charpoly_toMatrix (bb S).toBasis, toMatrix_bb_diagonal S,
    Matrix.charpoly_diagonal]

/-! ## The eigenvalue multiset equals the `dvec` multiset, and the final sum. -/
/-- The multiset of `dvec` values equals the multiset of `G`-eigenvalues. -/
theorem eigenvalues_multiset_eq (S : SVD M r) (hn : finrank ℝ (EuclideanSpace ℝ (Fin n2)) = n2) :
    (Finset.univ.val.map ((Gop_symm M).eigenvalues hn))
      = Finset.univ.val.map (dvec S) := by
  -- both equal (charpoly G).roots (as ℝ-multisets, since RCLike.ofReal = id over ℝ)
  have hroots_g := (Gop_symm M).roots_charpoly_eq_eigenvalues hn
  have hcp := charpoly_Gop S
  -- roots of ∏(X - C dvec i)
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (dvec S i)))
      = ((Finset.univ.val.map (dvec S)).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rw [Finset.prod_eq_multiset_prod]
    rfl
  have hroots_d : (Gop M).charpoly.roots = Finset.univ.val.map (dvec S) := by
    rw [hcp, hprod, Polynomial.roots_multiset_prod_X_sub_C]
  -- combine; ofReal over ℝ is the identity
  rw [hroots_d] at hroots_g
  -- hroots_g : univ.val.map dvec = univ.val.map (ofReal ∘ eigenvalues G)
  rw [hroots_g]
  apply Multiset.map_congr rfl
  intro x _
  simp [Function.comp]

/-- THE TARGET (SVD uniqueness): `∑_k σ_k = nuclearNorm M`. -/
theorem svd_sigma_sum_eq_nuclearNorm (S : SVD M r) :
    ∑ k, S.sigma k = nuclearNorm M := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n2)) = n2 := finrank_euclideanSpace_fin
  set T := Matrix.toEuclideanLin M with hT
  -- Step A: nuclearNorm M = ∑_{i:Fin n2} singularValues T i
  have hnuc : nuclearNorm M = ∑ i : Fin n2, T.singularValues i := by
    unfold nuclearNorm
    rw [← hT]
    rw [Finsupp.sum_of_support_subset T.singularValues
        (s := Finset.range n2) ?_ (fun _ x => x) (by intro _ _; rfl)]
    · rw [Finset.sum_range fun k => T.singularValues k]
    · intro k hk
      rw [Finset.mem_range]
      by_contra hge
      push_neg at hge
      have : T.singularValues k = 0 := by
        apply T.singularValues_of_finrank_le; rw [hn]; exact hge
      rw [Finsupp.mem_support_iff] at hk; exact hk this
  -- Step B: singularValues T i = √(eigenvalues G i)
  have hsv : ∀ i : Fin n2, T.singularValues i = Real.sqrt ((Gop_symm M).eigenvalues hn i) := by
    intro i
    rw [T.singularValues_fin hn i]
  rw [hnuc]
  -- ∑ singularValues T i = ∑ √(eigenvalues G i)
  rw [show (∑ i : Fin n2, T.singularValues i)
      = ∑ i : Fin n2, Real.sqrt ((Gop_symm M).eigenvalues hn i) from
    Finset.sum_congr rfl (fun i _ => hsv i)]
  -- Convert finite sums to multiset sums and use the multiset equality
  have hconv1 : (∑ i : Fin n2, Real.sqrt ((Gop_symm M).eigenvalues hn i))
        = ((Finset.univ.val.map ((Gop_symm M).eigenvalues hn)).map Real.sqrt).sum := by
    rw [Multiset.map_map]; rfl
  have hconv2 : ((Finset.univ.val.map (dvec S)).map Real.sqrt).sum
        = ∑ i : Fin n2, Real.sqrt (dvec S i) := by
    rw [Multiset.map_map]; rfl
  rw [hconv1, eigenvalues_multiset_eq S hn, hconv2]
  -- ∑_{i:Fin n2} √(dvec i) = ∑_k σ_k  (off-range terms vanish, on-range √(σ_k²)=σ_k)
  rw [show (∑ i : Fin n2, Real.sqrt (dvec S i))
        = ∑ k : Fin r, Real.sqrt (dvec S (incl S k)) from ?_]
  · refine (Finset.sum_congr rfl (fun k _ => ?_)).symm
    rw [dvec_incl, Real.sqrt_sq (le_of_lt (S.sigma_pos k))]
  · -- off-range vanish
    rw [← Finset.sum_image (f := fun i => Real.sqrt (dvec S i)) (g := incl S)
      (by intro a _ b _ h; exact incl_injective S h)]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    -- i ∉ image incl univ  ⇒  i ∉ range incl  ⇒  dvec i = 0
    rw [dvec_not_range S i ?_, Real.sqrt_zero]
    rintro ⟨k, rfl⟩
    exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

open scoped Classical BigOperators
/-- Reorder a 4-fold finite sum, pulling the inner pair of indices `(k,l)` out. -/
theorem sum4_reorder {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have hL : (∑ i, ∑ j, ∑ k, ∑ l, f i j k l)
      = ∑ p : α × β, ∑ q : γ × δ, f p.1 p.2 q.1 q.2 := by
    rw [← Fintype.sum_prod_type' (fun (i : α) (j : β) => ∑ k, ∑ l, f i j k l)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Fintype.sum_prod_type' (fun (k : γ) (l : δ) => f p.1 p.2 k l)]
  have hR : (∑ k, ∑ l, ∑ i, ∑ j, f i j k l)
      = ∑ q : γ × δ, ∑ p : α × β, f p.1 p.2 q.1 q.2 := by
    rw [← Fintype.sum_prod_type' (fun (k : γ) (l : δ) => ∑ i, ∑ j, f i j k l)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Fintype.sum_prod_type' (fun (i : α) (j : β) => f i j q.1 q.2)]
  rw [hL, hR, Finset.sum_comm]

/-- EASY half of L1: the sign matrix inner product with `M` is the sum of the
SVD singular values, by orthonormality of the singular vectors. -/
theorem signMatrix_inner_eq_sum_sigma (S : SVD M r) :
    matrixInner (signMatrix S) M = ∑ k, S.sigma k := by
  unfold matrixInner
  -- entry-wise SVD expansion of M (real equation, no motive problem)
  have hMij : ∀ i j, M i j = ∑ l, S.sigma l * (S.u l i * S.v l j) := by
    intro i j
    have := congrFun (congrFun S.decomp i) j
    rw [this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hEij : ∀ i j, (signMatrix S) i j = ∑ k, S.u k i * S.v k j := by
    intro i j
    unfold signMatrix
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hentry : ∀ i j,
      (signMatrix S) i j * M i j
        = ∑ k, ∑ l, (S.sigma l) * (S.u k i * S.u l i) * (S.v k j * S.v l j) := by
    intro i j
    rw [hEij i j, hMij i j, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  calc (∑ i, ∑ j, (signMatrix S) i j * M i j)
      = ∑ i, ∑ j, ∑ k, ∑ l, (S.sigma l) * (S.u k i * S.u l i) * (S.v k j * S.v l j) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hentry i j]
    _ = ∑ k, ∑ l, ∑ i, ∑ j,
          (S.sigma l) * (S.u k i * S.u l i) * (S.v k j * S.v l j) :=
        sum4_reorder (fun i j k l => (S.sigma l) * (S.u k i * S.u l i) * (S.v k j * S.v l j))
    _ = ∑ k, ∑ l, (S.sigma l) *
          ((∑ i, S.u k i * S.u l i) * (∑ j, S.v k j * S.v l j)) := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = ∑ k, S.sigma k := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_eq_single k]
        · rw [S.u_orthonormal k k, S.v_orthonormal k k]; simp
        · intro l _ hlk
          rw [S.u_orthonormal k l]
          rw [if_neg (fun h => hlk h.symm)]
          ring
        · intro h; exact absurd (Finset.mem_univ k) h

end MatrixCompletion
open MatrixCompletion
/-- L1 — the sign matrix realizes the nuclear norm (Candès–Recht 2009, eq.(3.3)). -/
theorem td_sign_inner {n₁ n₂ r : ℕ} {M : Matrix (Fin n₁) (Fin n₂) ℝ} (S : SVD M r) :
    matrixInner (signMatrix S) M = nuclearNorm M := by
  rw [signMatrix_inner_eq_sum_sigma S, svd_sigma_sum_eq_nuclearNorm S]

end Part2

section Part3

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators
namespace LOO
noncomputable section
variable {n : ℕ}
/-- Euclidean length -/
def e (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

abbrev sn (X : RealMatrix n n) : ℝ := MatrixCompletion.spectralNorm X

abbrev fn (X : RealMatrix n n) : ℝ := frobeniusNorm X

def rn (X : RealMatrix n n) (i : Fin n) : ℝ := e (X i)

lemma e_nonneg (x : Fin n → ℝ) : 0 ≤ e x := norm_nonneg _

lemma e_sq (x : Fin n → ℝ) : e x ^ 2 = ∑ i, x i ^ 2 := by
  unfold e; rw [EuclideanSpace.norm_sq_eq]; simp

lemma e_add (x y : Fin n → ℝ) : e (x + y) ≤ e x + e y := by
  unfold e; rw [WithLp.toLp_add]; exact norm_add_le _ _

lemma e_neg (x : Fin n → ℝ) : e (-x) = e x := by
  unfold e; rw [WithLp.toLp_neg]; exact norm_neg _

lemma dot_le (x y : Fin n → ℝ) : |x ⬝ᵥ y| ≤ e x * e y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (e_nonneg _) (e_nonneg _))
  rw [mul_pow, e_sq, e_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma e_self (x : Fin n → ℝ) : x ⬝ᵥ x = e x ^ 2 := by
  rw [e_sq]; exact Finset.sum_congr rfl (fun i _ => (sq (x i)).symm)

section
open scoped Matrix.Norms.L2Operator
lemma sn_eq (X : RealMatrix n n) : sn X = ‖X‖ := rfl

lemma sn_mul (X Y : RealMatrix n n) : sn (X * Y) ≤ sn X * sn Y := Matrix.l2_opNorm_mul _ _

lemma sn_tr (X : RealMatrix n n) : sn X.transpose = sn X := by
  rw [sn_eq, sn_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

lemma sn_neg (X : RealMatrix n n) : sn (-X) = sn X := by rw [sn_eq, sn_eq, norm_neg]

lemma sn_vec (X : RealMatrix n n) (y : Fin n → ℝ) : e (Matrix.mulVec X y) ≤ sn X * e y := by
  exact Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 y)

lemma sn_proj_le (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) : sn P ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hT, hP] at h
  have h0 : 0 ≤ ‖P‖ := norm_nonneg _
  rw [sn_eq]; nlinarith

lemma sn_sq (X : RealMatrix n n) : sn X * sn X = sn (X.transpose * X) := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self X
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.symm

end
lemma sn_nonneg (X : RealMatrix n n) : 0 ≤ sn X := g4_spec_nonneg X

lemma sn_add (X Y : RealMatrix n n) : sn (X + Y) ≤ sn X + sn Y := g4_spec_add X Y

lemma sn_sub (X Y : RealMatrix n n) : sn (X - Y) ≤ sn X + sn Y := by
  rw [sub_eq_add_neg, ← sn_neg Y]; exact sn_add X (-Y)

lemma sn_le_of_bilin (X : RealMatrix n n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x y : Fin n → ℝ, x ⬝ᵥ (Matrix.mulVec X y) ≤ c * e x * e y) : sn X ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun v => ?_)
  have h1 := h (Matrix.mulVec X (WithLp.ofLp v)) (WithLp.ofLp v)
  rw [e_self] at h1
  have h2 : e (Matrix.mulVec X (WithLp.ofLp v)) ≤ c * e (WithLp.ofLp v) := by
    rcases (e_nonneg (Matrix.mulVec X (WithLp.ofLp v))).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hc (e_nonneg _)
    · nlinarith
  exact h2

lemma bilin_le (X : RealMatrix n n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.mulVec X y) ≤ sn X * e x * e y := by
  calc x ⬝ᵥ (Matrix.mulVec X y) ≤ e x * e (Matrix.mulVec X y) := (le_abs_self _).trans (dot_le _ _)
    _ ≤ e x * (sn X * e y) := mul_le_mul_of_nonneg_left (sn_vec X y) (e_nonneg _)
    _ = _ := by ring

lemma rn_nonneg (X : RealMatrix n n) (i : Fin n) : 0 ≤ rn X i := e_nonneg _

lemma rn_sq (X : RealMatrix n n) (i : Fin n) : rn X i ^ 2 = ∑ j, X i j ^ 2 := e_sq _

lemma rn_add (X Y : RealMatrix n n) (i : Fin n) : rn (X + Y) i ≤ rn X i + rn Y i := e_add _ _

lemma rn_neg (X : RealMatrix n n) (i : Fin n) : rn (-X) i = rn X i := e_neg _

lemma rn_mul (X Y : RealMatrix n n) (i : Fin n) : rn (X * Y) i ≤ rn X i * sn Y := by
  have h : (X * Y) i = Matrix.mulVec Y.transpose (X i) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  unfold rn; rw [h, ← sn_tr Y, mul_comm]; exact sn_vec _ _

lemma entry_mul (X Y : RealMatrix n n) (i j : Fin n) :
    |(X * Y) i j| ≤ rn X i * rn Y.transpose j := dot_le (X i) (Y.transpose j)

/-- Hadamard multiplier -/
def msk (q X : RealMatrix n n) : RealMatrix n n := fun i j => q i j * X i j

lemma msk_add (q X Y : RealMatrix n n) : msk q (X + Y) = msk q X + msk q Y := by
  ext i j; simp [msk, mul_add]

lemma msk_sub (q X Y : RealMatrix n n) : msk q (X - Y) = msk q X - msk q Y := by
  ext i j; simp [msk, mul_sub]

lemma msk_smul (q X : RealMatrix n n) (c : ℝ) : msk q (c • X) = c • msk q X := by
  ext i j; simp [msk]; ring

lemma msk_tr (q X : RealMatrix n n) : (msk q X).transpose = msk q.transpose X.transpose := rfl

lemma sn_msk_mul (q A B : RealMatrix n n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i, rn A i ≤ a) (hB : ∀ j, rn B.transpose j ≤ b) :
    sn (msk q (A * B)) ≤ sn q * a * b := by
  refine sn_le_of_bilin _ _ (mul_nonneg (mul_nonneg (sn_nonneg _) ha) hb) (fun x y => ?_)
  have h1 : x ⬝ᵥ (Matrix.mulVec (msk q (A * B)) y)
      = ∑ k, (fun i => x i * A i k) ⬝ᵥ (Matrix.mulVec q (fun j => y j * B k j)) := by
    simp only [dotProduct, Matrix.mulVec, msk, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
      (s' := fun _ => Finset.univ) (by simp)]
    calc _ = ∑ j, ∑ k, ∑ i, x i * (q i j * (A i k * B k j) * y j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, x i * (q i j * (A i k * B k j) * y j) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          ring
  have hx : ∑ k, e (fun i => x i * A i k) ^ 2 ≤ (a * e x) ^ 2 := by
    simp only [e_sq]
    rw [Finset.sum_comm, mul_pow, e_sq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have : ∑ k, (x i * A i k) ^ 2 = x i ^ 2 * rn A i ^ 2 := by
      rw [rn_sq, Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rn_nonneg _ _) (hA i) 2) (sq_nonneg _)
  have hy : ∑ k, e (fun j => y j * B k j) ^ 2 ≤ (b * e y) ^ 2 := by
    simp only [e_sq]
    rw [Finset.sum_comm, mul_pow, e_sq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have : ∑ k, (y i * B k i) ^ 2 = y i ^ 2 * rn B.transpose i ^ 2 := by
      rw [rn_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by simp [Matrix.transpose_apply]; ring)
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rn_nonneg _ _) (hB i) 2) (sq_nonneg _)
  rw [h1]
  calc ∑ k, (fun i => x i * A i k) ⬝ᵥ (Matrix.mulVec q (fun j => y j * B k j))
      ≤ ∑ k, sn q * (e (fun i => x i * A i k) * e (fun j => y j * B k j)) :=
        Finset.sum_le_sum (fun k _ => (bilin_le _ _ _).trans (by rw [mul_assoc]))
    _ = sn q * ∑ k, e (fun i => x i * A i k) * e (fun j => y j * B k j) := by
        rw [Finset.mul_sum]
    _ ≤ sn q * ((a * e x) * (b * e y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sn_nonneg _)
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        exact mul_le_mul (Real.sqrt_le_iff.2 ⟨mul_nonneg ha (e_nonneg _), hx⟩)
          (Real.sqrt_le_iff.2 ⟨mul_nonneg hb (e_nonneg _), hy⟩) (Real.sqrt_nonneg _)
          (mul_nonneg ha (e_nonneg _))
    _ = _ := by ring

/-! Frobenius inner product -/
lemma mi_self (X : RealMatrix n n) : matrixInner X X = fn X ^ 2 := by
  unfold fn frobeniusNorm
  rw [Real.sq_sqrt (g4_frobSq_nonneg X)]
  unfold matrixInner frobeniusNormSq
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma mi_le (X Y : RealMatrix n n) : |matrixInner X Y| ≤ fn X * fn Y := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (g4_frob_nonneg _) (g4_frob_nonneg _))
  rw [mul_pow, ← mi_self, ← mi_self]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simp only [Fintype.sum_prod_type, sq] at h
  simp only [sq]
  exact h

lemma mi_add_right (X Y Z : RealMatrix n n) :
    matrixInner X (Y + Z) = matrixInner X Y + matrixInner X Z := by
  unfold matrixInner; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma mi_neg_right (X Y : RealMatrix n n) : matrixInner X (-Y) = - matrixInner X Y := by
  unfold matrixInner; simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma mi_comm (X Y : RealMatrix n n) : matrixInner X Y = matrixInner Y X := by
  unfold matrixInner; simp only [mul_comm]

lemma mi_tr (X Y : RealMatrix n n) : matrixInner X.transpose Y.transpose = matrixInner X Y := by
  unfold matrixInner; rw [Finset.sum_comm]; rfl

lemma fn_tr (X : RealMatrix n n) : fn X.transpose = fn X := by
  have h : fn X.transpose ^ 2 = fn X ^ 2 := by rw [← mi_self, ← mi_self, mi_tr]
  exact (sq_eq_sq₀ (g4_frob_nonneg _) (g4_frob_nonneg _)).1 h

lemma fn_sq (X : RealMatrix n n) : fn X ^ 2 = ∑ i, rn X i ^ 2 := by
  rw [← mi_self]; unfold matrixInner
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rn_sq]; exact Finset.sum_congr rfl (fun j _ => by ring)

lemma rn_le_fn (X : RealMatrix n n) (i : Fin n) : rn X i ≤ fn X := by
  refine (sq_le_sq₀ (rn_nonneg _ _) (g4_frob_nonneg _)).1 ?_
  rw [fn_sq]
  exact Finset.single_le_sum (f := fun i => rn X i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

lemma fn_neg (X : RealMatrix n n) : fn (-X) = fn X := by
  rw [← neg_one_smul ℝ X, fn, g4_frob_smul]; simp

lemma fn_sub (X Y : RealMatrix n n) : fn (X - Y) ≤ fn X + fn Y := by
  rw [sub_eq_add_neg, ← fn_neg Y]; exact g4_frob_add X (-Y)

/-- projection is a Frobenius contraction -/
lemma fn_proj (P X : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) :
    fn (P * X) ≤ fn X := by
  have h : fn (P * X) ^ 2 ≤ fn X * fn (P * X) := by
    rw [← mi_self]
    have : matrixInner (P * X) (P * X) = matrixInner X (P * X) := by
      rw [g7_mi_trace, g7_mi_trace, Matrix.transpose_mul, hT, Matrix.mul_assoc, ← Matrix.mul_assoc P,
        hP]
    rw [this]; exact (le_abs_self _).trans (mi_le _ _)
  have h0 : 0 ≤ fn (P * X) := g4_frob_nonneg _
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]; exact g4_frob_nonneg _
  · nlinarith

end
end LOO
end Part3

section Part4

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
/-- abstract data of the tangent space -/
structure Dat (n : ℕ) (ρ : ℝ) where
  P : RealMatrix n n
  R : RealMatrix n n
  E : RealMatrix n n
  hP : P * P = P
  hPt : P.transpose = P
  hR : R * R = R
  hRt : R.transpose = R
  hPE : P * E = E
  hER : E * R = E
  hPd : ∀ i, P i i ≤ ρ
  hRd : ∀ i, R i i ≤ ρ
  hEr : ∀ i, rn E i ≤ Real.sqrt ρ
  hEc : ∀ j, rn E.transpose j ≤ Real.sqrt ρ
  hEs : sn E ≤ 1
  h0 : 0 ≤ ρ
  h1 : ρ ≤ 1

def Dat.tr (d : Dat n ρ) : Dat n ρ where
  P := d.R
  R := d.P
  E := d.E.transpose
  hP := d.hR
  hPt := d.hRt
  hR := d.hP
  hRt := d.hPt
  hPE := by
    have h := congrArg Matrix.transpose d.hER
    rwa [Matrix.transpose_mul, d.hRt] at h
  hER := by
    have h := congrArg Matrix.transpose d.hPE
    rwa [Matrix.transpose_mul, d.hPt] at h
  hPd := d.hRd
  hRd := d.hPd
  hEr := d.hEc
  hEc := by simpa using d.hEr
  hEs := by rw [sn_tr]; exact d.hEs
  h0 := d.h0
  h1 := d.h1

/-- tangent projection -/
def Dat.T (d : Dat n ρ) (X : RealMatrix n n) : RealMatrix n n := d.P * X + X * d.R - d.P * X * d.R

lemma T_tr (d : Dat n ρ) (X : RealMatrix n n) : d.tr.T X.transpose = (d.T X).transpose := by
  simp only [Dat.T, Dat.tr, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    d.hPt, d.hRt, Matrix.mul_assoc]
  abel

lemma T_add (d : Dat n ρ) (X Y : RealMatrix n n) : d.T (X + Y) = d.T X + d.T Y := by
  simp only [Dat.T, Matrix.mul_add, Matrix.add_mul]; abel

lemma T_sub (d : Dat n ρ) (X Y : RealMatrix n n) : d.T (X - Y) = d.T X - d.T Y := by
  simp only [Dat.T, Matrix.mul_sub, Matrix.sub_mul]; abel

lemma T_smul (d : Dat n ρ) (c : ℝ) (X : RealMatrix n n) : d.T (c • X) = c • d.T X := by
  simp only [Dat.T, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add]

lemma T_idem (d : Dat n ρ) (X : RealMatrix n n) : d.T (d.T X) = d.T X := by
  have hB' : ∀ Y : RealMatrix n n, Y * d.R * d.R = Y * d.R := by
    intro Y; rw [Matrix.mul_assoc, d.hR]
  simp only [Dat.T, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, d.hP, hB']
  abel

lemma T_E (d : Dat n ρ) : d.T d.E = d.E := by
  rw [Dat.T, d.hPE, d.hER]; abel

lemma T_sa (d : Dat n ρ) (A B : RealMatrix n n) :
    matrixInner (d.T A) B = matrixInner A (d.T B) := by
  rw [g7_mi_trace, g7_mi_trace, Dat.T, Dat.T]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, d.hPt, d.hRt,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_sub, Matrix.mul_assoc]
  have h1 : Matrix.trace (d.R * (Matrix.transpose A * B))
      = Matrix.trace (Matrix.transpose A * (B * d.R)) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : Matrix.trace (d.R * (Matrix.transpose A * (d.P * B)))
      = Matrix.trace (Matrix.transpose A * (d.P * (B * d.R))) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2]

/-! projection rows -/
lemma P_row (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) (i : Fin n) :
    rn P i ^ 2 = P i i := by
  rw [rn_sq]
  conv_rhs => rw [← hP, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : P j i = P i j := by conv_lhs => rw [← hT, Matrix.transpose_apply]
  rw [this, sq]

lemma P_row_le (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) (r : ℝ)
    (h : ∀ i, P i i ≤ r) (i : Fin n) : rn P i ≤ Real.sqrt r :=
  Real.le_sqrt_of_sq_le (by rw [P_row P hP hT]; exact h i)

lemma P_entry_le (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, P i i ≤ r) (i j : Fin n) : |P i j| ≤ r := by
  have h1 := entry_mul P P i j
  rw [hP, hT] at h1
  calc |P i j| ≤ rn P i * rn P j := h1
    _ ≤ Real.sqrt r * Real.sqrt r := mul_le_mul (P_row_le P hP hT r h i) (P_row_le P hP hT r h j)
        (rn_nonneg _ _) (Real.sqrt_nonneg _)
    _ = r := Real.mul_self_sqrt hr

/-! the size functional -/
def nu (ρ : ℝ) (X : RealMatrix n n) : ℝ :=
  max (⨆ i, rn X i) (max (⨆ j, rn X.transpose j) (Real.sqrt ρ * sn X))

lemma nu_row (X : RealMatrix n n) (i : Fin n) : rn X i ≤ nu ρ X :=
  (le_ciSup (f := fun i => rn X i) (Set.finite_range _).bddAbove i).trans (le_max_left _ _)

lemma nu_col (X : RealMatrix n n) (j : Fin n) : rn X.transpose j ≤ nu ρ X :=
  (le_ciSup (f := fun j => rn X.transpose j) (Set.finite_range _).bddAbove j).trans
    ((le_max_left _ _).trans (le_max_right _ _))

lemma nu_sn (X : RealMatrix n n) : Real.sqrt ρ * sn X ≤ nu ρ X :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma nu_nonneg (X : RealMatrix n n) : 0 ≤ nu ρ X :=
  (mul_nonneg (Real.sqrt_nonneg _) (sn_nonneg _)).trans (nu_sn X)

lemma nu_le (X : RealMatrix n n) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ i, rn X i ≤ c)
    (h2 : ∀ j, rn X.transpose j ≤ c) (h3 : Real.sqrt ρ * sn X ≤ c) : nu ρ X ≤ c :=
  max_le (Real.iSup_le h1 hc) (max_le (Real.iSup_le h2 hc) h3)

lemma nu_tr (X : RealMatrix n n) : nu ρ X.transpose = nu ρ X := by
  unfold nu; rw [Matrix.transpose_transpose, sn_tr, max_left_comm]

lemma sqrt_le_one (h : ρ ≤ 1) : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 h

lemma nu_add_fn (h1 : ρ ≤ 1) (X Y : RealMatrix n n) : nu ρ (X + Y) ≤ nu ρ X + fn Y := by
  have hY : 0 ≤ fn Y := g4_frob_nonneg _
  refine nu_le _ _ (add_nonneg (nu_nonneg _) hY) (fun i => ?_) (fun j => ?_) ?_
  · exact (rn_add X Y i).trans (add_le_add (nu_row _ _) (rn_le_fn _ _))
  · rw [Matrix.transpose_add]
    refine (rn_add _ _ j).trans (add_le_add (nu_col _ _) ?_)
    rw [← fn_tr Y]; exact rn_le_fn _ _
  · have a1 : sn (X + Y) ≤ sn X + fn Y :=
      (sn_add X Y).trans (add_le_add le_rfl (g4_spec_le_frob Y))
    have a2 := mul_le_mul_of_nonneg_left a1 (Real.sqrt_nonneg ρ)
    have a3 := mul_le_mul_of_nonneg_right (sqrt_le_one h1) hY
    have a4 := nu_sn (ρ := ρ) X
    linarith

/-! structure of tangent matrices -/
lemma col_XR (d : Dat n ρ) (X : RealMatrix n n) (j : Fin n) :
    rn (X * d.R).transpose j ≤ nu ρ X := by
  rw [Matrix.transpose_mul]
  refine (rn_mul _ _ _).trans ?_
  rw [d.hRt, sn_tr]
  exact (mul_le_mul_of_nonneg_right (P_row_le d.R d.hR d.hRt ρ d.hRd j) (sn_nonneg _)).trans
    (nu_sn X)

lemma split3 (d : Dat n ρ) (X : RealMatrix n n) (hX : d.T X = X) :
    X = d.P * X + X * d.R - d.P * (X * d.R) := by
  conv_lhs => rw [← hX, Dat.T, Matrix.mul_assoc]

lemma entry_T (d : Dat n ρ) (X : RealMatrix n n) (hX : d.T X = X) (i j : Fin n) :
    |X i j| ≤ 3 * Real.sqrt ρ * nu ρ X := by
  have hs := split3 d X hX
  have hsq := Real.sqrt_nonneg ρ
  have hPr := P_row_le d.P d.hP d.hPt ρ d.hPd i
  have hRr := P_row_le d.R d.hR d.hRt ρ d.hRd j
  have a1 : |(d.P * X) i j| ≤ Real.sqrt ρ * nu ρ X :=
    (entry_mul _ _ _ _).trans (mul_le_mul hPr (nu_col _ _) (rn_nonneg _ _) hsq)
  have a2 : |(X * d.R) i j| ≤ Real.sqrt ρ * nu ρ X := by
    refine (entry_mul _ _ _ _).trans ?_
    rw [d.hRt, mul_comm]
    exact mul_le_mul hRr (nu_row _ _) (rn_nonneg _ _) hsq
  have a3 : |(d.P * (X * d.R)) i j| ≤ Real.sqrt ρ * nu ρ X :=
    (entry_mul _ _ _ _).trans (mul_le_mul hPr (col_XR d X j) (rn_nonneg _ _) hsq)
  have h : X i j = (d.P * X) i j + (X * d.R) i j - (d.P * (X * d.R)) i j := by
    conv_lhs => rw [hs]
    rfl
  rw [h]
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith

lemma sn_msk_T (d : Dat n ρ) (q X : RealMatrix n n) (hX : d.T X = X) (lam : ℝ) (hq : sn q ≤ lam) :
    sn (msk q X) ≤ 3 * lam * Real.sqrt ρ * nu ρ X := by
  have hs := split3 d X hX
  have hsq := Real.sqrt_nonneg ρ
  have hN := nu_nonneg (ρ := ρ) X
  have hPr := P_row_le d.P d.hP d.hPt ρ d.hPd
  have hRr := P_row_le d.R d.hR d.hRt ρ d.hRd
  have a1 := sn_msk_mul q d.P X _ _ hsq hN hPr (nu_col X)
  have a2 := sn_msk_mul q X d.R _ _ hN hsq (nu_row (ρ := ρ) X) (by rw [d.hRt]; exact hRr)
  have a3 := sn_msk_mul q d.P (X * d.R) _ _ hsq hN hPr (col_XR d X)
  have h : msk q X = msk q (d.P * X) + msk q (X * d.R) - msk q (d.P * (X * d.R)) := by
    rw [← msk_add, ← msk_sub, ← hs]
  have b := sn_sub (msk q (d.P * X) + msk q (X * d.R)) (msk q (d.P * (X * d.R)))
  have b' := sn_add (msk q (d.P * X)) (msk q (X * d.R))
  rw [← h] at b
  have c : sn q * Real.sqrt ρ * nu ρ X ≤ lam * Real.sqrt ρ * nu ρ X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hsq) hN
  have : sn q * nu ρ X * Real.sqrt ρ = sn q * Real.sqrt ρ * nu ρ X := by ring
  linarith

lemma sn_T (d : Dat n ρ) (Z : RealMatrix n n) : sn (d.T Z) ≤ 2 * sn Z := by
  have h : d.T Z = d.P * Z + (1 - d.P) * Z * d.R := by
    rw [Dat.T, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; abel
  have hP := sn_proj_le d.P d.hP d.hPt
  have hR := sn_proj_le d.R d.hR d.hRt
  have hP' : sn (1 - d.P) ≤ 1 := FCRP.proj_norm_le d.P d.hP d.hPt
  have hZ := sn_nonneg Z
  have a1 : sn (d.P * Z) ≤ 1 * sn Z := (sn_mul _ _).trans (mul_le_mul_of_nonneg_right hP hZ)
  have a2 : sn ((1 - d.P) * Z * d.R) ≤ 1 * sn Z * 1 := by
    refine (sn_mul _ _).trans (mul_le_mul ?_ hR (sn_nonneg _) (by linarith))
    exact (sn_mul _ _).trans (mul_le_mul_of_nonneg_right hP' hZ)
  rw [h]; have := sn_add (d.P * Z) ((1 - d.P) * Z * d.R); linarith

/-- the leave-one-out equation bounds the omitted row -/
lemma row_bound (d : Dat n ρ) (q X : RealMatrix n n) (hX : d.T X = X)
    (hE : X + d.T (msk q X) = d.E) (l : Fin n) (hl : ∀ j, q l j = 0) (lam : ℝ) (hq : sn q ≤ lam) :
    rn X l ≤ Real.sqrt ρ * (1 + 3 * lam * Real.sqrt ρ * nu ρ X) := by
  have hZ : (msk q X) l = 0 := by ext j; simp [msk, hl]
  have hsq := Real.sqrt_nonneg ρ
  have h1 : X = d.E + -(d.T (msk q X)) := by rw [← hE]; abel
  have h2 : d.T (msk q X) = msk q X * d.R + d.P * (msk q X * (1 - d.R)) := by
    rw [Dat.T, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
  have h3 : rn (msk q X * d.R) l = 0 := by
    have h := rn_mul (msk q X) d.R l
    have h' : rn (msk q X) l = 0 := by
      unfold rn; rw [hZ]; unfold e; simp
    rw [h', zero_mul] at h; exact le_antisymm h (rn_nonneg _ _)
  have h4 : rn (d.P * (msk q X * (1 - d.R))) l ≤ Real.sqrt ρ * (3 * lam * Real.sqrt ρ * nu ρ X) := by
    refine (rn_mul _ _ _).trans (mul_le_mul (P_row_le d.P d.hP d.hPt ρ d.hPd l) ?_ (sn_nonneg _) hsq)
    have hR' : sn (1 - d.R) ≤ 1 := FCRP.proj_norm_le d.R d.hR d.hRt
    calc _ ≤ sn (msk q X) * sn (1 - d.R) := sn_mul _ _
      _ ≤ sn (msk q X) * 1 := mul_le_mul_of_nonneg_left hR' (sn_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact sn_msk_T d q X hX lam hq
  have h5 : rn X l ≤ rn d.E l + rn (-(d.T (msk q X))) l := by
    conv_lhs => rw [h1]
    exact rn_add _ _ _
  rw [rn_neg, h2] at h5
  have h6 := rn_add (msk q X * d.R) (d.P * (msk q X * (1 - d.R))) l
  have h7 := d.hEr l
  linarith

/-- the operator norm of the solution -/
lemma op_bound (d : Dat n ρ) (q X : RealMatrix n n) (hX : d.T X = X)
    (hE : X + d.T (msk q X) = d.E) (lam : ℝ) (hq : sn q ≤ lam) :
    sn X ≤ 1 + 6 * lam * Real.sqrt ρ * nu ρ X := by
  have h1 : X = d.E - d.T (msk q X) := by rw [← hE]; abel
  have h2 := sn_sub d.E (d.T (msk q X))
  rw [← h1] at h2
  have h3 := sn_T d (msk q X)
  have h4 := sn_msk_T d q X hX lam hq
  have h5 := d.hEs
  linarith

/-- stability -/
lemma stab (d : Dat n ρ) (q D Z : RealMatrix n n) (hD : d.T D = D)
    (hE : D + d.T (msk q D) = - d.T Z)
    (hc : (1/2) * fn D ^ 2 ≤ matrixInner D (D + msk q D)) : fn D ≤ 2 * fn (d.T Z) := by
  have h1 : matrixInner D (D + msk q D) = matrixInner D (- d.T Z) := by
    rw [← hE, mi_add_right, mi_add_right, ← T_sa, hD]
  rw [h1] at hc
  have h2 := (le_abs_self _).trans (mi_le D (- d.T Z))
  rw [fn_neg] at h2
  have h0 : 0 ≤ fn D := g4_frob_nonneg _
  have h0' : 0 ≤ fn (d.T Z) := g4_frob_nonneg _
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

/-- solvability -/
lemma solve (d : Dat n ρ) (q : RealMatrix n n) (c : ℝ) (hc0 : 0 < c)
    (hc : ∀ X, d.T X = X → c * fn X ^ 2 ≤ matrixInner X (X + msk q X)) :
    ∃ X, d.T X = X ∧ X + d.T (msk q X) = d.E := by
  let F : RealMatrix n n →ₗ[ℝ] RealMatrix n n :=
    { toFun := fun X => X + d.T (msk q (d.T X))
      map_add' := by intro X Y; simp only [T_add, msk_add]; abel
      map_smul' := by intro a X; simp only [T_smul, msk_smul, RingHom.id_apply, smul_add] }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hX' : X + d.T (msk q (d.T X)) = 0 := hX
    have h1 : X = - d.T (msk q (d.T X)) := eq_neg_of_add_eq_zero_left hX'
    have hT : d.T X = X := by
      have : d.T X = - d.T (d.T (msk q (d.T X))) := by
        conv_lhs => rw [h1, ← neg_one_smul ℝ, T_smul, neg_one_smul]
      rw [this, T_idem, ← h1]
    have h2 := hc X hT
    have h3 : matrixInner X (X + msk q X) = 0 := by
      have : matrixInner X (X + msk q X) = matrixInner X (X + d.T (msk q X)) := by
        rw [mi_add_right, mi_add_right, ← T_sa, hT]
      rw [this]; rw [hT] at hX'; rw [hX']; simp [matrixInner]
    rw [h3] at h2
    have h4 : fn X = 0 := by
      have : fn X ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    exact g4_frob_eq_zero X h4
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.1 hinj) d.E
  have hX' : X + d.T (msk q (d.T X)) = d.E := hX
  have hT : d.T X = X := by
    have h1 : X = d.E - d.T (msk q (d.T X)) := by rw [← hX']; abel
    have : d.T X = d.T d.E - d.T (d.T (msk q (d.T X))) := by conv_lhs => rw [h1, T_sub]
    rw [this, T_E, T_idem, ← h1]
  exact ⟨X, hT, by rw [hT] at hX'; exact hX'⟩

end
end LOO
end Part4

section Part5

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
/-- `q` with row `l` removed -/
def off (q : RealMatrix n n) (l : Fin n) : RealMatrix n n := fun i j => if i = l then 0 else q i j

/-- row `l` of `q` -/
def on (q : RealMatrix n n) (l : Fin n) : RealMatrix n n := fun i j => if i = l then q i j else 0

lemma off_add_on (q X : RealMatrix n n) (l : Fin n) :
    msk q X = msk (off q l) X + msk (on q l) X := by
  ext i j; by_cases h : i = l <;> simp [msk, off, on, h]

lemma sn_off (q : RealMatrix n n) (l : Fin n) : sn (off q l) ≤ sn q := by
  refine sn_le_of_bilin _ _ (sn_nonneg _) (fun x y => ?_)
  have h1 : x ⬝ᵥ (Matrix.mulVec (off q l) y)
      = (fun i => if i = l then 0 else x i) ⬝ᵥ (Matrix.mulVec q y) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i = l <;> simp [Matrix.mulVec, dotProduct, off, h]
  have h2 : e (fun i => if i = l then 0 else x i) ≤ e x := by
    refine (sq_le_sq₀ (e_nonneg _) (e_nonneg _)).1 ?_
    rw [e_sq, e_sq]
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs
    · simpa using sq_nonneg (x i)
    · exact le_rfl
  rw [h1]
  refine (bilin_le _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sn_nonneg _)) (e_nonneg _)

lemma rn_one (i : Fin n) : rn (1 : RealMatrix n n) i = 1 := by
  have h : rn (1 : RealMatrix n n) i ^ 2 = 1 := by
    rw [rn_sq]; simp [Matrix.one_apply]
  have h0 := rn_nonneg (1 : RealMatrix n n) i
  nlinarith

lemma rn_le_sn (q : RealMatrix n n) (l : Fin n) : rn q l ≤ sn q := by
  have h := rn_mul 1 q l
  rwa [Matrix.one_mul, rn_one, one_mul] at h

/-- the test matrix for the scalar tail bound -/
def tst (d : Dat n ρ) (X : RealMatrix n n) (l b : Fin n) : RealMatrix n n :=
  fun i j => if i = l then X l j * d.R j b else 0

/-- the right side of the scalar tail bound -/
def bnd (p u : ℝ) (W : RealMatrix n n) : ℝ :=
  Real.sqrt (2 * (frobeniusNormSq W / p) * u) + (2 / 3) * (entrySupNorm W / p) * u

lemma tst_frob (d : Dat n ρ) (X : RealMatrix n n) (l : Fin n) :
    ∑ b, frobeniusNormSq (tst d X l b) ≤ ρ * nu ρ X ^ 2 := by
  have h : ∀ b, frobeniusNormSq (tst d X l b) = ∑ j, X l j ^ 2 * d.R j b ^ 2 := by
    intro b
    unfold frobeniusNormSq tst
    rw [Finset.sum_eq_single l]
    · exact Finset.sum_congr rfl (fun j _ => by simp; ring)
    · intro i _ hi; simp [hi]
    · simp
  simp only [h]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ b, X l j ^ 2 * d.R j b ^ 2 = ∑ j, X l j ^ 2 * rn d.R j ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [rn_sq, Finset.mul_sum]
    _ ≤ ∑ j, X l j ^ 2 * ρ := by
        refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        rw [P_row d.R d.hR d.hRt]; exact d.hRd j
    _ = ρ * rn X l ^ 2 := by rw [← Finset.sum_mul, rn_sq, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rn_nonneg _ _) (nu_row X l) 2) d.h0

lemma tst_sup (d : Dat n ρ) (X : RealMatrix n n) (hX : d.T X = X) (l b : Fin n) :
    entrySupNorm (tst d X l b) ≤ 3 * Real.sqrt ρ * nu ρ X * ρ := by
  have hn : 0 < n := l.pos
  refine fin_entry_le _ _ hn hn (fun i j => ?_)
  have h0 : 0 ≤ 3 * Real.sqrt ρ * nu ρ X :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (nu_nonneg _)
  unfold tst
  split_ifs
  · rw [abs_mul]
    exact mul_le_mul (entry_T d X hX l j) (P_entry_le d.R d.hR d.hRt ρ d.h0 d.hRd j b)
      (abs_nonneg _) h0
  · simpa using mul_nonneg h0 d.h0

lemma bnd_sq (p u : ℝ) (hp : 0 < p) (hu : 0 ≤ u) (d : Dat n ρ) (X : RealMatrix n n)
    (hX : d.T X = X) (l : Fin n) :
    ∑ b, bnd p u (tst d X l b) ^ 2
      ≤ (4 * u * ρ / p + 8 * n * ρ ^ 3 * u ^ 2 / p ^ 2) * nu ρ X ^ 2 := by
  have h1 : ∀ b, bnd p u (tst d X l b) ^ 2 ≤
      4 * u / p * frobeniusNormSq (tst d X l b) + 8 * ρ ^ 3 * u ^ 2 / p ^ 2 * nu ρ X ^ 2 := by
    intro b
    have hF := g4_frobSq_nonneg (tst d X l b)
    have hS := g2_entry_nonneg (tst d X l b)
    have hS' := tst_sup d X hX l b
    have a0 : 0 ≤ 2 * (frobeniusNormSq (tst d X l b) / p) * u := by positivity
    have a1 := Real.sq_sqrt a0
    have a2 : (entrySupNorm (tst d X l b)) ^ 2 ≤ 9 * ρ ^ 3 * nu ρ X ^ 2 := by
      calc _ ≤ (3 * Real.sqrt ρ * nu ρ X * ρ) ^ 2 := pow_le_pow_left₀ hS hS' 2
        _ = 9 * (Real.sqrt ρ) ^ 2 * nu ρ X ^ 2 * ρ ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt d.h0]; ring
    have a3 : ((2 / 3) * (entrySupNorm (tst d X l b) / p) * u) ^ 2
        ≤ 4 * ρ ^ 3 * u ^ 2 / p ^ 2 * nu ρ X ^ 2 := by
      calc _ = (4 / 9 * u ^ 2 / p ^ 2) * (entrySupNorm (tst d X l b)) ^ 2 := by ring
        _ ≤ (4 / 9 * u ^ 2 / p ^ 2) * (9 * ρ ^ 3 * nu ρ X ^ 2) :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ = _ := by ring
    unfold bnd
    have a4 := add_sq_le (a := Real.sqrt (2 * (frobeniusNormSq (tst d X l b) / p) * u))
      (b := (2 / 3) * (entrySupNorm (tst d X l b) / p) * u)
    rw [a1] at a4
    refine a4.trans ?_
    calc _ ≤ 2 * (2 * (frobeniusNormSq (tst d X l b) / p) * u
          + 4 * ρ ^ 3 * u ^ 2 / p ^ 2 * nu ρ X ^ 2) := by linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum (fun b _ => h1 b)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (tst_frob d X l) (by positivity : 0 ≤ 4 * u / p)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ 4 * u / p * (ρ * nu ρ X ^ 2) + n * (8 * ρ ^ 3 * u ^ 2 / p ^ 2 * nu ρ X ^ 2) := by
        linarith
    _ = _ := by ring

/-- Frobenius size of the contribution of one row -/
lemma piece (d : Dat n ρ) (q X : RealMatrix n n) (hX : d.T X = X) (l : Fin n) (lam p u s : ℝ)
    (hq : sn q ≤ lam) (hp : 0 < p) (hu : 0 ≤ u) (hs0 : 0 ≤ s)
    (hs : 4 * u * ρ / p + 8 * n * ρ ^ 3 * u ^ 2 / p ^ 2 ≤ s ^ 2)
    (hF : ∀ b, |∑ j, q l j * (X l j * d.R j b)| ≤ bnd p u (tst d X l b)) :
    fn (d.T (msk (on q l) X)) ≤ (3 * lam * ρ + 2 * s) * nu ρ X := by
  have hsq := Real.sqrt_nonneg ρ
  have hN := nu_nonneg (ρ := ρ) X
  have hlam : 0 ≤ lam := (sn_nonneg q).trans hq
  set Z := msk (on q l) X with hZd
  have hZl : ∀ j, Z l j = q l j * X l j := by intro j; simp [hZd, msk, on]
  have hZ0 : ∀ i j, i ≠ l → Z i j = 0 := by intro i j h; simp [hZd, msk, on, h]
  have e1 : d.T Z = d.P * Z + Z * d.R - d.P * (Z * d.R) := by rw [Dat.T, Matrix.mul_assoc]
  have e2 : fn (d.T Z) ≤ fn (d.P * Z) + 2 * fn (Z * d.R) := by
    rw [e1]
    have a1 := fn_sub (d.P * Z + Z * d.R) (d.P * (Z * d.R))
    have a2 : fn (d.P * Z + Z * d.R) ≤ fn (d.P * Z) + fn (Z * d.R) := g4_frob_add _ _
    have a3 := fn_proj d.P (Z * d.R) d.hP d.hPt
    linarith
  have hrZ : rn Z l ≤ 3 * Real.sqrt ρ * nu ρ X * lam := by
    have hB : 0 ≤ 3 * Real.sqrt ρ * nu ρ X := by positivity
    refine (sq_le_sq₀ (rn_nonneg _ _) (mul_nonneg hB hlam)).1 ?_
    rw [rn_sq]
    calc ∑ j, Z l j ^ 2 ≤ ∑ j, (3 * Real.sqrt ρ * nu ρ X) ^ 2 * q l j ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hZl, mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (X l j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (entry_T d X hX l j) 2
      _ = (3 * Real.sqrt ρ * nu ρ X) ^ 2 * rn q l ^ 2 := by rw [← Finset.mul_sum, rn_sq]
      _ ≤ (3 * Real.sqrt ρ * nu ρ X) ^ 2 * lam ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rn_nonneg _ _) ((rn_le_sn q l).trans hq) 2)
            (sq_nonneg _)
      _ = _ := by ring
  have b1 : fn (d.P * Z) ≤ Real.sqrt ρ * (3 * Real.sqrt ρ * nu ρ X * lam) := by
    have c1 : fn (d.P * Z) ^ 2 = (rn d.P l * rn Z l) ^ 2 := by
      rw [fn_sq]
      have : ∀ i, rn (d.P * Z) i ^ 2 = d.P i l ^ 2 * rn Z l ^ 2 := by
        intro i
        rw [rn_sq, rn_sq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mul_apply, Finset.sum_eq_single l]
        · ring
        · intro k _ hk; rw [hZ0 k j hk, mul_zero]
        · simp
      simp only [this]
      rw [← Finset.sum_mul, mul_pow, rn_sq d.P l]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_lhs => rw [← d.hPt, Matrix.transpose_apply]
    have c2 : fn (d.P * Z) = rn d.P l * rn Z l :=
      (sq_eq_sq₀ (g4_frob_nonneg _) (mul_nonneg (rn_nonneg _ _) (rn_nonneg _ _))).1 c1
    rw [c2]
    exact mul_le_mul (P_row_le d.P d.hP d.hPt ρ d.hPd l) hrZ (rn_nonneg _ _) hsq
  have b2 : fn (Z * d.R) ≤ s * nu ρ X := by
    refine (sq_le_sq₀ (g4_frob_nonneg _) (mul_nonneg hs0 hN)).1 ?_
    rw [fn_sq, Finset.sum_eq_single l]
    · rw [rn_sq]
      calc ∑ b, (Z * d.R) l b ^ 2 ≤ ∑ b, bnd p u (tst d X l b) ^ 2 := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            have : (Z * d.R) l b = ∑ j, q l j * (X l j * d.R j b) := by
              rw [Matrix.mul_apply]
              exact Finset.sum_congr rfl (fun j _ => by rw [hZl]; ring)
            rw [this, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hF b) 2
        _ ≤ _ := bnd_sq p u hp hu d X hX l
        _ ≤ s ^ 2 * nu ρ X ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = _ := by ring
    · intro i _ hi
      have : (Z * d.R) i = 0 := by
        ext b; rw [Matrix.mul_apply]; simp [hZ0 i _ hi]
      unfold rn; rw [this]; simp [e]
    · simp
  have b3 : Real.sqrt ρ * (3 * Real.sqrt ρ * nu ρ X * lam) = 3 * lam * ρ * nu ρ X := by
    have := Real.mul_self_sqrt d.h0
    calc _ = 3 * lam * (Real.sqrt ρ * Real.sqrt ρ) * nu ρ X := by ring
      _ = _ := by rw [this]
  rw [b3] at b1
  linarith

/-- what is needed for one row -/
def RowOK (d : Dat n ρ) (q : RealMatrix n n) (p u : ℝ) (l : Fin n) : Prop :=
  ∃ X, d.T X = X ∧ X + d.T (msk (off q l) X) = d.E ∧
    ∀ b, |∑ j, q l j * (X l j * d.R j b)| ≤ bnd p u (tst d X l b)

lemma row_main (d : Dat n ρ) (q G : RealMatrix n n) (lam p u s : ℝ)
    (hq : sn q ≤ lam) (hp : 0 < p) (hu : 0 ≤ u) (hs0 : 0 ≤ s)
    (hs : 4 * u * ρ / p + 8 * n * ρ ^ 3 * u ^ 2 / p ^ 2 ≤ s ^ 2)
    (hsmall : 3 * lam * ρ + 2 * s ≤ 1 / 4)
    (hc : ∀ X, d.T X = X → (1/2) * fn X ^ 2 ≤ matrixInner X (X + msk q X))
    (hG : d.T G = G) (hGE : G + d.T (msk q G) = d.E) (l : Fin n) (hl : RowOK d q p u l) :
    rn G l ≤ Real.sqrt ρ + (18 * lam * ρ + 8 * s) * nu ρ G := by
  obtain ⟨X, hX, hXE, hF⟩ := hl
  have hlam : 0 ≤ lam := (sn_nonneg q).trans hq
  have h1 := piece d q X hX l lam p u s hq hp hu hs0 hs hF
  have hD : d.T (G - X) = G - X := by rw [T_sub, hG, hX]
  have hDE : (G - X) + d.T (msk q (G - X)) = - d.T (msk (on q l) X) := by
    have a : msk q (G - X) = msk q G - (msk (off q l) X + msk (on q l) X) := by
      rw [msk_sub, ← off_add_on]
    rw [a, T_sub, T_add]
    have : G + d.T (msk q G) - (X + d.T (msk (off q l) X)) = 0 := by rw [hGE, hXE, sub_self]
    calc _ = (G + d.T (msk q G) - (X + d.T (msk (off q l) X))) - d.T (msk (on q l) X) := by abel
      _ = _ := by rw [this, zero_sub]
  have h2 := stab d q (G - X) _ hD hDE (hc _ hD)
  have hNX := nu_nonneg (ρ := ρ) X
  have hNG := nu_nonneg (ρ := ρ) G
  have h3 : fn (G - X) ≤ (6 * lam * ρ + 4 * s) * nu ρ X := by linarith
  have h4 : nu ρ X ≤ 2 * nu ρ G := by
    have a := nu_add_fn d.h1 G (X - G)
    have b : fn (X - G) = fn (G - X) := g4_frob_sub_comm _ _
    rw [add_sub_cancel, b] at a
    have : (6 * lam * ρ + 4 * s) * nu ρ X ≤ (1/2) * nu ρ X :=
      mul_le_mul_of_nonneg_right (by linarith) hNX
    linarith
  have h5 := row_bound d (off q l) X hX hXE l (fun j => by simp [off]) lam ((sn_off q l).trans hq)
  have h6 : rn G l ≤ rn X l + fn (G - X) := by
    have a := rn_add X (G - X) l
    rw [add_sub_cancel] at a
    exact a.trans (add_le_add le_rfl (rn_le_fn _ _))
  have h7 : Real.sqrt ρ * (1 + 3 * lam * Real.sqrt ρ * nu ρ X)
      = Real.sqrt ρ + 3 * lam * ρ * nu ρ X := by
    have := Real.mul_self_sqrt d.h0
    calc _ = Real.sqrt ρ + 3 * lam * (Real.sqrt ρ * Real.sqrt ρ) * nu ρ X := by ring
      _ = _ := by rw [this]
  have h8 : (9 * lam * ρ + 4 * s) * nu ρ X ≤ (9 * lam * ρ + 4 * s) * (2 * nu ρ G) :=
    mul_le_mul_of_nonneg_left h4 (by have := mul_nonneg hlam d.h0; linarith)
  linarith

/-- deterministic conclusion -/
theorem main_det (d : Dat n ρ) (q G : RealMatrix n n) (lam p u s : ℝ)
    (hq : sn q ≤ lam) (hp : 0 < p) (hu : 0 ≤ u) (hs0 : 0 ≤ s)
    (hs : 4 * u * ρ / p + 8 * n * ρ ^ 3 * u ^ 2 / p ^ 2 ≤ s ^ 2)
    (hsmall : 18 * lam * ρ + 8 * s ≤ 1 / 2)
    (hc : ∀ X, d.T X = X → (1/2) * fn X ^ 2 ≤ matrixInner X (X + msk q X))
    (hG : d.T G = G) (hGE : G + d.T (msk q G) = d.E)
    (hrow : ∀ l, RowOK d q p u l) (hcol : ∀ l, RowOK d.tr q.transpose p u l) :
    sn (msk q G) ≤ 1 / 2 := by
  have hlam : 0 ≤ lam := (sn_nonneg q).trans hq
  have hlr := mul_nonneg hlam d.h0
  have hNG := nu_nonneg (ρ := ρ) G
  have hsq := Real.sqrt_nonneg ρ
  have hss := Real.mul_self_sqrt d.h0
  have hκ : (18 * lam * ρ + 8 * s) * nu ρ G ≤ (1/2) * nu ρ G :=
    mul_le_mul_of_nonneg_right hsmall hNG
  have h1 : nu ρ G ≤ Real.sqrt ρ + (1/2) * nu ρ G := by
    refine nu_le _ _ (by positivity) (fun l => ?_) (fun l => ?_) ?_
    · exact (row_main d q G lam p u s hq hp hu hs0 hs (by linarith) hc hG hGE l (hrow l)).trans
        (by linarith)
    · have hc' : ∀ X, d.tr.T X = X →
          (1/2) * fn X ^ 2 ≤ matrixInner X (X + msk q.transpose X) := by
        intro X hX
        have a : d.T X.transpose = X.transpose := by
          have := T_tr d X.transpose
          rw [Matrix.transpose_transpose, hX] at this
          rw [← Matrix.transpose_transpose (d.T X.transpose), ← this]
        have b := hc _ a
        rw [fn_tr, ← mi_tr, Matrix.transpose_add, msk_tr, Matrix.transpose_transpose] at b
        exact b
      have hG' : d.tr.T G.transpose = G.transpose := by rw [T_tr, hG]
      have hGE' : G.transpose + d.tr.T (msk q.transpose G.transpose) = d.tr.E := by
        rw [← msk_tr, T_tr, ← Matrix.transpose_add, hGE]; rfl
      have := row_main d.tr q.transpose G.transpose lam p u s (by rw [sn_tr]; exact hq) hp hu hs0
        hs (by linarith) hc' hG' hGE' l (hcol l)
      rw [nu_tr] at this
      linarith
    · have a := mul_le_mul_of_nonneg_left (op_bound d q G hG hGE lam hq) hsq
      have b : Real.sqrt ρ * (1 + 6 * lam * Real.sqrt ρ * nu ρ G)
          = Real.sqrt ρ + 6 * lam * ρ * nu ρ G := by
        calc _ = Real.sqrt ρ + 6 * lam * (Real.sqrt ρ * Real.sqrt ρ) * nu ρ G := by ring
          _ = _ := by rw [hss]
      rw [b] at a
      have c : 6 * lam * ρ * nu ρ G ≤ (1/2) * nu ρ G :=
        mul_le_mul_of_nonneg_right (by linarith) hNG
      linarith
  have h2 : nu ρ G ≤ 2 * Real.sqrt ρ := by linarith
  calc sn (msk q G) ≤ 3 * lam * Real.sqrt ρ * nu ρ G := sn_msk_T d q G hG lam hq
    _ ≤ 3 * lam * Real.sqrt ρ * (2 * Real.sqrt ρ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 * lam * (Real.sqrt ρ * Real.sqrt ρ) := by ring
    _ = 6 * lam * ρ := by rw [hss]
    _ ≤ 1 / 2 := by linarith

end
end LOO
end Part5

section Part6

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
abbrev Obs (n : ℕ) := Finset (Fin n × Fin n)

abbrev wt (p : ℝ) (Ω : Obs n) : ℝ := bernoulliObservationWeight p Ω

/-- centered Bernoulli multiplier -/
def xi (p : ℝ) (Ω : Obs n) : RealMatrix n n := fun i j => (if (i, j) ∈ Ω then p⁻¹ else 0) - 1

lemma cf_eq (p : ℝ) (hp : p ≠ 0) (Ω : Obs n) (X : RealMatrix n n) :
    centeredSamplingFluctuation Ω p X = msk (xi p Ω) X := by
  ext i j
  rw [g2_cf_apply]; unfold msk xi
  split_ifs <;> field_simp <;> ring

lemma wt_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (Ω : Obs n) : 0 ≤ wt p Ω :=
  g2_weight_nonneg p h0 h1 Ω

lemma wt_mass (p : ℝ) : ∑ Ω : Obs n, wt p Ω = 1 := by
  have h := ctamp_mass p (Finset.univ : Finset (Fin n × Fin n))
  rw [Finset.powerset_univ] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun Ω _ => ctamp_weight_eq p Ω)

lemma wt_mem (p : ℝ) (y : Fin n × Fin n) :
    ∑ Ω : Obs n, wt p Ω * (if y ∈ Ω then 1 else 0) = p := by
  have h := Finset.prod_add (fun _ : Fin n × Fin n => p)
    (fun x => if x = y then 0 else 1 - p) Finset.univ
  have h1 : ∏ x : Fin n × Fin n, (p + (if x = y then 0 else 1 - p)) = p := by
    rw [Finset.prod_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h1, Finset.powerset_univ] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl (fun Ω _ => ?_)
  by_cases hy : y ∈ Ω
  · rw [if_pos hy, mul_one]
    unfold wt bernoulliObservationWeight
    rw [Finset.prod_const]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    intro x hx
    have : x ≠ y := by rintro rfl; exact (Finset.mem_sdiff.1 hx).2 hy
    simp [this]
  · rw [if_neg hy, mul_zero]
    symm
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (i := y) (by simp [hy]) (by simp)

lemma xi_mean (p : ℝ) (hp : p ≠ 0) (i j : Fin n) : ∑ Ω : Obs n, wt p Ω * xi p Ω i j = 0 := by
  have h : ∀ Ω : Obs n, wt p Ω * xi p Ω i j
      = p⁻¹ * (wt p Ω * (if (i, j) ∈ Ω then 1 else 0)) - wt p Ω := by
    intro Ω; unfold xi; split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_mem, wt_mass, inv_mul_cancel₀ hp, sub_self]

/-- replace row `l` of `Ω` by that of `Ω'` -/
def mix (l : Fin n) (Ω Ω' : Obs n) : Obs n :=
  Finset.univ.filter (fun y => if y.1 = l then y ∈ Ω' else y ∈ Ω)

lemma mem_mix (l : Fin n) (Ω Ω' : Obs n) (y : Fin n × Fin n) :
    y ∈ mix l Ω Ω' ↔ if y.1 = l then y ∈ Ω' else y ∈ Ω := by simp [mix]

def mixE (l : Fin n) : (Obs n × Obs n) ≃ (Obs n × Obs n) where
  toFun x := (mix l x.1 x.2, mix l x.2 x.1)
  invFun x := (mix l x.1 x.2, mix l x.2 x.1)
  left_inv x := by
    ext y <;> by_cases h : y.1 = l <;> simp [mem_mix, h]
  right_inv x := by
    ext y <;> by_cases h : y.1 = l <;> simp [mem_mix, h]

lemma wt_mix (p : ℝ) (l : Fin n) (Ω Ω' : Obs n) :
    wt p (mix l Ω Ω') * wt p (mix l Ω' Ω) = wt p Ω * wt p Ω' := by
  unfold wt
  rw [ctamp_weight_eq, ctamp_weight_eq, ctamp_weight_eq, ctamp_weight_eq,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun y _ => ?_)
  by_cases h : y.1 = l
  · simp only [mem_mix, h, if_true]; rw [mul_comm]
  · simp only [mem_mix, h, if_false]

lemma resample (p : ℝ) (l : Fin n) (F : Obs n → ℝ) :
    ∑ Ω : Obs n, wt p Ω * F Ω = ∑ Ω : Obs n, wt p Ω * ∑ Ω' : Obs n, wt p Ω' * F (mix l Ω Ω') := by
  have h1 : ∑ x : Obs n × Obs n, wt p x.1 * wt p x.2 * F (mix l x.1 x.2)
      = ∑ x : Obs n × Obs n, wt p x.1 * wt p x.2 * F x.1 := by
    refine Fintype.sum_equiv (mixE l) _ _ (fun x => ?_)
    show _ = wt p (mix l x.1 x.2) * wt p (mix l x.2 x.1) * F (mix l x.1 x.2)
    rw [wt_mix]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  calc _ = ∑ Ω : Obs n, ∑ Ω' : Obs n, wt p Ω * wt p Ω' * F Ω := by
        refine Finset.sum_congr rfl (fun Ω _ => ?_)
        rw [← Finset.sum_mul, ← Finset.mul_sum, wt_mass, mul_one]
    _ = _ := h1.symm
    _ = _ := by
        refine Finset.sum_congr rfl (fun Ω _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun Ω' _ => by ring)

/-- indicator of a proposition -/
def ind (A : Prop) : ℝ := if A then 1 else 0

lemma ind_pos {A : Prop} (h : A) : ind A = 1 := if_pos h

lemma ind_neg {A : Prop} (h : ¬ A) : ind A = 0 := if_neg h

lemma ind_nonneg (A : Prop) : 0 ≤ ind A := by unfold ind; split_ifs <;> norm_num

lemma prob_eq (p : ℝ) (A : Obs n → Prop) :
    bernoulliEventProb p A = ∑ Ω : Obs n, wt p Ω * ind (A Ω) := by
  unfold bernoulliEventProb
  exact Finset.sum_congr rfl (fun Ω _ => by unfold ind; split_ifs <;> simp)

lemma off_mix (p : ℝ) (l : Fin n) (Ω Ω' : Obs n) :
    off (xi p (mix l Ω Ω')) l = off (xi p Ω) l := by
  ext i j
  by_cases h : i = l
  · simp [off, h]
  · simp [off, h, xi, mem_mix]

lemma xi_mix (p : ℝ) (l : Fin n) (Ω Ω' : Obs n) (j : Fin n) :
    xi p (mix l Ω Ω') l j = xi p Ω' l j := by
  simp [xi, mem_mix]

/-- coercivity with constant 1/2 -/
def Coer (d : Dat n ρ) (c : ℝ) (q : RealMatrix n n) : Prop :=
  ∀ X, d.T X = X → c * fn X ^ 2 ≤ matrixInner X (X + msk q X)

lemma mi_msk_nonneg (p : ℝ) (hp : 0 < p) (Ω : Obs n) (X : RealMatrix n n) :
    0 ≤ matrixInner X (X + msk (xi p Ω) X) := by
  unfold matrixInner
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  have : X i j * (X + msk (xi p Ω) X) i j = (if (i, j) ∈ Ω then p⁻¹ else 0) * X i j ^ 2 := by
    simp only [Matrix.add_apply, msk, xi]; ring
  rw [this]
  split_ifs
  · positivity
  · simp

lemma mean_quad (p : ℝ) (hp : p ≠ 0) (l : Fin n) (Ω : Obs n) (X : RealMatrix n n) :
    ∑ Ω' : Obs n, wt p Ω' * matrixInner X (X + msk (xi p (mix l Ω Ω')) X)
      = matrixInner X (X + msk (off (xi p Ω) l) X) := by
  have h : ∀ Ω' : Obs n, matrixInner X (X + msk (xi p (mix l Ω Ω')) X)
      = matrixInner X (X + msk (off (xi p Ω) l) X) + ∑ j, xi p Ω' l j * X l j ^ 2 := by
    intro Ω'
    rw [off_add_on (xi p (mix l Ω Ω')) X l, off_mix, ← add_assoc, mi_add_right X (_ + _)]
    congr 1
    unfold matrixInner
    rw [Finset.sum_eq_single l]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [msk, on, if_true, xi_mix]; ring
    · intro i _ hi; simp [msk, on, hi]
    · simp
  simp only [h, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, wt_mass, one_mul]
  have h2 : ∑ Ω' : Obs n, wt p Ω' * ∑ j, xi p Ω' l j * X l j ^ 2 = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have := xi_mean p hp l j
    calc _ = (∑ Ω' : Obs n, wt p Ω' * xi p Ω' l j) * X l j ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [this, zero_mul]
  rw [h2, add_zero]

/-- averaging transfers coercivity to the leave-one-out multiplier -/
lemma coer_off (d : Dat n ρ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (l : Fin n) (Ω : Obs n)
    (hg : ∑ Ω' : Obs n, wt p Ω' * ind (¬ Coer d (1/2) (xi p (mix l Ω Ω'))) ≤ 1/2) :
    Coer d (1/4) (off (xi p Ω) l) := by
  intro X hX
  rw [← mean_quad p hp.ne' l Ω X]
  have h1 : ∀ Ω' : Obs n, wt p Ω' * ((1/2) * fn X ^ 2)
      - (wt p Ω' * ind (¬ Coer d (1/2) (xi p (mix l Ω Ω')))) * ((1/2) * fn X ^ 2)
      ≤ wt p Ω' * matrixInner X (X + msk (xi p (mix l Ω Ω')) X) := by
    intro Ω'
    have hw := wt_nonneg p hp.le hp1 Ω'
    by_cases hC : Coer d (1/2) (xi p (mix l Ω Ω'))
    · rw [ind_neg (not_not.2 hC), mul_zero, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (hC X hX) hw
    · rw [ind_pos hC, mul_one, sub_self]
      exact mul_nonneg hw (mi_msk_nonneg p hp _ X)
  have h2 := Finset.sum_le_sum (fun Ω' (_ : Ω' ∈ Finset.univ) => h1 Ω')
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, wt_mass] at h2
  have h3 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (1/2) * fn X ^ 2)
  linarith

lemma prob_coer_off (d : Dat n ρ) (p a : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (l : Fin n)
    (ha : bernoulliEventProb p (fun Ω => ¬ Coer d (1/2) (xi p Ω)) ≤ a) :
    bernoulliEventProb p (fun Ω => ¬ Coer d (1/4) (off (xi p Ω) l)) ≤ 2 * a := by
  rw [prob_eq] at ha ⊢
  rw [resample p l] at ha
  have h : ∀ Ω : Obs n, wt p Ω * ind (¬ Coer d (1/4) (off (xi p Ω) l))
      ≤ 2 * (wt p Ω * ∑ Ω' : Obs n, wt p Ω' *
        ind (¬ Coer d (1/2) (xi p (mix l Ω Ω')))) := by
    intro Ω
    have hw := wt_nonneg p hp.le hp1 Ω
    have hg0 : 0 ≤ ∑ Ω' : Obs n, wt p Ω' *
        ind (¬ Coer d (1/2) (xi p (mix l Ω Ω'))) :=
      Finset.sum_nonneg (fun Ω' _ => mul_nonneg (wt_nonneg p hp.le hp1 Ω')
        (ind_nonneg _))
    by_cases hC : Coer d (1/4) (off (xi p Ω) l)
    · rw [ind_neg (not_not.2 hC), mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hw hg0)
    · have hg : (1:ℝ)/2 < ∑ Ω' : Obs n, wt p Ω' *
          ind (¬ Coer d (1/2) (xi p (mix l Ω Ω'))) := by
        by_contra hcon
        exact hC (coer_off d p hp hp1 l Ω (not_lt.1 hcon))
      rw [ind_pos hC, mul_one]
      nlinarith
  have h' := Finset.sum_le_sum (fun Ω (_ : Ω ∈ Finset.univ) => h Ω)
  rw [← Finset.mul_sum] at h'
  linarith

/-- the leave-one-out solution, a function of the leave-one-out multiplier -/
def Gs (d : Dat n ρ) (q : RealMatrix n n) : RealMatrix n n :=
  if h : ∃ X, d.T X = X ∧ X + d.T (msk q X) = d.E then h.choose else 0

def BernHyp (n : ℕ) : Prop := ∀ (p u : ℝ) (X : RealMatrix n n), 0 < p → p ≤ 1 → 0 ≤ u →
      0 < frobeniusNormSq X →
      bernoulliEventProb p (fun Ω =>
        Real.sqrt (2 * (frobeniusNormSq X / p) * u) + (2 / 3) * (entrySupNorm X / p) * u
          < |matrixEntrySum (centeredSamplingFluctuation Ω p X)|) ≤ 2 * Real.exp (-u)

lemma prob_bern (hB : BernHyp n) (d : Dat n ρ) (p u : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (X : RealMatrix n n) (l b : Fin n) :
    bernoulliEventProb p (fun Ω => ¬ |∑ j, xi p Ω l j * (X l j * d.R j b)| ≤ bnd p u (tst d X l b))
      ≤ 2 * Real.exp (-u) := by
  have hsum : ∀ Ω : Obs n, matrixEntrySum (centeredSamplingFluctuation Ω p (tst d X l b))
      = ∑ j, xi p Ω l j * (X l j * d.R j b) := by
    intro Ω
    rw [cf_eq p hp.ne']
    unfold matrixEntrySum
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    · exact Finset.sum_congr rfl (fun j _ => by simp [msk, tst])
    · intro i _ hi; simp [msk, tst, hi]
    · simp
  rcases (g4_frobSq_nonneg (tst d X l b)).eq_or_lt with h0 | h0
  · have hz : ∀ j, X l j * d.R j b = 0 := by
      intro j
      have h1 : tst d X l b = 0 := by
        apply g4_frob_eq_zero; unfold frobeniusNorm; rw [← h0]; simp
      have := congrFun (congrFun h1 l) j
      simpa [tst] using this
    have hb : 0 ≤ bnd p u (tst d X l b) := by
      unfold bnd
      have := g2_entry_nonneg (tst d X l b)
      positivity
    have : bernoulliEventProb p (fun Ω : Obs n =>
        ¬ |∑ j, xi p Ω l j * (X l j * d.R j b)| ≤ bnd p u (tst d X l b)) = 0 := by
      unfold bernoulliEventProb
      refine Finset.sum_eq_zero (fun Ω _ => if_neg ?_)
      simp [hz, hb]
    rw [this]; positivity
  · refine le_trans (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)) (hB p u (tst d X l b) hp hp1 hu h0)
    rw [hsum]; exact not_le.1 h

lemma prob_row (hB : BernHyp n) (d : Dat n ρ) (p u : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (l b : Fin n) :
    bernoulliEventProb p (fun Ω => ¬ |∑ j, xi p Ω l j *
        (Gs d (off (xi p Ω) l) l j * d.R j b)| ≤ bnd p u (tst d (Gs d (off (xi p Ω) l)) l b))
      ≤ 2 * Real.exp (-u) := by
  rw [prob_eq, resample p l]
  have h : ∀ Ω : Obs n, (∑ Ω' : Obs n, wt p Ω' * ind (¬ |∑ j, xi p (mix l Ω Ω') l j *
        (Gs d (off (xi p (mix l Ω Ω')) l) l j * d.R j b)|
          ≤ bnd p u (tst d (Gs d (off (xi p (mix l Ω Ω')) l)) l b)))
        ≤ 2 * Real.exp (-u) := by
    intro Ω
    have h1 := prob_bern hB d p u hp hp1 hu (Gs d (off (xi p Ω) l)) l b
    rw [prob_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl (fun Ω' _ => ?_)
    have h2 : (∑ j, xi p (mix l Ω Ω') l j * (Gs d (off (xi p (mix l Ω Ω')) l) l j * d.R j b))
        = ∑ j, xi p Ω' l j * (Gs d (off (xi p Ω) l) l j * d.R j b) :=
      Finset.sum_congr rfl (fun j _ => by rw [off_mix, xi_mix])
    rw [h2, off_mix]
  have h' := Finset.sum_le_sum (fun Ω (_ : Ω ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h Ω) (wt_nonneg p hp.le hp1 Ω))
  rw [← Finset.sum_mul, wt_mass, one_mul] at h'
  exact h'

/-- all rows are fine with high probability -/
lemma prob_rows (hB : BernHyp n) (d : Dat n ρ) (p u a : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (ha : bernoulliEventProb p (fun Ω => ¬ Coer d (1/2) (xi p Ω)) ≤ a) :
    bernoulliEventProb p (fun Ω => ¬ ∀ l, RowOK d (xi p Ω) p u l)
      ≤ n * (2 * a + n * (2 * Real.exp (-u))) := by
  have h1 : ∀ l : Fin n, bernoulliEventProb p (fun Ω => ¬ RowOK d (xi p Ω) p u l)
      ≤ 2 * a + n * (2 * Real.exp (-u)) := by
    intro l
    have h2 := g3_and p hp.le hp1 (fun Ω => Coer d (1/4) (off (xi p Ω) l))
      (fun Ω => ∀ b, |∑ j, xi p Ω l j *
        (Gs d (off (xi p Ω) l) l j * d.R j b)| ≤ bnd p u (tst d (Gs d (off (xi p Ω) l)) l b))
    have h3 : bernoulliEventProb p (fun Ω => ¬ ∀ b, |∑ j, xi p Ω l j *
        (Gs d (off (xi p Ω) l) l j * d.R j b)| ≤ bnd p u (tst d (Gs d (off (xi p Ω) l)) l b))
        ≤ n * (2 * Real.exp (-u)) := by
      have h4 := g2_union p hp.le hp1 (Finset.univ : Finset (Fin n)) (fun b Ω =>
        ¬ |∑ j, xi p Ω l j * (Gs d (off (xi p Ω) l) l j * d.R j b)|
          ≤ bnd p u (tst d (Gs d (off (xi p Ω) l)) l b))
      refine (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)).trans (h4.trans ?_)
      · obtain ⟨b, hb⟩ := not_forall.1 h
        exact ⟨b, Finset.mem_univ _, hb⟩
      · refine (Finset.sum_le_sum (fun b _ => prob_row hB d p u hp hp1 hu l b)).trans ?_
        simp
    have h5 := prob_coer_off d p a hp hp1 l ha
    refine (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)).trans (h2.trans (add_le_add h5 h3))
    intro hh
    apply h
    have hs := solve d (off (xi p Ω) l) (1/4) (by norm_num) hh.1
    have hG : Gs d (off (xi p Ω) l) = hs.choose := by unfold Gs; rw [dif_pos hs]
    exact ⟨Gs d (off (xi p Ω) l), by rw [hG]; exact hs.choose_spec.1,
      by rw [hG]; exact hs.choose_spec.2, hh.2⟩
  have h4 := g2_union p hp.le hp1 (Finset.univ : Finset (Fin n)) (fun l Ω =>
    ¬ RowOK d (xi p Ω) p u l)
  refine (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)).trans (h4.trans ?_)
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact ⟨b, Finset.mem_univ _, hb⟩
  · refine (Finset.sum_le_sum (fun l _ => h1 l)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]

/-! transposition -/
def trO (Ω : Obs n) : Obs n := (Equiv.finsetCongr (Equiv.prodComm (Fin n) (Fin n))) Ω

lemma mem_trO (Ω : Obs n) (i j : Fin n) : (i, j) ∈ trO Ω ↔ (j, i) ∈ Ω := by
  simp [trO]

lemma xi_tr (p : ℝ) (Ω : Obs n) : (xi p Ω).transpose = xi p (trO Ω) := by
  ext i j; simp only [Matrix.transpose_apply, xi, mem_trO]

lemma prob_tr (p : ℝ) (A : Obs n → Prop) :
    bernoulliEventProb p (fun Ω => A (trO Ω)) = bernoulliEventProb p A := by
  unfold bernoulliEventProb
  refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.prodComm (Fin n) (Fin n))) _ _ (fun Ω => ?_)
  have hc : (trO Ω).card = Ω.card := by simp [trO]
  have : bernoulliObservationWeight p (trO Ω) = bernoulliObservationWeight p Ω := by
    unfold bernoulliObservationWeight; rw [hc]
  show (if A (trO Ω) then _ else _) = (if A (trO Ω) then bernoulliObservationWeight p (trO Ω) else 0)
  rw [this]

lemma coer_tr (d : Dat n ρ) (c : ℝ) (q : RealMatrix n n) (h : Coer d c q) :
    Coer d.tr c q.transpose := by
  intro X hX
  have a : d.T X.transpose = X.transpose := by
    have := T_tr d X.transpose
    rw [Matrix.transpose_transpose, hX] at this
    rw [← Matrix.transpose_transpose (d.T X.transpose), ← this]
  have b := h _ a
  rw [fn_tr, ← mi_tr, Matrix.transpose_add, msk_tr, Matrix.transpose_transpose] at b
  exact b

lemma prob_cols (hB : BernHyp n) (d : Dat n ρ) (p u a : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (ha : bernoulliEventProb p (fun Ω => ¬ Coer d (1/2) (xi p Ω)) ≤ a) :
    bernoulliEventProb p (fun Ω => ¬ ∀ l, RowOK d.tr (xi p Ω).transpose p u l)
      ≤ n * (2 * a + n * (2 * Real.exp (-u))) := by
  simp only [xi_tr]
  rw [prob_tr p (fun Ω => ¬ ∀ l, RowOK d.tr (xi p Ω) p u l)]
  refine prob_rows hB d.tr p u a hp hp1 hu ?_
  rw [← prob_tr] at ha
  refine (g2_mono p hp.le hp1 _ _ (fun Ω h h' => h ?_)).trans ha
  have := coer_tr d _ _ h'
  rw [xi_tr] at this
  have e : trO (trO Ω) = Ω := by ext ⟨i, j⟩; rw [mem_trO, mem_trO]
  rwa [e] at this

/-- probability form of the certificate bound -/
theorem prob_main (hB : BernHyp n) (d : Dat n ρ) (lam p u s a b : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hu : 0 ≤ u) (hs0 : 0 ≤ s)
    (hs : 4 * u * ρ / p + 8 * n * ρ ^ 3 * u ^ 2 / p ^ 2 ≤ s ^ 2)
    (hsmall : 18 * lam * ρ + 8 * s ≤ 1 / 2)
    (ha : bernoulliEventProb p (fun Ω => ¬ Coer d (1/2) (xi p Ω)) ≤ a)
    (hb : bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ lam) ≤ b) :
    bernoulliEventProb p (fun Ω => ¬ (Coer d (1/2) (xi p Ω) ∧
      ∃ G, d.T G = G ∧ G + d.T (msk (xi p Ω) G) = d.E ∧ sn (msk (xi p Ω) G) ≤ 1/2))
      ≤ a + b + 2 * (n * (2 * a + n * (2 * Real.exp (-u)))) := by
  have h1 := prob_rows hB d p u a hp hp1 hu ha
  have h2 := prob_cols hB d p u a hp hp1 hu ha
  have h3 := g3_and p hp.le hp1 (fun Ω => ∀ l, RowOK d (xi p Ω) p u l)
    (fun Ω => ∀ l, RowOK d.tr (xi p Ω).transpose p u l)
  have h4 := g3_and p hp.le hp1 (fun Ω : Obs n => sn (xi p Ω) ≤ lam)
    (fun Ω => (∀ l, RowOK d (xi p Ω) p u l) ∧ (∀ l, RowOK d.tr (xi p Ω).transpose p u l))
  have h5 := g3_and p hp.le hp1 (fun Ω => Coer d (1/2) (xi p Ω))
    (fun Ω : Obs n => sn (xi p Ω) ≤ lam ∧ (∀ l, RowOK d (xi p Ω) p u l) ∧
      (∀ l, RowOK d.tr (xi p Ω).transpose p u l))
  refine le_trans (g2_mono p hp.le hp1 _ (fun Ω => ¬ (Coer d (1/2) (xi p Ω) ∧
      (sn (xi p Ω) ≤ lam ∧ (∀ l, RowOK d (xi p Ω) p u l) ∧
      (∀ l, RowOK d.tr (xi p Ω).transpose p u l)))) ?_) (h5.trans ?_)
  · intro Ω h hh
    apply h
    obtain ⟨hc, hl, hr, hcol⟩ := hh
    obtain ⟨G, hG, hGE⟩ := solve d (xi p Ω) (1/2) (by norm_num) hc
    exact ⟨hc, G, hG, hGE, main_det d _ G lam p u s hl hp hu hs0 hs hsmall hc hG hGE hr hcol⟩
  · linarith

end
end LOO
end Part6

section Part7

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace LOO
noncomputable section
lemma sign_apply {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (i j : Fin n) :
    signMatrix S i j = ∑ k, S.u k i * S.v k j := by
  unfold signMatrix
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.vecMulVec_apply])

lemma sign_gram {n r : ℕ} (u v : Fin r → Fin n → ℝ)
    (hv : ∀ k l, ∑ j, v k j * v l j = if k = l then 1 else 0) (i a : Fin n) :
    ∑ j, (∑ k, u k i * v k j) * (∑ k, u k a * v k j) = ∑ k, u k i * u k a := by
  calc _ = ∑ j, ∑ k, ∑ l, (u k i * u l a) * (v k j * v l j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
    _ = ∑ k, ∑ l, (u k i * u l a) * ∑ j, v k j * v l j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun l _ => by rw [Finset.mul_sum])
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [hv]; simp

/-- the abstract data attached to an SVD -/
def datOf {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hU : ∀ i, ∑ k, S.u k i * S.u k i ≤ ρ) (hV : ∀ i, ∑ k, S.v k i * S.v k i ≤ ρ) : Dat n ρ where
  P := FCRP.PU S
  R := FCRP.PV S
  E := signMatrix S
  hP := FCRP.PU_idem S
  hPt := FCRP.projM_transpose S.u
  hR := FCRP.PV_idem S
  hRt := FCRP.projM_transpose S.v
  hPE := FCRP.PU_mul_sign S
  hER := FCRP.sign_mul_PV S
  hPd := hU
  hRd := hV
  hEr := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    rw [rn_sq]
    refine le_trans (le_of_eq ?_) (hU i)
    rw [← sign_gram S.u S.v S.v_orthonormal i i]
    exact Finset.sum_congr rfl (fun j _ => by rw [sign_apply, sq])
  hEc := by
    intro i
    refine Real.le_sqrt_of_sq_le ?_
    rw [rn_sq]
    refine le_trans (le_of_eq ?_) (hV i)
    rw [← sign_gram S.v S.u S.u_orthonormal i i]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.transpose_apply, sign_apply, sq]
    simp only [mul_comm]
  hEs := by
    have h : (signMatrix S).transpose * signMatrix S = FCRP.PV S := by
      ext i a
      rw [Matrix.mul_apply]
      show _ = ∑ k, S.v k i * S.v k a
      rw [← sign_gram S.v S.u S.u_orthonormal i a]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.transpose_apply, sign_apply, sign_apply]
      simp only [mul_comm]
    have h2 := sn_sq (signMatrix S)
    rw [h] at h2
    have h3 := sn_proj_le (FCRP.PV S) (FCRP.PV_idem S) (FCRP.projM_transpose S.v)
    have h4 := sn_nonneg (signMatrix S)
    nlinarith
  h0 := h0
  h1 := h1

section conv
variable {n r : ℕ} {M : RealMatrix n n} (S : SVD M r) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hU : ∀ i, ∑ k, S.u k i * S.u k i ≤ ρ) (hV : ∀ i, ∑ k, S.v k i * S.v k i ≤ ρ)
lemma T_eq (X : RealMatrix n n) : (datOf S ρ h0 h1 hU hV).T X = tangentProjection S X :=
  (FCRP.tangent_eq S X).symm

lemma add_msk (p : ℝ) (Ω : Obs n) (X : RealMatrix n n) :
    X + msk (xi p Ω) X = p⁻¹ • samplingProjection Ω X := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, msk, xi, samplingProjection, smul_eq_mul]
  split_ifs <;> ring

lemma mi_smul_right (c : ℝ) (X Y : RealMatrix n n) :
    matrixInner X (c • Y) = c * matrixInner X Y := by
  unfold matrixInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring)

/-- the event of the theorem -/
def Good (Ω : Obs n) : Prop := SamplingOperatorInjectiveOnT Ω S ∧
              ∃ Y : RealMatrix n n, LeastSquaresDualCertificate Ω S Y ∧
                spectralNorm (normalProjection S Y) ≤ 1 / 2

lemma good_of (p : ℝ) (hp : 0 < p) (Ω : Obs n)
    (hc : Coer (datOf S ρ h0 h1 hU hV) (1/2) (xi p Ω))
    (hG : ∃ G, (datOf S ρ h0 h1 hU hV).T G = G ∧
      G + (datOf S ρ h0 h1 hU hV).T (msk (xi p Ω) G) = (datOf S ρ h0 h1 hU hV).E ∧
      sn (msk (xi p Ω) G) ≤ 1/2) : Good S Ω := by
  constructor
  · intro H hT hP
    have a := hc H (by rw [T_eq]; exact hT)
    rw [add_msk, hP, smul_zero] at a
    have b : matrixInner H 0 = 0 := by simp [matrixInner]
    rw [b] at a
    have c : fn H ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact g4_frob_eq_zero H (pow_eq_zero_iff two_ne_zero |>.1 c)
  · obtain ⟨G, hGT, hGE, hs⟩ := hG
    rw [T_eq] at hGT hGE
    have hE : (datOf S ρ h0 h1 hU hV).E = signMatrix S := rfl
    rw [hE] at hGE
    have hY : tangentProjection S (p⁻¹ • samplingProjection Ω G) = signMatrix S := by
      rw [← add_msk, FCRP.tangent_add, hGT, hGE]
    refine ⟨p⁻¹ • samplingProjection Ω G, ⟨?_, hY, ?_⟩, ?_⟩
    · intro i j h
      simp [samplingProjection, h]
    · intro Z hZ hZT
      set Y := p⁻¹ • samplingProjection Ω G with hYd
      have hcross : matrixInner Y (Z - Y) = 0 := by
        have a : matrixInner Y (Z - Y) = p⁻¹ * matrixInner G (Z - Y) := by
          unfold matrixInner
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases h : (i, j) ∈ Ω
          · simp only [hYd, Matrix.sub_apply, Matrix.smul_apply, samplingProjection, h, if_true,
              smul_eq_mul]; ring
          · have := hZ i j h
            simp [hYd, samplingProjection, h, this]
        rw [a, ← hGT, g7_hsa, FCRP.tangent_sub, hZT, hY, sub_self]
        simp [matrixInner]
      have e1 : ∀ W : RealMatrix n n, frobeniusNormSq W = matrixInner W W := by
        intro W; unfold frobeniusNormSq matrixInner
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => sq _))
      have e2 : frobeniusNormSq Z = frobeniusNormSq Y + 2 * matrixInner Y (Z - Y)
          + frobeniusNormSq (Z - Y) := by
        unfold frobeniusNormSq matrixInner
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [Matrix.sub_apply]; ring
      have := g4_frobSq_nonneg (Z - Y)
      rw [e2, hcross]; linarith
    · rw [← add_msk, FCRP.normal_add]
      have : normalProjection S G = 0 := by unfold normalProjection; rw [hGT, sub_self]
      rw [this, zero_add]
      exact (FCRP.spectral_normal_le S _).trans hs

end conv
lemma good_r0 {n : ℕ} {M : RealMatrix n n} (S : SVD M 0) (Ω : Obs n) : Good S Ω := by
  constructor
  · intro H hT _
    rw [← hT]; exact fin_tp_r0 S H
  · refine ⟨0, ⟨fun i j _ => rfl, by rw [fin_tp_r0, fin_sign_r0], fun Z _ _ => ?_⟩, ?_⟩
    · have : frobeniusNormSq (0 : RealMatrix n n) = 0 := by simp [frobeniusNormSq]
      rw [this]; exact g4_frobSq_nonneg Z
    · unfold normalProjection
      rw [fin_tp_r0, sub_zero, g6_spec_zero]; norm_num

end
end LOO
end Part7

section Part8

section
namespace BE
open Real Set
private lemma factorial_ge (k : ℕ) (hk : 2 ≤ k) : 2 * 3 ^ (k - 2) ≤ (Nat.factorial k) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · omega
      · simp [Nat.factorial]
    · have ih' := ih hn
      have hstep : (n+1) - 2 = (n - 2) + 1 := by omega
      rw [hstep, pow_succ]
      have hfact : Nat.factorial (n+1) = (n+1) * Nat.factorial n := Nat.factorial_succ n
      rw [hfact]
      have h1 : 2 * (3 ^ (n - 2) * 3) = 3 * (2 * 3 ^ (n - 2)) := by ring
      rw [h1]
      calc 3 * (2 * 3 ^ (n - 2)) ≤ 3 * (Nat.factorial n) := by
              exact Nat.mul_le_mul_left 3 ih'
        _ ≤ (n + 1) * (Nat.factorial n) := by
              apply Nat.mul_le_mul_right
              omega

private lemma term_bound (lam : ℝ) (h0 : 0 ≤ lam) (k : ℕ) (hk : 2 ≤ k) :
    lam ^ k / ((Nat.factorial k : ℝ)) ≤ (lam ^ 2 / 2) * (lam / 3) ^ (k - 2) := by
  have hfact_pos : (0:ℝ) < ((Nat.factorial k : ℝ)) := by exact_mod_cast Nat.factorial_pos k
  have hfact_ge : (2 : ℝ) * 3 ^ (k - 2) ≤ ((Nat.factorial k : ℝ)) := by
    have := factorial_ge k hk
    have : ((2 * 3 ^ (k - 2) : ℕ) : ℝ) ≤ ((Nat.factorial k) : ℝ) := by exact_mod_cast this
    push_cast at this
    convert this using 2
  have hk2 : k = 2 + (k - 2) := by omega
  have hpow : lam ^ k = lam ^ 2 * lam ^ (k - 2) := by
    conv_lhs => rw [hk2]
    rw [pow_add]
  rw [hpow]
  have hlamk2 : (0:ℝ) ≤ lam ^ (k - 2) := by positivity
  have hlam2 : (0:ℝ) ≤ lam ^ 2 := by positivity
  have hrhs : (lam ^ 2 / 2) * (lam / 3) ^ (k - 2)
      = (lam ^ 2 * lam ^ (k - 2)) / (2 * 3 ^ (k - 2)) := by
    rw [div_pow]
    field_simp
  rw [hrhs]
  rw [div_le_div_iff₀ hfact_pos (by positivity)]
  have hnn : (0:ℝ) ≤ lam ^ 2 * lam ^ (k - 2) := by positivity
  apply mul_le_mul_of_nonneg_left hfact_ge hnn

private lemma real_exp_eq_tsum (x : ℝ) : Real.exp x = ∑' n : ℕ, x ^ n / (Nat.factorial n : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  rw [NormedSpace.exp_eq_tsum_div]

private lemma real_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  have hsummable : Summable (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) := by
    have : Summable (fun n : ℕ => ‖x ^ n / (Nat.factorial n : ℝ)‖) := by
      simpa [Real.norm_eq_abs, abs_div, abs_pow] using
        (Real.summable_pow_div_factorial |x|)
    exact this.of_norm
  have h := hsummable.hasSum
  rw [real_exp_eq_tsum x]
  exact h

theorem bernstein_exp_le (lam : ℝ) (h0 : 0 ≤ lam) (h3 : lam < 3) :
    Real.exp lam - 1 - lam ≤ lam ^ 2 / (2 * (1 - lam / 3)) := by
  have hden : (0:ℝ) < 1 - lam / 3 := by linarith
  have hexp := real_exp_hasSum lam
  have htail : HasSum (fun k : ℕ => lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ))
      (Real.exp lam - ∑ i ∈ Finset.range 2, lam ^ i / (Nat.factorial i : ℝ)) := by
    have := (hasSum_nat_add_iff' 2).mpr hexp
    simpa using this
  have hsub : ∑ i ∈ Finset.range 2, lam ^ i / (Nat.factorial i : ℝ) = 1 + lam := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsub] at htail
  have htail_eq : Real.exp lam - 1 - lam = ∑' k : ℕ, lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := by
    have h := htail.tsum_eq
    rw [h]; ring
  have hgeo_lt : lam / 3 < 1 := by linarith
  have hgeo_nn : (0:ℝ) ≤ lam / 3 := by positivity
  have hgeo : HasSum (fun k : ℕ => (lam / 3) ^ k) (1 - lam / 3)⁻¹ :=
    hasSum_geometric_of_lt_one hgeo_nn hgeo_lt
  have hmaj : HasSum (fun k : ℕ => (lam ^ 2 / 2) * (lam / 3) ^ k)
      ((lam ^ 2 / 2) * (1 - lam / 3)⁻¹) := hgeo.mul_left _
  have hcompare : ∀ k : ℕ, lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
      ≤ (lam ^ 2 / 2) * (lam / 3) ^ k := by
    intro k
    have hb := term_bound lam h0 (k + 2) (by omega)
    simpa using hb
  have htail_summable : Summable (fun k : ℕ => lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) :=
    htail.summable
  have hmaj_summable : Summable (fun k : ℕ => (lam ^ 2 / 2) * (lam / 3) ^ k) := hmaj.summable
  calc Real.exp lam - 1 - lam
      = ∑' k : ℕ, lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := htail_eq
    _ ≤ ∑' k : ℕ, (lam ^ 2 / 2) * (lam / 3) ^ k :=
        Summable.tsum_le_tsum hcompare htail_summable hmaj_summable
    _ = (lam ^ 2 / 2) * (1 - lam / 3)⁻¹ := hmaj.tsum_eq
    _ = lam ^ 2 / (2 * (1 - lam / 3)) := by
        rw [div_mul_eq_div_div]
        ring_nf

end BE
end
section
namespace BT
open BE
open MatrixCompletion
open scoped Classical BigOperators
open Finset
lemma sum_prod_ite {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ℝ) :
    (∑ Ω : Finset σ, ∏ w, (if w ∈ Ω then a w else b w)) = ∏ w, (a w + b w) := by
  rw [Finset.prod_add]
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro Ω _
  rw [Finset.prod_ite]
  congr 1
  · -- ∏ over univ.filter (·∈Ω) of a = ∏ over Ω of a
    apply Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w; simp [Finset.mem_filter]
  · -- ∏ over univ.filter (·∉Ω) of b = ∏ over univ\Ω of b
    apply Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w; simp [Finset.mem_filter, Finset.mem_sdiff]

lemma mgf_fluct {n₁ n₂ : ℕ} (p s : ℝ) (X : Fin n₁ × Fin n₂ → ℝ) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        (p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card))
          * Real.exp (s * ∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p)))
      = ∏ w : Fin n₁ × Fin n₂,
          Real.exp (-(s * p * X w)) * (1 - p + p * Real.exp (s * X w)) := by
  -- rewrite each summand as ∏_w (if w∈Ω then p e^{sX} else 1-p) times the constant ∏ e^{-spX}
  have hconst : ∀ Ω : Finset (Fin n₁ × Fin n₂),
      (p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card))
          * Real.exp (s * ∑ w, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))
        = (∏ w : Fin n₁ × Fin n₂, Real.exp (-(s * p * X w)))
            * ∏ w : Fin n₁ × Fin n₂,
                (if w ∈ Ω then p * Real.exp (s * X w) else (1 - p)) := by
    intro Ω
    -- weight as product of ite
    have hc1 : (univ.filter (fun w : Fin n₁ × Fin n₂ => w ∈ Ω)).card = Ω.card := by
      rw [show univ.filter (fun w : Fin n₁ × Fin n₂ => w ∈ Ω) = Ω from by ext w; simp]
    have hc2 : (univ.filter (fun w : Fin n₁ × Fin n₂ => w ∉ Ω)).card
        = Fintype.card (Fin n₁ × Fin n₂) - Ω.card := by
      rw [show univ.filter (fun w : Fin n₁ × Fin n₂ => w ∉ Ω) = Ωᶜ from by ext w; simp,
        Finset.card_compl]
    have hweight : p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card)
        = ∏ w : Fin n₁ × Fin n₂, (if w ∈ Ω then p else (1 - p)) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hc1, hc2]
    -- exp of sum = product
    have hexp : Real.exp (s * ∑ w, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))
        = ∏ w : Fin n₁ × Fin n₂,
            (Real.exp (-(s * p * X w)) * (if w ∈ Ω then Real.exp (s * X w) else 1)) := by
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro w _
      by_cases h : w ∈ Ω
      · simp only [if_pos h]
        rw [show s * (X w * ((1:ℝ) - p)) = -(s * p * X w) + s * X w from by ring, Real.exp_add]
      · simp only [if_neg h]
        rw [show s * (X w * ((0:ℝ) - p)) = -(s * p * X w) from by ring, mul_one]
    rw [hweight, hexp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro w _
    by_cases h : w ∈ Ω <;> simp [h] <;> ring
  rw [Finset.sum_congr rfl (fun Ω _ => hconst Ω), ← Finset.mul_sum, sum_prod_ite]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  ring

lemma mgf_fluct_le {n₁ n₂ : ℕ} (p s : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Fin n₁ × Fin n₂ → ℝ) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        (p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card))
          * Real.exp (s * ∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p)))
      ≤ Real.exp (∑ w : Fin n₁ × Fin n₂, p * (Real.exp (s * X w) - 1 - s * X w)) := by
  rw [mgf_fluct, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro w _
    have h := Real.exp_pos (s * X w)
    apply mul_nonneg (Real.exp_pos _).le
    nlinarith [h, hp0, hp1]
  · intro w _
    have hE := Real.exp_pos (s * X w)
    have h1 : (1 - p + p * Real.exp (s * X w)) ≤ Real.exp (p * (Real.exp (s * X w) - 1)) := by
      have := Real.add_one_le_exp (p * (Real.exp (s * X w) - 1))
      nlinarith [this]
    calc Real.exp (-(s * p * X w)) * (1 - p + p * Real.exp (s * X w))
        ≤ Real.exp (-(s * p * X w)) * Real.exp (p * (Real.exp (s * X w) - 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (p * (Real.exp (s * X w) - 1 - s * X w)) := by
          rw [← Real.exp_add]; congr 1; ring

lemma fluct_chernoff {n₁ n₂ : ℕ} (p s t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (X : Fin n₁ × Fin n₂ → ℝ) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if t < (∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ Real.exp (-(s * t) + ∑ w : Fin n₁ × Fin n₂, p * (Real.exp (s * X w) - 1 - s * X w)) := by
  have hmarkov : (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if t < (∑ w, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ ∑ Ω : Finset (Fin n₁ × Fin n₂),
          Real.exp (-(s * t)) *
            ((p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card))
              * Real.exp (s * ∑ w, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))) := by
    apply Finset.sum_le_sum
    intro Ω _
    set Z := (∑ w, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p)) with hZ
    set W := p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) with hW
    have hWnn : 0 ≤ W := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    by_cases h : t < Z
    · rw [if_pos h]
      have h1 : (1 : ℝ) ≤ Real.exp (-(s * t)) * Real.exp (s * Z) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hs, h]
      calc W = 1 * W := (one_mul _).symm
        _ ≤ (Real.exp (-(s * t)) * Real.exp (s * Z)) * W := mul_le_mul_of_nonneg_right h1 hWnn
        _ = Real.exp (-(s * t)) * (W * Real.exp (s * Z)) := by ring
    · rw [if_neg h]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hWnn (Real.exp_pos _).le)
  refine le_trans hmarkov ?_
  rw [← Finset.mul_sum, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (mgf_fluct_le p s hp0 hp1 X) (Real.exp_pos _).le

lemma exp_sub_one_sub_le_half_sq_of_nonpos (y : ℝ) (hy : y ≤ 0) :
    Real.exp y - 1 - y ≤ y ^ 2 / 2 := by
  set f : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.exp t + 1 + t with hf
  have hderiv : ∀ x : ℝ, HasDerivAt f (x - Real.exp x + 1) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h := ((h1.fun_sub (Real.hasDerivAt_exp x)).fun_add (hasDerivAt_const x (1:ℝ))).fun_add
      (hasDerivAt_id x)
    exact h.congr_deriv (by ring)
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hanti : AntitoneOn f (Set.Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
      (fun x _ => ((hderiv x).differentiableAt).differentiableWithinAt)
    intro x _; rw [(hderiv x).deriv]; have hx := Real.add_one_le_exp x; linarith
  have h0 : f 0 = 0 := by rw [hf]; simp
  have hmono := hanti (Set.mem_Iic.mpr hy) (Set.mem_Iic.mpr le_rfl) hy
  rw [h0] at hmono; rw [hf] at hmono; simp only at hmono; linarith

lemma subgamma_per_term
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (R y : ℝ) (hR0 : 0 ≤ R) (hR3 : R < 3) (hy : |y| ≤ R) :
    Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - R / 3)) := by
  have hD : 0 < 2 * (1 - R / 3) := by linarith
  by_cases hy0 : 0 ≤ y
  · have hyR : y ≤ R := le_trans (le_abs_self y) hy
    have hy3 : y < 3 := lt_of_le_of_lt hyR hR3
    have h1 := hbern y hy0 hy3
    have hmono : y ^ 2 / (2 * (1 - y / 3)) ≤ y ^ 2 / (2 * (1 - R / 3)) := by
      rw [div_le_div_iff₀ (by linarith) hD]
      nlinarith [mul_nonneg (sq_nonneg y) (show (0:ℝ) ≤ R - y by linarith)]
    linarith
  · push_neg at hy0
    have h1 := exp_sub_one_sub_le_half_sq_of_nonpos y (le_of_lt hy0)
    have hmono : y ^ 2 / 2 ≤ y ^ 2 / (2 * (1 - R / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hD]
      nlinarith [mul_nonneg (sq_nonneg y) hR0]
    linarith

lemma subgamma_sum {ι : Type*} [Fintype ι]
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (p s R : ℝ) (c : ι → ℝ) (hp0 : 0 ≤ p) (hs0 : 0 ≤ s) (hR0 : 0 ≤ R) (hsR3 : s * R < 3)
    (hc : ∀ i, |c i| ≤ R) :
    (∑ i, p * (Real.exp (s * c i) - 1 - s * c i))
      ≤ s ^ 2 * p * (∑ i, (c i) ^ 2) / (2 * (1 - s * R / 3)) := by
  have hbound : ∀ i, p * (Real.exp (s * c i) - 1 - s * c i)
      ≤ p * ((s * c i) ^ 2 / (2 * (1 - s * R / 3))) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ hp0
    have hyabs : |s * c i| ≤ s * R := by
      rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul_of_nonneg_left (hc i) hs0
    exact subgamma_per_term hbern (s * R) (s * c i) (mul_nonneg hs0 hR0) hsR3 hyabs
  calc (∑ i, p * (Real.exp (s * c i) - 1 - s * c i))
      ≤ ∑ i, p * ((s * c i) ^ 2 / (2 * (1 - s * R / 3))) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (∑ i, p * (s * c i) ^ 2) / (2 * (1 - s * R / 3)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = s ^ 2 * p * (∑ i, (c i) ^ 2) / (2 * (1 - s * R / 3)) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)

lemma fluct_subgamma_tail {n₁ n₂ : ℕ}
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (p t R : ℝ) (X : Fin n₁ × Fin n₂ → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (hR0 : 0 ≤ R)
    (hc : ∀ w, |X w| ≤ R) (v : ℝ) (hv : v = p * ∑ w, (X w) ^ 2) (hvpos : 0 < v) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if t < (∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
  have hD : 0 < v + R * t / 3 := by positivity
  set s := t / (v + R * t / 3) with hs
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsR3 : s * R < 3 := by
    rw [hs, div_mul_eq_mul_div, div_lt_iff₀ hD]; nlinarith [hvpos, mul_nonneg hR0 ht0]
  have h1mR : 1 - s * R / 3 = v / (v + R * t / 3) := by
    rw [hs]; field_simp; ring
  have hexp_eq : -(s * t) + s ^ 2 * v / (2 * (1 - s * R / 3))
      = -(t ^ 2 / (2 * (v + R * t / 3))) := by
    rw [h1mR, hs]; field_simp; ring
  refine le_trans (fluct_chernoff p s t hp0 hp1 hs0 X) ?_
  apply Real.exp_le_exp.mpr
  have hsg := subgamma_sum hbern p s R X hp0 hs0 hR0 hsR3 hc
  have hv2 : s ^ 2 * p * (∑ w, (X w) ^ 2) = s ^ 2 * v := by rw [hv]; ring
  rw [hv2] at hsg
  linarith [hsg, hexp_eq.le, hexp_eq.ge]

lemma fluct_subgamma_two_sided {n₁ n₂ : ℕ}
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (p τ R : ℝ) (X : Fin n₁ × Fin n₂ → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hτ0 : 0 ≤ τ) (hR0 : 0 ≤ R)
    (hc : ∀ w, |X w| ≤ R) (v : ℝ) (hv : v = p * ∑ w, (X w) ^ 2) (hvpos : 0 < v) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if τ < |(∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))|
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ 2 * Real.exp (-(τ ^ 2 / (2 * (v + R * τ / 3)))) := by
  have h1 := fluct_subgamma_tail hbern p τ R X hp0 hp1 hτ0 hR0 hc v hv hvpos
  have h2 := fluct_subgamma_tail hbern p τ R (fun w => -X w) hp0 hp1 hτ0 hR0
      (fun w => by rw [abs_neg]; exact hc w) v (by rw [hv]; apply congrArg; apply Finset.sum_congr rfl; intro w _; ring) hvpos
  have hterm : (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if τ < |(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))|
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ (∑ Ω : Finset (Fin n₁ × Fin n₂),
          if τ < (∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))
          then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
        + (∑ Ω : Finset (Fin n₁ × Fin n₂),
          if τ < (∑ w, (-X w) * ((if w ∈ Ω then (1:ℝ) else 0) - p))
          then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro Ω _
    have hWnn : 0 ≤ p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    have hneg : (∑ w, (-X w) * ((if w ∈ Ω then (1:ℝ) else 0) - p))
        = -(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p)) := by
      rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun w _ => by ring)
    rw [hneg]
    by_cases h : τ < |(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))|
    · rw [if_pos h]
      rcases lt_abs.mp h with hpos | hneg2
      · have : τ < (∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p)) := hpos
        rw [if_pos this]
        have : 0 ≤ (if τ < -(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))
            then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0) := by
          split_ifs <;> [exact hWnn; exact le_rfl]
        linarith
      · have : τ < -(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p)) := hneg2
        rw [if_pos this]
        have : 0 ≤ (if τ < (∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))
            then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0) := by
          split_ifs <;> [exact hWnn; exact le_rfl]
        linarith
    · rw [if_neg h]
      have ha : 0 ≤ (if τ < (∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))
          then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0) := by
        split_ifs <;> [exact hWnn; exact le_rfl]
      have hb : 0 ≤ (if τ < -(∑ w, X w * ((if w ∈ Ω then (1:ℝ) else 0) - p))
          then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0) := by
        split_ifs <;> [exact hWnn; exact le_rfl]
      linarith
  have := add_le_add h1 h2
  linarith [hterm, this]

lemma bernstein_two_term (v R u : ℝ) (hv : 0 < v) (hR : 0 ≤ R) (hu : 0 ≤ u) :
    u ≤ (Real.sqrt (2 * v * u) + (2 / 3) * R * u) ^ 2
        / (2 * (v + R * (Real.sqrt (2 * v * u) + (2 / 3) * R * u) / 3)) := by
  set a := Real.sqrt (2 * v * u) with ha
  have ha2 : a ^ 2 = 2 * v * u := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  set τ := a + (2 / 3) * R * u with hτ
  have hden : 0 < 2 * (v + R * τ / 3) := by rw [hτ]; positivity
  rw [le_div_iff₀ hden]
  rw [hτ]
  nlinarith [ha2, mul_nonneg (mul_nonneg hR ha0) hu, sq_nonneg a, mul_nonneg hR hu, ha0, hv, hu, hR]

lemma fluct_two_term_tail {n₁ n₂ : ℕ}
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (p R u : ℝ) (X : Fin n₁ × Fin n₂ → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hR0 : 0 ≤ R)
    (hc : ∀ w, |X w| ≤ R) (v : ℝ) (hv : v = p * ∑ w, (X w) ^ 2) (hvpos : 0 < v) (hu : 0 ≤ u) :
    (∑ Ω : Finset (Fin n₁ × Fin n₂),
        if (Real.sqrt (2 * v * u) + (2 / 3) * R * u)
            < |(∑ w : Fin n₁ × Fin n₂, X w * ((if w ∈ Ω then (1 : ℝ) else 0) - p))|
        then p ^ Ω.card * (1 - p) ^ (Fintype.card (Fin n₁ × Fin n₂) - Ω.card) else 0)
      ≤ 2 * Real.exp (-u) := by
  have hτ0 : 0 ≤ Real.sqrt (2 * v * u) + (2 / 3) * R * u := by positivity
  have h2s := fluct_subgamma_two_sided hbern p (Real.sqrt (2 * v * u) + (2 / 3) * R * u) R X
      hp0 hp1 hτ0 hR0 hc v hv hvpos
  have hbtt := bernstein_two_term v R u hvpos hR0 hu
  have hmono : Real.exp (-((Real.sqrt (2 * v * u) + (2 / 3) * R * u) ^ 2
        / (2 * (v + R * (Real.sqrt (2 * v * u) + (2 / 3) * R * u) / 3))))
      ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  linarith [h2s, hmono]

private theorem two_term_native {n₁ n₂ : ℕ}
    (hbern : ∀ y : ℝ, 0 ≤ y → y < 3 → Real.exp y - 1 - y ≤ y ^ 2 / (2 * (1 - y / 3)))
    (p u : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hfro : 0 < frobeniusNormSq X) :
    bernoulliEventProb p (fun Ω =>
        Real.sqrt (2 * (frobeniusNormSq X / p) * u) + (2 / 3) * (entrySupNorm X / p) * u
          < |matrixEntrySum (centeredSamplingFluctuation Ω p X)|)
      ≤ 2 * Real.exp (-u) := by
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hentry : ∀ w : Fin n₁ × Fin n₂, |X w.1 w.2| ≤ entrySupNorm X := by
    intro w
    have hbdd : BddAbove (Set.range (fun j => |X w.1 j|)) := Set.Finite.bddAbove (Set.finite_range _)
    have hbdd2 : BddAbove (Set.range (fun i => ⨆ j, |X i j|)) := Set.Finite.bddAbove (Set.finite_range _)
    calc |X w.1 w.2| ≤ ⨆ j, |X w.1 j| := le_ciSup hbdd w.2
      _ ≤ ⨆ i, ⨆ j, |X i j| := le_ciSup hbdd2 w.1
  have hRbound : ∀ w : Fin n₁ × Fin n₂, |p⁻¹ * X w.1 w.2| ≤ entrySupNorm X / p := by
    intro w
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp0), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hentry w) (le_of_lt (inv_pos.mpr hp0))
  have h1 : (∑ w : Fin n₁ × Fin n₂, (X w.1 w.2) ^ 2) = frobeniusNormSq X := by
    unfold frobeniusNormSq; rw [Fintype.sum_prod_type]
  have hentrynn : 0 ≤ entrySupNorm X :=
    Real.iSup_nonneg (fun i => Real.iSup_nonneg (fun j => abs_nonneg _))
  have hveq : frobeniusNormSq X / p = p * ∑ w : Fin n₁ × Fin n₂, (p⁻¹ * X w.1 w.2) ^ 2 := by
    rw [← h1, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro w _; field_simp
  have hvpos : 0 < frobeniusNormSq X / p := by positivity
  have hcoef : ∀ Ω : Finset (Fin n₁ × Fin n₂),
      matrixEntrySum (centeredSamplingFluctuation Ω p X)
        = ∑ w : Fin n₁ × Fin n₂, (p⁻¹ * X w.1 w.2) * ((if w ∈ Ω then (1 : ℝ) else 0) - p) := by
    intro Ω
    unfold matrixEntrySum centeredSamplingFluctuation
    apply Finset.sum_congr rfl; intro w _
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold samplingProjection
    by_cases h : w ∈ Ω <;> simp [h] <;> ring
  unfold bernoulliEventProb bernoulliObservationWeight
  rw [show (fun Ω => Real.sqrt (2 * (frobeniusNormSq X / p) * u) + (2 / 3) * (entrySupNorm X / p) * u
            < |matrixEntrySum (centeredSamplingFluctuation Ω p X)|)
        = (fun Ω => Real.sqrt (2 * (frobeniusNormSq X / p) * u) + (2 / 3) * (entrySupNorm X / p) * u
            < |∑ w : Fin n₁ × Fin n₂, (p⁻¹ * X w.1 w.2) * ((if w ∈ Ω then (1 : ℝ) else 0) - p)|)
      from by funext Ω; rw [hcoef]]
  exact fluct_two_term_tail hbern p (entrySupNorm X / p) u (fun w => p⁻¹ * X w.1 w.2)
    hp0' hp1 (div_nonneg hentrynn hp0') hRbound (frobeniusNormSq X / p) hveq hvpos hu

theorem bern_tail {n₁ n₂ : ℕ}
    (p u : ℝ) (X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (hfro : 0 < frobeniusNormSq X) :
    bernoulliEventProb p (fun Ω =>
        Real.sqrt (2 * (frobeniusNormSq X / p) * u) + (2 / 3) * (entrySupNorm X / p) * u
          < |matrixEntrySum (centeredSamplingFluctuation Ω p X)|)
      ≤ 2 * Real.exp (-u) :=
  two_term_native (fun y h0 h3 => bernstein_exp_le y h0 h3) p u X hp0 hp1 hu hfro

end BT
end
end Part8

section Part9

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace LOO
noncomputable section
variable {n : ℕ} {ρ : ℝ}
lemma bernHyp (n : ℕ) : BernHyp n := by
  intro p u X h1 h2 h3 h4
  exact BT.bern_tail p u X h1 h2 h3 h4

lemma prob_lin (p u : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) (W : RealMatrix n n) :
    bernoulliEventProb p (fun Ω => ¬ |∑ i, ∑ j, xi p Ω i j * W i j| ≤ bnd p u W)
      ≤ 2 * Real.exp (-u) := by
  have hsum : ∀ Ω : Obs n, matrixEntrySum (centeredSamplingFluctuation Ω p W)
      = ∑ i, ∑ j, xi p Ω i j * W i j := by
    intro Ω
    rw [cf_eq p hp.ne']
    unfold matrixEntrySum
    rw [Fintype.sum_prod_type]; rfl
  have hb : 0 ≤ bnd p u W := by
    unfold bnd
    have := g2_entry_nonneg W
    positivity
  rcases (g4_frobSq_nonneg W).eq_or_lt with h0 | h0
  · have h1 : W = 0 := by
      apply g4_frob_eq_zero; unfold frobeniusNorm; rw [← h0]; simp
    have : bernoulliEventProb p (fun Ω : Obs n =>
        ¬ |∑ i, ∑ j, xi p Ω i j * W i j| ≤ bnd p u W) = 0 := by
      unfold bernoulliEventProb
      refine Finset.sum_eq_zero (fun Ω _ => if_neg ?_)
      rw [not_not]
      refine le_trans (le_of_eq ?_) hb
      rw [h1]; simp
    rw [this]; positivity
  · refine le_trans (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)) (bernHyp n p u W hp hp1 hu h0)
    rw [hsum]; exact not_le.1 h

/-- test matrix for the column Gram matrices -/
def ctst (P : RealMatrix n n) (j a b : Fin n) : RealMatrix n n :=
  fun i j' => if j' = j then P i a * P i b else 0

lemma ctst_sum (P q : RealMatrix n n) (j a b : Fin n) :
    ∑ i, ∑ j', q i j' * ctst P j a b i j' = ∑ i, q i j * (P i a * P i b) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · simp [ctst]
  · intro b _ hb; simp [ctst, hb]
  · simp

def ColOK (P q : RealMatrix n n) (η2 : ℝ) : Prop :=
  ∀ j, ∑ a, ∑ b, (∑ i, q i j * (P i a * P i b)) ^ 2 ≤ η2

lemma ctst_frob (d : Dat n ρ) (j : Fin n) :
    ∑ a, ∑ b, frobeniusNormSq (ctst d.P j a b) ≤ n * ρ ^ 2 := by
  have h1 : ∀ a b, frobeniusNormSq (ctst d.P j a b) = ∑ i, d.P i a ^ 2 * d.P i b ^ 2 := by
    intro a b
    unfold frobeniusNormSq
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp [ctst, mul_pow]
    · intro b _ hb; simp [ctst, hb]
    · simp
  have h2 : ∑ a, ∑ b, frobeniusNormSq (ctst d.P j a b) = ∑ i, (d.P i i) ^ 2 := by
    simp only [h1]
    calc _ = ∑ a, ∑ i, ∑ b, d.P i a ^ 2 * d.P i b ^ 2 :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ i, ∑ a, ∑ b, d.P i a ^ 2 * d.P i b ^ 2 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← P_row d.P d.hP d.hPt i, rn_sq, sq, Finset.sum_mul_sum]
  rw [h2]
  calc _ ≤ ∑ i : Fin n, ρ ^ 2 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h3 : 0 ≤ d.P i i := by rw [← P_row d.P d.hP d.hPt i]; positivity
        exact pow_le_pow_left₀ h3 (d.hPd i) 2
    _ = _ := by simp

lemma ctst_sup (d : Dat n ρ) (hn : 0 < n) (j a b : Fin n) :
    entrySupNorm (ctst d.P j a b) ≤ ρ ^ 2 := by
  refine fin_entry_le _ _ hn hn (fun i j' => ?_)
  unfold ctst
  split_ifs
  · rw [abs_mul, sq]
    exact mul_le_mul (P_entry_le d.P d.hP d.hPt ρ d.h0 d.hPd i a)
      (P_entry_le d.P d.hP d.hPt ρ d.h0 d.hPd i b) (abs_nonneg _) d.h0
  · rw [abs_zero]; positivity

lemma prob_col (d : Dat n ρ) (hn : 0 < n) (p u : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    bernoulliEventProb p (fun Ω => ¬ ColOK d.P (xi p Ω)
      (4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2))
      ≤ (n:ℝ) ^ 3 * (2 * Real.exp (-u)) := by
  let Bad : Fin n × Fin n × Fin n → Obs n → Prop := fun x Ω =>
    ¬ |∑ i, ∑ j, xi p Ω i j * ctst d.P x.1 x.2.1 x.2.2 i j| ≤ bnd p u (ctst d.P x.1 x.2.1 x.2.2)
  have h1 := g2_union p hp.le hp1 (Finset.univ : Finset (Fin n × Fin n × Fin n)) Bad
  have h2 : ∑ x : Fin n × Fin n × Fin n, bernoulliEventProb p (Bad x)
      ≤ (n:ℝ) ^ 3 * (2 * Real.exp (-u)) := by
    refine (Finset.sum_le_sum (fun x _ => prob_lin p u hp hp1 hu _)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  refine (g2_mono p hp.le hp1 _ _ (fun Ω h => ?_)).trans (h1.trans h2)
  by_contra hcon
  push Not at hcon
  apply h
  intro j
  have h3 : ∀ a b, (∑ i, xi p Ω i j * (d.P i a * d.P i b)) ^ 2
      ≤ 4 * u / p * frobeniusNormSq (ctst d.P j a b) + ρ ^ 4 * u ^ 2 / p ^ 2 := by
    intro a b
    have h4 := hcon (j, a, b) (Finset.mem_univ _)
    simp only [Bad, not_not] at h4
    rw [ctst_sum] at h4
    have hF := g4_frobSq_nonneg (ctst d.P j a b)
    have hS := ctst_sup d hn j a b
    have hS0 := g2_entry_nonneg (ctst d.P j a b)
    have hsq : (∑ i, xi p Ω i j * (d.P i a * d.P i b)) ^ 2 ≤ bnd p u (ctst d.P j a b) ^ 2 :=
      sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    refine hsq.trans ?_
    unfold bnd
    set F := frobeniusNormSq (ctst d.P j a b)
    set s := entrySupNorm (ctst d.P j a b)
    have e1 : Real.sqrt (2 * (F / p) * u) ^ 2 = 2 * (F / p) * u := Real.sq_sqrt (by positivity)
    have e2 : ((2 / 3) * (s / p) * u) ^ 2 ≤ 4/9 * (ρ ^ 4 * u ^ 2 / p ^ 2) := by
      have : s ^ 2 ≤ (ρ ^ 2) ^ 2 := pow_le_pow_left₀ hS0 hS 2
      calc _ = 4/9 * (s ^ 2 * u ^ 2 / p ^ 2) := by ring
        _ ≤ 4/9 * ((ρ ^ 2) ^ 2 * u ^ 2 / p ^ 2) := by gcongr
        _ = _ := by ring
    have e3 : 0 ≤ ρ ^ 4 * u ^ 2 / p ^ 2 := by positivity
    have e4 := add_sq_le (a := Real.sqrt (2 * (F / p) * u)) (b := (2 / 3) * (s / p) * u)
    rw [e1] at e4
    have e5 : 2 * (2 * (F / p) * u) = 4 * u / p * F := by ring
    linarith
  calc _ ≤ ∑ a, ∑ b, (4 * u / p * frobeniusNormSq (ctst d.P j a b) + ρ ^ 4 * u ^ 2 / p ^ 2) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => h3 a b))
    _ = 4 * u / p * ∑ a, ∑ b, frobeniusNormSq (ctst d.P j a b)
        + (n:ℝ) ^ 2 * (ρ ^ 4 * u ^ 2 / p ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 4 * u / p * (n * ρ ^ 2) + (n:ℝ) ^ 2 * (ρ ^ 4 * u ^ 2 / p ^ 2) := by
        gcongr; exact ctst_frob d j
    _ = _ := by ring

/-- quadratic form of a matrix with columns in the range of `P` -/
lemma quad_col (P q A : RealMatrix n n) (hA : P * A = A) (η : ℝ) (hη : 0 ≤ η)
    (h : ColOK P q (η ^ 2)) : |matrixInner A (msk q A)| ≤ η * fn A ^ 2 := by
  have h1 : matrixInner A (msk q A) = ∑ j, ∑ i, q i j * A i j ^ 2 := by
    unfold matrixInner msk
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  have h2 : ∀ j, |∑ i, q i j * A i j ^ 2| ≤ η * ∑ i, A i j ^ 2 := by
    intro j
    have e1 : ∀ i, A i j = ∑ a, P i a * A a j := by
      intro i; conv_lhs => rw [← hA]
      rw [Matrix.mul_apply]
    have e2 : ∑ i, q i j * A i j ^ 2
        = ∑ x : Fin n × Fin n, (∑ i, q i j * (P i x.1 * P i x.2)) * (A x.1 j * A x.2 j) := by
      calc _ = ∑ i, ∑ a, ∑ b, q i j * (P i a * P i b) * (A a j * A b j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            conv_lhs => rw [e1 i]
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun b _ => by ring)
        _ = ∑ a, ∑ i, ∑ b, q i j * (P i a * P i b) * (A a j * A b j) := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, q i j * (P i a * P i b) * (A a j * A b j) :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = _ := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
              rw [Finset.sum_mul]))
    have hN : 0 ≤ ∑ i, A i j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [e2]
    apply abs_le_of_sq_le_sq _ (mul_nonneg hη hN)
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have e3 : ∑ x : Fin n × Fin n, (A x.1 j * A x.2 j) ^ 2 = (∑ i, A i j ^ 2) ^ 2 := by
      rw [sq (∑ i, A i j ^ 2), Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    rw [e3, mul_pow, Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => h2 j)).trans ?_)
  rw [← Finset.mul_sum, fn_sq, Finset.sum_comm]
  simp only [rn_sq]; exact le_rfl

/-- mixed term -/
lemma cross (d : Dat n ρ) (q A B : RealMatrix n n) (hA : d.P * A = A) (hB : B * d.R = B)
    (lam : ℝ) (hl0 : 0 ≤ lam) (hq : sn q ≤ lam) :
    |matrixInner A (msk q B)| ≤ lam * ρ * (fn A ^ 2 + fn B ^ 2) / 2 := by
  let x : Fin n → Fin n → Fin n → ℝ := fun a b i => d.P i a * B i b
  let y : Fin n → Fin n → Fin n → ℝ := fun a b j => A a j * d.R j b
  have eA : ∀ i j, A i j = ∑ a, d.P i a * A a j := by
    intro i j; conv_lhs => rw [← hA]
    rw [Matrix.mul_apply]
  have eB : ∀ i j, B i j = ∑ b, B i b * d.R b j := by
    intro i j; conv_lhs => rw [← hB]
    rw [Matrix.mul_apply]
  have hRs : ∀ a b, d.R a b = d.R b a := by
    intro a b; conv_lhs => rw [← d.hRt]
    rfl
  have h1 : matrixInner A (msk q B) = ∑ a, ∑ b, (x a b) ⬝ᵥ (Matrix.mulVec q (y a b)) := by
    have s1 : matrixInner A (msk q B) = ∑ i, ∑ j, ∑ a, ∑ b,
        d.P i a * B i b * (q i j * (A a j * d.R j b)) := by
      unfold matrixInner msk
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [eA i j, eB i j, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by rw [hRs b j]; ring)
    rw [s1]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, d.P i a * B i b * (q i j * (A a j * d.R j b)) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ a, ∑ i, ∑ j, ∑ b, d.P i a * B i b * (q i j * (A a j * d.R j b)) := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, d.P i a * B i b * (q i j * (A a j * d.R j b)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
      _ = ∑ a, ∑ b, ∑ i, ∑ j, d.P i a * B i b * (q i j * (A a j * d.R j b)) :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          unfold dotProduct Matrix.mulVec dotProduct
          exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have h2 : ∀ a b, |(x a b) ⬝ᵥ (Matrix.mulVec q (y a b))|
      ≤ lam / 2 * (∑ i, d.P i a ^ 2 * B i b ^ 2) + lam / 2 * (∑ j, A a j ^ 2 * d.R j b ^ 2) := by
    intro a b
    have e1 : e (x a b) ^ 2 = ∑ i, d.P i a ^ 2 * B i b ^ 2 := by
      rw [e_sq]; exact Finset.sum_congr rfl (fun i _ => by simp only [x]; ring)
    have e2 : e (y a b) ^ 2 = ∑ j, A a j ^ 2 * d.R j b ^ 2 := by
      rw [e_sq]; exact Finset.sum_congr rfl (fun i _ => by simp only [y]; ring)
    rw [← e1, ← e2]
    have n1 := e_nonneg (x a b)
    have n2 := e_nonneg (y a b)
    calc _ ≤ e (x a b) * e (Matrix.mulVec q (y a b)) := dot_le _ _
      _ ≤ e (x a b) * (sn q * e (y a b)) := mul_le_mul_of_nonneg_left (sn_vec _ _) n1
      _ ≤ e (x a b) * (lam * e (y a b)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hl0 (sq_nonneg (e (x a b) - e (y a b)))]
  have p1 : ∑ a, ∑ b, ∑ i, d.P i a ^ 2 * B i b ^ 2 ≤ ρ * fn B ^ 2 := by
    calc _ = ∑ a, ∑ i, ∑ b, d.P i a ^ 2 * B i b ^ 2 :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ i, ∑ a, ∑ b, d.P i a ^ 2 * B i b ^ 2 := Finset.sum_comm
      _ = ∑ i, d.P i i * rn B i ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← P_row d.P d.hP d.hPt i, rn_sq, rn_sq, Finset.sum_mul_sum]
      _ ≤ ∑ i, ρ * rn B i ^ 2 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (d.hPd i) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, fn_sq]
  have p2 : ∑ a, ∑ b, ∑ j, A a j ^ 2 * d.R j b ^ 2 ≤ ρ * fn A ^ 2 := by
    calc _ = ∑ a, ∑ j, ∑ b, A a j ^ 2 * d.R j b ^ 2 :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ a, ∑ j, A a j ^ 2 * d.R j j := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [← P_row d.R d.hR d.hRt j, rn_sq, Finset.mul_sum]
      _ ≤ ∑ a, ∑ j, A a j ^ 2 * ρ :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (d.hRd j) (sq_nonneg _)))
      _ = _ := by
          rw [fn_sq, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [rn_sq, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun b _ => h2 a b)))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have q1 := mul_le_mul_of_nonneg_left p1 (by positivity : 0 ≤ lam / 2)
  have q2 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ lam / 2)
  linarith

lemma mi_add_left (X Y Z : RealMatrix n n) :
    matrixInner (X + Y) Z = matrixInner X Z + matrixInner Y Z := by
  rw [mi_comm, mi_add_right, mi_comm Z X, mi_comm Z Y]

/-- deterministic coercivity -/
lemma coer_det (d : Dat n ρ) (q : RealMatrix n n) (lam η : ℝ) (hl0 : 0 ≤ lam) (hη : 0 ≤ η)
    (hq : sn q ≤ lam) (h1 : ColOK d.P q (η ^ 2)) (h2 : ColOK d.R q.transpose (η ^ 2))
    (hs : η + lam * ρ ≤ 1 / 2) : Coer d (1/2) q := by
  intro X hX
  obtain ⟨A, hA⟩ : ∃ A, A = d.P * X := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = X * d.R - d.P * (X * d.R) := ⟨_, rfl⟩
  have hAB : X = A + B := by
    rw [hA, hB]; conv_lhs => rw [split3 d X hX]
    abel
  have a1 : d.P * A = A := by rw [hA, ← Matrix.mul_assoc, d.hP]
  have b1 : B * d.R = B := by
    rw [hB, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, d.hR]
  have b0 : d.P * B = 0 := by
    rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc d.P d.P, d.hP, sub_self]
  have hort : matrixInner A B = 0 := by
    rw [← a1, g7_mi_trace, Matrix.transpose_mul, d.hPt, Matrix.mul_assoc, b0, Matrix.mul_zero,
      Matrix.trace_zero]
  have hN : fn X ^ 2 = fn A ^ 2 + fn B ^ 2 := by
    rw [← mi_self, ← mi_self, ← mi_self, hAB, mi_add_left, mi_add_right, mi_add_right, hort,
      mi_comm B A, hort]; ring
  have c1 := quad_col d.P q A a1 η hη h1
  have c2 : |matrixInner B (msk q B)| ≤ η * fn B ^ 2 := by
    rw [← mi_tr, msk_tr, ← fn_tr]
    refine quad_col d.R q.transpose B.transpose ?_ η hη h2
    conv_rhs => rw [← b1]
    rw [Matrix.transpose_mul, d.hRt]
  have c3 := cross d q A B a1 b1 lam hl0 hq
  have hsym : matrixInner B (msk q A) = matrixInner A (msk q B) := by
    unfold matrixInner msk
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hexp : matrixInner X (X + msk q X) = fn X ^ 2 + (matrixInner A (msk q A)
      + 2 * matrixInner A (msk q B) + matrixInner B (msk q B)) := by
    rw [mi_add_right, mi_self]
    congr 1
    rw [hAB, msk_add, mi_add_left, mi_add_right, mi_add_right, hsym]; ring
  rw [hexp]
  have d1 := (abs_le.1 c1).1
  have d2 := (abs_le.1 c2).1
  have d3 := (abs_le.1 c3).1
  have hs' := mul_le_mul_of_nonneg_right hs (sq_nonneg (fn X))
  rw [hN] at hs' ⊢
  linarith

lemma prob_coer (d : Dat n ρ) (hn : 0 < n) (p u lam η b : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hu : 0 ≤ u) (hl0 : 0 ≤ lam) (hη : 0 ≤ η) (hs : η + lam * ρ ≤ 1 / 2)
    (hη2 : 4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2 ≤ η ^ 2)
    (hb : bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ lam) ≤ b) :
    bernoulliEventProb p (fun Ω => ¬ Coer d (1/2) (xi p Ω))
      ≤ b + 4 * (n:ℝ) ^ 3 * Real.exp (-u) := by
  have mono : ∀ P q : RealMatrix n n, ColOK P q (4 * n * ρ ^ 2 * u / p
      + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2) → ColOK P q (η ^ 2) :=
    fun P q h j => (h j).trans hη2
  have h1 := prob_col d hn p u hp hp1 hu
  have h2 := prob_col d.tr hn p u hp hp1 hu
  rw [← prob_tr] at h2
  have h3 := g3_and p hp.le hp1 (fun Ω : Obs n => ColOK d.P (xi p Ω)
      (4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2))
    (fun Ω => ColOK d.tr.P (xi p (trO Ω))
      (4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2))
  have h4 := g3_and p hp.le hp1 (fun Ω : Obs n => sn (xi p Ω) ≤ lam)
    (fun Ω : Obs n => ColOK d.P (xi p Ω)
      (4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2) ∧
     ColOK d.tr.P (xi p (trO Ω))
      (4 * n * ρ ^ 2 * u / p + (n:ℝ) ^ 2 * ρ ^ 4 * u ^ 2 / p ^ 2))
  have h5 : b + ((n:ℝ) ^ 3 * (2 * Real.exp (-u)) + (n:ℝ) ^ 3 * (2 * Real.exp (-u)))
      = b + 4 * (n:ℝ) ^ 3 * Real.exp (-u) := by ring
  rw [← h5]
  refine le_trans ?_ (h4.trans (add_le_add hb (h3.trans (add_le_add h1 h2))))
  refine g2_mono p hp.le hp1 _ _ (fun Ω h hh => h ?_)
  obtain ⟨g1, g2, g3⟩ := hh
  rw [← xi_tr] at g3
  exact coer_det d _ lam η hl0 hη g1 (mono _ _ g2) (mono _ _ g3) hs

end
end LOO
end Part9

section Part10

set_option autoImplicit false
open CandesTao.CompletionI
open scoped Classical
namespace MB
noncomputable section
variable {j k : ℕ} {α : Type*}
lemma pos_injective : Function.Injective (PathIndex.pos (j := j) (k := k)) := by
  rintro ⟨i, u, l⟩ ⟨i', u', l'⟩ h
  simp only [PathIndex.pos] at h
  have hl := l.isLt; have hl' := l'.isLt
  have hk : 0 < k + 1 := Nat.succ_pos k
  have h1 : l.val = l'.val := by
    have := congrArg (· % (k+1)) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] using this
  have h2 : i.val * 2 + u.val = i'.val * 2 + u'.val := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
  have := u.isLt; have := u'.isLt
  ext <;> simp <;> omega

/-- the cyclic condition -/
def Cyc (s t : PathIndex j k → α) : Prop :=
  ∀ i : Fin j, s (i, 1, 0) = s (finRotate j i, 0, 0) ∧ t (i, 1, 0) = t (i, 0, 0)

def fr (s : PathIndex j k → α) : Finset (PathIndex j k) :=
  Finset.univ.filter (fun x => ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x)

def nr (s t : PathIndex j k → α) : Finset (PathIndex j k) :=
  Finset.univ.filter (fun x => 0 < x.2.2.val ∧ s x.prev ≠ s x ∧ t x.prev ≠ t x)

def rc (s t : PathIndex j k → α) : Finset (PathIndex j k) :=
  (nr s t).filter (fun x => ∃ y : PathIndex j k, y.pos < x.pos ∧ (s y = s x ∨ t y = t x))

def vis (s t : PathIndex j k → α) : Finset (α × α) := Finset.univ.image (fun x => (s x, t x))

lemma mem_fr (s : PathIndex j k → α) (x : PathIndex j k) :
    x ∈ fr s ↔ ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x := by simp [fr]

/-- the canonical predecessor -/
def pr (x : PathIndex j k) : PathIndex j k :=
  if x.2.2.val = 0 then
    (if x.2.1.val = 0 then (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 1, 0)
      else (x.1, 0, 0))
  else x.prev

lemma pr_trichotomy (s t : PathIndex j k → α) (h : Cyc s t) (x : PathIndex j k)
    (hx : x ∉ rc s t)
    (hA : ¬ ((pr x).pos < x.pos ∧ s (pr x) = s x))
    (hB : ¬ ((pr x).pos < x.pos ∧ t (pr x) = t x)) :
    (∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x ∧ t y ≠ t x) ∧ (x ∉ nr s t → x.pos = 0) := by
  obtain ⟨i, u, l⟩ := x
  by_cases hl : l.val = 0
  · have hl0 : l = 0 := Fin.ext hl
    subst hl0
    by_cases hu : u.val = 0
    · have hu0 : u = 0 := Fin.ext hu
      subst hu0
      by_cases hi : i.val = 0
      · have hp0 : PathIndex.pos ((i, 0, 0) : PathIndex j k) = 0 := by simp [PathIndex.pos, hi]
        exact ⟨fun y hy => by omega, fun _ => hp0⟩
      · exfalso
        apply hA
        have hpr : pr ((i, 0, 0) : PathIndex j k)
            = (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, 1, 0) := by
          simp [pr]
        rw [hpr]
        refine ⟨?_, ?_⟩
        · simp only [PathIndex.pos]
          simp only [Fin.val_zero, Fin.val_one, add_zero]
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
          omega
        · rw [(h _).1]
          congr 2
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := i.isLt; omega⟩
          rw [finRotate_of_lt (by have := i.isLt; omega)]
          apply Fin.ext; simp; omega
    · have hu0 : u = 1 := Fin.ext (by have := u.isLt; simp; omega)
      subst hu0
      exfalso
      apply hB
      have hpr : pr ((i, 1, 0) : PathIndex j k) = (i, 0, 0) := by simp [pr]
      rw [hpr]
      refine ⟨?_, ((h i).2).symm⟩
      simp only [PathIndex.pos, Fin.val_zero, Fin.val_one, add_zero]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
      omega
  · have hpr : pr ((i, u, l) : PathIndex j k) = PathIndex.prev (i, u, l) := by
      simp [pr, hl]
    rw [hpr] at hA hB
    have hpos : (PathIndex.prev ((i, u, l) : PathIndex j k)).pos
        < PathIndex.pos ((i, u, l) : PathIndex j k) := by
      simp only [PathIndex.pos, PathIndex.prev]; omega
    have hnr : ((i, u, l) : PathIndex j k) ∈ nr s t := by
      simp only [nr, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.pos_of_ne_zero hl, fun h' => hA ⟨hpos, h'⟩, fun h' => hB ⟨hpos, h'⟩⟩
    refine ⟨fun y hy => ?_, fun h' => absurd hnr h'⟩
    by_contra hcon
    apply hx
    simp only [rc, Finset.mem_filter]
    refine ⟨hnr, y, hy, ?_⟩
    by_contra h2
    push Not at h2
    exact hcon h2

/-- the exponent bound -/
lemma exponent (s t : PathIndex j k → α) (h : Cyc s t) :
    (fr s).card + (fr t).card + (rc s t).card ≤ (nr s t).card + (vis s t).card + 1 := by
  have hQ'Q : rc s t ⊆ nr s t := Finset.filter_subset _ _
  have hΩ : (fr s ∪ fr t).card ≤ (vis s t).card := by
    apply Finset.card_le_card_of_injOn (fun x => (s x, t x))
    · intro x _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, mem_fr] at hx hy
      rcases Nat.lt_trichotomy x.pos y.pos with h | h | h
      · rcases hy with hy | hy
        · exact absurd hxy.1 (hy x h)
        · exact absurd hxy.2 (hy x h)
      · exact pos_injective h
      · rcases hx with hx | hx
        · exact absurd hxy.1.symm (hx y h)
        · exact absurd hxy.2.symm (hx y h)
  have horig : ∀ x ∈ (fr s ∩ fr t) \ (nr s t \ rc s t), x.pos = 0 := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_inter, mem_fr] at hx
    obtain ⟨⟨hs, ht⟩, hnot⟩ := hx
    have hrc : x ∉ rc s t := by
      intro hh
      simp only [rc, Finset.mem_filter] at hh
      obtain ⟨-, y, hy, h1 | h1⟩ := hh
      · exact hs y hy h1
      · exact ht y hy h1
    exact (pr_trichotomy s t h x hrc (fun h' => hs _ h'.1 h'.2) (fun h' => ht _ h'.1 h'.2)).2
      (fun h' => hnot ⟨h', hrc⟩)
  have h1 : ((fr s ∩ fr t) \ (nr s t \ rc s t)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact pos_injective ((horig a ha).trans (horig b hb).symm)
  have h2 := Finset.card_le_card_sdiff_add_card (s := fr s ∩ fr t) (t := nr s t \ rc s t)
  have h3 := Finset.card_sdiff_add_card_eq_card hQ'Q
  have h4 := Finset.card_union_add_card_inter (fr s) (fr t)
  omega

/-! patterns -/
lemma exists_rep (s : PathIndex j k → α) (x : PathIndex j k) :
    ∃ y, s y = s x ∧ ∀ z, s z = s x → y.pos ≤ z.pos := by
  obtain ⟨y, hy, h⟩ := Finset.exists_min_image (Finset.univ.filter (fun y => s y = s x))
    PathIndex.pos ⟨x, by simp⟩
  refine ⟨y, by simpa using hy, fun z hz => h z (by simpa using hz)⟩

def rep (s : PathIndex j k → α) (x : PathIndex j k) : PathIndex j k := (exists_rep s x).choose

lemma rep_eq (s : PathIndex j k → α) (x : PathIndex j k) : s (rep s x) = s x :=
  (exists_rep s x).choose_spec.1

lemma rep_min (s : PathIndex j k → α) (x z : PathIndex j k) (h : s z = s x) :
    (rep s x).pos ≤ z.pos := (exists_rep s x).choose_spec.2 z h

lemma rep_iff (s : PathIndex j k → α) (x y : PathIndex j k) : rep s x = rep s y ↔ s x = s y := by
  constructor
  · intro h; rw [← rep_eq s x, h, rep_eq s y]
  · intro h
    apply pos_injective
    apply le_antisymm
    · exact rep_min s x _ ((rep_eq s y).trans h.symm)
    · exact rep_min s y _ ((rep_eq s x).trans h)

lemma rep_mem_fr (s : PathIndex j k → α) (x : PathIndex j k) : rep s x ∈ fr s := by
  rw [mem_fr]
  intro y hy h
  exact absurd (rep_min s x y (h.trans (rep_eq s x))) (not_le.2 hy)

lemma rep_fr (s : PathIndex j k → α) (x : PathIndex j k) (h : x ∈ fr s) : rep s x = x := by
  rw [mem_fr] at h
  by_contra hne
  have h1 := rep_min s x x rfl
  rcases h1.lt_or_eq with h2 | h2
  · exact h _ h2 (rep_eq s x)
  · exact hne (pos_injective h2)

lemma fr_rep (s : PathIndex j k → α) : fr (rep s) = fr s := by
  ext x; simp only [mem_fr, ne_eq, rep_iff]

lemma nr_rep (s t : PathIndex j k → α) : nr (rep s) (rep t) = nr s t := by
  ext x; simp only [nr, Finset.mem_filter, ne_eq, rep_iff]

lemma rc_rep (s t : PathIndex j k → α) : rc (rep s) (rep t) = rc s t := by
  ext x; simp only [rc, nr_rep, Finset.mem_filter, rep_iff]

lemma cyc_rep (s t : PathIndex j k → α) (h : Cyc s t) : Cyc (rep s) (rep t) := by
  intro i; simp only [rep_iff]; exact h i

lemma card_vis_rep (s t : PathIndex j k → α) : (vis (rep s) (rep t)).card = (vis s t).card := by
  have : vis s t = (vis (rep s) (rep t)).image (fun p => (s p.1, t p.2)) := by
    ext p
    simp only [vis, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, by simp only [rep_eq]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by simp only [rep_eq]⟩
  rw [this, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [vis, Finset.coe_image, Set.mem_image, Finset.coe_univ, Set.mem_univ, true_and] at ha hb
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  simp only [rep_eq, Prod.mk.injEq] at hab
  simp only [Prod.mk.injEq, rep_iff]
  exact hab

/-- number of maps with a given pattern -/
lemma card_fiber [Fintype α] (σ : PathIndex j k → PathIndex j k) :
    (Finset.univ.filter (fun s : PathIndex j k → α => rep s = σ)).card
      ≤ Fintype.card α ^ (fr σ).card := by
  have h : Fintype.card (fr σ → α) = Fintype.card α ^ (fr σ).card := by simp
  rw [← h, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun s => fun x : fr σ => s x)
  · intro _ _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro s hs s' hs' hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hs hs'
    funext x
    have h1 : σ x ∈ fr σ := by
      have := rep_mem_fr s x
      rw [hs, ← fr_rep s, hs] at this; exact this
    have h2 := congrFun hh ⟨σ x, h1⟩
    simp only at h2
    calc s x = s (rep s x) := (rep_eq s x).symm
      _ = s' (rep s' x) := by rw [hs, hs']; exact h2
      _ = s' x := rep_eq s' x

def Pat (j k : ℕ) (st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k)) : Prop :=
  Cyc st.1 st.2 ∧ (∀ x ∈ fr st.1, st.1 x = x) ∧ (∀ x ∈ fr st.2, st.2 x = x)

lemma pat_rep (s t : PathIndex j k → α) (h : Cyc s t) : Pat j k (rep s, rep t) :=
  ⟨cyc_rep s t h, fun x hx => rep_fr s x (by rw [← fr_rep]; exact hx),
    fun x hx => rep_fr t x (by rw [← fr_rep]; exact hx)⟩

def enumT (q : ℕ) (T : Finset (PathIndex j k)) (hT : T.card = q) : Fin q ≃ T :=
  (T.equivFinOfCardEq hT).symm

abbrev Code (j k q : ℕ) :=
  Finset (PathIndex j k) × (PathIndex j k → Bool × Bool) × (PathIndex j k → PathIndex j k) ×
    (Fin q → PathIndex j k)

lemma count_le (j k q : ℕ) :
    Nat.card {st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k) //
      Pat j k st ∧ (rc st.1 st.2).card = q} ≤ Nat.card (Code j k q) := by
  let F : {st : (PathIndex j k → PathIndex j k) × (PathIndex j k → PathIndex j k) //
      Pat j k st ∧ (rc st.1 st.2).card = q} → Code j k q := fun st =>
    (rc st.1.1 st.1.2,
     fun x => (decide ((pr x).pos < x.pos ∧ st.1.1 (pr x) = st.1.1 x),
               decide ((pr x).pos < x.pos ∧ st.1.2 (pr x) = st.1.2 x)),
     fun x => if ((pr x).pos < x.pos ∧ st.1.1 (pr x) = st.1.1 x) then st.1.2 x
        else st.1.1 x,
     fun a => st.1.2 (enumT q _ st.2.2 a))
  apply Nat.card_le_card_of_injective F
  rintro ⟨⟨s, t⟩, ⟨⟨hadm, hs1, ht1⟩, hq⟩⟩ ⟨⟨s', t'⟩, ⟨⟨hadm', hs1', ht1'⟩, hq'⟩⟩ hF
  have hT := congrArg (fun c => c.1) hF
  have hAB := congrArg (fun c => c.2.1) hF
  have ha := congrArg (fun c => c.2.2.1) hF
  have hb := congrArg (fun c => c.2.2.2) hF
  clear hF
  simp only [F] at hT hAB ha hb
  simp only at hs1 ht1 hs1' ht1' hadm hadm'
  have hA : ∀ x, ((pr x).pos < x.pos ∧ s (pr x) = s x) ↔
      ((pr x).pos < x.pos ∧ s' (pr x) = s' x) := by
    intro x; have := congrArg Prod.fst (congrFun hAB x); exact decide_eq_decide.1 this
  have hB : ∀ x, ((pr x).pos < x.pos ∧ t (pr x) = t x) ↔
      ((pr x).pos < x.pos ∧ t' (pr x) = t' x) := by
    intro x; have := congrArg Prod.snd (congrFun hAB x); exact decide_eq_decide.1 this
  have hbT : ∀ x ∈ rc s t, t x = t' x := by
    intro x hx
    have key : ∀ (T T' : Finset (PathIndex j k)) (h : T.card = q) (h' : T'.card = q),
        T = T' → ∀ a, ((enumT q T h a : T) : PathIndex j k) = enumT q T' h' a := by
      intro T T' h h' e; subst e; intro a; rfl
    have h1 := congrFun hb ((enumT q _ hq).symm ⟨x, hx⟩)
    simp only at h1
    rw [← key _ _ hq hq' hT] at h1
    simpa using h1
  have main : ∀ n, ∀ x : PathIndex j k, x.pos = n → s x = s' x ∧ t x = t' x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx
    have ih' : ∀ y : PathIndex j k, y.pos < x.pos → s y = s' y ∧ t y = t' y :=
      fun y hy => ih y.pos (hx ▸ hy) y rfl
    have hax := congrFun ha x
    by_cases h1 : ((pr x).pos < x.pos ∧ s (pr x) = s x)
    · have h1' := (hA x).1 h1
      rw [if_pos h1, if_pos h1'] at hax
      refine ⟨?_, hax⟩
      rw [← h1.2, ← h1'.2, (ih' _ h1.1).1]
    · have h1' := fun h => h1 ((hA x).2 h)
      rw [if_neg h1, if_neg h1'] at hax
      by_cases h2 : ((pr x).pos < x.pos ∧ t (pr x) = t x)
      · have h2' := (hB x).1 h2
        refine ⟨hax, ?_⟩
        rw [← h2.2, ← h2'.2, (ih' _ h2.1).2]
      · have h2' := fun h => h2 ((hB x).2 h)
        refine ⟨hax, ?_⟩
        by_cases hxT : x ∈ rc s t
        · exact hbT x hxT
        · have hn := (pr_trichotomy _ _ hadm x hxT h1 h2).1
          have hn' := (pr_trichotomy _ _ hadm' x (hT ▸ hxT) h1' h2').1
          rw [ht1 x ((mem_fr _ _).2 (fun y hy => (hn y hy).2)),
            ht1' x ((mem_fr _ _).2 (fun y hy => (hn' y hy).2))]
  apply Subtype.ext
  apply Prod.ext
  · funext x; exact (main _ x rfl).1
  · funext x; exact (main _ x rfl).2

lemma card_path : Fintype.card (PathIndex j k) = 2 * (j * (k+1)) := by
  simp [PathIndex]; ring

lemma card_code (j k q : ℕ) :
    Nat.card (Code j k q) = 8 ^ (2 * (j * (k+1))) * (2 * (j * (k+1))) ^ (2 * (j * (k+1)) + q) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  have hP : Fintype.card (Fin j) = j := by simp
  have : j * (2 * (k+1)) = 2 * (j * (k+1)) := by ring
  rw [this, pow_add, show (8:ℕ) = 2 * (2 * 2) by norm_num, mul_pow 2 (2*2)]
  ring

/-- weighted count of the patterns -/
lemma pat_sum (j k n : ℕ) (hn : 2 * (2 * (j * (k+1))) ≤ n) (hn0 : 0 < n) :
    ∑ st ∈ Finset.univ.filter (Pat j k), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card
      ≤ 2 * (8 * (2 * ((j:ℝ) * (k+1)))) ^ (2 * (j * (k+1))) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (j * (k+1)) := ⟨_, rfl⟩
  have hNR : 2 * ((j:ℝ) * (k+1)) = N := by rw [hN]; push_cast; ring
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  rw [hNR, ← hN]
  rw [← hN] at hn
  have hrange : ∀ st ∈ Finset.univ.filter (Pat j k), (rc st.1 st.2).card ∈ Finset.range (N+1) := by
    intro st _
    rw [Finset.mem_range, Nat.lt_succ_iff, hN, ← card_path (j := j) (k := k)]
    exact Finset.card_le_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hrange]
  have h1 : ∀ q ∈ Finset.range (N+1), (∑ st ∈ (Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card)
      ≤ (8 * (N:ℝ)) ^ N * (1/2) ^ q := by
    intro q _
    have h2 : (∑ st ∈ (Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q), ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card)
      = (((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card : ℝ) * ((n:ℝ)⁻¹) ^ q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun st hst => ?_)
      rw [(Finset.mem_filter.1 hst).2]
    have h3 : ((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card ≤ 8 ^ N * N ^ (N + q) := by
      rw [hN, ← card_code, Finset.filter_filter]
      refine le_trans (le_of_eq ?_) (count_le j k q)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h2]
    have h4 : (((Finset.univ.filter (Pat j k)).filter
      (fun st => (rc st.1 st.2).card = q)).card : ℝ) ≤ 8 ^ N * (N:ℝ) ^ (N + q) := by
      exact_mod_cast h3
    calc _ ≤ 8 ^ N * (N:ℝ) ^ (N + q) * ((n:ℝ)⁻¹) ^ q :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (8 * (N:ℝ)) ^ N * ((N:ℝ) * (n:ℝ)⁻¹) ^ q := by rw [pow_add, mul_pow, mul_pow]; ring
      _ ≤ _ := by
        have h5 : (N:ℝ) * (n:ℝ)⁻¹ ≤ 1/2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hnR]
          have : (2:ℝ) * N ≤ n := by exact_mod_cast hn
          linarith
        gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h6 : ∑ q ∈ Finset.range (N+1), ((1:ℝ)/2) ^ q ≤ 2 := by
    have := geom_sum_eq (by norm_num : ((1:ℝ)/2) ≠ 1) (N+1)
    rw [this]
    have : (0:ℝ) < (1/2)^(N+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  calc _ ≤ (8 * (N:ℝ)) ^ N * 2 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- transfer of a sum over maps to a sum over patterns -/
lemma sum_maps [Fintype α] (f : Finset (PathIndex j k) → Finset (PathIndex j k) → ℕ → ℝ)
    (hf : ∀ a b c, 0 ≤ f a b c) :
    ∑ st ∈ (Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2), f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card
      ≤ ∑ st ∈ Finset.univ.filter (Pat j k), (Fintype.card α : ℝ) ^
          ((fr st.1).card + (fr st.2).card) * f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card := by
  have hmap : ∀ st ∈ (Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2), (rep st.1, rep st.2) ∈ Finset.univ.filter (Pat j k) := by
    intro st hst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst ⊢
    exact pat_rep _ _ hst
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum (fun στ _ => ?_)
  obtain ⟨σ, τ⟩ := στ
  have h1 : ∀ st ∈ ((Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2)).filter (fun st => (rep st.1, rep st.2) = (σ, τ)),
      f (nr st.1 st.2) (rc st.1 st.2) (vis st.1 st.2).card = f (nr σ τ) (rc σ τ) (vis σ τ).card := by
    intro st hst
    have h := (Finset.mem_filter.1 hst).2
    simp only [Prod.mk.injEq] at h
    rw [← h.1, ← h.2, nr_rep, rc_rep, card_vis_rep]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf _ _ _)
  have h2 : (((Finset.univ : Finset ((PathIndex j k → α) × (PathIndex j k → α))).filter
        (fun st => Cyc st.1 st.2)).filter (fun st => (rep st.1, rep st.2) = (σ, τ))).card
      ≤ ((Finset.univ.filter (fun s : PathIndex j k → α => rep s = σ)) ×ˢ
        (Finset.univ.filter (fun s : PathIndex j k → α => rep s = τ))).card := by
    apply Finset.card_le_card
    intro st hst
    have h := (Finset.mem_filter.1 hst).2
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2]
  rw [Finset.card_product] at h2
  have h3 := h2.trans (Nat.mul_le_mul (card_fiber (α := α) σ) (card_fiber (α := α) τ))
  rw [← pow_add] at h3
  exact_mod_cast h3

end
end MB
end Part10

section Part11

set_option autoImplicit false
open MatrixCompletion CandesTao.CompletionI
open scoped Classical BigOperators
namespace MB
noncomputable section
/-! ## path expansion of an iteration -/
section It
variable {W : Type*} [Fintype W]
def It (ξ : W → ℝ) (c : W → W → ℝ) (E : W → ℝ) : ℕ → W → ℝ
  | 0 => fun w => ξ w * E w
  | (k+1) => fun w => ξ w * ∑ w', c w w' * It ξ c E k w'

/-- weight of a path -/
def cw (c : W → W → ℝ) (E : W → ℝ) (k : ℕ) (f : Fin (k+1) → W) : ℝ :=
  (∏ l : Fin k, c (f l.castSucc) (f l.succ)) * E (f (Fin.last k))

lemma sum_cons (k : ℕ) (F : (Fin (k+1+1) → W) → ℝ) :
    ∑ f, F f = ∑ w, ∑ g : Fin (k+1) → W, F (Fin.cons w g) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1+1) => W)) _ _ (fun x => rfl)

lemma It_expand (ξ : W → ℝ) (c : W → W → ℝ) (E : W → ℝ) (k : ℕ) (w : W) :
    It ξ c E k w = ∑ f : Fin (k+1) → W,
      if f 0 = w then (∏ l, ξ (f l)) * cw c E k f else 0 := by
  induction k generalizing w with
  | zero =>
    rw [Finset.sum_eq_single (fun _ => w)]
    · simp [It, cw]
    · intro f _ hf
      rw [if_neg]
      intro h; apply hf; funext i; rw [(Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega) : i = 0), h]
    · simp
  | succ k ih =>
    rw [sum_cons, Finset.sum_eq_single w]
    · simp only [It, ih, Fin.cons_zero, if_true]
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_eq_single (g 0)]
      · rw [if_pos rfl, Fin.prod_univ_succ (n := k+1)]
        have h1 : ∀ i : Fin k, (Fin.cons w g : Fin (k+1+1) → W) i.succ.castSucc = g i.castSucc := by
          intro i; rw [← Fin.succ_castSucc, Fin.cons_succ]
        have h2 : (Fin.cons w g : Fin (k+1+1) → W) (Fin.last (k+1)) = g (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have h3 : ∏ l : Fin (k+1), c ((Fin.cons w g : Fin (k+1+1) → W) l.castSucc)
            ((Fin.cons w g : Fin (k+1+1) → W) l.succ)
            = c w (g 0) * ∏ l : Fin k, c (g l.castSucc) (g l.succ) := by
          rw [Fin.prod_univ_succ (n := k)]
          simp only [h1, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
        unfold cw
        rw [h3, h2]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [Fin.cons_zero, if_neg hb]
    · simp

end It
/-! ## trace expansion -/
section Tr
variable {n : ℕ}
lemma pow_path (G : RealMatrix n n) (m : ℕ) (x y : Fin n) :
    (G ^ m) x y = ∑ f : Fin (m+1) → Fin n,
      if f 0 = x ∧ f (Fin.last m) = y then ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (fun _ => x)]
    · by_cases h : x = y <;> simp [h, Matrix.one_apply]
    · intro f _ hf
      rw [if_neg]
      rintro ⟨h, -⟩; apply hf; funext i; rw [(Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega) : i = 0), h]
    · simp
  | succ m ih =>
    rw [sum_cons, Finset.sum_eq_single x]
    · rw [pow_succ', Matrix.mul_apply]
      simp only [ih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.sum_eq_single (g 0)]
      · have h2 : (Fin.cons x g : Fin (m+1+1) → Fin n) (Fin.last (m+1)) = g (Fin.last m) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        have h1 : ∀ i : Fin m, (Fin.cons x g : Fin (m+1+1) → Fin n) i.succ.castSucc
            = g i.castSucc := by
          intro i; rw [← Fin.succ_castSucc, Fin.cons_succ]
        rw [Fin.prod_univ_succ (n := m)]
        simp only [h1, h2, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, true_and]
        split_ifs <;> simp
      · intro b _ hb
        rw [if_neg (fun h => hb h.1.symm), mul_zero]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun g _ => ?_)
      rw [Fin.cons_zero, if_neg (fun h => hb h.1)]
    · simp

lemma trace_pow (G : RealMatrix n n) (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (G ^ j) = ∑ f : Fin j → Fin n, ∏ i, G (f i) (f (finRotate j i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h1 : Matrix.trace (G ^ (m+1)) = ∑ x, ∑ y, (G ^ m) x y * G y x := by
    rw [pow_succ]; unfold Matrix.trace
    exact Finset.sum_congr rfl (fun x _ => by rw [Matrix.diag_apply, Matrix.mul_apply])
  rw [h1]
  simp only [pow_path, Finset.sum_mul]
  calc _ = ∑ x, ∑ f : Fin (m+1) → Fin n, ∑ y, (if f 0 = x ∧ f (Fin.last m) = y then
          ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0) * G y x :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ f : Fin (m+1) → Fin n, ∑ x, ∑ y, (if f 0 = x ∧ f (Fin.last m) = y then
          ∏ i : Fin m, G (f i.castSucc) (f i.succ) else 0) * G y x := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [Finset.sum_eq_single (f 0), Finset.sum_eq_single (f (Fin.last m))]
      · rw [if_pos ⟨rfl, rfl⟩, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          congr 2
          rw [finRotate_of_lt (by simp)]
          rfl
        · rw [finRotate_last]
      · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), zero_mul]
      · simp
      · intro b _ hb
        exact Finset.sum_eq_zero (fun y _ => by rw [if_neg (fun h => hb h.1.symm), zero_mul])
      · simp

/-- endpoints of the legs -/
def ep {j : ℕ} (a b : Fin j → Fin n) (p : Fin j × Fin 2) : Fin n × Fin n :=
  (a p.1, if p.2 = 0 then b p.1 else b (finRotate j p.1))

lemma trace_gram (A : RealMatrix n n) (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace ((A.transpose * A) ^ j) = ∑ b : Fin j → Fin n, ∑ a : Fin j → Fin n,
      ∏ p : Fin j × Fin 2, A (ep a b p).1 (ep a b p).2 := by
  rw [trace_pow _ _ hj]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_two]
  simp [ep]

end Tr
/-! ## expectation of products -/
section Ex
variable {n : ℕ}
open LOO
lemma prod_exp (p : ℝ) (g : Fin n × Fin n → Bool → ℝ) :
    ∑ Ω : Obs n, wt p Ω * ∏ w, g w (decide (w ∈ Ω)) = ∏ w, (p * g w true + (1 - p) * g w false) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun Ω _ => ?_)
  unfold wt
  rw [ctamp_weight_eq, ← Finset.prod_mul_distrib,
    ← Finset.prod_sdiff (Finset.subset_univ Ω), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun w hw => ?_)
    simp [hw]
  · refine Finset.prod_congr rfl (fun w hw => ?_)
    have : w ∉ Ω := (Finset.mem_sdiff.1 hw).2
    simp [this]

lemma single_moment (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (s : ℕ) (hs : 2 ≤ s) :
    |p * (p⁻¹ - 1) ^ s + (1 - p) * (-1) ^ s| ≤ (p⁻¹) ^ (s - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
  have h1 : 0 ≤ 1 - p := by linarith
  have hpi : 1 ≤ p⁻¹ := (one_le_inv₀ hp).2 hp1
  have hq : 0 ≤ p⁻¹ - 1 := by linarith
  have e : u + 2 - 1 = u + 1 := by omega
  rw [e]
  have a1 : |p * (p⁻¹ - 1) ^ (u+2) + (1 - p) * (-1) ^ (u+2)|
      ≤ p * (p⁻¹ - 1) ^ (u+2) + (1 - p) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hp,
      abs_of_nonneg hq, abs_of_nonneg h1]
  refine a1.trans ?_
  have a2 : p * (p⁻¹ - 1) ^ (u+2) = (1 - p) * (p⁻¹ - 1) ^ (u+1) := by
    have : p * (p⁻¹ - 1) = 1 - p := by field_simp
    calc _ = (p * (p⁻¹ - 1)) * (p⁻¹ - 1) ^ (u+1) := by ring
      _ = _ := by rw [this]
  have a3 : (p⁻¹ - 1) ^ (u+1) + 1 ≤ (p⁻¹) ^ (u+1) := by
    have h := pow_add_pow_le hq zero_le_one (Nat.succ_ne_zero u)
    simpa using h
  rw [a2]
  have a4 : (1 - p) * (p⁻¹ - 1) ^ (u+1) + (1 - p) = (1-p) * ((p⁻¹ - 1) ^ (u+1) + 1) := by ring
  rw [a4]
  calc _ ≤ 1 * (p⁻¹) ^ (u+1) := mul_le_mul (by linarith) a3 (by positivity) (by norm_num)
    _ = _ := one_mul _

lemma exp_paths {I : Type*} [Fintype I] (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (ω : I → Fin n × Fin n) :
    |∑ Ω : Obs n, wt p Ω * ∏ x, xi p Ω (ω x).1 (ω x).2|
      ≤ if 2 * (Finset.univ.image ω).card ≤ Fintype.card I then
          (p⁻¹) ^ (Fintype.card I - (Finset.univ.image ω).card) else 0 := by
  let m : Fin n × Fin n → ℕ := fun w => (Finset.univ.filter (fun x => ω x = w)).card
  let h : Bool → ℝ := fun b => (if b then p⁻¹ else 0) - 1
  have h1 : ∀ Ω : Obs n, ∏ x, xi p Ω (ω x).1 (ω x).2 = ∏ w, (h (decide (w ∈ Ω))) ^ m w := by
    intro Ω
    rw [← Finset.prod_fiberwise_of_maps_to (g := ω) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have : ω x = w := (Finset.mem_filter.1 hx).2
    rw [this]; simp [xi, h]
  simp only [h1]
  rw [prod_exp p (fun w b => h b ^ m w), Finset.abs_prod]
  have hm0 : ∀ w, m w = 0 ↔ w ∉ Finset.univ.image ω := by
    intro w
    simp [m, Finset.filter_eq_empty_iff]
  have hsum : ∑ w ∈ Finset.univ.image ω, m w = Fintype.card I := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_image ω Finset.univ).symm
  have hfac0 : ∀ w, m w = 0 → |p * h true ^ m w + (1 - p) * h false ^ m w| = 1 := by
    intro w hw; rw [hw]; simp
  by_cases hall : ∀ w ∈ Finset.univ.image ω, 2 ≤ m w
  · have hv : 2 * (Finset.univ.image ω).card ≤ Fintype.card I := by
      rw [← hsum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hall
    rw [if_pos hv]
    have h2 : ∏ w, |p * h true ^ m w + (1 - p) * h false ^ m w|
        = ∏ w ∈ Finset.univ.image ω, |p * h true ^ m w + (1 - p) * h false ^ m w| := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun w _ hw => hfac0 w ((hm0 w).2 hw))
    rw [h2]
    have h3 : ∏ w ∈ Finset.univ.image ω, |p * h true ^ m w + (1 - p) * h false ^ m w|
        ≤ ∏ w ∈ Finset.univ.image ω, (p⁻¹) ^ (m w - 1) := by
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun w hw => ?_)
      have := single_moment p hp hp1 (m w) (hall w hw)
      simpa [h] using this
    refine h3.trans (le_of_eq ?_)
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    have h4 : ∑ w ∈ Finset.univ.image ω, (m w - 1) + (Finset.univ.image ω).card
        = Fintype.card I := by
      rw [← hsum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have := hall w hw; omega
    omega
  · push Not at hall
    obtain ⟨w, hw, hw2⟩ := hall
    have hw1 : m w = 1 := by
      have : m w ≠ 0 := fun h0 => (hm0 w).1 h0 hw
      omega
    have h0 : ∏ w, |p * h true ^ m w + (1 - p) * h false ^ m w| = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ w)
      rw [hw1]
      have : p * h true ^ 1 + (1 - p) * h false ^ 1 = 0 := by
        simp only [h, pow_one, if_true, Bool.false_eq_true, if_false]; field_simp; ring
      rw [this, abs_zero]
    rw [h0]
    split_ifs <;> positivity

end Ex
end
end MB
end Part11

section Part12

set_option autoImplicit false
open MatrixCompletion CandesTao.CompletionI
open scoped Classical BigOperators
namespace MB
noncomputable section
open LOO
variable {n r : ℕ} {M : RealMatrix n n}
/-- re-indexing of paths -/
def pathE (j k n : ℕ) : ((PathIndex j k → Fin n) × (PathIndex j k → Fin n)) ≃
    (Fin j × Fin 2 → Fin (k+1) → Fin n × Fin n) where
  toFun st := fun p l => (st.2 (p.1, p.2, l), st.1 (p.1, p.2, l))
  invFun F := (fun x => (F (x.1, x.2.1) x.2.2).2, fun x => (F (x.1, x.2.1) x.2.2).1)
  left_inv st := rfl
  right_inv F := rfl

lemma prod_path {j k : ℕ} (g : PathIndex j k → ℝ) :
    ∏ p : Fin j × Fin 2, ∏ l : Fin (k+1), g (p.1, p.2, l) = ∏ x, g x := by
  simp only [Fintype.prod_prod_type]

end
end MB
end Part12

section Part13

set_option autoImplicit false
open MatrixCompletion CandesTao.CompletionI
open scoped Classical BigOperators
namespace MB
noncomputable section
open LOO
variable {n : ℕ}
/-- generic form of the trace bound -/
lemma trace_gen (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (c : Fin n × Fin n → Fin n × Fin n → ℝ)
    (E : Fin n × Fin n → ℝ) (j k : ℕ) (hj : 1 ≤ j) (Y : Obs n → RealMatrix n n)
    (hY : ∀ Ω w, Y Ω w.1 w.2 = It (fun w => xi p Ω w.1 w.2) c E k w)
    (B : (PathIndex j k → Fin n) → (PathIndex j k → Fin n) → ℝ) (hB : ∀ s t, 0 ≤ B s t)
    (hcw : ∀ s t, ∏ q : Fin j × Fin 2, |cw c E k (pathE j k n (s, t) q)| ≤ B s t) :
    ∑ Ω : Obs n, wt p Ω * Matrix.trace (((Y Ω).transpose * Y Ω) ^ j)
      ≤ ∑ st ∈ (Finset.univ : Finset ((PathIndex j k → Fin n) × (PathIndex j k → Fin n))).filter
        (fun st => Cyc st.1 st.2), B st.1 st.2 *
          (if 2 * (vis st.1 st.2).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis st.1 st.2).card) else 0) := by
  let Pth := Fin j × Fin 2 → Fin (k+1) → Fin n × Fin n
  let C : Pth → ℝ := fun F => ∏ q, cw c E k (F q)
  let X : Obs n → Pth → ℝ := fun Ω F => ∏ q, ∏ l, xi p Ω (F q l).1 (F q l).2
  let cond : (Fin j → Fin n) × (Fin j → Fin n) → Pth → Prop :=
    fun ba F => ∀ q, F q 0 = ep ba.2 ba.1 q
  have e1 : ∀ Ω : Obs n, Matrix.trace (((Y Ω).transpose * Y Ω) ^ j)
      = ∑ F : Pth, ∑ ba : (Fin j → Fin n) × (Fin j → Fin n),
          if cond ba F then X Ω F * C F else 0 := by
    intro Ω
    rw [trace_gram _ _ hj, ← Fintype.sum_prod_type', Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ba _ => ?_)
    simp only [hY, It_expand]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    by_cases hc : cond ba F
    · rw [if_pos hc]
      simp only [X, C]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun q _ => if_pos (hc q))
    · rw [if_neg hc]
      have hc' : ∃ q, ¬ F q 0 = ep ba.2 ba.1 q := not_forall.1 hc
      obtain ⟨q, hq⟩ := hc'
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
  have e2 : ∑ Ω : Obs n, wt p Ω * Matrix.trace (((Y Ω).transpose * Y Ω) ^ j)
      = ∑ F : Pth, ∑ ba : (Fin j → Fin n) × (Fin j → Fin n),
          if cond ba F then (∑ Ω : Obs n, wt p Ω * X Ω F) * C F else 0 := by
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ba _ => ?_)
    split_ifs
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun Ω _ => by ring)
    · simp
  rw [e2, ← Equiv.sum_comp (pathE j k n), Finset.sum_filter]
  refine Finset.sum_le_sum (fun st _ => ?_)
  obtain ⟨s, t⟩ := st
  set F := pathE j k n (s, t) with hF
  have hXC : (∑ Ω : Obs n, wt p Ω * X Ω F) * C F ≤ B s t * (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    have a1 : |C F| ≤ B s t := by
      simp only [C]; rw [Finset.abs_prod]
      exact hcw s t
    have a2 : |∑ Ω : Obs n, wt p Ω * X Ω F| ≤ (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
      have b1 : ∀ Ω : Obs n, X Ω F = ∏ x : PathIndex j k, xi p Ω (t x, s x).1 (t x, s x).2 := by
        intro Ω
        rw [← prod_path (fun x : PathIndex j k => xi p Ω (t x, s x).1 (t x, s x).2)]
        rfl
      simp only [b1]
      have b2 := exp_paths p hp hp1 (fun x : PathIndex j k => (t x, s x))
      have b3 : (Finset.univ.image (fun x : PathIndex j k => (t x, s x))).card = (vis s t).card := by
        have : Finset.univ.image (fun x : PathIndex j k => (t x, s x))
            = (vis s t).image Prod.swap := by
          ext q
          simp only [vis, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        rw [this, Finset.card_image_of_injective _ Prod.swap_injective]
      rw [b3, card_path] at b2
      exact b2
    exact mul_le_mul a1 a2 (abs_nonneg _) (hB s t)
  have hnn : 0 ≤ B s t * (if 2 * (vis s t).card ≤ 2 * (j * (k+1)) then
            (p⁻¹) ^ (2 * (j * (k+1)) - (vis s t).card) else 0) := by
    refine mul_nonneg (hB s t) ?_
    split_ifs <;> positivity
  by_cases hex : ∃ ba, cond ba F
  · obtain ⟨ba, hba⟩ := hex
    have hcyc : Cyc s t := by
      intro i
      have c1 := hba (i, 1)
      have c2 := hba (finRotate j i, 0)
      have c3 := hba (i, 0)
      simp only [hF, pathE, Equiv.coe_fn_mk, ep, Prod.mk.injEq, if_true,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false] at c1 c2 c3
      exact ⟨c1.2.trans c2.2.symm, c1.1.trans c3.1.symm⟩
    rw [if_pos hcyc, Finset.sum_eq_single ba]
    · rw [if_pos hba]; exact hXC
    · intro ba' _ hne
      rw [if_neg]
      intro hba'
      apply hne
      have d : ∀ i, ep ba'.2 ba'.1 (i, 0) = ep ba.2 ba.1 (i, 0) :=
        fun i => (hba' (i, 0)).symm.trans (hba (i, 0))
      simp only [ep, if_true, Prod.mk.injEq] at d
      exact Prod.ext (funext fun i => (d i).2) (funext fun i => (d i).1)
    · simp
  · have : (∑ ba, if cond ba F then (∑ Ω : Obs n, wt p Ω * X Ω F) * C F else 0) = 0 :=
      Finset.sum_eq_zero (fun ba _ => if_neg (fun h => hex ⟨ba, h⟩))
    rw [this]
    by_cases hc : Cyc s t
    · rw [if_pos hc]; exact hnn
    · rw [if_neg hc]

/-- arithmetic for one pattern of the plain multiplier -/
lemma one_pattern' (n F q v j : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p) (hnp : p⁻¹ ≤ n)
    (h1 : F + q ≤ v + 1) (hv : 2 * v ≤ 2 * j) :
    (n:ℝ) ^ F * (p⁻¹) ^ (2 * j - v) ≤ n * ((n:ℝ) * p⁻¹) ^ j * ((n:ℝ)⁻¹) ^ q := by
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hpi : 0 < p⁻¹ := inv_pos.2 hp
  have h2 : 2 * j - v = (j - v) + j := by omega
  have h3 : (n:ℝ) ^ F * (n:ℝ) ^ q ≤ n * (n:ℝ) ^ v := by
    rw [← pow_add, ← pow_succ']; exact pow_le_pow_right₀ hnR h1
  have h4 : (n:ℝ) ^ v * (p⁻¹) ^ (j - v) ≤ (n:ℝ) ^ j := by
    calc _ ≤ (n:ℝ) ^ v * (n:ℝ) ^ (j - v) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  rw [inv_pow (n:ℝ), ← div_eq_mul_inv, le_div_iff₀ (by positivity), h2, pow_add, mul_pow]
  calc _ = ((n:ℝ) ^ F * (n:ℝ) ^ q) * ((p⁻¹) ^ (j - v) * (p⁻¹) ^ j) := by ring
    _ ≤ (n * (n:ℝ) ^ v) * ((p⁻¹) ^ (j - v) * (p⁻¹) ^ j) := by gcongr
    _ = n * ((n:ℝ) ^ v * (p⁻¹) ^ (j - v)) * (p⁻¹) ^ j := by ring
    _ ≤ n * (n:ℝ) ^ j * (p⁻¹) ^ j := by gcongr
    _ = _ := by ring

lemma nr_card_zero {α : Type*} {j : ℕ} (s t : PathIndex j 0 → α) : (nr s t).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h := (Finset.mem_filter.1 hx).2.1
  have := x.2.2.isLt; omega

/-- trace moments of the centered multiplier itself -/
lemma xi_moment (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hn : 0 < n) (hnp : p⁻¹ ≤ n) (j : ℕ)
    (hj : 1 ≤ j) (hjn : 4 * j ≤ n) :
    ∑ Ω : Obs n, wt p Ω * Matrix.trace (((xi p Ω).transpose * xi p Ω) ^ j)
      ≤ 2 * (16 * (j:ℝ)) ^ (2 * j) * (n * ((n:ℝ) * p⁻¹) ^ j) := by
  have T := trace_gen (n := n) p hp hp1 (fun _ _ => 0) (fun _ => 1) j 0 hj (xi p)
    (fun Ω w => by simp [It]) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun s t => by simp [cw])
  have T2 := sum_maps (j := j) (k := 0) (α := Fin n)
    (fun _ _ c => 1 * (if 2 * c ≤ 2 * (j * (0+1)) then (p⁻¹) ^ (2 * (j * (0+1)) - c) else 0))
    (fun a b c => mul_nonneg zero_le_one (by split_ifs <;> positivity))
  have T3 : ∀ st ∈ Finset.univ.filter (Pat j 0), (Fintype.card (Fin n) : ℝ) ^
          ((fr st.1).card + (fr st.2).card) * (1 *
          (if 2 * (vis st.1 st.2).card ≤ 2 * (j * (0+1)) then
            (p⁻¹) ^ (2 * (j * (0+1)) - (vis st.1 st.2).card) else 0))
      ≤ n * ((n:ℝ) * p⁻¹) ^ j * ((n:ℝ)⁻¹) ^ (rc st.1 st.2).card := by
    intro st hst
    have hcyc := (Finset.mem_filter.1 hst).2.1
    have hnr : (nr st.1 st.2).card = 0 := nr_card_zero _ _
    have hex := exponent _ _ hcyc
    rw [hnr] at hex
    rw [Fintype.card_fin, one_mul]
    simp only [zero_add, mul_one]
    split_ifs with hv
    · exact one_pattern' n _ _ _ j hn p hp hnp (by omega) hv
    · rw [mul_zero]; positivity
  have T4 := pat_sum j 0 n (by omega) hn
  have T5 := Finset.sum_le_sum T3
  rw [← Finset.mul_sum] at T5
  have T6 := mul_le_mul_of_nonneg_left T4 (by positivity : 0 ≤ (n:ℝ) * ((n:ℝ) * p⁻¹) ^ j)
  refine T.trans (T2.trans (T5.trans (T6.trans (le_of_eq ?_))))
  have e1 : 2 * (j * (0 + 1)) = 2 * j := by ring
  rw [e1]
  have e2 : 8 * (2 * ((j:ℝ) * (((0:ℕ):ℝ) + 1))) = 16 * j := by push_cast; ring
  rw [e2]; ring

section
open scoped Matrix.Norms.L2Operator
/-- even powers of the spectral norm are bounded by trace moments -/
lemma sn_pow_le (X : RealMatrix n n) (i : ℕ) :
    sn X ^ (2 * 2 ^ (i+1)) ≤ Matrix.trace ((X.transpose * X) ^ (2 ^ (i+1))) := by
  obtain ⟨H, hH⟩ : ∃ H, H = X.transpose * X := ⟨_, rfl⟩
  have hHt : H.transpose = H := by rw [hH, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsa : IsSelfAdjoint H := by
    show star H = H
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hHt]
  have h1 : sn X ^ 2 = sn H := by rw [sq, sn_sq, hH]
  have h2 : sn (H ^ (2 ^ i)) = sn H ^ (2 ^ i) := by
    rw [sn_eq, sn_eq]
    exact hsa.norm_pow_two_pow i
  have h3 : sn (H ^ (2 ^ i)) ^ 2 ≤ fn (H ^ (2 ^ i)) ^ 2 :=
    pow_le_pow_left₀ (sn_nonneg _) (g4_spec_le_frob _) 2
  have h4 : fn (H ^ (2 ^ i)) ^ 2 = Matrix.trace (H ^ (2 ^ (i+1))) := by
    rw [← mi_self, g7_mi_trace, Matrix.transpose_pow, hHt, ← pow_add]
    congr 2
    rw [pow_succ]; ring
  rw [← hH, ← h4]
  refine le_trans (le_of_eq ?_) h3
  rw [h2, ← h1, ← pow_mul, ← pow_mul]
  congr 1

end
/-- spectral bound for the centered multiplier -/
lemma xi_spec (p L : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hn : 2 ≤ n) (hnp : p⁻¹ ≤ n)
    (hL : Real.log n = L) (hL1 : 1 ≤ L) (hLn : 16 * L ≤ n) :
    bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ 46656 * L * Real.sqrt (n / p))
      ≤ ((n:ℝ) ^ 10)⁻¹ := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 ⌈L⌉₊ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = 2 ^ (i+1) := ⟨_, rfl⟩
  have hc1 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
  have hc2 : (⌈L⌉₊:ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc0 : ⌈L⌉₊ ≠ 0 := by
    intro h; rw [h] at hc1; norm_num at hc1; linarith
  have hj1 : L ≤ j := by
    have : ⌈L⌉₊ < j := by rw [hj, hi]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have : (⌈L⌉₊:ℝ) ≤ j := by exact_mod_cast this.le
    linarith
  have hj2 : (j:ℝ) ≤ 4 * L := by
    have : 2 ^ i ≤ ⌈L⌉₊ := by rw [hi]; exact Nat.pow_log_le_self 2 hc0
    have h' : j ≤ 2 * ⌈L⌉₊ := by rw [hj, pow_succ]; omega
    have : (j:ℝ) ≤ 2 * ⌈L⌉₊ := by exact_mod_cast h'
    linarith
  have hj0 : 1 ≤ j := by rw [hj]; exact Nat.one_le_two_pow
  have hj0R : (1:ℝ) ≤ j := by exact_mod_cast hj0
  have hjn : 4 * j ≤ n := by
    have : (4:ℝ) * j ≤ n := by linarith
    exact_mod_cast this
  have M := xi_moment (n := n) p hp hp1 (by omega) hnp j hj0 hjn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (n / p) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs2 : s ^ 2 = n * p⁻¹ := by rw [hs, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  rw [← hs]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 46656 * L * s := ⟨_, rfl⟩
  rw [← hlam]
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  -- Markov
  have K : bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ lam) * lam ^ (2 * j)
      ≤ 2 * (16 * (j:ℝ)) ^ (2 * j) * (n * ((n:ℝ) * p⁻¹) ^ j) := by
    refine le_trans ?_ M
    rw [prob_eq, Finset.sum_mul]
    refine Finset.sum_le_sum (fun Ω _ => ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p hp.le hp1 Ω)
    have h1 := sn_pow_le (xi p Ω) i
    rw [← hj] at h1
    refine le_trans ?_ h1
    by_cases h : sn (xi p Ω) ≤ lam
    · rw [ind_neg (not_not.2 h), zero_mul]; exact pow_nonneg (sn_nonneg _) _
    · rw [ind_pos h, one_mul]; exact pow_le_pow_left₀ hlam0.le (not_le.1 h).le _
  have K2 : (16 * (j:ℝ)) ^ (2 * j) * ((n:ℝ) * p⁻¹) ^ j * (729:ℝ) ^ (2 * j) ≤ lam ^ (2 * j) := by
    have : (16 * (j:ℝ)) ^ (2 * j) * ((n:ℝ) * p⁻¹) ^ j * (729:ℝ) ^ (2 * j)
        = (16 * j * s * 729) ^ (2 * j) := by
      rw [← hs2, ← pow_mul, ← mul_pow, ← mul_pow]
    rw [this]
    apply pow_le_pow_left₀ (by positivity)
    rw [hlam]
    calc 16 * (j:ℝ) * s * 729 = (11664 * s) * j := by ring
      _ ≤ (11664 * s) * (4 * L) := by gcongr
      _ = _ := by ring
  have K3 : (n:ℝ) ^ 12 ≤ (729:ℝ) ^ (2 * j) := by
    have e1 : (n:ℝ) = Real.exp L := by rw [← hL, Real.exp_log hn0]
    have e2 : (n:ℝ) ^ 12 = Real.exp 1 ^ (12 * L) := by
      rw [e1, ← Real.exp_nat_mul, Real.exp_one_rpow]; norm_num
    have e3 : (729:ℝ) ^ (2 * j) = (3:ℝ) ^ ((12 * j : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show (729:ℝ) = 3 ^ 6 by norm_num, ← pow_mul]
      congr 1; ring
    rw [e2, e3]
    calc Real.exp 1 ^ (12 * L) ≤ (3:ℝ) ^ (12 * L) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ lam) :=
    ⟨_, rfl⟩
  rw [← hP] at K ⊢
  have hP0 : 0 ≤ P := by rw [hP]; exact ctamp_nonneg p hp.le hp1 _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (16 * (j:ℝ)) ^ (2 * j) * ((n:ℝ) * p⁻¹) ^ j := ⟨_, rfl⟩
  rw [← hD] at K2
  have hD0 : 0 < D := by rw [hD]; positivity
  have K4 : D * (P * (n:ℝ) ^ 12) ≤ D * (2 * n) := by
    calc _ = P * (D * (n:ℝ) ^ 12) := by ring
      _ ≤ P * (D * (729:ℝ) ^ (2 * j)) := by gcongr
      _ ≤ P * lam ^ (2 * j) := by gcongr
      _ ≤ _ := K
      _ = _ := by rw [hD]; ring
  have K5 := le_of_mul_le_mul_left K4 hD0
  rw [← one_div, le_div_iff₀ (by positivity)]
  have K6 : (P * (n:ℝ) ^ 10) * (n:ℝ) ^ 2 ≤ 1 * (n:ℝ) ^ 2 := by
    calc _ = P * (n:ℝ) ^ 12 := by ring
      _ ≤ 2 * n := K5
      _ ≤ _ := by nlinarith
  exact le_of_mul_le_mul_right K6 (by positivity)

end
end MB
end Part13

section Part14

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace LOO
noncomputable section
set_option maxHeartbeats 1000000 in
theorem cert_core :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ),
        CandesTao.Shared.StrongIncoherence S μ →
        m ≤ n * n →
        C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
        0 < r → 2 ≤ n → 100 ≤ n ∧ 0 < m ∧
          bernoulliEventProb ((m : ℝ) / (n : ℝ) ^ 2) (fun Ω => ¬ Good S Ω)
            ≤ 30 / (n : ℝ) ^ 6 := by
  refine ⟨10 ^ 14, by positivity, ?_⟩
  intro n r m M S μ hSI hm hC hrpos hn2
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 10 ^ 14 := ⟨_, rfl⟩
  rw [← hCd] at hC
  have hC1 : 200000 ≤ C := by rw [hCd]; norm_num
  have hC3 : 4 * 46656 ^ 2 * 5184 ≤ C := by rw [hCd]; norm_num
  have hC0 : 0 < C := by linarith
  have hn0 : 0 < n := by omega
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn0
  have hmR : (m:ℝ) ≤ n * n := by exact_mod_cast hm
  have hp1 : (m:ℝ) / (n:ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), sq]; exact hmR
  have hμ : 0 < μ := hSI.1
  have hμ2 : 1 ≤ μ ^ 2 := ctamp_mu_sq S μ hSI.2.2.2 hn0 hrpos
  have hμ1 : 1 ≤ μ := fin_one_le μ hμ hμ2
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hrpos
  have hμr : 1 ≤ μ ^ 2 * r := one_le_mul_of_one_le_of_one_le hμ2 hr1
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · obtain rfl : n = 2 := by omega
    · exfalso
      have hm4 : (m:ℝ) ≤ 4 := by exact_mod_cast hm
      have hl := Real.log_two_gt_d9
      have hL2 : (0.4:ℝ) ≤ Real.log 2 ^ 2 := by nlinarith
      simp only [Nat.cast_ofNat] at hC
      have hx : 1 ≤ (μ ^ 2 * r) ^ 2 := one_le_pow₀ hμr
      have key : (200000:ℝ) * (1 * 2 * 0.4) ≤ C * ((μ ^ 2 * r) ^ 2 * 2 * Real.log 2 ^ 2) := by
        gcongr
      have : C * ((μ ^ 2 * r) ^ 2 * 2 * Real.log 2 ^ 2)
        = C * μ ^ 4 * 2 * r ^ 2 * Real.log 2 ^ 2 := by ring
      linarith
  -- main case
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn3
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (n:ℝ) = L := ⟨_, rfl⟩
  rw [hL] at hC
  have hL1 : 1 ≤ L := by
    rw [← hL]
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < L := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = μ ^ 2 * r := ⟨_, rfl⟩
  rw [← ht] at hμr
  have ht0 : 0 < t := by linarith
  have hC' : C * (n * t ^ 2 * L ^ 2) ≤ m := by
    calc _ = C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * L ^ 2 := by rw [ht]; ring
      _ ≤ _ := hC
  have hLL : L ≤ L ^ 2 := by nlinarith
  have htt : t ≤ t ^ 2 := by nlinarith
  have h1t : 1 ≤ t ^ 2 := one_le_pow₀ hμr
  have h1L : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hY1 : C * (n * t ^ 2 * L) ≤ m := by
    refine le_trans ?_ hC'; gcongr
  have hY2 : C * (n * t * L) ≤ m := by
    refine le_trans ?_ hY1; gcongr
  have hY3 : C * (n * t * 1) ≤ m := by
    refine le_trans ?_ hY2; gcongr
  have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hY2
  have hnt : C * t ≤ n := by
    have : C * t * n ≤ n * n := by linarith
    exact le_of_mul_le_mul_right this hnpos
  have hnC : C ≤ n := by
    have := le_mul_of_one_le_right hC0.le hμr; linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (m:ℝ) / (n:ℝ) ^ 2 := ⟨_, rfl⟩
  have hp' : (m:ℝ) / ((n:ℝ) * n) = p := by rw [hp, sq]
  rw [← hp] at hp1 ⊢
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((n:ℝ) ^ 10)⁻¹ := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  -- incoherence
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 2 * t / n := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρd]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρd, div_le_one hnpos]
    have : 2 * t ≤ C * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    linarith
  have hsr : Real.sqrt r ≤ r := by
    calc Real.sqrt r ≤ Real.sqrt ((r:ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r := Real.sqrt_sq (by linarith)
  have hρ : (r : ℝ) / n + μ * Real.sqrt r / n ≤ ρ := by
    rw [hρd, show (r : ℝ) / n + μ * Real.sqrt r / n = (r + μ * Real.sqrt r) / n by ring, ht]
    have e1 := mul_le_mul_of_nonneg_left hsr hμ.le
    have e2 := mul_nonneg (mul_nonneg hμ.le (sub_nonneg.2 hμ1)) (by linarith : (0:ℝ) ≤ r)
    have e3 := mul_nonneg (sub_nonneg.2 hμ2) (by linarith : (0:ℝ) ≤ r)
    gcongr
    linarith
  have hU : ∀ i, ∑ k, S.u k i * S.u k i ≤ ρ := fun i =>
    (le_abs_self _).trans ((g5_rho S.u μ hSI.2.1 i i).trans hρ)
  have hV : ∀ i, ∑ k, S.v k i * S.v k i ≤ ρ := fun i =>
    (le_abs_self _).trans ((g5_rho S.v μ hSI.2.2.1 i i).trans hρ)
  -- spectral bound
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 46656 * L * Real.sqrt (n / p) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hnm : (n:ℝ) ≤ m := by
    have h1 : (n:ℝ) * 1 ≤ n * t := mul_le_mul_of_nonneg_left hμr hnpos.le
    have h2 : 1 * (n * t * 1) ≤ C * (n * t * 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hnp : p⁻¹ ≤ n := by
    rw [hp, inv_div, div_le_iff₀ hm0, sq]
    exact mul_le_mul_of_nonneg_left hnm hnpos.le
  have hLn : 16 * L ≤ n := by
    have h1 : C * (n * 1 * L) ≤ C * (n * t * L) := by gcongr
    have h2 : (C * L) * n ≤ n * n := by linarith
    have h3 := le_of_mul_le_mul_right h2 hnpos
    have h4 : 16 * L ≤ C * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
    linarith
  have hBb : bernoulliEventProb p (fun Ω : Obs n => ¬ sn (xi p Ω) ≤ lam) ≤ N := by
    rw [hlam, hN]
    exact MB.xi_spec p L hp0 hp1 (by omega) hnp hL hL1 hLn
  -- numerics
  have hexp : Real.exp (-(10 * L)) = N := by
    rw [hN, Real.exp_neg, ← hL, show (10:ℝ) * Real.log n = Real.log ((n:ℝ) ^ 10) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hlr : lam * ρ ≤ 1 / 72 := by
    refine (sq_le_sq₀ (mul_nonneg hlam0 hρ0) (by norm_num)).1 ?_
    have e1 : (lam * ρ) ^ 2 = 4 * 46656 ^ 2 * (n * t ^ 2 * L ^ 2) / m := by
      rw [mul_pow, hlam, mul_pow, Real.sq_sqrt (by positivity), hρd, hp]
      field_simp; ring
    rw [e1, div_le_iff₀ hm0]
    have : 4 * 46656 ^ 2 * 5184 * (n * t ^ 2 * L ^ 2) ≤ C * (n * t ^ 2 * L ^ 2) := by gcongr
    linarith
  have hη : 4 * n * ρ ^ 2 * (10 * L) / p + (n:ℝ) ^ 2 * ρ ^ 4 * (10 * L) ^ 2 / p ^ 2
      ≤ (1/4 : ℝ) ^ 2 := by
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = n * t ^ 2 * L / m := ⟨_, rfl⟩
    have hz0 : 0 ≤ z := by rw [hz]; positivity
    have hz1 : z ≤ 1 / 200000 := by
      rw [hz, div_le_div_iff₀ hm0 (by norm_num)]
      have : 200000 * (n * t ^ 2 * L) ≤ C * (n * t ^ 2 * L) := by gcongr
      linarith
    have e1 : 4 * n * ρ ^ 2 * (10 * L) / p = 160 * z := by
      rw [hz, hρd, hp]; field_simp; ring
    have e2 : (n:ℝ) ^ 2 * ρ ^ 4 * (10 * L) ^ 2 / p ^ 2 = 1600 * z ^ 2 := by
      rw [hz, hρd, hp]; field_simp; ring
    rw [e1, e2]
    nlinarith
  have hs : 4 * (10 * L) * ρ / p + 8 * n * ρ ^ 3 * (10 * L) ^ 2 / p ^ 2 ≤ (1/32 : ℝ) ^ 2 := by
    have e1 : 4 * (10 * L) * ρ / p = 80 * (n * t * L) / m := by
      rw [hρd, hp]; field_simp; ring
    have e2 : 8 * n * ρ ^ 3 * (10 * L) ^ 2 / p ^ 2 = 6400 * (n ^ 2 * t ^ 3 * L ^ 2) / m ^ 2 := by
      rw [hρd, hp]; field_simp; ring
    have f1 : 80 * (n * t * L) / m ≤ 80 / 200000 := by
      rw [div_le_div_iff₀ hm0 (by norm_num)]
      have : 200000 * (n * t * L) ≤ C * (n * t * L) := by gcongr
      linarith
    have f3 : 6400 * (n ^ 2 * t ^ 3 * L ^ 2) / m ^ 2 ≤ 1 / 200000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have g1 : (200000 * (n * t ^ 2 * L ^ 2)) * (200000 * (n * t * 1)) ≤ m * m := by
        refine mul_le_mul ?_ ?_ (by positivity) hm0.le
        · refine le_trans ?_ hC'; gcongr
        · refine le_trans ?_ hY3; gcongr
      have g2 : (200000 * (n * t ^ 2 * L ^ 2)) * (200000 * (n * t * 1))
        = 40000000000 * ((n:ℝ) ^ 2 * t ^ 3 * L ^ 2) := by ring
      rw [g2] at g1
      have g3 : 0 ≤ (n:ℝ) ^ 2 * t ^ 3 * L ^ 2 := by positivity
      linarith
    rw [e1, e2]
    linarith
  have hAa := prob_coer (datOf S ρ hρ0 hρ1 hU hV) hn0 p (10 * L) lam (1/4) N hp0 hp1
    (by positivity) hlam0 (by norm_num) (by linarith) hη hBb
  rw [hexp] at hAa
  have hfin := prob_main (bernHyp n) (datOf S ρ hρ0 hρ1 hU hV) lam p (10 * L) (1/32) _ N
    hp0 hp1 (by positivity) (by norm_num) hs (by linarith) hAa hBb
  rw [hexp] at hfin
  have hgood : bernoulliEventProb p (fun Ω => ¬ Good S Ω)
      ≤ N + 4 * (n:ℝ) ^ 3 * N + N + 2 * (n * (2 * (N + 4 * (n:ℝ) ^ 3 * N) + n * (2 * N))) :=
    (g2_mono p hp0.le hp1 _ _ (fun Ω h h' => h
      (good_of S ρ hρ0 hρ1 hU hV p hp0 Ω h'.1 h'.2))).trans hfin
  have hnum : N + 4 * (n:ℝ) ^ 3 * N + N + 2 * (n * (2 * (N + 4 * (n:ℝ) ^ 3 * N) + n * (2 * N)))
      ≤ 30 / (n:ℝ) ^ 6 := by
    have hn1 : (1:ℝ) ≤ n := by linarith
    have b0 : (1:ℝ) ≤ (n:ℝ) ^ 4 := one_le_pow₀ hn1
    have b1 : (n:ℝ) ≤ (n:ℝ) ^ 4 := le_self_pow₀ hn1 (by norm_num)
    have b2 : (n:ℝ) ^ 2 ≤ (n:ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    have b3 : (n:ℝ) ^ 3 ≤ (n:ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    calc _ = (2 + 4 * (n:ℝ) ^ 3 + 4 * n + 16 * (n:ℝ) ^ 4 + 4 * (n:ℝ) ^ 2) * N := by ring
      _ ≤ (30 * (n:ℝ) ^ 4) * N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
      _ = 30 / (n:ℝ) ^ 6 := by rw [hN]; field_simp
  refine ⟨?_, by exact_mod_cast hm0, hgood.trans hnum⟩
  have : (100:ℝ) ≤ n := by linarith
  exact_mod_cast this

end
end LOO
end Part14

section Part15

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace FX
noncomputable section
/-- binomial weights -/
def B (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k))

lemma B_nonneg (N : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : 0 ≤ B N p k := by
  have : 0 ≤ 1 - p := by linarith
  unfold B; positivity

lemma B_step (N : ℕ) (p : ℝ) (k : ℕ) (hk : k < N) :
    B N p k * (((N:ℝ) - k) * p) = B N p (k+1) * (((k:ℝ) + 1) * (1 - p)) := by
  have h1 : (N.choose (k+1) : ℝ) * ((k:ℝ) + 1) = (N.choose k : ℝ) * ((N:ℝ) - k) := by
    have := Nat.choose_succ_right_eq N k
    have h2 : ((N.choose (k+1) * (k+1) : ℕ) : ℝ) = ((N.choose k * (N - k) : ℕ) : ℝ) := by rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le] at h2
    push_cast at h2; exact h2
  have h3 : N - k = (N - (k+1)) + 1 := by omega
  unfold B
  rw [h3, pow_succ, pow_succ]
  linear_combination (-(p ^ k * p * ((1 - p) ^ (N - (k+1)) * (1 - p)))) * h1

lemma B_mode (N m : ℕ) (hm0 : 0 < m) (hm : m ≤ N) (k : ℕ) (hk : k ≤ N) :
    B N ((m:ℝ) / N) k ≤ B N ((m:ℝ) / N) m := by
  have hN : (0:ℝ) < N := by exact_mod_cast lt_of_lt_of_le hm0 hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (m:ℝ) / N := ⟨_, rfl⟩
  have hpN : (N:ℝ) * p = m := by rw [hp]; field_simp
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hN]; exact_mod_cast hm
  rw [← hp]
  have up : ∀ d a, a + d = m → B N p a ≤ B N p m := by
    intro d
    induction d with
    | zero => intro a h; rw [show a = m by omega]
    | succ d ih =>
      intro a h
      refine le_trans ?_ (ih (a+1) (by omega))
      have ha : a < N := by omega
      have haR : (a:ℝ) + 1 ≤ N := by exact_mod_cast ha
      have ham : (a:ℝ) + 1 ≤ m := by exact_mod_cast (by omega : a + 1 ≤ m)
      have s := B_step N p a ha
      have hX : 0 < ((N:ℝ) - a) * p := mul_pos (by linarith) hp0
      have hXY : ((a:ℝ) + 1) * (1 - p) ≤ ((N:ℝ) - a) * p := by nlinarith
      have := mul_le_mul_of_nonneg_left hXY (B_nonneg N p hp0.le hp1 (a+1))
      rw [← s] at this
      exact le_of_mul_le_mul_right this hX
  have dn : ∀ d, m + d ≤ N → B N p (m + d) ≤ B N p m := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro h
      refine le_trans ?_ (ih (by omega))
      have ha : m + d < N := by omega
      have haR : (m:ℝ) + d + 1 ≤ N := by exact_mod_cast ha
      have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
      have s := B_step N p (m + d) ha
      push_cast at s
      have hp1' : p < 1 := by rw [hp, div_lt_one hN]; linarith
      have hY : 0 < ((m:ℝ) + d + 1) * (1 - p) := mul_pos (by linarith) (by linarith)
      have hXY : ((N:ℝ) - (m + d)) * p ≤ ((m:ℝ) + d + 1) * (1 - p) := by nlinarith
      have := mul_le_mul_of_nonneg_left hXY (B_nonneg N p hp0.le hp1 (m + d))
      rw [s] at this
      exact le_of_mul_le_mul_right this hY
  rcases le_total k m with h | h
  · exact up (m - k) k (by omega)
  · have := dn (k - m) (by omega)
    rwa [show m + (k - m) = k by omega] at this

lemma B_ge (N m : ℕ) (hm0 : 0 < m) (hm : m ≤ N) :
    1 ≤ ((N:ℝ) + 1) * B N ((m:ℝ) / N) m := by
  have h1 : ∑ k ∈ Finset.range (N+1), B N ((m:ℝ) / N) k = 1 := by
    have := add_pow ((m:ℝ) / N) (1 - (m:ℝ) / N) N
    rw [add_sub_cancel, one_pow] at this
    rw [this]
    exact Finset.sum_congr rfl (fun k _ => by unfold B; ring)
  calc 1 = ∑ k ∈ Finset.range (N+1), B N ((m:ℝ) / N) k := h1.symm
    _ ≤ ∑ k ∈ Finset.range (N+1), B N ((m:ℝ) / N) m :=
        Finset.sum_le_sum (fun k hk => B_mode N m hm0 hm k (by
          have := Finset.mem_range.1 hk; omega))
    _ = _ := by simp

/-- transfer from the Bernoulli model to the uniform model of fixed cardinality -/
theorem fixed_of_bern (n m : ℕ) (hm0 : 0 < m) (hm : m ≤ n * n) (M : RealMatrix n n) (δ : ℝ)
    (h : bernoulliEventProb ((m:ℝ) / (n:ℝ) ^ 2) (fun Ω => ¬ IsUniqueMinimizer Ω M) ≤ δ) :
    1 - ((n:ℝ) ^ 2 + 1) * δ ≤ successProb m M := by
  have hb := B_ge (n * n) m hm0 hm
  have e0 : ((n * n : ℕ) : ℝ) = (n:ℝ) ^ 2 := by push_cast; ring
  rw [e0] at hb
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (m:ℝ) / (n:ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hp] at h hb
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; omega
    · exact h0
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by positivity), ← e0]; exact_mod_cast hm
  have hcard : Fintype.card (Fin n × Fin n) = n * n := by simp
  set A := Finset.powersetCard m (Finset.univ : Finset (Fin n × Fin n)) with hA
  have hAc : A.card = (n * n).choose m := by
    rw [hA, Finset.card_powersetCard, Finset.card_univ, hcard]
  have hchoose : (0:ℝ) < (n * n).choose m := by exact_mod_cast Nat.choose_pos hm
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun Ω => IsUniqueMinimizer Ω M)
  have hsR : ((A.filter (fun Ω => IsUniqueMinimizer Ω M)).card : ℝ)
      + ((A.filter (fun Ω => ¬ IsUniqueMinimizer Ω M)).card : ℝ) = (n * n).choose m := by
    rw [← hAc]; exact_mod_cast hsplit
  have hsucc : successProb m M
      = 1 - ((A.filter (fun Ω => ¬ IsUniqueMinimizer Ω M)).card : ℝ) / (n * n).choose m := by
    unfold successProb
    dsimp only
    rw [← hA, hAc, eq_sub_iff_add_eq, ← add_div, hsR, div_self hchoose.ne']
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = ((A.filter (fun Ω => ¬ IsUniqueMinimizer Ω M)).card : ℝ) := ⟨_, rfl⟩
  have hlow : f * (p ^ m * (1 - p) ^ (n * n - m)) ≤ δ := by
    refine le_trans ?_ h
    unfold bernoulliEventProb
    refine le_trans ?_ (le_of_eq ((Finset.sum_filter (fun Ω => ¬ IsUniqueMinimizer Ω M) (bernoulliObservationWeight p)).trans
      (Finset.sum_congr rfl (fun Ω _ => by by_cases h : IsUniqueMinimizer Ω M <;> simp [h]))))
    calc _ = ∑ Ω ∈ A.filter (fun Ω => ¬ IsUniqueMinimizer Ω M),
          bernoulliObservationWeight p Ω := by
          rw [hf, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl (fun Ω hΩ => ?_)
          have := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hΩ).1).2
          unfold bernoulliObservationWeight
          rw [this, hcard]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun Ω _ _ => g2_weight_nonneg p hp0 hp1 Ω)
          intro Ω hΩ
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hΩ).2⟩
  rw [hsucc, ← hf]
  have hq0 : 0 ≤ f / (n * n).choose m := by rw [hf]; positivity
  have : f / (n * n).choose m ≤ ((n:ℝ) ^ 2 + 1) * δ := by
    calc f / (n * n).choose m = f / (n * n).choose m * 1 := (mul_one _).symm
      _ ≤ f / (n * n).choose m * (((n:ℝ) ^ 2 + 1) * B (n * n) p m) :=
          mul_le_mul_of_nonneg_left hb hq0
      _ = ((n:ℝ) ^ 2 + 1) * (f * (p ^ m * (1 - p) ^ (n * n - m))) := by
          unfold B; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  linarith

end
end FX
end Part15

section Part16

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace DU
noncomputable section
open LOO
variable {n r : ℕ} {M : RealMatrix n n}
lemma pq (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) (x : Fin n → ℝ) :
    Matrix.mulVec P x ⬝ᵥ Matrix.mulVec P x = x ⬝ᵥ Matrix.mulVec P x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.mulVec_mulVec, hP,
    dotProduct_comm]

lemma split_sq (P : RealMatrix n n) (hP : P * P = P) (hT : P.transpose = P) (x : Fin n → ℝ) :
    e (Matrix.mulVec P x) ^ 2 + e (Matrix.mulVec (1 - P) x) ^ 2 = e x ^ 2 := by
  have hP' : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP]; abel
  have hT' : (1 - P).transpose = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hT]
  rw [← e_self, ← e_self, ← e_self, pq P hP hT, pq _ hP' hT', ← dotProduct_add, ← Matrix.add_mulVec]
  rw [add_sub_cancel, Matrix.one_mulVec]

lemma bil (P X Q : RealMatrix n n) (hT : P.transpose = P) (x y : Fin n → ℝ) :
    x ⬝ᵥ Matrix.mulVec (P * X * Q) y
      = Matrix.mulVec P x ⬝ᵥ Matrix.mulVec X (Matrix.mulVec Q y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x P,
    ← Matrix.mulVec_transpose, hT]

/-- block-diagonal sums of contractions are contractions -/
lemma sn_block (P Q A B : RealMatrix n n) (hP : P * P = P) (hPt : P.transpose = P)
    (hQ : Q * Q = Q) (hQt : Q.transpose = Q) (hA : sn A ≤ 1) (hB : sn B ≤ 1) :
    sn (P * A * Q + (1 - P) * B * (1 - Q)) ≤ 1 := by
  refine sn_le_of_bilin _ _ zero_le_one (fun x y => ?_)
  have hT' : (1 - P).transpose = 1 - P := by rw [Matrix.transpose_sub, Matrix.transpose_one, hPt]
  rw [Matrix.add_mulVec, dotProduct_add, bil P A Q hPt, bil (1-P) B (1-Q) hT']
  have a := bilin_le A (Matrix.mulVec P x) (Matrix.mulVec Q y)
  have b := bilin_le B (Matrix.mulVec (1-P) x) (Matrix.mulVec (1-Q) y)
  have sx := split_sq P hP hPt x
  have sy := split_sq Q hQ hQt y
  have x1 := e_nonneg (Matrix.mulVec P x)
  have x2 := e_nonneg (Matrix.mulVec (1-P) x)
  have y1 := e_nonneg (Matrix.mulVec Q y)
  have y2 := e_nonneg (Matrix.mulVec (1-Q) y)
  have x0 := e_nonneg x
  have y0 := e_nonneg y
  obtain ⟨a1, ha1⟩ : ∃ t, t = e (Matrix.mulVec P x) := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ t, t = e (Matrix.mulVec (1-P) x) := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ t, t = e (Matrix.mulVec Q y) := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ t, t = e (Matrix.mulVec (1-Q) y) := ⟨_, rfl⟩
  rw [← ha1] at a x1 sx
  rw [← ha2] at b x2 sx
  rw [← hb1] at a y1 sy
  rw [← hb2] at b y2 sy
  have a' : sn A * a1 * b1 ≤ 1 * a1 * b1 := by gcongr
  have b' : sn B * a2 * b2 ≤ 1 * a2 * b2 := by gcongr
  have cs : a1 * b1 + a2 * b2 ≤ e x * e y := by
    apply le_of_sq_le_sq _ (mul_nonneg x0 y0)
    rw [mul_pow, ← sx, ← sy]
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  linarith

lemma tangent_M (S : SVD M r) : tangentProjection S M = M := by
  have h1 : FCRP.projM S.u * M = M := by
    calc FCRP.projM S.u * M = FCRP.projM S.u * ∑ k, S.sigma k • Matrix.vecMulVec (S.u k) (S.v k) :=
          congrArg (fun Z => FCRP.projM S.u * Z) S.decomp
      _ = ∑ k, S.sigma k • Matrix.vecMulVec (S.u k) (S.v k) := by
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by
            rw [Matrix.mul_smul, FCRP.projM_mul_vmv S.u S.u_orthonormal])
      _ = M := S.decomp.symm
  have h2 : M * FCRP.projM S.v = M := by
    calc M * FCRP.projM S.v = (∑ k, S.sigma k • Matrix.vecMulVec (S.u k) (S.v k)) * FCRP.projM S.v :=
          congrArg (fun Z => Z * FCRP.projM S.v) S.decomp
      _ = ∑ k, S.sigma k • Matrix.vecMulVec (S.u k) (S.v k) := by
          rw [Matrix.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by
            rw [Matrix.smul_mul, FCRP.vmv_mul_projM S.v S.v_orthonormal])
      _ = M := S.decomp.symm
  rw [FCRP.tangent_eq, FCRP.PU, FCRP.PV, h1, h2]; abel

lemma normal_sa (S : SVD M r) (A B : RealMatrix n n) :
    matrixInner (normalProjection S A) B = matrixInner A (normalProjection S B) := by
  unfold normalProjection
  rw [mi_comm (A - _), sub_eq_add_neg, sub_eq_add_neg, mi_add_right, mi_add_right, mi_neg_right,
    mi_neg_right, mi_comm B A, mi_comm B, g7_hsa]

lemma normal_idem (S : SVD M r) (A : RealMatrix n n) :
    normalProjection S (normalProjection S A) = normalProjection S A := by
  conv_lhs => unfold normalProjection
  rw [FCRP.tangent_sub, FCRP.tangent_idem, sub_self, sub_zero]; rfl

lemma sn_sign (S : SVD M r) : sn (signMatrix S) ≤ 1 := by
  have h : (signMatrix S).transpose * signMatrix S = FCRP.PV S := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, sign_apply]
    have := sign_gram S.v S.u S.u_orthonormal i j
    simp only [mul_comm (S.v _ _) (S.u _ _)] at this
    rw [this]; rfl
  have h1 := sn_sq (signMatrix S)
  rw [h] at h1
  have h2 := sn_proj_le (FCRP.PV S) (FCRP.PV_idem S) (FCRP.projM_transpose S.v)
  have h3 := sn_nonneg (signMatrix S)
  nlinarith

lemma nuc_nonneg (X : RealMatrix n n) : 0 ≤ nuclearNorm X :=
  Finset.sum_nonneg (fun k _ => (Matrix.toEuclideanLin X).singularValues_nonneg k)

theorem unique_of_good (S : SVD M r) (Ω : Obs n) (hg : Good S Ω) : IsUniqueMinimizer Ω M := by
  obtain ⟨hinj, Y, ⟨hYv, hYT, -⟩, hYn⟩ := hg
  intro X hX hne
  obtain ⟨H, hH⟩ : ∃ H, H = X - M := ⟨_, rfl⟩
  have hH0 : H ≠ 0 := by rw [hH]; exact sub_ne_zero.2 hne
  have hHO : ∀ i j, (i, j) ∈ Ω → H i j = 0 := by
    intro i j h
    rw [hH, Matrix.sub_apply, hX (i, j) h, sub_self]
  have hXM : X = M + H := by rw [hH]; abel
  by_cases hN : normalProjection S H = 0
  · exfalso
    apply hH0
    refine hinj H ?_ ?_
    · unfold normalProjection at hN; exact (sub_eq_zero.1 hN).symm
    · ext i j
      unfold samplingProjection
      split_ifs with h
      · exact hHO i j h
      · rfl
  have hf : 0 < fn (normalProjection S H) ^ 2 := by
    rcases (sq_nonneg (fn (normalProjection S H))).eq_or_lt with h | h
    · exact absurd (g4_frob_eq_zero _ (pow_eq_zero_iff two_ne_zero |>.1 h.symm)) hN
    · exact h
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (sn (normalProjection S H) + 1)) := ⟨_, rfl⟩
  have hs0 := sn_nonneg (normalProjection S H)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεs : ε * sn (normalProjection S H) ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨W, hW⟩ : ∃ W, W = normalProjection S Y + ε • normalProjection S H := ⟨_, rfl⟩
  have hWs : sn W ≤ 1 := by
    have a := sn_add (normalProjection S Y) (ε • normalProjection S H)
    have b : sn (ε • normalProjection S H) ≤ ε * sn (normalProjection S H) := by
      refine sn_le_of_bilin _ _ (by positivity) (fun x y => ?_)
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (bilin_le (normalProjection S H) x y) hε0.le
      linarith
    rw [← hW] at a
    have c : sn (normalProjection S Y) ≤ 1 / 2 := hYn
    linarith
  have hWN : normalProjection S W = W := by
    have : W = normalProjection S (Y + ε • H) := by
      rw [hW, FCRP.normal_add]
      congr 1
      unfold normalProjection
      rw [FCRP.tangent_smul, smul_sub]
    rw [this, normal_idem]
  have hZs : sn (signMatrix S + W) ≤ 1 := by
    have h1 : signMatrix S = FCRP.PU S * signMatrix S * FCRP.PV S := by
      rw [FCRP.PU_mul_sign, FCRP.sign_mul_PV]
    have h2 : W = (1 - FCRP.PU S) * W * (1 - FCRP.PV S) := by rw [← FCRP.normal_eq, hWN]
    rw [h1, h2]
    exact sn_block _ _ _ _ (FCRP.PU_idem S) (FCRP.projM_transpose S.u) (FCRP.PV_idem S)
      (FCRP.projM_transpose S.v) (sn_sign S) hWs
  have hdual := td_trace_duality (signMatrix S + W) X
  have hle : MatrixCompletion.spectralNorm (signMatrix S + W) * nuclearNorm X ≤ nuclearNorm X := by
    have := mul_le_mul_of_nonneg_right hZs (nuc_nonneg X)
    rwa [one_mul] at this
  have i1 : matrixInner (signMatrix S) M = nuclearNorm M := td_sign_inner S
  have i2 : matrixInner W M = 0 := by
    rw [← hWN, normal_sa]
    have : normalProjection S M = 0 := by unfold normalProjection; rw [tangent_M, sub_self]
    rw [this]; simp [matrixInner]
  have i3 : matrixInner Y H = 0 := by
    unfold matrixInner
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    by_cases h : (i, j) ∈ Ω
    · rw [hHO i j h, mul_zero]
    · rw [hYv i j h, zero_mul]
  have i4 : matrixInner (signMatrix S) H = - matrixInner (normalProjection S Y) H := by
    have : signMatrix S = Y + -(normalProjection S Y) := by
      unfold normalProjection; rw [hYT]; abel
    rw [this, mi_comm, mi_add_right, mi_neg_right, mi_comm H Y, i3, mi_comm H, zero_add]
  have i5 : matrixInner W H = matrixInner (normalProjection S Y) H
      + ε * fn (normalProjection S H) ^ 2 := by
    rw [hW, mi_comm, mi_add_right, mi_comm H (normalProjection S Y), mi_smul_right, mi_comm H]
    congr 2
    rw [← mi_self, normal_sa, normal_sa, normal_idem]
  have tot : matrixInner (signMatrix S + W) X = nuclearNorm M + ε * fn (normalProjection S H) ^ 2 := by
    rw [hXM, mi_add_right, mi_comm _ M, mi_comm _ H, mi_add_right, mi_add_right, mi_comm M, mi_comm M,
      mi_comm H, mi_comm H, i1, i2, i4, i5]
    ring
  have := mul_pos hε0 hf
  linarith

end
end DU
end Part16

section Part17

set_option autoImplicit false
open MatrixCompletion
open scoped BigOperators Classical
namespace GO
noncomputable section
open LOO
/-- the zero matrix is recovered from no observation constraints only if nothing competes -/
lemma unique_r0 {n : ℕ} {M : RealMatrix n n} (S : SVD M 0) (Ω : Obs n) : IsUniqueMinimizer Ω M :=
  DU.unique_of_good S Ω (good_r0 S Ω)

lemma success_of_all {n m : ℕ} (hm : m ≤ n * n) (M : RealMatrix n n)
    (h : ∀ Ω : Obs n, IsUniqueMinimizer Ω M) : successProb m M = 1 := by
  unfold successProb
  dsimp only
  rw [Finset.filter_true_of_mem (fun Ω _ => h Ω)]
  apply div_self
  rw [Finset.card_powersetCard]
  have : 0 < (Finset.univ : Finset (Fin n × Fin n)).card.choose m :=
    Nat.choose_pos (by simpa using hm)
  exact_mod_cast this.ne'

theorem goal_final :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ),
        CandesTao.Shared.StrongIncoherence S μ →
        m ≤ n * n →
        C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 1 / (n : ℝ) ^ 3 ≤ successProb m M := by
  obtain ⟨C, hC, h⟩ := cert_core
  refine ⟨C, hC, fun n r m M S μ hSI hm hCm => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    rw [success_of_all hm M (unique_r0 S)]
    have : (0:ℝ) ≤ 1 / (n:ℝ) ^ 3 := by positivity
    linarith
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · have := S.u_orthonormal ⟨0, hrpos⟩ ⟨0, hrpos⟩
      simp at this
    · have : 0 ≤ successProb m M := by unfold successProb; positivity
      norm_num
      exact this
  obtain ⟨h1, hm0, h2⟩ := h n r m M S μ hSI hm hCm hrpos hn
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast h1
  have hmR : (m:ℝ) ≤ (n:ℝ) ^ 2 := by rw [sq]; exact_mod_cast hm
  have hp1 : (m:ℝ) / (n:ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hmR
  have h3 : bernoulliEventProb ((m:ℝ) / (n:ℝ) ^ 2) (fun Ω => ¬ IsUniqueMinimizer Ω M)
      ≤ 30 / (n:ℝ) ^ 6 :=
    (g2_mono _ (by positivity) hp1 _ _ (fun Ω hu hg => hu (DU.unique_of_good S Ω hg))).trans h2
  have h4 := FX.fixed_of_bern n m hm0 hm M _ h3
  have h5 : ((n:ℝ) ^ 2 + 1) * (30 / (n:ℝ) ^ 6) ≤ 1 / (n:ℝ) ^ 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (1:ℝ) ≤ (n:ℝ) ^ 2 := one_le_pow₀ (by linarith)
    calc ((n:ℝ) ^ 2 + 1) * 30 * (n:ℝ) ^ 3 ≤ ((n:ℝ) ^ 2 + (n:ℝ) ^ 2) * 30 * (n:ℝ) ^ 3 := by gcongr
      _ = 60 * (n:ℝ) ^ 5 := by ring
      _ ≤ n * (n:ℝ) ^ 5 := by gcongr; linarith
      _ = 1 * (n:ℝ) ^ 6 := by ring
  linarith

end
end GO
end Part17


open MatrixCompletion

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n r m : ℕ) (M : RealMatrix n n) (S : SVD M r) (μ : ℝ),
        CandesTao.Shared.StrongIncoherence S μ →
        m ≤ n * n →
        C * μ ^ 4 * (n : ℝ) * (r : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) →
        1 - 1 / (n : ℝ) ^ 3 ≤ successProb m M :=
  GO.goal_final
