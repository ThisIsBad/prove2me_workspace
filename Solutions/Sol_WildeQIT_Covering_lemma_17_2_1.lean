import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_WildeQIT_iid
import Definitions.Def_WildeQIT_Covering_obfuscationError

open Matrix WildeQIT
open scoped ComplexOrder MatrixOrder

namespace CovAux
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_exp_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : cfc Real.exp A = NormedSpace.exp A :=
  CFC.real_exp_eq_normedSpace_exp (a := A) (ha := hA)

lemma continuous_expM : Continuous (fun A : Matrix n n ℂ => NormedSpace.exp A) :=
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  NormedSpace.exp_continuous

/-- Hilbert-Schmidt square -/
noncomputable def hs (M : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

omit [DecidableEq n] in
lemma hs_eq (M : Matrix n n ℂ) : (Mᴴ * M).trace = (hs M : ℂ) := by
  rw [Matrix.trace_mul_comm, hs, Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

omit [DecidableEq n] in
lemma hs_ct (M : Matrix n n ℂ) : hs Mᴴ = hs M := by
  unfold hs
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

omit [DecidableEq n] in
lemma cs_hs (M N : Matrix n n ℂ) : 2 * ‖(M * N).trace‖ ≤ hs M + hs N := by
  have h1 : ‖(M * N).trace‖ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖N j i‖ := by
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul_le _ _))
  have h2 : ∑ i, ∑ j, ‖M i j‖ * ‖N j i‖ ≤ ∑ i, ∑ j, (‖M i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (‖M i j‖ - ‖N j i‖)]
  have h3 : ∑ i, ∑ j, (‖M i j‖ ^ 2 + ‖N j i‖ ^ 2) / 2 = (hs M + hs N) / 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    unfold hs
    rw [Finset.sum_comm (f := fun i j => ‖N j i‖ ^ 2)]
  linarith

lemma trace_pow_comm (M N : Matrix n n ℂ) (k : ℕ) :
    ((M * N) ^ k).trace = ((N * M) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : ∀ k : ℕ, (M * N) ^ k * M = M * (N * M) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (M * N) ^ (k+1) * M = (M * N) * ((M * N) ^ k * M) := by rw [pow_succ', Matrix.mul_assoc]
          _ = M * (N * M) ^ (k+1) := by rw [ih, pow_succ']; simp only [Matrix.mul_assoc]
    rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- joint induction -/
lemma pow_two_trace (k : ℕ) :
    (∀ M : Matrix n n ℂ, ‖(M ^ 2 ^ (k+1)).trace‖ ≤ ‖((Mᴴ * M) ^ 2 ^ k).trace‖) ∧
    (∀ X Y : Matrix n n ℂ, X.IsHermitian → Y.IsHermitian →
      ‖((X * Y) ^ 2 ^ k).trace‖ ≤ ‖(X ^ 2 ^ k * Y ^ 2 ^ k).trace‖) := by
  induction k with
  | zero =>
    refine ⟨fun M => ?_, fun X Y _ _ => by simp⟩
    have h := cs_hs M M
    have h2 : ‖(Mᴴ * M).trace‖ = hs M := by
      rw [hs_eq, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    simp only [zero_add, pow_one, pow_zero, h2, pow_two]
    linarith
  | succ k ih =>
    obtain ⟨P, Q⟩ := ih
    refine ⟨fun M => ?_, fun X Y hX hY => ?_⟩
    · have hX : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
      have hY : (M * Mᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
      have e1 : M ^ 2 ^ (k+1+1) = (M * M) ^ 2 ^ (k+1) := by
        rw [← pow_two, ← pow_mul]; congr 1; ring
      have e2 : ((M * M)ᴴ * (M * M)) = Mᴴ * ((Mᴴ * M) * M) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have e3 : (((M * M)ᴴ * (M * M)) ^ 2 ^ k).trace = (((Mᴴ * M) * (M * Mᴴ)) ^ 2 ^ k).trace := by
        rw [e2, trace_pow_comm]; simp only [Matrix.mul_assoc]
      rw [e1]
      refine (P (M * M)).trans ?_
      rw [e3]
      refine (Q _ _ hX hY).trans ?_
      have hc := cs_hs ((Mᴴ * M) ^ 2 ^ k) ((M * Mᴴ) ^ 2 ^ k)
      have g1 : ∀ Z : Matrix n n ℂ, Z.IsHermitian → (Z ^ 2 ^ (k+1)).trace = (hs (Z ^ 2 ^ k) : ℂ) := by
        intro Z hZ
        rw [← hs_eq, (hZ.pow _).eq, ← pow_add]; congr 2; ring
      have g2 : hs ((M * Mᴴ) ^ 2 ^ k) = hs ((Mᴴ * M) ^ 2 ^ k) := by
        have := g1 _ hX
        rw [trace_pow_comm, g1 _ hY] at this
        exact_mod_cast this
      have hn : 0 ≤ hs ((Mᴴ * M) ^ 2 ^ k) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [g1 _ hX, Complex.norm_real, Real.norm_of_nonneg hn]
      rw [g2] at hc
      linarith
    · refine (P (X * Y)).trans ?_
      have e1 : (X * Y)ᴴ * (X * Y) = Y * (X ^ 2 * Y) := by
        rw [Matrix.conjTranspose_mul, hX.eq, hY.eq, pow_two]; simp only [Matrix.mul_assoc]
      have e2 : (((X * Y)ᴴ * (X * Y)) ^ 2 ^ k).trace = ((X ^ 2 * Y ^ 2) ^ 2 ^ k).trace := by
        rw [e1, trace_pow_comm, pow_two Y, Matrix.mul_assoc]
      rw [e2]
      refine (Q _ _ (hX.pow 2) (hY.pow 2)).trans (le_of_eq ?_)
      rw [← pow_mul, ← pow_mul]
      congr 4 <;> ring

lemma norm_exp_le' (C : Matrix n n ℂ) : ‖NormedSpace.exp C‖ ≤ Real.exp ‖C‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : NormedSpace.exp C = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact (Real.exp_pos _).le
  have h1 : NormedSpace.exp C = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • C ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) C
  have h2 : HasSum (fun k : ℕ => ‖C‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖C‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖C‖
  rw [h1]
  refine tsum_of_norm_bounded h2 fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le C k) (by positivity)

lemma pow_sub_pow_le {R : Type} [NormedRing R] [NormOneClass R] (S T : R) (c : ℝ) (hc : 1 ≤ c)
    (hS : ‖S‖ ≤ c) (hT : ‖T‖ ≤ c) (m : ℕ) : ‖S ^ m - T ^ m‖ ≤ m * ‖S - T‖ * c ^ m := by
  have hc0 : 0 ≤ c := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have e : S ^ (m+1) - T ^ (m+1) = S ^ m * (S - T) + (S ^ m - T ^ m) * T := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have a1 : ‖S ^ m * (S - T)‖ ≤ c ^ m * ‖S - T‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le S m).trans (pow_le_pow_left₀ (norm_nonneg _) hS m)) (norm_nonneg _))
    have a2 : ‖(S ^ m - T ^ m) * T‖ ≤ (m * ‖S - T‖ * c ^ m) * c :=
      (norm_mul_le _ _).trans (mul_le_mul ih hT (norm_nonneg _) (by positivity))
    have a3 : c ^ m * ‖S - T‖ ≤ c ^ m * c * ‖S - T‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc) (norm_nonneg _)
    rw [e, pow_succ]
    push_cast
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ c ^ m * c * ‖S - T‖ + (m * ‖S - T‖ * c ^ m) * c := by linarith
      _ = _ := by ring

open Filter Topology Asymptotics in
lemma lie_trotter [Nonempty n] (A B : Matrix n n ℂ) :
    Tendsto (fun m : ℕ => (NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hd : ∀ C : Matrix n n ℂ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • C)) C 0 := fun C => by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) C (0:ℝ)
    simpa using h
  let f : ℝ → Matrix n n ℂ := fun t =>
    NormedSpace.exp (t • A) * NormedSpace.exp (t • B) - NormedSpace.exp (t • (A + B))
  have hf : HasDerivAt f 0 0 := by
    have h := ((hd A).mul (hd B)).sub (hd (A + B))
    have h2 : A * NormedSpace.exp ((0:ℝ) • B) + NormedSpace.exp ((0:ℝ) • A) * B - (A + B) = 0 := by simp
    rw [h2] at h
    exact h
  have hf0 : f 0 = 0 := by simp [f]
  have hlo : f =o[𝓝 0] (fun t : ℝ => t) := by
    have h := hf.isLittleO
    simpa [hf0] using h
  have hinv : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo2 := hlo.comp_tendsto hinv
  let a := ‖A‖ + ‖B‖
  have ha : 0 ≤ a := by positivity
  have hnexp : ∀ C : Matrix n n ℂ, ‖NormedSpace.exp C‖ ≤ Real.exp ‖C‖ := norm_exp_le'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ m : ℕ in atTop,
      ‖(NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)) ^ m
        - NormedSpace.exp (A + B)‖ ≤ (‖f (1 / (m:ℝ))‖ / ‖1 / (m:ℝ)‖) * Real.exp a := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hT : NormedSpace.exp (A + B) = (NormedSpace.exp ((1 / (m:ℝ)) • (A + B))) ^ m := by
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [mul_one_div_cancel hm'.ne', one_smul]
    have hc : 1 ≤ Real.exp (1 / (m:ℝ) * a) := Real.one_le_exp (by positivity)
    have hns : ∀ C : Matrix n n ℂ, ‖(1 / (m:ℝ)) • C‖ = 1 / (m:ℝ) * ‖C‖ := fun C => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hS1 : ‖NormedSpace.exp ((1 / (m:ℝ)) • A) * NormedSpace.exp ((1 / (m:ℝ)) • B)‖ ≤
        Real.exp (1 / (m:ℝ) * a) := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul (hnexp _) (hnexp _) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, hns, hns, ← mul_add]
    have hT1 : ‖NormedSpace.exp ((1 / (m:ℝ)) • (A + B))‖ ≤ Real.exp (1 / (m:ℝ) * a) := by
      refine (hnexp _).trans (Real.exp_le_exp.mpr ?_)
      rw [hns]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have h := pow_sub_pow_le _ _ _ hc hS1 hT1 m
    rw [← hT, ← Real.exp_nat_mul] at h
    refine h.trans (le_of_eq ?_)
    have e1 : (m:ℝ) * (1 / m * a) = a := by field_simp
    rw [e1, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / m)]
    simp only [f]
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have h := (hlo2.norm_norm.tendsto_div_nhds_zero).mul_const (Real.exp a)
  simpa using h

lemma golden_thompson {A H : Matrix n n ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) :
    (NormedSpace.exp (A + H)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp H).trace.re := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hct : Continuous (fun M : Matrix n n ℂ => ‖M.trace‖) := (continuous_id.matrix_trace).norm
  have hsub : Filter.Tendsto (fun k : ℕ => 2 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlim := (hct.tendsto _).comp ((lie_trotter A H).comp hsub)
  have hhs : ∀ (t : ℝ) {C : Matrix n n ℂ}, C.IsHermitian → (NormedSpace.exp (t • C)).IsHermitian :=
    fun t C hC => (hC.smul (IsSelfAdjoint.all t)).exp
  have hb : ‖(NormedSpace.exp (A + H)).trace‖ ≤ ‖(NormedSpace.exp A * NormedSpace.exp H).trace‖ := by
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k => ?_)
    simp only [Function.comp]
    refine ((pow_two_trace k).2 _ _ (hhs _ hA) (hhs _ hH)).trans (le_of_eq ?_)
    have e : ∀ C : Matrix n n ℂ, NormedSpace.exp ((1 / ((2 ^ k : ℕ) : ℝ)) • C) ^ 2 ^ k = NormedSpace.exp C := by
      intro C
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel, one_smul]
      positivity
    rw [e, e]
  have hexp2 : ∀ {C : Matrix n n ℂ}, C.IsHermitian →
      ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * R = NormedSpace.exp C := fun {C} hC => by
    refine ⟨NormedSpace.exp ((1/2 : ℝ) • C), hhs _ hC, ?_⟩
    rw [← pow_two, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨R, hR, hRR⟩ := hexp2 hA
  obtain ⟨S, hS, hSS⟩ := hexp2 hH
  have hpos : (NormedSpace.exp A * NormedSpace.exp H).trace = (hs (S * R) : ℂ) := by
    rw [← hs_eq, Matrix.conjTranspose_mul, hR.eq, hS.eq, ← hRR, ← hSS]
    rw [Matrix.trace_mul_comm (R * S), Matrix.trace_mul_comm (R * R)]
    calc (S * S * (R * R)).trace = (S * (S * R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * R * R * S).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  refine (Complex.re_le_norm _).trans (hb.trans (le_of_eq ?_))
  rw [hpos, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma exp_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) : (NormedSpace.exp A).IsHermitian :=
  hA.exp

lemma exp_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ NormedSpace.exp A := by
  rw [← cfc_exp_eq hA]
  exact cfc_nonneg fun x _ => (Real.exp_pos x).le

lemma trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

lemma one_le_trace_exp {S : Matrix n n ℂ} (hS : S.IsHermitian) (h : ¬ (-S).PosSemidef) :
    1 ≤ (NormedSpace.exp S).trace.re := by
  rw [← cfc_exp_eq hS, trace_cfc hS]
  by_contra hlt
  push Not at hlt
  apply h
  have hev : ∀ i, hS.eigenvalues i ≤ 0 := by
    intro i
    by_contra hi
    push Not at hi
    have h1 := Finset.single_le_sum (f := fun i => Real.exp (hS.eigenvalues i))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have h2 := Real.one_le_exp hi.le
    linarith
  rw [← Matrix.nonneg_iff_posSemidef]
  have hneg : -S = cfc (fun x : ℝ => -x) S := by
    exact (cfc_neg_id (R := ℝ) (a := S) (ha := hS)).symm
  rw [hneg]
  refine cfc_nonneg fun x hx => ?_
  rw [hS.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  linarith [hev i]

lemma re_nonneg_of_psd {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ A.trace.re := by
  have := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma trace_mono {A B σ : Matrix n n ℂ} (hAB : A ≤ B) (hσ : 0 ≤ σ) :
    (A * σ).trace.re ≤ (B * σ).trace.re := by
  set r := CFC.sqrt σ
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)
  have hrr : r * r = σ := CFC.sqrt_mul_sqrt_self σ hσ
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hAB) r
  rw [hr.star_eq] at h
  have h2 := re_nonneg_of_psd h
  have e : (r * (B - A) * r).trace = (B * σ).trace - (A * σ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hrr, Matrix.sub_mul, trace_sub]
  rw [e, Complex.sub_re] at h2
  linarith

lemma trace_nonneg_mul {A σ : Matrix n n ℂ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) : 0 ≤ (A * σ).trace.re := by
  have := trace_mono hA hσ
  simpa using this

lemma proj_nonneg {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : 0 ≤ Q := by
  have h := star_mul_self_nonneg Q
  rwa [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq] at h

lemma proj_le_one {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : Q ≤ 1 := by
  have h := star_mul_self_nonneg (1 - Q)
  have hs : star (1 - Q) = 1 - Q := (IsSelfAdjoint.one _).sub hQ.isSelfAdjoint
  have hi : Q * Q = Q := hQ.isIdempotentElem.eq
  rw [hs] at h
  have e : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hi]; abel
  rw [e] at h
  exact sub_nonneg.mp h


lemma smul_nn {A : Matrix n n ℂ} (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t • A := by
  rw [Matrix.nonneg_iff_posSemidef] at hA ⊢
  exact hA.smul ht

lemma smul_mono {A B : Matrix n n ℂ} (h : A ≤ B) {t : ℝ} (ht : 0 ≤ t) : t • A ≤ t • B := by
  have := smul_nn (sub_nonneg.mpr h) ht
  rw [smul_sub] at this
  exact sub_nonneg.mp this

lemma tr_smul (t : ℝ) (A : Matrix n n ℂ) : (t • A).trace.re = t * A.trace.re := by
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

lemma tr_mono {A B : Matrix n n ℂ} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have := re_nonneg_of_psd (sub_nonneg.mpr h)
  rw [trace_sub, Complex.sub_re] at this
  linarith

/-- `-B ≤ A ≤ B` for some `B` of trace at most `t`. -/
def Dom (A : Matrix n n ℂ) (t : ℝ) : Prop := ∃ B, -B ≤ A ∧ A ≤ B ∧ B.trace.re ≤ t

lemma Dom.add {A B : Matrix n n ℂ} {s t : ℝ} (hA : Dom A s) (hB : Dom B t) : Dom (A + B) (s + t) := by
  obtain ⟨C, h1, h2, h3⟩ := hA
  obtain ⟨E, g1, g2, g3⟩ := hB
  refine ⟨C + E, ?_, add_le_add h2 g2, ?_⟩
  · rw [neg_add]; exact add_le_add h1 g1
  · rw [trace_add, Complex.add_re]; linarith

lemma Dom.neg {A : Matrix n n ℂ} {s : ℝ} (hA : Dom A s) : Dom (-A) s := by
  obtain ⟨C, h1, h2, h3⟩ := hA
  exact ⟨C, neg_le_neg h2, by simpa using neg_le_neg h1, h3⟩

lemma Dom.of_nonneg {A : Matrix n n ℂ} {s : ℝ} (hA : 0 ≤ A) (h : A.trace.re ≤ s) : Dom A s :=
  ⟨A, (neg_nonpos.mpr hA).trans hA, le_rfl, h⟩

lemma dom_sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (A : ι → Matrix n n ℂ)
    (t : ℝ) (h : ∀ i, Dom (A i) t) : Dom (∑ i ∈ s, w i • A i) ((∑ i ∈ s, w i) * t) := by
  choose B h1 h2 h3 using h
  refine ⟨∑ i ∈ s, w i • B i, ?_, Finset.sum_le_sum fun i _ => smul_mono (h2 i) (hw i), ?_⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_neg]
    exact smul_mono (h1 i) (hw i)
  · rw [trace_sum, Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tr_smul]
    exact mul_le_mul_of_nonneg_left (h3 i) (hw i)

lemma conj_mono {m : Type} [Fintype m] [DecidableEq m] {A B : Matrix n n ℂ} (h : A ≤ B)
    (C : Matrix n m ℂ) : Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at h ⊢
  have := h.conjTranspose_mul_mul_same C
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

lemma Dom.conj {A P : Matrix n n ℂ} {s : ℝ} (hA : Dom A s) (hP : IsStarProjection P) :
    Dom (P * A * P) s := by
  obtain ⟨C, h1, h2, h3⟩ := hA
  have hs : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have k1 := conj_mono h1 P
  have k2 := conj_mono h2 P
  rw [hs] at k1 k2
  refine ⟨P * C * P, by simpa using k1, k2, le_trans ?_ h3⟩
  have hC : 0 ≤ C := by
    have h := add_le_add h1 h2
    have h' : 0 ≤ (1/2 : ℝ) • ((A + C) - (-C + A)) := smul_nn (sub_nonneg.mpr h) (by norm_num)
    have e : (1/2 : ℝ) • ((A + C) - (-C + A)) = C := by
      have : (A + C) - (-C + A) = (2:ℝ) • C := by rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rwa [e] at h'
  have e : (P * C * P).trace = (P * C).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  rw [e]
  simpa using trace_mono (proj_le_one hP) hC

lemma traceNorm_le_of_dom {A : Matrix n n ℂ} (hA : A.IsHermitian) {s : ℝ} (h : Dom A s) :
    traceNorm A ≤ s := by
  obtain ⟨B, h1, h2, h3⟩ := h
  have e1 : traceNorm A = ∑ i, ‖hA.eigenvalues i‖ := by
    rw [← trace_cfc hA (fun x => ‖x‖), ← CFC.abs_eq_cfc_norm A hA]
    rfl
  rw [e1]
  refine le_trans ?_ h3
  set U : Matrix n n ℂ := hA.eigenvectorUnitary.1 with hU
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hsp : Uᴴ * A * U = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.star_eq_conjTranspose] at this
    conv_lhs => rw [this]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
    rfl
  have k1 := conj_mono h1 U
  have k2 := conj_mono h2 U
  rw [hsp] at k1 k2
  have e2 : B.trace = (Uᴴ * B * U).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [e2, Matrix.trace, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have d1 := (Complex.le_def.mp ((Matrix.le_iff.mp k1).diag_nonneg (i := i))).1
  have d2 := (Complex.le_def.mp ((Matrix.le_iff.mp k2).diag_nonneg (i := i))).1
  simp at d1 d2
  rw [Real.norm_eq_abs, abs_le, Matrix.diag_apply]
  constructor <;> linarith

lemma dom_gentle {ξ Q : Matrix n n ℂ} (hξ : 0 ≤ ξ) (hQ : IsStarProjection Q) (h1 : ξ.trace.re ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (h2 : ξ.trace.re - (Q * ξ * Q).trace.re ≤ δ) :
    Dom (ξ - Q * ξ * Q) (2 * Real.sqrt δ + δ) := by
  set s := Real.sqrt δ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hδ
  have hss : s * s = δ := Real.mul_self_sqrt hδ.le
  set R : Matrix n n ℂ := 1 - Q with hR
  have hQs : Qᴴ = Q := hQ.isSelfAdjoint.star_eq
  have hQi : Q * Q = Q := hQ.isIdempotentElem.eq
  have hRs : Rᴴ = R := by rw [hR, conjTranspose_sub, hQs, conjTranspose_one]
  have hRi : R * R = R := by
    rw [hR]
    calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hQi]; abel
  -- the two squares
  have sq : ∀ u : ℝ, u * u = 1 → 0 ≤ s • (Q * ξ * Q) + s⁻¹ • (R * ξ * R) + u • (Q * ξ * R + R * ξ * Q) := by
    intro u hu
    have h := conj_mono hξ (s • Q + u • R)
    rw [Matrix.mul_zero, Matrix.zero_mul] at h
    have h' := smul_nn h (inv_nonneg.mpr hs0.le)
    have e : s⁻¹ • ((s • Q + u • R)ᴴ * ξ * (s • Q + u • R)) =
        s • (Q * ξ * Q) + s⁻¹ • (R * ξ * R) + u • (Q * ξ * R + R * ξ * Q) := by
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hQs, hRs]
      simp only [star_trivial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      rw [hu, mul_one]
      have a1 : s⁻¹ * (s * s) = s := by field_simp
      have a2 : s⁻¹ * (u * s) = u := by field_simp
      have a3 : s⁻¹ * (s * u) = u := by field_simp
      rw [a1, a2, a3]; abel
    rwa [e] at h'
  have hRR : 0 ≤ R * ξ * R := by
    have h := conj_mono hξ R
    rw [hRs] at h; simpa using h
  have hdec : ξ - Q * ξ * Q = (Q * ξ * R + R * ξ * Q) + R * ξ * R := by
    rw [hR]; noncomm_ring
  have ht : (R * ξ * R).trace.re = ξ.trace.re - (Q * ξ * Q).trace.re := by
    have e1 : (R * ξ * R).trace = (R * ξ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hRi]
    have e2 : (Q * ξ * Q).trace = (Q * ξ).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hQi]
    rw [e1, e2, hR, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
  refine ⟨s • (Q * ξ * Q) + s⁻¹ • (R * ξ * R) + R * ξ * R, ?_, ?_, ?_⟩
  · have h := sq 1 (by norm_num)
    rw [one_smul] at h
    rw [hdec, ← sub_nonneg]
    have := add_nonneg h (add_nonneg hRR hRR)
    convert this using 1; abel
  · have h := sq (-1) (by norm_num)
    rw [neg_one_smul] at h
    rw [hdec, ← sub_nonneg]
    convert h using 1; abel
  · rw [trace_add, trace_add, Complex.add_re, Complex.add_re, tr_smul, tr_smul]
    have hR0 := re_nonneg_of_psd hRR
    have b1 : (Q * ξ * Q).trace.re ≤ 1 := by linarith
    have b2 : (R * ξ * R).trace.re ≤ δ := by linarith
    have b3 : s⁻¹ * (R * ξ * R).trace.re ≤ s⁻¹ * δ := mul_le_mul_of_nonneg_left b2 (by positivity)
    have b4 : s⁻¹ * δ = s := by rw [← hss]; field_simp
    nlinarith

end CovAux

namespace CovAux
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

lemma iid_trace {𝒳 : Type} [Fintype 𝒳] (p : FinDist 𝒳) (y : 𝒳 → Matrix n n ℂ)
    (hy : ∀ x, (y x).IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∑ x, p.prob x • NormedSpace.exp (y x) ≤ β • (1 : Matrix n n ℂ)) (K : ℕ) :
    ∑ c : Fin K → 𝒳, (p.iid K).prob c * (NormedSpace.exp (∑ i, y (c i))).trace.re
      ≤ β ^ K * Fintype.card n := by
  induction K with
  | zero => simp [FinDist.iid_prob]
  | succ K ih =>
    rw [← (Fin.consEquiv (fun _ => 𝒳)).sum_comp, Fintype.sum_prod_type_right]
    have step : ∀ c : Fin K → 𝒳, ∑ x, (p.iid (K+1)).prob (Fin.cons x c) *
        (NormedSpace.exp (∑ i, y ((Fin.cons x c : Fin (K+1) → 𝒳) i))).trace.re ≤
        β * ((p.iid K).prob c * (NormedSpace.exp (∑ i, y (c i))).trace.re) := by
      intro c
      have hS : (∑ i, y (c i)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun k _ => hy (c k)
      set S := ∑ i, y (c i) with hSdef
      have e1 : ∀ x, (p.iid (K+1)).prob (Fin.cons x c) = p.prob x * (p.iid K).prob c := by
        intro x; simp [FinDist.iid_prob, Fin.prod_univ_succ]
      have e2 : ∀ x, ∑ i, y ((Fin.cons x c : Fin (K+1) → 𝒳) i) = y x + S := by
        intro x; simp [Fin.sum_univ_succ, hSdef]
      have g : ∑ x, p.prob x * (NormedSpace.exp (y x + S)).trace.re ≤
          β * (NormedSpace.exp S).trace.re := by
        calc _ ≤ ∑ x, p.prob x * (NormedSpace.exp (y x) * NormedSpace.exp S).trace.re :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (golden_thompson (hy x) hS) (p.nonneg x)
          _ = ((∑ x, p.prob x • NormedSpace.exp (y x)) * NormedSpace.exp S).trace.re := by
              rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Matrix.smul_mul, tr_smul]
          _ ≤ ((β • (1 : Matrix n n ℂ)) * NormedSpace.exp S).trace.re :=
              trace_mono h (exp_nonneg hS)
          _ = _ := by rw [Matrix.smul_mul, Matrix.one_mul, tr_smul]
      calc _ = (p.iid K).prob c * ∑ x, p.prob x * (NormedSpace.exp (y x + S)).trace.re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [e1, e2]; ring
        _ ≤ (p.iid K).prob c * (β * (NormedSpace.exp S).trace.re) :=
            mul_le_mul_of_nonneg_left g ((p.iid K).nonneg c)
        _ = _ := by ring
    calc _ ≤ ∑ c : Fin K → 𝒳, β * ((p.iid K).prob c * (NormedSpace.exp (∑ i, y (c i))).trace.re) :=
          Finset.sum_le_sum fun c _ => step c
      _ = β * ∑ c : Fin K → 𝒳, ((p.iid K).prob c * (NormedSpace.exp (∑ i, y (c i))).trace.re) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ β * (β ^ K * Fintype.card n) := mul_le_mul_of_nonneg_left ih hβ
      _ = _ := by ring

lemma tail_bound {𝒳 : Type} [Fintype 𝒳] (p : FinDist 𝒳) (y : 𝒳 → Matrix n n ℂ)
    (hy : ∀ x, (y x).IsHermitian) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∑ x, p.prob x • NormedSpace.exp (y x) ≤ β • (1 : Matrix n n ℂ)) (K : ℕ)
    (S : Finset (Fin K → 𝒳)) (hS : ∀ c ∈ S, ¬ (-(∑ i, y (c i))).PosSemidef) :
    (p.iid K).probOf S ≤ β ^ K * Fintype.card n := by
  refine le_trans ?_ (iid_trace p y hy hβ h K)
  have hh : ∀ c : Fin K → 𝒳, (∑ i, y (c i)).IsHermitian := fun c => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => hy (c k)
  unfold FinDist.probOf
  calc ∑ c ∈ S, (p.iid K).prob c
      ≤ ∑ c ∈ S, (p.iid K).prob c * (NormedSpace.exp (∑ i, y (c i))).trace.re :=
        Finset.sum_le_sum fun c hc => le_mul_of_one_le_right ((p.iid K).nonneg c)
          (one_le_trace_exp (hh c) (hS c hc))
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun c =>
        mul_nonneg ((p.iid K).nonneg c) (re_nonneg_of_psd (exp_nonneg (hh c)))

lemma exp_affine_le {Z : Matrix n n ℂ} (h0 : 0 ≤ Z) (h1 : Z ≤ 1) (t s : ℝ) :
    NormedSpace.exp (t • Z - s • (1 : Matrix n n ℂ)) ≤
      Real.exp (-s) • (1 : Matrix n n ℂ) + (Real.exp (-s) * (Real.exp t - 1)) • Z := by
  have hZ : IsSelfAdjoint Z := IsSelfAdjoint.of_nonneg h0
  have hsp : ∀ x ∈ spectrum ℝ Z, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨spectrum_nonneg_of_nonneg h0 hx, ?_⟩
    have h1' : Z ≤ algebraMap ℝ _ (1:ℝ) := by rwa [map_one]
    exact (le_algebraMap_iff_spectrum_le (R := ℝ) (a := Z) (ha := hZ)).mp h1' x hx
  have e0 : cfc (fun x : ℝ => x) Z = Z := cfc_id' ℝ Z
  have e1 : t • Z - s • (1 : Matrix n n ℂ) = cfc (fun x : ℝ => t * x - s) Z := by
    rw [cfc_sub (fun x : ℝ => t * x) (fun _ => s) Z, cfc_const_mul t (fun x : ℝ => x) Z, e0,
      cfc_const s Z, Algebra.algebraMap_eq_smul_one]
  have e2 : Real.exp (-s) • (1 : Matrix n n ℂ) + (Real.exp (-s) * (Real.exp t - 1)) • Z =
      cfc (fun x : ℝ => Real.exp (-s) + (Real.exp (-s) * (Real.exp t - 1)) * x) Z := by
    rw [cfc_add (a := Z) (fun _ => Real.exp (-s)) (fun x : ℝ => (Real.exp (-s) * (Real.exp t - 1)) * x),
      cfc_const_mul _ (fun x : ℝ => x) Z, e0, cfc_const _ Z, Algebra.algebraMap_eq_smul_one]
  have hH : (t • Z - s • (1 : Matrix n n ℂ)).IsHermitian := by
    rw [e1]; exact cfc_predicate _ Z
  rw [← cfc_exp_eq hH, e2, e1, ← cfc_comp' Real.exp (fun x : ℝ => t * x - s) Z]
  refine cfc_mono fun x hx => ?_
  obtain ⟨hx0, hx1⟩ := hsp x hx
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ t) (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have e3 : Real.exp (t * x - s) = Real.exp (-s) * Real.exp (x * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e3]
  nlinarith [Real.exp_pos (-s)]

lemma smul_mono_left {A : Matrix n n ℂ} (hA : 0 ≤ A) {s t : ℝ} (h : s ≤ t) : s • A ≤ t • A := by
  have := smul_nn hA (sub_nonneg.mpr h)
  rw [sub_smul] at this
  exact sub_nonneg.mp this

lemma one_nn : (0 : Matrix n n ℂ) ≤ 1 := Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one

lemma tail_Z {𝒳 : Type} [Fintype 𝒳] (p : FinDist 𝒳) (Z : 𝒳 → Matrix n n ℂ)
    (h0 : ∀ x, 0 ≤ Z x) (h1 : ∀ x, Z x ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hmean : ∑ x, p.prob x • Z x = a • (1 : Matrix n n ℂ)) {t s g : ℝ} (ht : |t| ≤ 1)
    (hg : a * (t + t ^ 2) - s ≤ -g) (K : ℕ) (S : Finset (Fin K → 𝒳))
    (hS : ∀ c ∈ S, ¬ (0 : Matrix n n ℂ) ≤ ∑ i, (s • (1 : Matrix n n ℂ) - t • Z (c i))) :
    (p.iid K).probOf S ≤ Real.exp (-g * K) * Fintype.card n := by
  have hy : ∀ x, (t • Z x - s • (1 : Matrix n n ℂ)).IsHermitian := fun x =>
    ((IsSelfAdjoint.all t).smul (IsSelfAdjoint.of_nonneg (h0 x))).sub
      ((IsSelfAdjoint.all s).smul (IsSelfAdjoint.one _))
  have hb : ∑ x, p.prob x • NormedSpace.exp (t • Z x - s • (1 : Matrix n n ℂ)) ≤
      Real.exp (-g) • (1 : Matrix n n ℂ) := by
    calc _ ≤ ∑ x, p.prob x • (Real.exp (-s) • (1 : Matrix n n ℂ) +
            (Real.exp (-s) * (Real.exp t - 1)) • Z x) :=
          Finset.sum_le_sum fun x _ => smul_mono (exp_affine_le (h0 x) (h1 x) t s) (p.nonneg x)
      _ = (Real.exp (-s) * (1 + (Real.exp t - 1) * a)) • (1 : Matrix n n ℂ) := by
          have k1 : ∀ x, p.prob x • (Real.exp (-s) • (1 : Matrix n n ℂ) +
              (Real.exp (-s) * (Real.exp t - 1)) • Z x) = p.prob x • (Real.exp (-s) • (1 : Matrix n n ℂ)) +
              (Real.exp (-s) * (Real.exp t - 1)) • (p.prob x • Z x) := fun x => by
            rw [smul_add, smul_comm (p.prob x) (Real.exp (-s) * (Real.exp t - 1)) (Z x)]
          rw [Finset.sum_congr rfl fun x _ => k1 x, Finset.sum_add_distrib, ← Finset.sum_smul,
            ← Finset.smul_sum, hmean, p.sum_eq_one, one_smul, smul_smul, ← add_smul]
          congr 1; ring
      _ ≤ _ := by
          refine smul_mono_left one_nn ?_
          have k1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
          have k2 : (Real.exp t - 1) * a ≤ a * (t + t ^ 2) := by nlinarith
          have k3 : 1 + (Real.exp t - 1) * a ≤ Real.exp (a * (t + t ^ 2)) := by
            have := Real.add_one_le_exp (a * (t + t ^ 2)); linarith
          calc _ ≤ Real.exp (-s) * Real.exp (a * (t + t ^ 2)) :=
                mul_le_mul_of_nonneg_left k3 (Real.exp_pos _).le
            _ = Real.exp (-s + a * (t + t ^ 2)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have h := tail_bound p _ hy (Real.exp_pos (-g)).le hb K S (fun c hc hn => hS c hc ?_)
  · rwa [← Real.exp_nat_mul, mul_comm (K:ℝ)] at h
  · rw [← Finset.sum_neg_distrib] at hn
    simp only [neg_sub] at hn
    exact Matrix.nonneg_iff_posSemidef.mpr hn

/-- real diagonal matrix -/
noncomputable def dg (f : n → ℝ) : Matrix n n ℂ := Matrix.diagonal fun i => (f i : ℂ)

lemma dg_mul (f g : n → ℝ) : dg f * dg g = dg fun i => f i * g i := by
  unfold dg; rw [Matrix.diagonal_mul_diagonal]; simp

omit [Fintype n] in
lemma dg_ct (f : n → ℝ) : (dg f)ᴴ = dg f := by
  unfold dg; rw [Matrix.diagonal_conjTranspose]; congr 1; funext i; simp

omit [Fintype n] in
lemma dg_one : dg (fun _ : n => (1:ℝ)) = 1 := by unfold dg; simp

omit [Fintype n] in
lemma dg_smul (t : ℝ) (f : n → ℝ) : t • dg f = dg fun i => t * f i := by
  unfold dg; ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [Fintype n] in
lemma dg_sub (f g : n → ℝ) : dg f - dg g = dg fun i => f i - g i := by
  unfold dg; rw [Matrix.diagonal_sub]; simp

lemma dg_nonneg {f : n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ dg f := by
  rw [Matrix.nonneg_iff_posSemidef]
  exact Matrix.PosSemidef.diagonal fun i => by
    show (0:ℂ) ≤ (f i : ℂ); exact_mod_cast h i

lemma dg_mono {f g : n → ℝ} (h : ∀ i, f i ≤ g i) : dg f ≤ dg g := by
  rw [← sub_nonneg, dg_sub]; exact dg_nonneg fun i => sub_nonneg.mpr (h i)

lemma dg_trace (f : n → ℝ) : (dg f).trace.re = ∑ i, f i := by
  unfold dg; rw [Matrix.trace_diagonal, Complex.re_sum]; simp

open Classical in
lemma chernoff {𝒳 : Type} [Fintype 𝒳] (p : FinDist 𝒳) (X : 𝒳 → Matrix n n ℂ) (l : n → ℝ)
    {b r η : ℝ} (hb : 0 < b) (hr : 0 < r) (hl : ∀ i, r ≤ l i) (h0 : ∀ x, 0 ≤ X x)
    (h1 : ∀ x, X x ≤ b • (1 : Matrix n n ℂ)) (hmean : ∑ x, p.prob x • X x = dg l)
    (hη : 0 < η) (hη1 : η < 1) (K : ℕ) (S : Finset (Fin K → 𝒳))
    (hS : ∀ c ∈ S, ¬ ((K * (1 - η)) • dg l ≤ ∑ i, X (c i) ∧ ∑ i, X (c i) ≤ (K * (1 + η)) • dg l)) :
    (p.iid K).probOf S ≤ 2 * Fintype.card n * Real.exp (-(r / b * η ^ 2 / 4) * K) := by
  have hl0 : ∀ i, 0 < l i := fun i => lt_of_lt_of_le hr (hl i)
  set w : n → ℝ := fun i => Real.sqrt (r / (b * l i)) with hw
  set v : n → ℝ := fun i => Real.sqrt (b * l i / r) with hv
  have hww : ∀ i, w i * w i = r / (b * l i) := fun i =>
    Real.mul_self_sqrt (by have := hl0 i; positivity)
  have hvv : ∀ i, v i * v i = b * l i / r := fun i =>
    Real.mul_self_sqrt (by have := hl0 i; positivity)
  have hvw : ∀ i, w i * v i = 1 := fun i => by
    rw [hw, hv]; simp only
    rw [← Real.sqrt_mul (by have := hl0 i; positivity)]
    have : r / (b * l i) * (b * l i / r) = 1 := by have := hl0 i; field_simp
    rw [this, Real.sqrt_one]
  set Z : 𝒳 → Matrix n n ℂ := fun x => dg w * X x * dg w with hZ
  have cj : ∀ {A B : Matrix n n ℂ} (f : n → ℝ), A ≤ B → dg f * A * dg f ≤ dg f * B * dg f := by
    intro A B f h
    have := conj_mono h (dg f)
    rwa [dg_ct] at this
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => by simpa using cj w (h0 x)
  have hZ1 : ∀ x, Z x ≤ 1 := fun x => by
    refine (cj w (h1 x)).trans ?_
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, dg_mul, dg_smul, ← dg_one]
    refine dg_mono fun i => ?_
    rw [hww]
    have : b * (r / (b * l i)) = r / l i := by have := hl0 i; field_simp
    rw [this, div_le_one (hl0 i)]; exact hl i
  have hm : ∑ x, p.prob x • Z x = (r / b) • (1 : Matrix n n ℂ) := by
    have : ∑ x, p.prob x • Z x = dg w * (∑ x, p.prob x • X x) * dg w := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [this, hmean, dg_mul, dg_mul, ← dg_one, dg_smul]
    congr 1; funext i
    have h2 : w i * l i * w i = (w i * w i) * l i := by ring
    rw [h2, hww]; have := hl0 i; field_simp
  have hsumZ : ∀ c : Fin K → 𝒳, dg v * (∑ i, Z (c i)) * dg v = ∑ i, X (c i) := by
    intro c
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k1 : dg v * dg w = 1 := by
      rw [dg_mul, ← dg_one]; congr 1; funext i; rw [mul_comm]; exact hvw i
    have k2 : dg w * dg v = 1 := by
      rw [dg_mul, ← dg_one]; congr 1; funext i; exact hvw i
    calc dg v * (dg w * X (c i) * dg w) * dg v = (dg v * dg w) * X (c i) * (dg w * dg v) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [k1, k2, Matrix.one_mul, Matrix.mul_one]
  have hvone : ∀ t : ℝ, dg v * ((t * (r / b)) • (1 : Matrix n n ℂ)) * dg v = t • dg l := by
    intro t
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, dg_mul, dg_smul, dg_smul]
    congr 1; funext i; rw [hvv]; field_simp
  have ha : 0 ≤ r / b := by positivity
  have hsum : ∀ (s t : ℝ) (c : Fin K → 𝒳), ∑ i, (s • (1 : Matrix n n ℂ) - t • Z (c i)) =
      (K * s) • (1 : Matrix n n ℂ) - t • ∑ i, Z (c i) := by
    intro s t c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Finset.smul_sum]
  have hscale : ∀ {t : ℝ} {A B : Matrix n n ℂ}, 0 < t → t • A ≤ t • B → A ≤ B := by
    intro t A B ht h
    have := smul_mono h (inv_nonneg.mpr ht.le)
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, one_smul] at this
  have up := tail_Z p Z hZ0 hZ1 ha hm (t := η / 2) (s := η / 2 * (r / b) * (1 + η))
    (g := r / b * η ^ 2 / 4) (by rw [abs_le]; constructor <;> linarith) (by apply le_of_eq; ring) K
    (S.filter fun c => ¬ ∑ i, X (c i) ≤ (K * (1 + η)) • dg l) (by
      intro c hc hn
      refine (Finset.mem_filter.mp hc).2 ?_
      rw [hsum] at hn
      have h2 : (η / 2) • ∑ i, Z (c i) ≤ (η / 2) • ((K * (1 + η) * (r / b)) • (1 : Matrix n n ℂ)) := by
        rw [smul_smul]
        have : (η / 2 * (K * (1 + η) * (r / b))) = K * (η / 2 * (r / b) * (1 + η)) := by ring
        rw [this]; exact sub_nonneg.mp hn
      have h3 := cj v (hscale (by linarith) h2)
      rwa [hsumZ, hvone] at h3)
  have lo := tail_Z p Z hZ0 hZ1 ha hm (t := -(η / 2)) (s := -(η / 2 * (r / b) * (1 - η)))
    (g := r / b * η ^ 2 / 4) (by rw [abs_le]; constructor <;> linarith) (by apply le_of_eq; ring) K
    (S.filter fun c => ¬ (K * (1 - η)) • dg l ≤ ∑ i, X (c i)) (by
      intro c hc hn
      refine (Finset.mem_filter.mp hc).2 ?_
      rw [hsum] at hn
      have h2 : (η / 2) • ((K * (1 - η) * (r / b)) • (1 : Matrix n n ℂ)) ≤ (η / 2) • ∑ i, Z (c i) := by
        rw [smul_smul, ← sub_nonneg]
        convert hn using 1
        rw [neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm, ← neg_smul]
        congr 2; ring
      have h3 := cj v (hscale (by linarith) h2)
      rwa [hsumZ, hvone] at h3)
  have hcov : S ⊆ (S.filter fun c => ¬ ∑ i, X (c i) ≤ (K * (1 + η)) • dg l) ∪
      (S.filter fun c => ¬ (K * (1 - η)) • dg l ≤ ∑ i, X (c i)) := by
    intro c hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have := hS c hc
    tauto
  have hun : ∀ A B : Finset (Fin K → 𝒳), (p.iid K).probOf (A ∪ B) ≤ (p.iid K).probOf A + (p.iid K).probOf B := by
    intro A B
    unfold FinDist.probOf
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => (p.iid K).nonneg c)
  have hu := (Finset.sum_le_sum_of_subset_of_nonneg hcov
    (fun c _ _ => (p.iid K).nonneg c)).trans (hun _ _)
  refine (hu.trans (add_le_add up lo)).trans (le_of_eq (by ring))

lemma spectral_cut (ξ P : Matrix n n ℂ) (hξ : 0 ≤ ξ) (hP : IsStarProjection P) (hPξ : P * ξ = ξ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (V : Matrix n m ℂ) (l : m → ℝ),
      Vᴴ * V = 1 ∧ Vᴴ * ξ * V = dg l ∧ (∀ i, θ ≤ l i) ∧ (Fintype.card m : ℝ) ≤ P.trace.re ∧
      ξ.trace.re - θ * P.trace.re ≤ ∑ i, l i := by
  classical
  have hA : ξ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hξ).1
  have hl0 : ∀ i, 0 ≤ hA.eigenvalues i := (Matrix.nonneg_iff_posSemidef.mp hξ).eigenvalues_nonneg
  set U : Matrix n n ℂ := hA.eigenvectorUnitary.1 with hU
  have hU1 : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU2 : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hsp : Uᴴ * ξ * U = dg hA.eigenvalues := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.star_eq_conjTranspose] at this
    conv_lhs => rw [this]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1, Matrix.mul_one]
    rfl
  set Q := Uᴴ * P * U with hQ
  have hQ0 : 0 ≤ Q := by simpa using conj_mono (proj_nonneg hP) U
  have hQd : ∀ i, 0 ≤ (Q i i).re := fun i =>
    (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp hQ0).diag_nonneg (i := i))).1
  have hQL : Q * dg hA.eigenvalues = dg hA.eigenvalues := by
    rw [← hsp, hQ]
    calc Uᴴ * P * U * (Uᴴ * ξ * U) = Uᴴ * P * (U * Uᴴ) * ξ * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * ξ) * U := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPξ]
  have hQ1 : ∀ i, 0 < hA.eigenvalues i → (Q i i).re = 1 := by
    intro i hi
    have h := congrFun (congrFun hQL i) i
    unfold dg at h
    rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq] at h
    have h2 : Q i i = 1 := mul_right_cancel₀ (b := (hA.eigenvalues i : ℂ))
      (by exact_mod_cast hi.ne') (by rw [h, one_mul])
    rw [h2]; simp
  have hQt : ∑ i, (Q i i).re = P.trace.re := by
    have : P.trace = Q.trace := by
      rw [hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [this, Matrix.trace, Complex.re_sum]; rfl
  have hξt : ξ.trace.re = ∑ i, hA.eigenvalues i := by
    rw [← dg_trace, ← hsp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  refine ⟨{i // θ ≤ hA.eigenvalues i}, inferInstance, inferInstance, U.submatrix id Subtype.val,
    fun i => hA.eigenvalues i, ?_, ?_, fun i => i.2, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hU1 i.1) j.1
    rw [Matrix.mul_apply] at h ⊢
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id] at h ⊢
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  · have e : (U.submatrix id (Subtype.val : {i // θ ≤ hA.eigenvalues i} → n))ᴴ * ξ *
        (U.submatrix id (Subtype.val : {i // θ ≤ hA.eigenvalues i} → n)) =
        (Uᴴ * ξ * U).submatrix (Subtype.val : {i // θ ≤ hA.eigenvalues i} → n)
          (Subtype.val : {i // θ ≤ hA.eigenvalues i} → n) := by
      ext i j; simp [Matrix.mul_apply]
    rw [e, hsp]
    unfold dg
    rw [Matrix.submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  · calc (Fintype.card {i // θ ≤ hA.eigenvalues i} : ℝ)
        = ∑ i : {i // θ ≤ hA.eigenvalues i}, (Q i i).re := by
          rw [Finset.sum_congr rfl fun i _ => hQ1 i.1 (lt_of_lt_of_le hθ i.2)]
          simp
      _ = ∑ i ∈ Finset.univ.filter (fun i => θ ≤ hA.eigenvalues i), (Q i i).re :=
          (Finset.sum_subtype _ (by simp) (fun i => (Q i i).re)).symm
      _ ≤ _ := by
          rw [← hQt]
          exact Finset.sum_le_univ_sum_of_nonneg hQd
  · have e1 : ∑ i : {i // θ ≤ hA.eigenvalues i}, hA.eigenvalues i =
        ∑ i ∈ Finset.univ.filter (fun i => θ ≤ hA.eigenvalues i), hA.eigenvalues i :=
      (Finset.sum_subtype _ (by simp) (fun i => hA.eigenvalues i)).symm
    rw [e1, hξt, ← hQt, Finset.mul_sum, sub_le_iff_le_add, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have := mul_nonneg hθ.le (hQd i); linarith
    · rcases (hl0 i).eq_or_lt with h2 | h2
      · rw [← h2]; have := mul_nonneg hθ.le (hQd i); linarith
      · rw [hQ1 i h2]; linarith

end CovAux

namespace CovAux
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

lemma Dom.mono {A : Matrix n n ℂ} {s t : ℝ} (h : Dom A s) (hst : s ≤ t) : Dom A t := by
  obtain ⟨B, h1, h2, h3⟩ := h; exact ⟨B, h1, h2, h3.trans hst⟩

lemma Dom.trace_le {A : Matrix n n ℂ} {s : ℝ} (h : Dom A s) : A.trace.re ≤ s := by
  obtain ⟨B, h1, h2, h3⟩ := h; exact (tr_mono h2).trans h3

lemma tr_conj_proj (A : Matrix n n ℂ) {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    (P * A * P).trace = (A * P).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.isIdempotentElem.eq, Matrix.trace_mul_comm]

lemma proj_conj_mono {P A B : Matrix n n ℂ} (hP : IsStarProjection P) (h : A ≤ B) :
    P * A * P ≤ P * B * P := by
  have := conj_mono h P
  rwa [show Pᴴ = P from hP.isSelfAdjoint.star_eq] at this

lemma tr_proj_le {P A : Matrix n n ℂ} (hP : IsStarProjection P) (hA : 0 ≤ A) :
    (P * A * P).trace.re ≤ A.trace.re := by
  rw [tr_conj_proj _ hP, Matrix.trace_mul_comm]
  simpa using trace_mono (proj_le_one hP) hA

/-- single state: cutting by the codeword and total projectors -/
lemma state_cut {σ Q P : Matrix n n ℂ} (hσ : IsDensityOperator σ) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {q d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1 / 12) (hd : 0 < d)
    (h11 : 1 - q ^ 4 ≤ (σ * P).trace.re) (h12 : 1 - q ^ 4 ≤ (σ * Q).trace.re)
    (h14 : Q * σ * Q ≤ (1 / d : ℝ) • Q) :
    0 ≤ P * (Q * σ * Q) * P ∧ P * (Q * σ * Q) * P ≤ (1 / d : ℝ) • (1 : Matrix n n ℂ) ∧
    (P * (Q * σ * Q) * P).trace.re ≤ 1 ∧ 1 - 2 * q ^ 4 - 2 * q ^ 2 ≤ (P * (Q * σ * Q) * P).trace.re ∧
    Dom (σ - P * (Q * σ * Q) * P) (4 * q + 6 * q ^ 2 + q ^ 4) := by
  have hσ0 : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.mpr hσ.1
  have hσ1 : σ.trace.re = 1 := by rw [hσ.2]; simp
  have hs1 : Real.sqrt (q ^ 4) = q ^ 2 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (4 * q ^ 2) = 2 * q := by
    rw [show 4 * q ^ 2 = (2 * q) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  set ω := Q * σ * Q with hω
  have hω0 : 0 ≤ ω := by simpa using proj_conj_mono hQ hσ0
  have hωt : ω.trace.re = (σ * Q).trace.re := by rw [hω, tr_conj_proj _ hQ]
  have hω1 : ω.trace.re ≤ 1 := hσ1 ▸ tr_proj_le hQ hσ0
  have hξ0 : 0 ≤ P * ω * P := by simpa using proj_conj_mono hP hω0
  have hξ1 : (P * ω * P).trace.re ≤ 1 := (tr_proj_le hP hω0).trans hω1
  have hinv : (0:ℝ) ≤ 1 / d := by positivity
  have hle : P * ω * P ≤ (1 / d : ℝ) • (1 : Matrix n n ℂ) := by
    have h1 : ω ≤ (1 / d : ℝ) • (1 : Matrix n n ℂ) := h14.trans (smul_mono (proj_le_one hQ) hinv)
    refine (proj_conj_mono hP h1).trans ?_
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP.isIdempotentElem.eq]
    exact smul_mono (proj_le_one hP) hinv
  have D1 : Dom (σ - ω) (2 * q ^ 2 + q ^ 4) := by
    have := dom_gentle hσ0 hQ hσ1.le (δ := q ^ 4) (by positivity) (by rw [← hω, hωt, hσ1]; linarith)
    rwa [hs1] at this
  have hξ2 : 1 - 2 * q ^ 4 - 2 * q ^ 2 ≤ (P * ω * P).trace.re := by
    have h := (D1.conj hP).trace_le
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, tr_conj_proj σ hP] at h
    linarith
  have hq21 : q ^ 2 ≤ 1 := by nlinarith
  have hq4 : q ^ 4 ≤ q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hq21 (sq_nonneg q)]
  have D2 : Dom (ω - P * ω * P) (4 * q + 4 * q ^ 2) := by
    have := dom_gentle hω0 hP hω1 (δ := 4 * q ^ 2) (by positivity) (by linarith)
    rw [hs2] at this
    exact this.mono (by linarith)
  refine ⟨hξ0, hle, hξ1, hξ2, ?_⟩
  have h := D1.add D2
  rw [sub_add_sub_cancel] at h
  exact h.mono (by linarith)

/-- compression by an isometry -/
lemma isometry_proj {m : Type} [Fintype m] [DecidableEq m] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1) :
    IsStarProjection (V * Vᴴ) := by
  refine ⟨?_, ?_⟩
  · show V * Vᴴ * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  · show star (V * Vᴴ) = V * Vᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma cut_eq {m : Type} [Fintype m] [DecidableEq m] (V : Matrix n m ℂ) (A : Matrix n n ℂ) :
    (V * Vᴴ) * A * (V * Vᴴ) = V * (Vᴴ * A * V) * Vᴴ := by
  simp only [Matrix.mul_assoc]

lemma cut_trace {m : Type} [Fintype m] [DecidableEq m] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1)
    (B : Matrix m m ℂ) : (V * B * Vᴴ).trace = B.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

lemma iso_mono {m : Type} [Fintype m] [DecidableEq m] (V : Matrix n m ℂ) {A B : Matrix m m ℂ}
    (h : A ≤ B) : V * A * Vᴴ ≤ V * B * Vᴴ := by
  have := conj_mono h Vᴴ
  rwa [Matrix.conjTranspose_conjTranspose] at this

/-- deterministic part: a code passing the operator Chernoff event has small error -/
lemma good_code {m : Type} [Fintype m] [DecidableEq m] {V : Matrix n m ℂ} (hV : Vᴴ * V = 1)
    {l : m → ℝ} (hl : ∀ i, 0 ≤ l i) {σ σC ξ ξC : Matrix n n ℂ} {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1 / 12)
    (hσ : σ.IsHermitian) (hσC : σC.IsHermitian) (hξ0 : 0 ≤ ξ) (hξC0 : 0 ≤ ξC)
    (hξ1 : ξ.trace.re ≤ 1) (hξC1 : ξC.trace.re ≤ 1) (hξ2 : 1 - 2 * q ^ 4 - 2 * q ^ 2 ≤ ξ.trace.re)
    (hcut : Vᴴ * ξ * V = dg l) (hloss : ξ.trace.re - q ^ 4 ≤ ∑ i, l i)
    (hD : Dom (σ - ξ) (4 * q + 6 * q ^ 2 + q ^ 4)) (hDC : Dom (σC - ξC) (4 * q + 6 * q ^ 2 + q ^ 4))
    (hlo : (1 - q ^ 4) • dg l ≤ Vᴴ * ξC * V) (hup : Vᴴ * ξC * V ≤ (1 + q ^ 4) • dg l) :
    traceNorm (σC - σ) ≤ q ^ 4 + 4 * q ^ 2 + 24 * q := by
  have hs1 : Real.sqrt (q ^ 4) = q ^ 2 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hs2 : Real.sqrt (4 * q ^ 2) = 2 * q := by
    rw [show 4 * q ^ 2 = (2 * q) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hq2 : q ^ 2 ≤ q / 12 := by nlinarith
  have hq4 : q ^ 4 ≤ q ^ 2 / 144 := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    nlinarith [sq_nonneg q]
  have hq40 : 0 < q ^ 4 := by positivity
  have hR := isometry_proj hV
  set R := V * Vᴴ with hRd
  have t1 : (R * ξ * R).trace.re = ∑ i, l i := by
    rw [hRd, cut_eq, cut_trace hV, hcut, dg_trace]
  have hl1 : ∑ i, l i ≤ 1 := by rw [← t1]; exact (tr_proj_le hR hξ0).trans hξ1
  have t2 : (1 - q ^ 4) * ∑ i, l i ≤ (R * ξC * R).trace.re := by
    rw [hRd, cut_eq, cut_trace hV, ← dg_trace, ← tr_smul]
    exact tr_mono hlo
  have D1 : Dom (ξ - R * ξ * R) (2 * q ^ 2 + q ^ 4) := by
    have := dom_gentle hξ0 hR hξ1 (δ := q ^ 4) (by positivity) (by rw [t1]; linarith)
    rwa [hs1] at this
  have D2 : Dom (ξC - R * ξC * R) (4 * q + 4 * q ^ 2) := by
    have := dom_gentle hξC0 hR hξC1 (δ := 4 * q ^ 2) (by positivity) (by nlinarith)
    rw [hs2] at this
    exact this.mono (by linarith)
  have D3 : Dom (R * ξC * R - R * ξ * R) (q ^ 4) := by
    have e : R * ξC * R - R * ξ * R = V * (Vᴴ * ξC * V - dg l) * Vᴴ := by
      rw [hRd, cut_eq, cut_eq, hcut, Matrix.mul_sub, Matrix.sub_mul]
    refine ⟨V * (q ^ 4 • dg l) * Vᴴ, ?_, ?_, ?_⟩
    · rw [e]
      have h : -(q ^ 4 • dg l) ≤ Vᴴ * ξC * V - dg l := by
        rw [sub_smul, one_smul] at hlo
        have := sub_le_sub_right hlo (dg l)
        simpa using this
      simpa using iso_mono V h
    · rw [e]
      refine iso_mono V ?_
      rw [add_smul, one_smul] at hup
      exact sub_le_iff_le_add'.mpr hup
    · rw [cut_trace hV, tr_smul, dg_trace]
      nlinarith
  have D := (((hDC.add D2).add D3).add D1.neg).add hD.neg
  refine traceNorm_le_of_dom (hσC.sub hσ) ?_
  have e : σC - σ = σC - ξC + (ξC - R * ξC * R) + (R * ξC * R - R * ξ * R) + -(ξ - R * ξ * R) + -(σ - ξ) := by
    abel
  rw [e]
  exact D.mono (by linarith)

end CovAux

open WildeQIT.Covering CovAux in
open Classical in
theorem solution {𝒳 n : Type} [Fintype 𝒳] [Fintype n] [DecidableEq n]
    (p : FinDist 𝒳) (σ : 𝒳 → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x))
    (P : Matrix n n ℂ) (Px : 𝒳 → Matrix n n ℂ)
    (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x))
    (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D)
    (h11 : ∀ x, 1 - ε ≤ (σ x * P).trace.re)
    (h12 : ∀ x, 1 - ε ≤ (σ x * Px x).trace.re)
    (h13 : P.trace.re ≤ D)
    (h14 : ∀ x, (((1 / d : ℝ) : ℂ) • Px x - Px x * σ x * Px x).PosSemidef)
    (K : ℕ) :
    1 - 2 * D * Real.exp (-(ε ^ 3 / 4) * (K * d / D)) ≤
      (p.iid K).probOf (Finset.univ.filter fun c : Fin K → 𝒳 =>
        obfuscationError p σ c ≤ ε + 4 * Real.sqrt ε + 24 * ε ^ ((1 : ℝ) / 4)) := by
  set q : ℝ := ε ^ ((1 : ℝ) / 4) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hε0 _
  have hq4 : q ^ 4 = ε := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
  have hsq : Real.sqrt ε = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Matrix.nonneg_iff_posSemidef.mpr (hσ x).1
  have hσt : ∀ x, (σ x).trace.re = 1 := fun x => by rw [(hσ x).2]; simp
  -- averages
  set σb := Packing.expectedState p σ with hσb
  have eσb : σb = ∑ x, p.prob x • σ x := by
    rw [hσb]; unfold Packing.expectedState; simp_rw [Complex.coe_smul]
  have eC : ∀ c : Fin K → 𝒳, fakeState σ c = ∑ i, ((K:ℝ)⁻¹) • σ (c i) := by
    intro c
    unfold fakeState
    rw [Fintype.card_fin, ← Finset.smul_sum, ← Complex.coe_smul]
    congr 1; push_cast; rfl
  have avg_nn : ∀ {ι : Type} (s : Finset ι) (w : ι → ℝ) (A : ι → Matrix n n ℂ), (∀ i, 0 ≤ w i) →
      (∀ i, 0 ≤ A i) → 0 ≤ ∑ i ∈ s, w i • A i := fun s w A hw hA =>
    Finset.sum_nonneg fun i _ => smul_nn (hA i) (hw i)
  have avg_le : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (A : ι → Matrix n n ℂ) (t : ℝ), (∀ i, 0 ≤ w i) →
      (∀ i, (A i).trace.re ≤ t) → (∑ i, w i • A i).trace.re ≤ (∑ i, w i) * t := by
    intro ι _ w A t hw hA
    rw [Matrix.trace_sum, Complex.re_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [tr_smul]; exact mul_le_mul_of_nonneg_left (hA i) (hw i)
  have hKw : ∑ _i : Fin K, ((K:ℝ)⁻¹) ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_le_one
  have hσb0 : 0 ≤ σb := by rw [eσb]; exact avg_nn _ _ _ p.nonneg hσ0
  have hσbt : σb.trace.re ≤ 1 := by
    have := avg_le p.prob σ 1 p.nonneg (fun x => (hσt x).le)
    rwa [p.sum_eq_one, mul_one, ← eσb] at this
  have hC0 : ∀ c : Fin K → 𝒳, 0 ≤ fakeState σ c := fun c => by
    rw [eC]; exact avg_nn _ _ _ (fun _ => by positivity) fun i => hσ0 _
  have hCt : ∀ c : Fin K → 𝒳, (fakeState σ c).trace.re ≤ 1 := fun c => by
    have := avg_le (fun _ : Fin K => (K:ℝ)⁻¹) (fun i => σ (c i)) 1 (fun _ => by positivity)
      (fun x => (hσt _).le)
    rw [← eC, mul_one] at this
    exact this.trans hKw
  have hherm : ∀ {A : Matrix n n ℂ}, 0 ≤ A → A.IsHermitian := fun h =>
    (Matrix.nonneg_iff_posSemidef.mp h).1
  have hpnn : ∀ S : Finset (Fin K → 𝒳), 0 ≤ (p.iid K).probOf S := fun S =>
    Finset.sum_nonneg fun c _ => (p.iid K).nonneg c
  have hexp : 0 < Real.exp (-(ε ^ 3 / 4) * (K * d / D)) := Real.exp_pos _
  rw [hsq]
  by_cases hsmall : q ≤ 1 / 12
  swap
  · -- large ε: the trace norm is at most two
    have hall : (Finset.univ.filter fun c : Fin K → 𝒳 =>
        obfuscationError p σ c ≤ ε + 4 * q ^ 2 + 24 * q) = Finset.univ := by
      refine Finset.filter_true_of_mem fun c _ => ?_
      have h : traceNorm (fakeState σ c - σb) ≤ 1 + 1 := by
        refine traceNorm_le_of_dom ((hherm (hC0 c)).sub (hherm hσb0)) ?_
        rw [sub_eq_add_neg]
        exact (Dom.of_nonneg (hC0 c) (hCt c)).add (Dom.of_nonneg hσb0 hσbt).neg
      have : obfuscationError p σ c = traceNorm (fakeState σ c - σb) := rfl
      rw [this]
      push Not at hsmall
      nlinarith [sq_nonneg q]
    rw [hall]
    have : (p.iid K).probOf Finset.univ = 1 := (p.iid K).sum_eq_one
    rw [this]
    have : 0 < 2 * D * Real.exp (-(ε ^ 3 / 4) * (K * d / D)) := by positivity
    linarith
  -- small ε
  have hsc := fun x => state_cut (hσ x) hP (hPx x) hq0 hsmall hd0 (by rw [hq4]; exact h11 x)
    (by rw [hq4]; exact h12 x) (by
      have := h14 x
      rw [Complex.coe_smul] at this
      exact Matrix.le_iff.mpr this)
  set ξ : 𝒳 → Matrix n n ℂ := fun x => P * (Px x * σ x * Px x) * P with hξ
  set ξb := ∑ x, p.prob x • ξ x with hξb
  have hξb0 : 0 ≤ ξb := avg_nn _ _ _ p.nonneg fun x => (hsc x).1
  have hξb1 : ξb.trace.re ≤ 1 := by
    have := avg_le p.prob ξ 1 p.nonneg (fun x => (hsc x).2.2.1)
    rwa [p.sum_eq_one, mul_one] at this
  have hξb2 : 1 - 2 * q ^ 4 - 2 * q ^ 2 ≤ ξb.trace.re := by
    rw [hξb, Matrix.trace_sum, Complex.re_sum]
    calc _ = ∑ x, p.prob x * (1 - 2 * q ^ 4 - 2 * q ^ 2) := by
          rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
          rw [tr_smul]; exact mul_le_mul_of_nonneg_left (hsc x).2.2.2.1 (p.nonneg x)
  have hPξ : P * ξb = ξb := by
    rw [hξb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, hξ]
    simp only [← Matrix.mul_assoc, hP.isIdempotentElem.eq]
  have hDb : Dom (σb - ξb) (4 * q + 6 * q ^ 2 + q ^ 4) := by
    have := dom_sum Finset.univ p.prob p.nonneg (fun x => σ x - ξ x) _ fun x => (hsc x).2.2.2.2
    rw [p.sum_eq_one, one_mul] at this
    simp_rw [smul_sub] at this
    rwa [Finset.sum_sub_distrib, ← eσb] at this
  obtain ⟨m, _, _, V, l, hV, hcut, hlθ, hcard, hloss⟩ :=
    spectral_cut ξb P hξb0 hP hPξ (θ := ε / D) (by positivity)
  have hθ : 0 < ε / D := by positivity
  have hl0 : ∀ i, 0 ≤ l i := fun i => hθ.le.trans (hlθ i)
  have hloss2 : ξb.trace.re - q ^ 4 ≤ ∑ i, l i := by
    have : ε / D * P.trace.re ≤ q ^ 4 := by
      calc _ ≤ ε / D * D := mul_le_mul_of_nonneg_left h13 hθ.le
        _ = q ^ 4 := by rw [hq4]; field_simp
    linarith
  have hq2' : q ^ 2 ≤ 1 / 144 := by nlinarith
  have hq4' : q ^ 4 ≤ 1 / 144 := by nlinarith [sq_nonneg q]
  have hm1 : (1:ℝ) ≤ Fintype.card m := by
    rcases isEmpty_or_nonempty m with hm | hm
    · exfalso
      have : ∑ i, l i = 0 := by simp
      linarith
    · exact_mod_cast Fintype.card_pos
  have hD1 : 1 ≤ D := hm1.trans (hcard.trans h13)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    refine le_trans ?_ (hpnn _)
    simp
    linarith
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  set X : 𝒳 → Matrix m m ℂ := fun x => Vᴴ * ξ x * V with hX
  have hX0 : ∀ x, 0 ≤ X x := fun x => by simpa using conj_mono (hsc x).1 V
  have hX1 : ∀ x, X x ≤ (1 / d : ℝ) • (1 : Matrix m m ℂ) := fun x => by
    refine (conj_mono (hsc x).2.1 V).trans (le_of_eq ?_)
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV]
  have hXm : ∑ x, p.prob x • X x = dg l := by
    rw [← hcut, hξb, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  set G := Finset.univ.filter fun c : Fin K → 𝒳 =>
        obfuscationError p σ c ≤ ε + 4 * q ^ 2 + 24 * q with hG
  have hbad := chernoff p X l (b := 1 / d) (r := ε / D) (η := ε) (by positivity) hθ hlθ hX0 hX1 hXm
    hε0 hε1 K Gᶜ (by
      intro c hc hgood
      refine Finset.mem_compl.mp hc ?_
      rw [hG, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      set ξC := ∑ i, ((K:ℝ)⁻¹) • ξ (c i) with hξC
      have hKi : (0:ℝ) ≤ (K:ℝ)⁻¹ := by positivity
      have eX : Vᴴ * ξC * V = (K:ℝ)⁻¹ • ∑ i, X (c i) := by
        rw [hξC, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      have hw1 : ∑ _i : Fin K, ((K:ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_inv_cancel₀ hKr.ne'
      have hDC : Dom (fakeState σ c - ξC) (4 * q + 6 * q ^ 2 + q ^ 4) := by
        have := dom_sum Finset.univ (fun _ : Fin K => (K:ℝ)⁻¹) (fun _ => hKi)
          (fun i => σ (c i) - ξ (c i)) _ fun i => (hsc (c i)).2.2.2.2
        rw [hw1, one_mul] at this
        simp_rw [smul_sub] at this
        rwa [Finset.sum_sub_distrib, ← eC] at this
      have hξC1 : ξC.trace.re ≤ 1 := by
        have := avg_le (fun _ : Fin K => (K:ℝ)⁻¹) (fun i => ξ (c i)) 1 (fun _ => hKi)
          (fun i => (hsc (c i)).2.2.1)
        rwa [hw1, mul_one] at this
      have g1 := smul_mono hgood.1 hKi
      have g2 := smul_mono hgood.2 hKi
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hKr.ne', one_mul, ← eX, ← hq4] at g1 g2
      have := good_code hV hl0 hq0 hsmall (hherm hσb0) (hherm (hC0 c)) hξb0
        (avg_nn _ _ _ (fun _ => hKi) fun i => (hsc (c i)).1) hξb1 hξC1 hξb2 hcut hloss2 hDb hDC g1 g2
      rw [hq4] at this
      exact this)
  have hcompl : (p.iid K).probOf G + (p.iid K).probOf Gᶜ = 1 := by
    unfold FinDist.probOf
    rw [Finset.sum_add_sum_compl]; exact (p.iid K).sum_eq_one
  have hexpo : -(ε / D / (1 / d) * ε ^ 2 / 4) * K = -(ε ^ 3 / 4) * (K * d / D) := by
    field_simp
  rw [hexpo] at hbad
  have : 2 * (Fintype.card m : ℝ) * Real.exp (-(ε ^ 3 / 4) * (K * d / D)) ≤
      2 * D * Real.exp (-(ε ^ 3 / 4) * (K * d / D)) :=
    mul_le_mul_of_nonneg_right (by linarith [hcard.trans h13]) hexp.le
  linarith
