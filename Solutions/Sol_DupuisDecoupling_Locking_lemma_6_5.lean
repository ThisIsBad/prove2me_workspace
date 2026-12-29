import Mathlib
import Definitions.Def_DupuisDecoupling_Locking_Basic

set_option autoImplicit false

section part_I8
open Matrix MeasureTheory
open scoped ComplexOrder


section I8lib
open scoped MatrixOrder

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


lemma psd_fac {A : Type} [Fintype A] {P : Matrix A A ℂ} (h : P.PosSemidef) :
    ∃ R : Matrix A A ℂ, P = Rᴴ * R := by
  classical
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨y, by rw [hy, Matrix.star_eq_conjTranspose]⟩

lemma entry_le_one {f : Matrix n n ℂ} (h0 : f.PosSemidef) (h1 : (1 - f).PosSemidef) (i j : n) :
    ‖f i j‖ ≤ 1 := by
  obtain ⟨G, rfl⟩ := psd_fac h0
  have hd : ∀ i, ∑ k, ‖G k i‖ ^ 2 ≤ 1 := by
    intro i
    have h2 := h1.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply] at h2
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h2
    have h3 := (Complex.nonneg_iff.mp h2).1
    rw [← Complex.ofReal_one] at h3
    have : ∑ k, ((‖G k i‖ : ℂ)) ^ 2 = ((∑ k, ‖G k i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_sub, Complex.ofReal_re] at h3
    linarith
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ k, ‖G k i‖ * ‖G k j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [norm_mul, conjTranspose_apply, norm_star]
    _ ≤ ∑ k, (‖G k i‖ ^ 2 + ‖G k j‖ ^ 2) / 2 := Finset.sum_le_sum fun k _ => by
        nlinarith [sq_nonneg (‖G k i‖ - ‖G k j‖)]
    _ ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; linarith [hd i, hd j]

/-- Ahlswede–Winter iteration for a general probability measure -/
lemma aw {T : Type} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (Y : T → Matrix n n ℂ) (hY : ∀ t, (Y t).IsHermitian) (β : ENNReal) (hβ : β ≠ ⊤)
    (h : ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν ≤
        β * ENNReal.ofReal (NormedSpace.exp H).trace.re) (M : ℕ) :
    ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ ω, ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + H)).trace.re
        ∂(Measure.pi fun _ : Fin M => ν) ≤ β ^ M * ENNReal.ofReal (NormedSpace.exp H).trace.re := by
  induction M with
  | zero => intro H hH; simp
  | succ M ih =>
    intro H hH
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (M+1) => ν) 0).symm
    rw [mp.lintegral_map_equiv]
    refine (lintegral_prod_le _).trans ?_
    have e : ∀ (t : T) (ω : Fin M → T), ∑ j, Y ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm
        (t, ω) j) + H = ∑ j, Y (ω j) + (Y t + H) := by
      intro t ω
      rw [Fin.sum_univ_succ]
      have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm (t, ω) 0 = t := by
        simp [MeasurableEquiv.piFinSuccAbove]
      have h1 : ∀ j : Fin M, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M+1) => T) 0).symm (t, ω) j.succ = ω j := by
        intro j; simp [MeasurableEquiv.piFinSuccAbove]
      rw [h0]; simp_rw [h1]; abel
    simp_rw [e]
    calc _ ≤ ∫⁻ t, β ^ M * ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν :=
          lintegral_mono fun t => ih (Y t + H) ((hY t).add hH)
      _ ≤ β ^ M * ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hβ)]
      _ ≤ β ^ M * (β * ENNReal.ofReal (NormedSpace.exp H).trace.re) := by gcongr; exact h H hH
      _ = _ := by ring

lemma chernoff_general {T : Type} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix n n ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix n n ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα0 : 0 < α) (hα : (EX - (α : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) (hM : 0 < M) :
    (Measure.pi fun _ : Fin M => ν)
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ ENNReal.ofReal ((Fintype.card n : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η)))) := by
  -- factor the mean
  have hα1 : ((α : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast hα0)
  have hEXd : EX.PosDef := by
    have := hα1.add_posSemidef hα
    rwa [add_sub_cancel] at this
  obtain ⟨R, hR⟩ := psd_fac hEXd.posSemidef
  have hdet : IsUnit R.det := by
    have h1 := hEXd.det_pos.ne'
    rw [hR, det_mul] at h1
    exact (right_ne_zero_of_mul h1).isUnit
  set S := R⁻¹ with hS
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hdet
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hdet
  have hSR' : Rᴴ * Sᴴ = 1 := by rw [← conjTranspose_mul, hSR, conjTranspose_one]
  have hSR2 : Sᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRS, conjTranspose_one]
  have hSES : Sᴴ * EX * S = 1 := by
    rw [hR, Matrix.mul_assoc, Matrix.mul_assoc, hRS, Matrix.mul_one, hSR2]
  set Z : T → Matrix n n ℂ := fun t => (α : ℂ) • (Sᴴ * f t * S) with hZ
  have hα' : (0:ℂ) ≤ (α : ℂ) := by exact_mod_cast hα0.le
  have hZ0 : ∀ t, 0 ≤ Z t := fun t => Matrix.nonneg_iff_posSemidef.mpr
    (((hpos t).conjTranspose_mul_mul_same S).smul hα')
  have hZ1 : ∀ t, Z t ≤ 1 := by
    intro t
    rw [Matrix.le_iff]
    have h1 := ((hle t).conjTranspose_mul_mul_same S).smul hα'
    have h2 := hα.conjTranspose_mul_mul_same S
    have h3 := h1.add h2
    have : (α : ℂ) • (Sᴴ * (1 - f t) * S) + Sᴴ * (EX - (α : ℂ) • (1 : Matrix n n ℂ)) * S = 1 - Z t := by
      simp only [hZ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, hSES,
        Matrix.mul_one]
      abel
    rwa [this] at h3
  set θ := Real.log (1 + η) with hθ
  have hθ0 : 0 < θ := Real.log_pos (by linarith)
  have hexpθ : Real.exp θ = 1 + η := Real.exp_log (by linarith)
  set s := θ * ((1 + η) * α) with hs
  set Y : T → Matrix n n ℂ := fun t => θ • Z t - s • (1 : Matrix n n ℂ) with hYd
  have hY : ∀ t, (Y t).IsHermitian := fun t =>
    ((IsSelfAdjoint.all θ).smul (IsSelfAdjoint.of_nonneg (hZ0 t))).sub
      ((IsSelfAdjoint.all s).smul (IsSelfAdjoint.one _))
  set b := Real.exp (-(α * ((1 + η) * θ - η))) with hb
  -- one step
  have hstep : ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ t, ENNReal.ofReal (NormedSpace.exp (Y t + H)).trace.re ∂ν ≤
        ENNReal.ofReal b * ENNReal.ofReal (NormedSpace.exp H).trace.re := by
    intro H hH
    set P := NormedSpace.exp H with hP
    have hP0 : 0 ≤ P := exp_nonneg hH
    have hPt : 0 ≤ P.trace.re := re_nonneg_of_psd hP0
    set c0 := Real.exp (-s) with hc0
    have hc0p : 0 < c0 := Real.exp_pos _
    set B := S * P * Sᴴ with hB
    have hfB : ∀ t, (Z t * P).trace = (α : ℂ) * ∑ i, ∑ j, f t i j * B j i := by
      intro t
      have : (Z t * P).trace = (α : ℂ) * (f t * B).trace := by
        simp only [hZ, Matrix.smul_mul, trace_smul, smul_eq_mul, hB]
        congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [this]; simp [Matrix.trace, Matrix.mul_apply]
    have hint : ∀ i j, Integrable (fun t => f t i j) ν := fun i j =>
      Integrable.of_bound (hf i j).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun t => entry_le_one (hpos t) (hle t) i j)
    have hintT : Integrable (fun t => (Z t * P).trace) ν := by
      simp_rw [hfB]
      exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hint i j).mul_const _).const_mul _
    have hTval : ∫ t, (Z t * P).trace ∂ν = (α : ℂ) * P.trace := by
      simp_rw [hfB]
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        (hint i j).mul_const _)]
      simp_rw [integral_finsetSum _ (fun j _ => (hint _ j).mul_const _), integral_mul_const, ← hEX]
      congr 1
      have : (EX * B).trace = P.trace := by
        rw [hB, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hSES, Matrix.one_mul]
      rw [← this]; simp [Matrix.trace, Matrix.mul_apply]
    have hptw : ∀ t, (NormedSpace.exp (Y t + H)).trace.re ≤
        c0 * P.trace.re + c0 * η * (Z t * P).trace.re := by
      intro t
      refine (golden_thompson (hY t) hH).trans ?_
      refine (trace_mono (exp_affine_le (hZ0 t) (hZ1 t) θ s) hP0).trans (le_of_eq ?_)
      rw [Matrix.add_mul, trace_add, Complex.add_re, Matrix.smul_mul, Matrix.smul_mul, tr_smul, tr_smul,
        Matrix.one_mul, hexpθ, add_sub_cancel_left]
    have hZre : ∀ t, 0 ≤ (Z t * P).trace.re := fun t => trace_nonneg_mul (hZ0 t) hP0
    have hintre : Integrable (fun t => c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ν :=
      (integrable_const _).add (hintT.re.const_mul _)
    calc _ ≤ ∫⁻ t, ENNReal.ofReal (c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ∂ν :=
          lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hptw t)
      _ = ENNReal.ofReal (∫ t, (c0 * P.trace.re + c0 * η * (Z t * P).trace.re) ∂ν) := by
          rw [ofReal_integral_eq_lintegral_ofReal hintre]
          exact Filter.Eventually.of_forall fun t => by
            have := hZre t; positivity
      _ ≤ ENNReal.ofReal (b * P.trace.re) := by
          apply ENNReal.ofReal_le_ofReal
          have hi2 : Integrable (fun t => c0 * η * (Z t * P).trace.re) ν := hintT.re.const_mul _
          rw [integral_add (f := fun _ => c0 * P.trace.re)
            (g := fun t => c0 * η * (Z t * P).trace.re) (integrable_const _) hi2, integral_const,
            integral_const_mul]
          have hre : ∫ t, (Z t * P).trace.re ∂ν = α * P.trace.re := by
            have h1 : ∫ t, (Z t * P).trace.re ∂ν = (∫ t, (Z t * P).trace ∂ν).re :=
              integral_re hintT
            rw [h1, hTval, Complex.re_ofReal_mul]
          rw [hre]
          simp only [probReal_univ, one_smul]
          have h1 : c0 * (1 + η * α) ≤ b := by
            have h2 := Real.add_one_le_exp (η * α)
            calc c0 * (1 + η * α) ≤ c0 * Real.exp (η * α) :=
                  mul_le_mul_of_nonneg_left (by linarith) hc0p.le
              _ = b := by rw [hc0, hb, ← Real.exp_add]; congr 1; rw [hs]; ring
          calc _ = c0 * (1 + η * α) * P.trace.re := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 hPt
      _ = _ := ENNReal.ofReal_mul (Real.exp_pos _).le
  have haw := aw ν Y hY (ENNReal.ofReal b) ENNReal.ofReal_ne_top hstep M 0 Matrix.isHermitian_zero
  -- measurability
  have hYm : ∀ i j, Measurable fun t => Y t i j := by
    intro i j
    have : (fun t => Y t i j) = fun t => (θ : ℂ) * ((α : ℂ) * ∑ k, (∑ l, star (S l i) * f t l k) * S k j)
        - s • (1 : Matrix n n ℂ) i j := by
      funext t
      simp only [hYd, hZ, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
        smul_eq_mul, Complex.real_smul]
    rw [this]
    refine Measurable.sub ?_ measurable_const
    refine Measurable.const_mul (Measurable.const_mul ?_ _) _
    refine Finset.measurable_sum _ fun k _ => Measurable.mul_const ?_ _
    exact Finset.measurable_sum _ fun l _ => (hf l k).const_mul _
  have hmeas : Measurable fun ω : Fin M → T =>
      ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re := by
    have hc : Continuous fun y : Fin M → n → n → ℂ =>
        ENNReal.ofReal (NormedSpace.exp (∑ j, (Matrix.of (y j) : Matrix n n ℂ) + 0)).trace.re := by
      refine ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp ?_)
      refine Continuous.matrix_trace (continuous_expM.comp ?_)
      exact (continuous_finset_sum _ fun j _ => continuous_apply j).add continuous_const
    refine hc.measurable.comp (g := fun y : Fin M → n → n → ℂ => _)
      (f := fun ω : Fin M → T => fun j a b => Y (ω j) a b) ?_
    exact measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b =>
      (hYm a b).comp (measurable_pi_apply j)
  -- the event
  have hsub : {ω : Fin M → T | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef} ⊆
      {ω | 1 ≤ ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [← ENNReal.ofReal_one, add_zero]
    apply ENNReal.ofReal_le_ofReal
    refine one_le_trace_exp ?_ fun hn => hω ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => hY (ω k)
    · have hM0 : (0:ℝ) < M := by exact_mod_cast hM
      have h1 := hn.conjTranspose_mul_mul_same R
      have hc : (0:ℂ) ≤ (((θ * M * α)⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast (inv_pos.mpr (by positivity)).le
      have h2 := h1.smul hc
      have hRZ : ∀ t, Rᴴ * Z t * R = (α : ℂ) • f t := by
        intro t
        simp only [hZ, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc Rᴴ * (Sᴴ * f t * S) * R = (Rᴴ * Sᴴ) * f t * (S * R) := by simp only [Matrix.mul_assoc]
          _ = f t := by rw [hSR', hSR, Matrix.one_mul, Matrix.mul_one]
      have hRY : ∀ t, Rᴴ * Y t * R = (θ * α : ℂ) • f t - (s : ℂ) • EX := by
        intro t
        have e1 : Y t = (θ : ℂ) • Z t - (s : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; simp [hYd]
        rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hRZ, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, ← hR, smul_smul]
      have h3 : (((θ * M * α)⁻¹ : ℝ) : ℂ) • (Rᴴ * -(∑ j, Y (ω j)) * R) =
          (((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [hRY]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℂ]
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
        have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
        have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
        ext i j
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul, nsmul_eq_mul, hs]
        push_cast
        field_simp
        ring
      rwa [h3] at h2
  calc _ ≤ (Measure.pi fun _ : Fin M => ν)
        {ω | 1 ≤ ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re} := measure_mono hsub
    _ ≤ ∫⁻ ω, ENNReal.ofReal (NormedSpace.exp (∑ j, Y (ω j) + 0)).trace.re
          ∂(Measure.pi fun _ : Fin M => ν) := by
        have := meas_ge_le_lintegral_div (μ := Measure.pi fun _ : Fin M => ν) hmeas.aemeasurable
          one_ne_zero ENNReal.one_ne_top
        rwa [div_one] at this
    _ ≤ _ := haw
    _ = _ := by
        have e0 : (NormedSpace.exp (0 : Matrix n n ℂ)).trace.re = Fintype.card n := by
          rw [NormedSpace.exp_zero, trace_one]; simp
        rw [e0, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        congr 2
        rw [← Real.exp_nat_mul]; congr 1; ring

end CovAux
end I8lib

theorem I8_full {A T : Type} [Fintype A] [DecidableEq A] [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (f : T → Matrix A A ℂ)
    (hf : ∀ i j, Measurable fun t => f t i j)
    (hpos : ∀ t, (f t).PosSemidef) (hle : ∀ t, (1 - f t).PosSemidef)
    (EX : Matrix A A ℂ) (hEX : ∀ i j, EX i j = ∫ t, f t i j ∂ν)
    (α : ℝ) (hα : (EX - (α : ℂ) • (1 : Matrix A A ℂ)).PosSemidef)
    (η : ℝ) (hη : 0 < η) (M : ℕ) :
    (Measure.pi fun _ : Fin M => ν).real
        {ω | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef}
      ≤ 2 * (Fintype.card A : ℝ) *
          Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have : {ω : Fin M → T | ¬ ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)).PosSemidef} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [Subsingleton.elim ((((1 + η : ℝ)) : ℂ) • EX - ((M : ℂ))⁻¹ • ∑ j, f (ω j)) 0]
      exact Matrix.PosSemidef.zero
    rw [this]; simp
  have hcard : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hrate : 0 ≤ (1 + η) * Real.log (1 + η) - η := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + η by linarith)
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + η by linarith)
    have h3 : (1 + η) * (1 - (1 + η)⁻¹) = η := by field_simp; ring
    linarith
  by_cases hc : 0 < α ∧ 0 < M
  · have h := CovAux.chernoff_general ν f hf hpos hle EX hEX α hc.1 hα η hη M hc.2
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    refine h2.trans ?_
    have := Real.exp_pos (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η)))
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hcard) this]
  · have hle1 : (M : ℝ) * α ≤ 0 := by
      rcases not_and_or.mp hc with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
      · have : M = 0 := by omega
        simp [this]
    refine measureReal_le_one.trans ?_
    have : 1 ≤ Real.exp (-((M : ℝ) * α * ((1 + η) * Real.log (1 + η) - η))) := by
      apply Real.one_le_exp
      have := mul_nonpos_of_nonpos_of_nonneg hle1 hrate
      linarith
    nlinarith
end part_I8

section part_D6
open Matrix
open scoped ComplexOrder


section L65
open DupuisDecoupling.Locking DupuisDecoupling.Decoupling MeasureTheory

lemma l65_trace {A : Type} [Fintype A] (ψ : A → ℂ) (h : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold IsUnitVec at h
  simp only [proj, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj]
  exact_mod_cast h

lemma l65_le {A : Type} [Fintype A] [DecidableEq A] (ψ : A → ℂ) (h : IsUnitVec ψ) :
    (1 - proj ψ).PosSemidef := by
  have h1 : (proj ψ)ᴴ = proj ψ := by ext i j; simp [proj, vecMulVec_apply, mul_comm]
  have h2 : proj ψ * proj ψ = proj ψ := by
    have h3 : star ψ ⬝ᵥ ψ = 1 := by
      have := l65_trace ψ h
      rw [proj, trace_vecMulVec] at this
      rw [dotProduct_comm]; exact this
    rw [proj, vecMulVec_mul_vecMulVec, h3]; ext i j; simp [vecMulVec_apply]
  have h4 : (1 - proj ψ)ᴴ * (1 - proj ψ) = 1 - proj ψ := by
    rw [conjTranspose_sub, conjTranspose_one, h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2]
    simp
  rw [← h4]; exact posSemidef_conjTranspose_mul_self _

lemma l65_pos {A : Type} [Fintype A] (ψ : A → ℂ) : (proj ψ).PosSemidef := by
  classical
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- probability that an i.i.d. sequence fails to be a quasi-measurement -/
theorem l65_main {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (α : X → ℝ) (ψ : X → C → ℂ) (hM : IsCompleteMeasurement α ψ) (n : ℕ) (k : ℝ)
    (hk : 1 ≤ k) (S : Finset (Fin n → X)) (hS : ∀ xs ∈ S, ¬ IsQuasiMeasurement k (fun j => ψ (xs j))) :
    ∑ xs ∈ S, ∏ j, α (xs j) / (Fintype.card C : ℝ)
      ≤ 2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ)) := by
  obtain ⟨hα, hu, hsum⟩ := hM
  rcases isEmpty_or_nonempty C with hC | hC
  · have : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro xs hxs
      refine hS xs hxs ⟨fun j => hu _, ?_⟩
      rw [Subsingleton.elim ((k : ℂ) • (1 : Matrix C C ℂ) -
        ((Fintype.card C : ℂ) / (n : ℂ)) • ∑ x, proj (ψ (xs x))) 0]
      exact Matrix.PosSemidef.zero
    rw [this]; simp
  have hc0 : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hc1 : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hcc : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have htot : ∑ x, α x = Fintype.card C := by
    have h := congrArg Matrix.trace hsum
    rw [trace_sum, trace_one] at h
    have h2 : ∀ x, ((α x : ℂ) • proj (ψ x)).trace = (α x : ℂ) := by
      intro x; rw [trace_smul, l65_trace _ (hu x), smul_eq_mul, mul_one]
    simp_rw [h2] at h
    exact_mod_cast h
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let ν : Measure X := ∑ x, ENNReal.ofReal (α x / Fintype.card C) • Measure.dirac x
  have hq : ∀ x, 0 ≤ α x / Fintype.card C := fun x => div_nonneg (hα x) hc0.le
  have hνx : ∀ x, ν {x} = ENNReal.ofReal (α x / Fintype.card C) := by
    intro x
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by
      rw [Measure.dirac_apply]; simp [hy]) (by simp)]
    rw [Measure.dirac_apply]; simp
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hq x, ← Finset.sum_div, htot, div_self hc0.ne',
      ENNReal.ofReal_one]
  have hLHS : ∑ xs ∈ S, ∏ j, α (xs j) / (Fintype.card C : ℝ) =
      (Measure.pi fun _ : Fin n => ν).real (S : Set (Fin n → X)) := by
    rw [← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hνx, ENNReal.toReal_ofReal (hq _)]
  rw [hLHS]
  rcases hk.eq_or_lt with h1 | h1
  · rw [← h1]
    refine measureReal_le_one.trans ?_
    simp; linarith
  have key := I8_full ν (fun x => proj (ψ x)) (fun i j => measurable_from_top)
    (fun x => l65_pos _) (fun x => l65_le _ (hu x)) (((Fintype.card C : ℂ))⁻¹ • 1) ?_
    ((Fintype.card C : ℝ))⁻¹ ?_ (k - 1) (by linarith) n
  · refine (measureReal_mono ?_).trans (key.trans (le_of_eq ?_))
    · intro xs hxs
      simp only [Set.mem_setOf_eq]
      intro hp
      refine hS xs (by exact_mod_cast hxs) ⟨fun j => hu _, ?_⟩
      have h2 := hp.smul (show (0:ℂ) ≤ (Fintype.card C : ℂ) by exact_mod_cast hc0.le)
      convert h2 using 1
      rw [smul_sub, smul_smul, smul_smul, smul_smul]
      congr 1
      congr 1
      push_cast; field_simp; ring
    · congr 2
      have : 1 + (k - 1) = k := by ring
      rw [this]; field_simp; ring
  · intro i j
    rw [integral_fintype Integrable.of_finite]
    have h2 := congrFun (congrFun hsum i) j
    rw [Matrix.smul_apply, ← h2, Matrix.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [measureReal_def, hνx, ENNReal.toReal_ofReal (hq _), Matrix.smul_apply]
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast; field_simp
  · have : ((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ) -
        (((((Fintype.card C : ℝ))⁻¹ : ℝ)) : ℂ) • (1 : Matrix C C ℂ) = 0 := by push_cast; simp
    rw [this]; exact Matrix.PosSemidef.zero
end L65
end part_D6

open Matrix
open scoped ComplexOrder


open DupuisDecoupling.Locking in
open Classical in
theorem solution {C X : Type} [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (α : X → ℝ) (ψ : X → C → ℂ) (hM : IsCompleteMeasurement α ψ) (n : ℕ) (k : ℝ)
    (hk : 1 ≤ k) :
    ∑ xs ∈ Finset.univ.filter
        (fun xs : Fin n → X => ¬ IsQuasiMeasurement k (fun j => ψ (xs j))),
      ∏ j, α (xs j) / (Fintype.card C : ℝ)
      ≤ 2 * (Fintype.card C : ℝ) *
          Real.exp (-((n : ℝ) * (k * Real.log k - k + 1)) / (Fintype.card C : ℝ)) :=
  l65_main α ψ hM n k hk _ fun _ hxs => (Finset.mem_filter.mp hxs).2
