import Mathlib
import Definitions.Def_WildeQIT_Covering_expectation
import Definitions.Def_WildeQIT_Covering_matrixMeasurableSpace
import Definitions.Def_WildeQIT_Covering_opNorm

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder

attribute [local instance] WildeQIT.Covering.matrixMeasurableSpace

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

lemma entry_le_trace {M : Matrix n n ℂ} (hM : 0 ≤ M) (i j : n) : ‖M i j‖ ≤ M.trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [Matrix.star_eq_conjTranspose] at hB
  have hd : ∀ l, ∑ k, ‖B k l‖ ^ 2 ≤ M.trace.re := by
    intro l
    have h1 : M.trace.re = ∑ l, ∑ k, ‖B k l‖ ^ 2 := by
      rw [hB, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [h1]
    exact Finset.single_le_sum (f := fun l => ∑ k, ‖B k l‖ ^ 2)
      (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ l)
  have h2 : ‖M i j‖ ≤ ∑ k, ‖B k i‖ * ‖B k j‖ := by
    rw [hB, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
  have h3 : ∑ k, ‖B k i‖ * ‖B k j‖ ≤ ∑ k, (‖B k i‖ ^ 2 + ‖B k j‖ ^ 2) / 2 :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖B k i‖ - ‖B k j‖)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h3
  linarith [hd i, hd j]


end CovAux

open CovAux in
open scoped Matrix.Norms.L2Operator in
lemma CovAux.trace_pairing {n : Type} [Fintype n] [DecidableEq n]
    (F X : Matrix n n ℂ) (hF : F.PosSemidef) :
    (F * X).trace.re ≤ ‖X‖ * F.trace.re := by
  have hF0 : 0 ≤ F := Matrix.nonneg_iff_posSemidef.mpr hF
  set H : Matrix n n ℂ := (1/2 : ℝ) • (X + star X) with hH
  have hHs : IsSelfAdjoint H := (IsSelfAdjoint.all (1/2:ℝ)).smul (IsSelfAdjoint.add_star_self X)
  have hHn : ‖H‖ ≤ ‖X‖ := by
    rw [hH, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le X (star X)
    rw [norm_star] at this
    linarith
  have e1 : (F * H).trace.re = (F * X).trace.re := by
    have e2 : (F * star X).trace = star (F * X).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF.1.eq, Matrix.trace_mul_comm,
        Matrix.star_eq_conjTranspose]
    rw [hH, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, Matrix.mul_add, Matrix.trace_add, e2,
      Complex.add_re, Complex.star_def, Complex.conj_re, smul_eq_mul]
    ring
  have h1 : H ≤ algebraMap ℝ _ ‖X‖ := hHs.le_algebraMap_norm_self.trans
    (algebraMap_mono _ hHn)
  set r := CFC.sqrt F
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg F)
  have hrr : r * r = F := CFC.sqrt_mul_sqrt_self F hF0
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr h1) r
  rw [hr.star_eq] at h
  have h2 := (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg).1
  have e : (r * (algebraMap ℝ (Matrix n n ℂ) ‖X‖ - H) * r).trace = (‖X‖ : ℂ) * F.trace - (F * H).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hrr, Matrix.trace_mul_comm,
      Matrix.mul_sub, Matrix.trace_sub, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, Complex.real_smul]
  rw [e, Complex.sub_re, Complex.re_ofReal_mul, e1] at h2
  linarith


namespace CovAux
open scoped Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

open WildeQIT.Covering

lemma measurable_expE (i j : n) : Measurable (fun M : Matrix n n ℂ => NormedSpace.exp M i j) := by
  have h : Continuous (fun M : Matrix n n ℂ => NormedSpace.exp M i j) :=
    (continuous_apply_apply i j).comp continuous_expM
  have h' : @Measurable (n → n → ℂ) ℂ _ _ (fun M : n → n → ℂ => NormedSpace.exp (Matrix.of M) i j) := by
    refine Continuous.measurable ?_
    exact h
  exact h'

omit [DecidableEq n] in
lemma measurable_conj (T A : Matrix n n ℂ) :
    Measurable (fun M : Matrix n n ℂ => T * (M - A) * Tᴴ) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h : (fun M : Matrix n n ℂ => (T * (M - A) * Tᴴ) i j) =
      fun M => ∑ l, (∑ k, T i k * (M k l - A k l)) * Tᴴ l j := by
    funext M; simp only [Matrix.mul_apply, Matrix.sub_apply]
  have h2 : ∀ k l, Measurable (fun M : Matrix n n ℂ => M k l) := fun k l =>
    (measurable_pi_apply l).comp (measurable_pi_apply k)
  have h3 : Measurable (fun M : Matrix n n ℂ => ∑ l, (∑ k, T i k * (M k l - A k l)) * Tᴴ l j) :=
    Finset.measurable_fun_sum _ fun l _ => (Finset.measurable_fun_sum _ fun k _ =>
      ((h2 k l).sub_const _).const_mul _).mul_const _
  rw [← h] at h3
  exact h3

omit [Fintype n] [DecidableEq n] in
lemma measurable_sumM {ι : Type} (s : Finset ι) :
    Measurable (fun M : (s → Matrix n n ℂ) => ∑ k, M k) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  have h : (fun M : (s → Matrix n n ℂ) => (∑ k, M k) i j) = fun M => ∑ k, M k i j := by
    funext M; rw [Matrix.sum_apply]
  have h2 : ∀ k : s, Measurable (fun M : (s → Matrix n n ℂ) => M k i j) := fun k =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
  have h3 : Measurable (fun M : (s → Matrix n n ℂ) => ∑ k, M k i j) :=
    Finset.measurable_fun_sum _ fun k _ => h2 k
  rw [← h] at h3
  exact h3

lemma key {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type} [DecidableEq ι]
    (Y : ι → Ω → Matrix n n ℂ) (hY : ∀ k ω, (Y k ω).IsHermitian)
    (hm : ∀ k, AEMeasurable (Y k) μ) (hindep : iIndepFun Y μ)
    (E : Matrix n n ℂ) (hint : ∀ k i j, Integrable (fun ω => NormedSpace.exp (Y k ω) i j) μ)
    (hE : ∀ k i j, ∫ ω, NormedSpace.exp (Y k ω) i j ∂μ = E i j) (s : Finset ι) :
    Integrable (fun ω => (NormedSpace.exp (∑ k ∈ s, Y k ω)).trace.re) μ ∧
    ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω)).trace.re ∂μ ≤ Fintype.card n * ‖E‖ ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hS : ∀ ω, (∑ k ∈ s, Y k ω).IsHermitian := fun ω => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => hY k ω
    have hSm : ∀ i j, AEMeasurable (fun ω => NormedSpace.exp (∑ k ∈ s, Y k ω) i j) μ := by
      intro i j
      have h1 : AEMeasurable (fun ω => fun k : s => Y k ω) μ :=
        aemeasurable_pi_lambda _ fun k => hm k
      have h2 := ((measurable_expE i j).comp (measurable_sumM (n := n) s)).comp_aemeasurable h1
      refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp]
      rw [Finset.sum_coe_sort s (fun k => Y k ω)]
    have hSi : ∀ i j, Integrable (fun ω => NormedSpace.exp (∑ k ∈ s, Y k ω) i j) μ := fun i j =>
      ih1.mono' (hSm i j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => entry_le_trace (exp_nonneg (hS ω)) i j)
    have hind : ∀ i j, IndepFun (fun ω => NormedSpace.exp (∑ k ∈ s, Y k ω) i j)
        (fun ω => NormedSpace.exp (Y a ω) j i) μ := by
      intro i j
      have h := hindep.indepFun_finset₀ s {a} (by simpa using ha) hm
      have h2 := h.comp ((measurable_expE i j).comp (measurable_sumM (n := n) s))
        ((measurable_expE j i).comp (measurable_pi_apply (⟨a, by simp⟩ : ({a} : Finset ι))))
      have e1 : (fun ω => NormedSpace.exp (∑ k ∈ s, Y k ω) i j) =
          ((fun M : Matrix n n ℂ => NormedSpace.exp M i j) ∘
            fun M : (s → Matrix n n ℂ) => ∑ k, M k) ∘ fun ω (i : s) => Y i ω := by
        funext ω
        simp only [Function.comp]
        rw [Finset.sum_coe_sort s (fun k => Y k ω)]
      rw [e1]
      exact h2
    have hprod : ∀ i j, Integrable (fun ω => NormedSpace.exp (∑ k ∈ s, Y k ω) i j *
        NormedSpace.exp (Y a ω) j i) μ := fun i j => (hind i j).integrable_mul (hSi i j) (hint a j i)
    have htr : ∀ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace =
        ∑ i, ∑ j, NormedSpace.exp (∑ k ∈ s, Y k ω) i j * NormedSpace.exp (Y a ω) j i := fun ω => rfl
    have hbd : Integrable (fun ω =>
        (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace) μ := by
      simp_rw [htr]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j
    have hle : ∀ ω, (NormedSpace.exp (∑ k ∈ insert a s, Y k ω)).trace.re ≤
        (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace.re := fun ω => by
      rw [Finset.sum_insert ha, add_comm]
      exact golden_thompson (hS ω) (hY a ω)
    have hIS : ∀ ω, (∑ k ∈ insert a s, Y k ω).IsHermitian := fun ω => by
      rw [Finset.sum_insert ha]; exact (hY a ω).add (hS ω)
    have hnn : ∀ {M : Matrix n n ℂ}, 0 ≤ M → 0 ≤ M.trace.re := fun h =>
      (Complex.le_def.mp (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg).1
    have hIm : AEStronglyMeasurable (fun ω => (NormedSpace.exp (∑ k ∈ insert a s, Y k ω)).trace.re) μ := by
      have h1 : AEMeasurable (fun ω => fun k : (insert a s : Finset ι) => Y k ω) μ :=
        aemeasurable_pi_lambda _ fun k => hm k
      have h2 : ∀ i, AEMeasurable (fun ω => NormedSpace.exp (∑ k ∈ insert a s, Y k ω) i i) μ := by
        intro i
        have h2 := ((measurable_expE i i).comp
          (measurable_sumM (n := n) (insert a s))).comp_aemeasurable h1
        refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Function.comp]
        rw [Finset.sum_coe_sort (insert a s) (fun k => Y k ω)]
      have h3 : AEMeasurable (fun ω => (NormedSpace.exp (∑ k ∈ insert a s, Y k ω)).trace) μ :=
        Finset.aemeasurable_fun_sum Finset.univ (fun i _ => h2 i)
      exact (Complex.measurable_re.comp_aemeasurable h3).aestronglyMeasurable
    have hI : Integrable (fun ω => (NormedSpace.exp (∑ k ∈ insert a s, Y k ω)).trace.re) μ := by
      refine hbd.re.mono' hIm (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hnn (exp_nonneg (hIS ω)))]
      exact hle ω
    refine ⟨hI, ?_⟩
    let F : Matrix n n ℂ := Matrix.of fun i j => ∫ ω, NormedSpace.exp (∑ k ∈ s, Y k ω) i j ∂μ
    have hFtr : F.trace.re = ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω)).trace.re ∂μ := by
      have h1 : F.trace = ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω)).trace ∂μ := by
        simp only [Matrix.trace, Matrix.diag, F, Matrix.of_apply]
        rw [integral_finsetSum _ fun i _ => hSi i i]
      rw [h1]
      exact (integral_re (𝕜 := ℂ) (integrable_finsetSum _ fun i _ => hSi i i)).symm
    have hF : F.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · ext i j
        simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply]
        rw [Complex.star_def, ← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        exact (exp_isHermitian (hS ω)).apply i j
      · have h1 : star x ⬝ᵥ F *ᵥ x =
            ∫ ω, star x ⬝ᵥ (NormedSpace.exp (∑ k ∈ s, Y k ω)) *ᵥ x ∂μ := by
          simp only [dotProduct, Matrix.mulVec, F, Matrix.of_apply]
          rw [integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
            (hSi i j).mul_const _).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_finsetSum _ fun j _ => (hSi i j).mul_const _]
          simp_rw [integral_mul_const]
        rw [h1]
        exact integral_nonneg fun ω =>
          (Matrix.nonneg_iff_posSemidef.mp (exp_nonneg (hS ω))).dotProduct_mulVec_nonneg x
    have hint2 : ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace.re ∂μ =
        (F * E).trace.re := by
      have h1 : ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace ∂μ =
          (F * E).trace := by
        simp_rw [htr]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hprod i j, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hind i j).integral_fun_mul_eq_mul_integral (hSi i j).1 (hint a j i).1, hE]
        rfl
      rw [← h1]
      exact integral_re (𝕜 := ℂ) hbd
    calc ∫ ω, (NormedSpace.exp (∑ k ∈ insert a s, Y k ω)).trace.re ∂μ
        ≤ ∫ ω, (NormedSpace.exp (∑ k ∈ s, Y k ω) * NormedSpace.exp (Y a ω)).trace.re ∂μ :=
          integral_mono hI hbd.re hle
      _ = (F * E).trace.re := hint2
      _ ≤ ‖E‖ * F.trace.re := trace_pairing F E hF
      _ ≤ ‖E‖ * (Fintype.card n * ‖E‖ ^ s.card) := by
          rw [hFtr]; exact mul_le_mul_of_nonneg_left ih2 (norm_nonneg _)
      _ = _ := by rw [Finset.card_insert_of_notMem ha]; ring

end CovAux

open WildeQIT.Covering CovAux in
theorem solution {Ω n : Type} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℕ)
    (X : Ω → Matrix n n ℂ) (Xs : Fin K → Ω → Matrix n n ℂ)
    (hXherm : ∀ ω, (X ω).IsHermitian) (hXsherm : ∀ k ω, (Xs k ω).IsHermitian)
    (hindep : iIndepFun Xs μ) (hident : ∀ k, IdentDistrib (Xs k) X μ μ)
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (T : Matrix n n ℂ) (hT : IsUnit T)
    (hint : ∀ i j, Integrable (fun ω => cfc Real.exp (T * (X ω - A) * Tᴴ) i j) μ) :
    (μ {ω | ¬ ((K : ℂ) • A - ∑ k, Xs k ω).PosSemidef}).toReal ≤
      (Fintype.card n : ℝ) *
        opNorm (expectation μ (fun ω => cfc Real.exp (T * (X ω - A) * Tᴴ))) ^ K := by
  have hconj : ∀ M : Matrix n n ℂ, M.IsHermitian → (T * (M - A) * Tᴴ).IsHermitian := fun M hM =>
    Matrix.isHermitian_mul_mul_conjTranspose T (hM.sub hA)
  have hcfc : ∀ ω, cfc Real.exp (T * (X ω - A) * Tᴴ) = NormedSpace.exp (T * (X ω - A) * Tᴴ) :=
    fun ω => cfc_exp_eq (hconj _ (hXherm ω))
  simp_rw [hcfc] at hint ⊢
  let Y : Fin K → Ω → Matrix n n ℂ := fun k ω => T * (Xs k ω - A) * Tᴴ
  have hid : ∀ k i j, IdentDistrib (fun ω => NormedSpace.exp (Y k ω) i j)
      (fun ω => NormedSpace.exp (T * (X ω - A) * Tᴴ) i j) μ μ := fun k i j =>
    (hident k).comp ((measurable_expE i j).comp (measurable_conj T A))
  have hk := key μ Y (fun k ω => hconj _ (hXsherm k ω))
    (fun k => (measurable_conj T A).comp_aemeasurable (hident k).aemeasurable_fst)
    (hindep.comp (fun _ M => T * (M - A) * Tᴴ) fun _ => measurable_conj T A)
    (expectation μ (fun ω => NormedSpace.exp (T * (X ω - A) * Tᴴ)))
    (fun k i j => (hid k i j).integrable_iff.mpr (hint i j))
    (fun k i j => (hid k i j).integral_eq) Finset.univ
  obtain ⟨h1, h2⟩ := hk
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have hsumY : ∀ ω, -(∑ k, Y k ω) = T * ((K : ℂ) • A - ∑ k, Xs k ω) * star T := by
    intro ω
    have : ∑ k, Y k ω = T * (∑ k, (Xs k ω - A)) * Tᴴ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← neg_mul, ← mul_neg, neg_sub, Matrix.star_eq_conjTranspose, Nat.cast_smul_eq_nsmul]
  have hYh : ∀ ω, (∑ k, Y k ω).IsHermitian := fun ω => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ => hconj _ (hXsherm k ω)
  have hsub : {ω | ¬ ((K : ℂ) • A - ∑ k, Xs k ω).PosSemidef} ⊆
      {ω | 1 ≤ (NormedSpace.exp (∑ k, Y k ω)).trace.re} := by
    intro ω hω
    refine one_le_trace_exp (hYh ω) fun h => hω ?_
    rw [hsumY] at h
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hT).mp h
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall fun ω =>
      (Complex.le_def.mp (Matrix.nonneg_iff_posSemidef.mp (exp_nonneg (hYh ω))).trace_nonneg).1)
    h1 1
  rw [one_mul] at hmk
  exact (measureReal_mono hsub).trans (hmk.trans h2)
