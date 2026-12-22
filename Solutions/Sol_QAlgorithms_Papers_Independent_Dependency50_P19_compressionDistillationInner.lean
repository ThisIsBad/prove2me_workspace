import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

set_option autoImplicit false

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix QAlgorithms
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section basics
variable {m n k ι : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype ι]

/-- squared 2-norm -/
def nsq (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nsq_nonneg (v : n → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => by positivity

lemma nsq_dot (v : n → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  simp only [nsq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']; simp

lemma cs_dot (v w : n → ℂ) : ‖star v ⬝ᵥ w‖ ^ 2 ≤ nsq v * nsq w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have e : ∀ u : n → ℂ, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ n)‖ ^ 2 = nsq u := fun u => by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [← e, ← e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- contraction -/
def Con (K : Matrix m n ℂ) : Prop := ∀ v : n → ℂ, nsq (K *ᵥ v) ≤ nsq v

lemma Con.mul {K : Matrix m n ℂ} {L : Matrix n k ℂ} (hK : Con K) (hL : Con L) : Con (K * L) := by
  intro v; rw [← mulVec_mulVec]; exact (hK _).trans (hL _)

lemma con_one [DecidableEq n] : Con (1 : Matrix n n ℂ) := fun v => by simp

lemma Con.neg {K : Matrix m n ℂ} (hK : Con K) : Con (-K) := by
  intro v; have := hK v; simpa [nsq, neg_mulVec] using this

lemma nsq_smul (c : ℂ) (v : n → ℂ) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  simp [nsq, mul_pow, Finset.mul_sum]

lemma Con.smul {K : Matrix m n ℂ} (hK : Con K) {c : ℂ} (hc : ‖c‖ ≤ 1) : Con (c • K) := by
  intro v
  rw [smul_mulVec, nsq_smul]
  have h1 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  have := hK v; have := nsq_nonneg (K *ᵥ v); nlinarith

lemma Con.star {K : Matrix m n ℂ} (hK : Con K) : Con Kᴴ := by
  intro w
  have h1 : (nsq (Kᴴ *ᵥ w) : ℂ) = Star.star w ⬝ᵥ (K *ᵥ (Kᴴ *ᵥ w)) := by
    rw [← nsq_dot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have h2 := cs_dot w (K *ᵥ (Kᴴ *ᵥ w))
  rw [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  have h3 := hK (Kᴴ *ᵥ w)
  have h4 := nsq_nonneg (Kᴴ *ᵥ w)
  have h5 := nsq_nonneg w
  by_contra hc
  push Not at hc
  have : nsq w * nsq (K *ᵥ Kᴴ *ᵥ w) ≤ nsq w * nsq (Kᴴ *ᵥ w) := by gcongr
  nlinarith

lemma con_of_iso [DecidableEq n] {K : Matrix m n ℂ} (h : Kᴴ * K = 1) : Con K := by
  intro v
  have : (nsq (K *ᵥ v) : ℂ) = nsq v := by
    rw [← nsq_dot, ← nsq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact le_of_eq (by exact_mod_cast this)

lemma con_diag [DecidableEq n] {d : n → ℂ} (h : ∀ i, ‖d i‖ ≤ 1) : Con (diagonal d) := by
  intro v
  unfold nsq; gcongr with i
  rw [mulVec_diagonal, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i)

lemma con_tr_psd {K P : Matrix n n ℂ} (hK : Con K) (hP : P.PosSemidef) :
    ‖(K * P).trace‖ ≤ P.trace.re := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  rw [star_eq_conjTranspose]
  have e1 : (K * (Bᴴ * B)).trace = ∑ i, star (fun j => Bᴴ j i) ⬝ᵥ (K *ᵥ fun j => Bᴴ j i) := by
    rw [← mul_assoc, trace_mul_comm, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, dotProduct, mulVec]
  have e2 : (Bᴴ * B).trace.re = ∑ i, nsq (fun j => Bᴴ j i) := by
    rw [trace_mul_comm, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := nsq_dot (fun j => Bᴴ j i)
    have h2 : (B * Bᴴ).diag i = star (fun j => Bᴴ j i) ⬝ᵥ (fun j => Bᴴ j i) := by
      simp [Matrix.mul_apply, dotProduct]
    rw [h2, this, Complex.ofReal_re]
  rw [e1, e2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have := cs_dot (fun j => Bᴴ j i) (K *ᵥ fun j => Bᴴ j i)
  have h3 := hK (fun j => Bᴴ j i)
  have h4 := nsq_nonneg (fun j => Bᴴ j i)
  refine le_of_sq_le_sq (this.trans ?_) h4
  rw [sq]; gcongr

/-- polar decomposition -/
lemma polar [DecidableEq n] (M : Matrix n n ℂ) : ∃ U P : Matrix n n ℂ, Uᴴ * U = 1 ∧ P.PosSemidef ∧
    M = U * P ∧ (P.trace.re = traceNorm M) := by
  set P := cfc Real.sqrt (Mᴴ * M) with hP
  have hMM : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  have hPp : P.PosSemidef := by
    rw [← nonneg_iff_posSemidef]; exact cfc_nonneg fun x _ => Real.sqrt_nonneg x
  have hPP : P * P = Mᴴ * M := by
    rw [hP, ← cfc_mul Real.sqrt Real.sqrt _ (by cfc_cont_tac) (by cfc_cont_tac)]
    conv_rhs => rw [← cfc_id' ℝ (Mᴴ * M) hMM.isHermitian]
    refine cfc_congr fun x hx => ?_
    have : 0 ≤ x := spectrum_nonneg_of_nonneg hMM.nonneg hx
    simp [Real.mul_self_sqrt this]
  let f : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := toEuclideanLin P
  let g : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := toEuclideanLin M
  have hnorm : ∀ v, ‖f v‖ = ‖g v‖ := by
    intro v
    have h1 : ∀ A : Matrix n n ℂ, ((‖toEuclideanLin A v‖ ^ 2 : ℝ) : ℂ) =
        star (WithLp.ofLp v) ⬝ᵥ ((Aᴴ * A) *ᵥ WithLp.ofLp v) := by
      intro A
      rw [EuclideanSpace.norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, nsq_dot]
      rfl
    have h2 : ((‖f v‖ ^ 2 : ℝ) : ℂ) = ((‖g v‖ ^ 2 : ℝ) : ℂ) := by
      rw [h1, h1, hPp.isHermitian.eq, hPP]
    have h3 : ‖f v‖ ^ 2 = ‖g v‖ ^ 2 := by exact_mod_cast h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← norm_eq_zero, ← hnorm, hv, norm_zero]
  let L0 : LinearMap.range f →ₗ[ℂ] EuclideanSpace ℂ n :=
    ((LinearMap.ker f).liftQ g hker) ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  have hL0 : ∀ v, L0 ⟨f v, LinearMap.mem_range_self f v⟩ = g v := by
    intro v
    have : f.quotKerEquivRange.symm ⟨f v, LinearMap.mem_range_self f v⟩ =
        (LinearMap.ker f).mkQ v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [L0, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    rfl
  let L : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ n := ⟨L0, by
    rintro ⟨_, v, rfl⟩
    rw [hL0, ← hnorm]; rfl⟩
  let W := L.extend
  let U : Matrix n n ℂ := toEuclideanLin.symm W.toLinearMap
  have hUW : ∀ v, toEuclideanLin U v = W v := fun v => by simp [U]
  refine ⟨U, P, ?_, hPp, ?_, rfl⟩
  · have h1 : ∀ v w : n → ℂ, star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
      intro v w
      have := W.inner_map_map (WithLp.toLp 2 v) (WithLp.toLp 2 w)
      rw [← hUW, ← hUW, show toEuclideanLin U (WithLp.toLp 2 v) = WithLp.toLp 2 (U *ᵥ v) from rfl,
        show toEuclideanLin U (WithLp.toLp 2 w) = WithLp.toLp 2 (U *ᵥ w) from rfl,
        EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp] at this
      rw [dotProduct_comm, this, dotProduct_comm]
    ext i j
    have := h1 (Pi.single i 1) (Pi.single j 1)
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  · apply toEuclideanLin.injective
    ext1 v
    have h1 : toEuclideanLin (U * P) v = toEuclideanLin U (f v) := by
      simp [f, toEuclideanLin_apply, mulVec_mulVec]
    rw [h1, hUW]
    have := L.extend_apply ⟨f v, LinearMap.mem_range_self f v⟩
    rw [show W (f v) = _ from this]
    exact (hL0 v).symm

lemma tn_ge [DecidableEq n] {K : Matrix n n ℂ} (hK : Con K) (M : Matrix n n ℂ) :
    ‖(K * M).trace‖ ≤ traceNorm M := by
  obtain ⟨U, P, hU, hP, hM, ht⟩ := polar M
  rw [← ht]; conv_lhs => rw [hM]
  rw [← mul_assoc]
  exact con_tr_psd (hK.mul (con_of_iso hU)) hP

lemma tn_att [DecidableEq n] (M : Matrix n n ℂ) : ∃ K : Matrix n n ℂ, Kᴴ * K = 1 ∧ Con K ∧
    (K * M).trace = traceNorm M := by
  obtain ⟨U, P, hU, hP, hM, ht⟩ := polar M
  refine ⟨Uᴴ, by simpa using mul_eq_one_comm.1 hU, (con_of_iso hU).star, ?_⟩
  rw [← ht]; conv_lhs => rw [hM]
  rw [← mul_assoc, hU, one_mul]
  have := hP.isHermitian
  have h2 : star P.trace = P.trace := by rw [← trace_conjTranspose, this.eq]
  exact (Complex.conj_eq_iff_re.1 h2).symm

lemma tn_le [DecidableEq n] {M : Matrix n n ℂ} {c : ℝ} (h : ∀ K : Matrix n n ℂ, Con K → ‖(K * M).trace‖ ≤ c) :
    traceNorm M ≤ c := by
  obtain ⟨K, -, hK, h1⟩ := tn_att M
  have := h K hK
  rw [h1, Complex.norm_real] at this
  exact (le_abs_self _).trans this

lemma tn_nonneg [DecidableEq n] (M : Matrix n n ℂ) : 0 ≤ traceNorm M :=
  (norm_nonneg _).trans (tn_ge con_one M)

lemma tn_add [DecidableEq n] (M N : Matrix n n ℂ) : traceNorm (M + N) ≤ traceNorm M + traceNorm N := by
  refine tn_le fun K hK => ?_
  rw [mul_add, trace_add]
  exact (norm_add_le _ _).trans (add_le_add (tn_ge hK _) (tn_ge hK _))

lemma tn_neg [DecidableEq n] (M : Matrix n n ℂ) : traceNorm (-M) = traceNorm M := by
  simp [traceNorm]

lemma tn_sub_comm [DecidableEq n] (M N : Matrix n n ℂ) : traceNorm (M - N) = traceNorm (N - M) := by
  rw [← tn_neg, neg_sub]

lemma tn_tri [DecidableEq n] (A B C : Matrix n n ℂ) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  have := tn_add (A - B) (B - C); simpa using this

lemma tn_smul [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ) : traceNorm (c • M) ≤ ‖c‖ * traceNorm M := by
  refine tn_le fun K hK => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul]
  gcongr; exact tn_ge hK _

lemma tn_psd [DecidableEq n] {M : Matrix n n ℂ} (h : M.PosSemidef) : traceNorm M = M.trace.re := by
  refine le_antisymm (tn_le fun K hK => con_tr_psd hK h) ?_
  have := tn_ge con_one M
  rw [one_mul] at this
  exact (Complex.re_le_norm _).trans this

/-- Hilbert-Schmidt squared norm -/
def hs (M : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

lemma hs_nonneg (M : Matrix m n ℂ) : 0 ≤ hs M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma hs_eq (M : Matrix m n ℂ) : (Mᴴ * M).trace = (hs M : ℂ) := by
  simp only [hs, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']; simp

lemma hs_con {K : Matrix m n ℂ} (hK : Con K) (A : Matrix n k ℂ) : hs (K * A) ≤ hs A := by
  unfold hs
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖A i j‖ ^ 2)]
  exact Finset.sum_le_sum fun j _ => hK (fun i => A i j)

lemma tr_cs (A : Matrix m n ℂ) (M : Matrix n m ℂ) : ‖(A * M).trace‖ ^ 2 ≤ hs A * hs M := by
  have h := cs_dot (fun p : m × n => star (A p.1 p.2)) (fun p : m × n => M p.2 p.1)
  have e1 : star (fun p : m × n => star (A p.1 p.2)) ⬝ᵥ (fun p : m × n => M p.2 p.1) = (A * M).trace := by
    simp [dotProduct, Fintype.sum_prod_type, trace, Matrix.mul_apply]
  have e2 : nsq (fun p : m × n => star (A p.1 p.2)) = hs A := by
    simp [nsq, hs, Fintype.sum_prod_type]
  have e3 : nsq (fun p : m × n => M p.2 p.1) = hs M := by
    simp only [nsq, hs, Fintype.sum_prod_type]; exact Finset.sum_comm
  rwa [e1, e2, e3] at h

lemma tn_hs [DecidableEq n] (P M : Matrix n n ℂ) (h : P * M = M) :
    traceNorm M ^ 2 ≤ hs P * hs M := by
  obtain ⟨K, -, hK, h1⟩ := tn_att M
  rw [← h, ← mul_assoc] at h1
  have := tr_cs (K * P) M
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, h] at this
  exact this.trans (mul_le_mul_of_nonneg_right (hs_con hK P) (hs_nonneg M))

lemma hs_one [DecidableEq n] : hs (1 : Matrix n n ℂ) = Fintype.card n := by
  simp [hs, Matrix.one_apply, apply_ite]

end basics
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix QAlgorithms
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section pures
variable {m n k ι : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype ι]

/-- outer product -/
def ou (u w : n → ℂ) : Matrix n n ℂ := fun i j => u i * conj (w j)

lemma pd_eq (ψ : EuclideanSpace ℂ n) : pureDensity ψ = ou (fun i => ψ i) (fun i => ψ i) := rfl

lemma tr_K_ou (K : Matrix n n ℂ) (u w : n → ℂ) : (K * ou u w).trace = star w ⬝ᵥ (K *ᵥ u) := by
  simp only [trace, diag_apply, Matrix.mul_apply, ou, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def]; ring

lemma tn_ou [DecidableEq n] (u w : n → ℂ) : traceNorm (ou u w) ≤ √(nsq u * nsq w) := by
  refine tn_le fun K hK => ?_
  rw [tr_K_ou]
  apply Real.le_sqrt_of_sq_le
  refine (cs_dot _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hK u) (nsq_nonneg w)

lemma nsq_add (u w : n → ℂ) : nsq (u + w) = nsq u + nsq w + 2 * (star u ⬝ᵥ w).re := by
  have h := nsq_dot (u + w)
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, nsq_dot, nsq_dot] at h
  have h2 : star w ⬝ᵥ u = conj (star u ⬝ᵥ w) := by
    rw [← RCLike.star_def, star_dotProduct]
  have := congrArg Complex.re h
  rw [h2] at this
  simp at this; linarith

lemma nsq_neg (u : n → ℂ) : nsq (-u) = nsq u := by simp [nsq]

lemma pure_sub [DecidableEq n] (u w : n → ℂ) (hu : nsq u = 1) (hw : nsq w = 1) :
    traceNorm (ou u u - ou w w) ≤ 2 * √(1 - (star u ⬝ᵥ w).re ^ 2) := by
  set c := (star u ⬝ᵥ w).re with hc
  have e : ou u u - ou w w = (1/2 : ℂ) • (ou (u + w) (u - w) + ou (u - w) (u + w)) := by
    ext i j; simp [ou]; ring
  have h1 : nsq (u + w) = 2 + 2 * c := by rw [nsq_add, hu, hw]; ring
  have h2 : nsq (u - w) = 2 - 2 * c := by
    rw [sub_eq_add_neg, nsq_add, nsq_neg, hu, hw]; simp; linarith
  have h3 : √((2 + 2 * c) * (2 - 2 * c)) = 2 * √(1 - c ^ 2) := by
    rw [show (2 + 2 * c) * (2 - 2 * c) = 2 ^ 2 * (1 - c ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [e]
  refine (tn_smul _ _).trans ?_
  have := (tn_add (ou (u + w) (u - w)) (ou (u - w) (u + w))).trans (add_le_add (tn_ou _ _) (tn_ou _ _))
  rw [h1, h2, mul_comm (2 - 2 * c), h3] at this
  norm_num
  linarith

lemma ou_phase (u : n → ℂ) (c : ℂ) (hc : ‖c‖ = 1) : ou (c • u) (c • u) = ou u u := by
  ext i j
  simp only [ou, Pi.smul_apply, smul_eq_mul, map_mul]
  have : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  linear_combination (u i * conj (u j)) * this

lemma pure_sub_abs [DecidableEq n] (u w : n → ℂ) (hu : nsq u = 1) (hw : nsq w = 1) :
    traceNorm (ou u u - ou w w) ≤ 2 * √(1 - ‖star u ⬝ᵥ w‖ ^ 2) := by
  obtain ⟨c, hc, h⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * (star u ⬝ᵥ w) = ‖star u ⬝ᵥ w‖ := by
    by_cases h0 : star u ⬝ᵥ w = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have : (‖star u ⬝ᵥ w‖ : ℂ) ≠ 0 := by simpa using h0
      refine ⟨conj (star u ⬝ᵥ w) / ‖star u ⬝ᵥ w‖, by simp [h0], ?_⟩
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one]
  have h2 := pure_sub u (c • w) hu (by rw [nsq_smul, hc, hw]; norm_num)
  rw [ou_phase w c hc, dotProduct_smul, smul_eq_mul, h, Complex.ofReal_re] at h2
  exact h2

/-- Powers–Størmer -/
lemma powers_stormer [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * A).trace.re + (B * B).trace.re - 2 * (A * B).trace.re ≤ traceNorm (A * A - B * B) := by
  have hD : (A - B).IsHermitian := hA.isHermitian.sub hB.isHermitian
  set V : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ) with hV
  set d := hD.eigenvalues with hd
  have hVV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hVV
  have hspec : A - B = V * diagonal (fun i => (d i : ℂ)) * Vᴴ := by
    have := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set A' := Vᴴ * A * V with hA'
  set B' := Vᴴ * B * V with hB'
  have hAB : A' - B' = diagonal (fun i => (d i : ℂ)) := by
    have : A' - B' = Vᴴ * (A - B) * V := by simp [hA', hB', mul_sub, sub_mul]
    rw [this, hspec]
    calc _ = (Vᴴ * V) * diagonal (fun i => (d i : ℂ)) * (Vᴴ * V) := by simp only [mul_assoc]
      _ = _ := by rw [hVV]; simp
  have hAp : A'.PosSemidef := hA.conjTranspose_mul_mul_same V
  have hBp : B'.PosSemidef := hB.conjTranspose_mul_mul_same V
  have conjmul : ∀ X Y : Matrix n n ℂ, (Vᴴ * X * V) * (Vᴴ * Y * V) = Vᴴ * (X * Y) * V := by
    intro X Y
    calc _ = Vᴴ * X * (V * Vᴴ) * Y * V := by simp only [mul_assoc]
      _ = _ := by rw [hVV']; simp only [mul_assoc, mul_one, one_mul]
  have conjtr : ∀ X : Matrix n n ℂ, (Vᴴ * X * V).trace = X.trace := by
    intro X; rw [trace_mul_comm, ← mul_assoc, hVV', one_mul]
  let s : n → ℂ := fun i => ((SignType.sign (d i) : ℝ) : ℂ)
  let K : Matrix n n ℂ := V * diagonal s * Vᴴ
  have hK : Con K := by
    refine ((con_of_iso hVV).mul (con_diag fun i => ?_)).mul (con_of_iso hVV).star
    simp only [s, Complex.norm_real]
    rcases lt_trichotomy (d i) 0 with h | h | h <;> simp [h]
  have h1 := tn_ge hK (A * A - B * B)
  have h2 : (K * (A * A - B * B)).trace = ∑ i, s i * (A' * A' - B' * B') i i := by
    have : A' * A' - B' * B' = Vᴴ * (A * A - B * B) * V := by
      rw [conjmul, conjmul]; simp [mul_sub, sub_mul]
    rw [this]
    have e : (K * (A * A - B * B)).trace = (diagonal s * (Vᴴ * (A * A - B * B) * V)).trace := by
      simp only [K]
      rw [mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
    rw [e]; simp [trace, diagonal_mul]
  have h3 : ∀ i, (A' * A' - B' * B') i i = d i * (A' i i + B' i i) := by
    intro i
    have e : A' * A' - B' * B' = (1/2 : ℂ) • ((A' - B') * (A' + B') + (A' + B') * (A' - B')) := by
      rw [mul_add, sub_mul, sub_mul, add_mul, mul_sub, mul_sub]
      ext i j; simp; ring
    rw [e, hAB]; simp [diagonal_mul, mul_diagonal]; ring
  have ha : ∀ i, 0 ≤ (A' i i).re := fun i => (Complex.le_def.1 (hAp.diag_nonneg (i := i))).1
  have hb : ∀ i, 0 ≤ (B' i i).re := fun i => (Complex.le_def.1 (hBp.diag_nonneg (i := i))).1
  have hdi : ∀ i, (A' i i).re - (B' i i).re = d i := by
    intro i; have := congrFun (congrFun hAB i) i
    have := congrArg Complex.re this
    simpa using this
  have h4 : (A * A).trace.re + (B * B).trace.re - 2 * (A * B).trace.re = ∑ i, d i ^ 2 := by
    have e : ((A - B) * (A - B)).trace = ∑ i, ((d i : ℂ)) ^ 2 := by
      rw [← conjtr, ← conjmul]
      have : Vᴴ * (A - B) * V = A' - B' := by simp [hA', hB', mul_sub, sub_mul]
      rw [this, hAB, diagonal_mul_diagonal, trace_diagonal]; simp [sq]
    have e2 : ((A - B) * (A - B)).trace = (A * A).trace + (B * B).trace - 2 * (A * B).trace := by
      rw [mul_sub, sub_mul, sub_mul]; simp only [trace_sub]; rw [trace_mul_comm B A]; ring
    rw [e2] at e
    have := congrArg Complex.re e
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_sum] at this
    norm_num at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h4]
  refine le_trans ?_ ((Complex.re_le_norm _).trans h1)
  rw [h2, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h3]
  have : (s i * (↑(d i) * (A' i i + B' i i))).re = |d i| * ((A' i i).re + (B' i i).re) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sign_mul_self]; simp
  rw [this, ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← hdi i, abs_le]; constructor <;> linarith [ha i, hb i]

/-- rectangular left polar decomposition with a contraction -/
lemma rpolar [DecidableEq m] (X : Matrix m n ℂ) : ∃ (A : Matrix m m ℂ) (U : Matrix m n ℂ),
    A.PosSemidef ∧ Con U ∧ A * A = X * Xᴴ ∧ X * Uᴴ = A := by
  have hH : (X * Xᴴ).PosSemidef := posSemidef_self_mul_conjTranspose X
  set V : Matrix m m ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix m m ℂ) with hV
  set l := hH.isHermitian.eigenvalues with hl
  have hl0 : ∀ i, 0 ≤ l i := hH.eigenvalues_nonneg
  have hVV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hVV
  have hspec : X * Xᴴ = V * diagonal (fun i => (l i : ℂ)) * Vᴴ := by
    have := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set X' := Vᴴ * X with hX'
  have hXX : X' * X'ᴴ = diagonal (fun i => (l i : ℂ)) := by
    rw [hX', conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Vᴴ * (X * Xᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * V) * diagonal (fun i => (l i : ℂ)) * (Vᴴ * V) := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV]; simp
  let r : m → ℂ := fun i => ((√(l i) : ℝ) : ℂ)
  let q : m → ℂ := fun i => (((√(l i))⁻¹ : ℝ) : ℂ)
  have hcq : ∀ i, star (q i) = q i := fun i => Complex.conj_ofReal _
  set U' := diagonal q * X' with hU'
  have hU'U : X' * U'ᴴ = diagonal r := by
    rw [hU', conjTranspose_mul, ← Matrix.mul_assoc, hXX, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, hcq, q, r]
    rw [← Complex.ofReal_mul]; congr 1
    rcases eq_or_lt_of_le (hl0 i) with h | h
    · rw [← h]; simp
    · have := Real.sqrt_pos.2 h
      field_simp; rw [Real.sq_sqrt h.le]
  have hUs : Con U'ᴴ := by
    intro w
    have h1 : (nsq (U'ᴴ *ᵥ w) : ℂ) = star w ⬝ᵥ ((U' * U'ᴴ) *ᵥ w) := by
      rw [← nsq_dot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
    have h2 : U' * U'ᴴ = diagonal (fun i => q i * r i) := by
      conv_lhs => rw [show U' * U'ᴴ = diagonal q * (X' * U'ᴴ) by rw [← Matrix.mul_assoc]]
      rw [hU'U, diagonal_mul_diagonal]
    have h3 := cs_dot w ((U' * U'ᴴ) *ᵥ w)
    rw [← h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, h2] at h3
    have h4 : Con (diagonal (fun i => q i * r i)) := con_diag fun i => by
      simp only [q, r]; rw [← Complex.ofReal_mul, Complex.norm_real]
      by_cases h : √(l i) = 0
      · simp [h]
      · rw [inv_mul_cancel₀ h]; simp
    have h5 := h4 w
    refine le_of_sq_le_sq (h3.trans ?_) (nsq_nonneg w)
    rw [sq]; exact mul_le_mul_of_nonneg_left h5 (nsq_nonneg w)
  refine ⟨V * diagonal r * Vᴴ, V * U', ?_, (con_of_iso hVV).mul (by simpa using hUs.star), ?_, ?_⟩
  · refine PosSemidef.mul_mul_conjTranspose_same ?_ V
    rw [posSemidef_diagonal_iff]
    intro i; simp only [r]; exact_mod_cast Real.sqrt_nonneg _
  · calc _ = V * (diagonal r * (Vᴴ * V) * diagonal r) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hVV, Matrix.mul_one, diagonal_mul_diagonal, hspec]
        congr 3; ext i; simp only [r]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 i)]
  · have : X = V * X' := by rw [hX', ← Matrix.mul_assoc, hVV', Matrix.one_mul]
    conv_lhs => rw [this]
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V, hU'U]

lemma trx (X : Matrix m k ℂ) : (X * Xᴴ).trace.re = hs X := by
  rw [trace_mul_comm, hs_eq, Complex.ofReal_re]

/-- Uhlmann, isometry version -/
lemma uhlmann [DecidableEq m] [DecidableEq n] [DecidableEq k] (X : Matrix m n ℂ) (Y : Matrix m k ℂ)
    (hX : hs X = 1) (hY : hs Y = 1) (hc : Fintype.card n ≤ Fintype.card k) (e : ℝ)
    (h : traceNorm (X * Xᴴ - Y * Yᴴ) ≤ e) :
    ∃ V : Matrix k n ℂ, Vᴴ * V = 1 ∧
      traceNorm (ou (fun p : m × k => (X * Vᵀ) p.1 p.2) (fun p : m × k => (X * Vᵀ) p.1 p.2) -
        ou (fun p : m × k => Y p.1 p.2) (fun p : m × k => Y p.1 p.2)) ≤ 2 * √e := by
  obtain ⟨A, U, hA, hU, hAA, hXU⟩ := rpolar X
  obtain ⟨B, W, hB, hW, hBB, hYW⟩ := rpolar Y
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  let J : Matrix k n ℂ := fun a b => if a = j b then 1 else 0
  have hJa : ∀ a b, Jᴴ a b = if b = j a then 1 else 0 := by
    intro a b
    show star (J b a) = _
    simp only [J]; split_ifs <;> simp
  have hJ : Jᴴ * J = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (j b)]
    · rw [hJa]; simp [J, eq_comm]
    · intro c _ hc; simp [J, hc]
    · simp
  set Z := Yᴴ * X with hZ
  obtain ⟨Q, hQ, hQc, hQt⟩ := tn_att (Z * Jᴴ)
  have hQ' : Q * Qᴴ = 1 := mul_eq_one_comm.1 hQ
  set c := traceNorm (Z * Jᴴ) with hcdef
  have hc0 : 0 ≤ c := tn_nonneg _
  have hge : (A * B).trace.re ≤ c := by
    have h1 := tn_ge ((con_of_iso hJ).mul (hU.star.mul hW)) (Z * Jᴴ)
    have h2 : (J * (Uᴴ * W) * (Z * Jᴴ)).trace = (A * B).trace := by
      calc _ = ((J * (Uᴴ * W * Z)) * Jᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * W * Z).trace := by rw [trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
        _ = (Uᴴ * ((W * Yᴴ) * X)).trace := by rw [hZ]; simp only [Matrix.mul_assoc]
        _ = ((W * Yᴴ) * (X * Uᴴ)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (B * A).trace := by
          rw [hXU, show W * Yᴴ = (Y * Wᴴ)ᴴ by simp [conjTranspose_mul], hYW, hB.isHermitian.eq]
        _ = _ := trace_mul_comm _ _
    rw [h2] at h1
    exact (Complex.re_le_norm _).trans h1
  have hps := powers_stormer hA hB
  rw [hAA, hBB] at hps
  rw [trx, trx, hX, hY] at hps
  have hce : 1 - e / 2 ≤ c := by linarith
  have he0 : 0 ≤ e := (tn_nonneg _).trans h
  refine ⟨(Jᴴ * Q)ᵀ, ?_, ?_⟩
  · have h1 : (Jᴴ * Q) * (Jᴴ * Q)ᴴ = 1 := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      calc _ = Jᴴ * (Q * Qᴴ) * J := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ', Matrix.mul_one, hJ]
    have h2 : ((Jᴴ * Q)ᵀ)ᴴ * (Jᴴ * Q)ᵀ = ((Jᴴ * Q) * (Jᴴ * Q)ᴴ)ᵀ := by
      ext i k; simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, mul_comm]
    rw [h2, h1, transpose_one]
  · rw [transpose_transpose, tn_sub_comm]
    set S := X * (Jᴴ * Q) with hS
    have nv : ∀ T : Matrix m k ℂ, nsq (fun p : m × k => T p.1 p.2) = hs T := by
      intro T; simp [nsq, hs, Fintype.sum_prod_type]
    have hS1 : hs S = 1 := by
      have : S * Sᴴ = X * Xᴴ := by
        rw [hS]; simp only [conjTranspose_mul, conjTranspose_conjTranspose]
        calc _ = X * (Jᴴ * (Q * Qᴴ) * J) * Xᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQ', Matrix.mul_one, hJ, Matrix.mul_one]
      rw [← trx, this, trx, hX]
    have hov : star (fun p : m × k => Y p.1 p.2) ⬝ᵥ (fun p : m × k => S p.1 p.2) = c := by
      rw [← hQt]
      have : (Q * (Z * Jᴴ)).trace = (Yᴴ * S).trace := by
        rw [trace_mul_comm, hS, hZ]; simp only [Matrix.mul_assoc]
      rw [this]
      simp only [dotProduct, Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply,
        conjTranspose_apply, Pi.star_apply]
      exact Finset.sum_comm
    refine (pure_sub _ _ (by rw [nv, hY]) (by rw [nv, hS1])).trans ?_
    rw [hov, Complex.ofReal_re]
    gcongr
    by_cases h1 : 1 ≤ e
    · nlinarith
    · push Not at h1; nlinarith [mul_self_nonneg e]

end pures
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix QAlgorithms
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section chans
variable {ι κ μ R α β J : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype R] [Fintype α] [Fintype β]
  [Fintype J]

lemma ch_of [DecidableEq ι] {Φ : Superop ι κ} (E : J → Matrix κ ι ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1)
    (h : ∀ ρ, Φ ρ = ∑ j, E j * ρ * (E j)ᴴ) : IsChannel Φ := by
  classical
  refine ⟨Fintype.card J, fun i => E ((Fintype.equivFin J).symm i), ?_, fun ρ => ?_⟩
  · unfold IsKrausFamily; rw [← hE]
    exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (E j)ᴴ * E j)
  · rw [h]; unfold krausApply
    exact (Equiv.sum_comp (Fintype.equivFin J).symm (fun j => E j * ρ * (E j)ᴴ)).symm

lemma ch_conj [DecidableEq ι] {V : Matrix κ ι ℂ} (h : Vᴴ * V = 1) : IsChannel (conjSuperop V) :=
  ch_of (J := Unit) (fun _ => V) (by simpa using h) (fun ρ => by simp [conjSuperop])

lemma ch_comp [DecidableEq ι] [DecidableEq κ] {Φ : Superop ι κ} {Ψ : Superop κ μ}
    (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) : IsChannel (Ψ ∘ Φ) := by
  obtain ⟨m, E, hE, h⟩ := hΦ
  obtain ⟨n, G, hG, h'⟩ := hΨ
  unfold IsKrausFamily at hE hG
  refine ch_of (J := Fin m × Fin n) (fun p => G p.2 * E p.1) ?_ (fun ρ => ?_)
  · rw [Fintype.sum_prod_type, ← hE]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = ∑ j, (E i)ᴴ * ((G j)ᴴ * G j) * E i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hG, Matrix.mul_one]
  · simp only [Function.comp, h, h', krausApply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma ch_id [DecidableEq ι] : IsChannel (fun ρ : Matrix ι ι ℂ => ρ) :=
  ch_of (J := Unit) (fun _ => 1) (by simp) (fun ρ => by simp)

lemma ch_tensor [DecidableEq ι] [DecidableEq R] {Φ : Superop ι κ} (hΦ : IsChannel Φ) :
    IsChannel (idTensorSuperop (R := R) Φ) := by
  obtain ⟨m, E, hE, h⟩ := hΦ
  unfold IsKrausFamily at hE
  refine ch_of (J := Fin m) (fun j => Matrix.of fun p q => if p.1 = q.1 then E j p.2 q.2 else 0) ?_ ?_
  · ext ⟨a, i⟩ ⟨b, k⟩
    have := congrFun (congrFun hE i) k
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, of_apply,
      Fintype.sum_prod_type, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab
      rw [← this.trans (by simp : _ = if (a = a ∧ i = k) then (1:ℂ) else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc]
      · simp
    · simp only [hab, false_and, if_false]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      by_cases h1 : c = a
      · subst h1; simp [hab]
      · simp [h1]
  · intro ρ
    ext ⟨a, i⟩ ⟨b, k⟩
    simp only [idTensorSuperop, of_apply, h, krausApply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simp only [if_true]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [hc.symm]
      · simp
    · intro c _ hc; simp [hc.symm]
    · simp

lemma ch_reindex [DecidableEq ι] (e : ι ≃ κ) :
    IsChannel (fun ρ : Matrix ι ι ℂ => (fun i j => ρ (e.symm i) (e.symm j) : Matrix κ κ ℂ)) := by
  classical
  refine ch_of (J := Unit) (fun _ => Matrix.of fun i j => if i = e j then 1 else 0) ?_ ?_
  · ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]
  · intro ρ
    ext i j
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply, of_apply]
    rw [Finset.sum_eq_single (e.symm j), Finset.sum_eq_single (e.symm i)]
    · simp
    · intro b _ hb; rw [if_neg]; · simp
      rintro rfl; simp at hb
    · simp
    · intro b _ hb; rw [if_neg (c := j = e b)]; · simp
      rintro rfl; simp at hb
    · simp

lemma ch_first [DecidableEq ι] [DecidableEq R] [DecidableEq κ] {Φ : Superop ι κ} (hΦ : IsChannel Φ) :
    IsChannel (QAlgorithms.Papers.Independent.Dependency50.P19.first (Z := R) Φ) :=
  ch_comp (ch_reindex (Equiv.prodComm R κ)) (ch_comp (ch_tensor (R := R) hΦ) (ch_reindex (Equiv.prodComm ι R)))

lemma ch_assoc [DecidableEq ι] [DecidableEq R] [DecidableEq κ] :
    IsChannel (QAlgorithms.Papers.Independent.Dependency50.P19.associate (X := ι) (Y := κ) (Z := R)) :=
  ch_reindex (Equiv.prodAssoc ι κ R)

lemma ch_trR [DecidableEq α] [DecidableEq β] : IsChannel (traceRight : Superop (α × β) α) := by
  refine ch_of (J := β) (fun b => Matrix.of fun i j => if j = (i, b) then 1 else 0) ?_ ?_
  · ext ⟨i, b⟩ ⟨j, c⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, of_apply]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro a _ ha; simp [ha.symm]
    · simp
    · intro a _ ha; simp [ha.symm]
    · simp
  · intro ρ
    ext i j
    simp only [traceRight, of_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (j, b), Finset.sum_eq_single (i, b)]
    · simp
    · intro a _ ha; simp [ha]
    · simp
    · intro a _ ha; simp [ha]
    · simp

lemma con_kron [DecidableEq J] {K : Matrix κ κ ℂ} (hK : Con K) :
    Con (Matrix.of fun p q : J × κ => if p.1 = q.1 then K p.2 q.2 else 0) := by
  intro v
  simp only [nsq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  have := hK (fun k => v (j, k))
  refine le_trans (le_of_eq ?_) this
  unfold nsq
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

lemma ch_sub [DecidableEq ι] {Φ : Superop ι κ} (hΦ : IsChannel Φ) (M N : Matrix ι ι ℂ) :
    Φ (M - N) = Φ M - Φ N := by
  obtain ⟨m, E, hE, h⟩ := hΦ
  simp only [h, krausApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma tn_ch [DecidableEq ι] [DecidableEq κ] {Φ : Superop ι κ} (hΦ : IsChannel Φ) (M : Matrix ι ι ℂ) :
    traceNorm (Φ M) ≤ traceNorm M := by
  obtain ⟨m, E, hE, h⟩ := hΦ
  unfold IsKrausFamily at hE
  refine tn_le fun K hK => ?_
  let S : Matrix (Fin m × κ) ι ℂ := Matrix.of fun p i => E p.1 p.2 i
  have hS : Sᴴ * S = 1 := by
    rw [← hE]; ext i j
    simp [S, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, conjTranspose_apply]
  have hC := ((con_of_iso hS).star.mul (con_kron (J := Fin m) hK)).mul (con_of_iso hS)
  refine le_trans (le_of_eq ?_) (tn_ge hC M)
  have e : Sᴴ * (Matrix.of fun p q : Fin m × κ => if p.1 = q.1 then K p.2 q.2 else 0) * S =
      ∑ j, (E j)ᴴ * K * E j := by
    ext i k
    simp only [S, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, conjTranspose_apply, of_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [e, h, krausApply, Matrix.mul_sum, trace_sum, Matrix.sum_mul, trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  calc _ = (K * E j * M * (E j)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

lemma tn_ch_sub [DecidableEq ι] [DecidableEq κ] {Φ : Superop ι κ} (hΦ : IsChannel Φ) (M N : Matrix ι ι ℂ) :
    traceNorm (Φ M - Φ N) ≤ traceNorm (M - N) := by
  rw [← ch_sub hΦ]; exact tn_ch hΦ _

lemma ou_conj (A : Matrix κ ι ℂ) (u : ι → ℂ) : A * ou u u * Aᴴ = ou (A *ᵥ u) (A *ᵥ u) := by
  ext i j
  simp only [ou, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end chans
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix hiding swap
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P19 (twoCopy swap sigma)
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section comm
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma cm_key (T : Matrix (X × X) (X × X) ℂ) (U : Matrix X X ℂ) (hU : Uᴴ * U = 1)
    (h : twoCopy U T = T) (i j k l : X) :
    ∑ x, ∑ y, U i x * U j y * T (x, y) (k, l) = ∑ x, ∑ y, T (i, j) (x, y) * (U x k * U y l) := by
  have h1 : (Matrix.kronecker U U)ᴴ * Matrix.kronecker U U = 1 := by
    rw [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, hU, one_kronecker_one]
  have h2 : Matrix.kronecker U U * T = T * Matrix.kronecker U U := by
    conv_rhs => rw [← h]
    unfold twoCopy
    simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one]
  have := congrFun (congrFun h2 (i, j)) (k, l)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, kronecker, kroneckerMap_apply] using this

lemma cm_zero (T : Matrix (X × X) (X × X) ℂ) (h : ∀ U : Matrix X X ℂ, Uᴴ * U = 1 → twoCopy U T = T)
    (i j k l : X) (h1 : ¬ (k = i ∧ l = j)) (h2 : ¬ (k = j ∧ l = i)) : T (i, j) (k, l) = 0 := by
  have key : ∀ a : X, (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) * T (i, j) (k, l) =
      T (i, j) (k, l) * ((if k = a then Complex.I else 1) * (if l = a then Complex.I else 1)) := by
    intro a
    have hu : (diagonal (fun x => if x = a then Complex.I else 1))ᴴ *
        diagonal (fun x => if x = a then Complex.I else 1) = 1 := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext x; by_cases hx : x = a <;> simp [hx]
    have := cm_key T _ hu (h _ hu) i j k l
    simpa [diagonal_apply] using this
  by_contra hT
  have key' : ∀ a : X, (if i = a then Complex.I else 1) * (if j = a then Complex.I else 1) =
      ((if k = a then Complex.I else 1) * (if l = a then Complex.I else 1)) := by
    intro a; have := key a; rw [mul_comm] at this; exact mul_left_cancel₀ hT this
  have I1 : Complex.I ≠ 1 := by intro h; simpa using congrArg Complex.re h
  have I2 : (1:ℂ) ≠ Complex.I := I1.symm
  have I3 : (-1 : ℂ) ≠ 1 := by norm_num
  have I4 : (1 : ℂ) ≠ -1 := by norm_num
  have I5 : Complex.I ≠ -1 := by intro h; simpa using congrArg Complex.re h
  have I6 : -1 ≠ Complex.I := I5.symm
  have ki := key' i; have kj := key' j; have kk := key' k; have kl := key' l
  by_cases e1 : k = i
  · subst e1
    have e2 : l ≠ j := fun h => h1 ⟨rfl, h⟩
    by_cases e3 : l = k
    · subst e3
      simp [Ne.symm e2] at kl
      exact absurd kl.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)
    · simp [e2, Ne.symm e2, e3] at kl
      rcases eq_or_ne k l with e | e
      · exact e3 e.symm
      · simp [e] at kl; exact absurd kl.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)
  · by_cases e2 : k = j
    · subst e2
      have e3 : l ≠ i := fun h => h2 ⟨rfl, h⟩
      by_cases e4 : l = k
      · subst e4
        simp [Ne.symm e3] at kl
        exact absurd kl.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)
      · simp [Ne.symm e3, Ne.symm e4] at kl
        exact absurd kl.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)
    · simp [Ne.symm e1, Ne.symm e2] at kk
      by_cases e5 : l = k
      · simp [e5] at kk; exact absurd kk.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)
      · simp [e5] at kk; exact absurd kk.symm (by first | exact I1 | exact I2 | exact I3 | exact I4 | exact I5 | exact I6)

lemma cm_perm (T : Matrix (X × X) (X × X) ℂ) (h : ∀ U : Matrix X X ℂ, Uᴴ * U = 1 → twoCopy U T = T)
    (s : Equiv.Perm X) (i j k l : X) : T (s i, s j) (s k, s l) = T (i, j) (k, l) := by
  set U : Matrix X X ℂ := Matrix.of fun i x => if x = s i then 1 else 0 with hUd
  have hu : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (s.symm a)]
    · simp [hUd, eq_comm]
    · intro c _ hc
      have : a ≠ s c := by rintro rfl; simp at hc
      simp [hUd, this]
    · simp
  have := cm_key T U hu (h U hu) i j (s k) (s l)
  simpa [hUd, Finset.sum_ite_eq, ite_and] using this

lemma cm_rot (T : Matrix (X × X) (X × X) ℂ) (h : ∀ U : Matrix X X ℂ, Uᴴ * U = 1 → twoCopy U T = T)
    (a b : X) (hab : a ≠ b) : T (a, a) (a, a) = T (a, b) (a, b) + T (b, a) (a, b) := by
  let v : X → ℂ := fun x => if x = a then 3/5 else if x = b then 4/5 else 0
  have hv : ∑ x, v x * v x = 1 := by
    have : ∀ x, v x * v x = (if x = a then 9/25 else 0) + (if x = b then 16/25 else 0) := by
      intro x; simp only [v]
      by_cases h1 : x = a
      · subst h1; simp [hab]; norm_num
      · by_cases h2 : x = b
        · subst h2; simp [h1]; norm_num
        · simp [h1, h2]
    simp_rw [this]; rw [Finset.sum_add_distrib]; simp; norm_num
  have hvs : ∀ x, star (v x) = v x := by
    intro x; simp only [v]; split_ifs <;> simp
  let U : Matrix X X ℂ := 1 - (2:ℂ) • vecMulVec v v
  have hvv : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec]
    have : v ⬝ᵥ v = 1 := hv
    rw [this]; simp
  have hUs : Uᴴ = U := by
    simp only [U, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec]
    have : star v = v := funext hvs
    rw [this]; simp
  have hu : Uᴴ * U = 1 := by
    rw [hUs]
    simp only [U, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hvv, smul_smul]
    ext i j; simp; ring
  have hU0 : ∀ x, x ≠ a → x ≠ b → U a x = 0 := by
    intro x h1 h2; simp [U, vecMulVec_apply, v, h1, h2, Matrix.one_apply, Ne.symm h1]
  have hUaa : U a a = 7/25 := by simp [U, vecMulVec_apply, v]; norm_num
  have hUab : U a b = -24/25 := by simp [U, vecMulVec_apply, v, hab, hab.symm]; norm_num
  have hk := cm_key T U hu (h U hu) a a a b
  have z := cm_zero T h
  have L : ∑ x, ∑ y, U a x * U a y * T (x, y) (a, b) =
      U a a * U a b * T (a, b) (a, b) + U a b * U a a * T (b, a) (a, b) := by
    rw [Finset.sum_eq_add a b hab]
    · rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
      · intro y _ hy; rw [z b y a b (by tauto) (by tauto)]; simp
      · simp
      · intro y _ hy; rw [z a y a b (by tauto) (by tauto)]; simp
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hU0 c hc.1 hc.2]; simp
    · simp
    · simp
  have Rr : ∑ x, ∑ y, T (a, a) (x, y) * (U x a * U y b) = T (a, a) (a, a) * (U a a * U a b) := by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · intro y _ hy; rw [z a a a y (by tauto) (by tauto)]; simp
    · simp
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_
      rw [z a a x y (by tauto) (by tauto)]; simp
    · simp
  rw [L, Rr, hUaa, hUab] at hk
  linear_combination (-(625:ℂ)/168) * (hk.symm)

lemma commutant (T : Matrix (X × X) (X × X) ℂ) (h : ∀ U : Matrix X X ℂ, Uᴴ * U = 1 → twoCopy U T = T) :
    ∃ a b : ℂ, T = a • (1 : Matrix (X × X) (X × X) ℂ) + b • swap X := by
  by_cases hX : ∃ i0 j0 : X, i0 ≠ j0
  · obtain ⟨i0, j0, h0⟩ := hX
    have tr : ∀ i j, i ≠ j → ∃ s : Equiv.Perm X, s i0 = i ∧ s j0 = j := by
      intro i j hij
      refine ⟨Equiv.swap (Equiv.swap i0 i j0) j * Equiv.swap i0 i, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne ?_ hij
        intro h1
        have : Equiv.swap i0 i i0 = Equiv.swap i0 i j0 := by rw [Equiv.swap_apply_left]; exact h1
        exact h0 ((Equiv.swap i0 i).injective this)
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine ⟨T (i0, j0) (i0, j0), T (i0, j0) (j0, i0), ?_⟩
    have ha : ∀ i j, i ≠ j → T (i, j) (i, j) = T (i0, j0) (i0, j0) := by
      intro i j hij; obtain ⟨s, rfl, rfl⟩ := tr i j hij; exact cm_perm T h s _ _ _ _
    have hb : ∀ i j, i ≠ j → T (i, j) (j, i) = T (i0, j0) (j0, i0) := by
      intro i j hij; obtain ⟨s, rfl, rfl⟩ := tr i j hij; exact cm_perm T h s _ _ _ _
    have hg : ∀ i, T (i, i) (i, i) = T (i0, j0) (i0, j0) + T (i0, j0) (j0, i0) := by
      intro i
      obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
        by_cases e : i = i0
        · exact ⟨j0, by rw [e]; exact h0⟩
        · exact ⟨i0, e⟩
      rw [cm_rot T h i j hj, ha i j hj, hb j i hj.symm]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, swap, Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases e : k = l
      · subst e; rw [hg]; simp
      · rw [ha k l e]; simp [e]
    · by_cases h2 : k = j ∧ l = i
      · obtain ⟨rfl, rfl⟩ := h2
        have e : l ≠ k := by rintro rfl; simp at h1
        rw [hb l k e]; simp [e]
      · rw [cm_zero T h i j k l h1 h2]
        have h1' : ¬ (i = k ∧ j = l) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
        have h2' : ¬ (i = l ∧ j = k) := fun h => h2 ⟨h.2.symm, h.1.symm⟩
        simp [h1', h2']
  · push Not at hX
    by_cases hn : Nonempty X
    · obtain ⟨x⟩ := hn
      refine ⟨T (x, x) (x, x), 0, ?_⟩
      ext ⟨i, j⟩ ⟨k, l⟩
      rw [hX i x, hX j x, hX k x, hX l x]; simp
    · refine ⟨0, 0, ?_⟩
      ext ⟨i, j⟩; exact absurd ⟨i⟩ hn

lemma tc_trace (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (M : Matrix (X × X) (X × X) ℂ) :
    (twoCopy U M).trace = M.trace := by
  have h1 : (Matrix.kronecker U U)ᴴ * Matrix.kronecker U U = 1 := by
    rw [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, hU, one_kronecker_one]
  unfold twoCopy; dsimp only
  rw [trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma swap_comm (U : Matrix X X ℂ) : swap X * Matrix.kronecker U U = Matrix.kronecker U U * swap X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swap, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, ite_and]
  simp [Finset.sum_ite_eq, mul_comm]

lemma tc_trace_swap (U : Matrix X X ℂ) (hU : Uᴴ * U = 1) (M : Matrix (X × X) (X × X) ℂ) :
    (swap X * twoCopy U M).trace = (swap X * M).trace := by
  have h1 : (Matrix.kronecker U U)ᴴ * Matrix.kronecker U U = 1 := by
    rw [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, hU, one_kronecker_one]
  unfold twoCopy; dsimp only
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, swap_comm, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h1, Matrix.one_mul]

end comm
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix hiding swap
open QAlgorithms MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P19 (twoCopy swap sigma)
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate Matrix.Norms.Elementwise

section haar
variable {d : ℕ}

instance haarProb : IsProbabilityMeasure (Schur.unitaryHaar d) := ⟨Measure.haarMeasure_self⟩
instance haarLI : (Schur.unitaryHaar d).IsMulLeftInvariant := by
  unfold Schur.unitaryHaar; infer_instance

lemma haar_int {F : Type*} [NormedAddCommGroup F] {f : Matrix.unitaryGroup (Fin d) ℂ → F} (hf : Continuous f) :
    Integrable f (Schur.unitaryHaar d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tc_cont (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => twoCopy (U : Matrix _ _ ℂ) M := by
  have hk : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      Matrix.kronecker (U : Matrix (Fin d) (Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) := by
    refine continuous_matrix fun p q => ?_
    simp only [kronecker, kroneckerMap_apply]
    exact (continuous_subtype_val.matrix_elem _ _).mul (continuous_subtype_val.matrix_elem _ _)
  unfold twoCopy
  exact (hk.matrix_mul continuous_const).matrix_mul hk.matrix_conjTranspose

lemma tc_mul {X : Type*} [Fintype X] [DecidableEq X] (V U : Matrix X X ℂ) (M : Matrix (X × X) (X × X) ℂ) :
    twoCopy V (twoCopy U M) = twoCopy (V * U) M := by
  unfold twoCopy; dsimp only
  rw [show Matrix.kronecker (V * U) (V * U) = Matrix.kronecker V V * Matrix.kronecker U U from
    mul_kronecker_mul _ _ _ _, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- linear functional on a matrix integral -/
lemma lin_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] E)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ, L (twoCopy (U : Matrix _ _ ℂ) M) ∂(Schur.unitaryHaar d) =
    L (∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar d)) :=
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  (LinearMap.toContinuousLinearMap L).integral_comp_comm (haar_int (tc_cont M))

def Avg {X : Type*} [Fintype X] [DecidableEq X] (T M : Matrix (X × X) (X × X) ℂ) : Prop :=
  (∃ a b : ℂ, T = a • (1 : Matrix (X × X) (X × X) ℂ) + b • swap X) ∧ T.trace = M.trace ∧
    (swap X * T).trace = (swap X * M).trace

lemma haar_inv (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ) (hV : Vᴴ * V = 1) :
    twoCopy V (∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar d)) =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar d) := by
  let L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      { toFun := twoCopy V
        map_add' := fun A B => by simp [twoCopy, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by simp [twoCopy] }
  let g : Matrix.unitaryGroup (Fin d) ℂ := ⟨V, mem_unitaryGroup_iff'.2 hV⟩
  let F : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun W => twoCopy (W : Matrix _ _ ℂ) M
  have h : ∫ U, L (F U) ∂(Schur.unitaryHaar d) = L (∫ U, F U ∂(Schur.unitaryHaar d)) := lin_int L M
  have h1 : (fun U => L (F U)) = fun U => F (g * U) := by
    funext U; exact tc_mul V _ M
  have h2 : ∫ U, F (g * U) ∂(Schur.unitaryHaar d) = ∫ U, F U ∂(Schur.unitaryHaar d) :=
    integral_mul_left_eq_self F g
  rw [h1, h2] at h
  exact h.symm

lemma haar_const (L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h : ∀ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 → L (twoCopy U M) = L M) :
    L (∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar d)) = L M := by
  rw [← lin_int L M]
  have : (fun U : Matrix.unitaryGroup (Fin d) ℂ => L (twoCopy (U : Matrix _ _ ℂ) M)) = fun _ => L M :=
    funext fun U => h _ (mem_unitaryGroup_iff'.1 U.2)
  rw [this]; simp

lemma haar_avg (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Avg (∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar d)) M :=
  ⟨commutant _ fun V hV => haar_inv M V hV,
   haar_const (traceLinearMap (Fin d × Fin d) ℂ ℂ) M fun U hU => tc_trace U hU M,
   haar_const ((traceLinearMap (Fin d × Fin d) ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (swap (Fin d)))) M
    fun U hU => tc_trace_swap U hU M⟩

end haar

section sec
variable {R : Type*} [Fintype R] {a1 a2 d : ℕ}

def secL (f : Fin a1 × Fin a2 ≃ Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ] ℂ where
  toFun N := ∑ k : Fin a1, ∑ k' : Fin a1, ∑ s : Fin a2, ∑ s' : Fin a2,
    N (f (k,s), f (k',s')) (f (k,s'), f (k',s))
  map_add' A B := by simp [Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.mul_sum]

def blk {A : Type*} (M : Matrix (R × A) (R × A) ℂ) (r r' : R) : Matrix A A ℂ := fun a b => M (r,a) (r',b)

def M0 {A : Type*} [Fintype A] (M : Matrix (R × A) (R × A) ℂ) : Matrix (A × A) (A × A) ℂ :=
  ∑ r, ∑ r', Matrix.kronecker (blk M r r') (blk M r' r)

/-- decoupled target -/
def rpi (a2 : ℕ) (M : Matrix (R × Fin d) (R × Fin d) ℂ) : Matrix (R × Fin a2) (R × Fin a2) ℂ :=
  fun p q => if p.2 = q.2 then traceRight M p.1 q.1 / a2 else 0

/-- reduced state after a unitary, with an arbitrary factorization of the register -/
def sig (f : Fin a1 × Fin a2 ≃ Fin d) (M : Matrix (R × Fin d) (R × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (R × Fin a2) (R × Fin a2) ℂ :=
  fun i j => ∑ k : Fin a1, ∑ a, ∑ b, U (f (k,i.2)) a * M (i.1,a) (j.1,b) * conj (U (f (k,j.2)) b)

lemma tc_M0 {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix (R × A) (R × A) ℂ) (U : Matrix A A ℂ) :
    twoCopy U (M0 M) = ∑ r, ∑ r', Matrix.kronecker (U * blk M r r' * Uᴴ) (U * blk M r' r * Uᴴ) := by
  unfold twoCopy M0; dsimp only
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  simp only [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul]

lemma sig_blk (f : Fin a1 × Fin a2 ≃ Fin d) (M : Matrix (R × Fin d) (R × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (r r' : R) (s s' : Fin a2) : sig f M U (r,s) (r',s') =
      ∑ k : Fin a1, (U * blk M r r' * Uᴴ) (f (k,s)) (f (k,s')) := by
  unfold sig
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, blk]
  exact Finset.sum_comm

lemma blk_conj {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian)
    (U : Matrix (Fin d) (Fin d) ℂ) (r r' : R) (i j) :
    conj ((U * blk M r r' * Uᴴ) i j) = (U * blk M r' r * Uᴴ) j i := by
  have h : (blk M r r')ᴴ = blk M r' r := by
    ext a b; exact congrFun (congrFun hM (r', a)) (r, b)
  have : (U * blk M r r' * Uᴴ)ᴴ = U * blk M r' r * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, h, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← this]; rfl

lemma sq_dev (a2 : ℕ) (h2 : 0 < a2) (A : Matrix (Fin a2) (Fin a2) ℂ) :
    ∑ s, ∑ s', ‖A s s' - (if s = s' then A.trace / a2 else 0)‖ ^ 2 =
      ∑ s, ∑ s', ‖A s s'‖ ^ 2 - ‖A.trace‖ ^ 2 / a2 := by
  have ha : (a2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have key : ∀ z w : ℂ, ((‖z - w‖ ^ 2 : ℝ) : ℂ) = (‖z‖^2 : ℝ) - z * conj w - conj z * w + w * conj w := by
    intro z w
    have e : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by rw [Complex.mul_conj']; simp
    rw [e, e, map_sub]; ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, key, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ s, ∑ s', A s s' * conj (if s = s' then A.trace / a2 else 0) = A.trace * conj (A.trace) / a2 := by
    simp only [apply_ite, map_zero, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, map_div₀, Complex.conj_natCast]; simp only [trace, diag_apply]; ring
  have e2 : ∑ s, ∑ s', conj (A s s') * (if s = s' then A.trace / a2 else 0) = A.trace * conj (A.trace) / a2 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, ← map_sum]; simp only [trace, diag_apply]; ring
  have e3 : ∑ s : Fin a2, ∑ s' : Fin a2, (if s = s' then A.trace / a2 else 0) * conj (if s = s' then A.trace / a2 else 0)
      = A.trace * conj (A.trace) / a2 := by
    have : ∀ s s' : Fin a2, (if s = s' then A.trace / a2 else 0) * conj (if s = s' then A.trace / a2 else 0) =
        if s = s' then A.trace / a2 * conj (A.trace / a2) else 0 := by
      intro s s'; split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, map_div₀, Complex.conj_natCast]
    field_simp
  rw [e1, e2, e3]
  have : ((‖A.trace‖ ^ 2 / a2 : ℝ) : ℂ) = A.trace * conj A.trace / a2 := by
    rw [Complex.mul_conj']; simp
  rw [this]; ring

lemma trR_blk {A : Type*} [Fintype A] (M : Matrix (R × A) (R × A) ℂ) (r r' : R) :
    traceRight M r r' = (blk M r r').trace := rfl

lemma dec_id (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    hs (sig f M U - rpi a2 M) = (secL f (twoCopy U (M0 M))).re - hs (traceRight M) / a2 := by
  let S : R → R → Matrix (Fin a2) (Fin a2) ℂ := fun r r' s s' => sig f M U (r,s) (r',s')
  have hS : ∀ r r', (S r r').trace = traceRight M r r' := by
    intro r r'
    rw [trR_blk]
    have : (U * blk M r r' * Uᴴ).trace = (blk M r r').trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [← this]
    show ∑ s, sig f M U (r,s) (r',s) = ∑ i, (U * blk M r r' * Uᴴ) i i
    simp only [sig_blk]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : Fin a1 × Fin a2 => (U * blk M r r' * Uᴴ) (f p) (f p))]
    exact Equiv.sum_comp f (fun i => (U * blk M r r' * Uᴴ) i i)
  have e1 : hs (sig f M U - rpi a2 M) = ∑ r, ∑ r', (∑ s, ∑ s', ‖S r r' s s'‖ ^ 2 - ‖traceRight M r r'‖ ^ 2 / a2) := by
    simp only [← hS, ← sq_dev a2 h2]
    simp only [hs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [hS]; rfl
  have e2 : ((∑ r, ∑ r', ∑ s, ∑ s', ‖S r r' s s'‖ ^ 2 : ℝ) : ℂ) = secL f (twoCopy U (M0 M)) := by
    have e : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := fun z => by rw [Complex.mul_conj']; simp
    simp only [Complex.ofReal_sum, e, S, sig_blk, map_sum, blk_conj hM, Finset.sum_mul_sum]
    rw [tc_M0]
    simp only [secL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, kronecker, kroneckerMap_apply]
    -- reorder
    have L : ∀ f : R → R → Fin a2 → Fin a2 → Fin a1 → Fin a1 → ℂ,
        ∑ r, ∑ r', ∑ s, ∑ s', ∑ k, ∑ k', f r r' s s' k k' = ∑ k, ∑ k', ∑ s, ∑ s', ∑ r, ∑ r', f r r' s s' k k' := by
      intro f
      have a : ∑ r, ∑ r', ∑ s, ∑ s', ∑ k, ∑ k', f r r' s s' k k' =
        ∑ x : (R × R) × (Fin a2 × Fin a2), ∑ y : Fin a1 × Fin a1, f x.1.1 x.1.2 x.2.1 x.2.2 y.1 y.2 := by
        simp only [Fintype.sum_prod_type]
      have b : ∑ k, ∑ k', ∑ s, ∑ s', ∑ r, ∑ r', f r r' s s' k k' =
        ∑ y : Fin a1 × Fin a1, ∑ z : Fin a2 × Fin a2, ∑ x : R × R, f x.1 x.2 z.1 z.2 y.1 y.2 := by
        simp only [Fintype.sum_prod_type]
      rw [a, b, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact L _
  have e3 := congrArg Complex.re e2
  rw [Complex.ofReal_re] at e3
  rw [e1, ← e3]
  simp only [Finset.sum_sub_distrib, hs, Finset.sum_div]

lemma M0_tr {A : Type*} [Fintype A] {M : Matrix (R × A) (R × A) ℂ} (hM : M.IsHermitian) :
    (M0 M).trace = (hs (traceRight M) : ℂ) := by
  unfold M0 hs
  rw [trace_sum]; push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [trace_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [kronecker, trace_kronecker, trR_blk]
  have : (blk M r' r).trace = conj (blk M r r').trace := by
    have h : (blk M r r')ᴴ = blk M r' r := by
      ext a b; exact congrFun (congrFun hM (r', a)) (r, b)
    rw [← h, trace_conjTranspose]; rfl
  rw [this, Complex.mul_conj']

lemma M0_sw {A : Type*} [Fintype A] [DecidableEq A] {M : Matrix (R × A) (R × A) ℂ} (hM : M.IsHermitian) :
    (swap A * M0 M).trace = (hs M : ℂ) := by
  have e0 : ∀ N : Matrix (A × A) (A × A) ℂ, (swap A * N).trace = ∑ a, ∑ b, N (b, a) (a, b) := by
    intro N
    simp only [trace, diag_apply, Matrix.mul_apply, swap, Fintype.sum_prod_type, ite_and]
    simp
  rw [e0]
  simp only [M0, Matrix.sum_apply, kronecker, kroneckerMap_apply, blk]
  have h : ∀ p q, M p q = conj (M q p) := fun p q => (congrFun (congrFun hM p) q).symm
  have e1 : (hs M : ℂ) = ∑ r, ∑ a, ∑ r', ∑ b, M (r, b) (r', a) * M (r', a) (r, b) := by
    simp only [hs, Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h (r', a) (r, b), Complex.mul_conj']; simp
  rw [e1, Finset.sum_comm]
  have L : ∀ f : A → A → R → R → ℂ, ∑ b, ∑ a, ∑ r, ∑ r', f a b r r' = ∑ r, ∑ a, ∑ r', ∑ b, f a b r r' := by
    intro f
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  exact L (fun a b r r' => M (r, b) (r', a) * M (r', a) (r, b))

/-- averaged bound -/
lemma avg_bound (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {T M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : Avg T M) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxM : M.trace = x) (hyM : (swap (Fin d) * M).trace = y) :
    (secL f T).re - x / a2 ≤ y / a1 := by
  obtain ⟨⟨a, b, hT⟩, ht, hs⟩ := h
  rw [hxM] at ht; rw [hyM] at hs
  have hdN : d = a1 * a2 := by simpa using (Fintype.card_congr f).symm
  have hdC : (d : ℂ) = a1 * a2 := by exact_mod_cast hdN
  have tr1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = ((a1 * a2 : ℂ)) ^ 2 := by
    rw [trace_one]; simp [hdC]; ring
  have trs : (swap (Fin d)).trace = (a1 * a2 : ℂ) := by
    have : ∀ i j : Fin d, (i = j ∧ j = i) ↔ i = j := fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
    show ∑ p : Fin d × Fin d, swap (Fin d) p p = _
    rw [Fintype.sum_prod_type]; simp [swap, this, hdC]
  have sws : swap (Fin d) * swap (Fin d) = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, swap, Fintype.sum_prod_type, ite_and, Matrix.one_apply, Prod.mk.injEq]
    simp [eq_comm]
  have E1 : a * ((a1 * a2 : ℂ)) ^ 2 + b * (a1 * a2) = x := by
    rw [← ht, hT, trace_add, trace_smul, trace_smul, tr1, trs]; simp
  have E2 : a * (a1 * a2) + b * ((a1 * a2 : ℂ)) ^ 2 = y := by
    rw [← hs, hT, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, sws, Matrix.mul_one, trace_add, trace_smul, trace_smul, tr1, trs]; simp
  have S1 : secL f 1 = (a1:ℂ) ^ 2 * a2 := by
    simp only [secL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, true_and]
    have : ∀ i j : Fin a2, (i = j ∧ j = i) ↔ i = j := fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
    simp [this]; first | ring1 | (left; ring1)
  have S2 : secL f (swap (Fin d)) = (a1:ℂ) * a2 ^ 2 := by
    simp only [secL, LinearMap.coe_mk, AddHom.coe_mk, swap, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, and_true]
    have : ∀ i j : Fin a1, (i = j ∧ j = i) ↔ i = j := fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
    simp [this]; first | ring1 | (left; ring1)
  have S : secL f T = a * ((a1:ℂ) ^ 2 * a2) + b * ((a1:ℂ) * a2 ^ 2) := by
    rw [hT, map_add, map_smul, map_smul, S1, S2]; simp
  have hA1 : (1:ℝ) ≤ a1 := by exact_mod_cast h1
  have hA2 : (1:ℝ) ≤ a2 := by exact_mod_cast h2
  have key : (secL f T).re * (((a1:ℝ) * a2) ^ 2 - 1) = x * (a2 * ((a1:ℝ) ^ 2 - 1)) + y * (a1 * ((a2:ℝ) ^ 2 - 1)) := by
    have : secL f T * (((a1:ℂ) * a2) ^ 2 - 1) = x * (a2 * ((a1:ℂ) ^ 2 - 1)) + y * (a1 * ((a2:ℂ) ^ 2 - 1)) := by
      rw [S, ← E1, ← E2]; ring
    have := congrArg Complex.re this
    have e : (((a1:ℂ) * a2) ^ 2 - 1) = (((((a1:ℝ) * a2) ^ 2 - 1 : ℝ)) : ℂ) := by push_cast; ring
    have e' : (x * (a2 * ((a1:ℂ) ^ 2 - 1)) + y * (a1 * ((a2:ℂ) ^ 2 - 1)) : ℂ) =
      ((x * (a2 * ((a1:ℝ) ^ 2 - 1)) + y * (a1 * ((a2:ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [e, e', Complex.re_mul_ofReal, Complex.ofReal_re] at this
    exact this
  rw [sub_le_iff_le_add]
  by_cases hd : a1 * a2 = 1
  · have h1' : a1 = 1 := Nat.eq_one_of_mul_eq_one_right hd
    have h2' : a2 = 1 := Nat.eq_one_of_mul_eq_one_left hd
    subst h1'; subst h2'
    have : secL f T = x := by rw [S, ← E1]; push_cast; ring
    rw [this]; simp; exact hy
  · have hd' : (2:ℝ) ≤ a1 * a2 := by
      have : 0 < a1 * a2 := Nat.mul_pos h1 h2
      exact_mod_cast (by omega : 2 ≤ a1 * a2)
    have hp : 0 < ((a1:ℝ) * a2) ^ 2 - 1 := by nlinarith
    rw [← mul_le_mul_iff_left₀ hp, key]
    have k1 : (a2:ℝ) * ((a1:ℝ) ^ 2 - 1) ≤ (((a1:ℝ) * a2) ^ 2 - 1) / a2 := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have k2 : (a1:ℝ) * ((a2:ℝ) ^ 2 - 1) ≤ (((a1:ℝ) * a2) ^ 2 - 1) / a1 := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    calc _ ≤ x * ((((a1:ℝ) * a2) ^ 2 - 1) / a2) + y * ((((a1:ℝ) * a2) ^ 2 - 1) / a1) := by gcongr
      _ = _ := by ring

/-- decoupling deviation as a real functional -/
def dev (f : Fin a1 × Fin a2 ≃ Fin d) (M : Matrix (R × Fin d) (R × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  hs (sig f M U - rpi a2 M)

/-- one-shot decoupling in Hilbert–Schmidt norm, averaged over Haar measure -/
lemma dec_haar (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M U) (Schur.unitaryHaar d) ∧
    ∫ U : Matrix.unitaryGroup (Fin d) ℂ, dev f M U ∂(Schur.unitaryHaar d) ≤ hs M / a1 := by
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => secL f (twoCopy (U : Matrix _ _ ℂ) (M0 M)) :=
    (LinearMap.toContinuousLinearMap (secL f)).continuous.comp (tc_cont _)
  have he : (fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M U) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ => (secL f (twoCopy (U : Matrix _ _ ℂ) (M0 M))).re - hs (traceRight M) / a2 :=
    funext fun U => dec_id f h1 h2 hM _ (mem_unitaryGroup_iff'.1 U.2)
  rw [he]
  refine ⟨haar_int (by fun_prop), ?_⟩
  rw [integral_sub (haar_int (by fun_prop)) (integrable_const _)]
  have h3 := lin_int (secL f) (M0 M)
  have h4 : ∫ U : Matrix.unitaryGroup (Fin d) ℂ, (secL f (twoCopy (U : Matrix _ _ ℂ) (M0 M))).re ∂(Schur.unitaryHaar d) =
      (secL f (∫ U : Matrix.unitaryGroup (Fin d) ℂ, twoCopy (U : Matrix _ _ ℂ) (M0 M) ∂(Schur.unitaryHaar d))).re := by
    rw [← h3]; exact integral_re (haar_int hc)
  rw [h4]; simp only [integral_const, probReal_univ, one_smul]
  exact avg_bound f h1 h2 (haar_avg _) _ _ (hs_nonneg _) (hs_nonneg _) (M0_tr hM) (M0_sw hM)

lemma dec_exists (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℂ, dev f M U ≤ hs M / a1 := by
  obtain ⟨hi, hb⟩ := dec_haar f h1 h2 hM
  by_contra hc
  push Not at hc
  have := integral_mono (μ := Schur.unitaryHaar d) (integrable_const (hs M / a1)) hi (fun U => (hc U).le)
  simp only [integral_const, probReal_univ, one_smul] at this
  have heq : ∫ U : Matrix.unitaryGroup (Fin d) ℂ, (dev f M U - hs M / a1) ∂(Schur.unitaryHaar d) = 0 := by
    rw [integral_sub hi (integrable_const _)]; simp only [integral_const, probReal_univ, one_smul]; linarith
  have h5 := (integral_eq_zero_iff_of_nonneg (fun U => (sub_pos.2 (hc U)).le) (hi.sub (integrable_const _))).1 heq
  obtain ⟨U, hU⟩ := h5.exists
  have := hc U
  simp at hU; linarith

end sec
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix hiding swap
open QAlgorithms MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P19 (twoCopy swap)
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate Matrix.Norms.Elementwise

section core
variable {R B G ι κ : Type*} [Fintype R] [Fintype B] [Fintype G] [Fintype ι] [Fintype κ]
  [DecidableEq R] [DecidableEq B] [DecidableEq G] [DecidableEq ι] [DecidableEq κ] {a1 a2 d : ℕ}

lemma tn_re (e : ι ≃ κ) (M : Matrix κ κ ℂ) (N : Matrix ι ι ℂ) (h : ∀ i j, N i j = M (e i) (e j)) :
    traceNorm N ≤ traceNorm M := by
  have := tn_ch (ch_reindex e.symm) M
  have h2 : N = fun i j => M (e.symm.symm i) (e.symm.symm j) := by ext i j; simp [h]
  rw [h2]; exact this

lemma tensor_conj_ou {R ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (u : R × ι → ℂ) :
    idTensorSuperop (conjSuperop K) (ou u u) =
      ou (fun p : R × κ => ∑ i, K p.2 i * u (p.1, i)) (fun p : R × κ => ∑ i, K p.2 i * u (p.1, i)) := by
  ext ⟨r, x⟩ ⟨r', y⟩
  have h := ou_conj' K (fun i => u (r, i)) (fun i => u (r', i))
  exact congrFun (congrFun h x) y
where
  ou_conj' {ι κ : Type _} [Fintype ι] (A : Matrix κ ι ℂ) (u v : ι → ℂ) :
      A * ou u v * Aᴴ = ou (A *ᵥ u) (A *ᵥ v) := by
    ext i j
    simp only [ou, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul,
      Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring

/-- marginal of an amplitude on the first factor -/
def mrg {X Y : Type*} [Fintype Y] (w : X × Y → ℂ) : Matrix X X ℂ := fun p q => ∑ b, w (p, b) * conj (w (q, b))

lemma mrg_herm {X Y : Type*} [Fintype Y] (w : X × Y → ℂ) : (mrg w).IsHermitian := by
  ext p q
  simp only [mrg, conjTranspose_apply, star_sum, RCLike.star_def, map_mul, Complex.conj_conj, map_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma mrg_tr {X Y : Type*} [Fintype X] [Fintype Y] (w : X × Y → ℂ) : (mrg w).trace = (nsq w : ℂ) := by
  simp only [mrg, trace, diag_apply, nsq, Fintype.sum_prod_type, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.mul_conj']; simp

lemma core (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) (w : (R × Fin d) × B → ℂ) (hw : nsq w = 1)
    (g : R × G → ℂ) (hg : ∀ r r', mrg g r r' = traceRight (mrg w) r r')
    (Pr : Matrix R R ℂ) (hP : ∀ r a b, ∑ r', Pr r r' * w ((r', a), b) = w ((r, a), b))
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (hc : a1 * Fintype.card B ≤ Fintype.card G * a2) :
    ∃ V : Matrix (G × Fin a2) (Fin a1 × B) ℂ, Vᴴ * V = 1 ∧
      traceNorm (ou (fun p : (R × Fin a2) × (G × Fin a2) =>
            ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * w ((p.1.1, a), b))
          (fun p : (R × Fin a2) × (G × Fin a2) =>
            ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * w ((p.1.1, a), b)) -
        ou (fun p : (R × Fin a2) × (G × Fin a2) => g (p.1.1, p.2.1) * if p.1.2 = p.2.2 then ((√a2)⁻¹ : ℂ) else 0)
          (fun p : (R × Fin a2) × (G × Fin a2) => g (p.1.1, p.2.1) * if p.1.2 = p.2.2 then ((√a2)⁻¹ : ℂ) else 0)) ≤
      2 * √(√(hs Pr * a2 * dev f (mrg w) U)) := by
  let X : Matrix (R × Fin a2) (Fin a1 × B) ℂ :=
    Matrix.of fun p q => ∑ a, U (f (q.1, p.2)) a * w ((p.1, a), q.2)
  let Y : Matrix (R × Fin a2) (G × Fin a2) ℂ :=
    Matrix.of fun p q => g (p.1, q.1) * if p.2 = q.2 then ((√a2)⁻¹ : ℂ) else 0
  have ha2 : ((√a2)⁻¹ : ℂ) * ((√a2)⁻¹ : ℂ) = (a2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have ha20 : (a2 : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hXX : X * Xᴴ = sig f (mrg w) U := by
    ext ⟨r, s⟩ ⟨r', s'⟩
    simp only [X, Matrix.mul_apply, conjTranspose_apply, of_apply, sig, mrg, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_sum, RCLike.star_def, map_mul, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hYY : Y * Yᴴ = rpi a2 (mrg w) := by
    ext ⟨r, s⟩ ⟨r', s'⟩
    simp only [Y, Matrix.mul_apply, conjTranspose_apply, of_apply, rpi, Fintype.sum_prod_type]
    rw [← hg]
    simp only [mrg, star_mul', RCLike.star_def, apply_ite, map_inv₀, Complex.conj_ofReal, map_zero, mul_ite, ite_mul, mul_zero, zero_mul]
    by_cases h : s = s'
    · subst h
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_eq_mul_inv, ← ha2]; ring
    · simp only [h, if_false]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases e : s' = y
      · subst e; simp [h]
      · simp [e]
  have hY1 : hs Y = 1 := by
    have := trx Y
    rw [hYY] at this
    rw [← this]
    have e : (rpi a2 (mrg w)).trace = (mrg w).trace := by
      simp only [trace, diag_apply, rpi, Fintype.sum_prod_type, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_div_cancel₀ _ ha20]; rfl
    rw [e, mrg_tr, hw]; simp
  have hX1 : hs X = 1 := by
    have e : hs X = ∑ r, ∑ b, nsq (U *ᵥ fun a => w ((r, a), b)) := by
      simp only [hs, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∀ b, nsq (U *ᵥ fun a => w ((r, a), b)) = ∑ k, ∑ s, ‖X (r, s) (k, b)‖ ^ 2 := by
        intro b
        rw [nsq, ← Equiv.sum_comp f, Fintype.sum_prod_type]; rfl
      simp only [this]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have e2 : ∀ v : Fin d → ℂ, nsq (U *ᵥ v) = nsq v := by
      intro v
      have : (nsq (U *ᵥ v) : ℂ) = nsq v := by
        rw [← nsq_dot, ← nsq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
      exact_mod_cast this
    simp only [e, e2, ← hw]
    simp only [nsq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  set D := sig f (mrg w) U - rpi a2 (mrg w) with hD
  have hbd : traceNorm (X * Xᴴ - Y * Yᴴ) ≤ √(hs Pr * a2 * dev f (mrg w) U) := by
    rw [hXX, hYY, ← hD]
    apply Real.le_sqrt_of_sq_le
    let P2 : Matrix (R × Fin a2) (R × Fin a2) ℂ := Matrix.of fun p q => if p.2 = q.2 then Pr p.1 q.1 else 0
    have hP2 : hs P2 = hs Pr * a2 := by
      simp only [hs, P2, of_apply, Fintype.sum_prod_type, apply_ite, norm_zero]
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]; ring
    have hPm : ∀ r a q, ∑ r', Pr r r' * mrg w (r', a) q = mrg w (r, a) q := by
      intro r a q
      simp only [mrg, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hP r a b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hPD : P2 * D = D := by
      ext ⟨r, s⟩ ⟨r', s'⟩
      have e1 : ∑ x, Pr r x * sig f (mrg w) U (x, s) (r', s') = sig f (mrg w) U (r, s) (r', s') := by
        simp only [sig, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hPm r a, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have e2 : ∑ x, Pr r x * rpi a2 (mrg w) (x, s) (r', s') = rpi a2 (mrg w) (r, s) (r', s') := by
        simp only [rpi]
        by_cases h : s = s'
        · simp only [h, if_true, trR_blk, trace, diag_apply, blk]
          have := fun a => hPm r a (r', a)
          simp only [← this, Finset.sum_div, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · simp [h]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [P2, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hD, Matrix.sub_apply,
        mul_sub, Finset.sum_sub_distrib, e1, e2]
    have := tn_hs P2 D hPD
    rw [hP2] at this
    exact this
  obtain ⟨V, hV, hb⟩ := uhlmann X Y hX1 hY1 (by simpa using hc) _ hbd
  refine ⟨V, hV, ?_⟩
  have e : ∀ p : (R × Fin a2) × (G × Fin a2), (X * Vᵀ) p.1 p.2 =
      ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * w ((p.1.1, a), b) := by
    intro p
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, X, of_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [e] at hb
  exact hb

end core
end MP
end

set_option linter.all false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open QAlgorithms.Papers.Independent.Information100.P32 (purity)
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

namespace MP
lemma purity_hs {X : Type*} [Fintype X] {M : Matrix X X ℂ} (h : M.IsHermitian) : purity M = hs M := by
  unfold purity
  have := hs_eq M
  rw [h.eq] at this
  rw [this, Complex.ofReal_re]

lemma quarter (x : ℝ) (hx : 0 ≤ x) : √(√x) = Real.rpow x (1/4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num


lemma hs_flip {X Y : Type*} [Fintype X] [Fintype Y] (w : X × Y → ℂ) :
    hs (mrg w) = hs (mrg (fun p : Y × X => w (p.2, p.1))) := by
  let W : Matrix X Y ℂ := Matrix.of fun x y => w (x, y)
  have h1 : mrg w = W * Wᴴ := by
    ext p q; simp [mrg, W, Matrix.mul_apply]
  have h2 : ∀ p q, mrg (fun p : Y × X => w (p.2, p.1)) p q = (Wᴴ * W) q p := by
    intro p q; simp only [mrg, W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 : hs (mrg (fun p : Y × X => w (p.2, p.1))) = hs (Wᴴ * W) := by
    simp only [hs, h2]; exact Finset.sum_comm
  rw [h3, h1]
  have e1 := hs_eq (W * Wᴴ)
  have e2 := hs_eq (Wᴴ * W)
  have : ((W * Wᴴ)ᴴ * (W * Wᴴ)).trace = ((Wᴴ * W)ᴴ * (Wᴴ * W)).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = (W * (Wᴴ * W * Wᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, e2] at this
  exact_mod_cast this

lemma nsq_state {X : Type*} [Fintype X] {psi : EuclideanSpace ℂ X} (h : IsState psi) : nsq (fun i => psi i) = 1 := by
  have : ‖psi‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at this
  exact this

lemma epr_ou {d : ℕ} (i j : Fin d × Fin d) : epr d i j =
    (if i.1 = i.2 then ((√d)⁻¹ : ℂ) else 0) * conj (if j.1 = j.2 then ((√d)⁻¹ : ℂ) else 0) := by
  have ha : ((√d)⁻¹ : ℂ) * ((√d)⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  unfold epr
  by_cases h1 : i.1 = i.2 <;> by_cases h2 : j.1 = j.2 <;> simp [h1, h2, ha]
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section dd
open Polynomial
open Matrix hiding swap
variable {I : Type*} [Fintype I] [DecidableEq I]


noncomputable def ddTsum (φ : ℝ → ℝ) (q : ℂ[X]) : ℝ := (q.roots.map fun z => φ z.re).sum

lemma dd_trace_cfc_re (M : Matrix I I ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = ddTsum φ M.charpoly := by
  rw [ddTsum, hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma dd_trace_cfc_conj (W : Matrix I I ℂ) (hW : star W * W = 1) (d : I → ℝ) (φ : ℝ → ℝ) :
    (W * diagonal (fun s => (d s : ℂ)) * star W).IsHermitian ∧
    ((cfc φ (W * diagonal (fun s => (d s : ℂ)) * star W)).trace).re = ∑ s, φ (d s) := by
  have hH : (W * diagonal (fun s => (d s : ℂ)) * star W).IsHermitian := by
    unfold Matrix.IsHermitian
    simp [Matrix.mul_assoc, Matrix.conjTranspose_mul, star_eq_conjTranspose]
    have : star (fun s => (d s : ℂ)) = fun s => (d s : ℂ) := by
      funext s; simp
    rw [this]
  refine ⟨hH, ?_⟩
  rw [dd_trace_cfc_re _ hH]
  have hcp : (W * diagonal (fun s => (d s : ℂ)) * star W).charpoly = ∏ s, (X - C (d s : ℂ)) := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp [Matrix.charpoly_diagonal]
  rw [hcp, ddTsum]
  have : (∏ s, (X - C (d s : ℂ))) = ((Finset.univ.val.map (fun s => (d s : ℂ))).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.map_map, Function.comp_def]

end dd

section tp
open Matrix hiding swap
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

lemma psum {Y : Type*} [Fintype Y] {S : Type*} [CommSemiring S] (f : Fin n → Y → S) :
    ∑ z : Fin n → Y, ∏ t, f t (z t) = ∏ t, ∑ x, f t x := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

def tp {Y Z : Type*} (n : ℕ) (M : Matrix Y Z ℂ) : Matrix (Fin n → Y) (Fin n → Z) ℂ :=
  Matrix.of fun i j => ∏ t, M (i t) (j t)

lemma tp_mul {Y Z : Type*} [Fintype Y] (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) : tp n (A * B) = tp n A * tp n B := by
  ext i j
  simp only [tp, of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (psum (fun t x => A (i t) x * B x (j t))).symm

lemma tp_diag (d : X → ℂ) : tp n (diagonal d) = diagonal (fun z : Fin n → X => ∏ t, d (z t)) := by
  ext i j
  simp only [tp, of_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma tp_one : tp n (1 : Matrix X X ℂ) = 1 := by
  rw [← diagonal_one, tp_diag]; simp

lemma tp_star {Y Z : Type*} (A : Matrix Y Z ℂ) : tp n Aᴴ = (tp n A)ᴴ := by
  ext i j; simp [tp, conjTranspose_apply]

variable (D : Spectrum X)

def Vn (n : ℕ) : Matrix (Fin n → X) (Fin n → X) ℂ := tp n (D.basis : Matrix X X ℂ)

lemma Vn_iso : (Vn D n)ᴴ * Vn D n = 1 := by
  have h : (D.basis : Matrix X X ℂ)ᴴ * (D.basis : Matrix X X ℂ) = 1 := mem_unitaryGroup_iff'.1 D.basis.2
  rw [Vn, ← tp_star, ← tp_mul, h, tp_one]

lemma Vn_iso' : Vn D n * (Vn D n)ᴴ = 1 := mul_eq_one_comm.1 (Vn_iso D)

/-- spectral function of the n-copy operator -/
def sfn (n : ℕ) (f : (Fin n → X) → ℝ) : Matrix (Fin n → X) (Fin n → X) ℂ :=
  Vn D n * diagonal (fun z => (f z : ℂ)) * (Vn D n)ᴴ

lemma sfn_mul (f g : (Fin n → X) → ℝ) : sfn D n f * sfn D n g = sfn D n (fun z => f z * g z) := by
  unfold sfn
  calc _ = Vn D n * (diagonal (fun z => (f z : ℂ)) * ((Vn D n)ᴴ * Vn D n) * diagonal (fun z => (g z : ℂ))) * (Vn D n)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Vn_iso, Matrix.mul_one, diagonal_mul_diagonal]; push_cast; rfl

lemma sfn_herm (f : (Fin n → X) → ℝ) : (sfn D n f)ᴴ = sfn D n f := by
  unfold sfn
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3; ext z; simp

lemma sfn_con (f : (Fin n → X) → ℝ) (h : ∀ z, |f z| ≤ 1) : Con (sfn D n f) :=
  ((con_of_iso (Vn_iso D)).mul (con_diag fun z => by simpa using h z)).mul (con_of_iso (Vn_iso D)).star

lemma sfn_tr (f : (Fin n → X) → ℝ) : (sfn D n f).trace = ∑ z, (f z : ℂ) := by
  unfold sfn; rw [trace_mul_comm, ← Matrix.mul_assoc, Vn_iso, Matrix.one_mul, trace_diagonal]

lemma sfn_one : sfn D n (fun _ => 1) = 1 := by
  unfold sfn; simp [Vn_iso']

lemma sfn_apply (f : (Fin n → X) → ℝ) (i j) : sfn D n f i j =
    ∑ z, (f z : ℂ) * ((∏ t, (D.basis : Matrix X X ℂ) (i t) (z t)) * conj (∏ t, (D.basis : Matrix X X ℂ) (j t) (z t))) := by
  unfold sfn
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_diagonal, conjTranspose_apply]; simp only [Vn, tp, of_apply, RCLike.star_def]; ring

/-- product weight -/
def pw (z : Fin n → X) : ℝ := ∏ t, D.weight (z t)

lemma pw_nonneg (z : Fin n → X) : 0 ≤ pw D z := Finset.prod_nonneg fun t _ => D.nonneg _

lemma pw_sum : ∑ z : Fin n → X, pw D z = 1 := by
  unfold pw; rw [psum]; simp [D.total]

lemma tp_density : tp n D.density = sfn D n (pw D) := by
  unfold Spectrum.density conjSuperop
  rw [tp_mul, tp_mul, tp_star, tp_diag]
  unfold sfn Vn pw; push_cast; rfl

/-- entropy in bits -/
lemma vn_density : vnEntropy D.density = -∑ x, D.weight x * Real.logb 2 (D.weight x) := by
  unfold vnEntropy
  have h := (dd_trace_cfc_conj (D.basis : Matrix X X ℂ) (mem_unitaryGroup_iff'.1 D.basis.2) D.weight
    (fun x : ℝ => x * Real.logb 2 x)).2
  rw [← h]; rfl

def Lc : ℝ := ∑ x, |Real.logb 2 (D.weight x)|

lemma Lc_nonneg : 0 ≤ Lc D := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma sum_count (z : Fin n → X) (g : X → ℝ) : ∑ t, g (z t) = ∑ x, (count z x : ℝ) * g x := by
  unfold count
  simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp

lemma pw_eq {z : Fin n → X} (hz : ∀ t, 0 < D.weight (z t)) :
    pw D z = (2:ℝ) ^ (∑ x, (count z x : ℝ) * Real.logb 2 (D.weight x)) := by
  rw [← sum_count, Real.rpow_sum_of_pos (by norm_num)]
  exact Finset.prod_congr rfl fun t _ => (Real.rpow_logb (by norm_num) (by norm_num) (hz t)).symm

lemma typ_exp {τ : ℝ} (hn : 0 < n) {z : Fin n → X} (hz : Typical D n τ z) :
    |∑ x, (count z x : ℝ) * Real.logb 2 (D.weight x) + n * vnEntropy D.density| ≤ n * (τ * Lc D) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : ∑ x, (count z x : ℝ) * Real.logb 2 (D.weight x) + n * vnEntropy D.density =
      ∑ x, n * (((count z x : ℝ) / n - D.weight x) * Real.logb 2 (D.weight x)) := by
    rw [vn_density, mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  rw [e, ← Finset.mul_sum, abs_mul, abs_of_pos hn']
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold Lc; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hz.2 x) (abs_nonneg _)

lemma typ_hi {τ : ℝ} (hn : 0 < n) {z : Fin n → X} (hz : Typical D n τ z) :
    pw D z ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density - τ * Lc D)) := by
  rw [pw_eq D hz.1]
  have := (abs_le.1 (typ_exp D hn hz)).2
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma typ_lo {τ : ℝ} (hn : 0 < n) {z : Fin n → X} (hz : Typical D n τ z) :
    (2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density + τ * Lc D)) ≤ pw D z := by
  rw [pw_eq D hz.1]
  have := (abs_le.1 (typ_exp D hn hz)).1
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma var_iid (w f : X → ℝ) (h1 : ∑ x, w x = 1) (h0 : ∑ x, w x * f x = 0) : ∀ n : ℕ,
    ∑ z : Fin n → X, (∏ t, w (z t)) * ∑ t, f (z t) = 0 ∧
    ∑ z : Fin n → X, (∏ t, w (z t)) * (∑ t, f (z t)) ^ 2 = n * ∑ x, w x * f x ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have split : ∀ F : (Fin (n+1) → X) → ℝ, ∑ z, F z = ∑ x, ∑ z : Fin n → X, F (Fin.cons x z) := by
      intro F
      rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]; rfl
    have h2 : ∑ z : Fin n → X, ∏ t, w (z t) = 1 := by rw [psum]; simp [h1]
    constructor
    · rw [split]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ x, ∑ z : Fin n → X, w x * (∏ t, w (z t)) * (f x + ∑ t, f (z t)) =
          w x * f x * (∑ z : Fin n → X, ∏ t, w (z t)) + w x * ∑ z : Fin n → X, (∏ t, w (z t)) * ∑ t, f (z t) := by
        intro x; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      simp only [this, ih.1, h2, mul_one, mul_zero, add_zero, h0]
    · rw [split]
      simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ x, ∑ z : Fin n → X, w x * (∏ t, w (z t)) * (f x + ∑ t, f (z t)) ^ 2 =
          w x * f x ^ 2 * (∑ z : Fin n → X, ∏ t, w (z t)) + 2 * (w x * f x) * (∑ z : Fin n → X, (∏ t, w (z t)) * ∑ t, f (z t))
          + w x * ∑ z : Fin n → X, (∏ t, w (z t)) * (∑ t, f (z t)) ^ 2 := by
        intro x; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      simp only [this, ih.1, ih.2, h2, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
      push_cast; ring

open Classical in
lemma atyp {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    ∑ z : Fin n → X, (if Typical D n τ z then 0 else pw D z) ≤ Fintype.card X / (n * τ ^ 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have key : ∀ x, ∑ z : Fin n → X, pw D z * ((count z x : ℝ) - n * D.weight x) ^ 2 ≤ n := by
    intro x
    let f : X → ℝ := fun y => (if y = x then 1 else 0) - D.weight x
    have h0 : ∑ y, D.weight y * f y = 0 := by
      simp [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, D.total]
    have hv := (var_iid D.weight f D.total h0 n).2
    have e : ∀ z : Fin n → X, ∑ t, f (z t) = (count z x : ℝ) - n * D.weight x := by
      intro z
      have : (count z x : ℝ) = ∑ t, if z t = x then (1:ℝ) else 0 := by
        rw [count, Finset.card_filter]; push_cast; rfl
      rw [this]; simp only [f, Finset.sum_sub_distrib]; simp
    simp only [e] at hv
    unfold pw; rw [hv]
    refine mul_le_of_le_one_right hn'.le ?_
    rw [← D.total]
    refine Finset.sum_le_sum fun y _ => ?_
    refine mul_le_of_le_one_right (D.nonneg y) ?_
    have w1 : D.weight x ≤ 1 := by
      rw [← D.total]; exact Finset.single_le_sum (fun i _ => D.nonneg i) (Finset.mem_univ x)
    have w0 := D.nonneg x
    simp only [f]; split_ifs <;> nlinarith
  calc _ ≤ ∑ z : Fin n → X, ∑ x, pw D z * ((count z x : ℝ) - n * D.weight x) ^ 2 / (n ^ 2 * τ ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have nn : ∀ x ∈ Finset.univ, 0 ≤ pw D z * ((count z x : ℝ) - n * D.weight x) ^ 2 / (n ^ 2 * τ ^ 2) :=
          fun x _ => div_nonneg (mul_nonneg (pw_nonneg D z) (sq_nonneg _)) (by positivity)
        split_ifs with h
        · exact Finset.sum_nonneg nn
        · by_cases h1 : ∀ t, 0 < D.weight (z t)
          · have : ∃ x, τ < |(count z x : ℝ) / n - D.weight x| := by
              by_contra hc; push Not at hc; exact h ⟨h1, hc⟩
            obtain ⟨x, hx⟩ := this
            refine le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ x))
            rw [mul_div_assoc]
            refine le_mul_of_one_le_right (pw_nonneg D z) ?_
            rw [one_le_div (by positivity)]
            have e : (count z x : ℝ) - n * D.weight x = n * ((count z x : ℝ) / n - D.weight x) := by field_simp
            rw [e, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← sq_abs ((count z x : ℝ) / n - D.weight x)]
            exact pow_le_pow_left₀ hτ.le hx.le 2
          · push Not at h1
            obtain ⟨t, ht⟩ := h1
            have : pw D z = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (le_antisymm ht (D.nonneg _))
            rw [this]; simp
    _ = ∑ x, (∑ z : Fin n → X, pw D z * ((count z x : ℝ) - n * D.weight x) ^ 2) / (n ^ 2 * τ ^ 2) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_div]
    _ ≤ ∑ x : X, (n:ℝ) / (n ^ 2 * τ ^ 2) := by
        gcongr with x _; exact key x
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

open Classical in
/-- indicator of typicality -/
def ind (D : Spectrum X) (n : ℕ) (τ : ℝ) (z : Fin n → X) : ℝ := if Typical D n τ z then 1 else 0

lemma typProj_eq (τ : ℝ) : typicalProjector D n τ = sfn D n (ind D n τ) := by
  ext i j
  rw [sfn_apply]
  unfold typicalProjector ind
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

lemma ind_sq (τ : ℝ) (z : Fin n → X) : ind D n τ z * ind D n τ z = ind D n τ z := by
  unfold ind; split_ifs <;> simp

lemma ind_abs (τ : ℝ) (z : Fin n → X) : |ind D n τ z| ≤ 1 := by
  unfold ind; split_ifs <;> simp

end tp
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section vecs
open Matrix hiding swap
variable {X Y R A B : Type*} [Fintype X] [Fintype Y] [Fintype R] [Fintype A] [Fintype B]

def nm (v : X → ℂ) : ℝ := √(nsq v)

lemma nm_eq (v : X → ℂ) : nm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ X)‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma nm_nonneg (v : X → ℂ) : 0 ≤ nm v := Real.sqrt_nonneg _
lemma nm_sq (v : X → ℂ) : nm v ^ 2 = nsq v := Real.sq_sqrt (nsq_nonneg v)

lemma nm_tri (u v w : X → ℂ) : nm (u - w) ≤ nm (u - v) + nm (v - w) := by
  simp only [nm_eq, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma nm_con {K : Matrix Y X ℂ} (h : Con K) (v : X → ℂ) : nm (K *ᵥ v) ≤ nm v := Real.sqrt_le_sqrt (h v)

/-- normalized projection onto the range of a projector -/
def npr (P : Matrix X X ℂ) (v : X → ℂ) : X → ℂ := ((nm (P *ᵥ v))⁻¹ : ℂ) • (P *ᵥ v)

lemma proj_dot {P : Matrix X X ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (v : X → ℂ) :
    star (P *ᵥ v) ⬝ᵥ v = nsq (P *ᵥ v) := by
  rw [← nsq_dot]
  conv_rhs => rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP, hPP]
  rw [star_mulVec, ← dotProduct_mulVec, hP]

lemma pythag {P : Matrix X X ℂ} (hP : Pᴴ = P) (hPP : P * P = P) (v : X → ℂ) :
    nsq (P *ᵥ v) = nsq v - nsq (v - P *ᵥ v) := by
  have h := nsq_add (-(P *ᵥ v)) v
  have h1 : -(P *ᵥ v) + v = v - P *ᵥ v := by abel
  rw [h1, nsq_neg, star_neg, neg_dotProduct, proj_dot hP hPP] at h
  rw [h]; simp; ring

lemma npr_nsq {P : Matrix X X ℂ} {v : X → ℂ} (h : 0 < nm (P *ᵥ v)) : nsq (npr P v) = 1 := by
  rw [npr, nsq_smul, ← nm_sq]
  have : ‖((nm (P *ᵥ v))⁻¹ : ℂ)‖ = (nm (P *ᵥ v))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le]
  rw [this]; field_simp

lemma npr_close [DecidableEq X] {P : Matrix X X ℂ} (hP : Pᴴ = P) (hPP : P * P = P) {v : X → ℂ} (hv : nsq v = 1)
    (h : 0 < nm (P *ᵥ v)) : traceNorm (ou (npr P v) (npr P v) - ou v v) ≤ 2 * nm (v - P *ᵥ v) := by
  refine (pure_sub _ _ (npr_nsq h) hv).trans ?_
  have e : star (npr P v) ⬝ᵥ v = (nm (P *ᵥ v) : ℂ) := by
    rw [npr, star_smul, smul_dotProduct, proj_dot hP hPP, ← nm_sq]
    have h0 : (nm (P *ᵥ v) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [star_inv₀, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    push_cast; field_simp
  rw [e, Complex.ofReal_re, nm_sq, pythag hP hPP, hv]
  unfold nm; gcongr; linarith

/-- reshapes -/
def wA (v : R × (A × B) → ℂ) : Matrix A (R × B) ℂ := Matrix.of fun a q => v (q.1, (a, q.2))
def wB (v : R × (A × B) → ℂ) : Matrix B (R × A) ℂ := Matrix.of fun b q => v (q.1, (q.2, b))
def wR (v : R × (A × B) → ℂ) : Matrix R (A × B) ℂ := Matrix.of fun r q => v (r, q)

lemma hs_wA (v : R × (A × B) → ℂ) : hs (wA v) = nsq v := by
  simp only [hs, nsq, wA, of_apply, Fintype.sum_prod_type]; exact Finset.sum_comm
lemma hs_wB (v : R × (A × B) → ℂ) : hs (wB v) = nsq v := by
  simp only [hs, nsq, wB, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma hs_wR (v : R × (A × B) → ℂ) : hs (wR v) = nsq v := by
  simp only [hs, nsq, wR, of_apply, Fintype.sum_prod_type]

lemma mA (v : R × (A × B) → ℂ) : traceLeft (marginalRA (ou v v)) = wA v * (wA v)ᴴ := by
  ext a a'
  simp [traceLeft, marginalRA, idTensorSuperop, traceRight, ou, wA, Matrix.mul_apply, Fintype.sum_prod_type]
lemma mB (v : R × (A × B) → ℂ) : traceLeft (marginalRB (ou v v)) = wB v * (wB v)ᴴ := by
  ext a a'
  simp [traceLeft, marginalRB, idTensorSuperop, ou, wB, Matrix.mul_apply, Fintype.sum_prod_type]
lemma mR (v : R × (A × B) → ℂ) : traceRight (ou v v) = wR v * (wR v)ᴴ := by
  ext a a'
  simp [traceRight, ou, wR, Matrix.mul_apply, Fintype.sum_prod_type]

def k3 (PR : Matrix R R ℂ) (PA : Matrix A A ℂ) (PB : Matrix B B ℂ) : Matrix (R × (A × B)) (R × (A × B)) ℂ :=
  Matrix.kronecker PR (Matrix.kronecker PA PB)

variable (PR : Matrix R R ℂ) (PA : Matrix A A ℂ) (PB : Matrix B B ℂ)

lemma k3_wA (v : R × (A × B) → ℂ) : wA (k3 PR PA PB *ᵥ v) = PA * wA v * (Matrix.kronecker PR PB)ᵀ := by
  ext a ⟨r, b⟩
  simp only [wA, k3, of_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, kronecker, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma k3_wB (v : R × (A × B) → ℂ) : wB (k3 PR PA PB *ᵥ v) = PB * wB v * (Matrix.kronecker PR PA)ᵀ := by
  ext a ⟨r, b⟩
  simp only [wB, k3, of_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, kronecker, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma k3_wR (v : R × (A × B) → ℂ) : wR (k3 PR PA PB *ᵥ v) = PR * wR v * (Matrix.kronecker PA PB)ᵀ := by
  ext a ⟨r, b⟩
  simp only [wR, k3, of_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, kronecker, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma nsq_star (v : X → ℂ) : nsq (star v) = nsq v := by simp [nsq]

lemma con_tr {K : Matrix X Y ℂ} (h : Con K) : Con Kᵀ := by
  intro v
  have := h.star (star v)
  have e : Kᴴ *ᵥ star v = star (Kᵀ *ᵥ v) := by
    ext i; simp [mulVec, dotProduct, conjTranspose_apply]
  rwa [e, nsq_star, nsq_star] at this

lemma con_k {K : Matrix X X ℂ} {L : Matrix Y Y ℂ} (hK : Con K) (hL : Con L) : Con (Matrix.kronecker K L) := by
  classical
  have e : Matrix.kronecker K L = Matrix.kronecker K 1 * Matrix.kronecker 1 L := by
    simp only [kronecker]; rw [← mul_kronecker_mul]; simp
  rw [e]
  refine Con.mul ?_ ?_
  · intro v
    simp only [nsq, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => ‖v (x, y)‖ ^ 2)]
    refine Finset.sum_le_sum fun y _ => ?_
    refine le_trans (le_of_eq ?_) (hK fun x => v (x, y))
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, Matrix.one_apply]
  · intro v
    simp only [nsq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (le_of_eq ?_) (hL fun y => v (x, y))
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, Matrix.one_apply]

lemma hs_swap (S : Matrix X Y ℂ) : hs (S * Sᴴ) = hs (Sᴴ * S) := by
  have e1 := hs_eq (S * Sᴴ)
  have e2 := hs_eq (Sᴴ * S)
  have : ((S * Sᴴ)ᴴ * (S * Sᴴ)).trace = ((Sᴴ * S)ᴴ * (Sᴴ * S)).trace := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = (S * (Sᴴ * S * Sᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e1, e2] at this
  exact_mod_cast this

lemma pur {Z : Type*} [Fintype Z] (F : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) (hQ : Con Q) (l : ℝ)
    (h : ∀ x, nsq (Fᴴ *ᵥ x) ≤ l * nsq x) : hs ((F * Q) * (F * Q)ᴴ) ≤ l * hs (F * Q) := by
  rw [hs_swap]
  set S := F * Q with hS
  have e : ∀ j, (fun i => (Sᴴ * S) i j) = Sᴴ *ᵥ (fun i => S i j) := fun j => rfl
  have h2 : ∀ x, nsq (Sᴴ *ᵥ x) ≤ l * nsq x := by
    intro x
    rw [hS, conjTranspose_mul, ← mulVec_mulVec]
    exact (hQ.star _).trans (h x)
  unfold hs
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖S i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h2 (fun i => S i j)

lemma hs_smul (c : ℂ) (M : Matrix X Y ℂ) : hs (c • M) = ‖c‖ ^ 2 * hs M := by
  simp [hs, mul_pow, Finset.mul_sum]

/-- purity of a normalized projected marginal -/
lemma pur_n {Z : Type*} [Fintype Z] (F : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) (hQ : Con Q) (l : ℝ)
    (h : ∀ x, nsq (Fᴴ *ᵥ x) ≤ l * nsq x) (c : ℝ) (hc : 0 < c) (h1 : c ^ 2 = hs (F * Q)) (S : Matrix X Z ℂ)
    (hS : S = ((c : ℂ)⁻¹) • (F * Q)) : hs (S * Sᴴ) ≤ l / c ^ 2 := by
  have e : S * Sᴴ = ((c : ℂ)⁻¹ * (c : ℂ)⁻¹) • ((F * Q) * (F * Q)ᴴ) := by
    rw [hS, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp
  rw [e, hs_smul]
  have := pur F Q hQ l h
  have hn : ‖((c : ℂ)⁻¹ * (c : ℂ)⁻¹)‖ ^ 2 = 1 / (c ^ 2 * c ^ 2) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]; field_simp
  rw [hn]
  calc _ ≤ 1 / (c ^ 2 * c ^ 2) * (l * hs (F * Q)) := by gcongr
    _ = _ := by rw [← h1]; field_simp

end vecs

section tps
open Matrix hiding swap
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {n : ℕ} (D : Spectrum X)

lemma sfn_quad (W : Matrix (Fin n → X) Y ℂ) (hW : W * Wᴴ = tp n D.density) (g : (Fin n → X) → ℝ) (l : ℝ)
    (h : ∀ z, g z * pw D z * g z ≤ l) (x : (Fin n → X) → ℂ) :
    nsq ((sfn D n g * W)ᴴ *ᵥ x) ≤ l * nsq x := by
  have e0 : sfn D n g * W * (sfn D n g * W)ᴴ = sfn D n (fun z => g z * pw D z * g z) := by
    rw [conjTranspose_mul, sfn_herm, ← sfn_mul, ← sfn_mul, ← tp_density, ← hW]; simp only [Matrix.mul_assoc]
  have e1 : (nsq ((sfn D n g * W)ᴴ *ᵥ x) : ℂ) = star x ⬝ᵥ (sfn D n (fun z => g z * pw D z * g z) *ᵥ x) := by
    rw [← nsq_dot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, e0]
  set y := (Vn D n)ᴴ *ᵥ x with hy
  have e2 : star x ⬝ᵥ (sfn D n (fun z => g z * pw D z * g z) *ᵥ x) = ((∑ z, (g z * pw D z * g z) * ‖y z‖ ^ 2 : ℝ) : ℂ) := by
    unfold sfn
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← hy]
    have : star x ᵥ* Vn D n = star y := by rw [hy, star_mulVec, conjTranspose_conjTranspose]
    rw [this]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply]; push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Complex.conj_mul', RCLike.star_def]; ring
  have e3 : nsq y = nsq x := by
    have : (nsq y : ℂ) = nsq x := by
      rw [← nsq_dot, ← nsq_dot, hy, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, Vn_iso', one_mulVec]
    exact_mod_cast this
  rw [e2] at e1
  have e4 := Complex.ofReal_injective e1
  rw [e4, ← e3, nsq, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (h z) (by positivity)

/-- weight of a spectral function in a purification -/
lemma sfn_hs (W : Matrix (Fin n → X) Y ℂ) (hW : W * Wᴴ = tp n D.density) (g : (Fin n → X) → ℝ) :
    hs (sfn D n g * W) = ∑ z, g z * pw D z * g z := by
  have e0 : sfn D n g * W * (sfn D n g * W)ᴴ = sfn D n (fun z => g z * pw D z * g z) := by
    rw [conjTranspose_mul, sfn_herm, ← sfn_mul, ← sfn_mul, ← tp_density, ← hW]; simp only [Matrix.mul_assoc]
  have := trx (sfn D n g * W)
  rw [← this, e0, sfn_tr, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma typ_dev (W : Matrix (Fin n → X) Y ℂ) (hW : W * Wᴴ = tp n D.density) {τ : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    hs (W - sfn D n (ind D n τ) * W) ≤ Fintype.card X / (n * τ ^ 2) := by
  have e : W - sfn D n (ind D n τ) * W = sfn D n (fun z => 1 - ind D n τ z) * W := by
    have : sfn D n (fun z => 1 - ind D n τ z) = 1 - sfn D n (ind D n τ) := by
      rw [← sfn_one D]; unfold sfn
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; push_cast; rfl
    rw [this, Matrix.sub_mul, Matrix.one_mul]
  rw [e, sfn_hs D W hW]
  refine le_trans (le_of_eq ?_) (atyp D hτ hn)
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold ind; split_ifs <;> simp

end tps
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section blk
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]

lemma psum2 {Y Z : Type*} [Fintype Y] [Fintype Z] {S : Type*} [CommSemiring S] {n : ℕ} (f : Fin n → Y → Z → S) :
    ∑ y : Fin n → Y, ∑ z : Fin n → Z, ∏ t, f t (y t) (z t) = ∏ t, ∑ y, ∑ z, f t y z := by
  have : ∀ y : Fin n → Y, ∑ z : Fin n → Z, ∏ t, f t (y t) (z t) = ∏ t, ∑ z, f t (y t) z :=
    fun y => psum (fun t z => f t (y t) z)
  simp only [this]
  exact psum (fun t y => ∑ z, f t y z)

/-- n-copy amplitude -/
def bv (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) : (Fin n → R) × ((Fin n → A) × (Fin n → B)) → ℂ :=
  fun i => blockVector n phi i

lemma bv_apply (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) (r a b) :
    bv n phi (r, (a, b)) = ∏ t, phi (r t, (a t, b t)) := rfl

lemma blkA (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) :
    wA (bv n phi) * (wA (bv n phi))ᴴ = tp n (traceLeft (marginalRA (pureDensity phi))) := by
  rw [pd_eq, mA]
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, wA, of_apply, tp, bv_apply, Fintype.sum_prod_type, star_prod,
    ← Finset.prod_mul_distrib]
  exact psum2 (fun t r b => phi (r, (a t, b)) * star (phi (r, (a' t, b))))
lemma blkB (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) :
    wB (bv n phi) * (wB (bv n phi))ᴴ = tp n (traceLeft (marginalRB (pureDensity phi))) := by
  rw [pd_eq, mB]
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, wB, of_apply, tp, bv_apply, Fintype.sum_prod_type, star_prod,
    ← Finset.prod_mul_distrib]
  exact psum2 (fun t r b => phi (r, (b, a t)) * star (phi (r, (b, a' t))))
lemma blkR (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) :
    wR (bv n phi) * (wR (bv n phi))ᴴ = tp n (traceRight (pureDensity phi)) := by
  rw [pd_eq, mR]
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, wR, of_apply, tp, bv_apply, Fintype.sum_prod_type, star_prod,
    ← Finset.prod_mul_distrib]
  exact psum2 (fun t r b => phi (a t, (r, b)) * star (phi (a' t, (r, b))))

lemma bv_nsq {phi : EuclideanSpace ℂ (R × (A × B))} (h : IsState phi) (n : ℕ) : nsq (bv n phi) = 1 := by
  have h1 := nsq_state h
  have : nsq (bv n phi) = ∏ t : Fin n, nsq (fun i => phi i) := by
    simp only [nsq, Fintype.sum_prod_type, bv_apply, norm_prod, ← Finset.prod_pow]
    have : ∀ r : Fin n → R, ∑ a : Fin n → A, ∑ b : Fin n → B, ∏ t, ‖phi (r t, (a t, b t))‖ ^ 2 =
      ∏ t, ∑ a, ∑ b, ‖phi (r t, (a, b))‖ ^ 2 := fun r => psum2 (fun t a b => ‖phi (r t, (a, b))‖ ^ 2)
    simp only [this]
    exact psum (fun (t : Fin n) r => ∑ a, ∑ b, ‖phi (r, (a, b))‖ ^ 2)
  rw [this]; simp [h1]

end blk

section schu
open Matrix hiding swap
variable {X R B : Type*} [Fintype X] [DecidableEq X] [Fintype R] [Fintype B]

lemma schu_ch {P : Matrix X X ℂ} (hP : Pᴴ = P) (hPP : P * P = P) {fb : EuclideanSpace ℂ X} (h : IsState fb) :
    IsChannel (schumacher P fb) := by
  have hf := nsq_state h
  have hq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hPP]; simp
  refine ch_of (J := Option X) (fun o => match o with
    | none => P
    | some k => Matrix.of fun x y => fb x * (1 - P) k y) ?_ ?_
  · rw [Fintype.sum_option]; dsimp only
    rw [hP, hPP]
    have : ∑ k, (Matrix.of fun x y => fb x * (1 - P) k y)ᴴ * (Matrix.of fun x y => fb x * (1 - P) k y) = 1 - P := by
      conv_rhs => rw [← hq]
      ext y y'
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul']
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := nsq_dot (fun i => fb i)
      rw [hf] at h2
      simp only [dotProduct, Pi.star_apply] at h2
      calc _ = (∑ x, star (fb x) * fb x) * (star ((1 - P) k y) * (1 - P) k y') := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h2]; simp
    rw [this]; abel
  · intro M
    rw [Fintype.sum_option]; dsimp only
    unfold schumacher
    congr 1
    have e : ((1 - P) * M).trace = ((1 - P) * M * (1 - P)ᴴ).trace := by
      rw [trace_mul_comm ((1 - P) * M), ← Matrix.mul_assoc, hq]
    rw [e]
    ext x x'
    simp only [Matrix.smul_apply, pureDensity, of_apply, smul_eq_mul, Matrix.sum_apply, trace, diag_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma schu_fix {P : Matrix X X ℂ} (fb : EuclideanSpace ℂ X) (u : R × (X × B) → ℂ) (h : P * wA u = wA u) :
    idTensorSuperop (first (schumacher P fb)) (ou u u) = ou u u := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  have h1 : ∀ r a b, ∑ x, P a x * u (r, (x, b)) = u (r, (a, b)) := by
    intro r a b
    have := congrFun (congrFun h a) (r, b)
    simpa [Matrix.mul_apply, wA] using this
  let M : Matrix X X ℂ := Matrix.of fun a a' => u (r, (a, b)) * conj (u (r', (a', b')))
  show schumacher P fb M a a' = M a a'
  have hM : P * M = M := by
    ext x y
    simp only [Matrix.mul_apply, M, of_apply, ← mul_assoc, ← Finset.sum_mul, h1]
  have hM' : M * Pᴴ = M := by
    ext x y
    simp only [Matrix.mul_apply, M, of_apply, conjTranspose_apply, mul_assoc]
    rw [← Finset.mul_sum, ← h1 r' y b', map_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [map_mul, RCLike.star_def]; ring
  unfold schumacher
  rw [hM, hM', Matrix.sub_mul, hM, Matrix.one_mul, sub_self, trace_zero, zero_smul, add_zero]
end schu

section joint
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]

lemma k3_mul (P P' : Matrix R R ℂ) (Q Q' : Matrix A A ℂ) (S S' : Matrix B B ℂ) :
    k3 P Q S * k3 P' Q' S' = k3 (P * P') (Q * Q') (S * S') := by
  unfold k3; simp only [kronecker, ← mul_kronecker_mul]

lemma k3_star (P : Matrix R R ℂ) (Q : Matrix A A ℂ) (S : Matrix B B ℂ) : (k3 P Q S)ᴴ = k3 Pᴴ Qᴴ Sᴴ := by
  unfold k3; simp only [kronecker, conjTranspose_kronecker]

lemma k3_con {P : Matrix R R ℂ} {Q : Matrix A A ℂ} {S : Matrix B B ℂ} (h1 : Con P) (h2 : Con Q) (h3 : Con S) :
    Con (k3 P Q S) := con_k h1 (con_k h2 h3)

variable [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma k3_dev {P : Matrix R R ℂ} {Q : Matrix A A ℂ} {S : Matrix B B ℂ} (h1 : Con P) (h2 : Con Q)
    (v : R × (A × B) → ℂ) :
    nm (v - k3 P Q S *ᵥ v) ≤ √(hs (wR v - P * wR v)) + √(hs (wA v - Q * wA v)) + √(hs (wB v - S * wB v)) := by
  have e1 : nm (v - k3 P 1 1 *ᵥ v) = √(hs (wR v - P * wR v)) := by
    unfold nm; rw [← hs_wR]; congr 2
    have : wR (v - k3 P 1 1 *ᵥ v) = wR v - wR (k3 P 1 1 *ᵥ v) := by ext i j; simp [wR]
    rw [this, k3_wR]; simp [kronecker]
  have e2 : nm (v - k3 1 Q 1 *ᵥ v) = √(hs (wA v - Q * wA v)) := by
    unfold nm; rw [← hs_wA]; congr 2
    have : wA (v - k3 1 Q 1 *ᵥ v) = wA v - wA (k3 1 Q 1 *ᵥ v) := by ext i j; simp [wA]
    rw [this, k3_wA]; simp [kronecker]
  have e3 : nm (v - k3 1 1 S *ᵥ v) = √(hs (wB v - S * wB v)) := by
    unfold nm; rw [← hs_wB]; congr 2
    have : wB (v - k3 1 1 S *ᵥ v) = wB v - wB (k3 1 1 S *ᵥ v) := by ext i j; simp [wB]
    rw [this, k3_wB]; simp [kronecker]
  rw [← e1, ← e2, ← e3]
  have c1 : Con (k3 P (1 : Matrix A A ℂ) (1 : Matrix B B ℂ)) := k3_con h1 con_one con_one
  have c2 : Con (k3 (1 : Matrix R R ℂ) Q (1 : Matrix B B ℂ)) := k3_con con_one h2 con_one
  have s1 : k3 P Q S *ᵥ v = k3 P 1 1 *ᵥ (k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v)) := by
    rw [mulVec_mulVec, mulVec_mulVec, k3_mul, k3_mul]; simp
  rw [s1]
  have t1 := nm_tri v (k3 P 1 1 *ᵥ v) (k3 P 1 1 *ᵥ (k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v)))
  have t2 : nm (k3 P 1 1 *ᵥ v - k3 P 1 1 *ᵥ (k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v))) ≤ nm (v - k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v)) := by
    rw [← mulVec_sub]; exact nm_con c1 _
  have t3 := nm_tri v (k3 1 Q 1 *ᵥ v) (k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v))
  have t4 : nm (k3 1 Q 1 *ᵥ v - k3 1 Q 1 *ᵥ (k3 1 1 S *ᵥ v)) ≤ nm (v - k3 1 1 S *ᵥ v) := by
    rw [← mulVec_sub]; exact nm_con c2 _
  linarith

lemma ind_proj {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) :
    (sfn D n (ind D n τ))ᴴ = sfn D n (ind D n τ) ∧ sfn D n (ind D n τ) * sfn D n (ind D n τ) = sfn D n (ind D n τ) ∧
    Con (sfn D n (ind D n τ)) :=
  ⟨sfn_herm D _, by rw [sfn_mul]; congr 1; ext z; exact ind_sq D τ z, sfn_con D _ (ind_abs D τ)⟩

lemma lam_nonneg (n : ℕ) (x : ℝ) : 0 ≤ (2:ℝ) ^ (-(n:ℝ) * x) := by positivity

lemma ind_lam {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) {n : ℕ} (hn : 0 < n) (τ : ℝ) (z : Fin n → X) :
    ind D n τ z * pw D z * ind D n τ z ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density - τ * Lc D)) := by
  unfold ind
  split_ifs with h
  · simpa using typ_hi D hn h
  · simpa using lam_nonneg _ _

/-- rank of a typical projector -/
lemma typ_rank {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) :
    ((sfn D n (ind D n τ)).rank : ℝ) = ∑ z, ind D n τ z := by
  classical
  have hu : IsUnit (Vn D n).det := by
    have := congrArg Matrix.det (Vn_iso D (n := n))
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one_right _ this
  have hu' : IsUnit (Vn D n)ᴴ.det := by
    rw [det_conjTranspose]; exact hu.star
  unfold sfn
  rw [rank_mul_eq_left_of_isUnit_det _ _ hu', rank_mul_eq_right_of_isUnit_det _ _ hu, rank_diagonal]
  have : ∀ z, ind D n τ z = if ((ind D n τ z : ℝ) : ℂ) ≠ 0 then 1 else 0 := by
    intro z; unfold ind; split_ifs <;> simp_all
  conv_rhs => rw [Finset.sum_congr rfl fun z _ => this z]
  rw [Finset.sum_boole, Fintype.card_subtype]

lemma typ_card_le {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ∑ z : Fin n → X, ind D n τ z ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density + τ * Lc D)) := by
  have h : ∑ z : Fin n → X, ind D n τ z * (2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density + τ * Lc D)) ≤ 1 := by
    rw [← pw_sum D (n := n)]
    refine Finset.sum_le_sum fun z _ => ?_
    unfold ind; split_ifs with h
    · simpa using typ_lo D hn h
    · simpa using pw_nonneg D z
  rw [← Finset.sum_mul, neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_one (by positivity)] at h
  exact h

lemma typ_card_ge {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) :
    (1 - Fintype.card X / (n * τ ^ 2)) * (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density - τ * Lc D)) ≤ ∑ z : Fin n → X, ind D n τ z := by
  classical
  have h1 : 1 - Fintype.card X / (n * τ ^ 2) ≤ ∑ z : Fin n → X, ind D n τ z * pw D z := by
    have := atyp D hτ hn
    have e : ∑ z : Fin n → X, ind D n τ z * pw D z + ∑ z : Fin n → X, (if Typical D n τ z then 0 else pw D z) = 1 := by
      rw [← pw_sum D (n := n), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold ind; split_ifs <;> simp
    linarith
  have h2 : ∑ z : Fin n → X, ind D n τ z * pw D z ≤ (∑ z : Fin n → X, ind D n τ z) * (2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density - τ * Lc D)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    unfold ind; split_ifs with h
    · simpa using typ_hi D hn h
    · simp
  have h3 := h1.trans h2
  rw [neg_mul, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h3
  exact h3
end joint
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section jt
open Matrix hiding swap

/-- typical projector and its size -/
def tpj {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) := sfn D n (ind D n τ)
def tsz {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) : ℝ := ∑ z : Fin n → X, ind D n τ z

lemma tpj_eq {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) :
    typicalProjector D n τ = tpj D n τ := typProj_eq D τ

lemma window {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) {n : ℕ} (hn : 0 < n) {τ δ : ℝ} (hτ : 0 < τ)
    (hL : τ * Lc D ≤ δ / 2) (hf : Fintype.card X / (n * τ ^ 2) ≤ 1 / 2) (h1 : 1 ≤ n * (δ / 2)) :
    (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density - δ)) ≤ tsz D n τ ∧ tsz D n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density + δ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < δ := by
    by_contra h; push Not at h
    have : (n:ℝ) * (δ/2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn'.le (by linarith)
    linarith
  constructor
  · refine le_trans ?_ (typ_card_ge D hn hτ)
    have h2 : (1/2 : ℝ) * (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density - τ * Lc D)) = (2:ℝ) ^ ((n:ℝ) * (vnEntropy D.density - τ * Lc D) - 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ 1 - Fintype.card X / (n * τ ^ 2) by linarith) (by positivity))
    rw [h2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  · refine (typ_card_le D hn τ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith

lemma lam2 {n : ℕ} {H τL δ p : ℝ} (hL : τL ≤ δ / 2) (hp : 1/2 ≤ p) (h1 : 1 ≤ n * (δ / 2)) :
    (2:ℝ) ^ (-(n:ℝ) * (H - τL)) / p ≤ (2:ℝ) ^ (-(n:ℝ) * (H - δ)) := by
  rw [div_le_iff₀ (by linarith)]
  have h2 : (2:ℝ) ^ (-(n:ℝ) * (H - δ) - 1) = (2:ℝ) ^ (-(n:ℝ) * (H - δ)) * (1/2) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
  calc _ ≤ (2:ℝ) ^ (-(n:ℝ) * (H - δ) - 1) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ ≤ _ := by rw [h2]; gcongr

variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]
  [Nonempty R] [Nonempty A] [Nonempty B]

set_option maxHeartbeats 1600000 in
/-- all n-copy projection estimates for a single tolerance -/
lemma jt (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) (eps : ℝ) (he : 0 < eps) (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      0 < n ∧ 1 ≤ n * (δ / 2) ∧
      0 < nm (k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ∧
      nm (bv n phi - k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ≤ eps ∧
      nm (bv n phi - k3 1 (tpj DA n τ) 1 *ᵥ bv n phi) ≤ eps ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DA.density - δ)) ≤ tsz DA n τ ∧ tsz DA n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DA.density + δ))) ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DB.density - δ)) ≤ tsz DB n τ ∧ tsz DB n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DB.density + δ))) ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DR.density - δ)) ≤ tsz DR n τ ∧ tsz DR n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DR.density + δ))) ∧
      (∀ u, u = npr (k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ)) (bv n phi) →
        nsq u = 1 ∧ traceNorm (ou u u - ou (bv n phi) (bv n phi)) ≤ 2 * eps ∧
        hs (wA u * (wA u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DA.density - δ)) ∧
        hs (wB u * (wB u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DB.density - δ)) ∧
        hs (wR u * (wR u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DR.density - δ)) ∧
        tpj DA n τ * wA u = wA u ∧ tpj DB n τ * wB u = wB u ∧ tpj DR n τ * wR u = wR u) := by
  set L := 1 + Lc DA + Lc DB + Lc DR with hLd
  have lA := Lc_nonneg DA; have lB := Lc_nonneg DB; have lR := Lc_nonneg DR
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by linarith
  set τ := δ / (2 * L) with hτd
  have hτ : 0 < τ := by positivity
  have hτL : τ * L = δ / 2 := by rw [hτd]; field_simp
  have hLA : τ * Lc DA ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLB : τ * Lc DB ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLR : τ * Lc DR ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  set κ := min eps 1 / 6 with hκd
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 6 := by rw [hκd]; gcongr; exact min_le_right _ _
  have hκe : 6 * κ ≤ eps := by rw [hκd]; linarith [min_le_left eps 1]
  set C : ℝ := Fintype.card A + Fintype.card B + Fintype.card R with hC
  refine ⟨τ, hτ, by rw [hτd, div_le_iff₀ (by positivity)]; nlinarith, ⌈C / (κ ^ 2 * τ ^ 2)⌉₊ + ⌈2 / δ⌉₊ + 1, by omega, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : C / (κ ^ 2 * τ ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / (κ ^ 2 * τ ^ 2)⌉₊ ≤ n))
  have hn2 : 2 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ ≤ n))
  have h1 : 1 ≤ n * (δ / 2) := by rw [div_le_iff₀ hδ] at hn2; linarith
  have fC : ∀ c : ℝ, c ≤ C → c / (n * τ ^ 2) ≤ κ ^ 2 := by
    intro c hc
    rw [div_le_iff₀ (by positivity)] at hn1 ⊢
    calc c ≤ C := hc
      _ ≤ n * (κ ^ 2 * τ ^ 2) := hn1
      _ = _ := by ring
  have cA : (Fintype.card A : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card B), Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  have cB : (Fintype.card B : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A), Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  have cR : (Fintype.card R : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card B), Nat.cast_nonneg (α := ℝ) (Fintype.card A)])
  have hκ2 : κ ^ 2 ≤ 1/2 := by nlinarith
  have WA : wA (bv n phi) * (wA (bv n phi))ᴴ = tp n DA.density := by rw [hDA]; exact blkA n phi
  have WB : wB (bv n phi) * (wB (bv n phi))ᴴ = tp n DB.density := by rw [hDB]; exact blkB n phi
  have WR : wR (bv n phi) * (wR (bv n phi))ᴴ = tp n DR.density := by rw [hDR]; exact blkR n phi
  obtain ⟨sA, pA, kA⟩ := ind_proj DA n τ
  obtain ⟨sB, pB, kB⟩ := ind_proj DB n τ
  obtain ⟨sR, pR, kR⟩ := ind_proj DR n τ
  have dA : √(hs (wA (bv n phi) - tpj DA n τ * wA (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DA _ WA hτ hn0).trans cA⟩
  have dB : √(hs (wB (bv n phi) - tpj DB n τ * wB (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DB _ WB hτ hn0).trans cB⟩
  have dR : √(hs (wR (bv n phi) - tpj DR n τ * wR (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DR _ WR hτ hn0).trans cR⟩
  have hv := bv_nsq hphi n
  set P := k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) with hPd
  have hPs : Pᴴ = P := by rw [hPd, k3_star]; unfold tpj; rw [sA, sB, sR]
  have hPP : P * P = P := by rw [hPd, k3_mul]; unfold tpj; rw [pA, pB, pR]
  have dv : nm (bv n phi - P *ᵥ bv n phi) ≤ 3 * κ := by
    have := k3_dev (P := tpj DR n τ) (Q := tpj DA n τ) (S := tpj DB n τ) kR kA (bv n phi)
    linarith
  have dv2 : nm (bv n phi - k3 1 (tpj DA n τ) 1 *ᵥ bv n phi) ≤ κ := by
    have := k3_dev (P := (1 : Matrix (Fin n → R) (Fin n → R) ℂ)) (Q := tpj DA n τ) (S := (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) con_one kA (bv n phi)
    have z1 : hs (0 : Matrix (Fin n → R) ((Fin n → A) × (Fin n → B)) ℂ) = 0 := by simp [hs]
    have z2 : hs (0 : Matrix (Fin n → B) ((Fin n → R) × (Fin n → A)) ℂ) = 0 := by simp [hs]
    rw [Matrix.one_mul, Matrix.one_mul, sub_self, sub_self, z1, z2, Real.sqrt_zero] at this
    linarith
  have hp2 : 1/2 ≤ nm (P *ᵥ bv n phi) ^ 2 := by
    rw [nm_sq, pythag hPs hPP, hv, ← nm_sq]
    have := nm_nonneg (bv n phi - P *ᵥ bv n phi)
    nlinarith
  have hp : 0 < nm (P *ᵥ bv n phi) := by
    rcases (nm_nonneg (P *ᵥ bv n phi)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hp2; norm_num at hp2
  refine ⟨hn0, h1, hp, by linarith, by linarith, window DA hn0 hτ hLA (cA.trans hκ2) h1, window DB hn0 hτ hLB (cB.trans hκ2) h1,
    window DR hn0 hτ hLR (cR.trans hκ2) h1, ?_⟩
  rintro u rfl
  have uA : wA (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DA n τ * wA (bv n phi) * (Matrix.kronecker (tpj DR n τ) (tpj DB n τ))ᵀ) := by
    rw [← k3_wA]; rfl
  have uB : wB (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DB n τ * wB (bv n phi) * (Matrix.kronecker (tpj DR n τ) (tpj DA n τ))ᵀ) := by
    rw [← k3_wB]; rfl
  have uR : wR (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DR n τ * wR (bv n phi) * (Matrix.kronecker (tpj DA n τ) (tpj DB n τ))ᵀ) := by
    rw [← k3_wR]; rfl
  refine ⟨npr_nsq hp, (npr_close hPs hPP hv hp).trans (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pur_n _ _ (con_tr (con_k kR kB)) _ (sfn_quad DA _ WA _ _ (ind_lam DA hn0 τ)) _ hp ?_ _ uA).trans (lam2 hLA hp2 h1)
    rw [nm_sq, ← hs_wA, hPd, k3_wA]; rfl
  · refine (pur_n _ _ (con_tr (con_k kR kA)) _ (sfn_quad DB _ WB _ _ (ind_lam DB hn0 τ)) _ hp ?_ _ uB).trans (lam2 hLB hp2 h1)
    rw [nm_sq, ← hs_wB, hPd, k3_wB]; rfl
  · refine (pur_n _ _ (con_tr (con_k kA kB)) _ (sfn_quad DR _ WR _ _ (ind_lam DR hn0 τ)) _ hp ?_ _ uR).trans (lam2 hLR hp2 h1)
    rw [nm_sq, ← hs_wR, hPd, k3_wR]; rfl
  · rw [uA, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DA n τ * tpj DA n τ = tpj DA n τ from pA]
  · rw [uB, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DB n τ * tpj DB n τ = tpj DB n τ from pB]
  · rw [uR, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DR n τ * tpj DR n τ = tpj DR n τ from pR]

end jt

section conv
variable {X : Type*} [Fintype X]
lemma state_of {psi : EuclideanSpace ℂ X} (h : nsq (fun i => psi i) = 1) : IsState psi := by
  unfold IsState
  rw [EuclideanSpace.norm_eq]
  have : √(∑ i, ‖psi i‖ ^ 2) = √ (nsq fun i => psi i) := rfl
  rw [this, h]; simp

lemma act_nm (P : Matrix X X ℂ) (v : EuclideanSpace ℂ X) : ‖act P v‖ = nm (P *ᵥ fun i => v i) := by
  rw [nm_eq]; rfl

lemma np_eq (P : Matrix X X ℂ) (v : EuclideanSpace ℂ X) :
    (fun i => normalizeProjection P v i) = npr P (fun i => v i) := by
  unfold normalizeProjection npr
  rw [act_nm]; rfl

/-- a typical fallback vector -/
lemma fb_exists [DecidableEq X] (D : Spectrum X) {n : ℕ} {τ : ℝ} (h : 0 < tsz D n τ) :
    ∃ fb : EuclideanSpace ℂ (Fin n → X), IsState fb ∧ tpj D n τ *ᵥ (fun i => fb i) = fun i => fb i := by
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  have hz1 : ind D n τ z = 1 := by unfold ind at hz ⊢; split_ifs at hz ⊢ <;> simp_all
  have hc : ∀ z', ((Vn D n)ᴴ *ᵥ fun i => Vn D n i z) z' = if z' = z then 1 else 0 := by
    intro z'
    have := congrFun (congrFun (Vn_iso D (n := n)) z') z
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  refine ⟨WithLp.toLp 2 (fun i => Vn D n i z), state_of ?_, ?_⟩
  · have := hc z
    have h2 := nsq_dot (fun i => Vn D n i z)
    rw [if_pos rfl] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at this
    simp only [dotProduct, Pi.star_apply] at h2
    rw [this] at h2
    exact_mod_cast h2.symm
  · show tpj D n τ *ᵥ (fun i => Vn D n i z) = fun i => Vn D n i z
    unfold tpj sfn
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.conjTranspose_apply, RCLike.star_def] at hc ⊢
    simp [hc, hz1]
end conv
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section comp
open Matrix hiding swap
variable {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

lemma ou_conj2 {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (u v : ι → ℂ) :
    A * ou u v * Aᴴ = ou (A *ᵥ u) (A *ᵥ v) := by
  ext i j
  simp only [ou, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- compress with a partial isometry, replace on failure -/
def compS (J : Matrix K X ℂ) (fb : K → ℂ) : Superop X K :=
  fun M => J * M * Jᴴ + ((1 - Jᴴ * J) * M).trace • ou fb fb

lemma compS_ch {J : Matrix K X ℂ} (hP : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J) {fb : K → ℂ} (hf : nsq fb = 1) :
    IsChannel (compS J fb) := by
  set P := Jᴴ * J with hPd
  have hPh : Pᴴ = P := by rw [hPd]; simp
  have hq : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hP]; simp
  refine ch_of (J := Option X) (fun o => match o with
    | none => J
    | some k => Matrix.of fun x y => fb x * (1 - P) k y) ?_ ?_
  · rw [Fintype.sum_option]; dsimp only
    have : ∑ k, (Matrix.of fun x y => fb x * (1 - P) k y)ᴴ * (Matrix.of fun x y => fb x * (1 - P) k y) = 1 - P := by
      conv_rhs => rw [← hq]
      ext y y'
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul']
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := nsq_dot fb
      rw [hf] at h2
      simp only [dotProduct, Pi.star_apply] at h2
      calc _ = (∑ x, star (fb x) * fb x) * (star ((1 - P) k y) * (1 - P) k y') := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h2]; simp
    rw [this, ← hPd]; abel
  · intro M
    rw [Fintype.sum_option]; dsimp only
    unfold compS
    congr 1
    have e : ((1 - P) * M).trace = ((1 - P) * M * (1 - P)ᴴ).trace := by
      rw [trace_mul_comm ((1 - P) * M), ← Matrix.mul_assoc, hq]
    rw [← hPd, e]
    ext x x'
    simp only [Matrix.smul_apply, ou, of_apply, smul_eq_mul, Matrix.sum_apply, trace, diag_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma compS_ou {J : Matrix K X ℂ} {P : Matrix X X ℂ} (hJ : Jᴴ * J = P) (fb : K → ℂ) (u v : X → ℂ) (hu : P *ᵥ u = u) :
    compS J fb (ou u v) = ou (J *ᵥ u) (J *ᵥ v) := by
  unfold compS
  have : (1 - Jᴴ * J) * ou u v = 0 := by
    have h2 : (Jᴴ * J) * ou u v = ou u v := by
      ext i j
      have := congrFun hu i
      simp only [hJ, ou, Matrix.mul_apply, ← mul_assoc, ← Finset.sum_mul]
      congr 1
    rw [Matrix.sub_mul, h2, Matrix.one_mul, sub_self]
  rw [this, trace_zero, zero_smul, add_zero]
  exact ou_conj2 J u v

/-- embedding of the typical subspace into a register of dimension d -/
lemma emb_exists (D : Spectrum X) {n : ℕ} {τ : ℝ} {d : ℕ} (h : tsz D n τ ≤ d) :
    ∃ J : Matrix (Fin d) (Fin n → X) ℂ, Jᴴ * J = tpj D n τ := by
  classical
  let S := {z : Fin n → X // Typical D n τ z}
  have hc : Fintype.card S ≤ Fintype.card (Fin d) := by
    have : tsz D n τ = Fintype.card S := by
      unfold tsz ind; rw [Finset.sum_boole, Fintype.card_subtype]
    rw [this] at h; simpa using (by exact_mod_cast h : Fintype.card S ≤ d)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  let E : Matrix (Fin d) (Fin n → X) ℂ := Matrix.of fun k z => if h : Typical D n τ z then (if k = j ⟨z, h⟩ then 1 else 0) else 0
  have hE : Eᴴ * E = diagonal (fun z => (ind D n τ z : ℂ)) := by
    ext z z'
    simp only [Matrix.mul_apply, conjTranspose_apply, E, of_apply, diagonal_apply, ind]
    by_cases h1 : Typical D n τ z
    · by_cases h2 : Typical D n τ z'
      · simp only [h1, h2, dif_pos, if_true]
        by_cases h3 : z = z'
        · subst h3; simp
        · have : j ⟨z, h1⟩ ≠ j ⟨z', h2⟩ := fun h => h3 (congrArg Subtype.val (j.injective h))
          simp [h3]; exact fun h => h3 (congrArg Subtype.val h).symm
      · have : z ≠ z' := by rintro rfl; exact h2 h1
        simp [h2, this]
    · simp [h1]
  refine ⟨E * (Vn D n)ᴴ, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  unfold tpj sfn
  rw [← hE]; simp only [Matrix.mul_assoc]
end comp

section mother
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma target_conj (l : ℕ) : (motherTarget l : Superop (R × (A × B)) (R × (Fin l × (Fin l × (A × B))))) =
    conjSuperop (Matrix.of fun i j => if j = (i.1, i.2.2.2) ∧ i.2.1 = i.2.2.1 then ((√l)⁻¹ : ℂ) else 0) := by
  funext M
  ext i j
  simp only [motherTarget, conjSuperop, epr_ou, Matrix.mul_apply, conjTranspose_apply, of_apply, ite_and]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, apply_ite, star_zero, mul_zero, mul_ite,
    RCLike.star_def, map_zero]
  split_ifs <;> simp <;> ring

lemma target_ch {l : ℕ} (hl : 0 < l) :
    IsChannel (motherTarget l : Superop (R × (A × B)) (R × (Fin l × (Fin l × (A × B))))) := by
  rw [target_conj]
  apply ch_conj
  have ha : ((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ) = (l : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  let e : R × (Fin l × (Fin l × (A × B))) ≃ (Fin l × Fin l) × (R × (A × B)) :=
    { toFun := fun i => ((i.2.1, i.2.2.1), (i.1, i.2.2.2))
      invFun := fun i => (i.2.1, (i.1.1, (i.1.2, i.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun i => if i.1.1 = i.1.2 then (if i.2 = x then (if x = y then (l:ℂ)⁻¹ else 0) else 0) else 0)]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁ := Fin l)]
    have h1 : ∀ s s' : Fin l, ∑ p : R × (A × B), (if s = s' then (if p = x then (if x = y then (l:ℂ)⁻¹ else 0) else 0) else 0) =
        if s = s' then (if x = y then (l:ℂ)⁻¹ else 0) else 0 := by
      intro s s'; split_ifs <;> simp
    simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp [hl0]
  · rintro ⟨r, s, s', p⟩
    simp only [conjTranspose_apply, of_apply, e, Equiv.coe_fn_mk]
    by_cases h1 : s = s' <;> by_cases h2 : x = (r, p) <;> by_cases h3 : y = (r, p)
    · subst h2; subst h3; simp [h1, ha]
    · have : x ≠ y := fun h => h3 (h ▸ h2)
      simp [h1, h3, this]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h2]
    all_goals simp [h1]

/-- discard the padding register and reorder -/
def Tpad (l p : ℕ) : Superop ((R × Fin l) × (((A × B) × Fin p) × Fin l)) (R × (Fin l × (Fin l × (A × B)))) :=
  fun M i j => ∑ z, M ((i.1, i.2.1), ((i.2.2.2, z), i.2.2.1)) ((j.1, j.2.1), ((j.2.2.2, z), j.2.2.1))

lemma Tpad_ch (l p : ℕ) : IsChannel (Tpad (R := R) (A := A) (B := B) l p) := by
  let e : ((R × Fin l) × (((A × B) × Fin p) × Fin l)) ≃ (R × (Fin l × (Fin l × (A × B)))) × Fin p :=
    { toFun := fun x => ((x.1.1, (x.1.2, (x.2.2, x.2.1.1))), x.2.1.2)
      invFun := fun y => ((y.1.1, y.1.2.1), ((y.1.2.2.2, y.2), y.1.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ch_comp ch_trR (ch_reindex e)

lemma out_ch {l q : ℕ} {Enc : Superop A (Fin l × Fin q)} {Dec : Superop (Fin q × B) (Fin l × (A × B))}
    (hE : IsChannel Enc) (hD : IsChannel Dec) :
    IsChannel (motherOutput (R := R) (A := A) (B := B) Enc Dec) :=
  ch_tensor (Φ := idTensorSuperop Dec ∘ (associate ∘ first Enc)) (ch_comp (ch_tensor hD) (ch_comp ch_assoc (ch_first hE)))

/-- one block of the mother protocol, for an arbitrary encoder that acts isometrically on the state -/
lemma mother_block [Nonempty A] [Nonempty B] {l q d : ℕ} (hl : 0 < l) (hq : 0 < q) (f : Fin q × Fin l ≃ Fin d)
    (u : R × (A × B) → ℂ) (w : (R × Fin d) × B → ℂ) (hw : nsq w = 1)
    (hg : ∀ r r', wR u r ⬝ᵥ star (wR u r') = traceRight (mrg w) r r')
    (PR : Matrix R R ℂ) (hP : ∀ r a b, ∑ r', PR r r' * w ((r', a), b) = w ((r, a), b))
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (Enc : Superop A (Fin l × Fin q))
    (hE : ∀ r b r' b', Enc (ou (fun a => u (r, (a, b))) (fun a => u (r', (a, b')))) =
      ou (fun i : Fin l × Fin q => ∑ c, U (f (i.2, i.1)) c * w ((r, c), b)) (fun i => ∑ c, U (f (i.2, i.1)) c * w ((r', c), b'))) :
    ∃ Dec : Superop (Fin q × B) (Fin l × (A × B)), IsChannel Dec ∧
      traceNorm (motherOutput Enc Dec (ou u u) - motherTarget l (ou u u)) ≤ 2 * √(√(hs PR * l * dev f (mrg w) U)) := by
  let g : R × ((A × B) × Fin q) → ℂ := fun p => if p.2.2 = ⟨0, hq⟩ then u (p.1, p.2.1) else 0
  obtain ⟨V, hV, hb⟩ := core f hq hl w hw g (by
      intro r r'
      rw [← hg]
      simp only [mrg, g, Fintype.sum_prod_type (α₂ := Fin q), dotProduct, wR, of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp) PR hP U hU (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card A * l := Nat.mul_pos Fintype.card_pos hl
      calc q * Fintype.card B ≤ q * Fintype.card B * (Fintype.card A * l) := Nat.le_mul_of_pos_right _ h1
        _ = _ := by ring)
  let Dec : Superop (Fin q × B) (Fin l × (A × B)) :=
    fun M i j => ∑ z, (V * M * Vᴴ) ((i.2, z), i.1) ((j.2, z), j.1)
  have hD : IsChannel Dec := by
    let e : ((A × B) × Fin q) × Fin l ≃ (Fin l × (A × B)) × Fin q :=
      { toFun := fun x => ((x.2, x.1.1), x.1.2)
        invFun := fun y => ((y.1.2, y.2), y.1.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ch_comp ch_trR (ch_comp (ch_reindex e) (ch_conj hV))
  refine ⟨Dec, hD, ?_⟩
  set Ψ := (fun p : (R × Fin l) × (((A × B) × Fin q) × Fin l) =>
            ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * w ((p.1.1, a), b)) with hΨ
  set Φ := (fun p : (R × Fin l) × (((A × B) × Fin q) × Fin l) => g (p.1.1, p.2.1) * if p.1.2 = p.2.2 then ((√l)⁻¹ : ℂ) else 0) with hΦ
  have e1 : motherOutput Enc Dec (ou u u) = Tpad l q (ou Ψ Ψ) := by
    ext ⟨r, s, s2, x⟩ ⟨r', s', s2', x'⟩
    show Dec (fun k k' : Fin q × B => Enc (ou (fun a => u (r, (a, k.2))) (fun a => u (r', (a, k'.2)))) (s, k.1) (s', k'.1)) (s2, x) (s2', x') = _
    simp only [hE]
    have : (fun k k' : Fin q × B => ou (fun i : Fin l × Fin q => ∑ c, U (f (i.2, i.1)) c * w ((r, c), k.2))
        (fun i => ∑ c, U (f (i.2, i.1)) c * w ((r', c), k'.2)) (s, k.1) (s', k'.1)) =
        ou (fun k : Fin q × B => ∑ c, U (f (k.1, s)) c * w ((r, c), k.2)) (fun k : Fin q × B => ∑ c, U (f (k.1, s')) c * w ((r', c), k.2)) := rfl
    rw [this]
    simp only [Dec, ou_conj2]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h2 : ∀ r s y, (V *ᵥ fun k : Fin q × B => ∑ c, U (f (k.1, s)) c * w ((r, c), k.2)) y = Ψ ((r, s), y) := by
      intro r s y; simp only [hΨ, mulVec, dotProduct, Fintype.sum_prod_type]
    exact congrArg₂ (fun x y => x * conj y) (h2 r s ((x, z), s2)) (h2 r' s' ((x', z), s2'))
  have e2 : motherTarget l (ou u u) = Tpad l q (ou Φ Φ) := by
    ext ⟨r, s, s2, x⟩ ⟨r', s', s2', x'⟩
    simp only [motherTarget, Tpad, epr_ou, ou, hΦ, g]
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · simp only [if_true, map_mul]; ring
    · intro z _ hz; simp [hz]
    · simp
  rw [e1, e2]
  exact (tn_ch_sub (Tpad_ch l q) _ _).trans hb

lemma src_eq (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) :
    sourceCopies n (pureDensity phi) = ou (bv n phi) (bv n phi) := by
  ext i j
  simp only [sourceCopies, pureDensity, of_apply, ou, bv, blockVector, Finset.prod_mul_distrib, map_prod]
end mother
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section ent
open Polynomial
open Matrix hiding swap
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma tsum_Xpow0 (φ : ℝ → ℝ) (h0 : φ 0 = 0) (n : ℕ) (q : ℂ[X]) (hq : q ≠ 0) :
    ddTsum φ (Polynomial.X ^ n * q) = ddTsum φ q := by
  unfold ddTsum
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq), Polynomial.roots_X_pow]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, h0]

lemma vn_flip (W : Matrix X Y ℂ) : vnEntropy (W * Wᴴ) = vnEntropy (Wᴴ * W) := by
  unfold vnEntropy
  rw [dd_trace_cfc_re _ (isHermitian_mul_conjTranspose_self W), dd_trace_cfc_re _ (isHermitian_conjTranspose_mul_self W)]
  have h := Matrix.charpoly_mul_comm' W Wᴴ
  have := congrArg (ddTsum (fun x : ℝ => x * Real.logb 2 x)) h
  rw [tsum_Xpow0 _ (by simp) _ _ (Matrix.charpoly_monic _).ne_zero, tsum_Xpow0 _ (by simp) _ _ (Matrix.charpoly_monic _).ne_zero] at this
  rw [this]

lemma vn_transpose {M : Matrix X X ℂ} (h : M.IsHermitian) : vnEntropy Mᵀ = vnEntropy M := by
  unfold vnEntropy
  rw [dd_trace_cfc_re _ h, dd_trace_cfc_re _ h.transpose, Matrix.charpoly_transpose]

lemma spec_exists {M : Matrix X X ℂ} (h : M.PosSemidef) (h1 : M.trace = 1) : ∃ D : Spectrum X, D.density = M := by
  refine ⟨⟨h.isHermitian.eigenvalues, h.eigenvalues_nonneg, ?_, h.isHermitian.eigenvectorUnitary⟩, ?_⟩
  · have := h.isHermitian.trace_eq_sum_eigenvalues
    rw [h1] at this
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one, this]; push_cast; rfl
  · conv_rhs => rw [h.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
end ent

section info
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma vn_RA (v : R × (A × B) → ℂ) : vnEntropy (marginalRA (ou v v)) = vnEntropy (traceLeft (marginalRB (ou v v))) := by
  let W : Matrix (R × A) B ℂ := Matrix.of fun p b => v (p.1, (p.2, b))
  have h1 : marginalRA (ou v v) = W * Wᴴ := by
    ext p q; simp [marginalRA, idTensorSuperop, traceRight, ou, W, Matrix.mul_apply]
  have h2 : traceLeft (marginalRB (ou v v)) = (Wᴴ * W)ᵀ := by
    rw [mB]; ext p q
    simp only [wB, W, Matrix.mul_apply, conjTranspose_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, vn_transpose (isHermitian_conjTranspose_mul_self W), vn_flip]

lemma vn_RB (v : R × (A × B) → ℂ) : vnEntropy (marginalRB (ou v v)) = vnEntropy (traceLeft (marginalRA (ou v v))) := by
  let W : Matrix (R × B) A ℂ := Matrix.of fun p a => v (p.1, (a, p.2))
  have h1 : marginalRB (ou v v) = W * Wᴴ := by
    ext p q; simp [marginalRB, idTensorSuperop, traceLeft, ou, W, Matrix.mul_apply]
  have h2 : traceLeft (marginalRA (ou v v)) = (Wᴴ * W)ᵀ := by
    rw [mA]; ext p q
    simp only [wA, W, Matrix.mul_apply, conjTranspose_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, vn_transpose (isHermitian_conjTranspose_mul_self W), vn_flip]

lemma vn_AB (v : R × (A × B) → ℂ) : vnEntropy (traceLeft (ou v v)) = vnEntropy (traceRight (ou v v)) := by
  have h2 : traceLeft (ou v v) = ((wR v)ᴴ * wR v)ᵀ := by
    ext p q
    simp only [wR, traceLeft, ou, Matrix.mul_apply, conjTranspose_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2, vn_transpose (isHermitian_conjTranspose_mul_self _), ← vn_flip, mR]

lemma mi_RA (v : R × (A × B) → ℂ) : mutualInformation (marginalRA (ou v v)) =
    vnEntropy (traceRight (ou v v)) + vnEntropy (traceLeft (marginalRA (ou v v))) - vnEntropy (traceLeft (marginalRB (ou v v))) := by
  unfold mutualInformation
  rw [vn_RA]; congr 2
  congr 1
  ext r r'; simp [marginalRA, idTensorSuperop, traceRight, ou, Fintype.sum_prod_type]

lemma mi_RB (v : R × (A × B) → ℂ) : mutualInformation (marginalRB (ou v v)) =
    vnEntropy (traceRight (ou v v)) + vnEntropy (traceLeft (marginalRB (ou v v))) - vnEntropy (traceLeft (marginalRA (ou v v))) := by
  unfold mutualInformation
  rw [vn_RB]; congr 2
  congr 1
  ext r r'; simp only [marginalRB, idTensorSuperop, traceRight, traceLeft, ou, Fintype.sum_prod_type, of_apply]
  exact Finset.sum_comm

lemma tl_A (v : R × (A × B) → ℂ) : traceRight (traceLeft (ou v v)) = traceLeft (marginalRA (ou v v)) := by
  ext a a'; simp only [marginalRA, idTensorSuperop, traceRight, traceLeft, ou, of_apply]; exact Finset.sum_comm
lemma tl_B (v : R × (A × B) → ℂ) : traceLeft (traceLeft (ou v v)) = traceLeft (marginalRB (ou v v)) := by
  ext a a'; simp only [marginalRB, idTensorSuperop, traceLeft, ou, of_apply]; exact Finset.sum_comm

lemma mi_AB (v : R × (A × B) → ℂ) : mutualInformation (traceLeft (ou v v)) =
    vnEntropy (traceLeft (marginalRA (ou v v))) + vnEntropy (traceLeft (marginalRB (ou v v))) - vnEntropy (traceRight (ou v v)) := by
  unfold mutualInformation; rw [vn_AB, tl_A, tl_B]

lemma qm_AB (v : R × (A × B) → ℂ) : quasiMutual (traceLeft (ou v v)) =
    vnEntropy (traceLeft (marginalRA (ou v v))) + vnEntropy (traceLeft (marginalRB (ou v v))) + vnEntropy (traceRight (ou v v)) := by
  unfold quasiMutual; rw [vn_AB, tl_A, tl_B]

lemma psd_self {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℂ) : (W * Wᴴ).PosSemidef := posSemidef_self_mul_conjTranspose W

lemma tr_self {X Y : Type*} [Fintype X] [Fintype Y] (W : Matrix X Y ℂ) (h : hs W = 1) : (W * Wᴴ).trace = 1 := by
  rw [trace_mul_comm, hs_eq, h]; simp

/-- the three marginal spectra of a pure state -/
lemma spectra {phi : EuclideanSpace ℂ (R × (A × B))} (hphi : IsState phi) :
    ∃ (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R),
      DA.density = traceLeft (marginalRA (pureDensity phi)) ∧ DB.density = traceLeft (marginalRB (pureDensity phi)) ∧
      DR.density = traceRight (pureDensity phi) := by
  have h := nsq_state hphi
  rw [pd_eq, mA, mB, mR]
  obtain ⟨DA, hA⟩ := spec_exists (psd_self (wA fun i => phi i)) (tr_self _ (by rw [hs_wA, h]))
  obtain ⟨DB, hB⟩ := spec_exists (psd_self (wB fun i => phi i)) (tr_self _ (by rw [hs_wB, h]))
  obtain ⟨DR, hR⟩ := spec_exists (psd_self (wR fun i => phi i)) (tr_self _ (by rw [hs_wR, h]))
  exact ⟨DA, DB, DR, hA, hB, hR⟩

lemma one_le_supp {X Y : Type*} [Fintype X] [Fintype Y] (S : Matrix X Y ℂ) (K : Matrix Y Y ℂ) (h : S * K = S) (h1 : hs S = 1) :
    1 ≤ hs K * hs (S * Sᴴ) := by
  have e : (K * (Sᴴ * S)).trace = 1 := by
    rw [trace_mul_comm, Matrix.mul_assoc, h, hs_eq, h1]; simp
  have := tr_cs K (Sᴴ * S)
  rw [e, ← hs_swap] at this; simpa using this

lemma hs_kron {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X X ℂ) (L : Matrix Y Y ℂ) :
    hs (Matrix.kronecker K L) = hs K * hs L := by
  simp only [hs, kronecker, kroneckerMap_apply, Fintype.sum_prod_type, norm_mul, mul_pow, Finset.sum_mul_sum]

lemma hs_tr {X Y : Type*} [Fintype X] [Fintype Y] (K : Matrix X Y ℂ) : hs Kᵀ = hs K := by
  simp only [hs, transpose_apply]; exact Finset.sum_comm

omit [DecidableEq R] [DecidableEq A] [DecidableEq B] in
lemma supp3 (u : R × (A × B) → ℂ) (h : nsq u = 1) (PR : Matrix R R ℂ) (PA : Matrix A A ℂ) (PB : Matrix B B ℂ)
    (hA : PA * wA u = wA u) (hB : PB * wB u = wB u) (hR : PR * wR u = wR u) :
    1 ≤ hs PA * hs PB * hs (wR u * (wR u)ᴴ) ∧ 1 ≤ hs PR * hs PB * hs (wA u * (wA u)ᴴ) ∧
    1 ≤ hs PR * hs PA * hs (wB u * (wB u)ᴴ) := by
  have a1 : ∀ r a b, ∑ x, PA a x * u (r, (x, b)) = u (r, (a, b)) := fun r a b => by
    have := congrFun (congrFun hA a) (r, b); simpa [Matrix.mul_apply, wA] using this
  have b1 : ∀ r a b, ∑ x, PB b x * u (r, (a, x)) = u (r, (a, b)) := fun r a b => by
    have := congrFun (congrFun hB b) (r, a); simpa [Matrix.mul_apply, wB] using this
  have r1 : ∀ r a b, ∑ x, PR r x * u (x, (a, b)) = u (r, (a, b)) := fun r a b => by
    have := congrFun (congrFun hR r) (a, b); simpa [Matrix.mul_apply, wR] using this
  refine ⟨?_, ?_, ?_⟩
  · rw [← hs_kron, ← hs_tr]
    refine one_le_supp _ _ ?_ (by rw [hs_wR, h])
    ext r ⟨a, b⟩
    simp only [Matrix.mul_apply, wR, of_apply, transpose_apply, kronecker, kroneckerMap_apply, Fintype.sum_prod_type]
    calc _ = ∑ x, PA a x * ∑ y, PB b y * u (r, (x, y)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [b1, a1]
  · rw [← hs_kron, ← hs_tr]
    refine one_le_supp _ _ ?_ (by rw [hs_wA, h])
    ext a ⟨r, b⟩
    simp only [Matrix.mul_apply, wA, of_apply, transpose_apply, kronecker, kroneckerMap_apply, Fintype.sum_prod_type]
    calc _ = ∑ x, PR r x * ∑ y, PB b y * u (x, (a, y)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [b1, r1]
  · rw [← hs_kron, ← hs_tr]
    refine one_le_supp _ _ ?_ (by rw [hs_wB, h])
    ext b ⟨r, a⟩
    simp only [Matrix.mul_apply, wB, of_apply, transpose_apply, kronecker, kroneckerMap_apply, Fintype.sum_prod_type]
    calc _ = ∑ x, PR r x * ∑ y, PA a y * u (x, (y, b)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [a1, r1]

lemma hs_tpj {X : Type*} [Fintype X] [DecidableEq X] (D : Spectrum X) (n : ℕ) (τ : ℝ) : hs (tpj D n τ) = tsz D n τ := by
  obtain ⟨s, p, -⟩ := ind_proj D n τ
  have h := hs_eq (tpj D n τ)
  have : (tpj D n τ)ᴴ * tpj D n τ = sfn D n (ind D n τ) := by unfold tpj; rw [s, p]
  rw [this, sfn_tr] at h
  unfold tsz; exact_mod_cast h.symm

variable [Nonempty R] [Nonempty A] [Nonempty B]

/-- triangle inequalities for the marginal entropies -/
lemma ent_tri {phi : EuclideanSpace ℂ (R × (A × B))} (hphi : IsState phi)
    {DA : Spectrum A} {DB : Spectrum B} {DR : Spectrum R}
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) :
    vnEntropy DR.density ≤ vnEntropy DA.density + vnEntropy DB.density ∧
    vnEntropy DA.density ≤ vnEntropy DR.density + vnEntropy DB.density ∧
    vnEntropy DB.density ≤ vnEntropy DR.density + vnEntropy DA.density := by
  have key : ∀ e > (0:ℝ), vnEntropy DR.density ≤ vnEntropy DA.density + vnEntropy DB.density + e ∧
    vnEntropy DA.density ≤ vnEntropy DR.density + vnEntropy DB.density + e ∧
    vnEntropy DB.density ≤ vnEntropy DR.density + vnEntropy DA.density + e := by
    intro e he
    obtain ⟨τ, -, -, N, -, H⟩ := jt phi hphi DA DB DR hDA hDB hDR 1 one_pos (e/3) (by positivity)
    obtain ⟨hn, -, -, -, -, wA', wB', wR', Hu⟩ := H N le_rfl
    obtain ⟨u1, -, pA, pB, pR, sA, sB, sR⟩ := Hu _ rfl
    obtain ⟨t1, t2, t3⟩ := supp3 _ u1 _ _ _ sA sB sR
    rw [hs_tpj, hs_tpj] at t1 t2 t3
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    have core : ∀ {a b c α β γ : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 1 ≤ a * b * c → a ≤ (2:ℝ) ^ ((N:ℝ) * (α + e/3)) → b ≤ (2:ℝ) ^ ((N:ℝ) * (β + e/3)) →
        c ≤ (2:ℝ) ^ (-(N:ℝ) * (γ - e/3)) → γ ≤ α + β + e := by
      intro a b c α β γ ha hb hc h1 h2 h3 h4
      have h5 : a * b * c ≤ (2:ℝ) ^ ((N:ℝ) * (α + e/3)) * (2:ℝ) ^ ((N:ℝ) * (β + e/3)) * (2:ℝ) ^ (-(N:ℝ) * (γ - e/3)) := by gcongr
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)] at h5
      have h6 := h1.trans h5
      have h7 : 0 ≤ (N:ℝ) * (α + e/3) + N * (β + e/3) + -(N:ℝ) * (γ - e/3) := by
        by_contra hc'; push Not at hc'
        have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) hc'
        linarith
      have : 0 ≤ (N:ℝ) * (α + β + e - γ) := by linarith
      have := nonneg_of_mul_nonneg_right this hn'
      linarith
    have zA : 0 ≤ tsz DA N τ := by rw [← hs_tpj]; exact hs_nonneg _
    have zB : 0 ≤ tsz DB N τ := by rw [← hs_tpj]; exact hs_nonneg _
    have zR : 0 ≤ tsz DR N τ := by rw [← hs_tpj]; exact hs_nonneg _
    exact ⟨core zA zB (hs_nonneg _) t1 wA'.2 wB'.2 pR, core zR zB (hs_nonneg _) t2 wR'.2 wB'.2 pA,
      core zR zA (hs_nonneg _) t3 wR'.2 wA'.2 pB⟩
  exact ⟨le_of_forall_pos_le_add fun e he => (key e he).1, le_of_forall_pos_le_add fun e he => (key e he).2.1,
    le_of_forall_pos_le_add fun e he => (key e he).2.2⟩

end info

section num
lemma ceil_two {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x); linarith

lemma pow_small {c η : ℝ} (hc : 0 < c) (hη : 0 < η) : ∃ N : ℕ, ∀ n ≥ N, (2:ℝ) ^ (-(n:ℝ) * c) ≤ η := by
  have h1 : (2:ℝ) ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη h1
  refine ⟨N, fun n hn => ?_⟩
  have : (2:ℝ) ^ (-(n:ℝ) * c) = ((2:ℝ) ^ (-c)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [this]
  exact (pow_le_pow_of_le_one (by positivity) h1.le hn).trans hN.le
end num
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section enc
open Matrix hiding swap
variable {R A B K : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype K]

/-- amplitude after compressing Alice's register -/
def cw (J : Matrix K A ℂ) (u : R × (A × B) → ℂ) : (R × K) × B → ℂ :=
  fun p => ∑ a, J p.1.2 a * u (p.1.1, (a, p.2))

lemma J_ip {J : Matrix K A ℂ} {P : Matrix A A ℂ} (hJ : Jᴴ * J = P) {u : R × (A × B) → ℂ} (h : P * wA u = wA u)
    (r r' : R) (b b' : B) : ∑ k, cw J u ((r, k), b) * conj (cw J u ((r', k), b')) = ∑ a, u (r, (a, b)) * conj (u (r', (a, b'))) := by
  have h1 : ∀ r a b, ∑ x, P a x * u (r, (x, b)) = u (r, (a, b)) := fun r a b => by
    have := congrFun (congrFun h a) (r, b); simpa [Matrix.mul_apply, wA] using this
  have h2 : star (J *ᵥ fun a => u (r', (a, b'))) ⬝ᵥ (J *ᵥ fun a => u (r, (a, b))) = star (fun a => u (r', (a, b'))) ⬝ᵥ (fun a => u (r, (a, b))) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hJ]
    congr 1; ext a; exact h1 r a b
  simp only [dotProduct, Pi.star_apply, RCLike.star_def] at h2
  simp only [mul_comm (conj _)] at h2
  exact h2

lemma cw_mrg {J : Matrix K A ℂ} {P : Matrix A A ℂ} (hJ : Jᴴ * J = P) {u : R × (A × B) → ℂ} (h : P * wA u = wA u) :
    nsq (cw J u) = nsq u ∧ (∀ r r', wR u r ⬝ᵥ star (wR u r') = traceRight (mrg (cw J u)) r r') ∧
    hs (mrg (cw J u)) = hs (wB u * (wB u)ᴴ) := by
  have hR : ∀ r r', wR u r ⬝ᵥ star (wR u r') = traceRight (mrg (cw J u)) r r' := by
    intro r r'
    simp only [traceRight, mrg, of_apply, dotProduct, wR, Pi.star_apply, RCLike.star_def, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (J_ip hJ h r r' b b).symm
  refine ⟨?_, hR, ?_⟩
  · have e1 : (nsq (cw J u) : ℂ) = nsq u := by
      rw [← mrg_tr]
      have : (mrg (cw J u)).trace = ∑ r, traceRight (mrg (cw J u)) r r := by
        simp only [trace, diag_apply, traceRight, of_apply, Fintype.sum_prod_type]
      rw [this]; simp only [← hR]
      rw [← nsq_dot]
      simp only [dotProduct, wR, of_apply, Fintype.sum_prod_type, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact_mod_cast e1
  · rw [hs_flip]
    congr 1
    ext b b'
    simp only [mrg, Matrix.mul_apply, conjTranspose_apply, wB, of_apply, Fintype.sum_prod_type, RCLike.star_def]
    exact Finset.sum_congr rfl fun r _ => J_ip hJ h r r b b'

/-- encoder: compress, rotate, split -/
def mkEnc [DecidableEq A] {d l q : ℕ} (e : Fin l × Fin q ≃ Fin d) (J : Matrix (Fin d) A ℂ) (fb : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Superop A (Fin l × Fin q) :=
  fun M i j => conjSuperop U (compS J fb M) (e i) (e j)

lemma mkEnc_ch [DecidableEq A] {d l q : ℕ} (e : Fin l × Fin q ≃ Fin d) {J : Matrix (Fin d) A ℂ} (hJ : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J)
    {fb : Fin d → ℂ} (hf : nsq fb = 1) {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) :
    IsChannel (mkEnc e J fb U) :=
  ch_comp (Ψ := fun ρ i j => ρ (e i) (e j)) (ch_reindex e.symm) (ch_comp (ch_conj hU) (compS_ch hJ hf))

lemma mkEnc_ou [DecidableEq A] {d l q : ℕ} (e : Fin l × Fin q ≃ Fin d) {J : Matrix (Fin d) A ℂ} {P : Matrix A A ℂ} (hJ : Jᴴ * J = P)
    (fb : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ) {u : R × (A × B) → ℂ} (h : P * wA u = wA u) (r b r' b') :
    mkEnc e J fb U (ou (fun a => u (r, (a, b))) (fun a => u (r', (a, b')))) =
      ou (fun i : Fin l × Fin q => ∑ c, U (e i) c * cw J u ((r, c), b)) (fun i => ∑ c, U (e i) c * cw J u ((r', c), b')) := by
  have h1 : P *ᵥ (fun a => u (r, (a, b))) = fun a => u (r, (a, b)) := by
    ext a
    have := congrFun (congrFun h a) (r, b); simpa [Matrix.mul_apply, wA, mulVec, dotProduct] using this
  unfold mkEnc
  rw [compS_ou hJ fb _ _ h1, conjSuperop, ou_conj2]
  rfl

end enc

section main
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]
  [Nonempty R] [Nonempty A] [Nonempty B]

lemma fb0 {d : ℕ} (hd : 0 < d) : nsq (fun k : Fin d => if k = ⟨0, hd⟩ then (1:ℂ) else 0) = 1 := by
  simp [nsq, apply_ite]

/-- one block mother code from a decoupling unitary, on the true n-copy state -/
lemma mother_step {l q d : ℕ} (hl : 0 < l) (hq : 0 < q) (f : Fin q × Fin l ≃ Fin d)
    (v u : R × (A × B) → ℂ) (hu : nsq u = 1) (PR : Matrix R R ℂ) (hPR : PR * wR u = wR u)
    (J : Matrix (Fin d) A ℂ) (hJ : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J) (hJu : (Jᴴ * J) * wA u = wA u)
    (fb : Fin d → ℂ) (hf : nsq fb = 1) (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    ∃ Dec : Superop (Fin q × B) (Fin l × (A × B)), IsChannel Dec ∧
      traceNorm (motherOutput (mkEnc ((Equiv.prodComm _ _).trans f) J fb U) Dec (ou v v) - motherTarget l (ou v v)) ≤
        2 * traceNorm (ou u u - ou v v) + 2 * √(√(hs PR * l * dev f (mrg (cw J u)) U)) := by
  obtain ⟨w1, w2, w3⟩ := cw_mrg rfl hJu
  have hEc := mkEnc_ch ((Equiv.prodComm (Fin l) (Fin q)).trans f) hJ hf hU
  obtain ⟨Dec, hD, hb⟩ := mother_block hl hq f u (cw J u) (w1.trans hu) w2 PR (by
      intro r a b
      have : ∀ r x, ∑ r', PR r r' * u (r', (x, b)) = u (r, (x, b)) := fun r x => by
        have := congrFun (congrFun hPR r) (x, b); simpa [Matrix.mul_apply, wR] using this
      simp only [cw, ← this r, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) U hU
    (mkEnc ((Equiv.prodComm _ _).trans f) J fb U) (fun r b r' b' => mkEnc_ou _ rfl fb U hJu r b r' b')
  refine ⟨Dec, hD, ?_⟩
  have t1 := tn_ch_sub (out_ch (R := R) hEc hD) (ou v v) (ou u u)
  have t2 := tn_ch_sub (target_ch (R := R) (A := A) (B := B) hl) (ou u u) (ou v v)
  have s1 := tn_tri (motherOutput (mkEnc ((Equiv.prodComm _ _).trans f) J fb U) Dec (ou v v))
    (motherOutput (mkEnc ((Equiv.prodComm _ _).trans f) J fb U) Dec (ou u u)) (motherTarget l (ou v v))
  have s2 := tn_tri (motherOutput (mkEnc ((Equiv.prodComm _ _).trans f) J fb U) Dec (ou u u))
    (motherTarget l (ou u u)) (motherTarget l (ou v v))
  rw [tn_sub_comm (ou v v)] at t1
  linarith

/-- dimension choices for the mother protocol -/
lemma mother_dims {HA HB HR δ η : ℝ} {n : ℕ} (hδ : 0 < δ) (t1 : HR ≤ HA + HB) (t3 : HB ≤ HR + HA)
    (h1 : 1 ≤ n * (δ / 2)) (h2 : (2:ℝ) ^ (-(n:ℝ) * (δ / 4)) ≤ η) :
    ∃ l q : ℕ, 0 < l ∧ 0 < q ∧ Real.logb 2 q ≤ n * ((HR + HA - HB) / 2 + δ) ∧ n * ((HA + HB - HR) / 2 - δ) ≤ Real.logb 2 l ∧
      (2:ℝ) ^ ((n:ℝ) * (HA + δ / 8)) ≤ (l * q : ℕ) ∧
      (2:ℝ) ^ ((n:ℝ) * (HR + δ / 8)) * l * ((2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) / q) ≤ 2 * η := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set x := (2:ℝ) ^ ((n:ℝ) * ((HR + HA - HB) / 2 + δ / 2)) with hx
  set y := (2:ℝ) ^ ((n:ℝ) * ((HA + HB - HR) / 2)) with hy
  have hx1 : 1 ≤ x := Real.one_le_rpow (by norm_num) (mul_nonneg hn (by linarith))
  have hy1 : 1 ≤ y := Real.one_le_rpow (by norm_num) (mul_nonneg hn (by linarith))
  have hxc := Nat.le_ceil x
  have hyc := Nat.le_ceil y
  have hx2 := ceil_two hx1
  have hy2 := ceil_two hy1
  have hx0 : (0:ℝ) < ⌈x⌉₊ := by linarith
  have hy0 : (0:ℝ) < ⌈y⌉₊ := by linarith
  refine ⟨⌈y⌉₊, ⌈x⌉₊, by exact_mod_cast hy0, by exact_mod_cast hx0, ?_, ?_, ?_, ?_⟩
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]
    refine hx2.trans ?_
    have : 2 * x = (2:ℝ) ^ (1 + (n:ℝ) * ((HR + HA - HB) / 2 + δ / 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hy0]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hyc
    nlinarith
  · push_cast
    refine le_trans ?_ (mul_le_mul hyc hxc (by positivity) hy0.le)
    rw [hx, hy, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  · calc _ ≤ (2:ℝ) ^ ((n:ℝ) * (HR + δ / 8)) * (2 * y) * ((2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) / x) := by gcongr
      _ = 2 * ((2:ℝ) ^ ((n:ℝ) * (HR + δ / 8)) * y * (2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) * x⁻¹) := by ring
      _ = 2 * (2:ℝ) ^ (-(n:ℝ) * (δ / 4)) := by
          rw [hx, hy, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 2; ring
      _ ≤ _ := by gcongr

end main
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section dec2
open Matrix hiding swap
variable {R R' : Type*} [Fintype R] [Fintype R'] {a1 a2 d : ℕ}

/-- one unitary good for two operators -/
lemma dec_two (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian)
    {M' : Matrix (R' × Fin d) (R' × Fin d) ℂ} (hM' : M'.IsHermitian) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : hs M / a1 ≤ c) (h' : hs M' / a1 ≤ c') :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 ∧ dev f M U ≤ 2 * c ∧ dev f M' U ≤ 2 * c' := by
  obtain ⟨i1, b1⟩ := dec_haar f h1 h2 hM
  obtain ⟨i2, b2⟩ := dec_haar f h1 h2 hM'
  obtain ⟨U, hU⟩ := exists_le_integral ((i1.div_const c).add (i2.div_const c'))
  have e : ∫ a, ((fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M U / c) + fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M' U / c') a ∂(Schur.unitaryHaar d) ≤ 2 := by
    rw [integral_add' (i1.div_const c) (i2.div_const c'), integral_div, integral_div]
    have x1 := (div_le_one hc).2 (b1.trans h)
    have x2 := (div_le_one hc').2 (b2.trans h')
    linarith
  have h3 : dev f M U / c + dev f M' U / c' ≤ 2 := hU.trans e
  have p1 : 0 ≤ dev f M U / c := div_nonneg (hs_nonneg _) hc.le
  have p2 : 0 ≤ dev f M' U / c' := div_nonneg (hs_nonneg _) hc'.le
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.1 U.2, ?_, ?_⟩
  · have : dev f M U / c ≤ 2 := by linarith
    rwa [div_le_iff₀ hc] at this
  · have : dev f M' U / c' ≤ 2 := by linarith
    rwa [div_le_iff₀ hc'] at this

lemma hs_add_le {X Y : Type*} [Fintype X] [Fintype Y] (A B : Matrix X Y ℂ) : hs (A + B) ≤ 2 * hs A + 2 * hs B := by
  simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  have h1 := norm_add_le (A i j) (B i j)
  have h2 := norm_nonneg (A i j + B i j)
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

lemma hs_pi {X : Type*} [Fintype X] (N : Matrix X X ℂ) {a : ℕ} (ha : 0 < a) :
    hs (fun p q : X × Fin a => if p.2 = q.2 then N p.1 q.1 / a else 0) = hs N / a := by
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have h1 : ∀ (x y : X) (s t : Fin a), ‖(if s = t then N x y / a else 0 : ℂ)‖ ^ 2 = if s = t then ‖N x y‖ ^ 2 / a ^ 2 else 0 := by
    intro x y s t; split_ifs <;> simp [div_pow]
  simp only [hs, Fintype.sum_prod_type, h1, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc _ = (a:ℝ) * ((∑ y, ‖N x y‖ ^ 2) / a ^ 2) := congrArg (fun t => (a:ℝ) * t) (Finset.sum_div Finset.univ (fun y => ‖N x y‖ ^ 2) ((a:ℝ) ^ 2)).symm
    _ = _ := by field_simp

lemma hs_reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (N : Matrix Y Y ℂ) : hs (fun i j => N (e i) (e j) : Matrix X X ℂ) = hs N := by
  unfold hs
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => ‖N (e i) j‖ ^ 2)

lemma sig_sub (f : Fin a1 × Fin a2 ≃ Fin d) (M N : Matrix (R × Fin d) (R × Fin d) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) :
    sig f (M - N) U = sig f M U - sig f N U := by
  ext i j; simp only [sig, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma sig_herm (f : Fin a1 × Fin a2 ≃ Fin d) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian) (U : Matrix (Fin d) (Fin d) ℂ) :
    (sig f M U).IsHermitian := by
  ext i j
  simp only [sig, conjTranspose_apply, star_sum, star_mul', RCLike.star_def, Complex.conj_conj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := hM.apply (i.1, a) (j.1, b)
  rw [← this, RCLike.star_def]; ring

lemma rpi_herm {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian) : (rpi a2 M).IsHermitian := by
  ext i j
  simp only [rpi, conjTranspose_apply, traceRight, of_apply]
  by_cases h : i.2 = j.2
  · rw [if_pos h, if_pos h.symm, star_div₀, star_sum]
    simp only [hM.apply]; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- reduced operators of a mixture of rank-one operators -/
lemma sig_mix {β : Type*} [Fintype β] (f : Fin a1 × Fin a2 ≃ Fin d) (v : R × Fin d → β → ℂ) (U : Matrix (Fin d) (Fin d) ℂ) (i j) :
    sig f (fun p q => ∑ b, v p b * conj (v q b)) U i j =
      ∑ k, ∑ b, (∑ a, U (f (k, i.2)) a * v (i.1, a) b) * conj (∑ a, U (f (k, j.2)) a * v (j.1, a) b) := by
  unfold sig
  refine Finset.sum_congr rfl fun k _ => ?_
  calc _ = ∑ a, ∑ a', ∑ b, U (f (k, i.2)) a * (v (i.1, a) b * conj (v (j.1, a') b)) * conj (U (f (k, j.2)) a') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a, ∑ b, ∑ a', U (f (k, i.2)) a * (v (i.1, a) b * conj (v (j.1, a') b)) * conj (U (f (k, j.2)) a') :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ a', U (f (k, i.2)) a * (v (i.1, a) b * conj (v (j.1, a') b)) * conj (U (f (k, j.2)) a') := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [map_mul]; ring
end dec2

section two
open Matrix hiding swap
variable {R : Type*} [Fintype R] {pA sA pB sB dA dB : ℕ}

/-- reorder: Alice's kept register joins the reference -/
def reo {K L : Type*} (X : Matrix ((R × L) × K) ((R × L) × K) ℂ) : Matrix ((R × K) × L) ((R × K) × L) ℂ :=
  fun p q => X ((p.1.1, p.2), p.1.2) ((q.1.1, q.2), q.1.2)

lemma hs_reo {K L : Type*} [Fintype K] [Fintype L] (X : Matrix ((R × L) × K) ((R × L) × K) ℂ) : hs (reo X) = hs X := by
  let e : (R × K) × L ≃ (R × L) × K :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact hs_reindex e X

/-- product target with both kept registers maximally mixed -/
def tgt (sA sB : ℕ) (N : Matrix R R ℂ) : Matrix ((R × Fin sA) × Fin sB) ((R × Fin sA) × Fin sB) ℂ :=
  fun p q => if p.2 = q.2 then (if p.1.2 = q.1.2 then N p.1.1 q.1.1 / sA else 0) / sB else 0

lemma two_dev (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (hsA : 0 < sA) (hsB : 0 < sB)
    (M : Matrix ((R × Fin dB) × Fin dA) ((R × Fin dB) × Fin dA) ℂ) (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) :
    hs (sig eB (reo (sig eA M UA)) UB - tgt sA sB (traceRight (traceRight M))) ≤
      4 * dev eB (reo (sig eA M UA - rpi sA M)) UB + 4 * (dev eA (traceRight (reo M)) UA / sB) + 2 * (dev eB (traceRight M) UB / sA) := by
  set K := sig eA M UA - rpi sA M with hK
  have hK1 : reo (sig eA M UA) = reo K + reo (rpi sA M) := by
    ext p q; simp [reo, hK]
  let Z : Matrix ((R × Fin sA) × Fin sB) ((R × Fin sA) × Fin sB) ℂ := fun p q =>
    if p.1.2 = q.1.2 then (sig eB (traceRight M) UB - rpi sB (traceRight M)) (p.1.1, p.2) (q.1.1, q.2) / sA else 0
  have e1 : sig eB (reo (sig eA M UA)) UB - tgt sA sB (traceRight (traceRight M)) =
      ((sig eB (reo K) UB - rpi sB (reo K)) + rpi sB (reo K)) + Z := by
    have h0 : sig eB (reo (sig eA M UA)) UB = sig eB (reo K) UB + sig eB (reo (rpi sA M)) UB := by
      have := sig_sub eB (reo (sig eA M UA)) (reo (rpi sA M)) UB
      have h2 : reo (sig eA M UA) - reo (rpi sA M) = reo K := by rw [hK1]; simp
      rw [h2] at this; rw [this]; simp
    have h1 : sig eB (reo (rpi sA M)) UB - tgt sA sB (traceRight (traceRight M)) = Z := by
      ext ⟨⟨r, s⟩, t⟩ ⟨⟨r', s'⟩, t'⟩
      simp only [Matrix.sub_apply, sig, reo, rpi, tgt, Z]
      by_cases h : s = s'
      · simp only [h, if_true]
        rw [sub_div]; congr 1
        · simp only [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · split_ifs
          · ring
          · simp
      · simp [h]
    rw [h0, ← h1]; abel
  have hZ : hs Z = dev eB (traceRight M) UB / sA := by
    let e : (R × Fin sA) × Fin sB ≃ (R × Fin sB) × Fin sA :=
      { toFun := fun p => ((p.1.1, p.2), p.1.2)
        invFun := fun p => ((p.1.1, p.2), p.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Eq.trans ?_ (hs_pi (sig eB (traceRight M) UB - rpi sB (traceRight M)) hsA)
    exact hs_reindex e (fun p q : (R × Fin sB) × Fin sA => if p.2 = q.2 then (sig eB (traceRight M) UB - rpi sB (traceRight M)) p.1 q.1 / sA else 0)
  have hY : hs (rpi sB (reo K)) = dev eA (traceRight (reo M)) UA / sB := by
    have h1 : traceRight (reo K) = sig eA (traceRight (reo M)) UA - rpi sA (traceRight (reo M)) := by
      ext ⟨r, s⟩ ⟨r', s'⟩
      simp only [traceRight, reo, hK, of_apply, Matrix.sub_apply, sig, rpi, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      · by_cases h : s = s'
        · simp only [h, if_true, ← Finset.sum_div]
          rw [Finset.sum_comm]
        · simp [h]
    unfold dev; rw [← h1]
    exact hs_pi (traceRight (reo K)) hsB
  rw [e1]
  have a1 := hs_add_le ((sig eB (reo K) UB - rpi sB (reo K)) + rpi sB (reo K)) Z
  have a2 := hs_add_le (sig eB (reo K) UB - rpi sB (reo K)) (rpi sB (reo K))
  rw [hY] at a2; rw [hZ] at a1
  have a3 : hs (sig eB (reo K) UB - rpi sB (reo K)) = dev eB (reo K) UB := rfl
  rw [a3] at a2
  linarith

/-- two local unitaries decoupling both kept registers from the reference -/
lemma two_unitaries (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (hpA : 0 < pA) (hsA : 0 < sA) (hpB : 0 < pB) (hsB : 0 < sB)
    {M : Matrix ((R × Fin dB) × Fin dA) ((R × Fin dB) × Fin dA) ℂ} (hM : M.IsHermitian) (hM1 : hs M ≤ 1)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (h1 : hs (traceRight (reo M)) ≤ cA) (h2 : hs (traceRight M) ≤ cB) :
    ∃ (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ), UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧
      hs (sig eB (reo (sig eA M UA)) UB - tgt sA sB (traceRight (traceRight M))) ≤
        16 / (pA * pB) + 8 * cA / (pA * sB) + 4 * cB / (pB * sA) := by
  have qA : (0:ℝ) < pA := by exact_mod_cast hpA
  have qB : (0:ℝ) < pB := by exact_mod_cast hpB
  have rA : (0:ℝ) < sA := by exact_mod_cast hsA
  have rB : (0:ℝ) < sB := by exact_mod_cast hsB
  have hr : ∀ {K L : Type} [Fintype K] [Fintype L] {N : Matrix ((R × L) × K) ((R × L) × K) ℂ}, N.IsHermitian → (reo N).IsHermitian := by
    intro K L _ _ N hN; ext p q; exact congrFun (congrFun hN _) _
  have ht : ∀ {X K : Type _} [Fintype K] {N : Matrix (X × K) (X × K) ℂ}, N.IsHermitian → (traceRight N).IsHermitian := by
    intro X K _ N hN; ext p q
    simp only [traceRight, conjTranspose_apply, of_apply, star_sum]
    exact Finset.sum_congr rfl fun k _ => hN.apply _ _
  have ht' : (traceRight (reo M)).IsHermitian := by
    ext p q
    simp only [traceRight, conjTranspose_apply, of_apply, star_sum]
    exact Finset.sum_congr rfl fun k _ => (hr hM).apply _ _
  obtain ⟨UA, hUA, u1, u2⟩ := dec_two eA hpA hsA hM ht' (c := 1 / pA) (c' := cA / pA) (by positivity) (by positivity) (by gcongr) (by gcongr)
  set K := sig eA M UA - rpi sA M with hK
  have hKh : K.IsHermitian := (sig_herm eA hM UA).sub (rpi_herm hM)
  have hK1 : hs (reo K) = dev eA M UA := by rw [hs_reo]; rfl
  obtain ⟨UB, hUB, v1, v2⟩ := dec_two eB hpB hsB (hr hKh) (ht hM) (c := 2 * (1 / pA) / pB) (c' := cB / pB) (by positivity) (by positivity)
    (by rw [hK1]; gcongr) (by gcongr)
  refine ⟨UA, UB, hUA, hUB, (two_dev eA eB hsA hsB M UA UB).trans ?_⟩
  calc _ ≤ 4 * (2 * (2 * (1 / pA) / pB)) + 4 * (2 * (cA / pA) / sB) + 2 * (2 * (cB / pB) / sA) := by gcongr
    _ = _ := by field_simp; ring
end two
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section enc
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma ch_sum {X Y I : Type*} [Fintype X] [DecidableEq X] [Fintype Y] {Φ : Superop X Y} (h : IsChannel Φ) (s : Finset I) (M : I → Matrix X X ℂ) :
    Φ (∑ i ∈ s, M i) = ∑ i ∈ s, Φ (M i) := by
  obtain ⟨m, E, hE, h⟩ := h
  simp only [h, krausApply, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

variable {p s d : ℕ}

/-- compress, rotate, discard the kept part -/
def encS (e : Fin p × Fin s ≃ Fin d) (J : Matrix (Fin d) A ℂ) (fb : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ) : Superop A (Fin p) :=
  fun M i j => ∑ t, conjSuperop U (compS J fb M) (e (i, t)) (e (j, t))

lemma encS_ch (e : Fin p × Fin s ≃ Fin d) {J : Matrix (Fin d) A ℂ} (hJ : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J)
    {fb : Fin d → ℂ} (hf : nsq fb = 1) {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) : IsChannel (encS e J fb U) :=
  ch_comp ch_trR (ch_comp (ch_reindex e.symm) (ch_comp (ch_conj hU) (compS_ch hJ hf)))

lemma encS_ou (e : Fin p × Fin s ≃ Fin d) {J : Matrix (Fin d) A ℂ} (fb : Fin d → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)
    (x y : A → ℂ) (hx : (Jᴴ * J) *ᵥ x = x) : encS e J fb U (ou x y) =
      ∑ t, ou (fun i => (U *ᵥ (J *ᵥ x)) (e (i, t))) (fun i => (U *ᵥ (J *ᵥ y)) (e (i, t))) := by
  ext i j
  rw [Matrix.sum_apply]
  unfold encS
  rw [compS_ou rfl fb x y hx, conjSuperop, ou_conj2]; rfl

variable {pA sA dA pB sB dB : ℕ}

/-- amplitude after both local encodings -/
def zz (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (JA : Matrix (Fin dA) A ℂ) (JB : Matrix (Fin dB) B ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) (u : R × (A × B) → ℂ) (r : R) (s : Fin sA) (t : Fin sB) : Fin pA × Fin pB → ℂ :=
  fun x => (UB *ᵥ (JB *ᵥ fun b => (UA *ᵥ (JA *ᵥ fun a => u (r, (a, b)))) (eA (x.1, s)))) (eB (x.2, t))

/-- two independent encoders on the supported source -/
lemma both_ou (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) {JA : Matrix (Fin dA) A ℂ} {JB : Matrix (Fin dB) B ℂ}
    (hJA : (JAᴴ * JA) * (JAᴴ * JA) = JAᴴ * JA) (hJB : (JBᴴ * JB) * (JBᴴ * JB) = JBᴴ * JB) {fA : Fin dA → ℂ} {fB : Fin dB → ℂ}
    (hfA : nsq fA = 1) (hfB : nsq fB = 1)
    {UA : Matrix (Fin dA) (Fin dA) ℂ} {UB : Matrix (Fin dB) (Fin dB) ℂ} (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (u : R × (A × B) → ℂ) (hA : (JAᴴ * JA) * wA u = wA u) (hB : (JBᴴ * JB) * wB u = wB u) (r r' : R) :
    both (encS eA JA fA UA) (encS eB JB fB UB) (fun x y => u (r, x) * conj (u (r', y))) =
      ∑ s, ∑ t, ou (zz eA eB JA JB UA UB u r s t) (zz eA eB JA JB UA UB u r' s t) := by
  have a1 : ∀ r b, (JAᴴ * JA) *ᵥ (fun a => u (r, (a, b))) = fun a => u (r, (a, b)) := by
    intro r b; ext a
    have := congrFun (congrFun hA a) (r, b)
    simpa [Matrix.mul_apply, wA, mulVec, dotProduct] using this
  have b1 : ∀ r a b, ∑ x, (JBᴴ * JB) b x * u (r, (a, x)) = u (r, (a, b)) := by
    intro r a b
    have := congrFun (congrFun hB b) (r, a); simpa [Matrix.mul_apply, wB] using this
  let α : R → Fin pA → Fin sA → B → ℂ := fun r p s b => (UA *ᵥ (JA *ᵥ fun a => u (r, (a, b)))) (eA (p, s))
  have b2 : ∀ r p s, (JBᴴ * JB) *ᵥ α r p s = α r p s := by
    intro r p s; ext b
    have h0 : ∀ b, α r p s b = ∑ a, (UA * JA) (eA (p, s)) a * u (r, (a, b)) := by
      intro b; simp only [α, mulVec_mulVec]; rfl
    simp only [mulVec, dotProduct, h0, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← b1 r a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∀ (p p' : Fin pA), (fun b b' => encS eA JA fA UA (fun a a' => u (r, (a, b)) * conj (u (r', (a', b')))) p p' : Matrix B B ℂ) =
      ∑ s, ou (α r p s) (α r' p' s) := by
    intro p p'; ext b b'
    have := congrFun (congrFun (encS_ou eA fA UA (fun a => u (r, (a, b))) (fun a => u (r', (a, b'))) (a1 r b)) p) p'
    refine Eq.trans this ?_
    rw [Matrix.sum_apply, Matrix.sum_apply]; rfl
  ext ⟨p, q⟩ ⟨p', q'⟩
  have h2 : both (encS eA JA fA UA) (encS eB JB fB UB) (fun x y => u (r, x) * conj (u (r', y))) (p, q) (p', q') =
      encS eB JB fB UB (fun b b' => encS eA JA fA UA (fun a a' => u (r, (a, b)) * conj (u (r', (a', b')))) p p') q q' := rfl
  rw [h2, h1, ch_sum (encS_ch eB hJB hfB hUB)]
  simp only [encS_ou eB fB UB _ _ (b2 _ _ _), Matrix.sum_apply]
  rfl
end enc

section inner
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B] {pA sA dA pB sB dB : ℕ}

/-- grouping of the four registers -/
def eF4 (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) : Fin (pA * pB) × Fin (sA * sB) ≃ Fin (dA * dB) :=
  (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodProdProdComm (Fin pA) (Fin pB) (Fin sA) (Fin sB)).trans ((eA.prodCongr eB).trans finProdFinEquiv))

lemma eF4_ap (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (x : Fin pA × Fin pB) (y : Fin sA × Fin sB) :
    eF4 eA eB (finProdFinEquiv x, finProdFinEquiv y) = finProdFinEquiv (eA (x.1, y.1), eB (x.2, y.2)) := by
  simp [eF4]

/-- product unitary on the joint register -/
def UU (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ :=
  (Matrix.kronecker UA UB).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

lemma UU_iso {UA : Matrix (Fin dA) (Fin dA) ℂ} {UB : Matrix (Fin dB) (Fin dB) ℂ} (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1) :
    (UU UA UB)ᴴ * UU UA UB = 1 := by
  unfold UU
  rw [conjTranspose_submatrix, submatrix_mul_equiv]
  simp only [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- joint compressed amplitude -/
def jw (JA : Matrix (Fin dA) A ℂ) (JB : Matrix (Fin dB) B ℂ) (u : R × (A × B) → ℂ) (r : R) (i : Fin dA) (j : Fin dB) : ℂ :=
  (JB *ᵥ fun b => (JA *ᵥ fun a => u (r, (a, b))) i) j

lemma rot (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (JA : Matrix (Fin dA) A ℂ) (JB : Matrix (Fin dB) B ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) (u : R × (A × B) → ℂ) (r : R) (s : Fin sA) (t : Fin sB) (x : Fin pA × Fin pB) :
    zz eA eB JA JB UA UB u r s t x = ∑ j, UB (eB (x.2, t)) j * ∑ i, UA (eA (x.1, s)) i * jw JA JB u r i j := by
  simp only [zz, jw, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma rot2 (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (JA : Matrix (Fin dA) A ℂ) (JB : Matrix (Fin dB) B ℂ)
    (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) (u : R × (A × B) → ℂ) (r : R) (y : Fin sA × Fin sB) (x : Fin pA × Fin pB) :
    ∑ a, UU UA UB (eF4 eA eB (finProdFinEquiv x, finProdFinEquiv y)) a * jw JA JB u r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 =
      zz eA eB JA JB UA UB u r y.1 y.2 x := by
  rw [rot, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eF4_ap]
  simp only [UU, submatrix_apply, Equiv.symm_apply_apply, kronecker, kroneckerMap_apply]; ring

/-- marginals of the compressed amplitude -/
lemma jw_marg {JA : Matrix (Fin dA) A ℂ} {JB : Matrix (Fin dB) B ℂ} (u : R × (A × B) → ℂ)
    (hA : (JAᴴ * JA) * wA u = wA u) (hB : (JBᴴ * JB) * wB u = wB u) :
    (∀ r r', ∑ i, ∑ j, jw JA JB u r i j * conj (jw JA JB u r' i j) = ∑ x, u (r, x) * conj (u (r', x))) ∧
    hs (fun p q : R × Fin dA => ∑ j, jw JA JB u p.1 p.2 j * conj (jw JA JB u q.1 q.2 j)) = hs (wB u * (wB u)ᴴ) ∧
    hs (fun p q : R × Fin dB => ∑ i, jw JA JB u p.1 i p.2 * conj (jw JA JB u q.1 i q.2)) = hs (wA u * (wA u)ᴴ) := by
  let u1 : R × (B × Fin dA) → ℂ := fun x => cw JA u ((x.1, x.2.2), x.2.1)
  have hj : ∀ r i j, jw JA JB u r i j = cw JB u1 ((r, j), i) := fun r i j => rfl
  have b1 : ∀ r a b, ∑ x, (JBᴴ * JB) b x * u (r, (a, x)) = u (r, (a, b)) := by
    intro r a b
    have := congrFun (congrFun hB b) (r, a); simpa [Matrix.mul_apply, wB] using this
  have h1 : (JBᴴ * JB) * wA u1 = wA u1 := by
    ext b ⟨r, i⟩
    simp only [Matrix.mul_apply (M := JBᴴ * JB), wA, of_apply, u1, cw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← b1 r a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · intro r r'
    simp only [hj, J_ip (J := JB) rfl h1]
    rw [Finset.sum_comm]
    simp only [u1, J_ip (J := JA) rfl hA]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
  · rw [← (cw_mrg (J := JA) rfl hA).2.2]
    congr 1; ext p q
    simp only [hj, J_ip (J := JB) rfl h1]; rfl
  · have h2 : (fun p q : R × Fin dB => ∑ i, jw JA JB u p.1 i p.2 * conj (jw JA JB u q.1 i q.2)) = mrg (cw JB u1) := rfl
    rw [h2, (cw_mrg (J := JB) rfl h1).2.2]
    have h3 : wB u1 * (wB u1)ᴴ = (JA * wA u) * (JA * wA u)ᴴ := by
      ext i i'
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rfl
    rw [h3, hs_swap, hs_swap (wA u), conjTranspose_mul]
    congr 1
    calc _ = (wA u)ᴴ * ((JAᴴ * JA) * wA u) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA]

/-- the joint deviation is the two-party deviation -/
lemma dev4 (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) (hsA : 0 < sA) (hsB : 0 < sB)
    (ζ : R → Fin dA → Fin dB → ℂ) (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ)
    (hrot : ∀ r (y : Fin sA × Fin sB) (x : Fin pA × Fin pB),
      ∑ a, UU UA UB (eF4 eA eB (finProdFinEquiv x, finProdFinEquiv y)) a * ζ r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 =
        ∑ j, UB (eB (x.2, y.2)) j * ∑ i, UA (eA (x.1, y.1)) i * ζ r i j) :
    dev (eF4 eA eB) (mrg (fun p : (R × Fin (dA * dB)) × Unit => ζ p.1.1 (finProdFinEquiv.symm p.1.2).1 (finProdFinEquiv.symm p.1.2).2)) (UU UA UB) =
      hs (sig eB (reo (sig eA (fun p q : (R × Fin dB) × Fin dA => ζ p.1.1 p.2 p.1.2 * conj (ζ q.1.1 q.2 q.1.2)) UA)) UB -
        tgt sA sB (traceRight (traceRight (fun p q : (R × Fin dB) × Fin dA => ζ p.1.1 p.2 p.1.2 * conj (ζ q.1.1 q.2 q.1.2))))) := by
  set MM : Matrix ((R × Fin dB) × Fin dA) ((R × Fin dB) × Fin dA) ℂ := fun p q => ζ p.1.1 p.2 p.1.2 * conj (ζ q.1.1 q.2 q.1.2) with hMM
  let e : (R × Fin sA) × Fin sB ≃ R × Fin (sA * sB) := (Equiv.prodAssoc _ _ _).trans ((Equiv.refl R).prodCongr finProdFinEquiv)
  unfold dev
  rw [← hs_reindex e]
  congr 1
  ext ⟨⟨r, s⟩, t⟩ ⟨⟨r', s'⟩, t'⟩
  show sig (eF4 eA eB) _ _ (r, finProdFinEquiv (s, t)) (r', finProdFinEquiv (s', t')) - rpi (sA * sB) _ (r, finProdFinEquiv (s, t)) (r', finProdFinEquiv (s', t')) =
    sig eB _ UB ((r, s), t) ((r', s'), t') - tgt sA sB _ ((r, s), t) ((r', s'), t')
  congr 1
  · have l1 : sig eA MM UA = fun p q => ∑ k, (∑ a, UA (eA (k, p.2)) a * ζ p.1.1 a p.1.2) * conj (∑ a, UA (eA (k, q.2)) a * ζ q.1.1 a q.1.2) := by
      ext p q
      have := sig_mix (β := Unit) eA (fun p _ => ζ p.1.1 p.2 p.1.2) UA p q
      simpa using this
    have l2 := sig_mix (β := Fin pA) eB (fun (p : (R × Fin sA) × Fin dB) k => ∑ a, UA (eA (k, p.1.2)) a * ζ p.1.1 a p.2) UB ((r, s), t) ((r', s'), t')
    have l3 : reo (sig eA MM UA) = fun p q => ∑ k, (∑ a, UA (eA (k, p.1.2)) a * ζ p.1.1 a p.2) * conj (∑ a, UA (eA (k, q.1.2)) a * ζ q.1.1 a q.2) := by
      rw [l1]; rfl
    rw [l3, l2]
    have l4 := sig_mix (β := Unit) (eF4 eA eB) (fun (p : R × Fin (dA * dB)) _ => ζ p.1 (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2) (UU UA UB)
      (r, finProdFinEquiv (s, t)) (r', finProdFinEquiv (s', t'))
    refine Eq.trans l4 ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hrot, Finset.univ_unique, Finset.sum_singleton]
  · simp only [rpi, tgt, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    have t1 : traceRight (mrg (fun p : (R × Fin (dA * dB)) × Unit => ζ p.1.1 (finProdFinEquiv.symm p.1.2).1 (finProdFinEquiv.symm p.1.2).2)) r r' =
        traceRight (traceRight MM) r r' := by
      simp only [traceRight, of_apply, mrg, hMM]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
      simp
    rw [t1]
    by_cases h1 : s = s' <;> by_cases h2 : t = t'
    · simp only [h1, h2, and_self, if_true]; push_cast; rw [div_div]
    all_goals simp [h1, h2]
end inner
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section ic
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma hs_ou {X : Type*} [Fintype X] (x y : X → ℂ) : hs (ou x y) = nsq x * nsq y := by
  simp only [hs, ou, nsq, norm_mul, mul_pow, RCLike.norm_conj, Finset.sum_mul_sum]

variable {P S : ℕ}

/-- Charlie's decoder from an isometry -/
def dcD {pA pB : ℕ} (V : Matrix (((A × B) × Fin P) × Fin S) (Fin pA × Fin pB) ℂ) : Superop (Fin pA × Fin pB) (A × B) :=
  fun M x x' => ∑ e : Fin P × Fin S, (V * M * Vᴴ) ((x, e.1), e.2) ((x', e.1), e.2)

lemma dcD_ch {pA pB : ℕ} {V : Matrix (((A × B) × Fin P) × Fin S) (Fin pA × Fin pB) ℂ} (hV : Vᴴ * V = 1) : IsChannel (dcD V) :=
  ch_comp (Φ := conjSuperop V) (Ψ := fun M : Matrix (((A × B) × Fin P) × Fin S) (((A × B) × Fin P) × Fin S) ℂ =>
      (fun x x' => ∑ e : Fin P × Fin S, M ((x, e.1), e.2) ((x', e.1), e.2) : Matrix (A × B) (A × B) ℂ))
    (ch_comp ch_trR (ch_reindex (Equiv.prodAssoc (A × B) (Fin P) (Fin S)))) (ch_conj hV)

/-- discard the kept registers and the garbage -/
def ThD (M : Matrix ((R × Fin S) × (((A × B) × Fin P) × Fin S)) ((R × Fin S) × (((A × B) × Fin P) × Fin S)) ℂ) : Matrix (R × (A × B)) (R × (A × B)) ℂ :=
  fun i j => ∑ z : Fin S × (Fin P × Fin S), M ((i.1, z.1), ((i.2, z.2.1), z.2.2)) ((j.1, z.1), ((j.2, z.2.1), z.2.2))

lemma ThD_ch : IsChannel (ThD : Superop ((R × Fin S) × (((A × B) × Fin P) × Fin S)) (R × (A × B))) := by
  let e : (R × Fin S) × (((A × B) × Fin P) × Fin S) ≃ (R × (A × B)) × (Fin S × (Fin P × Fin S)) :=
    { toFun := fun p => ((p.1.1, p.2.1.1), (p.1.2, (p.2.1.2, p.2.2)))
      invFun := fun q => ((q.1.1, q.2.1), ((q.1.2, q.2.2.1), q.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ch_comp ch_trR (ch_reindex e)

lemma ThD_id (hP : 0 < P) (hS : 0 < S) (u : R × (A × B) → ℂ) : ThD
    (ou (fun p : (R × Fin S) × (((A × B) × Fin P) × Fin S) => (if p.2.1.2 = ⟨0, hP⟩ then u (p.1.1, p.2.1.1) else 0) * if p.1.2 = p.2.2 then ((√S)⁻¹ : ℂ) else 0)
      (fun p => (if p.2.1.2 = ⟨0, hP⟩ then u (p.1.1, p.2.1.1) else 0) * if p.1.2 = p.2.2 then ((√S)⁻¹ : ℂ) else 0)) = ou u u := by
  have ha : ((√S)⁻¹ : ℂ) * ((√S)⁻¹ : ℂ) = (S : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  ext ⟨r, x⟩ ⟨r', x'⟩
  simp only [ThD, ou, Fintype.sum_prod_type]
  have h : ∀ (z : Fin S) (e : Fin P) (y : Fin S), ((if e = ⟨0, hP⟩ then u (r, x) else 0) * if z = y then ((√S)⁻¹ : ℂ) else 0) *
      conj ((if e = ⟨0, hP⟩ then u (r', x') else 0) * if z = y then ((√S)⁻¹ : ℂ) else 0) =
      if z = y then (if e = ⟨0, hP⟩ then u (r, x) * conj (u (r', x')) * (S : ℂ)⁻¹ else 0) else 0 := by
    intro z e y
    by_cases h1 : e = ⟨0, hP⟩ <;> by_cases h2 : z = y
    · simp only [h1, h2, if_true, map_mul, map_inv₀, Complex.conj_ofReal, ← ha]; ring
    all_goals simp [h1, h2]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- the decoded amplitude -/
def Ps {pA sA pB sB : ℕ} (V' : Matrix (((A × B) × Fin P) × Fin (sA * sB)) (Fin pA × Fin pB) ℂ) (ζ : R → Fin sA → Fin sB → Fin pA × Fin pB → ℂ) :
    (R × Fin (sA * sB)) × (((A × B) × Fin P) × Fin (sA * sB)) → ℂ :=
  fun p => (V' *ᵥ ζ p.1.1 (finProdFinEquiv.symm p.1.2).1 (finProdFinEquiv.symm p.1.2).2) p.2

lemma ic_key {pA sA dA pB sB dB : ℕ} (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB) {JA : Matrix (Fin dA) A ℂ} {JB : Matrix (Fin dB) B ℂ}
    (hJA : (JAᴴ * JA) * (JAᴴ * JA) = JAᴴ * JA) (hJB : (JBᴴ * JB) * (JBᴴ * JB) = JBᴴ * JB) {fA : Fin dA → ℂ} {fB : Fin dB → ℂ}
    (hfA : nsq fA = 1) (hfB : nsq fB = 1)
    {UA : Matrix (Fin dA) (Fin dA) ℂ} {UB : Matrix (Fin dB) (Fin dB) ℂ} (hUA : UAᴴ * UA = 1) (hUB : UBᴴ * UB = 1)
    (u : R × (A × B) → ℂ) (hA : (JAᴴ * JA) * wA u = wA u) (hB : (JBᴴ * JB) * wB u = wB u)
    (V' : Matrix (((A × B) × Fin P) × Fin (sA * sB)) (Fin pA × Fin pB) ℂ) :
    idTensorSuperop (dcD V' ∘ both (encS eA JA fA UA) (encS eB JB fB UB)) (ou u u) =
      ThD (ou (Ps V' (zz eA eB JA JB UA UB u)) (Ps V' (zz eA eB JA JB UA UB u))) := by
  ext ⟨r, x⟩ ⟨r', x'⟩
  have k1 : idTensorSuperop (dcD V' ∘ both (encS eA JA fA UA) (encS eB JB fB UB)) (ou u u) (r, x) (r', x') =
      dcD V' (both (encS eA JA fA UA) (encS eB JB fB UB) (fun x y => u (r, x) * conj (u (r', y)))) x x' := rfl
  rw [k1, both_ou eA eB hJA hJB hfA hfB hUA hUB u hA hB]
  generalize zz eA eB JA JB UA UB u = ζ
  have k2 : dcD V' (∑ s, ∑ t, ou (ζ r s t) (ζ r' s t)) x x' =
      ∑ e : Fin P × Fin (sA * sB), ∑ s, ∑ t, ou (V' *ᵥ ζ r s t) (V' *ᵥ ζ r' s t) ((x, e.1), e.2) ((x', e.1), e.2) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul, ou_conj2, Matrix.sum_apply]
  have k3 : ThD (ou (Ps V' ζ) (Ps V' ζ)) (r, x) (r', x') =
      ∑ z : Fin (sA * sB), ∑ e : Fin P × Fin (sA * sB), ou (V' *ᵥ ζ r (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2)
        (V' *ᵥ ζ r' (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2) ((x, e.1), e.2) ((x', e.1), e.2) :=
    Fintype.sum_prod_type _
  rw [k2, k3, Finset.sum_comm, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Equiv.symm_apply_apply]

/-- the ideal amplitude -/
def Id4 (P S : ℕ) (hP : 0 < P) (u : R × (A × B) → ℂ) : (R × Fin S) × (((A × B) × Fin P) × Fin S) → ℂ :=
  fun p => (if p.2.1.2 = ⟨0, hP⟩ then u (p.1.1, p.2.1.1) else 0) * if p.1.2 = p.2.2 then ((√S)⁻¹ : ℂ) else 0

set_option maxHeartbeats 800000 in
/-- unitaries and decoding isometry -/
lemma ic_core {pA sA pB sB dA dB : ℕ} (hpA : 0 < pA) (hsA : 0 < sA) (hpB : 0 < pB) (hsB : 0 < sB) (hPP : 0 < pA * pB) [Nonempty A] [Nonempty B]
    (eA : Fin pA × Fin sA ≃ Fin dA) (eB : Fin pB × Fin sB ≃ Fin dB)
    (u : R × (A × B) → ℂ) (hu : nsq u = 1) (PR : Matrix R R ℂ) (hPR : PR * wR u = wR u)
    (JA : Matrix (Fin dA) A ℂ) (JB : Matrix (Fin dB) B ℂ)
    (hA : (JAᴴ * JA) * wA u = wA u) (hB : (JBᴴ * JB) * wB u = wB u)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (h1 : hs (wB u * (wB u)ᴴ) ≤ cA) (h2 : hs (wA u * (wA u)ᴴ) ≤ cB) :
    ∃ (UA : Matrix (Fin dA) (Fin dA) ℂ) (UB : Matrix (Fin dB) (Fin dB) ℂ) (V' : Matrix (((A × B) × Fin (pA * pB)) × Fin (sA * sB)) (Fin pA × Fin pB) ℂ),
      UAᴴ * UA = 1 ∧ UBᴴ * UB = 1 ∧ V'ᴴ * V' = 1 ∧
      traceNorm (ou (Ps V' (zz eA eB JA JB UA UB u)) (Ps V' (zz eA eB JA JB UA UB u)) -
        ou (Id4 (pA * pB) (sA * sB) hPP u) (Id4 (pA * pB) (sA * sB) hPP u)) ≤
        2 * √(√(hs PR * (sA * sB) * (16 / (pA * pB) + 8 * cA / (pA * sB) + 4 * cB / (pB * sA)))) := by
  obtain ⟨m1, m2, m3⟩ := jw_marg (JA := JA) (JB := JB) u hA hB
  have hrot := fun UA UB r => rot2 eA eB JA JB UA UB u r
  have hrot' := fun UA UB r => rot eA eB JA JB UA UB u r
  have hjl : ∀ r i j, ∑ r', PR r r' * jw JA JB u r' i j = jw JA JB u r i j := by
    intro r i j
    have p1 : ∀ r x, ∑ r', PR r r' * u (r', x) = u (r, x) := fun r x => by
      have := congrFun (congrFun hPR r) x; simpa [Matrix.mul_apply, wR] using this
    have p2 : ∀ r, jw JA JB u r i j = ∑ b, ∑ a, (JB j b * JA i a) * u (r, (a, b)) := by
      intro r; simp only [jw, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp only [p2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← p1 r (a, b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  generalize jw JA JB u = ζ at m1 m2 m3 hrot hrot' hjl
  let y : (R × Fin dB) × Fin dA → ℂ := fun p => ζ p.1.1 p.2 p.1.2
  have hz : ∀ r, ∑ i, ∑ j, ‖ζ r i j‖ ^ 2 = ∑ x, ‖u (r, x)‖ ^ 2 := by
    intro r
    have := m1 r r
    simp only [Complex.mul_conj'] at this
    exact_mod_cast this
  have hy : nsq y = 1 := by
    rw [← hu]
    simp only [nsq, Fintype.sum_prod_type (α₁ := R × Fin dB), Fintype.sum_prod_type (α₁ := R), y]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm, hz]
  have hMh : (ou y y).IsHermitian := by
    ext p q; simp only [conjTranspose_apply, ou, star_mul', RCLike.star_def, Complex.conj_conj]; ring
  obtain ⟨UA, UB, hUA, hUB, hdev⟩ := two_unitaries (M := ou y y) eA eB hpA hsA hpB hsB hMh (by rw [hs_ou, hy]; norm_num) hcA hcB
    (by refine le_trans (le_of_eq ?_) h1; rw [← m2]; rfl) (by refine le_trans (le_of_eq ?_) h2; rw [← m3]; rfl)
  have hd4 := dev4 eA eB hsA hsB ζ UA UB (fun r y x => by rw [hrot, hrot'])
  let w : (R × Fin (dA * dB)) × Unit → ℂ := fun p => ζ p.1.1 (finProdFinEquiv.symm p.1.2).1 (finProdFinEquiv.symm p.1.2).2
  have hSS : 0 < sA * sB := Nat.mul_pos hsA hsB
  let g : R × ((A × B) × Fin (pA * pB)) → ℂ := fun p => if p.2.2 = ⟨0, hPP⟩ then u (p.1, p.2.1) else 0
  have hw1 : nsq w = 1 := by
    rw [← hu]
    simp only [nsq, Fintype.sum_prod_type (α₂ := Unit), Fintype.sum_prod_type (α₁ := R), w, Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← hz]
    simp
  have hg : ∀ r r', mrg g r r' = traceRight (mrg w) r r' := by
    intro r r'
    have t1 : traceRight (mrg w) r r' = ∑ x, u (r, x) * conj (u (r', x)) := by
      simp only [traceRight, of_apply, mrg, w]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, ← m1]
      simp
    rw [t1]
    simp only [mrg, g]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hcard : pA * pB * Fintype.card Unit ≤ Fintype.card ((A × B) × Fin (pA * pB)) * (sA * sB) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    have h1 : 1 ≤ Fintype.card A * Fintype.card B * (sA * sB) := Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) hSS
    calc pA * pB ≤ pA * pB * (Fintype.card A * Fintype.card B * (sA * sB)) := Nat.le_mul_of_pos_right _ h1
      _ = _ := by ring
  obtain ⟨V, hV, hb⟩ := core (eF4 eA eB) hPP hSS w hw1 g hg PR (fun r a _ => hjl r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2) (UU UA UB) (UU_iso hUA hUB) hcard
  let V' : Matrix (((A × B) × Fin (pA * pB)) × Fin (sA * sB)) (Fin pA × Fin pB) ℂ := Matrix.of fun z x => V z (finProdFinEquiv x, ())
  have hV' : V'ᴴ * V' = 1 := by
    ext x x'
    have := congrFun (congrFun hV (finProdFinEquiv x, ())) (finProdFinEquiv x', ())
    rw [Matrix.mul_apply] at this ⊢
    refine Eq.trans this ?_
    simp [Matrix.one_apply]
  refine ⟨UA, UB, V', hUA, hUB, hV', ?_⟩
  have hΨ : (fun p : (R × Fin (sA * sB)) × (((A × B) × Fin (pA * pB)) × Fin (sA * sB)) =>
            ∑ k, ∑ b, V p.2 (k, b) * ∑ a, UU UA UB (eF4 eA eB (k, p.1.2)) a * w ((p.1.1, a), b)) =
      Ps V' (zz eA eB JA JB UA UB u) := by
    funext p
    simp only [Ps, mulVec, dotProduct]
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← hrot UA UB p.1.1 (finProdFinEquiv.symm p.1.2) x]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    rfl
  rw [hΨ] at hb
  refine le_trans (le_trans (le_of_eq rfl) hb) ?_
  have hd5 : dev (eF4 eA eB) (mrg w) (UU UA UB) ≤ 16 / (pA * pB) + 8 * cA / (pA * sB) + 4 * cB / (pB * sA) := hd4.le.trans hdev
  have h0 := hs_nonneg PR
  push_cast
  gcongr

set_option maxHeartbeats 800000 in
/-- one-shot distributed compression -/
lemma inner_code {pA sA pB sB : ℕ} (hpA : 0 < pA) (hsA : 0 < sA) (hpB : 0 < pB) (hsB : 0 < sB) [Nonempty A] [Nonempty B]
    (v u : R × (A × B) → ℂ) (hu : nsq u = 1) (PR : Matrix R R ℂ) (hPR : PR * wR u = wR u)
    (JA : Matrix (Fin (pA * sA)) A ℂ) (JB : Matrix (Fin (pB * sB)) B ℂ)
    (hJA : (JAᴴ * JA) * (JAᴴ * JA) = JAᴴ * JA) (hJB : (JBᴴ * JB) * (JBᴴ * JB) = JBᴴ * JB)
    (hA : (JAᴴ * JA) * wA u = wA u) (hB : (JBᴴ * JB) * wB u = wB u)
    {cA cB : ℝ} (hcA : 0 < cA) (hcB : 0 < cB) (h1 : hs (wB u * (wB u)ᴴ) ≤ cA) (h2 : hs (wA u * (wA u)ᴴ) ≤ cB) :
    ∃ EA : Superop A (Fin pA), IsChannel EA ∧ ∃ EB : Superop B (Fin pB), IsChannel EB ∧
      ∃ D : Superop (Fin pA × Fin pB) (A × B), IsChannel D ∧
      traceNorm (idTensorSuperop (D ∘ both EA EB) (ou v v) - ou v v) ≤ 2 * traceNorm (ou u u - ou v v) +
        2 * √(√(hs PR * (sA * sB) * (16 / (pA * pB) + 8 * cA / (pA * sB) + 4 * cB / (pB * sA)))) := by
  have hPP : 0 < pA * pB := Nat.mul_pos hpA hpB
  have hSS : 0 < sA * sB := Nat.mul_pos hsA hsB
  obtain ⟨UA, UB, V', hUA, hUB, hV', hb⟩ := ic_core hpA hsA hpB hsB hPP finProdFinEquiv finProdFinEquiv u hu PR hPR JA JB hA hB hcA hcB h1 h2
  have hfb : ∀ {d : ℕ} (h : 0 < d), nsq (fun i : Fin d => if i = ⟨0, h⟩ then (1:ℂ) else 0) = 1 := by
    intro d h; simp [nsq, apply_ite]
  have key := ic_key finProdFinEquiv finProdFinEquiv hJA hJB (hfb (Nat.mul_pos hpA hsA)) (hfb (Nat.mul_pos hpB hsB)) hUA hUB u hA hB V'
  have cEA := encS_ch finProdFinEquiv hJA (hfb (Nat.mul_pos hpA hsA)) hUA
  have cEB := encS_ch finProdFinEquiv hJB (hfb (Nat.mul_pos hpB hsB)) hUB
  have cD : IsChannel (dcD V') := dcD_ch hV'
  refine ⟨_, cEA, _, cEB, dcD V', cD, ?_⟩
  have t2 := (tn_ch_sub (ThD_ch (R := R) (A := A) (B := B) (P := pA * pB) (S := sA * sB)) _ _).trans hb
  have t3 : ThD (ou (Id4 (pA * pB) (sA * sB) hPP u) (Id4 (pA * pB) (sA * sB) hPP u)) = ou u u := ThD_id hPP hSS u
  rw [t3, ← key] at t2
  have cT := ch_tensor (R := R) (ch_comp cD (ch_comp (ch_tensor cEB) (ch_first cEA)))
  have t1 := tn_ch_sub cT (ou v v) (ou u u)
  revert key t2 t1
  generalize (encS finProdFinEquiv JA (fun i => if i = ⟨0, Nat.mul_pos hpA hsA⟩ then (1:ℂ) else 0) UA) = EA
  generalize (encS finProdFinEquiv JB (fun i => if i = ⟨0, Nat.mul_pos hpB hsB⟩ then (1:ℂ) else 0) UB) = EB
  intro key t2 t1
  have t1' : traceNorm (idTensorSuperop (dcD V' ∘ both EA EB) (ou v v) - idTensorSuperop (dcD V' ∘ both EA EB) (ou u u)) ≤ traceNorm (ou v v - ou u u) := t1
  have s1 := tn_tri (idTensorSuperop (dcD V' ∘ both EA EB) (ou v v)) (idTensorSuperop (dcD V' ∘ both EA EB) (ou u u)) (ou v v)
  have s2 := tn_tri (idTensorSuperop (dcD V' ∘ both EA EB) (ou u u)) (ou u u) (ou v v)
  rw [tn_sub_comm (ou v v)] at t1'
  linarith
end ic
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section jtx
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]
  [Nonempty R] [Nonempty A] [Nonempty B]

set_option maxHeartbeats 1600000 in
/-- the same with an explicit tolerance -/
lemma jtx (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) (eps : ℝ) (he : 0 < eps) (δ : ℝ) (hδ : 0 < δ) :
    ∀ τ : ℝ, τ = δ / (2 * (1 + Lc DA + Lc DB + Lc DR)) → 0 < τ ∧ τ ≤ δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      0 < n ∧ 1 ≤ n * (δ / 2) ∧
      0 < nm (k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ∧
      nm (bv n phi - k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ≤ eps ∧
      nm (bv n phi - k3 1 (tpj DA n τ) 1 *ᵥ bv n phi) ≤ eps ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DA.density - δ)) ≤ tsz DA n τ ∧ tsz DA n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DA.density + δ))) ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DB.density - δ)) ≤ tsz DB n τ ∧ tsz DB n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DB.density + δ))) ∧
      ((2:ℝ) ^ ((n:ℝ) * (vnEntropy DR.density - δ)) ≤ tsz DR n τ ∧ tsz DR n τ ≤ (2:ℝ) ^ ((n:ℝ) * (vnEntropy DR.density + δ))) ∧
      (∀ u, u = npr (k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ)) (bv n phi) →
        nsq u = 1 ∧ traceNorm (ou u u - ou (bv n phi) (bv n phi)) ≤ 2 * eps ∧
        hs (wA u * (wA u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DA.density - δ)) ∧
        hs (wB u * (wB u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DB.density - δ)) ∧
        hs (wR u * (wR u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DR.density - δ)) ∧
        tpj DA n τ * wA u = wA u ∧ tpj DB n τ * wB u = wB u ∧ tpj DR n τ * wR u = wR u) := by
  set L := 1 + Lc DA + Lc DB + Lc DR with hLd
  have lA := Lc_nonneg DA; have lB := Lc_nonneg DB; have lR := Lc_nonneg DR
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by linarith
  intro τ hτd
  have hτ : 0 < τ := by rw [hτd]; positivity
  have hτL : τ * L = δ / 2 := by rw [hτd]; field_simp
  have hLA : τ * Lc DA ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLB : τ * Lc DB ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLR : τ * Lc DR ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  set κ := min eps 1 / 6 with hκd
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 6 := by rw [hκd]; gcongr; exact min_le_right _ _
  have hκe : 6 * κ ≤ eps := by rw [hκd]; linarith [min_le_left eps 1]
  set C : ℝ := Fintype.card A + Fintype.card B + Fintype.card R with hC
  refine ⟨hτ, by rw [hτd, div_le_iff₀ (by positivity)]; nlinarith, ⌈C / (κ ^ 2 * τ ^ 2)⌉₊ + ⌈2 / δ⌉₊ + 1, by omega, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : C / (κ ^ 2 * τ ^ 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / (κ ^ 2 * τ ^ 2)⌉₊ ≤ n))
  have hn2 : 2 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ ≤ n))
  have h1 : 1 ≤ n * (δ / 2) := by rw [div_le_iff₀ hδ] at hn2; linarith
  have fC : ∀ c : ℝ, c ≤ C → c / (n * τ ^ 2) ≤ κ ^ 2 := by
    intro c hc
    rw [div_le_iff₀ (by positivity)] at hn1 ⊢
    calc c ≤ C := hc
      _ ≤ n * (κ ^ 2 * τ ^ 2) := hn1
      _ = _ := by ring
  have cA : (Fintype.card A : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card B), Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  have cB : (Fintype.card B : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A), Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  have cR : (Fintype.card R : ℝ) / (n * τ ^ 2) ≤ κ ^ 2 := fC _ (by rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card B), Nat.cast_nonneg (α := ℝ) (Fintype.card A)])
  have hκ2 : κ ^ 2 ≤ 1/2 := by nlinarith
  have WA : wA (bv n phi) * (wA (bv n phi))ᴴ = tp n DA.density := by rw [hDA]; exact blkA n phi
  have WB : wB (bv n phi) * (wB (bv n phi))ᴴ = tp n DB.density := by rw [hDB]; exact blkB n phi
  have WR : wR (bv n phi) * (wR (bv n phi))ᴴ = tp n DR.density := by rw [hDR]; exact blkR n phi
  obtain ⟨sA, pA, kA⟩ := ind_proj DA n τ
  obtain ⟨sB, pB, kB⟩ := ind_proj DB n τ
  obtain ⟨sR, pR, kR⟩ := ind_proj DR n τ
  have dA : √(hs (wA (bv n phi) - tpj DA n τ * wA (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DA _ WA hτ hn0).trans cA⟩
  have dB : √(hs (wB (bv n phi) - tpj DB n τ * wB (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DB _ WB hτ hn0).trans cB⟩
  have dR : √(hs (wR (bv n phi) - tpj DR n τ * wR (bv n phi))) ≤ κ :=
    Real.sqrt_le_iff.2 ⟨hκ.le, (typ_dev DR _ WR hτ hn0).trans cR⟩
  have hv := bv_nsq hphi n
  set P := k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) with hPd
  have hPs : Pᴴ = P := by rw [hPd, k3_star]; unfold tpj; rw [sA, sB, sR]
  have hPP : P * P = P := by rw [hPd, k3_mul]; unfold tpj; rw [pA, pB, pR]
  have dv : nm (bv n phi - P *ᵥ bv n phi) ≤ 3 * κ := by
    have := k3_dev (P := tpj DR n τ) (Q := tpj DA n τ) (S := tpj DB n τ) kR kA (bv n phi)
    linarith
  have dv2 : nm (bv n phi - k3 1 (tpj DA n τ) 1 *ᵥ bv n phi) ≤ κ := by
    have := k3_dev (P := (1 : Matrix (Fin n → R) (Fin n → R) ℂ)) (Q := tpj DA n τ) (S := (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) con_one kA (bv n phi)
    have z1 : hs (0 : Matrix (Fin n → R) ((Fin n → A) × (Fin n → B)) ℂ) = 0 := by simp [hs]
    have z2 : hs (0 : Matrix (Fin n → B) ((Fin n → R) × (Fin n → A)) ℂ) = 0 := by simp [hs]
    rw [Matrix.one_mul, Matrix.one_mul, sub_self, sub_self, z1, z2, Real.sqrt_zero] at this
    linarith
  have hp2 : 1/2 ≤ nm (P *ᵥ bv n phi) ^ 2 := by
    rw [nm_sq, pythag hPs hPP, hv, ← nm_sq]
    have := nm_nonneg (bv n phi - P *ᵥ bv n phi)
    nlinarith
  have hp : 0 < nm (P *ᵥ bv n phi) := by
    rcases (nm_nonneg (P *ᵥ bv n phi)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hp2; norm_num at hp2
  refine ⟨hn0, h1, hp, by linarith, by linarith, window DA hn0 hτ hLA (cA.trans hκ2) h1, window DB hn0 hτ hLB (cB.trans hκ2) h1,
    window DR hn0 hτ hLR (cR.trans hκ2) h1, ?_⟩
  rintro u rfl
  have uA : wA (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DA n τ * wA (bv n phi) * (Matrix.kronecker (tpj DR n τ) (tpj DB n τ))ᵀ) := by
    rw [← k3_wA]; rfl
  have uB : wB (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DB n τ * wB (bv n phi) * (Matrix.kronecker (tpj DR n τ) (tpj DA n τ))ᵀ) := by
    rw [← k3_wB]; rfl
  have uR : wR (npr P (bv n phi)) = ((nm (P *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DR n τ * wR (bv n phi) * (Matrix.kronecker (tpj DA n τ) (tpj DB n τ))ᵀ) := by
    rw [← k3_wR]; rfl
  refine ⟨npr_nsq hp, (npr_close hPs hPP hv hp).trans (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pur_n _ _ (con_tr (con_k kR kB)) _ (sfn_quad DA _ WA _ _ (ind_lam DA hn0 τ)) _ hp ?_ _ uA).trans (lam2 hLA hp2 h1)
    rw [nm_sq, ← hs_wA, hPd, k3_wA]; rfl
  · refine (pur_n _ _ (con_tr (con_k kR kA)) _ (sfn_quad DB _ WB _ _ (ind_lam DB hn0 τ)) _ hp ?_ _ uB).trans (lam2 hLB hp2 h1)
    rw [nm_sq, ← hs_wB, hPd, k3_wB]; rfl
  · refine (pur_n _ _ (con_tr (con_k kA kB)) _ (sfn_quad DR _ WR _ _ (ind_lam DR hn0 τ)) _ hp ?_ _ uR).trans (lam2 hLR hp2 h1)
    rw [nm_sq, ← hs_wR, hPd, k3_wR]; rfl
  · rw [uA, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DA n τ * tpj DA n τ = tpj DA n τ from pA]
  · rw [uB, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DB n τ * tpj DB n τ = tpj DB n τ from pB]
  · rw [uR, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show tpj DR n τ * tpj DR n τ = tpj DR n τ from pR]

end jtx

section rc
open Matrix hiding swap
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma vn_two (v : X × Y → ℂ) : vnEntropy (traceLeft (ou v v)) = vnEntropy (traceRight (ou v v)) := by
  let W : Matrix X Y ℂ := Matrix.of fun x y => v (x, y)
  have h1 : traceRight (ou v v) = W * Wᴴ := by
    ext p q; simp [traceRight, ou, W, Matrix.mul_apply]
  have h2 : traceLeft (ou v v) = (Wᴴ * W)ᵀ := by
    ext p q
    simp only [W, traceLeft, ou, Matrix.mul_apply, conjTranspose_apply, transpose_apply, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2, vn_transpose (isHermitian_conjTranspose_mul_self _), ← vn_flip, h1]

/-- amplitudes of the paired source -/
def pr2 (v : X × Y → ℂ) (r : Bool) : Y × ((X × X) × Y) → ℂ :=
  fun i => if r then v (i.2.1.1,i.2.2) * v (i.2.1.2,i.1) else v (i.2.1.1,i.1) * v (i.2.1.2,i.2.2)

lemma nsq_c {v : X × Y → ℂ} (h : nsq v = 1) : ∑ x, ∑ y, v (x, y) * conj (v (x, y)) = 1 := by
  have h2 := nsq_dot v
  rw [h] at h2
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, RCLike.star_def] at h2
  rw [← Complex.ofReal_one, ← h2]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma pr_R {v : X × Y → ℂ} (h : nsq v = 1) (r : Bool) : traceRight (ou (pr2 v r) (pr2 v r)) = traceLeft (ou v v) := by
  ext i j
  have h1 := nsq_c h
  cases r <;> simp only [traceRight, traceLeft, ou, pr2, of_apply, Fintype.sum_prod_type, if_true, if_false, map_mul, Bool.false_eq_true]
  · calc _ = (∑ x, v (x, i) * conj (v (x, j))) * ∑ x, ∑ y, v (x, y) * conj (v (x, y)) := by
          rw [Finset.sum_mul]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1, mul_one]
  · rw [Finset.sum_comm]
    calc _ = (∑ x, v (x, i) * conj (v (x, j))) * ∑ x, ∑ y, v (x, y) * conj (v (x, y)) := by
          rw [Finset.sum_mul]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1, mul_one]

lemma pr_flip (v : X × Y → ℂ) (r : Bool) (i : Y) (p : X × X) (j : Y) : pr2 v (!r) (i, (p, j)) = pr2 v r (j, (p, i)) := by
  cases r <;> simp [pr2]

lemma pr_B {v : X × Y → ℂ} (h : nsq v = 1) (r : Bool) : traceLeft (marginalRB (ou (pr2 v r) (pr2 v r))) = traceLeft (ou v v) := by
  rw [← pr_R h (!r)]
  ext i j
  simp only [marginalRB, idTensorSuperop, traceLeft, traceRight, ou, of_apply]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [pr_flip]
  exact Finset.sum_comm

lemma pr_A (v : X × Y → ℂ) (r : Bool) : traceLeft (marginalRA (ou (pr2 v r) (pr2 v r))) =
    traceLeft (marginalRA (ou (pr2 v false) (pr2 v false))) := by
  cases r
  · rfl
  · have : ∀ i p j, pr2 v true (i, (p, j)) = pr2 v false (j, (p, i)) := fun i p j => pr_flip v false i p j
    ext i j
    simp only [marginalRA, idTensorSuperop, traceLeft, traceRight, ou, of_apply, this]
    exact Finset.sum_comm

lemma pr_state {psi : EuclideanSpace ℂ (X × Y)} (h : IsState psi) (r : Bool) : IsState (pairedSource psi r) := by
  apply state_of
  have h1 := nsq_state h
  have e : (fun i => pairedSource psi r i) = pr2 (fun i => psi i) r := rfl
  rw [e]
  have h2 := nsq_dot (pr2 (fun i => psi i) r)
  have h3 := congrArg Matrix.trace (pr_R h1 r)
  have h4 := nsq_c h1
  have : (nsq (pr2 (fun i => psi i) r) : ℂ) = 1 := by
    rw [← h2]
    calc _ = (traceRight (ou (pr2 (fun i => psi i) r) (pr2 (fun i => psi i) r))).trace := by
          simp only [dotProduct, Pi.star_apply, trace, diag_apply, traceRight, ou, of_apply, RCLike.star_def]
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by
          rw [h3, ← h4]; simp only [trace, diag_apply, traceLeft, ou, of_apply]; exact Finset.sum_comm
  exact_mod_cast this
end rc

section good
open Matrix hiding swap
variable {R : Type*} [Fintype R] [DecidableEq R] {a1 a2 d : ℕ}

lemma dev_cont (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) {M : Matrix (R × Fin d) (R × Fin d) ℂ} (hM : M.IsHermitian) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M U := by
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => secL f (twoCopy (U : Matrix _ _ ℂ) (M0 M)) :=
    (LinearMap.toContinuousLinearMap (secL f)).continuous.comp (tc_cont _)
  have he : (fun U : Matrix.unitaryGroup (Fin d) ℂ => dev f M U) =
      fun U : Matrix.unitaryGroup (Fin d) ℂ => (secL f (twoCopy (U : Matrix _ _ ℂ) (M0 M))).re - hs (traceRight M) / a2 :=
    funext fun U => dec_id f h1 h2 hM _ (mem_unitaryGroup_iff'.1 U.2)
  rw [he]; fun_prop

/-- two decoupling conditions hold simultaneously with high Haar probability -/
lemma good_set (f : Fin a1 × Fin a2 ≃ Fin d) (h1 : 0 < a1) (h2 : 0 < a2) (M : Bool → Matrix (R × Fin d) (R × Fin d) ℂ)
    (hM : ∀ r, (M r).IsHermitian) {K η : ℝ} (hK : 0 < K) (hη : 0 < η) (hb : ∀ r, hs (M r) / a1 ≤ K) :
    ∃ G : Set (Matrix.unitaryGroup (Fin d) ℂ), MeasurableSet G ∧ ENNReal.ofReal (1 - η) ≤ Schur.unitaryHaar d G ∧
      ∀ U ∈ G, ∀ r, dev f (M r) U ≤ 2 * K / η := by
  set t := 2 * K / η with ht
  have ht0 : 0 < t := by positivity
  have hm : ∀ r, MeasurableSet {U : Matrix.unitaryGroup (Fin d) ℂ | t < dev f (M r) U} := fun r =>
    (isOpen_lt continuous_const (dev_cont f h1 h2 (hM r))).measurableSet
  have hp : ∀ r, (Schur.unitaryHaar d).real {U : Matrix.unitaryGroup (Fin d) ℂ | t < dev f (M r) U} ≤ η / 2 := by
    intro r
    obtain ⟨hi, hbd⟩ := dec_haar f h1 h2 (hM r)
    have m := mul_meas_ge_le_integral_of_nonneg (μ := Schur.unitaryHaar d) (Filter.Eventually.of_forall fun U : Matrix.unitaryGroup (Fin d) ℂ => (hs_nonneg _ : 0 ≤ dev f (M r) U)) hi t
    have m2 : (Schur.unitaryHaar d).real {U : Matrix.unitaryGroup (Fin d) ℂ | t < dev f (M r) U} ≤
        (Schur.unitaryHaar d).real {U : Matrix.unitaryGroup (Fin d) ℂ | t ≤ dev f (M r) U} :=
      measureReal_mono (fun U hU => (show t < _ from hU).le)
    have m3 : t * (Schur.unitaryHaar d).real {U : Matrix.unitaryGroup (Fin d) ℂ | t < dev f (M r) U} ≤ K :=
      (mul_le_mul_of_nonneg_left m2 ht0.le).trans (m.trans (hbd.trans (hb r)))
    have : t * (η / 2) = K := by rw [ht]; field_simp
    rw [← this] at m3
    exact le_of_mul_le_mul_left m3 ht0
  refine ⟨({U | t < dev f (M true) U} ∪ {U | t < dev f (M false) U})ᶜ, ((hm _).union (hm _)).compl, ?_, ?_⟩
  · have hu := measureReal_union_le (μ := Schur.unitaryHaar d) {U : Matrix.unitaryGroup (Fin d) ℂ | t < dev f (M true) U} {U | t < dev f (M false) U}
    have hc := probReal_compl_eq_one_sub (μ := Schur.unitaryHaar d) ((hm true).union (hm false))
    have a := hp true; have b := hp false
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Schur.unitaryHaar d) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ (Schur.unitaryHaar d).real _
    rw [hc]; linarith
  · intro U hU r
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hU
    cases r
    · exact hU.2
    · exact hU.1
end good
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section ob
open Matrix hiding swap
variable {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

/-- `S * Sᴴ ≤ lam` as a quadratic form -/
def OB (lam : ℝ) (S : Matrix X Y ℂ) : Prop := ∀ x, nsq (Sᴴ *ᵥ x) ≤ lam * nsq x

lemma OB.right {lam : ℝ} {S : Matrix X Y ℂ} (h : OB lam S) {Q : Matrix Y Z ℂ} (hQ : Con Q) : OB lam (S * Q) := by
  intro x; rw [conjTranspose_mul, ← mulVec_mulVec]; exact (hQ.star _).trans (h x)

lemma OB.left {lam : ℝ} (hl : 0 ≤ lam) {S : Matrix X Y ℂ} (h : OB lam S) {Q : Matrix Z X ℂ} (hQ : Con Q) : OB lam (Q * S) := by
  intro x; rw [conjTranspose_mul, ← mulVec_mulVec]
  exact (h _).trans (mul_le_mul_of_nonneg_left (hQ.star x) hl)

lemma OB.hs_mul {lam : ℝ} {S : Matrix X Y ℂ} (h : OB lam S) (T : Matrix X Z ℂ) : hs (Sᴴ * T) ≤ lam * hs T := by
  unfold hs
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖T i j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h (fun i => T i j)

lemma OB.pur {lam : ℝ} {S : Matrix X Y ℂ} (h : OB lam S) : hs (S * Sᴴ) ≤ lam * hs S := by
  rw [hs_swap]; exact h.hs_mul S

lemma OB.smul {lam : ℝ} {S : Matrix X Y ℂ} (h : OB lam S) (c : ℂ) : OB (‖c‖ ^ 2 * lam) (c • S) := by
  intro x
  rw [conjTranspose_smul, smul_mulVec, nsq_smul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (by positivity)

lemma OB.mono {lam lam' : ℝ} {S : Matrix X Y ℂ} (h : OB lam S) (hl : lam ≤ lam') : OB lam' S := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hl (nsq_nonneg x))

lemma con_kr {X' Y' : Type*} [Fintype X'] [Fintype Y'] {K : Matrix X' X ℂ} {L : Matrix Y' Y ℂ} (hK : Con K) (hL : Con L) :
    Con (Matrix.kronecker K L) := by
  classical
  have e : Matrix.kronecker K L = Matrix.kronecker K (1 : Matrix Y' Y' ℂ) * Matrix.kronecker (1 : Matrix X X ℂ) L := by
    simp only [kronecker]; rw [← mul_kronecker_mul]; simp
  rw [e]
  refine Con.mul ?_ ?_
  · intro v
    simp only [nsq, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => ‖v (x, y)‖ ^ 2)]
    refine Finset.sum_le_sum fun y _ => ?_
    refine le_trans (le_of_eq ?_) (hK fun x => v (x, y))
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, Matrix.one_apply]
  · intro v
    simp only [nsq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => ?_
    refine le_trans (le_of_eq ?_) (hL fun y => v (x, y))
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, Matrix.one_apply]

variable [DecidableEq X]

lemma diag_quad (V : Matrix X X ℂ) (hV : V * Vᴴ = 1) (d : X → ℝ) (S : Matrix X Y ℂ) (h : S * Sᴴ = V * diagonal (fun i => (d i : ℂ)) * Vᴴ)
    {lam : ℝ} (hd : ∀ i, d i ≤ lam) : OB lam S := by
  intro x
  have h1 : (nsq (Sᴴ *ᵥ x) : ℂ) = ∑ i, (d i : ℂ) * (‖(Vᴴ *ᵥ x) i‖ ^ 2 : ℝ) := by
    rw [← nsq_dot, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec]
    have : star x ᵥ* V = star (Vᴴ *ᵥ x) := by rw [star_mulVec, conjTranspose_conjTranspose]
    rw [this]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [← Complex.mul_conj']; ring
  have h2 : nsq (Sᴴ *ᵥ x) = ∑ i, d i * ‖(Vᴴ *ᵥ x) i‖ ^ 2 := by exact_mod_cast h1
  have h3 : nsq (Vᴴ *ᵥ x) ≤ nsq x := con_of_iso (K := Vᴴ) (by rw [conjTranspose_conjTranspose]; exact hV) x
  by_cases hl : 0 ≤ lam
  · rw [h2]
    calc _ ≤ ∑ i, lam * ‖(Vᴴ *ᵥ x) i‖ ^ 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (by positivity)
      _ = lam * nsq (Vᴴ *ᵥ x) := by rw [← Finset.mul_sum]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hl
  · have h4 : nsq (Vᴴ *ᵥ x) = nsq x := by
      have h5 : nsq (V *ᵥ (Vᴴ *ᵥ x)) ≤ nsq (Vᴴ *ᵥ x) := con_of_iso (K := V) (mul_eq_one_comm.1 hV) _
      rw [mulVec_mulVec, hV, one_mulVec] at h5; exact le_antisymm h3 h5
    rw [h2, ← h4]
    unfold nsq; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (by positivity)

/-- spectral cut -/
lemma cut (S : Matrix X Y ℂ) (hS : hs S ≤ 1) {μ : ℝ} (hμ : 0 < μ) :
    ∃ Q : Matrix X X ℂ, Qᴴ = Q ∧ Q * Q = Q ∧ hs Q ≤ 1 / μ ∧ OB μ ((1 - Q) * S) ∧
      ∀ d : ℕ, hs Q ≤ d → ∃ J : Matrix (Fin d) X ℂ, Jᴴ * J = Q := by
  classical
  have hP := psd_self S
  have hH := hP.1
  let V : Matrix X X ℂ := hH.eigenvectorUnitary
  let e : X → ℝ := hH.eigenvalues
  have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hV2 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have hsp : S * Sᴴ = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have he : ∀ i, 0 ≤ e i := hP.eigenvalues_nonneg
  let D : (X → ℝ) → Matrix X X ℂ := fun f => V * diagonal (fun i => (f i : ℂ)) * Vᴴ
  have D1 : ∀ f g : X → ℝ, D f * D g = D (fun i => f i * g i) := by
    intro f g
    calc _ = V * (diagonal (fun i => (f i : ℂ)) * ((Vᴴ * V) * diagonal (fun i => (g i : ℂ)))) * Vᴴ := by simp only [D, Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.one_mul, diagonal_mul_diagonal]; simp only [D]; push_cast; rfl
  have D2 : ∀ f : X → ℝ, (D f)ᴴ = D f := by
    intro f
    have : star (fun i => (f i : ℂ)) = fun i => (f i : ℂ) := by ext i; simp
    simp only [D, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc, this]
  have D3 : ∀ f : X → ℝ, (D f).trace = ∑ i, (f i : ℂ) := by
    intro f
    simp only [D]; rw [trace_mul_comm, ← Matrix.mul_assoc, hV1, Matrix.one_mul, trace_diagonal]
  have D4 : D (fun _ => 1) = 1 := by
    simp only [D, Complex.ofReal_one, diagonal_one, Matrix.mul_one]; exact hV2
  let g : X → ℝ := fun i => if μ ≤ e i then 1 else 0
  have gg : (fun i => g i * g i) = g := by ext i; simp only [g]; split_ifs <;> simp
  have hQ : hs (D g) = ∑ i, g i := by
    have := hs_eq (D g)
    rw [D2, D1, gg, D3] at this
    exact_mod_cast this.symm
  have hsum : ∑ i, e i ≤ 1 := by
    have h1 := trx S
    rw [hsp] at h1
    have h2 := D3 e
    simp only [D] at h2
    rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re] at h1
    linarith
  have h1Q : 1 - D g = D (fun i => 1 - g i) := by
    have h0 : (diagonal (fun _ : X => ((1 : ℝ) : ℂ)) - diagonal (fun i => (g i : ℂ)) : Matrix X X ℂ) = diagonal (fun i => ((1 - g i : ℝ) : ℂ)) := by
      rw [diagonal_sub]; congr 1; ext i; push_cast; rfl
    rw [← D4]
    simp only [D]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, h0]
  refine ⟨D g, D2 g, by rw [D1, gg], ?_, ?_, ?_⟩
  · rw [hQ, le_div_iff₀ hμ, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    simp only [g]; split_ifs with h
    · linarith
    · simpa using he i
  · refine diag_quad V hV2 (fun i => (1 - g i) * e i * (1 - g i)) _ ?_ ?_
    · rw [h1Q, conjTranspose_mul, D2]
      calc _ = D (fun i => 1 - g i) * (S * Sᴴ) * D (fun i => 1 - g i) := by simp only [Matrix.mul_assoc]
        _ = D (fun i => 1 - g i) * D e * D (fun i => 1 - g i) := by rw [hsp]
        _ = _ := by rw [D1, D1]
    · intro i
      simp only [g]; split_ifs with h
      · simpa using hμ.le
      · push Not at h; simpa using h.le
  · intro d hd
    let T := {i : X // μ ≤ e i}
    have hc : Fintype.card T ≤ Fintype.card (Fin d) := by
      have : hs (D g) = Fintype.card T := by
        rw [hQ]; simp only [g]; rw [Finset.sum_boole, Fintype.card_subtype]
      rw [this] at hd; simpa using (by exact_mod_cast hd : Fintype.card T ≤ d)
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
    let E : Matrix (Fin d) X ℂ := Matrix.of fun k z => if h : μ ≤ e z then (if k = j ⟨z, h⟩ then 1 else 0) else 0
    have hE : Eᴴ * E = diagonal (fun z => (g z : ℂ)) := by
      ext z z'
      simp only [Matrix.mul_apply, conjTranspose_apply, E, of_apply, diagonal_apply, g]
      by_cases h1 : μ ≤ e z
      · by_cases h2 : μ ≤ e z'
        · simp only [h1, h2, dif_pos, if_true]
          by_cases h3 : z = z'
          · subst h3; simp
          · have : j ⟨z, h1⟩ ≠ j ⟨z', h2⟩ := fun h => h3 (congrArg Subtype.val (j.injective h))
            simp [h3]; exact fun h => h3 (congrArg Subtype.val h).symm
        · have : z ≠ z' := by rintro rfl; exact h2 h1
          simp [h2, this]
      · simp [h1]
    refine ⟨E * Vᴴ, ?_⟩
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [D]
    rw [← hE]; simp only [Matrix.mul_assoc]
end ob

section app
lemma hs_star {X Y : Type*} [Fintype X] [Fintype Y] (T : Matrix X Y ℂ) : hs Tᴴ = hs T := by
  simp only [hs, Matrix.conjTranspose_apply, norm_star]; exact Finset.sum_comm

open Matrix hiding swap
variable {R A B A' B' A'' B'' : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype A''] [Fintype B'']

/-- local operators on Alice's and Bob's registers -/
def ap2 (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u : R × (A × B) → ℂ) : R × (A' × B') → ℂ :=
  fun x => (Matrix.kronecker K L *ᵥ fun y => u (x.1, y)) x.2

lemma ap2_wR (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u : R × (A × B) → ℂ) : wR (ap2 K L u) = wR u * (Matrix.kronecker K L)ᵀ := by
  ext r x
  simp only [wR, ap2, of_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma ap2_wA [DecidableEq R] (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u : R × (A × B) → ℂ) :
    wA (ap2 K L u) = K * wA u * (Matrix.kronecker (1 : Matrix R R ℂ) L)ᵀ := by
  ext a ⟨r, b⟩
  simp only [wA, ap2, of_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ap2_wB [DecidableEq R] (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u : R × (A × B) → ℂ) :
    wB (ap2 K L u) = L * wB u * (Matrix.kronecker (1 : Matrix R R ℂ) K)ᵀ := by
  ext a ⟨r, b⟩
  simp only [wB, ap2, of_apply, Matrix.mul_apply, transpose_apply, mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma nsq_slice {X Y : Type*} [Fintype X] [Fintype Y] (u : X × Y → ℂ) : nsq u = ∑ x, nsq (fun y => u (x, y)) := by
  simp only [nsq]; rw [Fintype.sum_prod_type]

lemma ap2_con {K : Matrix A' A ℂ} {L : Matrix B' B ℂ} (hK : Con K) (hL : Con L) (u : R × (A × B) → ℂ) : nsq (ap2 K L u) ≤ nsq u := by
  have h : ∀ r, nsq (Matrix.kronecker K L *ᵥ fun y => u (r, y)) ≤ nsq (fun y => u (r, y)) := fun r => con_kr hK hL (fun y => u (r, y))
  rw [nsq_slice u, nsq_slice (ap2 K L u)]
  exact Finset.sum_le_sum fun r _ => h r

lemma ap2_mul (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (K' : Matrix A'' A' ℂ) (L' : Matrix B'' B' ℂ) (u : R × (A × B) → ℂ) :
    ap2 K' L' (ap2 K L u) = ap2 (K' * K) (L' * L) u := by
  ext ⟨r, x⟩
  have : Matrix.kronecker (K' * K) (L' * L) = Matrix.kronecker K' L' * Matrix.kronecker K L := mul_kronecker_mul _ _ _ _
  simp only [ap2, this, ← mulVec_mulVec]

lemma ap2_one [DecidableEq A] [DecidableEq B] (u : R × (A × B) → ℂ) : ap2 (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) u = u := by
  ext ⟨r, x⟩
  simp [ap2, kronecker]

lemma ap2_sub (K : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u v : R × (A × B) → ℂ) : ap2 K L (u - v) = ap2 K L u - ap2 K L v := by
  ext ⟨r, x⟩
  exact congrFun (mulVec_sub (Matrix.kronecker K L) (fun y => u (r, y)) (fun y => v (r, y))) x

lemma ap2_iso [DecidableEq A] [DecidableEq B] {K : Matrix A' A ℂ} {L : Matrix B' B ℂ} (hK : Kᴴ * K = 1) (hL : Lᴴ * L = 1)
    [DecidableEq A'] [DecidableEq B'] (u : R × (A × B) → ℂ) : nsq (ap2 K L u) = nsq u := by
  refine le_antisymm (ap2_con (con_of_iso hK) (con_of_iso hL) u) ?_
  have h := ap2_con (con_of_iso hK).star (con_of_iso hL).star (ap2 K L u)
  rwa [ap2_mul, hK, hL, ap2_one] at h

lemma ou_sub_le {X : Type*} [Fintype X] [DecidableEq X] {a b : X → ℂ} (ha : nsq a ≤ 1) (hb : nsq b ≤ 1) :
    traceNorm (ou a a - ou b b) ≤ 2 * nm (a - b) := by
  have e : ou a a - ou b b = ou a (a - b) + ou (a - b) b := by
    ext i j; simp only [ou, Matrix.sub_apply, Matrix.add_apply, Pi.sub_apply, map_sub]; ring
  rw [e]
  have h1 := tn_ou a (a - b)
  have h2 := tn_ou (a - b) b
  have h3 : √(nsq a * nsq (a - b)) ≤ nm (a - b) := Real.sqrt_le_sqrt (by nlinarith [nsq_nonneg (a - b)])
  have h4 : √(nsq (a - b) * nsq b) ≤ nm (a - b) := Real.sqrt_le_sqrt (by nlinarith [nsq_nonneg (a - b)])
  linarith [tn_add (ou a (a - b)) (ou (a - b) b)]
end app
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section ep
open Matrix hiding swap
variable {R M K : Type*} [Fintype R] [Fintype M] [Fintype K] {l : ℕ}

lemma sqrt_inv_sq (l : ℕ) : ‖((√l : ℝ) : ℂ)⁻¹‖ ^ 2 = (l:ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg l)]

/-- partial overlap with the maximally entangled vector -/
def epc (f : (Fin l × M) × (Fin l × K) → ℂ) : M × K → ℂ := fun x => ((√l)⁻¹ : ℂ) * ∑ i, f ((i, x.1), (i, x.2))

/-- append the maximally entangled vector -/
def epa (l : ℕ) (g : M × K → ℂ) : (Fin l × M) × (Fin l × K) → ℂ := fun x => if x.1.1 = x.2.1 then ((√l)⁻¹ : ℂ) * g (x.1.2, x.2.2) else 0

/-- the same maps next to a reference -/
def sg (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) : R × (M × K) → ℂ := fun x => epc (fun y => ψ (x.1, y)) x.2
def pa (l : ℕ) (σ : R × (M × K) → ℂ) : R × ((Fin l × M) × (Fin l × K)) → ℂ := fun x => epa l (fun y => σ (x.1, y)) x.2

lemma cs_epr (hl : 0 < l) (g : Fin l → ℂ) : ‖((√l)⁻¹ : ℂ) * ∑ i, g i‖ ^ 2 ≤ ∑ i, ‖g i‖ ^ 2 := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  rw [norm_mul, mul_pow, sqrt_inv_sq]
  have h1 : ‖∑ i, g i‖ ^ 2 ≤ (∑ i, ‖g i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l))) (f := fun i => ‖g i‖)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [inv_mul_le_iff₀ hl']; exact h1.trans h2

lemma diag_le (z : (Fin l × M) × (Fin l × K) → ℝ) (hz : ∀ x, 0 ≤ z x) :
    ∑ m, ∑ k, ∑ i, z ((i, m), (i, k)) ≤ ∑ x, z x := by
  calc _ ≤ ∑ m, ∑ k, ∑ i, ∑ j, z ((i, m), (j, k)) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun j => z ((i, m), (j, k))) (fun j _ => hz _) (Finset.mem_univ i)
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        have : ∀ m, ∑ k, ∑ i, ∑ j, z ((i, m), (j, k)) = ∑ i, ∑ j, ∑ k, z ((i, m), (j, k)) := fun m => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        exact (Finset.sum_congr rfl fun m _ => this m).trans Finset.sum_comm

lemma comm3 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (g : X → Y → Z → ℝ) : ∑ x, ∑ y, ∑ z, g x y z = ∑ z, ∑ x, ∑ y, g x y z :=
  (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm

lemma diag_le2 (z : Fin l → R × (Fin l × K) → ℂ) : ∑ i, ∑ r, ∑ k, ‖z i (r, (i, k))‖ ^ 2 ≤ ∑ i, nsq (z i) := by
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [nsq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ => ?_
  exact Finset.single_le_sum (f := fun j => ∑ k, ‖z i (r, (j, k))‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

lemma epc_con (hl : 0 < l) (f : (Fin l × M) × (Fin l × K) → ℂ) : nsq (epc f) ≤ nsq f := by
  unfold nsq
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => cs_epr hl fun i => f ((i, m), (i, k))).trans
    (diag_le (fun x => ‖f x‖ ^ 2) fun x => by positivity)

lemma epa_nsq (hl : 0 < l) (g : M × K → ℂ) : nsq (epa l g) = nsq g := by
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have h : ∀ i m j k, ‖epa l g ((i, m), (j, k))‖ ^ 2 = if i = j then (l:ℝ)⁻¹ * ‖g (m, k)‖ ^ 2 else 0 := by
    intro i m j k; simp only [epa]; split_ifs
    · rw [norm_mul, mul_pow, sqrt_inv_sq]
    · simp
  simp only [nsq, Fintype.sum_prod_type, h]
  have h2 : ∀ (i : Fin l) (m : M), ∑ j, ∑ k, (if i = j then (l:ℝ)⁻¹ * ‖g (m, k)‖ ^ 2 else 0) = (l:ℝ)⁻¹ * ∑ k, ‖g (m, k)‖ ^ 2 := by
    intro i m
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

lemma epa_dot (g : M × K → ℂ) (f : (Fin l × M) × (Fin l × K) → ℂ) : star (epa l g) ⬝ᵥ f = star g ⬝ᵥ epc f := by
  simp only [dotProduct, Pi.star_apply, epa, epc, Fintype.sum_prod_type, RCLike.star_def, apply_ite conj, map_zero, ite_mul, zero_mul, map_mul,
    map_inv₀, Complex.conj_ofReal]
  have h : ∀ (i : Fin l) (m : M), ∑ j, ∑ k, (if i = j then ((√l)⁻¹ : ℂ) * conj (g (m, k)) * f ((i, m), (j, k)) else 0) =
      ∑ k, ((√l)⁻¹ : ℂ) * conj (g (m, k)) * f ((i, m), (i, k)) := by
    intro i m
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma epc_epa (hl : 0 < l) (g : M × K → ℂ) : epc (epa l g) = g := by
  have ha : ((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ) = (l : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  ext ⟨m, k⟩
  simp only [epc, epa, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ = (((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ)) * l * g (m, k) := by ring
    _ = _ := by rw [ha]; field_simp

lemma sg_con (hl : 0 < l) (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) : nsq (sg ψ) ≤ nsq ψ := by
  have h : ∀ r, nsq (epc (fun y => ψ (r, y))) ≤ nsq (fun y => ψ (r, y)) := fun r => epc_con hl (fun y => ψ (r, y))
  rw [nsq_slice ψ, nsq_slice (sg ψ)]
  exact Finset.sum_le_sum fun r _ => h r

lemma pa_nsq (hl : 0 < l) (σ : R × (M × K) → ℂ) : nsq (pa l σ) = nsq σ := by
  have h : ∀ r, nsq (epa l (fun y => σ (r, y))) = nsq (fun y => σ (r, y)) := fun r => epa_nsq hl (fun y => σ (r, y))
  rw [nsq_slice σ, nsq_slice (pa l σ)]
  exact Finset.sum_congr rfl fun r _ => h r

lemma dot_slice {X Y : Type*} [Fintype X] [Fintype Y] (u v : X × Y → ℂ) : star u ⬝ᵥ v = ∑ x, star (fun y => u (x, y)) ⬝ᵥ (fun y => v (x, y)) := by
  simp only [dotProduct]; rw [Fintype.sum_prod_type]; rfl

lemma pa_dot (σ : R × (M × K) → ℂ) (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) : star (pa l σ) ⬝ᵥ ψ = star σ ⬝ᵥ sg ψ := by
  have h : ∀ r, star (epa l (fun y => σ (r, y))) ⬝ᵥ (fun y => ψ (r, y)) = star (fun y => σ (r, y)) ⬝ᵥ epc (fun y => ψ (r, y)) :=
    fun r => epa_dot (fun y => σ (r, y)) (fun y => ψ (r, y))
  rw [dot_slice σ, dot_slice (pa l σ)]
  exact Finset.sum_congr rfl fun r _ => h r

/-- distance to the product with the maximally entangled vector -/
lemma pa_dist (hl : 0 < l) (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) : nsq (pa l (sg ψ) - ψ) = nsq ψ - nsq (sg ψ) := by
  have h := nsq_add (pa l (sg ψ)) (-ψ)
  rw [nsq_neg, pa_nsq hl, dotProduct_neg, pa_dot, nsq_dot, Complex.neg_re, Complex.ofReal_re, ← sub_eq_add_neg] at h
  linarith

lemma sg_wR (hl : 0 < l) {lam : ℝ} {ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ} (h : OB lam (wR ψ)) : OB lam (wR (sg ψ)) := by
  intro x
  refine le_trans (le_trans (le_of_eq ?_) (epc_con hl ((wR ψ)ᴴ *ᵥ x))) (h x)
  congr 1; ext ⟨m, k⟩
  simp only [mulVec, dotProduct, conjTranspose_apply, wR, of_apply, sg, epc, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma sg_wA (hl : 0 < l) {lam : ℝ} {ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ} (h : OB lam (wA ψ)) : OB (lam * l) (wA (sg ψ)) := by
  classical
  intro x
  let xh : Fin l → Fin l × M → ℂ := fun i y => if y.1 = i then x y.2 else 0
  have hx : ∀ i, nsq (xh i) = nsq x := by
    intro i
    simp only [nsq, xh, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [apply_ite]
  have e : ∀ (r : R) (k : K), ((wA (sg ψ))ᴴ *ᵥ x) (r, k) = ((√l)⁻¹ : ℂ) * ∑ i, ((wA ψ)ᴴ *ᵥ xh i) (r, (i, k)) := by
    intro r k
    simp only [mulVec, dotProduct, conjTranspose_apply, wA, of_apply, sg, epc, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum,
      Finset.mul_sum, Finset.sum_mul, xh, Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp; ring
  have s1 : nsq ((wA (sg ψ))ᴴ *ᵥ x) = ∑ r, ∑ k, ‖((√l)⁻¹ : ℂ) * ∑ i, ((wA ψ)ᴴ *ᵥ xh i) (r, (i, k))‖ ^ 2 := by
    unfold nsq; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by rw [e]
  have s2 : ∑ r, ∑ k, ‖((√l)⁻¹ : ℂ) * ∑ i, ((wA ψ)ᴴ *ᵥ xh i) (r, (i, k))‖ ^ 2 ≤ ∑ r, ∑ k, ∑ i, ‖((wA ψ)ᴴ *ᵥ xh i) (r, (i, k))‖ ^ 2 :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => cs_epr hl (fun i => ((wA ψ)ᴴ *ᵥ xh i) (r, (i, k)))
  have s3 := comm3 (fun (r : R) (k : K) (i : Fin l) => ‖((wA ψ)ᴴ *ᵥ xh i) (r, (i, k))‖ ^ 2)
  have s4 := diag_le2 (fun i => (wA ψ)ᴴ *ᵥ xh i)
  have s5 : ∑ i, nsq ((wA ψ)ᴴ *ᵥ xh i) ≤ ∑ i : Fin l, lam * nsq x := Finset.sum_le_sum fun i _ => by rw [← hx i]; exact h (xh i)
  have s6 : ∑ i : Fin l, lam * nsq x = lam * l * nsq x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [s1, ← s6]
  exact s2.trans ((le_of_eq s3).trans (s4.trans s5))

lemma pa_wA (hl : 0 < l) {μ : ℝ} {y : R × (M × K) → ℂ} (h : OB μ (wA y)) : OB (μ / l) (wA (pa l y)) := by
  intro x
  have e : ∀ r (j : Fin l) (k : K), ((wA (pa l y))ᴴ *ᵥ x) (r, (j, k)) = ((√l)⁻¹ : ℂ) * ((wA y)ᴴ *ᵥ fun m => x (j, m)) (r, k) := by
    intro r j k
    simp only [mulVec, dotProduct, conjTranspose_apply, wA, of_apply, pa, epa, RCLike.star_def, apply_ite conj, map_mul, map_inv₀, Complex.conj_ofReal,
      map_zero, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp; ring
  calc nsq ((wA (pa l y))ᴴ *ᵥ x) = ∑ j : Fin l, (l:ℝ)⁻¹ * nsq ((wA y)ᴴ *ᵥ fun m => x (j, m)) := by
        simp only [nsq, Fintype.sum_prod_type, e, norm_mul, mul_pow, sqrt_inv_sq, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ j : Fin l, (l:ℝ)⁻¹ * (μ * nsq fun m => x (j, m)) := Finset.sum_le_sum fun j _ => by gcongr; exact h _
    _ = μ / l * nsq x := by
        rw [nsq_slice x, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

lemma dot_wA {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] (a b : R × (A × B) → ℂ) : star a ⬝ᵥ b = ((wA a)ᴴ * wA b).trace := by
  simp only [dotProduct, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, wA, of_apply, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_comm

set_option maxHeartbeats 1000000 in
/-- the discarded small eigenvalues carry little weight -/
lemma loss [DecidableEq R] [DecidableEq M] [DecidableEq K] (hl : 0 < l) (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) (hψ : nsq ψ ≤ 1) {ε μ r : ℝ} (hε : 1 - ε ≤ nsq (sg ψ))
    (P : Matrix (Fin l × M) (Fin l × M) ℂ) (hP : Pᴴ = P) (hr : hs P ≤ r) (hPψ : P * wA ψ = wA ψ) (hμ : 0 ≤ μ)
    (Q : Matrix M M ℂ) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (h : OB μ ((1 - Q) * wA (sg ψ))) :
    nsq (sg ψ - ap2 Q 1 (sg ψ)) ≤ √(μ / l * r) + √ε := by
  set σ := sg ψ with hσ
  set y := σ - ap2 Q (1 : Matrix K K ℂ) σ with hy
  have wy : wA y = (1 - Q) * wA σ := by
    have h1 : wA (ap2 Q (1 : Matrix K K ℂ) σ) = Q * wA σ := by rw [ap2_wA]; simp [kronecker]
    have h2 : wA y = wA σ - wA (ap2 Q (1 : Matrix K K ℂ) σ) := rfl
    rw [h2, h1, Matrix.sub_mul, Matrix.one_mul]
  have hyy : star σ ⬝ᵥ y = (nsq y : ℂ) := by
    rw [← nsq_dot, dot_wA, dot_wA, wy, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hQ]
    congr 1
    have : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ]; simp
    calc _ = (wA σ)ᴴ * ((1 - Q) * (1 - Q)) * wA σ := by rw [this, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hσ1 : nsq σ ≤ 1 := (sg_con hl ψ).trans hψ
  have hcQ : Con (1 - Q) := by
    intro v
    have h1 := pythag hQ hQQ v
    have : (1 - Q) *ᵥ v = v - Q *ᵥ v := by rw [sub_mulVec, one_mulVec]
    rw [this]; linarith [nsq_nonneg (Q *ᵥ v)]
  have hy1 : nsq y ≤ 1 := by
    rw [← hs_wA, wy]; exact (hs_con hcQ _).trans (by rw [hs_wA]; exact hσ1)
  have f1 : star (pa l σ) ⬝ᵥ pa l y = (nsq y : ℂ) := by
    rw [pa_dot]
    have : sg (pa l y) = y := by ext ⟨r, x⟩; exact congrFun (epc_epa hl (fun z => y (r, z))) x
    rw [this, hyy]
  have f2 : star (pa l σ) ⬝ᵥ pa l y = star (pa l σ - ψ) ⬝ᵥ pa l y + star ψ ⬝ᵥ (fun x => (P * wA (pa l y)) x.2.1 (x.1, x.2.2)) := by
    have key : star ψ ⬝ᵥ pa l y = star ψ ⬝ᵥ (fun x => (P * wA (pa l y)) x.2.1 (x.1, x.2.2)) := by
      have k2 : wA (fun x : R × ((Fin l × M) × (Fin l × K)) => (P * wA (pa l y)) x.2.1 (x.1, x.2.2)) = P * wA (pa l y) := rfl
      rw [dot_wA, dot_wA, k2, ← Matrix.mul_assoc]
      congr 2
      have := congrArg Matrix.conjTranspose hPψ
      rw [conjTranspose_mul, hP] at this; exact this.symm
    rw [← key, star_sub, sub_dotProduct]; ring
  have n1 : nsq (fun x : R × ((Fin l × M) × (Fin l × K)) => (P * wA (pa l y)) x.2.1 (x.1, x.2.2)) ≤ μ / l * r := by
    rw [← hs_wA]
    have k2 : wA (fun x : R × ((Fin l × M) × (Fin l × K)) => (P * wA (pa l y)) x.2.1 (x.1, x.2.2)) = P * wA (pa l y) := rfl
    rw [k2]
    have hob : OB (μ / l) (wA (pa l y)) := pa_wA hl (by rw [wy]; exact h)
    have h1 : hs (P * wA (pa l y)) = hs ((wA (pa l y))ᴴ * P) := by
      have := hs_star (P * wA (pa l y))
      rw [conjTranspose_mul, hP] at this; exact this.symm
    rw [h1]
    exact (hob.hs_mul P).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have n2 : nsq (pa l σ - ψ) ≤ ε := by rw [hσ, pa_dist hl]; linarith
  have g1 : ‖star (pa l σ - ψ) ⬝ᵥ pa l y‖ ≤ √ε := by
    refine Real.le_sqrt_of_sq_le ((cs_dot _ _).trans ?_)
    rw [pa_nsq hl]; nlinarith [nsq_nonneg y, nsq_nonneg (pa l σ - ψ)]
  have g2 : ‖star ψ ⬝ᵥ (fun x => (P * wA (pa l y)) x.2.1 (x.1, x.2.2))‖ ≤ √(μ / l * r) := by
    refine Real.le_sqrt_of_sq_le ((cs_dot _ _).trans ?_)
    nlinarith [nsq_nonneg ψ, nsq_nonneg (fun x : R × ((Fin l × M) × (Fin l × K)) => (P * wA (pa l y)) x.2.1 (x.1, x.2.2))]
  have g3 : ‖(nsq y : ℂ)‖ = nsq y := by rw [Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg _)]
  rw [← g3, ← f1, f2]
  exact (norm_add_le _ _).trans (by linarith)

/-- exchange of the two senders -/
def flp {R A B : Type*} (u : R × (A × B) → ℂ) : R × (B × A) → ℂ := fun x => u (x.1, (x.2.2, x.2.1))

lemma nsq_flp {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] (u : R × (A × B) → ℂ) : nsq (flp u) = nsq u := by
  rw [← hs_wA, ← hs_wB]; rfl

lemma flp_sg (ψ : R × ((Fin l × M) × (Fin l × K)) → ℂ) : flp (sg ψ) = sg (flp ψ) := rfl

lemma flp_ap2 {A B A' B' : Type*} [Fintype A] [Fintype B] (P : Matrix A' A ℂ) (L : Matrix B' B ℂ) (u : R × (A × B) → ℂ) :
    flp (ap2 P L u) = ap2 L P (flp u) := by
  ext ⟨r, b, a⟩
  simp only [flp, ap2, mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end ep
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section lin
open Matrix hiding swap
variable {A B A' B' A'' B'' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype A''] [Fintype B'']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

lemma ch_app {Φ : Superop A B} (h : IsChannel Φ) : ∃ (m : ℕ) (E : Fin m → Matrix B A ℂ), (∑ j, (E j)ᴴ * E j = 1) ∧ (∀ M, Φ M = ∑ j, E j * M * (E j)ᴴ) ∧
    ∀ M x x', Φ M x x' = ∑ t : Fin m × (A × A), (E t.1 x t.2.1 * conj (E t.1 x' t.2.2)) * M t.2.1 t.2.2 := by
  obtain ⟨m, E, hE, h⟩ := h
  refine ⟨m, E, hE, h, fun M x x' => ?_⟩
  rw [h]
  simp only [krausApply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ch_swap {F : Superop A A'} {G : Superop B B'} (hF : IsChannel F) (hG : IsChannel G) (N : B → B → A → A → ℂ) (x x' y y') :
    F (fun a a' => G (fun b b' => N b b' a a') y y') x x' = G (fun b b' => F (N b b') x x') y y' := by
  obtain ⟨m, E, -, -, hE⟩ := ch_app hF
  obtain ⟨k, K, -, -, hK⟩ := ch_app hG
  refine (hE _ x x').trans (Eq.trans ?_ (hK _ y y').symm)
  have L : ∀ a a', G (fun b b' => N b b' a a') y y' = ∑ t : Fin k × (B × B), (K t.1 y t.2.1 * conj (K t.1 y' t.2.2)) * N t.2.1 t.2.2 a a' := fun a a' => hK _ y y'
  have M : ∀ b b', F (N b b') x x' = ∑ t : Fin m × (A × A), (E t.1 x t.2.1 * conj (E t.1 x' t.2.2)) * N b b' t.2.1 t.2.2 := fun b b' => hE _ x x'
  calc _ = ∑ t : Fin m × (A × A), ∑ s : Fin k × (B × B), (E t.1 x t.2.1 * conj (E t.1 x' t.2.2)) * ((K s.1 y s.2.1 * conj (K s.1 y' s.2.2)) * N s.2.1 s.2.2 t.2.1 t.2.2) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]; exact congrArg _ (L _ _)
    _ = ∑ s : Fin k × (B × B), ∑ t : Fin m × (A × A), (E t.1 x t.2.1 * conj (E t.1 x' t.2.2)) * ((K s.1 y s.2.1 * conj (K s.1 y' s.2.2)) * N s.2.1 s.2.2 t.2.1 t.2.2) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Eq.trans ?_ (congrArg (fun z => (K s.1 y s.2.1 * conj (K s.1 y' s.2.2)) * z) (M _ _)).symm
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring

lemma both_comp {F : Superop A' A''} {G : Superop A A'} {F' : Superop B' B''} {G' : Superop B B'} (hF : IsChannel F) (hG' : IsChannel G')
    (M : Matrix (A × B) (A × B) ℂ) : both (F ∘ G) (F' ∘ G') M = both F F' (both G G' M) := by
  classical
  ext ⟨x, y⟩ ⟨x', y'⟩
  have e1 : both (F ∘ G) (F' ∘ G') M (x, y) (x', y') =
      F' (fun b b' => G' (fun β β' => F (G (fun α α' => M (α, β) (α', β'))) x x') b b') y y' := rfl
  have e2 : both F F' (both G G' M) (x, y) (x', y') =
      F' (fun b b' => F (fun a a' => G' (fun β β' => G (fun α α' => M (α, β) (α', β')) a a') b b') x x') y y' := rfl
  rw [e1, e2]
  congr 1
  funext b b'
  exact (ch_swap hF hG' (fun β β' => G (fun α α' => M (α, β) (α', β'))) x x' b b').symm

lemma both_ch {F : Superop A A'} {G : Superop B B'} (hF : IsChannel F) (hG : IsChannel G) : IsChannel (both F G) :=
  ch_comp (ch_tensor hG) (ch_first hF)
end lin

section trI
open Matrix hiding swap
variable {R A B I J I' J' : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq I'] [DecidableEq J']

/-- isometry followed by discarding the first factor -/
def trI (W : Matrix (I × J) A ℂ) : Superop A J := fun M j j' => ∑ i, (W * M * Wᴴ) (i, j) (i, j')

lemma trI_ch {W : Matrix (I × J) A ℂ} (hW : Wᴴ * W = 1) : IsChannel (trI W) :=
  ch_comp (Φ := conjSuperop W) (Ψ := fun M : Matrix (I × J) (I × J) ℂ => (fun j j' => ∑ i, M (i, j) (i, j') : Matrix J J ℂ))
    (ch_comp ch_trR (ch_reindex (Equiv.prodComm I J))) (ch_conj hW)

lemma kv (W : Matrix (I × J) A ℂ) (V : Matrix (I' × J') B ℂ) (f : A × B → ℂ) (i j i' j') :
    (V *ᵥ fun b => (W *ᵥ fun a => f (a, b)) (i, j)) (i', j') = (Matrix.kronecker W V *ᵥ f) ((i, j), (i', j')) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker, kroneckerMap_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma both_tr (W : Matrix (I × J) A ℂ) (V : Matrix (I' × J') B ℂ) (f g : A × B → ℂ) :
    both (trI W) (trI V) (ou f g) = ∑ z : I × I', ou (fun x : J × J' => (Matrix.kronecker W V *ᵥ f) ((z.1, x.1), (z.2, x.2)))
      (fun x : J × J' => (Matrix.kronecker W V *ᵥ g) ((z.1, x.1), (z.2, x.2))) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have e1 : both (trI W) (trI V) (ou f g) (x, y) (x', y') =
      trI V (fun b b' => ∑ i, ou (fun b => (W *ᵥ fun a => f (a, b)) (i, x)) (fun b => (W *ᵥ fun a => g (a, b)) (i, x')) b b') y y' := by
    show trI V (fun b b' => trI W (ou (fun a => f (a, b)) (fun a => g (a, b'))) x x') y y' = _
    simp only [trI, ou_conj2]; rfl
  have e2 : (fun b b' => ∑ i, ou (fun b => (W *ᵥ fun a => f (a, b)) (i, x)) (fun b => (W *ᵥ fun a => g (a, b)) (i, x')) b b' : Matrix B B ℂ) =
      ∑ i, ou (fun b => (W *ᵥ fun a => f (a, b)) (i, x)) (fun b => (W *ᵥ fun a => g (a, b)) (i, x')) := by
    ext b b'; rw [Matrix.sum_apply]
  rw [e1, e2]
  simp only [trI, Matrix.mul_sum, Matrix.sum_mul, ou_conj2, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  simp only [ou, kv]

/-- discard both first factors next to the reference -/
def red (M : Matrix (R × ((I × J) × (I' × J'))) (R × ((I × J) × (I' × J'))) ℂ) : Matrix (R × (J × J')) (R × (J × J')) ℂ :=
  fun p q => ∑ z : I × I', M (p.1, ((z.1, p.2.1), (z.2, p.2.2))) (q.1, ((z.1, q.2.1), (z.2, q.2.2)))

lemma red_ch : IsChannel (red : Superop (R × ((I × J) × (I' × J'))) (R × (J × J'))) := by
  let e : R × ((I × J) × (I' × J')) ≃ (R × (J × J')) × (I × I') :=
    { toFun := fun p => ((p.1, (p.2.1.2, p.2.2.2)), (p.2.1.1, p.2.2.1))
      invFun := fun q => (q.1.1, ((q.2.1, q.1.2.1), (q.2.2, q.1.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ch_comp ch_trR (ch_reindex e)

lemma red_eq (W : Matrix (I × J) A ℂ) (V : Matrix (I' × J') B ℂ) (u : R × (A × B) → ℂ) :
    idTensorSuperop (both (trI W) (trI V)) (ou u u) = red (ou (ap2 W V u) (ap2 W V u)) := by
  ext ⟨r, x⟩ ⟨r', x'⟩
  have e1 : idTensorSuperop (both (trI W) (trI V)) (ou u u) (r, x) (r', x') =
      both (trI W) (trI V) (ou (fun y => u (r, y)) (fun y => u (r', y))) x x' := rfl
  rw [e1, both_tr, Matrix.sum_apply]; rfl

lemma red_pa {l : ℕ} (hl : 0 < l) (σ : R × (J × J') → ℂ) : red (ou (pa l σ) (pa l σ)) = ou σ σ := by
  have ha : ((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ) = (l : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  ext ⟨r, x⟩ ⟨r', x'⟩
  simp only [red, ou, pa, epa, Fintype.sum_prod_type]
  have h : ∀ i j : Fin l, (if i = j then ((√l)⁻¹ : ℂ) * σ (r, (x.1, x.2)) else 0) * conj (if i = j then ((√l)⁻¹ : ℂ) * σ (r', (x'.1, x'.2)) else 0) =
      if i = j then (l : ℂ)⁻¹ * (σ (r, x) * conj (σ (r', x'))) else 0 := by
    intro i j; split_ifs
    · rw [← ha]; simp only [map_mul, map_inv₀, Complex.conj_ofReal]; ring
    · simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
end trI

section fid
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B] {l m k : ℕ}

def ev (l : ℕ) : Fin l × Fin l → ℂ := fun i => if i.1 = i.2 then ((√l)⁻¹ : ℂ) else 0

lemma epr_ev (l : ℕ) : epr l = ou (ev l) (ev l) := by ext i j; exact epr_ou i j

lemma ev_dot (f : Fin l × Fin l → ℂ) : star (ev l) ⬝ᵥ f = ((√l)⁻¹ : ℂ) * ∑ i, f (i, i) := by
  simp only [dotProduct, Pi.star_apply, ev, RCLike.star_def, apply_ite conj, map_inv₀, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]

lemma ev_nsq (hl : 0 < l) : nsq (ev l) = 1 := by
  have ha : ((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ) = (l : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h := nsq_dot (ev l)
  rw [ev_dot] at h
  simp only [ev, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have h2 : ((√l)⁻¹ : ℂ) * (l * ((√l)⁻¹ : ℂ)) = 1 := by
    calc _ = l * (((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ)) := by ring
      _ = 1 := by rw [ha]; field_simp
  rw [h2] at h; exact_mod_cast h.symm

lemma ou_mulVec {X : Type*} [Fintype X] (e f : X → ℂ) : ou e e *ᵥ f = (star e ⬝ᵥ f) • e := by
  ext i
  simp only [mulVec, dotProduct, ou, Pi.smul_apply, smul_eq_mul, Pi.star_apply, RCLike.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ou_tr {X : Type*} [Fintype X] (e f : X → ℂ) : (ou e e * ou f f).trace = ((‖star e ⬝ᵥ f‖ ^ 2 : ℝ) : ℂ) := by
  rw [tr_K_ou, ou_mulVec, dotProduct_smul, smul_eq_mul]
  have : star f ⬝ᵥ e = conj (star e ⬝ᵥ f) := by
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, Complex.mul_conj']; push_cast; rfl

/-- overlap of the locally distilled state with the maximally entangled state -/
lemma fid_eq (E : Fin m → Matrix (Fin l) A ℂ) (F : Fin k → Matrix (Fin l) B ℂ) {EA : Superop A (Fin l)} {EB : Superop B (Fin l)}
    (hEA : IsChannel EA) (hEB : IsChannel EB)
    (hE : ∀ M, EA M = ∑ j, E j * M * (E j)ᴴ) (hF : ∀ M, EB M = ∑ j, F j * M * (F j)ᴴ) (u : R × (A × B) → ℂ) :
    (epr l * both EA EB (traceLeft (ou u u))).trace =
      (nsq (sg (ap2 (Matrix.of fun (p : Fin l × Fin m) a => E p.2 p.1 a) (Matrix.of fun (p : Fin l × Fin k) a => F p.2 p.1 a) u)) : ℂ) := by
  let W' : Matrix (Fin m × Fin l) A ℂ := Matrix.of fun p a => E p.1 p.2 a
  let V' : Matrix (Fin k × Fin l) B ℂ := Matrix.of fun p a => F p.1 p.2 a
  have h1 : EA = trI W' := by
    funext M; ext x x'; rw [hE, Matrix.sum_apply]; rfl
  have h2 : EB = trI V' := by
    funext M; ext x x'; rw [hF, Matrix.sum_apply]; rfl
  have h3 : traceLeft (ou u u) = ∑ r, ou (fun y => u (r, y)) (fun y => u (r, y)) := by
    ext x x'; rw [Matrix.sum_apply]; rfl
  rw [h3, ch_sum (both_ch hEA hEB), h1, h2, Matrix.mul_sum, trace_sum]
  simp only [both_tr, Matrix.mul_sum, trace_sum, epr_ev, ou_tr, ev_dot]
  rw [nsq_slice]
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold nsq
  push_cast
  rfl

lemma fid_ge (hl : 0 < l) (E : Fin m → Matrix (Fin l) A ℂ) (F : Fin k → Matrix (Fin l) B ℂ) {EA : Superop A (Fin l)} {EB : Superop B (Fin l)}
    (hEA : IsChannel EA) (hEB : IsChannel EB)
    (hE : ∀ M, EA M = ∑ j, E j * M * (E j)ᴴ) (hF : ∀ M, EB M = ∑ j, F j * M * (F j)ᴴ) (u v : R × (A × B) → ℂ) {e0 e1 : ℝ}
    (h0 : traceNorm (both EA EB (traceLeft (ou v v)) - epr l) ≤ e0) (h1 : traceNorm (ou u u - ou v v) ≤ e1) :
    1 - (e0 + e1) ≤ nsq (sg (ap2 (Matrix.of fun (p : Fin l × Fin m) a => E p.2 p.1 a) (Matrix.of fun (p : Fin l × Fin k) a => F p.2 p.1 a) u)) := by
  have hc : IsChannel (fun M : Matrix (R × (A × B)) (R × (A × B)) ℂ => (fun j j' => ∑ i, M (i, j) (i, j') : Matrix (A × B) (A × B) ℂ)) :=
    ch_comp ch_trR (ch_reindex (Equiv.prodComm R (A × B)))
  have t0 : traceNorm (traceLeft (ou u u) - traceLeft (ou v v)) ≤ traceNorm (ou u u - ou v v) := tn_ch_sub hc (ou u u) (ou v v)
  have t1 := (tn_ch_sub (both_ch hEA hEB) (traceLeft (ou u u)) (traceLeft (ou v v))).trans t0
  have t2 := tn_tri (both EA EB (traceLeft (ou u u))) (both EA EB (traceLeft (ou v v))) (epr l)
  have hcon : Con (epr l) := by
    intro v
    rw [epr_ev, ou_mulVec, nsq_smul, ev_nsq hl, mul_one]
    refine (cs_dot _ _).trans ?_
    rw [ev_nsq hl, one_mul]
  have t3 := tn_ge hcon (both EA EB (traceLeft (ou u u)) - epr l)
  rw [Matrix.mul_sub, trace_sub, fid_eq E F hEA hEB hE hF] at t3
  have t4 : (epr l * epr l).trace = 1 := by
    rw [epr_ev, ou_tr, nsq_dot, ev_nsq hl]; simp
  rw [t4] at t3
  have t5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans t3)).1
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at t5
  linarith
end fid

section out
open Matrix hiding swap
variable {R A B M K : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype M] [Fintype K]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq M] [DecidableEq K] {l : ℕ}

def Ep (l : ℕ) (M K : Type*) [DecidableEq M] [DecidableEq K] : Matrix ((Fin l × M) × (Fin l × K)) (M × K) ℂ := Matrix.of fun x y => epa l (Pi.single y 1) x

lemma Ep_mul (g : M × K → ℂ) : Ep l M K *ᵥ g = epa l g := by
  ext x
  simp only [mulVec, dotProduct, Ep, of_apply, epa]
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

lemma Ep_iso (hl : 0 < l) : (Ep l M K)ᴴ * Ep l M K = 1 := by
  ext y y'
  have : ((Ep l M K)ᴴ * Ep l M K) y y' = star (epa l (Pi.single y 1)) ⬝ᵥ epa l (Pi.single y' 1) := rfl
  rw [this, epa_dot, epc_epa hl]
  simp [dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm]

/-- Charlie's last step: append the maximally entangled state and undo the isometries -/
def Dout (l : ℕ) (W : Matrix (Fin l × M) A ℂ) (V : Matrix (Fin l × K) B ℂ) (fb : A × B → ℂ) : Superop (M × K) (A × B) :=
  compS (Matrix.kronecker W V)ᴴ fb ∘ conjSuperop (Ep l M K)

lemma kr_iso {W : Matrix (Fin l × M) A ℂ} {V : Matrix (Fin l × K) B ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1) :
    (Matrix.kronecker W V)ᴴ * Matrix.kronecker W V = 1 := by
  simp only [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, hW, hV, one_kronecker_one]

lemma comp_ch {W : Matrix (Fin l × M) A ℂ} {V : Matrix (Fin l × K) B ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    {fb : A × B → ℂ} (hf : nsq fb = 1) : IsChannel (compS (Matrix.kronecker W V)ᴴ fb) := by
  refine compS_ch ?_ hf
  rw [conjTranspose_conjTranspose]
  calc _ = Matrix.kronecker W V * ((Matrix.kronecker W V)ᴴ * Matrix.kronecker W V) * (Matrix.kronecker W V)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [kr_iso hW hV, Matrix.mul_one]

lemma Dout_ch (hl : 0 < l) {W : Matrix (Fin l × M) A ℂ} {V : Matrix (Fin l × K) B ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    {fb : A × B → ℂ} (hf : nsq fb = 1) : IsChannel (Dout l W V fb) := ch_comp (comp_ch hW hV hf) (ch_conj (Ep_iso hl))

lemma Dout_close (hl : 0 < l) {W : Matrix (Fin l × M) A ℂ} {V : Matrix (Fin l × K) B ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    {fb : A × B → ℂ} (hf : nsq fb = 1) (u : R × (A × B) → ℂ) (σ : R × (M × K) → ℂ) :
    traceNorm (idTensorSuperop (Dout l W V fb) (ou σ σ) - ou u u) ≤ traceNorm (ou (pa l σ) (pa l σ) - ou (ap2 W V u) (ap2 W V u)) := by
  have e1 : idTensorSuperop (Dout l W V fb) (ou σ σ) = idTensorSuperop (compS (Matrix.kronecker W V)ᴴ fb) (ou (pa l σ) (pa l σ)) := by
    ext ⟨r, x⟩ ⟨r', x'⟩
    have a1 : idTensorSuperop (Dout l W V fb) (ou σ σ) (r, x) (r', x') =
        compS (Matrix.kronecker W V)ᴴ fb (Ep l M K * ou (fun y => σ (r, y)) (fun y => σ (r', y)) * (Ep l M K)ᴴ) x x' := rfl
    rw [a1, ou_conj2, Ep_mul, Ep_mul]; rfl
  have e2 : idTensorSuperop (compS (Matrix.kronecker W V)ᴴ fb) (ou (ap2 W V u) (ap2 W V u)) = ou u u := by
    ext ⟨r, x⟩ ⟨r', x'⟩
    have a1 : idTensorSuperop (compS (Matrix.kronecker W V)ᴴ fb) (ou (ap2 W V u) (ap2 W V u)) (r, x) (r', x') =
        compS (Matrix.kronecker W V)ᴴ fb (ou (Matrix.kronecker W V *ᵥ fun y => u (r, y)) (Matrix.kronecker W V *ᵥ fun y => u (r', y))) x x' := rfl
    rw [a1, compS_ou rfl fb _ _ (by
      rw [conjTranspose_conjTranspose, mulVec_mulVec, Matrix.mul_assoc, kr_iso hW hV, Matrix.mul_one]),
      mulVec_mulVec, mulVec_mulVec, kr_iso hW hV, one_mulVec, one_mulVec]; rfl
  rw [e1, ← e2]
  exact tn_ch_sub (ch_tensor (comp_ch hW hV hf)) _ _
end out
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section dc
open Matrix hiding swap

/-- normalized doubly cut vector -/
lemma cut2 {R M K : Type*} [Fintype R] [Fintype M] [Fintype K] [DecidableEq R] [DecidableEq M] [DecidableEq K]
    (σ : R × (M × K) → ℂ) {ε ξ : ℝ} (hξ : 0 ≤ ξ) (h1 : nsq σ ≤ 1) (h2 : 1 - ε ≤ nsq σ) (QA : Matrix M M ℂ) (QB : Matrix K K ℂ)
    (cA : Con QA) (dA : nsq (σ - ap2 QA 1 σ) ≤ ξ) (dB : nsq (σ - ap2 1 QB σ) ≤ ξ) (hs1 : ε + 2 * √ξ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 2 ∧ nsq ((c : ℂ) • ap2 QA QB σ) = 1 ∧ traceNorm (ou ((c : ℂ) • ap2 QA QB σ) ((c : ℂ) • ap2 QA QB σ) - ou σ σ) ≤ 2 * (ε + 4 * √ξ) := by
  set q := ap2 QA QB σ with hq
  have e1 : ap2 QA (1 : Matrix K K ℂ) (ap2 (1 : Matrix M M ℂ) QB σ) = q := by rw [ap2_mul, Matrix.mul_one, Matrix.one_mul]
  have n1 : nm (σ - ap2 QA 1 σ) ≤ √ξ := Real.sqrt_le_sqrt dA
  have n2 : nm (ap2 QA 1 σ - q) ≤ √ξ := by
    rw [← e1, ← ap2_sub]
    exact Real.sqrt_le_sqrt ((ap2_con cA con_one _).trans dB)
  have n3 : nm (σ - q) ≤ 2 * √ξ := by linarith [nm_tri σ (ap2 QA 1 σ) q]
  have z : ∀ x : R × (M × K) → ℂ, nm (x - 0) = nm x := fun x => by rw [sub_zero]
  have nmc : ∀ x y : R × (M × K) → ℂ, nm (x - y) = nm (y - x) := fun x y => by
    unfold nm; rw [← nsq_neg (x - y), neg_sub]
  have n4 := nm_tri σ q 0
  rw [z, z] at n4
  have n5 : nm σ ≤ 1 := Real.sqrt_le_one.2 h1 |>.trans le_rfl
  have n6 : 1 - ε ≤ nm σ := by
    have := nm_sq σ; have h0 := nm_nonneg σ; nlinarith
  have hx := Real.sqrt_nonneg ξ
  have n7 := nm_tri q σ 0
  rw [z, z, nmc q σ] at n7
  have c0 : 1 / 2 ≤ nm q := by linarith
  have c1 : 0 < nm q := by linarith
  have w1 : nsq (((nm q)⁻¹ : ℝ) • q) = 1 := by
    have : (((nm q)⁻¹ : ℝ) • q) = (((nm q)⁻¹ : ℝ) : ℂ) • q := by ext i; simp
    rw [this, nsq_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← nm_sq]; field_simp
  refine ⟨(nm q)⁻¹, by positivity, by rw [inv_le_comm₀ c1 (by norm_num)]; linarith, ?_, ?_⟩
  · rw [nsq_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← nm_sq]; field_simp
  · refine (ou_sub_le (le_of_eq ?_) h1).trans ?_
    · rw [nsq_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← nm_sq]; field_simp
    · have f1 := nm_tri ((((nm q)⁻¹ : ℝ) : ℂ) • q) q σ
      have f2 : nm ((((nm q)⁻¹ : ℝ) : ℂ) • q - q) = |1 - nm q| := by
        have : (((nm q)⁻¹ : ℝ) : ℂ) • q - q = ((((nm q)⁻¹ - 1 : ℝ)) : ℂ) • q := by
          ext i; simp [sub_mul]
        unfold nm at this ⊢
        rw [this, nsq_smul, Complex.norm_real, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
        change |(nm q)⁻¹ - 1| * nm q = |1 - nm q|
        nth_rw 2 [← abs_of_pos c1]
        rw [← abs_mul]; congr 1; field_simp
      have f3 : |1 - nm q| ≤ ε + 2 * √ξ := by
        rw [abs_le]; constructor <;> linarith
      rw [f2, nmc q σ] at f1
      linarith

lemma wsm {R A B : Type*} (c : ℂ) (u : R × (A × B) → ℂ) : wA (c • u) = c • wA u ∧ wB (c • u) = c • wB u ∧ wR (c • u) = c • wR u := ⟨rfl, rfl, rfl⟩

variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

set_option maxHeartbeats 3200000 in
/-- one-shot distributed compression of a source that contains local entanglement -/
lemma dist_code {l : ℕ} (hl : 0 < l) (u v : R × (A × B) → ℂ) (hu : nsq u = 1)
    (PR : Matrix R R ℂ) (hPR : PR * wR u = wR u)
    (PA : Matrix A A ℂ) (sPA : PAᴴ = PA) (hPA : PA * wA u = wA u) (PB : Matrix B B ℂ) (sPB : PBᴴ = PB) (hPB : PB * wB u = wB u)
    {lA lB lR : ℝ} (lA0 : 0 ≤ lA) (lB0 : 0 ≤ lB) (lR0 : 0 ≤ lR) (oA : OB lA (wA u)) (oB : OB lB (wB u)) (oR : OB lR (wR u))
    {E0 : Superop A (Fin l)} {F0 : Superop B (Fin l)} (hE0 : IsChannel E0) (hF0 : IsChannel F0) {e0 e1 : ℝ}
    (h0 : traceNorm (both E0 F0 (traceLeft (ou v v)) - epr l) ≤ e0) (h1 : traceNorm (ou u u - ou v v) ≤ e1)
    {mA mB η : ℝ} (hmA : 0 < mA) (hmB : 0 < mB) (rA : mA / l * hs PA ≤ η) (rB : mB / l * hs PB ≤ η)
    (hsm : e0 + e1 + 2 * √(√η + √(e0 + e1)) ≤ 1 / 2) :
    1 ≤ 4 * lR / (mA * mB) ∧ ∀ pA sA pB sB : ℕ, 0 < pA → 0 < sA → 0 < pB → 0 < sB → 1 / mA ≤ (pA * sA : ℕ) → 1 / mB ≤ (pB * sB : ℕ) →
      ∃ EA : Superop A (Fin pA), IsChannel EA ∧ ∃ EB : Superop B (Fin pB), IsChannel EB ∧
      ∃ D : Superop (Fin pA × Fin pB) (A × B), IsChannel D ∧
      traceNorm (idTensorSuperop (D ∘ both EA EB) (ou v v) - ou v v) ≤ 2 * e1 + 4 * √(e0 + e1) + 4 * (e0 + e1 + 4 * √(√η + √(e0 + e1))) +
        2 * √(√(hs PR * (sA * sB) * (16 / (pA * pB) + 8 * (4 * lB * l) / (pA * sB) + 4 * (4 * lA * l) / (pB * sA)))) := by
  obtain ⟨m, E, hE1, hE, -⟩ := ch_app hE0
  obtain ⟨k, F, hF1, hF, -⟩ := ch_app hF0
  set W : Matrix (Fin l × Fin m) A ℂ := Matrix.of fun p a => E p.2 p.1 a with hW
  set V : Matrix (Fin l × Fin k) B ℂ := Matrix.of fun p a => F p.2 p.1 a with hV
  have iW : Wᴴ * W = 1 := by
    rw [← hE1]; ext a a'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have iV : Vᴴ * V = 1 := by
    rw [← hF1]; ext a a'
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have cW := con_of_iso iW
  have cV := con_of_iso iV
  set ψ := ap2 W V u with hψ
  set σ := sg ψ with hσ
  set ε := e0 + e1 with hε
  have fid : 1 - ε ≤ nsq σ := fid_ge hl E F hE0 hF0 hE hF u v h0 h1
  have ψ1 : nsq ψ = 1 := by rw [hψ, ap2_iso iW iV, hu]
  have σ1 : nsq σ ≤ 1 := by rw [← ψ1]; exact sg_con hl ψ
  have hη : 0 ≤ η := le_trans (by have := hs_nonneg PA; positivity) rA
  have hξ : 0 ≤ √η + √ε := by positivity
  have ck1 : Con (Matrix.kronecker (1 : Matrix R R ℂ) V)ᵀ := con_tr (con_kr con_one cV)
  have ck2 : Con (Matrix.kronecker (1 : Matrix R R ℂ) W)ᵀ := con_tr (con_kr con_one cW)
  have ck3 : Con (Matrix.kronecker W V)ᵀ := con_tr (con_kr cW cV)
  have oA' : OB (lA * l) (wA σ) := sg_wA hl (by rw [hψ, ap2_wA]; exact (oA.left lA0 cW).right ck1)
  have oB' : OB (lB * l) (wB σ) := sg_wA (ψ := flp ψ) hl (by
    show OB lB (wB ψ)
    rw [hψ, ap2_wB]; exact (oB.left lB0 cV).right ck2)
  have oR' : OB lR (wR σ) := sg_wR hl (by rw [hψ, ap2_wR]; exact oR.right ck3)
  obtain ⟨QA, qA1, qA2, qA3, qA4, JA'⟩ := cut (wA σ) (by rw [hs_wA]; exact σ1) hmA
  obtain ⟨QB, qB1, qB2, qB3, qB4, JB'⟩ := cut (wB σ) (by rw [hs_wB]; exact σ1) hmB
  have pcon : ∀ {X : Type} [Fintype X] {P : Matrix X X ℂ}, Pᴴ = P → P * P = P → Con P := by
    intro X _ P h1 h2 v; rw [pythag h1 h2]; linarith [nsq_nonneg (v - P *ᵥ v)]
  have cQA : Con QA := pcon qA1 qA2
  have cQB : Con QB := pcon qB1 qB2
  have lossA : nsq (σ - ap2 QA 1 σ) ≤ √η + √ε := by
    refine (loss hl ψ ψ1.le fid (W * PA * Wᴴ) ?_ le_rfl ?_ hmA.le QA qA1 qA2 qA4).trans ?_
    · simp only [conjTranspose_mul, conjTranspose_conjTranspose, sPA, Matrix.mul_assoc]
    · rw [hψ, ap2_wA]
      calc _ = W * (PA * ((Wᴴ * W) * wA u)) * (Matrix.kronecker (1 : Matrix R R ℂ) V)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iW, Matrix.one_mul, hPA]
    · have : hs (W * PA * Wᴴ) ≤ hs PA := by
        rw [Matrix.mul_assoc]
        refine (hs_con cW _).trans ?_
        rw [← hs_star, conjTranspose_mul, conjTranspose_conjTranspose, sPA]
        exact hs_con cW _
      have := (mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ mA / l)).trans rA
      gcongr
  have lossB : nsq (σ - ap2 1 QB σ) ≤ √η + √ε := by
    have h2 : nsq (flp σ - ap2 QB 1 (flp σ)) = nsq (σ - ap2 1 QB σ) := by
      rw [← flp_ap2, ← nsq_flp (σ - ap2 1 QB σ)]; rfl
    rw [← h2]
    refine (loss hl (flp ψ) (by rw [nsq_flp]; exact ψ1.le) (by rw [← flp_sg, nsq_flp]; exact fid) (V * PB * Vᴴ) ?_ le_rfl ?_ hmB.le QB qB1 qB2 qB4).trans ?_
    · simp only [conjTranspose_mul, conjTranspose_conjTranspose, sPB, Matrix.mul_assoc]
    · show V * PB * Vᴴ * wB ψ = wB ψ
      rw [hψ, ap2_wB]
      calc _ = V * (PB * ((Vᴴ * V) * wB u)) * (Matrix.kronecker (1 : Matrix R R ℂ) W)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iV, Matrix.one_mul, hPB]
    · have : hs (V * PB * Vᴴ) ≤ hs PB := by
        rw [Matrix.mul_assoc]
        refine (hs_con cV _).trans ?_
        rw [← hs_star, conjTranspose_mul, conjTranspose_conjTranspose, sPB]
        exact hs_con cV _
      have := (mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ mB / l)).trans rB
      gcongr
  obtain ⟨c, c0, c2, w1, w2⟩ := cut2 σ hξ σ1 fid QA QB cQA lossA lossB hsm
  set w := (c : ℂ) • ap2 QA QB σ with hw
  have nc : ‖(c:ℂ)‖ ^ 2 ≤ 4 := by rw [Complex.norm_real, Real.norm_of_nonneg c0.le]; nlinarith
  have wwA : wA w = (c : ℂ) • (QA * wA σ * (Matrix.kronecker (1 : Matrix R R ℂ) QB)ᵀ) := by rw [← ap2_wA]; rfl
  have wwB : wB w = (c : ℂ) • (QB * wB σ * (Matrix.kronecker (1 : Matrix R R ℂ) QA)ᵀ) := by rw [← ap2_wB]; rfl
  have wwR : wR w = (c : ℂ) • (wR σ * (Matrix.kronecker QA QB)ᵀ) := by rw [← ap2_wR]; rfl
  have sA : QA * wA w = wA w := by rw [wwA, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qA2]
  have sB : QB * wB w = wB w := by rw [wwB, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qB2]
  have sψ : PR * wR ψ = wR ψ := by rw [hψ, ap2_wR, ← Matrix.mul_assoc, hPR]
  have sσ : PR * wR σ = wR σ := by
    ext r x
    have hp : ∀ y, ∑ r', PR r r' * ψ (r', y) = ψ (r, y) := fun y => by
      have := congrFun (congrFun sψ r) y; simpa [Matrix.mul_apply, wR] using this
    simp only [Matrix.mul_apply, wR, of_apply, hσ, sg, epc]
    simp only [← hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have sR : PR * wR w = wR w := by rw [wwR, Matrix.mul_smul, ← Matrix.mul_assoc, sσ]
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have pA' : hs (wA w * (wA w)ᴴ) ≤ 4 * lA * l := by
    have o : OB (4 * lA * l) (wA w) := by
      rw [wwA]
      refine (((oA'.left (by positivity) cQA).right (con_tr (con_kr con_one cQB))).smul (c:ℂ)).mono ?_
      calc _ ≤ 4 * (lA * l) := by gcongr
        _ = _ := by ring
    have := o.pur; rwa [hs_wA, w1, mul_one] at this
  have pB' : hs (wB w * (wB w)ᴴ) ≤ 4 * lB * l := by
    have o : OB (4 * lB * l) (wB w) := by
      rw [wwB]
      refine (((oB'.left (by positivity) cQB).right (con_tr (con_kr con_one cQA))).smul (c:ℂ)).mono ?_
      calc _ ≤ 4 * (lB * l) := by gcongr
        _ = _ := by ring
    have := o.pur; rwa [hs_wB, w1, mul_one] at this
  have pR' : hs (wR w * (wR w)ᴴ) ≤ 4 * lR := by
    have o : OB (4 * lR) (wR w) := by
      rw [wwR]
      refine ((oR'.right (con_tr (con_kr cQA cQB))).smul (c:ℂ)).mono ?_
      gcongr
    have := o.pur; rwa [hs_wR, w1, mul_one] at this
  have hsw := supp3 w w1 PR QA QB sA sB sR
  constructor
  · refine hsw.1.trans ?_
    calc _ ≤ (1 / mA) * (1 / mB) * (4 * lR) := by gcongr <;> exact hs_nonneg _
      _ = _ := by field_simp
  intro pA sA' pB sB' hpA hsA hpB hsB dA dB
  obtain ⟨JA, hJA⟩ := JA' (pA * sA') (qA3.trans dA)
  obtain ⟨JB, hJB⟩ := JB' (pB * sB') (qB3.trans dB)
  have cA0 : 0 < 4 * lA * l := lt_of_lt_of_le (by
    have := hsw.2.1
    by_contra hc
    have h3 : hs (wA w * (wA w)ᴴ) = 0 := le_antisymm (not_lt.1 hc) (hs_nonneg _)
    rw [h3, mul_zero] at this; linarith) pA'
  have cB0 : 0 < 4 * lB * l := lt_of_lt_of_le (by
    have := hsw.2.2
    by_contra hc
    have h3 : hs (wB w * (wB w)ᴴ) = 0 := le_antisymm (not_lt.1 hc) (hs_nonneg _)
    rw [h3, mul_zero] at this; linarith) pB'
  obtain ⟨⟨r0, x0⟩⟩ : Nonempty (R × (Fin m × Fin k)) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have h3 : nsq w = 0 := by unfold nsq; exact Finset.sum_of_isEmpty _
    rw [h3] at w1; norm_num at w1
  haveI : Nonempty (Fin m) := ⟨x0.1⟩
  haveI : Nonempty (Fin k) := ⟨x0.2⟩
  obtain ⟨EA, hEA, EB, hEB, D, hD, hb⟩ := inner_code hpA hsA hpB hsB σ w w1 PR sR JA JB (by rw [hJA, qA2]) (by rw [hJB, qB2])
    (by rw [hJA]; exact sA) (by rw [hJB]; exact sB) cB0 cA0 pB' pA'
  have tW : IsChannel (trI W) := trI_ch iW
  have tV : IsChannel (trI V) := trI_ch iV
  let i0 : A × B := (Classical.arbitrary A, Classical.arbitrary B)
  have hfb : nsq (Pi.single i0 1 : A × B → ℂ) = 1 := by
    simp [nsq, Pi.single_apply, apply_ite]
  have hO := Dout_ch (M := Fin m) (K := Fin k) hl iW iV hfb
  refine ⟨EA ∘ trI W, ch_comp hEA tW, EB ∘ trI V, ch_comp hEB tV, Dout l W V (Pi.single i0 1) ∘ D, ch_comp hO hD, ?_⟩
  set O := Dout l W V (Pi.single i0 1 : A × B → ℂ) with hOd
  have dist : nm (ψ - pa l σ) ≤ √ε := by
    refine Real.sqrt_le_sqrt ?_
    rw [← nsq_neg, neg_sub, hσ, pa_dist hl, ψ1]; linarith
  have dist' : nm (pa l σ - ψ) ≤ √ε := by
    refine Real.sqrt_le_sqrt ?_
    rw [hσ, pa_dist hl, ψ1]; linarith
  have split : ∀ X : Matrix (R × (A × B)) (R × (A × B)) ℂ, idTensorSuperop ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) X =
      idTensorSuperop O (idTensorSuperop (D ∘ both EA EB) (idTensorSuperop (both (trI W) (trI V)) X)) := by
    intro X
    have : ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) = O ∘ ((D ∘ both EA EB) ∘ both (trI W) (trI V)) := by
      funext Y
      simp only [Function.comp_apply]
      rw [both_comp hEA tV]
    rw [this]; rfl
  have c1 : IsChannel (idTensorSuperop (R := R) (D ∘ both EA EB)) := ch_tensor (ch_comp hD (both_ch hEA hEB))
  have c2 : IsChannel (idTensorSuperop (R := R) O) := ch_tensor hO
  have c3 : IsChannel (idTensorSuperop (R := R) ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V))) :=
    ch_tensor (ch_comp (ch_comp hO hD) (both_ch (ch_comp hEA tW) (ch_comp hEB tV)))
  have pσ1 : nsq (pa l σ) ≤ 1 := by rw [pa_nsq hl]; exact σ1
  have a1 : traceNorm (idTensorSuperop (both (trI W) (trI V)) (ou u u) - ou σ σ) ≤ 2 * √ε := by
    rw [red_eq, ← red_pa hl σ]
    exact (tn_ch_sub red_ch _ _).trans ((ou_sub_le ψ1.le pσ1).trans (by linarith))
  have a2 := (tn_ch_sub c1 _ _).trans a1
  have a3 := tn_tri (idTensorSuperop (D ∘ both EA EB) (idTensorSuperop (both (trI W) (trI V)) (ou u u))) (idTensorSuperop (D ∘ both EA EB) (ou σ σ)) (ou σ σ)
  have a4 := tn_ch_sub c2 (idTensorSuperop (D ∘ both EA EB) (idTensorSuperop (both (trI W) (trI V)) (ou u u))) (ou σ σ)
  rw [← split] at a4
  have a5 : traceNorm (idTensorSuperop O (ou σ σ) - ou u u) ≤ 2 * √ε :=
    (Dout_close hl iW iV hfb u σ).trans ((ou_sub_le pσ1 ψ1.le).trans (by linarith))
  have a6 := tn_tri (idTensorSuperop ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) (ou u u)) (idTensorSuperop O (ou σ σ)) (ou u u)
  have a7 := tn_ch_sub c3 (ou v v) (ou u u)
  rw [tn_sub_comm (ou v v)] at a7
  have a8 := tn_tri (idTensorSuperop ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) (ou v v)) (idTensorSuperop ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) (ou u u)) (ou v v)
  have a9 := tn_tri (idTensorSuperop ((O ∘ D) ∘ both (EA ∘ trI W) (EB ∘ trI V)) (ou u u)) (ou u u) (ou v v)
  linarith
end dc
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section num2

/-- integer dimensions for two senders -/
lemma dims2 {X Y Z s d ra rb P : ℝ} (hs : 1 ≤ s) (h0a : 0 ≤ ra) (h0b : 0 ≤ rb) (t : X - s ≤ 2 + (Y + 2*s - d) + (Z + 2*s - d))
    (ha : X + Y - Z + 20 * s ≤ 2 * ra) (hb : X + Z - Y + 20 * s ≤ 2 * rb) (hab : Y + Z + X - 2*d - 2*s + 40*s ≤ 2 * (ra + rb))
    (hP0 : 0 ≤ P) (hP : P ≤ (2:ℝ) ^ (X + s)) :
    ∃ pA sA pB sB : ℕ, 0 < pA ∧ 0 < sA ∧ 0 < pB ∧ 0 < sB ∧ Real.logb 2 pA ≤ ra + 1 ∧ Real.logb 2 pB ≤ rb + 1 ∧
      (2:ℝ) ^ (Y + 2*s - d) ≤ (pA * sA : ℕ) ∧ (2:ℝ) ^ (Z + 2*s - d) ≤ (pB * sB : ℕ) ∧
      P * (sA * sB) * (16 / (pA * pB) + 8 * (4 * (2:ℝ) ^ (-(Z - s)) * (2:ℝ) ^ d) / (pA * sB) + 4 * (4 * (2:ℝ) ^ (-(Y - s)) * (2:ℝ) ^ d) / (pB * sA)) ≤
        160 * (2:ℝ) ^ (-s) := by
  set xa := max 0 (Y + 2*s - d - ra) with hxa
  set xb := max 0 (Z + 2*s - d - rb) with hxb
  have xa0 : 0 ≤ xa := le_max_left _ _
  have xb0 : 0 ≤ xb := le_max_left _ _
  have xa1 : Y + 2*s - d - ra ≤ xa := le_max_right _ _
  have xb1 : Z + 2*s - d - rb ≤ xb := le_max_right _ _
  have two : (1:ℝ) ≤ 2 := by norm_num
  have ge1 : ∀ {x : ℝ}, 0 ≤ x → 1 ≤ (2:ℝ) ^ x := fun h => Real.one_le_rpow two h
  have cl := fun x : ℝ => Nat.le_ceil ((2:ℝ) ^ x)
  have cu := fun {x : ℝ} (h : 0 ≤ x) => ceil_two (ge1 h)
  have cp : ∀ {x : ℝ}, 0 ≤ x → 0 < ⌈(2:ℝ) ^ x⌉₊ := fun h => Nat.ceil_pos.2 (by linarith [ge1 h])
  have lg : ∀ {x : ℝ}, 0 ≤ x → Real.logb 2 ⌈(2:ℝ) ^ x⌉₊ ≤ x + 1 := by
    intro x h
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast cp h), Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [cu h]
  have pr : ∀ {x y z : ℝ}, z ≤ x + y → (2:ℝ) ^ z ≤ ((⌈(2:ℝ) ^ x⌉₊ * ⌈(2:ℝ) ^ y⌉₊ : ℕ) : ℝ) := by
    intro x y z h
    push_cast
    calc _ ≤ (2:ℝ) ^ (x + y) := Real.rpow_le_rpow_of_exponent_le two h
      _ = (2:ℝ) ^ x * (2:ℝ) ^ y := Real.rpow_add (by norm_num) _ _
      _ ≤ _ := mul_le_mul (cl x) (cl y) (by positivity) (by positivity)
  refine ⟨⌈(2:ℝ) ^ ra⌉₊, ⌈(2:ℝ) ^ xa⌉₊, ⌈(2:ℝ) ^ rb⌉₊, ⌈(2:ℝ) ^ xb⌉₊, cp h0a, cp xa0, cp h0b, cp xb0, lg h0a, lg h0b, pr (by linarith), pr (by linarith), ?_⟩
  set a := (⌈(2:ℝ) ^ ra⌉₊ : ℝ) with ha'
  set b := (⌈(2:ℝ) ^ rb⌉₊ : ℝ) with hb'
  set u := (⌈(2:ℝ) ^ xa⌉₊ : ℝ) with hu'
  set v := (⌈(2:ℝ) ^ xb⌉₊ : ℝ) with hv'
  have a0 : 0 < a := by rw [ha']; exact_mod_cast cp h0a
  have b0 : 0 < b := by rw [hb']; exact_mod_cast cp h0b
  have u0 : 0 < u := by rw [hu']; exact_mod_cast cp xa0
  have v0 : 0 < v := by rw [hv']; exact_mod_cast cp xb0
  have ai : 1 / a ≤ (2:ℝ) ^ (-ra) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]; exact one_div_le_one_div_of_le (by positivity) (cl ra)
  have bi : 1 / b ≤ (2:ℝ) ^ (-rb) := by
    rw [Real.rpow_neg (by norm_num), ← one_div]; exact one_div_le_one_div_of_le (by positivity) (cl rb)
  have u2 : u ≤ 2 * (2:ℝ) ^ xa := cu xa0
  have v2 : v ≤ 2 * (2:ℝ) ^ xb := cu xb0
  have E1 : X + s + xa + xb - ra - rb ≤ -s := by
    rcases max_cases (0:ℝ) (Y + 2*s - d - ra) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases max_cases (0:ℝ) (Z + 2*s - d - rb) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rw [← hxa] at h1 <;> rw [← hxb] at h2 <;> rw [h1, h2] <;> linarith
  have E2 : X + s - (Z - s) + d + xa - ra ≤ -s := by
    rcases max_cases (0:ℝ) (Y + 2*s - d - ra) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [← hxa] at h1 <;> rw [h1] <;> linarith
  have E3 : X + s - (Y - s) + d + xb - rb ≤ -s := by
    rcases max_cases (0:ℝ) (Z + 2*s - d - rb) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rw [← hxb] at h1 <;> rw [h1] <;> linarith
  have j : ∀ {x y : ℝ}, (2:ℝ) ^ x * (2:ℝ) ^ y = (2:ℝ) ^ (x + y) := fun {x y} => (Real.rpow_add (by norm_num) x y).symm
  calc _ = 16 * (P * u * v * (1 / a) * (1 / b)) + 32 * (P * (2:ℝ) ^ (-(Z - s)) * (2:ℝ) ^ d * u * (1 / a)) + 16 * (P * (2:ℝ) ^ (-(Y - s)) * (2:ℝ) ^ d * v * (1 / b)) := by
        field_simp; ring
    _ ≤ 16 * ((2:ℝ) ^ (X + s) * (2 * (2:ℝ) ^ xa) * (2 * (2:ℝ) ^ xb) * (2:ℝ) ^ (-ra) * (2:ℝ) ^ (-rb)) +
        32 * ((2:ℝ) ^ (X + s) * (2:ℝ) ^ (-(Z - s)) * (2:ℝ) ^ d * (2 * (2:ℝ) ^ xa) * (2:ℝ) ^ (-ra)) +
        16 * ((2:ℝ) ^ (X + s) * (2:ℝ) ^ (-(Y - s)) * (2:ℝ) ^ d * (2 * (2:ℝ) ^ xb) * (2:ℝ) ^ (-rb)) := by gcongr
    _ = 64 * ((2:ℝ) ^ (X + s) * (2:ℝ) ^ xa * (2:ℝ) ^ xb * (2:ℝ) ^ (-ra) * (2:ℝ) ^ (-rb)) +
        64 * ((2:ℝ) ^ (X + s) * (2:ℝ) ^ (-(Z - s)) * (2:ℝ) ^ d * (2:ℝ) ^ xa * (2:ℝ) ^ (-ra)) +
        32 * ((2:ℝ) ^ (X + s) * (2:ℝ) ^ (-(Y - s)) * (2:ℝ) ^ d * (2:ℝ) ^ xb * (2:ℝ) ^ (-rb)) := by ring
    _ ≤ 64 * (2:ℝ) ^ (-s) + 64 * (2:ℝ) ^ (-s) + 32 * (2:ℝ) ^ (-s) := by
        simp only [j]
        have g : ∀ {x : ℝ}, x ≤ -s → (2:ℝ) ^ x ≤ (2:ℝ) ^ (-s) := fun h => Real.rpow_le_rpow_of_exponent_le two h
        have g1 := g (x := X + s + xa + xb + -ra + -rb) (by linarith)
        have g2 := g (x := X + s + -(Z - s) + d + xa + -ra) (by linarith)
        have g3 := g (x := X + s + -(Y - s) + d + xb + -rb) (by linarith)
        linarith
    _ = _ := by ring

/-- the total error of the protocol -/
lemma err2 {ρ η T e0 e1 : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1/16) (he : e0 + e1 = ρ ^ 4) (hee : 0 ≤ e0) (hη0 : 0 ≤ η) (hη : η ≤ ρ ^ 4) (hT : T ≤ ρ ^ 4) :
    e0 + e1 + 2 * √(√η + √(e0 + e1)) ≤ 1 / 2 ∧
    2 * e1 + 4 * √(e0 + e1) + 4 * (e0 + e1 + 4 * √(√η + √(e0 + e1))) + 2 * √(√T) ≤ 43 * ρ := by
  have a1 : √(e0 + e1) = ρ ^ 2 := by rw [he, show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have a2 : √η ≤ ρ ^ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by linarith [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring]⟩
  have a3 : √T ≤ ρ ^ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by linarith [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring]⟩
  have a4 : √(√T) ≤ ρ := by rw [Real.sqrt_le_iff]; exact ⟨h0.le, a3⟩
  have a5 : √(√η + √(e0 + e1)) ≤ 2 * ρ := by rw [a1, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have b2 : ρ ^ 2 ≤ ρ / 16 := by nlinarith
  have b4 : ρ ^ 4 ≤ ρ := by nlinarith [sq_nonneg ρ, sq_nonneg (ρ ^ 2)]
  constructor
  · linarith
  · rw [a1] at a5 ⊢; linarith
end num2

section bb
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

lemma bip (n : ℕ) (phi : EuclideanSpace ℂ (R × (A × B))) :
    bipartiteBlock n (traceLeft (pureDensity phi)) = traceLeft (ou (bv n phi) (bv n phi)) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [bipartiteBlock, traceLeft, of_apply, pd_eq, ou, bv_apply, map_prod, ← Finset.prod_mul_distrib]
  exact (psum (fun t r => phi (r, (a t, b t)) * conj (phi (r, (a' t, b' t))))).symm

/-- trace-norm error controls the overlap criterion -/
lemma ovl {X : Type*} [Fintype X] [DecidableEq X] {v : X → ℂ} (hv : nsq v = 1) (N : Matrix X X ℂ) {e : ℝ} (h : traceNorm (N - ou v v) ≤ e) :
    1 - e ≤ (ou v v * N).trace.re := by
  have hc : Con (ou v v) := by
    intro x
    rw [ou_mulVec, nsq_smul, hv, mul_one]
    refine (cs_dot _ _).trans ?_
    rw [hv, one_mul]
  have t3 := (tn_ge hc (N - ou v v)).trans h
  have t4 : (ou v v * ou v v).trace = 1 := by rw [ou_tr, nsq_dot, hv]; simp
  rw [Matrix.mul_sub, trace_sub, t4] at t3
  have t5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans t3)).1
  simp only [Complex.sub_re, Complex.one_re] at t5
  linarith

/-- the zero rate is always locally distillable -/
lemma dist_zero {M : Matrix (A × B) (A × B) ℂ} (hM : M.trace = 1) : LocallyDistillable M 0 := by
  refine ⟨le_rfl, fun eps he delta hd => ⟨0, fun n _ => ⟨1, one_pos, ?_, fun N _ _ => N.trace, ?_, fun N _ _ => N.trace, ?_, ?_⟩⟩⟩
  · simp; positivity
  · have h : IsChannel (fun N : Matrix (Fin n → A) (Fin n → A) ℂ => (fun _ _ => N.trace : Matrix (Fin 1) (Fin 1) ℂ)) := by
      have := ch_comp (ch_trR (α := Fin 1) (β := Fin n → A)) (ch_reindex (Equiv.uniqueProd (Fin n → A) (Fin 1)).symm)
      refine (congrArg (fun F => IsChannel F) ?_).mpr this
      funext N i j; first | rfl | simp [traceRight, Matrix.trace]
    convert h
  · have h : IsChannel (fun N : Matrix (Fin n → B) (Fin n → B) ℂ => (fun _ _ => N.trace : Matrix (Fin 1) (Fin 1) ℂ)) := by
      have := ch_comp (ch_trR (α := Fin 1) (β := Fin n → B)) (ch_reindex (Equiv.uniqueProd (Fin n → B) (Fin 1)).symm)
      refine (congrArg (fun F => IsChannel F) ?_).mpr this
      funext N i j; first | rfl | simp [traceRight, Matrix.trace]
    convert h
  · have : both (fun (N : Matrix (Fin n → A) (Fin n → A) ℂ) (_ _ : Fin 1) => N.trace) (fun (N : Matrix (Fin n → B) (Fin n → B) ℂ) (_ _ : Fin 1) => N.trace) (bipartiteBlock n M) - epr 1 = 0 := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      have e1 : both (fun (N : Matrix (Fin n → A) (Fin n → A) ℂ) (_ _ : Fin 1) => N.trace) (fun (N : Matrix (Fin n → B) (Fin n → B) ℂ) (_ _ : Fin 1) => N.trace) (bipartiteBlock n M) (i, j) (i', j') =
          ∑ b : Fin n → B, ∑ a : Fin n → A, ∏ t, M (a t, b t) (a t, b t) := rfl
      have e2 : ∑ b : Fin n → B, ∑ a : Fin n → A, ∏ t, M (a t, b t) (a t, b t) = 1 := by
        rw [psum2 (fun _ b a => M (a, b) (a, b))]
        have : ∑ y : B, ∑ z : A, M (z, y) (z, y) = 1 := by
          rw [← hM, trace, Fintype.sum_prod_type, Finset.sum_comm]; rfl
        simp [this]
      rw [Matrix.sub_apply, e1, e2]
      simp [epr, Subsingleton.elim i j, Subsingleton.elim i' j']
    rw [this]
    have h0 : traceNorm (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) ≤ 0 := by
      have := tn_smul (0:ℂ) (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      simpa using this
    exact h0.trans he.le

/-- a nearly optimal local distillation rate -/
lemma dist_near {M : Matrix (A × B) (A × B) ℂ} (hM : M.trace = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D, LocallyDistillable M D ∧ localDistillable M - δ ≤ D := by
  by_cases h : localDistillable M - δ < 0
  · exact ⟨0, dist_zero hM, h.le⟩
  · push Not at h
    obtain ⟨D, hD, h2⟩ := exists_lt_of_lt_csSup (s := {D : ℝ | LocallyDistillable M D}) ⟨0, dist_zero hM⟩ (show localDistillable M - δ < sSup {D : ℝ | LocallyDistillable M D} by
      show _ < localDistillable M; linarith)
    exact ⟨D, hD, h2.le⟩
end bb
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section asy
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B] [Nonempty R] [Nonempty A] [Nonempty B]

/-- operator bounds for the typical part of the source -/
lemma ob_typ {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] (D : Spectrum X) {n : ℕ} (hn : 0 < n) {τ δ c : ℝ} (hL : τ * Lc D ≤ δ / 2)
    (hc : 1 / 2 ≤ c ^ 2) (h1 : 1 ≤ n * (δ / 2)) (W : Matrix (Fin n → X) Y ℂ) (hW : W * Wᴴ = tp n D.density) (Q : Matrix Y Z ℂ) (hQ : Con Q)
    (S : Matrix (Fin n → X) Z ℂ) (hS : S = ((c : ℂ)⁻¹) • (tpj D n τ * W * Q)) : OB ((2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density - δ))) S := by
  have o : OB ((2:ℝ) ^ (-(n:ℝ) * (vnEntropy D.density - τ * Lc D))) (tpj D n τ * W) := sfn_quad D W hW _ _ (ind_lam D hn τ)
  rw [hS]
  refine ((o.right hQ).smul _).mono (le_trans (le_of_eq ?_) (lam2 hL hc h1))
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]; ring

set_option maxHeartbeats 1600000 in
/-- every rate pair above the improved half-space bounds is achievable -/
lemma inner_asym (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) {D0 : ℝ}
    (hD : ∀ δ > (0:ℝ), ∃ D, LocallyDistillable (traceLeft (pureDensity phi)) D ∧ D0 - δ ≤ D) (q : ℝ × ℝ)
    (hq : q ∈ rateRegion (pureDensity phi) D0) {δ : ℝ} (hδ : 0 < δ) :
    (q.1 + 11 * δ, q.2 + 11 * δ) ∈ compressionAchievable (pureDensity phi) := by
  obtain ⟨q1, q2, qa, qb, qs⟩ := hq
  obtain ⟨DA, DB, DR, hDA, hDB, hDR⟩ := spectra hphi
  have mi1 : mutualInformation (marginalRA (pureDensity phi)) = vnEntropy DR.density + vnEntropy DA.density - vnEntropy DB.density := by
    rw [hDA, hDB, hDR, pd_eq, ← mi_RA]
  have mi2 : mutualInformation (marginalRB (pureDensity phi)) = vnEntropy DR.density + vnEntropy DB.density - vnEntropy DA.density := by
    rw [hDA, hDB, hDR, pd_eq, ← mi_RB]
  have mi3 : quasiMutual (traceLeft (pureDensity phi)) = vnEntropy DA.density + vnEntropy DB.density + vnEntropy DR.density := by
    rw [hDA, hDB, hDR, pd_eq, ← qm_AB]
  rw [mi1] at qa; rw [mi2] at qb; rw [mi3] at qs
  refine ⟨by simp only; linarith, by simp only; linarith, fun eps he => ?_⟩
  set ρ := min (eps / 43) (1 / 16) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 / 16 := min_le_right _ _
  have ρ2 : 43 * ρ ≤ eps := by have := min_le_left (eps / 43) (1/16); rw [← hρ] at this; linarith
  have ρ3 : ρ ^ 4 ≤ 1 / 16 := by
    have : ρ ^ 4 ≤ (1/16 : ℝ) ^ 4 := by gcongr
    refine this.trans (by norm_num)
  obtain ⟨D, ⟨hD0, hdist⟩, hD1⟩ := hD (δ / 2) (by positivity)
  obtain ⟨N1, H1⟩ := hdist (ρ ^ 4 / 2) (by positivity) (δ / 2) (by positivity)
  obtain ⟨τ0, τ1, N2, hN2, H2⟩ := jtx phi hphi DA DB DR hDA hDB hDR (ρ ^ 4 / 4) (by positivity) δ hδ _ rfl
  obtain ⟨N3, H3⟩ := pow_small (c := δ) hδ (show 0 < ρ ^ 4 / 160 by positivity)
  set τ := δ / (2 * (1 + Lc DA + Lc DB + Lc DR)) with hτ
  have lA := Lc_nonneg DA; have lB := Lc_nonneg DB; have lR := Lc_nonneg DR
  have hτL : τ * (1 + Lc DA + Lc DB + Lc DR) = δ / 2 := by rw [hτ]; field_simp
  have hLA : τ * Lc DA ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLB : τ * Lc DB ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  have hLR : τ * Lc DR ≤ δ / 2 := by rw [← hτL]; gcongr; linarith
  refine ⟨N1 + N2 + N3, fun n hn => ?_⟩
  obtain ⟨l, hl, hl1, E0, hE0, F0, hF0, hcl⟩ := H1 n (by omega)
  obtain ⟨hn0, hnd, hp, dv, -, wA', wB', wR', Hu⟩ := H2 n (by omega)
  obtain ⟨u1, u2, -, -, -, sA, sB, sR⟩ := Hu _ rfl
  have h3 := H3 n (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hnδ : 1 ≤ n * δ := by nlinarith
  set PP := k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) with hPP
  set u := npr PP (bv n phi) with hu
  obtain ⟨xA, pA, kA⟩ := ind_proj DA n τ
  obtain ⟨xB, pB, kB⟩ := ind_proj DB n τ
  obtain ⟨xR, pR, kR⟩ := ind_proj DR n τ
  have hv := bv_nsq hphi n
  have hPs : PPᴴ = PP := by rw [hPP, k3_star]; unfold tpj; rw [xA, xB, xR]
  have hPi : PP * PP = PP := by rw [hPP, k3_mul]; unfold tpj; rw [pA, pB, pR]
  have hp2 : 1/2 ≤ nm (PP *ᵥ bv n phi) ^ 2 := by
    rw [nm_sq, pythag hPs hPi, hv, ← nm_sq]
    have := nm_nonneg (bv n phi - PP *ᵥ bv n phi)
    nlinarith
  have WA : wA (bv n phi) * (wA (bv n phi))ᴴ = tp n DA.density := by rw [hDA]; exact blkA n phi
  have WB : wB (bv n phi) * (wB (bv n phi))ᴴ = tp n DB.density := by rw [hDB]; exact blkB n phi
  have WR : wR (bv n phi) * (wR (bv n phi))ᴴ = tp n DR.density := by rw [hDR]; exact blkR n phi
  have oA := ob_typ DA hn0 hLA hp2 hnd _ WA _ (con_tr (con_k kR kB)) (wA u) (by rw [← k3_wA]; rfl)
  have oB := ob_typ DB hn0 hLB hp2 hnd _ WB _ (con_tr (con_k kR kA)) (wB u) (by rw [← k3_wB]; rfl)
  have oR := ob_typ DR hn0 hLR hp2 hnd _ WR _ (con_tr (con_k kA kB)) (wR u) (by rw [← k3_wR]; rfl)
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  set d := Real.logb 2 l with hd
  have ld : (2:ℝ) ^ d = l := Real.rpow_logb (by norm_num) (by norm_num) l0
  have em : ∀ H : ℝ, (l:ℝ) * (2:ℝ) ^ (-(n:ℝ) * (H + 2 * δ)) = (2:ℝ) ^ (d - n * H - 2 * (n * δ)) := by
    intro H; rw [← ld, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have two0 : ∀ x : ℝ, (0:ℝ) < (2:ℝ) ^ x := fun x => by positivity
  have rk : ∀ (H t : ℝ), t ≤ (2:ℝ) ^ ((n:ℝ) * (H + δ)) → (2:ℝ) ^ (d - n * H - 2 * (n * δ)) / l * t ≤ (2:ℝ) ^ (-(n:ℝ) * δ) := by
    intro H t ht
    calc _ ≤ (2:ℝ) ^ (d - n * H - 2 * (n * δ)) / (2:ℝ) ^ d * (2:ℝ) ^ ((n:ℝ) * (H + δ)) := by rw [ld]; gcongr
      _ = _ := by rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  obtain ⟨er1, -⟩ := err2 (T := 0) ρ0 ρ1 (e0 := ρ ^ 4 / 2) (e1 := ρ ^ 4 / 2) (by ring) (by positivity) (two0 (-(n:ℝ) * δ)).le (h3.trans (by
    have : 0 ≤ ρ ^ 4 := by positivity
    linarith)) (by positivity)
  obtain ⟨T1, T2⟩ := dist_code hl u (bv n phi) u1 (tpj DR n τ) sR (tpj DA n τ) xA sA (tpj DB n τ) xB sB (two0 _).le (two0 _).le (two0 _).le oA oB oR
    (E0 := E0) (F0 := F0) (by convert hE0) (by convert hF0) (e0 := ρ ^ 4 / 2) (e1 := ρ ^ 4 / 2) (by rw [← bip]; convert hcl) (by refine u2.trans (le_of_eq ?_); ring)
    (two0 (d - n * vnEntropy DA.density - 2 * (n * δ))) (two0 (d - n * vnEntropy DB.density - 2 * (n * δ)))
    (rk _ _ (by rw [hs_tpj]; exact wA'.2)) (rk _ _ (by rw [hs_tpj]; exact wB'.2)) er1
  have tri : n * vnEntropy DR.density - n * δ ≤ 2 + (n * vnEntropy DA.density + 2 * (n * δ) - d) + (n * vnEntropy DB.density + 2 * (n * δ) - d) := by
    by_contra hc
    push Not at hc
    have : 4 * (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DR.density - δ)) / ((2:ℝ) ^ (d - n * vnEntropy DA.density - 2 * (n * δ)) * (2:ℝ) ^ (d - n * vnEntropy DB.density - 2 * (n * δ))) =
        (2:ℝ) ^ (2 + -(n:ℝ) * (vnEntropy DR.density - δ) - ((d - n * vnEntropy DA.density - 2 * (n * δ)) + (d - n * vnEntropy DB.density - 2 * (n * δ)))) := by
      have t : (0:ℝ) < 2 := by norm_num
      rw [← Real.rpow_add t, show (4:ℝ) = (2:ℝ) ^ (2:ℝ) by norm_num, ← Real.rpow_add t, ← Real.rpow_sub t]
    rw [this] at T1
    have h4 := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (show 2 + -(n:ℝ) * (vnEntropy DR.density - δ) - ((d - n * vnEntropy DA.density - 2 * (n * δ)) + (d - n * vnEntropy DB.density - 2 * (n * δ))) < 0 by linarith)
    linarith
  have m1 := mul_le_mul_of_nonneg_left qa hn'.le
  have m2 := mul_le_mul_of_nonneg_left qb hn'.le
  have m3 := mul_le_mul_of_nonneg_left qs hn'.le
  have m4 := mul_le_mul_of_nonneg_left hD1 hn'.le
  obtain ⟨pA', sA', pB', sB', hpA, hsA, hpB, hsB, lgA, lgB, dA, dB, hT⟩ := dims2 (X := n * vnEntropy DR.density) (Y := n * vnEntropy DA.density) (Z := n * vnEntropy DB.density)
    (s := n * δ) (d := d) (ra := n * (q.1 + 10 * δ)) (rb := n * (q.2 + 10 * δ)) (P := hs (tpj DR n τ)) hnδ (by positivity) (by positivity) tri
    (by linarith) (by linarith) (by linarith) (hs_nonneg _) (by rw [hs_tpj]; refine wR'.2.trans (le_of_eq ?_); congr 1; ring)
  have inv2 : ∀ H : ℝ, 1 / (2:ℝ) ^ (d - n * H - 2 * (n * δ)) = (2:ℝ) ^ (n * H + 2 * (n * δ) - d) := by
    intro H; rw [one_div, ← Real.rpow_neg (by norm_num)]; congr 1; ring
  obtain ⟨EA, hEA, EB, hEB, Dc, hDc, hb⟩ := T2 pA' sA' pB' sB' hpA hsA hpB hsB (by rw [inv2]; exact dA) (by rw [inv2]; exact dB)
  refine ⟨pA', pB', hpA, hpB, by simp only; linarith, by simp only; linarith, EA, by convert hEA, EB, by convert hEB, Dc, by convert hDc, ?_⟩
  rw [src_eq]
  have eB' : -(n:ℝ) * (vnEntropy DB.density - δ) = -(n * vnEntropy DB.density - n * δ) := by ring
  have eA' : -(n:ℝ) * (vnEntropy DA.density - δ) = -(n * vnEntropy DA.density - n * δ) := by ring
  have es : -(n:ℝ) * δ = -(n * δ) := by ring
  rw [eA', eB', ← ld] at hb
  have er2 := (err2 ρ0 ρ1 (e0 := ρ ^ 4 / 2) (e1 := ρ ^ 4 / 2) (by ring) (by positivity) (two0 (-(n:ℝ) * δ)).le (h3.trans (by
    have : 0 ≤ ρ ^ 4 := by positivity
    linarith)) (hT.trans (by rw [← es]; linarith))).2
  exact ovl hv _ ((hb.trans er2).trans ρ2)
end asy
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section fin
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B] [Nonempty R] [Nonempty A] [Nonempty B]

lemma dist_inner (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) :
    rateRegion (pureDensity phi) (localDistillable (traceLeft (pureDensity phi))) ⊆ compressionRegion (pureDensity phi) := by
  intro q hq
  have htr : (traceLeft (pureDensity phi)).trace = 1 := by
    have h1 := nsq_state hphi
    have h2 : (traceLeft (pureDensity phi)).trace = (nsq (fun i => phi i) : ℂ) := by
      rw [← nsq_dot, pd_eq]
      simp only [trace, diag_apply, traceLeft, of_apply, ou, dotProduct, Pi.star_apply, RCLike.star_def]
      rw [Fintype.sum_prod_type (f := fun x : R × (A × B) => conj (phi x) * phi x), Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h2, h1]; simp
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  refine ⟨_, inner_asym phi hphi (fun δ hδ => dist_near htr hδ) q hq (δ := ε / 22) (by positivity), ?_⟩
  rw [Prod.dist_eq]
  simp only [Real.dist_eq, sub_add_cancel_left, abs_neg]
  rw [max_self, abs_of_pos (by positivity)]; linarith

lemma inner_bound (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) :
    rateRegion (pureDensity phi) 0 ⊆ compressionRegion (pureDensity phi) := by
  refine Set.Subset.trans ?_ (dist_inner phi hphi)
  rintro q ⟨h1, h2, h3, h4, h5⟩
  have : 0 ≤ localDistillable (traceLeft (pureDensity phi)) := Real.sSup_nonneg fun x hx => hx.1
  exact ⟨h1, h2, h3, h4, by linarith⟩
end fin
end MP
end

noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open QAlgorithms.Papers.Independent.Information100.P32 (purity)
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Nonempty R] [Nonempty A] [Nonempty B]
    (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi) :
    rateRegion (pureDensity phi) (localDistillable (traceLeft (pureDensity phi))) ⊆
      compressionRegion (pureDensity phi) := by
  convert dist_inner phi hphi
