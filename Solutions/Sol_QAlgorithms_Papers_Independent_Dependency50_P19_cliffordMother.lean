import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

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
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open QAlgorithms.Papers.Independent.Information100.P32 (purity)
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

namespace MP
/-- one-shot statement for a unitary with small deviation -/
lemma oneshot_of {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq B]
    (a1 a2 : ℕ) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (psi : EuclideanSpace ℂ (R × (Fin (a1*a2) × B))) (hpsi : IsState psi)
    (U : Matrix (Fin (a1*a2)) (Fin (a1*a2)) ℂ) (hU : Uᴴ * U = 1)
    (hd : dev finProdFinEquiv (marginalRA (pureDensity psi)) U ≤ hs (marginalRA (pureDensity psi)) / a1) :
    ∃ V : Matrix ((Fin (a1*a2) × B) × Fin a2) (Fin a1 × B) ℂ,
      IsIso V ∧
      traceNorm (idTensorSuperop (conjSuperop (motherIsometry U V))
        (pureDensity psi) - oneShotTarget a1 a2 (pureDensity psi)) ≤
      2 * Real.rpow
        ((2 * (a1*a2 : ℕ) * (Fintype.card R : ℝ) / (a1 : ℝ)^2) *
          (purity (marginalRA (pureDensity psi)) +
            2 * purity (traceLeft (marginalRA (pureDensity psi))) *
              purity (traceRight (marginalRA (pureDensity psi))))) (1/4 : ℝ) := by
  let w : (R × Fin (a1*a2)) × B → ℂ := fun p => psi (p.1.1, (p.1.2, p.2))
  have hmw : marginalRA (pureDensity psi) = mrg w := rfl
  have hw : nsq w = 1 := by
    have : ‖psi‖ ^ 2 = 1 := by rw [hpsi]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at this
    rw [← this]
    simp only [nsq, w, Fintype.sum_prod_type]
  obtain ⟨V, hV, hb⟩ := core finProdFinEquiv ha1 ha2 w hw (fun p : R × (Fin (a1*a2) × B) => psi p) (by
      intro r r'
      simp only [mrg, traceRight, Matrix.of_apply, Fintype.sum_prod_type, w]) 1
    (by intro r a b; simp [Matrix.one_apply]) U hU (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have : 1 ≤ a2 * a2 := Nat.mul_pos ha2 ha2
      calc a1 * Fintype.card B ≤ a1 * Fintype.card B * (a2 * a2) := Nat.le_mul_of_pos_right _ this
        _ = _ := by ring)
  refine ⟨V, by unfold IsIso; convert hV, ?_⟩
  let e : R × (Fin a2 × ((Fin (a1*a2) × B) × Fin a2)) ≃ (R × Fin a2) × ((Fin (a1*a2) × B) × Fin a2) :=
    (Equiv.prodAssoc _ _ _).symm
  refine (tn_re e _ _ ?_).trans (hb.trans ?_)
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    · have := tensor_conj_ou (R := R) (motherIsometry U V) (fun p => psi p)
      rw [pd_eq, this]
      have key : ∀ i : R × (Fin a2 × ((Fin (a1*a2) × B) × Fin a2)),
          ∑ x, motherIsometry U V i.2 x * psi (i.1, x) =
          ∑ k, ∑ b, V (e i).2 (k, b) * ∑ a, U (finProdFinEquiv (k, (e i).1.2)) a * w (((e i).1.1, a), b) := by
        intro i
        simp only [motherIsometry, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, w, e, Equiv.prodAssoc]
        simp only [Equiv.coe_fn_symm_mk]
        have L : ∀ f : Fin (a1*a2) → B → Fin a1 → ℂ, ∑ a, ∑ b, ∑ k, f a b k = ∑ k, ∑ b, ∑ a, f a b k := by
          intro f
          rw [Finset.sum_comm]
          rw [show (∑ k, ∑ b, ∑ a, f a b k) = ∑ b, ∑ k, ∑ a, f a b k from Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [L]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      exact congrArg₂ (fun x y => x * conj y) (key i) (key j)
    · have ha : ((√a2)⁻¹ : ℂ) * ((√a2)⁻¹ : ℂ) = (a2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
      simp only [oneShotTarget, epr, ou, pureDensity, Matrix.of_apply, e, Equiv.prodAssoc, Equiv.coe_fn_symm_mk, map_mul,
        apply_ite, map_inv₀, Complex.conj_ofReal, map_zero]
      by_cases h1 : i.2.1 = i.2.2.2 <;> by_cases h2 : j.2.1 = j.2.2.2 <;> simp [h1, h2]
      rw [← ha]; ring
  · have hx : 0 ≤ hs (1 : Matrix R R ℂ) * a2 * dev finProdFinEquiv (mrg w) U :=
      mul_nonneg (mul_nonneg (hs_nonneg _) (Nat.cast_nonneg _)) (hs_nonneg _)
    rw [quarter _ hx]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx ?_ (by norm_num)) (by norm_num)
    rw [hs_one, ← hmw, purity_hs (by rw [hmw]; exact mrg_herm w)]
    have hA1 : (0:ℝ) < a1 := by exact_mod_cast ha1
    have hA2 : (0:ℝ) < a2 := by exact_mod_cast ha2
    have p1 : 0 ≤ purity (traceLeft (marginalRA (pureDensity psi))) := by
      rw [purity_hs]; · exact hs_nonneg _
      ext p q
      simp only [traceLeft, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      exact Finset.sum_congr rfl fun r _ => congrFun (congrFun (mrg_herm w) (r, p)) (r, q)
    have p2 : 0 ≤ purity (traceRight (marginalRA (pureDensity psi))) := by
      rw [purity_hs]; · exact hs_nonneg _
      ext p q
      simp only [traceRight, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      exact Finset.sum_congr rfl fun r _ => congrFun (congrFun (mrg_herm w) (p, r)) (q, r)
    have p0 := hs_nonneg (marginalRA (pureDensity psi))
    calc (Fintype.card R : ℝ) * a2 * dev finProdFinEquiv (marginalRA (pureDensity psi)) U
        ≤ (Fintype.card R : ℝ) * a2 * (hs (marginalRA (pureDensity psi)) / a1) := by gcongr
      _ = ((a1*a2 : ℕ) * (Fintype.card R : ℝ) / (a1 : ℝ)^2) * hs (marginalRA (pureDensity psi)) := by
          push_cast; field_simp
      _ ≤ _ := by
          gcongr ?_ * ?_
          · gcongr; push_cast; nlinarith [mul_pos hA1 hA2]
          · nlinarith [mul_nonneg p1 p2]
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix hiding swap
open QAlgorithms QAlgorithms.Stabilizer
open QAlgorithms.Papers.Independent.Dependency50.P19 (twoCopy swap sigma)
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section one
/-- commutation sign -/
def sg (p q : Pauli) : ℂ := if p = .I ∨ q = .I ∨ p = q then 1 else -1

lemma p1_mul (p q : Pauli) : p.mat * q.mat = Complex.I ^ (Pauli.mul p q).1.val • (Pauli.mul p q).2.mat := by
  cases p <;> cases q <;> ext a b <;> cases a <;> cases b <;>
    simp [Pauli.mat, Pauli.mul, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_bool,
      show (3 : ZMod 4).val = 3 from rfl, show (1 : ZMod 4).val = 1 from rfl, Complex.I_pow_three]

lemma p1_star (p : Pauli) : p.matᴴ = p.mat := by
  cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.diagonal_apply]

lemma p1_comm (p q : Pauli) : p.mat * q.mat = sg p q • (q.mat * p.mat) := by
  cases p <;> cases q <;> ext a b <;> cases a <;> cases b <;>
    simp [sg, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_bool]

lemma p1_sq (p : Pauli) : p.mat * p.mat = 1 := by
  cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fintype.sum_bool]

lemma univ_P : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := rfl

lemma p1_swap (a b c d : Bool) : ∑ p : Pauli, p.mat a b * p.mat c d = if a = d ∧ b = c then 2 else 0 := by
  rw [univ_P]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.diagonal_apply] <;> norm_num

lemma sg_sep (p q : Pauli) (h : p ≠ q) : ∃ r, sg r p * sg r q = -1 := by
  cases p <;> cases q <;> first
    | exact absurd rfl h
    | (refine ⟨.X, ?_⟩; simp [sg]; done)
    | (refine ⟨.Y, ?_⟩; simp [sg]; done)
    | (refine ⟨.Z, ?_⟩; simp [sg]; done)

lemma sg_both (p q : Pauli) (h : p ≠ .I) (h' : q ≠ .I) : ∃ r, sg r p = -1 ∧ sg r q = -1 := by
  cases p <;> cases q <;> first
    | exact absurd rfl h
    | exact absurd rfl h'
    | (refine ⟨.X, ?_⟩; simp [sg]; done)
    | (refine ⟨.Y, ?_⟩; simp [sg]; done)
    | (refine ⟨.Z, ?_⟩; simp [sg]; done)

lemma sg_I (p : Pauli) : sg .I p = 1 ∧ sg p .I = 1 := by simp [sg]
lemma sg_symm (p q : Pauli) : sg p q = sg q p := by cases p <;> cases q <;> simp [sg]
end one

section many
variable {n : ℕ}

lemma psumF {Y : Type*} [Fintype Y] {S : Type*} [CommSemiring S] (f : Fin n → Y → S) :
    ∑ z : Fin n → Y, ∏ t, f t (z t) = ∏ t, ∑ x, f t x := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- phase-free Pauli operator -/
def PO (o : Fin n → Pauli) : Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun y z => ∏ q, (o q).mat (y q) (z q)

lemma PO_string (P : PauliString n) : P.toMatrix = Complex.I ^ P.phase.val • PO P.ops := by
  ext y z; simp [PauliString.toMatrix, PO]

lemma PO_mul' (o o' : Fin n → Pauli) (y z) : (PO o * PO o') y z = ∏ q, ((o q).mat * (o' q).mat) (y q) (z q) := by
  simp only [PO, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact psumF (fun q x => (o q).mat (y q) x * (o' q).mat x (z q))

lemma PO_star (o : Fin n → Pauli) : (PO o)ᴴ = PO o := by
  ext y z
  simp only [PO, conjTranspose_apply, of_apply, star_prod]
  exact Finset.prod_congr rfl fun q _ => congrFun (congrFun (p1_star (o q)) (y q)) (z q)

lemma PO_one : PO (fun _ : Fin n => Pauli.I) = 1 := by
  ext y z
  simp only [PO, of_apply, Pauli.mat, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma PO_sq (o : Fin n → Pauli) : PO o * PO o = 1 := by
  rw [← PO_one]; ext y z; rw [PO_mul']; simp only [p1_sq]; rfl

/-- total commutation sign -/
def sG (o o' : Fin n → Pauli) : ℂ := ∏ q, sg (o q) (o' q)

lemma PO_comm (o o' : Fin n → Pauli) : PO o * PO o' = sG o o' • (PO o' * PO o) := by
  ext y z
  rw [Matrix.smul_apply, PO_mul', PO_mul', smul_eq_mul, sG, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [p1_comm]; rfl

lemma sg_pm (p q : Pauli) : sg p q = 1 ∨ sg p q = -1 := by unfold sg; split_ifs <;> simp

lemma sG_pm (o o' : Fin n → Pauli) : sG o o' = 1 ∨ sG o o' = -1 := by
  unfold sG
  refine Finset.prod_induction _ (fun x : ℂ => x = 1 ∨ x = -1) ?_ (Or.inl rfl) (fun q _ => sg_pm _ _)
  rintro a b (rfl | rfl) (rfl | rfl) <;> simp

lemma PO_mul (o o' : Fin n → Pauli) : PO o * PO o' = (∏ q, Complex.I ^ (Pauli.mul (o q) (o' q)).1.val) • PO (fun q => (Pauli.mul (o q) (o' q)).2) := by
  ext y z
  rw [PO_mul', Matrix.smul_apply, smul_eq_mul]
  simp only [PO, of_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [p1_mul]; rfl

lemma PO_swap (a b c d : Qubits n) : ∑ o : Fin n → Pauli, PO o a b * PO o c d = if a = d ∧ b = c then (2:ℂ) ^ n else 0 := by
  simp only [PO, of_apply, ← Finset.prod_mul_distrib]
  rw [psumF (fun q p => Pauli.mat p (a q) (b q) * Pauli.mat p (c q) (d q))]
  simp only [p1_swap]
  by_cases h : a = d ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ q, ¬ (a q = d q ∧ b q = c q) := by
      by_contra hc; push Not at hc; exact h ⟨funext fun q => (hc q).1, funext fun q => (hc q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma sG_sep (o o' : Fin n → Pauli) (h : o ≠ o') : ∃ r, sG r o * sG r o' = -1 := by
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h
  obtain ⟨r, hr⟩ := sg_sep _ _ hq
  refine ⟨Function.update (fun _ => .I) q r, ?_⟩
  unfold sG
  rw [← Finset.prod_mul_distrib, Finset.prod_eq_single q]
  · simpa using hr
  · intro b _ hb; rw [Function.update_of_ne hb, (sg_I _).1, (sg_I _).1, one_mul]
  · simp

lemma sG_upd (o : Fin n → Pauli) (q : Fin n) (r : Pauli) : sG (Function.update (fun _ => .I) q r) o = sg r (o q) := by
  unfold sG
  rw [Finset.prod_eq_single q]
  · simp
  · intro b _ hb; rw [Function.update_of_ne hb, (sg_I _).1]
  · simp

lemma sG_both (o o' : Fin n → Pauli) (h : o ≠ fun _ => .I) (h' : o' ≠ fun _ => .I) : ∃ r, sG r o = -1 ∧ sG r o' = -1 := by
  by_cases hc : ∃ q, o q ≠ .I ∧ o' q ≠ .I
  · obtain ⟨q, h1, h2⟩ := hc
    obtain ⟨r, hr, hr'⟩ := sg_both _ _ h1 h2
    exact ⟨Function.update (fun _ => .I) q r, by rw [sG_upd, hr], by rw [sG_upd, hr']⟩
  · push Not at hc
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    obtain ⟨q', hq'⟩ := Function.ne_iff.1 h'
    have e1 : o' q = .I := hc q hq
    have hne : q ≠ q' := by rintro rfl; exact hq' e1
    have e2 : o q' = .I := by
      by_contra h3; exact hq' (hc q' h3)
    obtain ⟨r, hr, -⟩ := sg_both _ _ hq hq
    obtain ⟨r', hr', -⟩ := sg_both _ _ hq' hq'
    have key : ∀ w : Fin n → Pauli, sG (Function.update (Function.update (fun _ => .I) q r) q' r') w = sg r (w q) * sg r' (w q') := by
      intro w
      unfold sG
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ q'⟩),
        Finset.prod_eq_one]
      · simp [Function.update_of_ne hne]
      · intro b hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
        rw [Function.update_of_ne hb.1, Function.update_of_ne hb.2, (sg_I _).1]
    exact ⟨_, by rw [key, hr, e2, (sg_I _).2, mul_one], by rw [key, hr', e1, (sg_I _).2, one_mul]⟩

/-- Pauli coefficient of a two-copy operator -/
def cf (T : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) (o o' : Fin n → Pauli) : ℂ :=
  (Matrix.kronecker (PO o) (PO o') * T).trace

lemma cf_exp (T : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) :
    ((2:ℂ) ^ n * (2:ℂ) ^ n) • T = ∑ o, ∑ o', cf T o o' • Matrix.kronecker (PO o) (PO o') := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have h : ∀ o o', (cf T o o' • Matrix.kronecker (PO o) (PO o')) (i, j) (k, l) =
      ∑ a, ∑ b, ∑ c, ∑ d, T (c, d) (a, b) * (PO o a c * PO o i k) * (PO o' b d * PO o' j l) := by
    intro o o'
    simp only [cf, trace, diag_apply, Matrix.mul_apply, Matrix.smul_apply, kronecker, kroneckerMap_apply, smul_eq_mul,
      Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.sum_apply, h]
  have e : ∑ o : Fin n → Pauli, ∑ o' : Fin n → Pauli, ∑ a, ∑ b, ∑ c, ∑ d, T (c, d) (a, b) * (PO o a c * PO o i k) * (PO o' b d * PO o' j l) =
      ∑ a, ∑ b, ∑ c, ∑ d, T (c, d) (a, b) * (∑ o, PO o a c * PO o i k) * (∑ o', PO o' b d * PO o' j l) := by
    have a1 : ∑ o : Fin n → Pauli, ∑ o' : Fin n → Pauli, ∑ a, ∑ b, ∑ c, ∑ d, T (c, d) (a, b) * (PO o a c * PO o i k) * (PO o' b d * PO o' j l) =
      ∑ o : Fin n → Pauli, ∑ o' : Fin n → Pauli, ∑ x : (Qubits n × Qubits n) × (Qubits n × Qubits n),
        T (x.2.1, x.2.2) (x.1.1, x.1.2) * (PO o x.1.1 x.2.1 * PO o i k) * (PO o' x.1.2 x.2.2 * PO o' j l) := by
      simp only [Fintype.sum_prod_type]
    have a2 : ∑ a, ∑ b, ∑ c, ∑ d, T (c, d) (a, b) * (∑ o, PO o a c * PO o i k) * (∑ o', PO o' b d * PO o' j l) =
      ∑ x : (Qubits n × Qubits n) × (Qubits n × Qubits n),
        T (x.2.1, x.2.2) (x.1.1, x.1.2) * (∑ o, PO o x.1.1 x.2.1 * PO o i k) * (∑ o', PO o' x.1.2 x.2.2 * PO o' j l) := by
      simp only [Fintype.sum_prod_type]
    rw [a1, a2]
    have : ∀ o : Fin n → Pauli, ∑ o' : Fin n → Pauli, ∑ x : (Qubits n × Qubits n) × (Qubits n × Qubits n),
        T (x.2.1, x.2.2) (x.1.1, x.1.2) * (PO o x.1.1 x.2.1 * PO o i k) * (PO o' x.1.2 x.2.2 * PO o' j l) =
        ∑ x : (Qubits n × Qubits n) × (Qubits n × Qubits n), T (x.2.1, x.2.2) (x.1.1, x.1.2) * (PO o x.1.1 x.2.1 * PO o i k) * ∑ o', (PO o' x.1.2 x.2.2 * PO o' j l) := by
      intro o; rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [e]
  simp only [PO_swap, ite_and, Matrix.smul_apply, smul_eq_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

lemma cf_conj (T : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) (U : Matrix (Qubits n) (Qubits n) ℂ) (h : twoCopy U T = T)
    (o o' : Fin n → Pauli) : cf T o o' = (Matrix.kronecker (Uᴴ * PO o * U) (Uᴴ * PO o' * U) * T).trace := by
  conv_lhs => rw [cf, ← h]
  unfold twoCopy; dsimp only
  rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 2
  simp only [kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_assoc]

/-- the Clifford exchanging two anticommuting Paulis -/
def XC (o o' : Fin n → Pauli) : Matrix (Qubits n) (Qubits n) ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (PO o + PO o')

lemma XC_star (o o' : Fin n → Pauli) : (XC o o')ᴴ = XC o o' := by
  unfold XC
  rw [conjTranspose_smul, conjTranspose_add, PO_star, PO_star]
  congr 1; simp

lemma r2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1/2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma XC_conj (o o' : Fin n → Pauli) (A : Matrix (Qubits n) (Qubits n) ℂ) :
    XC o o' * A * XC o o' = (1/2 : ℂ) • ((PO o + PO o') * A * (PO o + PO o')) := by
  unfold XC
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r2]

lemma XC_sq (o o' : Fin n → Pauli) (h : sG o o' = -1) : XC o o' * XC o o' = 1 := by
  have := XC_conj o o' 1
  rw [Matrix.mul_one, Matrix.mul_one] at this
  rw [this, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, PO_sq, PO_sq, PO_comm o o', h]
  ext i j; simp; ring

lemma XC_ex (o o' : Fin n → Pauli) (h : sG o o' = -1) : XC o o' * PO o * XC o o' = PO o' := by
  have hc := PO_comm o o'
  rw [h] at hc
  rw [XC_conj, Matrix.add_mul, PO_sq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc, PO_sq,
    Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc, PO_sq]
  ext i j; simp; ring

/-- operators invariant under Paulis and the exchange Cliffords are spanned by the identity and the swap -/
lemma comm_cl (T : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) (h1 : ∀ o, twoCopy (PO o) T = T)
    (h2 : ∀ o o', sG o o' = -1 → twoCopy (XC o o') T = T) :
    ∃ a b : ℂ, T = a • (1 : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) + b • swap (Qubits n) := by
  have z : ∀ o o', o ≠ o' → cf T o o' = 0 := by
    intro o o' h
    obtain ⟨r, hr⟩ := sG_sep o o' h
    have e := cf_conj T (PO r) (h1 r) o o'
    have q : ∀ w, (PO r)ᴴ * PO w * PO r = sG r w • PO w := by
      intro w; rw [PO_star, PO_comm r w, Matrix.smul_mul, Matrix.mul_assoc, PO_sq, Matrix.mul_one]
    rw [q, q] at e
    have : Matrix.kronecker (sG r o • PO o) (sG r o' • PO o') = (sG r o * sG r o') • Matrix.kronecker (PO o) (PO o') := by
      simp only [kronecker, smul_kronecker, kronecker_smul, smul_smul]; rw [mul_comm]
    rw [this, hr, Matrix.smul_mul, trace_smul] at e
    change cf T o o' = -1 • cf T o o' at e
    simp at e
    linear_combination (1/2 : ℂ) * e
  have w : ∀ o o', sG o o' = -1 → cf T o o = cf T o' o' := by
    intro o o' h
    have e := cf_conj T (XC o o') (h2 o o' h) o o
    rw [XC_star, XC_ex o o' h] at e
    exact e
  obtain ⟨c, hc⟩ : ∃ c, ∀ o : Fin n → Pauli, o ≠ (fun _ => .I) → cf T o o = c := by
    by_cases hx : ∃ o0 : Fin n → Pauli, o0 ≠ fun _ => .I
    · obtain ⟨o0, h0⟩ := hx
      refine ⟨cf T o0 o0, fun o ho => ?_⟩
      obtain ⟨r, r1, r2⟩ := sG_both o o0 ho h0
      rw [← w r o r1, ← w r o0 r2]
    · push Not at hx; exact ⟨0, fun o ho => absurd (hx o) ho⟩
  have hS : ∑ o : Fin n → Pauli, Matrix.kronecker (PO o) (PO o) = (2:ℂ) ^ n • swap (Qubits n) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sum_apply, kronecker, kroneckerMap_apply, PO_swap, swap, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = l ∧ k = j
    · rw [if_pos h, if_pos ⟨h.1, h.2.symm⟩, mul_one]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩), mul_zero]
  have e := cf_exp T
  have e2 : ∑ o, ∑ o', cf T o o' • Matrix.kronecker (PO o) (PO o') = ∑ o, cf T o o • Matrix.kronecker (PO o) (PO o) := by
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_eq_single o]
    · intro b _ hb; rw [z o b hb.symm, zero_smul]
    · simp
  have e3 : ∑ o, cf T o o • Matrix.kronecker (PO o) (PO o) = (cf T (fun _ => .I) (fun _ => .I) - c) • (1 : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) +
      c • ∑ o : Fin n → Pauli, Matrix.kronecker (PO o) (PO o) := by
    have hI : Matrix.kronecker (PO fun _ : Fin n => Pauli.I) (PO fun _ : Fin n => Pauli.I) = 1 := by
      rw [PO_one]; simp only [kronecker, one_kronecker_one]
    rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin n => Pauli.I)),
      ← Finset.add_sum_erase (a := (fun _ : Fin n => Pauli.I)) _ (fun o => c • Matrix.kronecker (PO o) (PO o)) (Finset.mem_univ _), hI, ← add_assoc, ← add_smul]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun o ho => by rw [hc o (Finset.ne_of_mem_erase ho)]
  rw [e2, e3, hS] at e
  have h0 : (2:ℂ) ^ n ≠ 0 := by positivity
  refine ⟨((2:ℂ) ^ n * (2:ℂ) ^ n)⁻¹ * (cf T (fun _ => .I) (fun _ => .I) - c), ((2:ℂ) ^ n * (2:ℂ) ^ n)⁻¹ * (c * (2:ℂ) ^ n), ?_⟩
  have := congrArg (fun M => ((2:ℂ) ^ n * (2:ℂ) ^ n)⁻¹ • M) e
  simp only [smul_smul, smul_add, inv_mul_cancel₀ (mul_ne_zero h0 h0), one_smul] at this
  exact this
end many
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
namespace MP
open Matrix hiding swap
open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Clifford
open QAlgorithms.Papers.Independent.Dependency50.P19 (twoCopy swap sigma)
open scoped ComplexOrder MatrixOrder Matrix ComplexConjugate

section grp
variable {n : ℕ}

abbrev UG (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

def UP (o : Fin n → Pauli) : UG n := ⟨PO o, mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose, PO_star, PO_sq])⟩

lemma UP_mem (o : Fin n → Pauli) : UP o ∈ pauliGroup n := by
  refine Subgroup.subset_closure ⟨⟨0, o⟩, ?_⟩
  rw [PO_string]; simp [UP]

lemma pg_scal (c : ZMod 4) (U : UG n) (h : (U : Matrix (Qubits n) (Qubits n) ℂ) = Complex.I ^ c.val • 1) : U ∈ pauliGroup n := by
  refine Subgroup.subset_closure ⟨⟨c, fun _ => .I⟩, ?_⟩
  rw [PO_string, h, PO_one]

def UX (o o' : Fin n → Pauli) (h : sG o o' = -1) : UG n :=
  ⟨XC o o', mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose, XC_star, XC_sq o o' h])⟩

lemma UX_gen (o o' : Fin n → Pauli) (h : sG o o' = -1) (r : Fin n → Pauli) : UX o o' h * UP r * UX o o' h ∈ pauliGroup n := by
  have e : ((UX o o' h * UP r * UX o o' h : UG n) : Matrix (Qubits n) (Qubits n) ℂ) = (1/2 : ℂ) • ((PO o + PO o') * PO r * (PO o + PO o')) :=
    XC_conj o o' (PO r)
  have c1 := PO_comm o r
  have c2 := PO_comm o' r
  have hc := PO_comm o o'
  rw [h] at hc
  have s1 := PO_sq o; have s2 := PO_sq o'
  rcases sG_pm o r with h1 | h1 <;> rcases sG_pm o' r with h2 | h2 <;> rw [h1] at c1 <;> rw [h2] at c2
  · have : UX o o' h * UP r * UX o o' h = UP r := by
      apply Subtype.ext; rw [e, Matrix.add_mul, c1, c2]
      simp only [one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, s1, s2, hc]
      show _ = PO r
      ext i j; simp; ring
    rw [this]; exact UP_mem r
  · have : UX o o' h * UP r * UX o o' h = UP r * UP o * UP o' := by
      apply Subtype.ext; rw [e, Matrix.add_mul, c1, c2]
      simp only [one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, s1, s2, hc, Matrix.smul_mul, Matrix.mul_smul]
      show _ = PO r * PO o * PO o'
      rw [Matrix.mul_assoc, hc]
      ext i j; simp; ring
    rw [this]; exact mul_mem (mul_mem (UP_mem r) (UP_mem o)) (UP_mem o')
  · have : UX o o' h * UP r * UX o o' h = UP r * UP o' * UP o := by
      apply Subtype.ext; rw [e, Matrix.add_mul, c1, c2]
      simp only [one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, s1, s2, hc, Matrix.smul_mul, Matrix.mul_smul]
      show _ = PO r * PO o' * PO o
      rw [Matrix.mul_assoc]
      ext i j; simp; ring
    rw [this]; exact mul_mem (mul_mem (UP_mem r) (UP_mem o')) (UP_mem o)
  · have : UX o o' h * UP r * UX o o' h = UP o * UP r * UP o := by
      apply Subtype.ext; rw [e, Matrix.add_mul, c1, c2]
      simp only [one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, s1, s2, hc, Matrix.smul_mul, Matrix.mul_smul]
      show _ = PO o * PO r * PO o
      rw [c1, Matrix.smul_mul, Matrix.mul_assoc, s1]
      ext i j; simp; ring
    rw [this]; exact mul_mem (mul_mem (UP_mem o) (UP_mem r)) (UP_mem o)

lemma UX_inv (o o' : Fin n → Pauli) (h : sG o o' = -1) : (UX o o' h)⁻¹ = UX o o' h := by
  rw [inv_eq_iff_mul_eq_one]; exact Subtype.ext (XC_sq o o' h)

lemma UX_conj (o o' : Fin n → Pauli) (h : sG o o' = -1) (g : UG n) (hg : g ∈ pauliGroup n) :
    UX o o' h * g * (UX o o' h)⁻¹ ∈ pauliGroup n := by
  have key : pauliGroup n ≤ (pauliGroup n).comap (MulAut.conj (UX o o' h)).toMonoidHom := by
    conv_lhs => unfold pauliGroup
    rw [Subgroup.closure_le]
    rintro U ⟨P, hP⟩
    show UX o o' h * U * (UX o o' h)⁻¹ ∈ pauliGroup n
    rw [UX_inv]
    rw [PO_string] at hP
    let s : UG n := ⟨Complex.I ^ P.phase.val • 1, mem_unitaryGroup_iff'.2 (by
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp only [star_one, Matrix.mul_one, star_pow, RCLike.star_def, Complex.conj_I, ← mul_pow]
      simp)⟩
    have hs : s ∈ pauliGroup n := pg_scal P.phase s rfl
    have : UX o o' h * U * UX o o' h = s * (UX o o' h * UP P.ops * UX o o' h) := by
      apply Subtype.ext
      show XC o o' * (U : Matrix (Qubits n) (Qubits n) ℂ) * XC o o' = (Complex.I ^ P.phase.val • 1) * (XC o o' * PO P.ops * XC o o')
      rw [hP]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
    rw [this]; exact mul_mem hs (UX_gen o o' h _)
  exact key hg

lemma UX_norm (o o' : Fin n → Pauli) (h : sG o o' = -1) : UX o o' h ∈ normalizer n := by
  unfold normalizer
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨UX_conj o o' h g, fun hg => ?_⟩
  have := UX_conj o o' h _ hg
  rw [UX_inv] at this
  have e : UX o o' h * (UX o o' h * g * UX o o' h) * UX o o' h = g := by
    have h2 : UX o o' h * UX o o' h = 1 := Subtype.ext (XC_sq o o' h)
    calc _ = (UX o o' h * UX o o' h) * g * (UX o o' h * UX o o' h) := by group
      _ = g := by rw [h2]; simp
  rwa [e] at this

lemma UP_norm (o : Fin n → Pauli) : UP o ∈ normalizer n := Subgroup.le_normalizer (UP_mem o)

/-- conjugation determines two-copy conjugation -/
lemma cj_entry {X : Type*} [Fintype X] [DecidableEq X] {U V : Matrix X X ℂ} (h : conjSuperop U = conjSuperop V) (i a k c : X) :
    U i a * conj (U k c) = V i a * conj (V k c) := by
  have := congrFun (congrFun (congrFun h (Matrix.single a c 1)) i) k
  simpa [conjSuperop, Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and, Finset.sum_ite_eq] using this

lemma tc_congr {X : Type*} [Fintype X] [DecidableEq X] {U V : Matrix X X ℂ} (h : conjSuperop U = conjSuperop V) (M : Matrix (X × X) (X × X) ℂ) :
    twoCopy U M = twoCopy V M := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [twoCopy, Matrix.mul_apply, conjTranspose_apply, kronecker, kroneckerMap_apply, Finset.sum_mul, star_mul', RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e1 := cj_entry h i y.1 k x.1
  have e2 := cj_entry h j y.2 l x.2
  calc _ = (U i y.1 * conj (U k x.1)) * (U j y.2 * conj (U l x.2)) * M y x := by ring
    _ = (V i y.1 * conj (V k x.1)) * (V j y.2 * conj (V l x.2)) * M y x := by rw [e1, e2]
    _ = _ := by ring

/-- the matrix of a representative -/
def rm (g : ProjectiveGroup n) : Matrix (Qubits n) (Qubits n) ℂ := (representative g).val.val

lemma rm_iso (g : ProjectiveGroup n) : (rm g)ᴴ * rm g = 1 := mem_unitaryGroup_iff'.1 (representative g).val.2

lemma rm_mk (U : normalizer n) : conjSuperop (rm (Quotient.mk (phaseSetoid n) U)) = conjSuperop (U.val : Matrix (Qubits n) (Qubits n) ℂ) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (phaseSetoid n) U))

lemma rm_inj {g h : ProjectiveGroup n} (e : conjSuperop (rm g) = conjSuperop (rm h)) : g = h := by
  rw [← Quotient.out_eq g, ← Quotient.out_eq h]
  exact Quotient.sound e

lemma cj_mul {X : Type*} [Fintype X] (U V : Matrix X X ℂ) : conjSuperop (U * V) = conjSuperop U ∘ conjSuperop V := by
  funext M; simp only [conjSuperop, Function.comp, conjTranspose_mul, Matrix.mul_assoc]

/-- left translation on the projective group -/
def lt (V : normalizer n) (g : ProjectiveGroup n) : ProjectiveGroup n := Quotient.mk (phaseSetoid n) (V * representative g)

lemma lt_rm (V : normalizer n) (g : ProjectiveGroup n) : conjSuperop (rm (lt V g)) = conjSuperop ((V.val : Matrix (Qubits n) (Qubits n) ℂ) * rm g) :=
  rm_mk _

lemma lt_inj (V : normalizer n) : Function.Injective (lt V) := by
  intro g h e
  apply rm_inj
  have := lt_rm V g
  rw [e, lt_rm] at this
  have hV : (V.val : Matrix (Qubits n) (Qubits n) ℂ)ᴴ * (V.val : Matrix (Qubits n) (Qubits n) ℂ) = 1 := mem_unitaryGroup_iff'.1 V.val.2
  have h2 := congrArg (fun F => conjSuperop (V.val : Matrix (Qubits n) (Qubits n) ℂ)ᴴ ∘ F) this
  simp only [← cj_mul, ← Matrix.mul_assoc, hV, Matrix.one_mul] at h2
  exact h2.symm

lemma pg_form (U : UG n) (h : U ∈ pauliGroup n) : ∃ P : PauliString n, (U : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix := by
  have red : ∀ k : ℕ, Complex.I ^ k = Complex.I ^ ((k : ZMod 4)).val := by
    intro k; rw [ZMod.val_natCast, ← Complex.I_pow_eq_pow_mod]
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨⟨0, fun _ => .I⟩, by rw [PO_string, PO_one]; simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx; obtain ⟨Q, hQ⟩ := hy
    refine ⟨⟨((P.phase.val + Q.phase.val + ∑ q, (Pauli.mul (P.ops q) (Q.ops q)).1.val : ℕ) : ZMod 4), fun q => (Pauli.mul (P.ops q) (Q.ops q)).2⟩, ?_⟩
    show (x : Matrix (Qubits n) (Qubits n) ℂ) * (y : Matrix (Qubits n) (Qubits n) ℂ) = _
    rw [hP, hQ, PO_string, PO_string, PO_string, Matrix.smul_mul, Matrix.mul_smul, PO_mul, smul_smul, smul_smul]
    dsimp only
    rw [← red, pow_add, pow_add, Finset.prod_pow_eq_pow_sum]
  | inv x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨⟨((3 * P.phase.val : ℕ) : ZMod 4), P.ops⟩, ?_⟩
    show (x : Matrix (Qubits n) (Qubits n) ℂ)ᴴ = _
    rw [hP, PO_string, PO_string, conjTranspose_smul, PO_star]
    dsimp only
    rw [← red, pow_mul]; congr 1
    rw [Complex.I_pow_three, star_pow]; simp

instance psFin : Finite (PauliString n) :=
  Finite.of_injective (fun P : PauliString n => (P.phase, P.ops)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)

lemma PO_span (X : Matrix (Qubits n) (Qubits n) ℂ) : (2:ℂ) ^ n • X = ∑ o : Fin n → Pauli, (PO o * X).trace • PO o := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ o : Fin n → Pauli, ∑ c, PO o a c * X c a * PO o i k = ∑ c, X c a * (if a = k ∧ c = i then (2:ℂ) ^ n else 0) := by
    intro a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← PO_swap, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, ite_and]
  simp [Finset.sum_ite_eq]
  ring

lemma cj_ext {U V : Matrix (Qubits n) (Qubits n) ℂ} (h : ∀ o : Fin n → Pauli, U * PO o * Uᴴ = V * PO o * Vᴴ) : conjSuperop U = conjSuperop V := by
  funext X
  have h0 : (2:ℂ) ^ n ≠ 0 := by positivity
  have key : ∀ W : Matrix (Qubits n) (Qubits n) ℂ, (2:ℂ) ^ n • (W * X * Wᴴ) = ∑ o : Fin n → Pauli, (PO o * X).trace • (W * PO o * Wᴴ) := by
    intro W
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, PO_span, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  have : (2:ℂ) ^ n • (U * X * Uᴴ) = (2:ℂ) ^ n • (V * X * Vᴴ) := by rw [key, key]; simp only [h]
  exact smul_right_injective _ h0 this

instance pgFin : Finite (ProjectiveGroup n) := by
  have hm : ∀ (g : ProjectiveGroup n) (o : Fin n → Pauli), ∃ P : PauliString n, rm g * PO o * (rm g)ᴴ = P.toMatrix := by
    intro g o
    have := (Subgroup.mem_normalizer_iff.1 (representative g).2 (UP o)).1 (UP_mem o)
    exact pg_form _ this
  choose F hF using hm
  refine Finite.of_injective F fun g h e => rm_inj (cj_ext fun o => ?_)
  rw [hF, hF, e]
end grp

section avg
variable {n : ℕ} [Fintype (ProjectiveGroup n)]

/-- Clifford average -/
def cav (M : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
  ((Fintype.card (ProjectiveGroup n) : ℂ)⁻¹) • ∑ g : ProjectiveGroup n, twoCopy (rm g) M

lemma cav_inv (M : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) (V : normalizer n) :
    twoCopy (V.val : Matrix (Qubits n) (Qubits n) ℂ) (cav M) = cav M := by
  let L : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ →ₗ[ℂ] Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
      { toFun := twoCopy (V.val : Matrix (Qubits n) (Qubits n) ℂ)
        map_add' := fun A B => by simp [twoCopy, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A => by simp [twoCopy] }
  show L (cav M) = _
  unfold cav
  rw [map_smul, map_sum]
  congr 1
  have : ∀ g : ProjectiveGroup n, L (twoCopy (rm g) M) = twoCopy (rm (lt V g)) M := fun g => by
    show twoCopy _ _ = _
    rw [tc_mul]; exact tc_congr (lt_rm V g).symm M
  simp only [this]
  exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 (lt_inj V)) (fun g => twoCopy (rm g) M)

lemma cav_avg (M : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ) : Avg (cav M) M := by
  have hc : (Fintype.card (ProjectiveGroup n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨comm_cl _ (fun o => cav_inv M ⟨UP o, UP_norm o⟩) (fun o o' h => cav_inv M ⟨UX o o' h, UX_norm o o' h⟩), ?_, ?_⟩
  · unfold cav
    rw [trace_smul, trace_sum]; simp only [tc_trace _ (rm_iso _)]
    simp [hc]
  · unfold cav
    rw [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum]; simp only [tc_trace_swap _ (rm_iso _)]
    simp [hc]
end avg

lemma avg_uniq {X : Type*} [Fintype X] [DecidableEq X] {T S M : Matrix (X × X) (X × X) ℂ} (h : Avg T M) (h' : Avg S M) : T = S := by
  obtain ⟨⟨a, b, hT⟩, t1, t2⟩ := h
  obtain ⟨⟨a', b', hS⟩, s1, s2⟩ := h'
  set d : ℂ := ((Fintype.card X : ℕ) : ℂ) with hd
  have tr1 : (1 : Matrix (X × X) (X × X) ℂ).trace = d ^ 2 := by rw [trace_one]; simp [hd]; ring
  have trs : (swap X).trace = d := by
    have : ∀ i j : X, (i = j ∧ j = i) ↔ i = j := fun i j => ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
    show ∑ p : X × X, swap X p p = _
    rw [Fintype.sum_prod_type]; simp [swap, this, hd]
  have sws : swap X * swap X = 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.mul_apply, swap, Fintype.sum_prod_type, ite_and, Matrix.one_apply, Prod.mk.injEq]
    simp [eq_comm]
  have E1 : (a - a') * d ^ 2 + (b - b') * d = 0 := by
    have : T.trace = S.trace := t1.trans s1.symm
    rw [hT, hS, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_smul, tr1, trs] at this
    simp only [smul_eq_mul] at this; linear_combination this
  have E2 : (a - a') * d + (b - b') * d ^ 2 = 0 := by
    have : (swap X * T).trace = (swap X * S).trace := t2.trans s2.symm
    rw [hT, hS] at this
    simp only [Matrix.mul_add, Matrix.mul_smul, sws, Matrix.mul_one, trace_add, trace_smul, tr1, trs, smul_eq_mul] at this
    linear_combination this
  have sub : T - S = (a - a') • (1 : Matrix (X × X) (X × X) ℂ) + (b - b') • swap X := by
    rw [hT, hS, sub_smul, sub_smul]; abel
  rw [← sub_eq_zero, sub]
  rcases Nat.lt_or_ge 1 (Fintype.card X) with hc | hc
  · have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (by omega : Fintype.card X ≠ 0)
    have d1 : d ^ 2 - 1 ≠ 0 := by
      intro h0
      have : ((Fintype.card X ^ 2 : ℕ) : ℂ) = (1 : ℕ) := by push_cast; linear_combination h0
      have := Nat.cast_injective this
      nlinarith
    have hb : b - b' = 0 := by
      have : (b - b') * (d * (d ^ 2 - 1)) = 0 := by linear_combination d * E2 - E1
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero d0 d1)
    have ha : a - a' = 0 := by
      rw [hb] at E2; simp at E2
      exact E2.resolve_right d0
    rw [ha, hb]; simp
  · have hs := Fintype.card_le_one_iff.1 hc
    ext ⟨i, j⟩ ⟨k, l⟩
    have hcard : Fintype.card X = 1 := le_antisymm hc (Fintype.card_pos_iff.2 ⟨i⟩)
    rw [hd, hcard] at E1
    rw [hs i j, hs k j, hs l j]
    simp [swap]; push_cast at E1; linear_combination E1
end MP
end

noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open QAlgorithms.Papers.Independent.Information100.P32 (purity)
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

namespace MP
/-- reindexing two-copy conjugations -/
lemma tc_re {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (U : Matrix Y Y ℂ) (M : Matrix (X × X) (X × X) ℂ) (i j : X × X) :
    twoCopy (fun a b => U (e a) (e b) : Matrix X X ℂ) M i j =
      twoCopy U (fun p q => M (e.symm p.1, e.symm p.2) (e.symm q.1, e.symm q.2)) (e i.1, e i.2) (e j.1, e j.2) := by
  simp only [twoCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  refine Fintype.sum_equiv (e.prodCongr e) _ _ fun x => ?_
  congr 1
  refine Fintype.sum_equiv (e.prodCongr e) _ _ fun y => ?_
  simp
  exact Or.inl rfl

lemma avg_re {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (T M : Matrix (X × X) (X × X) ℂ)
    (T' : Matrix (Y × Y) (Y × Y) ℂ) (hT : ∀ i j, T i j = T' (e i.1, e i.2) (e j.1, e j.2))
    (h : Avg T' (fun p q => M (e.symm p.1, e.symm p.2) (e.symm q.1, e.symm q.2))) : Avg T M := by
  obtain ⟨⟨a, b, h1⟩, h2, h3⟩ := h
  have st : ∀ N : Matrix (X × X) (X × X) ℂ, (swap X * N).trace = ∑ i : X × X, N (i.2, i.1) i := by
    intro N
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, swap, Fintype.sum_prod_type, ite_and]
    simp
  have st' : ∀ N : Matrix (Y × Y) (Y × Y) ℂ, (swap Y * N).trace = ∑ i : Y × Y, N (i.2, i.1) i := by
    intro N
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, swap, Fintype.sum_prod_type, ite_and]
    simp
  refine ⟨⟨a, b, ?_⟩, ?_, ?_⟩
  · ext ⟨i, j⟩ ⟨k, l⟩
    rw [hT, h1]
    simp [Matrix.one_apply, swap]
  · have e1 : T.trace = T'.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, hT]
      exact Equiv.sum_comp (e.prodCongr e) (fun i => T' i i)
    rw [e1, h2]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Equiv.sum_comp (e.prodCongr e).symm (fun i => M i i)
  · rw [st, st]; replace h3 := (st' T').symm.trans (h3.trans (st' _))
    rw [show (∑ i : X × X, T (i.2, i.1) i) = ∑ i : Y × Y, T' (i.2, i.1) i by
      simp only [hT]; exact Equiv.sum_comp (e.prodCongr e) (fun i => T' (i.2, i.1) i), h3]
    exact Equiv.sum_comp (e.prodCongr e).symm (fun i => M (i.2, i.1) i)

/-- register identification -/
def eF (m1 m2 : ℕ) : Fin (2^m1*2^m2) ≃ Qubits (m1+m2) :=
  finProdFinEquiv.symm.trans
      (((bitsEquivFin m1).symm.prodCongr (bitsEquivFin m2).symm).trans
        (qubitsAppendEquiv m1 m2).symm)

lemma cF_eq (m1 m2 : ℕ) (g : Clifford.ProjectiveGroup (m1+m2)) :
    cliffordOnFactors m1 m2 g = fun i j => rm g (eF m1 m2 i) (eF m1 m2 j) := rfl

lemma cF_iso (m1 m2 : ℕ) (g : Clifford.ProjectiveGroup (m1+m2)) : (cliffordOnFactors m1 m2 g)ᴴ * cliffordOnFactors m1 m2 g = 1 := by
  ext i j
  have := congrFun (congrFun (rm_iso g) (eF m1 m2 i)) (eF m1 m2 j)
  rw [Matrix.mul_apply] at this ⊢
  rw [← Equiv.sum_comp (eF m1 m2)] at this
  refine this.trans ?_
  simp [Matrix.one_apply]

lemma cF_avg (m1 m2 : ℕ) [Fintype (Clifford.ProjectiveGroup (m1+m2))]
    (M : Matrix (Fin (2^m1*2^m2) × Fin (2^m1*2^m2)) (Fin (2^m1*2^m2) × Fin (2^m1*2^m2)) ℂ) :
    Avg (((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℂ)⁻¹) •
        ∑ g : Clifford.ProjectiveGroup (m1+m2), twoCopy (cliffordOnFactors m1 m2 g) M) M := by
  refine avg_re (eF m1 m2) _ M _ (fun i j => ?_) (cav_avg _)
  unfold cav
  simp only [Matrix.smul_apply, Matrix.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun g _ => tc_re (eF m1 m2) (rm g) M i j

/-- a Clifford achieving the average decoupling bound -/
lemma cF_dec {R : Type*} [Fintype R] (m1 m2 : ℕ) [Fintype (Clifford.ProjectiveGroup (m1+m2))]
    {M : Matrix (R × Fin (2^m1*2^m2)) (R × Fin (2^m1*2^m2)) ℂ} (hM : M.IsHermitian) :
    ∃ g : Clifford.ProjectiveGroup (m1+m2), dev finProdFinEquiv M (cliffordOnFactors m1 m2 g) ≤ hs M / (2^m1 : ℕ) := by
  have h1 : 0 < 2^m1 := by positivity
  have h2 : 0 < 2^m2 := by positivity
  have hb := avg_bound finProdFinEquiv h1 h2 (cF_avg m1 m2 (M0 M)) _ _ (hs_nonneg _) (hs_nonneg _) (M0_tr hM) (M0_sw hM)
  set N : ℝ := ((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have e : (secL finProdFinEquiv (((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℂ)⁻¹) •
        ∑ g : Clifford.ProjectiveGroup (m1+m2), twoCopy (cliffordOnFactors m1 m2 g) (M0 M))).re =
      N⁻¹ * ∑ g : Clifford.ProjectiveGroup (m1+m2), (secL finProdFinEquiv (twoCopy (cliffordOnFactors m1 m2 g) (M0 M))).re := by
    rw [map_smul, map_sum, smul_eq_mul, show ((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℂ)⁻¹) = ((N⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum]
  rw [e] at hb
  by_contra hc; push Not at hc
  have h3 : ∀ g : Clifford.ProjectiveGroup (m1+m2), hs M / (2^m1 : ℕ) + hs (traceRight M) / (2^m2 : ℕ) <
      (secL finProdFinEquiv (twoCopy (cliffordOnFactors m1 m2 g) (M0 M))).re := fun g => by
    have := hc g
    unfold dev at this
    rw [dec_id finProdFinEquiv h1 h2 hM _ (cF_iso m1 m2 g)] at this
    linarith
  have h4 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Clifford.ProjectiveGroup (m1+m2)))) Finset.univ_nonempty (fun g _ => h3 g)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN] at h4
  have h5 := mul_lt_mul_of_pos_left h4 (inv_pos.2 hN0)
  rw [← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul] at h5
  linarith
end MP

theorem solution {R B : Type*} [Fintype R] [Fintype B]
    [DecidableEq R] [DecidableEq B] [Nonempty R] [Nonempty B]
    (m1 m2 : ℕ)
    (psi : EuclideanSpace ℂ (R × (Fin (2^m1*2^m2) × B))) (hpsi : IsState psi) :
    ∃ enumeration : Fintype (Clifford.ProjectiveGroup (m1+m2)),
    letI := enumeration
    (∀ M : Matrix (Fin (2^m1*2^m2) × Fin (2^m1*2^m2))
        (Fin (2^m1*2^m2) × Fin (2^m1*2^m2)) ℂ,
      (∫ U : Matrix.unitaryGroup (Fin (2^m1*2^m2)) ℂ,
        twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar (2^m1*2^m2))) =
      ((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℂ)⁻¹) •
        ∑ g : Clifford.ProjectiveGroup (m1+m2), twoCopy (cliffordOnFactors m1 m2 g) M) ∧
    ∃ g : Clifford.ProjectiveGroup (m1+m2),
    ∃ V : Matrix ((Fin (2^m1*2^m2) × B) × Fin (2^m2)) (Fin (2^m1) × B) ℂ,
      IsIso V ∧
      traceNorm (idTensorSuperop (conjSuperop (motherIsometry (cliffordOnFactors m1 m2 g) V))
        (pureDensity psi) - oneShotTarget (2^m1) (2^m2) (pureDensity psi)) ≤
      2 * Real.rpow
        ((2 * ((2^m1*2^m2 : ℕ) : ℝ) * (Fintype.card R : ℝ) / ((2^m1 : ℕ) : ℝ)^2) *
          (purity (marginalRA (pureDensity psi)) +
            2 * purity (traceLeft (marginalRA (pureDensity psi))) *
              purity (traceRight (marginalRA (pureDensity psi))))) (1/4 : ℝ) := by
  have hM : (marginalRA (pureDensity psi)).IsHermitian := by
    have : marginalRA (pureDensity psi) = mrg (fun p : (R × Fin (2^m1*2^m2)) × B => psi (p.1.1, (p.1.2, p.2))) := rfl
    rw [this]; exact mrg_herm _
  letI fi : Fintype (Clifford.ProjectiveGroup (m1+m2)) := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := cF_dec m1 m2 hM
  obtain ⟨V, hV, hb⟩ := oneshot_of (2^m1) (2^m2) (by positivity) (by positivity) psi hpsi (cliffordOnFactors m1 m2 g) (by convert cF_iso m1 m2 g) hg
  refine ⟨fi, fun M => ?_, g, V, hV, ?_⟩
  · refine avg_uniq (M := M) ?_ ?_
    · convert haar_avg M
    · convert cF_avg m1 m2 M
  · exact hb
