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
section revblock
open Matrix hiding swap
variable {R A B E : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- the adjoint of a partial isometry with projector initial space -/
lemma pi_adj {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] {J : Matrix K X ℂ}
    (hP : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J) : J * (Jᴴ * J) = J := by
  have h : hs (J - J * (Jᴴ * J)) = 0 := by
    have e := hs_eq (J - J * (Jᴴ * J))
    have : (J - J * (Jᴴ * J))ᴴ * (J - J * (Jᴴ * J)) = 0 := by
      have hh : (Jᴴ * J)ᴴ = Jᴴ * J := by simp
      rw [conjTranspose_sub, conjTranspose_mul, hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      have e1 : Jᴴ * (J * (Jᴴ * J)) = Jᴴ * J := by rw [← Matrix.mul_assoc, hP]
      have e2 : (Jᴴ * J) * Jᴴ * J = Jᴴ * J := by rw [Matrix.mul_assoc, hP]
      have e3 : (Jᴴ * J) * Jᴴ * (J * (Jᴴ * J)) = Jᴴ * J := by
        rw [Matrix.mul_assoc, e1, hP]
      rw [e1, e2, e3]; simp
    rw [this, trace_zero] at e; exact_mod_cast e.symm
  have h2 : ∀ i j, (J - J * (Jᴴ * J)) i j = 0 := by
    intro i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by positivity)).1 h i (Finset.mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h3 j (Finset.mem_univ j)
    simpa using h4
  ext i j; have := h2 i j; rw [Matrix.sub_apply, sub_eq_zero] at this; exact this.symm

variable {l q d : ℕ}

/-- Alice's local isometry: apply the channel dilation and prepare a blank message register -/
def Wst (N : Matrix (B × E) A ℂ) (hq : 0 < q) : Matrix (((B × E) × Fin q) × Fin l) (A × Fin l) ℂ :=
  Matrix.of fun x a => if x.1.2 = ⟨0, hq⟩ ∧ x.2 = a.2 then N x.1.1 a.1 else 0

lemma Wst_iso {N : Matrix (B × E) A ℂ} (hN : Nᴴ * N = 1) (hq : 0 < q) : (Wst (l := l) N hq)ᴴ * Wst (l := l) N hq = 1 := by
  ext ⟨a, t⟩ ⟨a', t'⟩
  have h := congrFun (congrFun hN a) a'
  rw [Matrix.mul_apply] at h ⊢
  simp only [Wst, conjTranspose_apply, of_apply, Fintype.sum_prod_type (α₁ := (B × E) × Fin q), Fintype.sum_prod_type (α₁ := B × E) (α₂ := Fin q)] at h ⊢
  have : ∀ (x : B × E) (z : Fin q) (s : Fin l), star (if z = ⟨0, hq⟩ ∧ s = t then N x a else 0) * (if z = ⟨0, hq⟩ ∧ s = t' then N x a' else 0) =
      if z = ⟨0, hq⟩ then (if s = t then (if t = t' then star (N x a) * N x a' else 0) else 0) else 0 := by
    intro x z s
    by_cases h1 : z = ⟨0, hq⟩ <;> by_cases h2 : s = t
    · subst h2; by_cases h3 : s = t' <;> simp [h1, h3]
    · simp [h1, h2]
    · simp [h1]
    · simp [h1]
  simp only [this]
  have e : ∀ x : B × E, ∑ z : Fin q, ∑ s : Fin l, (if z = ⟨0, hq⟩ then (if s = t then (if t = t' then star (N x a) * N x a' else 0) else 0) else 0) =
      if t = t' then star (N x a) * N x a' else 0 := by
    intro x
    rw [Finset.sum_eq_single ⟨0, hq⟩]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [e]
  by_cases h3 : t = t'
  · simp only [h3, if_true]; rw [h]; simp [Matrix.one_apply, h3]
  · simp [h3, Matrix.one_apply]

/-- decoding stage of the reversed protocol -/
def Rst (S : Superop (((B × E) × Fin q) × Fin l) (Fin q × E)) (D : Superop (Fin q × Fin l) B) :
    Superop ((R × Fin l) × (((B × E) × Fin q) × Fin l)) (R × (E × B)) :=
  fun M i j => D (fun k k' => S (fun x y => M ((i.1, k.2), x) ((j.1, k'.2), y)) (k.1, i.2.1) (k'.1, j.2.1)) i.2.2 j.2.2

lemma Rst_ch {S : Superop (((B × E) × Fin q) × Fin l) (Fin q × E)} {D : Superop (Fin q × Fin l) B} (hS : IsChannel S) (hD : IsChannel D) :
    IsChannel (Rst (R := R) S D) := by
  let e1 : (R × Fin l) × (Fin q × E) ≃ (R × E) × (Fin q × Fin l) :=
    { toFun := fun x => ((x.1.1, x.2.2), (x.2.1, x.1.2))
      invFun := fun y => ((y.1.1, y.2.2), (y.2.1, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ch_comp (ch_reindex (Equiv.prodAssoc R E B)) (ch_comp (ch_tensor hD) (ch_comp (ch_reindex e1) (ch_tensor hS)))

/-- amplitude of a source together with a maximally entangled pair and a blank register -/
def Fst (hq : 0 < q) (u : R × (B × E) → ℂ) : (R × Fin l) × (((B × E) × Fin q) × Fin l) → ℂ :=
  fun p => (if p.2.1.2 = ⟨0, hq⟩ then u (p.1.1, p.2.1.1) else 0) * if p.1.2 = p.2.2 then ((√l)⁻¹ : ℂ) else 0

/-- appending the pair and the blank register is a channel -/
lemma app_ch (hl : 0 < l) (hq : 0 < q) : ∃ Φ : Superop (R × (B × E)) ((R × Fin l) × (((B × E) × Fin q) × Fin l)), IsChannel Φ ∧
    ∀ u, Φ (ou u u) = ou (Fst hq u) (Fst hq u) := by
  let W : Matrix ((R × Fin l) × (((B × E) × Fin q) × Fin l)) (R × (B × E)) ℂ :=
    Matrix.of fun p x => Fst hq (fun y => if y = x then 1 else 0) p
  have ha : ((√l)⁻¹ : ℂ) * ((√l)⁻¹ : ℂ) = (l : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨conjSuperop W, ch_conj ?_, fun u => ?_⟩
  · ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : (R × Fin l) × (((B × E) × Fin q) × Fin l) ≃ (Fin q × (Fin l × Fin l)) × (R × (B × E)) :=
      { toFun := fun p => ((p.2.1.2, (p.1.2, p.2.2)), (p.1.1, p.2.1.1))
        invFun := fun y => ((y.2.1, y.1.2.1), ((y.2.2, y.1.1), y.1.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun i => if i.1.1 = ⟨0, hq⟩ then (if i.1.2.1 = i.1.2.2 then (if i.2 = x then (if x = y then (l:ℂ)⁻¹ else 0) else 0) else 0) else 0)]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := Fin q), Finset.sum_eq_single ⟨0, hq⟩]
      · simp only [if_true, Fintype.sum_prod_type (α₁ := Fin l)]
        have h1 : ∀ s s' : Fin l, ∑ p : R × (B × E), (if s = s' then (if p = x then (if x = y then (l:ℂ)⁻¹ else 0) else 0) else 0) =
            if s = s' then (if x = y then (l:ℂ)⁻¹ else 0) else 0 := by
          intro s s'; split_ifs <;> simp
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        split_ifs <;> simp [hl0]
      · intro b _ hb; simp [hb]
      · simp
    · rintro ⟨⟨r, s⟩, ⟨p, z⟩, s'⟩
      simp only [conjTranspose_apply, of_apply, W, Fst, e, Equiv.coe_fn_mk]
      by_cases h0 : z = ⟨0, hq⟩
      · by_cases h1 : s = s' <;> by_cases h2 : (r, p) = x <;> by_cases h3 : (r, p) = y
        · subst h2; subst h3; simp [h0, h1, ha]
        · have : x ≠ y := fun h => h3 (h2.trans h)
          simp [h0, h1, h3, this]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        all_goals simp [h1]
      · simp [h0]
  · rw [conjSuperop, ou_conj2]
    have : W *ᵥ u = Fst hq u := by
      ext p
      simp only [mulVec, dotProduct, W, of_apply, Fst]
      split_ifs <;> simp
      exact mul_comm _ _
    rw [this]

/-- the protocol on the true source -/
lemma rev_e1 (hq : 0 < q) (S : Superop (((B × E) × Fin q) × Fin l) (Fin q × E)) (D : Superop (Fin q × Fin l) B)
    (v : R × (B × E) → ℂ) (N : Matrix (B × E) A ℂ) (s : R × A → ℂ) (hs1 : ∀ r x, ∑ a, N x a * s (r, a) = v (r, x)) :
    reverseOutput (fun M i j => S (conjSuperop (Wst (l := l) N hq) M) (i.2, i.1) (j.2, j.1)) D (ou s s) = Rst S D (ou (Fst hq v) (Fst hq v)) := by
  have h2 : ∀ (r : R) (t : Fin l), Wst N hq *ᵥ (fun a : A × Fin l => s (r, a.1) * if a.2 = t then ((√l)⁻¹ : ℂ) else 0) =
      fun x => Fst hq v ((r, t), x) := by
    intro r t
    ext x
    simp only [mulVec, dotProduct, Wst, of_apply, Fst, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    by_cases h0 : x.1.2 = ⟨0, hq⟩
    · simp only [h0, true_and, if_true, ← hs1]
      rw [Finset.sum_eq_single x.2]
      · simp only [if_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h3 : t = x.2
        · simp [h3]; ring
        · simp [h3, Ne.symm h3]
      · intro z _ hz; simp [hz.symm]
      · simp
    · simp [h0]
  have key : ∀ (r r' : R) (t t' : Fin l), conjSuperop (Wst (l := l) N hq) (fun a a' => assistedInput l (ou s s) (r, (a, t)) (r', (a', t'))) =
      fun x y => ou (Fst hq v) (Fst hq v) ((r, t), x) ((r', t'), y) := by
    intro r r' t t'
    have h1 : (fun a a' => assistedInput l (ou s s) (r, (a, t)) (r', (a', t')) : Matrix (A × Fin l) (A × Fin l) ℂ) =
        ou (fun a : A × Fin l => s (r, a.1) * if a.2 = t then ((√l)⁻¹ : ℂ) else 0) (fun a => s (r', a.1) * if a.2 = t' then ((√l)⁻¹ : ℂ) else 0) := by
      ext a a'
      simp only [assistedInput, epr_ou, ou, map_mul]; ring
    rw [h1, conjSuperop, ou_conj2, h2, h2]; rfl
  ext ⟨r, e, b⟩ ⟨r', e', b'⟩
  have : ∀ k k' : Fin q × Fin l, S (conjSuperop (Wst N hq) (fun a a' => assistedInput l (ou s s) (r, (a, k.2)) (r', (a', k'.2)))) (k.1, e) (k'.1, e') =
      S (fun x y => ou (Fst hq v) (Fst hq v) ((r, k.2), x) ((r', k'.2), y)) (k.1, e) (k'.1, e') := fun k k' => by rw [key]
  exact congrFun (congrFun (congrArg D (funext fun k => funext fun k' => this k k')) b) b'

/-- decoding the ideal state recovers the source -/
lemma rev_e2 (f : Fin q × Fin l ≃ Fin d) (S : Superop (((B × E) × Fin q) × Fin l) (Fin q × E)) (D : Superop (Fin q × Fin l) B)
    (V : Matrix (((B × E) × Fin q) × Fin l) (Fin q × E) ℂ) (U : Matrix (Fin d) (Fin d) ℂ) (J : Matrix (Fin d) B ℂ)
    (hS2 : ∀ x y, S (ou (V *ᵥ x) (V *ᵥ y)) = ou x y)
    (hD2 : ∀ x y : B → ℂ, D (ou (fun i => (U *ᵥ (J *ᵥ x)) (f i)) (fun i => (U *ᵥ (J *ᵥ y)) (f i))) = ou ((Jᴴ * J) *ᵥ x) ((Jᴴ * J) *ᵥ y))
    (u : R × (B × E) → ℂ) (hJu : (Jᴴ * J) * wA u = wA u) (Ψ : (R × Fin l) × (((B × E) × Fin q) × Fin l) → ℂ)
    (hΨ : Ψ = fun p => ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * cw J u ((p.1.1, a), b)) :
    Rst S D (ou Ψ Ψ) = idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou u u) := by
  let x0 : R → Fin l → Fin q × E → ℂ := fun r t k => ∑ a, U (f (k.1, t)) a * cw J u ((r, a), k.2)
  have h1 : ∀ (r : R) (t : Fin l), (fun x => Ψ ((r, t), x)) = V *ᵥ x0 r t := by
    intro r t; ext x; simp only [hΨ, mulVec, dotProduct, Fintype.sum_prod_type, x0]
  have h2 : ∀ (r r' : R) (t t' : Fin l), S (fun x y => ou Ψ Ψ ((r, t), x) ((r', t'), y)) = ou (x0 r t) (x0 r' t') := by
    intro r r' t t'
    have : (fun x y => ou Ψ Ψ ((r, t), x) ((r', t'), y) : Matrix (((B × E) × Fin q) × Fin l) (((B × E) × Fin q) × Fin l) ℂ) =
        ou (V *ᵥ x0 r t) (V *ᵥ x0 r' t') := by rw [← h1, ← h1]; rfl
    rw [this, hS2]
  have h3 : ∀ r e, (fun i : Fin q × Fin l => x0 r i.2 (i.1, e)) = fun i => (U *ᵥ (J *ᵥ fun b => u (r, (b, e)))) (f i) := by
    intro r e; ext i
    simp only [x0, Prod.mk.eta, mulVec, dotProduct, cw]
  have h4 : ∀ r e, (Jᴴ * J) *ᵥ (fun b => u (r, (b, e))) = fun b => u (r, (b, e)) := by
    intro r e; ext b
    have := congrFun (congrFun hJu b) (r, e)
    simpa [Matrix.mul_apply, wA, mulVec, dotProduct] using this
  ext ⟨r, e, b⟩ ⟨r', e', b'⟩
  have e3 : (fun k k' : Fin q × Fin l => S (fun x y => ou Ψ Ψ ((r, k.2), x) ((r', k'.2), y)) (k.1, e) (k'.1, e')) =
      ou (fun i => (U *ᵥ (J *ᵥ fun b => u (r, (b, e)))) (f i)) (fun i => (U *ᵥ (J *ᵥ fun b => u (r', (b, e')))) (f i)) := by
    rw [← h3, ← h3]; ext k k'; rw [h2]; rfl
  have e4 := congrArg D e3
  rw [hD2, h4, h4] at e4
  exact congrFun (congrFun e4 b) b'

set_option maxHeartbeats 800000 in
/-- one block of the reversed mother protocol -/
lemma rev_block (hl : 0 < l) (hq : 0 < q) (f : Fin q × Fin l ≃ Fin d)
    (u v : R × (B × E) → ℂ) (hu : nsq u = 1) (PR : Matrix R R ℂ) (hPR : PR * wR u = wR u)
    (J : Matrix (Fin d) B ℂ) (hJ : (Jᴴ * J) * (Jᴴ * J) = Jᴴ * J) (hJu : (Jᴴ * J) * wA u = wA u)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (N : Matrix (B × E) A ℂ) (hN : Nᴴ * N = 1) (s : R × A → ℂ) (hs1 : ∀ r x, ∑ a, N x a * s (r, a) = v (r, x))
    [Nonempty B] [Nonempty E] :
    ∃ Enc : Superop (A × Fin l) (E × Fin q), IsChannel Enc ∧ ∃ Dec : Superop (Fin q × Fin l) B, IsChannel Dec ∧
      traceNorm (reverseOutput Enc Dec (ou s s) - idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou v v)) ≤
        2 * traceNorm (ou u u - ou v v) + 2 * √(√(hs PR * l * dev f (mrg (cw J u)) U)) := by
  obtain ⟨w1, w2, w3⟩ := cw_mrg rfl hJu
  set w := cw J u with hw
  let g : R × ((B × E) × Fin q) → ℂ := fun p => if p.2.2 = ⟨0, hq⟩ then u (p.1, p.2.1) else 0
  obtain ⟨V, hV, hb⟩ := core f hq hl w (w1.trans hu) g (by
      intro r r'
      rw [← w2]
      simp only [mrg, g, Fintype.sum_prod_type (α₂ := Fin q), dotProduct, wR, of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp) PR (by
      intro r a b
      have : ∀ r x, ∑ r', PR r r' * u (r', (x, b)) = u (r, (x, b)) := fun r x => by
        have := congrFun (congrFun hPR r) (x, b); simpa [Matrix.mul_apply, wR] using this
      simp only [hw, cw, ← this r, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) U hU (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card B * l := Nat.mul_pos Fintype.card_pos hl
      calc q * Fintype.card E ≤ q * Fintype.card E * (Fintype.card B * l) := Nat.le_mul_of_pos_right _ h1
        _ = _ := by ring)
  set Ψ := (fun p : (R × Fin l) × (((B × E) × Fin q) × Fin l) =>
            ∑ k, ∑ b, V p.2 (k, b) * ∑ a, U (f (k, p.1.2)) a * w ((p.1.1, a), b)) with hΨ
  have hVh : ((Vᴴ)ᴴ * Vᴴ) * ((Vᴴ)ᴴ * Vᴴ) = (Vᴴ)ᴴ * Vᴴ := by
    rw [conjTranspose_conjTranspose]
    calc _ = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  obtain ⟨e0⟩ := ‹Nonempty E›
  obtain ⟨b0⟩ := ‹Nonempty B›
  let fb : Fin q × E → ℂ := fun x => if x = (⟨0, hq⟩, e0) then 1 else 0
  have hfb : nsq fb = 1 := by simp [nsq, fb, apply_ite]
  let fb' : B → ℂ := fun x => if x = b0 then 1 else 0
  have hfb' : nsq fb' = 1 := by simp [nsq, fb', apply_ite]
  let S : Superop (((B × E) × Fin q) × Fin l) (Fin q × E) := compS Vᴴ fb
  have hS : IsChannel S := compS_ch hVh hfb
  have hJa := pi_adj hJ
  have hJJ : ((Jᴴ)ᴴ * Jᴴ) * ((Jᴴ)ᴴ * Jᴴ) = (Jᴴ)ᴴ * Jᴴ := by
    rw [conjTranspose_conjTranspose]
    calc _ = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJa]
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hU
  let Dec : Superop (Fin q × Fin l) B := fun M => compS Jᴴ fb' (conjSuperop Uᴴ (fun i j => M (f.symm i) (f.symm j)))
  have hDec : IsChannel Dec := ch_comp (compS_ch hJJ hfb') (ch_comp (ch_conj hUU) (ch_reindex f))
  let Enc : Superop (A × Fin l) (E × Fin q) := fun M i j => S (conjSuperop (Wst N hq) M) (i.2, i.1) (j.2, j.1)
  have hEnc : IsChannel Enc := ch_comp (ch_reindex (Equiv.prodComm (Fin q) E)) (ch_comp hS (ch_conj (Wst_iso hN hq)))
  refine ⟨Enc, hEnc, Dec, hDec, ?_⟩
  have e1 : reverseOutput Enc Dec (ou s s) = Rst S Dec (ou (Fst hq v) (Fst hq v)) := rev_e1 hq S Dec v N s hs1
  have hS2 : ∀ x y, S (ou (V *ᵥ x) (V *ᵥ y)) = ou x y := by
    intro x y
    show compS Vᴴ fb _ = _
    rw [compS_ou (P := V * Vᴴ) (by rw [conjTranspose_conjTranspose]) fb _ _ (by
      rw [mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]), mulVec_mulVec, mulVec_mulVec, hV, one_mulVec, one_mulVec]
  have hD2 : ∀ x y : B → ℂ, Dec (ou (fun i => (U *ᵥ (J *ᵥ x)) (f i)) (fun i => (U *ᵥ (J *ᵥ y)) (f i))) = ou ((Jᴴ * J) *ᵥ x) ((Jᴴ * J) *ᵥ y) := by
    intro x y
    show compS Jᴴ fb' (conjSuperop Uᴴ (fun i j => ou (fun i => (U *ᵥ (J *ᵥ x)) (f i)) (fun i => (U *ᵥ (J *ᵥ y)) (f i)) (f.symm i) (f.symm j))) = _
    have : (fun i j => ou (fun i => (U *ᵥ (J *ᵥ x)) (f i)) (fun i => (U *ᵥ (J *ᵥ y)) (f i)) (f.symm i) (f.symm j) : Matrix (Fin d) (Fin d) ℂ) =
        ou (U *ᵥ (J *ᵥ x)) (U *ᵥ (J *ᵥ y)) := by
      ext i j; simp only [ou, Equiv.apply_symm_apply]
    rw [this, conjSuperop, ou_conj2, mulVec_mulVec, mulVec_mulVec _ Uᴴ, hU, one_mulVec, one_mulVec,
      compS_ou (P := J * Jᴴ) (by rw [conjTranspose_conjTranspose]) fb' _ _ (by rw [mulVec_mulVec, Matrix.mul_assoc, hJa]), mulVec_mulVec, mulVec_mulVec]
  have e2 : Rst S Dec (ou Ψ Ψ) = idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou u u) :=
    rev_e2 f S Dec V U J hS2 hD2 u hJu Ψ (by rw [hΨ])
  clear_value S Dec Enc Ψ
  have hRc := Rst_ch (R := R) hS hDec
  obtain ⟨Ap, hAp, hApu⟩ := app_ch (R := R) (B := B) (E := E) hl hq
  have t1 : traceNorm (Rst S Dec (ou (Fst hq v) (Fst hq v)) - Rst S Dec (ou (Fst hq u) (Fst hq u))) ≤ traceNorm (ou v v - ou u u) := by
    refine (tn_ch_sub hRc _ _).trans ?_
    rw [← hApu, ← hApu]; exact tn_ch_sub hAp _ _
  have t2 : traceNorm (Rst S Dec (ou (Fst hq u) (Fst hq u)) - Rst S Dec (ou Ψ Ψ)) ≤ 2 * √(√(hs PR * l * dev f (mrg w) U)) := by
    refine (tn_ch_sub hRc _ _).trans ?_
    rw [tn_sub_comm]; exact hb
  have t3 : traceNorm (idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou u u) - idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou v v)) ≤ traceNorm (ou u u - ou v v) :=
    tn_ch_sub (Φ := idTensorSuperop (R := R) (QAlgorithms.Papers.Independent.Dependency50.P19.flip : Superop (B × E) (E × B))) (ch_tensor (ch_reindex (Equiv.prodComm B E))) _ _
  rw [e2] at t2
  rw [e1]
  have s1 := tn_tri (Rst S Dec (ou (Fst hq v) (Fst hq v))) (Rst S Dec (ou (Fst hq u) (Fst hq u))) (idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou v v))
  have s2 := tn_tri (Rst S Dec (ou (Fst hq u) (Fst hq u))) (idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou u u)) (idTensorSuperop QAlgorithms.Papers.Independent.Dependency50.P19.flip (ou v v))
  rw [tn_sub_comm (ou v v)] at t1
  linarith
end revblock

section revn
open Matrix hiding swap
variable {R A B E : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- n-copy dilation -/
def Nn (n : ℕ) (N : Matrix (B × E) A ℂ) : Matrix ((Fin n → B) × (Fin n → E)) (Fin n → A) ℂ :=
  Matrix.of fun x a => ∏ t, N (x.1 t, x.2 t) (a t)

lemma Nn_iso {N : Matrix (B × E) A ℂ} (hN : Nᴴ * N = 1) (n : ℕ) : (Nn n N)ᴴ * Nn n N = 1 := by
  rw [← tp_one (X := A), ← hN]
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, Nn, of_apply, tp, Fintype.sum_prod_type, star_prod, ← Finset.prod_mul_distrib]
  exact psum2 (fun t b e => star (N (b, e) (a t)) * N (b, e) (a' t))

lemma Nn_src (n : ℕ) (N : Matrix (B × E) A ℂ) (psi : EuclideanSpace ℂ (R × A)) (r : Fin n → R) (x) :
    ∑ a : Fin n → A, Nn n N x a * ∏ t, psi (r t, a t) = bv n (channelSource N psi) (r, x) := by
  obtain ⟨b, e⟩ := x
  simp only [Nn, of_apply, bv_apply, ← Finset.prod_mul_distrib, channelSource]
  exact psum (fun t a => N (b t, e t) a * psi (r t, a))

lemma chs_state {N : Matrix (B × E) A ℂ} (hN : Nᴴ * N = 1) {psi : EuclideanSpace ℂ (R × A)} (h : IsState psi) : IsState (channelSource N psi) := by
  apply state_of
  have h1 := nsq_state h
  have e : ∀ r, nsq (fun x => channelSource N psi (r, x)) = nsq (fun a => psi (r, a)) := by
    intro r
    have e2 : (fun x => channelSource N psi (r, x)) = N *ᵥ fun a => psi (r, a) := rfl
    have : (nsq (N *ᵥ fun a => psi (r, a)) : ℂ) = nsq (fun a => psi (r, a)) := by
      rw [← nsq_dot, ← nsq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hN, one_mulVec]
    rw [e2]; exact_mod_cast this
  have sp1 : ∀ (w : R × (B × E) → ℂ), nsq w = ∑ r, nsq (fun y => w (r, y)) := by
    intro w; simp only [nsq, Fintype.sum_prod_type]
  have sp2 : ∀ (w : R × A → ℂ), nsq w = ∑ r, nsq (fun y => w (r, y)) := by
    intro w; simp only [nsq, Fintype.sum_prod_type]
  rw [sp1, ← h1, sp2]
  exact Finset.sum_congr rfl fun r _ => e r

/-- dimension choices with upper bounds on both registers -/
lemma rev_dims {HA HB HR δ η : ℝ} {n : ℕ} (hδ : 0 < δ) (t1 : HR ≤ HA + HB) (t3 : HB ≤ HR + HA)
    (h1 : 1 ≤ n * (δ / 2)) (h2 : (2:ℝ) ^ (-(n:ℝ) * (δ / 4)) ≤ η) :
    ∃ l q : ℕ, 0 < l ∧ 0 < q ∧ Real.logb 2 q ≤ n * ((HR + HA - HB) / 2 + δ) ∧ Real.logb 2 l ≤ n * ((HA + HB - HR) / 2 + δ) ∧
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
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hy0]
    refine hy2.trans ?_
    have : 2 * y = (2:ℝ) ^ (1 + (n:ℝ) * ((HA + HB - HR) / 2)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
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
end revn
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
section gen
open Matrix hiding swap
variable {X : Type*} [Fintype X]

lemma nm_smul {c : ℝ} (hc : 0 ≤ c) (v : X → ℂ) : nm ((c : ℂ) • v) = c * nm v := by
  unfold nm
  rw [nsq_smul, Complex.norm_real, Real.norm_of_nonneg hc, Real.sqrt_mul (by positivity), Real.sqrt_sq hc]

lemma npr_smul {c : ℝ} (hc : 0 < c) (P : Matrix X X ℂ) (v : X → ℂ) : npr P ((c : ℂ) • v) = npr P v := by
  unfold npr
  rw [mulVec_smul, nm_smul hc.le, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [mul_inv, mul_comm (c : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ this, mul_one]

lemma npr_npr (T P : Matrix X X ℂ) (v : X → ℂ) (h : 0 < nm (P *ᵥ v)) : npr T (npr P v) = npr (T * P) v := by
  have : npr P v = (((nm (P *ᵥ v))⁻¹ : ℝ) : ℂ) • (P *ᵥ v) := by unfold npr; push_cast; rfl
  rw [this, npr_smul (inv_pos.2 h)]
  unfold npr; rw [mulVec_mulVec]

lemma npr_nm (T P : Matrix X X ℂ) (v : X → ℂ) (h : 0 < nm (P *ᵥ v)) : nm (T *ᵥ npr P v) = nm ((T * P) *ᵥ v) / nm (P *ᵥ v) := by
  have : npr P v = (((nm (P *ᵥ v))⁻¹ : ℝ) : ℂ) • (P *ᵥ v) := by unfold npr; push_cast; rfl
  rw [this, mulVec_smul, nm_smul (inv_pos.2 h).le, mulVec_mulVec]; field_simp

lemma npr_ip {P : Matrix X X ℂ} (hP : Pᴴ = P) (hPP : P * P = P) {v : X → ℂ}
    (h : 0 < nm (P *ᵥ v)) : star (npr P v) ⬝ᵥ v = (nm (P *ᵥ v) : ℂ) := by
  rw [npr, star_smul, smul_dotProduct, proj_dot hP hPP, ← nm_sq]
  have h0 : (nm (P *ᵥ v) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [star_inv₀, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
  push_cast; field_simp

lemma tr_ou {T : Matrix X X ℂ} (hP : Tᴴ = T) (hPP : T * T = T) (v : X → ℂ) : (T * ou v v).trace.re = nsq (T *ᵥ v) := by
  have h := proj_dot hP hPP v
  have h2 : (T * ou v v).trace = star (star (T *ᵥ v) ⬝ᵥ v) := by
    simp only [trace, diag_apply, Matrix.mul_apply, ou, of_apply, dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mulVec,
      Finset.sum_mul, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Complex.conj_conj]; ring
  rw [h2, h]; simp

lemma nsq_sum {G : Type*} [Fintype G] (M : G → Matrix X X ℂ) (h1 : ∀ g, (M g)ᴴ = M g) (h2 : ∀ g, M g * M g = M g)
    {S : Matrix X X ℂ} (s1 : Sᴴ = S) (s2 : S * S = S) (h : S = ∑ g, M g) (v : X → ℂ) :
    nsq (S *ᵥ v) = ∑ g, nsq (M g *ᵥ v) := by
  rw [← tr_ou s1 s2, h, Matrix.sum_mul, trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun g _ => tr_ou (h1 g) (h2 g) v

lemma pick {G : Type*} [Fintype G] (q r : G → ℝ) {e α : ℝ} (h0 : ∀ g, r g ≤ q g) (hq : 1 - e ≤ ∑ g, q g) (hd : ∑ g, (q g - r g) ≤ e)
    (hα : 0 < α) (hα1 : α < 1/3) (he : e ≤ α / 8) : ∃ g, 1 / (2 * (Fintype.card G : ℝ)) ≤ q g ∧ (1 - α) * q g ≤ r g := by
  have hG : 0 < Fintype.card G := by
    rcases Nat.eq_zero_or_pos (Fintype.card G) with h | h
    · have := Fintype.card_eq_zero_iff.1 h
      simp at hq; linarith
    · exact h
  have hG' : (0:ℝ) < Fintype.card G := by exact_mod_cast hG
  have : 0 < ∑ g, (q g - (q g - r g) / α - 1 / (2 * (Fintype.card G : ℝ))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have e1 : (Fintype.card G : ℝ) * (1 / (2 * (Fintype.card G : ℝ))) = 1/2 := by field_simp
    have e2 : (∑ g, (q g - r g)) / α ≤ 1/8 := by rw [div_le_iff₀ hα]; linarith
    rw [e1]; linarith
  obtain ⟨g, hg⟩ : ∃ g, 0 < q g - (q g - r g) / α - 1 / (2 * (Fintype.card G : ℝ)) := by
    by_contra hc; push Not at hc
    exact absurd (Finset.sum_nonpos fun g _ => hc g) (not_le.2 this)
  have h3 : 0 ≤ (q g - r g) / α := div_nonneg (by linarith [h0 g]) hα.le
  have h4 : 0 < 1 / (2 * (Fintype.card G : ℝ)) := by positivity
  refine ⟨g, by linarith, ?_⟩
  have h5 : (q g - r g) / α ≤ q g := by linarith
  rw [div_le_iff₀ hα] at h5; linarith

lemma poly_exp (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ((n:ℝ) + 1) ^ k ≤ (2:ℝ) ^ ((n:ℝ) * δ) := by
  have h1 : (1:ℝ) < (2:ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have h2 := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k h1).def (c := (1/2) ^ k) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N + 1, fun n hn => ?_⟩
  have h3 := hN n (by omega)
  have e : (2:ℝ) ^ ((n:ℝ) * δ) = ((2:ℝ) ^ δ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
  rw [e]
  calc ((n:ℝ) + 1) ^ k ≤ (2 * n) ^ k := by gcongr; linarith
    _ = 2 ^ k * (n:ℝ) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * ((1/2) ^ k * ((2:ℝ) ^ δ) ^ n) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
end gen

section ty
open Matrix hiding swap
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (D : Spectrum X)

lemma count_le (z : Fin n → X) (x : X) : count z x ≤ n := by
  unfold count; exact (Finset.card_filter_le _ _).trans (by simp)

lemma typ_congr {τ : ℝ} {z w : Fin n → X} (h : ∀ x, count w x = count z x) (hz : Typical D n τ z) : Typical D n τ w := by
  refine ⟨fun t => ?_, fun x => by rw [h x]; exact hz.2 x⟩
  have h1 : 0 < count w (w t) := Finset.card_pos.2 ⟨t, by simp⟩
  rw [h] at h1
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h1
  have := hz.1 s
  rwa [(Finset.mem_filter.1 hs).2] at this

open Classical in
/-- indicator of a typical type class -/
def cls (τ : ℝ) (g : X → Fin (n+1)) (z : Fin n → X) : ℝ := if Typical D n τ z ∧ ∀ x, count z x = g x then 1 else 0

lemma cls_sum (τ : ℝ) (z : Fin n → X) : ∑ g, cls D τ g z = ind D n τ z := by
  classical
  unfold cls ind
  by_cases h : Typical D n τ z
  · rw [Finset.sum_eq_single (fun x => (⟨count z x, Nat.lt_succ_of_le (count_le z x)⟩ : Fin (n+1)))]
    · simp [h]
    · intro g _ hg
      rw [if_neg]; rintro ⟨-, h2⟩
      exact hg (funext fun x => Fin.ext (h2 x).symm)
    · simp
  · simp [h]

lemma cls_sq (τ : ℝ) (g : X → Fin (n+1)) (z : Fin n → X) : cls D τ g z * cls D τ g z = cls D τ g z := by
  unfold cls; split_ifs <;> simp
lemma cls_ind (τ : ℝ) (g : X → Fin (n+1)) (z : Fin n → X) : cls D τ g z * ind D n τ z = cls D τ g z := by
  unfold cls ind; split_ifs <;> simp_all
lemma cls_abs (τ : ℝ) (g : X → Fin (n+1)) (z : Fin n → X) : |cls D τ g z| ≤ 1 := by
  unfold cls; split_ifs <;> simp

lemma sfn_sum {G : Type*} [Fintype G] (φ : G → (Fin n → X) → ℝ) : ∑ g, sfn D n (φ g) = sfn D n (fun z => ∑ g, φ g z) := by
  ext i j
  simp only [Matrix.sum_apply, sfn_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast; rw [Finset.sum_mul]

lemma cls_proj {τ : ℝ} {g : X → Fin (n+1)} {z : Fin n → X} (hz : Typical D n τ z) (hg : ∀ x, count z x = g x) :
    spectralTypeProjector D z = sfn D n (cls D τ g) := by
  ext i j
  rw [sfn_apply]
  unfold spectralTypeProjector cls
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (∀ x, count w x = count z x) ↔ (Typical D n τ w ∧ ∀ x, count w x = g x) := by
    constructor
    · intro h; exact ⟨typ_congr D h hz, fun x => by rw [h, hg]⟩
    · rintro ⟨-, h⟩ x; rw [h, hg]
  by_cases hw : ∀ x, count w x = count z x
  · rw [if_pos hw, if_pos (this.1 hw)]; simp
  · rw [if_neg hw, if_neg (fun h => hw (this.2 h))]; simp

variable {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R] [DecidableEq B]

lemma k3_sum {A G : Type*} [Fintype A] [Fintype G] (PR : Matrix R R ℂ) (S : G → Matrix A A ℂ) (PB : Matrix B B ℂ) :
    k3 PR (∑ g, S g) PB = ∑ g, k3 PR (S g) PB := by
  ext i j
  simp only [k3, kronecker, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

/-- selection of a good type -/
lemma good_ty (τ : ℝ) {PR : Matrix R R ℂ} {PB : Matrix B B ℂ} (r1 : PRᴴ = PR) (r2 : PR * PR = PR) (r3 : Con PR)
    (b1 : PBᴴ = PB) (b2 : PB * PB = PB) (b3 : Con PB) {v : R × ((Fin n → X) × B) → ℂ} (hv : nsq v = 1) {α : ℝ} (hα : 0 < α) (hα1 : α < 1/3)
    (he : nsq (v - k3 PR (tpj D n τ) PB *ᵥ v) ≤ α / 8) :
    ∃ g : X → Fin (n+1), 1 / (2 * ((n:ℝ) + 1) ^ Fintype.card X) ≤ nsq (k3 1 (sfn D n (cls D τ g)) 1 *ᵥ v) ∧
      (1 - α) * nsq (k3 1 (sfn D n (cls D τ g)) 1 *ᵥ v) ≤ nsq (k3 PR (sfn D n (cls D τ g)) PB *ᵥ v) := by
  obtain ⟨a1, a2, a3⟩ := ind_proj D n τ
  have hs : tpj D n τ = ∑ g, sfn D n (cls D τ g) := by
    rw [sfn_sum]; unfold tpj; congr 1; ext z; exact (cls_sum D τ z).symm
  have c1 : ∀ g : X → Fin (n+1), (sfn D n (cls D τ g))ᴴ = sfn D n (cls D τ g) := fun g => sfn_herm D _
  have c2 : ∀ g : X → Fin (n+1), sfn D n (cls D τ g) * sfn D n (cls D τ g) = sfn D n (cls D τ g) := fun g => by
    rw [sfn_mul]; congr 1; ext z; exact cls_sq D τ g z
  have q1 := nsq_sum (fun g => k3 (1 : Matrix R R ℂ) (sfn D n (cls D τ g)) (1 : Matrix B B ℂ))
    (fun g => by rw [k3_star, c1]; simp) (fun g => by rw [k3_mul, c2]; simp)
    (S := k3 1 (tpj D n τ) 1) (by rw [k3_star]; unfold tpj; rw [a1]; simp) (by rw [k3_mul]; unfold tpj; rw [a2]; simp) (by rw [hs, k3_sum]) v
  have q2 := nsq_sum (fun g => k3 PR (sfn D n (cls D τ g)) PB)
    (fun g => by rw [k3_star, c1, r1, b1]) (fun g => by rw [k3_mul, c2, r2, b2])
    (S := k3 PR (tpj D n τ) PB) (by rw [k3_star]; unfold tpj; rw [a1, r1, b1]) (by rw [k3_mul]; unfold tpj; rw [a2, r2, b2]) (by rw [hs, k3_sum]) v
  have le1 : ∀ S : Matrix (Fin n → X) (Fin n → X) ℂ, nsq (k3 PR S PB *ᵥ v) ≤ nsq (k3 1 S 1 *ᵥ v) := fun S => by
    have : k3 PR S PB = k3 PR 1 PB * k3 1 S 1 := by rw [k3_mul]; simp
    rw [this, ← mulVec_mulVec]; exact k3_con r3 con_one b3 _
  have p := pythag (P := k3 PR (tpj D n τ) PB) (by rw [k3_star]; unfold tpj; rw [a1, r1, b1]) (by rw [k3_mul]; unfold tpj; rw [a2, r2, b2]) v
  rw [hv] at p
  have h1 : nsq (k3 1 (tpj D n τ) 1 *ᵥ v) ≤ 1 := by rw [← hv]; exact k3_con con_one a3 con_one v
  have := pick (fun g : X → Fin (n+1) => nsq (k3 (1 : Matrix R R ℂ) (sfn D n (cls D τ g)) (1 : Matrix B B ℂ) *ᵥ v))
    (fun g => nsq (k3 PR (sfn D n (cls D τ g)) PB *ᵥ v)) (e := nsq (v - k3 PR (tpj D n τ) PB *ᵥ v)) (fun g => le1 _)
    (by rw [← q1]; linarith [le1 (tpj D n τ)]) (by rw [Finset.sum_sub_distrib, ← q1, ← q2]; linarith) hα hα1 he
  simpa using this

lemma cls_wit {τ : ℝ} {g : X → Fin (n+1)} (h : sfn D n (cls D τ g) ≠ 0) : ∃ z : Fin n → X, Typical D n τ z ∧ ∀ x, count z x = g x := by
  by_contra hc
  apply h
  have : cls D τ g = fun _ => 0 := by
    ext z; unfold cls; rw [if_neg]; rintro ⟨h1, h2⟩; exact hc ⟨z, h1, h2⟩
  rw [this]; ext i j; rw [sfn_apply]; simp
end ty
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
lemma pur_fin {H L c δ α r : ℝ} {K : ℝ} {n : ℕ} (hδ : 0 < δ) (hL0 : 0 ≤ L) (hL : L ≤ c) (hα : 0 < α) (hα1 : α < 1/3)
    (hK : 0 < K) (hK2 : K ≤ (2:ℝ) ^ ((n:ℝ) * δ)) (hr : 1 / (3 * K) ≤ r) :
    (2:ℝ) ^ (-(n:ℝ) * (H - δ * L)) / r ≤ 3 / (1 - 3 * α) * (2:ℝ) ^ (-(n:ℝ) * (H - 2 * c * δ - δ)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 1 / r ≤ 3 * K := by rw [div_le_iff₀ hr0]; rw [div_le_iff₀ (by positivity)] at hr; linarith
  have h3 : 3 ≤ 3 / (1 - 3 * α) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc _ = (2:ℝ) ^ (-(n:ℝ) * (H - δ * L)) * (1 / r) := by ring
    _ ≤ (2:ℝ) ^ (-(n:ℝ) * (H - δ * L)) * (3 * (2:ℝ) ^ ((n:ℝ) * δ)) := by gcongr; linarith
    _ = 3 * (2:ℝ) ^ (-(n:ℝ) * (H - δ * L) + n * δ) := by rw [Real.rpow_add (by norm_num)]; ring
    _ ≤ 3 / (1 - 3 * α) * (2:ℝ) ^ (-(n:ℝ) * (H - 2 * c * δ - δ)) := by
        refine mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by linarith)
        have : (n:ℝ) * (δ * L) ≤ n * (δ * (2 * c)) := by gcongr; linarith
        nlinarith


section gtc
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]
  [Nonempty R] [Nonempty A] [Nonempty B]

lemma one_nm {x α : ℝ} (h0 : 0 ≤ x) (h1 : 1 - α ≤ x ^ 2) (h2 : x ^ 2 ≤ 1) (hα : 0 < α) : 1 - 18 * α ≤ x := by
  have : x ≤ 1 := by nlinarith
  nlinarith

lemma low_wt {K c δ : ℝ} {n : ℕ} (hK0 : 0 < K) (hK2 : K ≤ (2:ℝ) ^ ((n:ℝ) * δ)) (hc1 : 1 ≤ c) (hnd : 1 ≤ n * δ) :
    (2:ℝ) ^ (-(n:ℝ) * (c * δ + δ)) ≤ 1 / (2 * K) := by
  rw [neg_mul, Real.rpow_neg (by norm_num), one_div]
  refine inv_anti₀ (by positivity) ?_
  have : (2:ℝ) ^ ((n:ℝ) * (c * δ + δ)) = (2:ℝ) ^ ((n:ℝ) * (c * δ)) * (2:ℝ) ^ ((n:ℝ) * δ) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [this]
  refine mul_le_mul ?_ hK2 hK0.le (by positivity)
  calc (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

set_option maxHeartbeats 1600000 in
lemma gt_core (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi)))
    (hDR : DR.density = traceRight (pureDensity phi)) {c : ℝ} (hc : c = 1 + Lc DA + Lc DB + Lc DR)
    {α δ : ℝ} (hα : 0 < α) (hα1 : α < 1/3) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < nm (k3 (tpj DR n δ) (tpj DA n δ) (tpj DB n δ) *ᵥ bv n phi) ∧
      ∃ z : Fin n → A, Typical DA n δ z ∧ ∀ T p u w,
        T = k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (spectralTypeProjector DA z) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) →
        p = npr (k3 (tpj DR n δ) (tpj DA n δ) (tpj DB n δ)) (bv n phi) → u = npr T p → w = npr T (bv n phi) →
        0 < (T * ou p p).trace.re ∧ 0 < (T * ou (bv n phi) (bv n phi)).trace.re ∧ nsq u = 1 ∧ nsq w = 1 ∧
        1 - 18 * α ≤ ‖star u ⬝ᵥ w‖ ∧ (T * ou (bv n phi) (bv n phi)).trace.re / 3 ≤ (T * ou p p).trace.re ∧
        (2:ℝ) ^ (-(n:ℝ) * (c * δ + δ)) ≤ (T * ou (bv n phi) (bv n phi)).trace.re ∧
        traceNorm (ou u u - ou w w) ≤ 12 * √α ∧
        hs (wB u * (wB u)ᴴ) ≤ 3 / (1 - 3 * α) * (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DB.density - 2 * c * δ - δ)) ∧
        hs (wR u * (wR u)ᴴ) ≤ 3 / (1 - 3 * α) * (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DR.density - 2 * c * δ - δ)) := by
  have lA := Lc_nonneg DA; have lB := Lc_nonneg DB; have lR := Lc_nonneg DR
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨-, -, N1, hN1, H⟩ := jtx phi hphi DA DB DR hDA hDB hDR (α / 8) (by positivity) (2 * c * δ) (by positivity) δ (by rw [← hc]; field_simp)
  obtain ⟨N2, hN2⟩ := poly_exp (Fintype.card A) hδ
  refine ⟨N1 + N2 + ⌈1 / δ⌉₊, by omega, fun n hn => ?_⟩
  obtain ⟨hn0, -, hp, d1, -⟩ := H n (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hK2 := hN2 n (by omega)
  set K : ℝ := ((n:ℝ) + 1) ^ Fintype.card A with hK
  have hK0 : 0 < K := by positivity
  have hnd : 1 ≤ n * δ := by
    have : 1 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / δ⌉₊ ≤ n))
    rwa [div_le_iff₀ hδ] at this
  have WB : wB (bv n phi) * (wB (bv n phi))ᴴ = tp n DB.density := by rw [hDB]; exact blkB n phi
  have WR : wR (bv n phi) * (wR (bv n phi))ᴴ = tp n DR.density := by rw [hDR]; exact blkR n phi
  obtain ⟨sA, pA, kA⟩ := ind_proj DA n δ
  obtain ⟨sB, pB, kB⟩ := ind_proj DB n δ
  obtain ⟨sR, pR, kR⟩ := ind_proj DR n δ
  have hv := bv_nsq hphi n
  refine ⟨hp, ?_⟩
  set PP := k3 (tpj DR n δ) (tpj DA n δ) (tpj DB n δ) with hPP
  have hPs : PPᴴ = PP := by rw [hPP, k3_star]; unfold tpj; rw [sA, sB, sR]
  have hPi : PP * PP = PP := by rw [hPP, k3_mul]; unfold tpj; rw [pA, pB, pR]
  have he : nsq (bv n phi - PP *ᵥ bv n phi) ≤ α / 8 := by
    rw [← nm_sq]; have := nm_nonneg (bv n phi - PP *ᵥ bv n phi); nlinarith
  obtain ⟨g, g1, g2⟩ := good_ty DA δ sR pR kR sB pB kB hv hα hα1 he
  set S := sfn DA n (cls DA δ g) with hS
  have S1 : Sᴴ = S := sfn_herm DA _
  have S2 : S * S = S := by rw [hS, sfn_mul]; congr 1; ext z; exact cls_sq DA δ g z
  have S3 : S * tpj DA n δ = S := by rw [hS]; unfold tpj; rw [sfn_mul]; congr 1; ext z; exact cls_ind DA δ g z
  have S4 : tpj DA n δ * S = S := by
    have := congrArg Matrix.conjTranspose S3
    rw [Matrix.conjTranspose_mul, S1] at this; unfold tpj at this ⊢; rwa [sA] at this
  have S5 : Con S := sfn_con DA _ (cls_abs DA δ g)
  set T0 := k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) S (1 : Matrix (Fin n → B) (Fin n → B) ℂ) with hT0
  set M := k3 (tpj DR n δ) S (tpj DB n δ) with hM
  change (1 - α) * nsq (T0 *ᵥ bv n phi) ≤ nsq (M *ᵥ bv n phi) at g2
  change 1 / (2 * K) ≤ nsq (T0 *ᵥ bv n phi) at g1
  have T1 : T0ᴴ = T0 := by rw [hT0, k3_star, S1]; simp
  have T2 : T0 * T0 = T0 := by rw [hT0, k3_mul, S2]; simp
  have TP : T0 * PP = M := by rw [hT0, hPP, k3_mul, S3]; simp [hM]
  have PT : PP * T0 = M := by rw [hT0, hPP, k3_mul, S4]; simp [hM]
  have q0 : 0 < nsq (T0 *ᵥ bv n phi) := lt_of_lt_of_le (by positivity) g1
  have r0 : 0 < nsq (M *ᵥ bv n phi) := lt_of_lt_of_le (mul_pos (by linarith) q0) g2
  have nq : 0 < nm (T0 *ᵥ bv n phi) := Real.sqrt_pos.2 q0
  have nr : 0 < nm (M *ᵥ bv n phi) := Real.sqrt_pos.2 r0
  have hS0 : S ≠ 0 := by
    intro h; rw [hT0, h] at q0
    have : k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (0 : Matrix (Fin n → A) (Fin n → A) ℂ) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) = 0 := by
      ext i j; simp [k3]
    rw [this] at q0; simp [nsq] at q0
  obtain ⟨z, hz, hzg⟩ := cls_wit DA hS0
  refine ⟨z, hz, ?_⟩
  intro T p u w hT hpp huu hww
  rw [cls_proj DA hz hzg, ← hS, ← hT0] at hT
  subst hT
  have hw := hww
  have hw1 : nsq w = 1 := by rw [hw]; exact npr_nsq nq
  have hv1 : u = npr M (bv n phi) := by rw [huu, hpp, npr_npr _ _ _ hp, TP]
  have hv2 : u = npr PP w := by rw [hv1, hw, npr_npr _ _ _ nq, PT]
  rw [tr_ou T1 T2, tr_ou T1 T2]
  have e2 : nsq (T0 *ᵥ p) = nsq (M *ᵥ bv n phi) / nsq (PP *ᵥ bv n phi) := by
    rw [hpp, ← nm_sq, npr_nm _ _ _ hp, TP, div_pow, nm_sq, nm_sq]
  have p0 : 0 < nsq (PP *ᵥ bv n phi) := by rw [← nm_sq]; positivity
  have p1 : nsq (PP *ᵥ bv n phi) ≤ 1 := by rw [pythag hPs hPi, hv]; linarith [nsq_nonneg (bv n phi - PP *ᵥ bv n phi)]
  have hrp : nsq (M *ᵥ bv n phi) ≤ nsq (T0 *ᵥ p) := by rw [e2, le_div_iff₀ p0]; nlinarith
  have s0 : nm (PP *ᵥ w) = nm (M *ᵥ bv n phi) / nm (T0 *ᵥ bv n phi) := by rw [hw, npr_nm _ _ _ nq, PT]
  have s1 : 0 < nm (PP *ᵥ w) := by rw [s0]; exact div_pos nr nq
  have s2 : 1 - α ≤ nm (PP *ᵥ w) ^ 2 := by rw [s0, div_pow, nm_sq, nm_sq, le_div_iff₀ q0]; exact g2
  have s3 := pythag hPs hPi w
  rw [hw1, ← nm_sq, ← nm_sq] at s3
  have hr3 : 1 / (3 * K) ≤ nsq (M *ᵥ bv n phi) := by
    refine le_trans ?_ g2
    have : 1 / (3 * K) = (2/3) * (1 / (2 * K)) := by field_simp
    rw [this]; exact mul_le_mul (by linarith) g1 (by positivity) (by linarith)
  refine ⟨lt_of_lt_of_le r0 hrp, q0, by rw [hv2]; exact npr_nsq s1, hw1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv2, npr_ip hPs hPi s1, Complex.norm_real, Real.norm_of_nonneg s1.le]
    exact one_nm s1.le s2 (by linarith [sq_nonneg (nm (w - PP *ᵥ w))]) hα
  · refine le_trans ?_ (g2.trans hrp); nlinarith
  · exact (low_wt hK0 hK2 hc1 hnd).trans g1
  · have h1 := npr_close hPs hPi hw1 s1
    rw [← hv2] at h1
    have h2 : nm (w - PP *ᵥ w) ≤ √α := Real.le_sqrt_of_sq_le (by linarith)
    have h3 := Real.sqrt_nonneg α
    linarith
  · have uB : wB u = ((nm (M *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DB n δ * wB (bv n phi) * (Matrix.kronecker (tpj DR n δ) S)ᵀ) := by
      rw [hv1, ← k3_wB]; rfl
    refine (pur_n _ _ (con_tr (con_k kR S5)) _ (sfn_quad DB _ WB _ _ (ind_lam DB hn0 δ)) _ nr ?_ _ uB).trans ?_
    · rw [nm_sq, ← hs_wB, hM, k3_wB]; rfl
    · rw [nm_sq]; exact pur_fin hδ lB (by linarith) hα hα1 hK0 hK2 hr3
  · have uR : wR u = ((nm (M *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DR n δ * wR (bv n phi) * (Matrix.kronecker S (tpj DB n δ))ᵀ) := by
      rw [hv1, ← k3_wR]; rfl
    refine (pur_n _ _ (con_tr (con_k S5 kB)) _ (sfn_quad DR _ WR _ _ (ind_lam DR hn0 δ)) _ nr ?_ _ uR).trans ?_
    · rw [nm_sq, ← hs_wR, hM, k3_wR]; rfl
    · rw [nm_sq]; exact pur_fin hδ lR (by linarith) hα hα1 hK0 hK2 hr3
end gtc
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section con
open Matrix hiding swap
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma tn_con {K : Matrix Y X ℂ} (hK : Con K) (M : Matrix X X ℂ) : traceNorm (K * M * Kᴴ) ≤ traceNorm M := by
  refine tn_le fun L hL => ?_
  have : (L * (K * M * Kᴴ)).trace = ((Kᴴ * L * K) * M).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [this]; exact tn_ge ((hK.star.mul hL).mul hK) M

lemma tn_lin (F : (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (hF : ∀ v, nsq (F v) ≤ nsq v) (u v : X → ℂ) :
    traceNorm (ou (F u) (F u) - ou (F v) (F v)) ≤ traceNorm (ou u u - ou v v) := by
  have hK : ∀ x, LinearMap.toMatrix' F *ᵥ x = F x := fun x => LinearMap.toMatrix'_mulVec F x
  have hc : Con (LinearMap.toMatrix' F) := fun v => by rw [hK]; exact hF v
  have e : ou (F u) (F u) - ou (F v) (F v) = LinearMap.toMatrix' F * (ou u u - ou v v) * (LinearMap.toMatrix' F)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ou_conj2, ou_conj2, hK, hK]
  rw [e]; exact tn_con hc _
end con

section fb
open Matrix hiding swap
variable {E S B A G : Type*} [Fintype E] [Fintype S] [Fintype B] [Fintype A] [Fintype G]
  [DecidableEq E] [DecidableEq S] [DecidableEq B] [DecidableEq A] [DecidableEq G] {k m d : ℕ}

/-- amplitude after rotating and decoding -/
def FF (f : Fin m × Fin k ≃ Fin d) (U : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (G × Fin k) (Fin m × B) ℂ) (w : (E × Fin d) × B → ℂ) :
    (E × Fin k) × (G × Fin k) → ℂ :=
  fun p => ∑ t, ∑ b, V p.2 (t, b) * ∑ a, U (f (t, p.1.2)) a * w ((p.1.1, a), b)

lemma FF_con (f : Fin m × Fin k ≃ Fin d) {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) {V : Matrix (G × Fin k) (Fin m × B) ℂ}
    (hV : Vᴴ * V = 1) (w : (E × Fin d) × B → ℂ) : nsq (FF f U V w) ≤ nsq w := by
  have e1 : ∀ p : E × Fin k, (fun q => FF f U V w (p, q)) = V *ᵥ (fun x : Fin m × B => (U *ᵥ fun a => w ((p.1, a), x.2)) (f (x.1, p.2))) := by
    intro p; ext q; simp only [FF, mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : nsq (FF f U V w) = ∑ p : E × Fin k, nsq (fun q => FF f U V w (p, q)) := by
    simp only [nsq]; rw [Fintype.sum_prod_type]
  rw [h1]
  calc _ ≤ ∑ p : E × Fin k, nsq (fun x : Fin m × B => (U *ᵥ fun a => w ((p.1, a), x.2)) (f (x.1, p.2))) :=
        Finset.sum_le_sum fun p _ => by rw [e1]; exact con_of_iso hV _
    _ = ∑ e : E, ∑ b : B, nsq (U *ᵥ fun a => w ((e, a), b)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [nsq, Fintype.sum_prod_type]
        have : ∀ b, ∑ i, ‖(U *ᵥ fun a => w ((e, a), b)) i‖ ^ 2 = ∑ t : Fin m, ∑ κ : Fin k, ‖(U *ᵥ fun a => w ((e, a), b)) (f (t, κ))‖ ^ 2 := by
          intro b; rw [← Equiv.sum_comp f, Fintype.sum_prod_type]
        simp only [this]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ ≤ ∑ e : E, ∑ b : B, nsq (fun a => w ((e, a), b)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun b _ => con_of_iso hU _
    _ = nsq w := by
        simp only [nsq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

lemma cw_con {J : Matrix (Fin d) S ℂ} (hJ : Con J) (u : E × (S × B) → ℂ) : nsq (cw J u) ≤ nsq u := by
  calc nsq (cw J u) = ∑ e : E, ∑ b : B, nsq (J *ᵥ fun s => u (e, (s, b))) := by
        simp only [nsq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ ≤ ∑ e : E, ∑ b : B, nsq (fun s => u (e, (s, b))) := Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun b _ => hJ _
    _ = nsq u := by
        simp only [nsq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

/-- the linear map from sources to decoded amplitudes -/
def FL (f : Fin m × Fin k ≃ Fin d) (U : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (G × Fin k) (Fin m × B) ℂ) (J : Matrix (Fin d) S ℂ) :
    (E × (S × B) → ℂ) →ₗ[ℂ] ((E × Fin k) × (G × Fin k) → ℂ) where
  toFun u := FF f U V (cw J u)
  map_add' u v := by
    ext p; simp only [FF, cw, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext p
    simp only [FF, cw, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Bob's decoder from an isometry, discarding the garbage -/
def dcV (V : Matrix (G × Fin k) (Fin m × B) ℂ) : Superop (Fin m × B) (Fin k) :=
  fun M i j => ∑ g, (V * M * Vᴴ) (g, i) (g, j)

lemma dcV_ch {V : Matrix (G × Fin k) (Fin m × B) ℂ} (hV : Vᴴ * V = 1) : IsChannel (dcV V) :=
  ch_comp (Φ := conjSuperop V) (Ψ := fun M : Matrix (G × Fin k) (G × Fin k) ℂ => (fun i j => ∑ g, M (g, i) (g, j) : Matrix (Fin k) (Fin k) ℂ))
    (ch_comp ch_trR (ch_reindex (Equiv.prodComm G (Fin k)))) (ch_conj hV)

/-- discard environment and garbage -/
def Th (M : Matrix ((E × Fin k) × (G × Fin k)) ((E × Fin k) × (G × Fin k)) ℂ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  fun i j => ∑ x : E × G, M ((x.1, i.1), (x.2, i.2)) ((x.1, j.1), (x.2, j.2))

lemma Th_ch : IsChannel (Th : Superop ((E × Fin k) × (G × Fin k)) (Fin k × Fin k)) := by
  let e : (E × Fin k) × (G × Fin k) ≃ (Fin k × Fin k) × (E × G) :=
    { toFun := fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
      invFun := fun q => ((q.2.1, q.1.1), (q.2.2, q.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ch_comp ch_trR (ch_reindex e)

lemma Th_epr (g : E × G → ℂ) (hg : nsq g = 1) : Th (k := k)
    (ou (fun p : (E × Fin k) × (G × Fin k) => g (p.1.1, p.2.1) * if p.1.2 = p.2.2 then ((√k)⁻¹ : ℂ) else 0)
      (fun p => g (p.1.1, p.2.1) * if p.1.2 = p.2.2 then ((√k)⁻¹ : ℂ) else 0)) = epr k := by
  ext i j
  have h : ∑ x : E × G, g (x.1, x.2) * conj (g (x.1, x.2)) = 1 := by
    have := nsq_dot g
    rw [hg] at this
    simp only [dotProduct, Pi.star_apply, RCLike.star_def] at this
    simp only [mul_comm (conj _)] at this
    simpa using this
  rw [epr_ou]
  simp only [Th, ou, map_mul]
  calc _ = ∑ x : E × G, (g (x.1, x.2) * conj (g (x.1, x.2))) *
        ((if i.1 = i.2 then ((√k)⁻¹ : ℂ) else 0) * conj (if j.1 = j.2 then ((√k)⁻¹ : ℂ) else 0)) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [← Finset.sum_mul, h, one_mul]

/-- rotated encoder isometry -/
def W2 (f : Fin m × Fin k ≃ Fin d) (U : Matrix (Fin d) (Fin d) ℂ) (W : Matrix A (Fin d) ℂ) : Matrix A (Fin k × Fin m) ℂ :=
  W * Matrix.of fun i p => U (f (p.2, p.1)) i

lemma W2_iso (f : Fin m × Fin k ≃ Fin d) {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) {W : Matrix A (Fin d) ℂ} (hW : Wᴴ * W = 1) :
    (W2 f U W)ᴴ * W2 f U W = 1 := by
  unfold W2
  set T0 : Matrix (Fin d) (Fin k × Fin m) ℂ := Matrix.of fun i p => U (f (p.2, p.1)) i with hT
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have h3 : T0ᴴ * T0 = 1 := by
    ext p q
    have := congrFun (congrFun h2 (f (q.2, q.1))) (f (p.2, p.1))
    rw [Matrix.mul_apply] at this ⊢
    simp only [hT, conjTranspose_apply, of_apply] at this ⊢
    simp only [mul_comm (star _)]
    rw [this]
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
    simp only [eq_comm, and_comm]
  rw [conjTranspose_mul]
  calc _ = T0ᴴ * (Wᴴ * W) * T0 := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one, h3]

/-- the assisted output as a partial trace of a pure state -/
lemma assist_eq (f : Fin m × Fin k ≃ Fin d) (U : Matrix (Fin d) (Fin d) ℂ) (V : Matrix (G × Fin k) (Fin m × B) ℂ)
    (N : Matrix (B × E) A ℂ) (W : Matrix A (Fin d) ℂ) (w : (E × Fin d) × B → ℂ)
    (hw : ∀ e i b, w ((e, i), b) = ∑ a, N (b, e) a * W a i * (((√k)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ))) :
    assistedOutput (conjSuperop (W2 f U W)) (fun M => traceRight (conjSuperop N M)) (dcV V) (epr k) = Th (ou (FF f U V w) (FF f U V w)) := by
  set c : ℂ := ((√k)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ) with hc
  let χ : Fin k → E → Fin m × B → ℂ := fun κ e x => ∑ a, N (x.2, e) a * (W2 f U W a (κ, x.1) * c)
  have hχ : ∀ κ e x, χ κ e x = ∑ i, U (f (x.1, κ)) i * w ((e, i), x.2) := by
    intro κ e x
    simp only [χ, W2, Matrix.mul_apply, of_apply, hw, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hF : ∀ κ e q, FF f U V w ((e, κ), q) = (V *ᵥ χ κ e) q := by
    intro κ e q
    simp only [FF, mulVec, dotProduct, hχ, Fintype.sum_prod_type]
  have hE : ∀ (κ κ' : Fin k) (t t' : Fin m), conjSuperop (W2 f U W) (fun x x' => assistedInput m (epr k) (κ, (x, t)) (κ', (x', t'))) =
      ou (fun a => W2 f U W a (κ, t) * c) (fun a => W2 f U W a (κ', t') * c) := by
    intro κ κ' t t'
    have h1 : (fun x x' => assistedInput m (epr k) (κ, (x, t)) (κ', (x', t')) : Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ) =
        ou (fun x => if x = (κ, t) then c else 0) (fun x => if x = (κ', t') then c else 0) := by
      have h0 : ∀ (κ : Fin k) (t : Fin m) (x : Fin k × Fin m), (if κ = x.1 then ((√k)⁻¹ : ℂ) else 0) * (if x.2 = t then ((√m)⁻¹ : ℂ) else 0) = if x = (κ, t) then c else 0 := by
        rintro κ t ⟨x, y⟩
        by_cases h1 : κ = x <;> by_cases h2 : y = t
        · subst h1; subst h2; simp [hc]
        · simp [h2]
        · simp [h1, Ne.symm h1]
        · simp [h1, h2]
      ext x x'
      simp only [assistedInput, epr_ou, ou, ← h0, map_mul]; ring
    rw [h1, conjSuperop, ou_conj2]
    congr 1 <;> · ext a; simp [mulVec, dotProduct]
  have hN : ∀ (κ κ' : Fin k) (x x' : Fin m × B), traceRight (conjSuperop N (ou (fun a => W2 f U W a (κ, x.1) * c) (fun a => W2 f U W a (κ', x'.1) * c))) x.2 x'.2 =
      ∑ e, ou (χ κ e) (χ κ' e) x x' := by
    intro κ κ' x x'
    rw [conjSuperop, ou_conj2]; rfl
  ext ⟨κ, κ1⟩ ⟨κ', κ1'⟩
  have key : (fun x x' : Fin m × B => traceRight (conjSuperop N (conjSuperop (W2 f U W) (fun y y' => assistedInput m (epr k) (κ, (y, x.1)) (κ', (y', x'.1))))) x.2 x'.2) =
      ∑ e, ou (χ κ e) (χ κ' e) := by
    ext x x'; rw [hE, hN, Matrix.sum_apply]
  have h5 : assistedOutput (conjSuperop (W2 f U W)) (fun M => traceRight (conjSuperop N M)) (dcV V) (epr k) (κ, κ1) (κ', κ1') =
      dcV V (∑ e, ou (χ κ e) (χ κ' e)) κ1 κ1' := by rw [← key]; rfl
  rw [h5]
  unfold dcV
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [ou_conj2, Matrix.sum_apply, Th, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [ou, hF]

/-- one block of the father protocol -/
lemma father_block [Nonempty S] (hk : 0 < k) (hm : 0 < m) (f : Fin m × Fin k ≃ Fin d)
    (u vO : E × (S × B) → ℂ) (hu : nsq u = 1) (PE : Matrix E E ℂ) (hPE : PE * wR u = wR u)
    (J : Matrix (Fin d) S ℂ) (hJc : Con J) (hJu : (Jᴴ * J) * wA u = wA u)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1)
    (N : Matrix (B × E) A ℂ) (W : Matrix A (Fin d) ℂ) (hW : Wᴴ * W = 1)
    (hvO : ∀ e i b, cw J vO ((e, i), b) = ∑ a, N (b, e) a * W a i * (((√k)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ))) :
    ∃ Enc : Superop (Fin k × Fin m) A, IsChannel Enc ∧ ∃ Dec : Superop (Fin m × B) (Fin k), IsChannel Dec ∧
      traceNorm (assistedOutput Enc (fun M => traceRight (conjSuperop N M)) Dec (epr k) - epr k) ≤
        traceNorm (ou u u - ou vO vO) + 2 * √(√(hs PE * k * dev f (mrg (cw J u)) U)) := by
  obtain ⟨w1, w2, w3⟩ := cw_mrg rfl hJu
  let g : E × ((S × B) × Fin m) → ℂ := fun p => if p.2.2 = ⟨0, hm⟩ then u (p.1, p.2.1) else 0
  have hg1 : nsq g = 1 := by
    rw [← hu]
    simp only [nsq, Fintype.sum_prod_type (α₂ := (S × B) × Fin m), Fintype.sum_prod_type (α₁ := E) (α₂ := S × B), Fintype.sum_prod_type (α₂ := Fin m), g]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨V, hV, hb⟩ := core f hm hk (cw J u) (w1.trans hu) g (by
      intro r r'
      rw [← w2]
      simp only [mrg, g, Fintype.sum_prod_type (α₂ := Fin m), dotProduct, wR, of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp) PE (by
      intro r a b
      have : ∀ r x, ∑ r', PE r r' * u (r', (x, b)) = u (r, (x, b)) := fun r x => by
        have := congrFun (congrFun hPE r) (x, b); simpa [Matrix.mul_apply, wR] using this
      simp only [cw, ← this r, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) U hU (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card S * k := Nat.mul_pos Fintype.card_pos hk
      calc m * Fintype.card B ≤ m * Fintype.card B * (Fintype.card S * k) := Nat.le_mul_of_pos_right _ h1
        _ = _ := by ring)
  refine ⟨conjSuperop (W2 f U W), ch_conj (W2_iso f hU hW), dcV V, dcV_ch hV, ?_⟩
  rw [assist_eq f U V N W (cw J vO) hvO]
  have t1 : traceNorm (Th (ou (FF f U V (cw J vO)) (FF f U V (cw J vO))) - Th (ou (FF f U V (cw J u)) (FF f U V (cw J u)))) ≤
      traceNorm (ou vO vO - ou u u) :=
    (tn_ch_sub Th_ch _ _).trans (tn_lin (FL f U V J) (fun v => (FF_con f hU hV _).trans (cw_con hJc v)) vO u)
  have t2 := (tn_ch_sub (Th_ch (E := E) (G := (S × B) × Fin m) (k := k)) _ _).trans hb
  rw [Th_epr g hg1] at t2
  have t3 := tn_tri (Th (ou (FF f U V (cw J vO)) (FF f U V (cw J vO)))) (Th (ou (FF f U V (cw J u)) (FF f U V (cw J u)))) (epr k)
  rw [tn_sub_comm (ou vO vO)] at t1
  exact t3.trans (add_le_add t1 t2)
end fb

section triv
open Matrix hiding swap
variable {E B A : Type*} [Fintype E] [Fintype B] [Fintype A] [DecidableEq E] [DecidableEq B] [DecidableEq A]

/-- the trivial code of dimension one -/
lemma father_triv [Nonempty A] (N : Matrix (B × E) A ℂ) (hN : Nᴴ * N = 1) :
    ∃ Enc : Superop (Fin 1 × Fin 1) A, IsChannel Enc ∧ ∃ Dec : Superop (Fin 1 × B) (Fin 1), IsChannel Dec ∧
      traceNorm (assistedOutput Enc (fun M => traceRight (conjSuperop N M)) Dec (epr 1) - epr 1) = 0 := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  let W : Matrix A (Fin 1) ℂ := Matrix.of fun a _ => if a = a0 then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext i j; have : i = j := Subsingleton.elim _ _
    subst this; simp [W, Matrix.mul_apply, apply_ite]
  let V : Matrix ((Fin 1 × B) × Fin 1) (Fin 1 × B) ℂ := Matrix.of fun p q => if p.1 = q then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Fintype.sum_prod_type (α₂ := Fin 1), Matrix.one_apply]
    simp [apply_ite]
    split_ifs with h
    · exact h.symm
    · exact fun h' => h h'.symm
  let f : Fin 1 × Fin 1 ≃ Fin 1 := Equiv.prodUnique (Fin 1) (Fin 1)
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 1 = 1 := by simp
  refine ⟨conjSuperop (W2 f 1 W), ch_conj (W2_iso f h1 hW), dcV V, dcV_ch hV, ?_⟩
  let w : (E × Fin 1) × B → ℂ := fun p => N (p.2, p.1.1) a0
  rw [assist_eq f 1 V N W w (by intro e i b; simp [w, W])]
  have hs1 : ∑ b, ∑ e, N (b, e) a0 * conj (N (b, e) a0) = 1 := by
    have := congrFun (congrFun hN a0) a0
    simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, RCLike.star_def, one_apply_eq] at this
    simp only [mul_comm (conj _)] at this; exact this
  have : Th (ou (FF f 1 V w) (FF f 1 V w)) = epr 1 := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    have hF : ∀ e (p : Fin 1 × B) x y, FF f 1 V w ((e, x), (p, y)) = N (p.2, e) a0 := by
      rintro e ⟨t, b⟩ x y
      have ht : t = 0 := Subsingleton.elim _ _
      subst ht
      simp [FF, V, w, Matrix.one_apply, Subsingleton.elim (f (0, x)) 0, Prod.ext_iff]
    have hi : i = i' := Subsingleton.elim _ _
    have hj : j = j' := Subsingleton.elim _ _
    simp only [Th, ou, hF, Fintype.sum_prod_type (α₁ := E), Fintype.sum_prod_type (α₁ := Fin 1), Finset.univ_unique, Finset.sum_singleton, epr, hi, hj]
    rw [Finset.sum_comm, hs1]; simp
  rw [this, sub_self]
  simpa using tn_smul (0:ℂ) (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) |>.antisymm (by simpa using tn_nonneg _)
end triv
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section flat
open Matrix hiding swap
variable {R A B : Type*} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]
  [Nonempty R] [Nonempty A] [Nonempty B] {n : ℕ}

lemma nsq_sfn {phi : EuclideanSpace ℂ (R × (A × B))} {DA : Spectrum A}
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi))) (g : (Fin n → A) → ℝ) :
    nsq (k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (sfn DA n g) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) *ᵥ bv n phi) = ∑ z, g z * pw DA z * g z := by
  have WA : wA (bv n phi) * (wA (bv n phi))ᴴ = tp n DA.density := by rw [hDA]; exact blkA n phi
  rw [← hs_wA, k3_wA]
  have : (Matrix.kronecker (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (1 : Matrix (Fin n → B) (Fin n → B) ℂ))ᵀ = 1 := by simp [kronecker]
  rw [this, Matrix.mul_one, sfn_hs DA _ WA]

lemma sfn_smul (D : Spectrum A) (c : ℝ) (g : (Fin n → A) → ℝ) : sfn D n (fun z => c * g z) = (c : ℂ) • sfn D n g := by
  ext i j
  rw [Matrix.smul_apply, sfn_apply, sfn_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast; ring

set_option maxHeartbeats 1600000 in
lemma flat_core (phi : EuclideanSpace ℂ (R × (A × B))) (hphi : IsState phi)
    (DA : Spectrum A) (DB : Spectrum B) (DR : Spectrum R)
    (hDA : DA.density = traceLeft (marginalRA (pureDensity phi)))
    (hDB : DB.density = traceLeft (marginalRB (pureDensity phi))) (hn : 0 < n) {τ α : ℝ} (hα : 0 < α) (hα1 : α < 1/3)
    (he : nsq (bv n phi - k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ≤ α / 8) :
    ∃ (D : ℕ) (lam : ℝ), 0 < lam ∧ 1 / (2 * ((n:ℝ) + 1) ^ Fintype.card A) ≤ D * lam ∧ D * lam ≤ 1 ∧
      lam ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DA.density - τ * Lc DA)) ∧
      (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DA.density + τ * Lc DA)) ≤ lam ∧
      ∀ d : ℕ, 0 < d → d ≤ D → D ≤ 2 * d → ∃ J : Matrix (Fin d) (Fin n → A) ℂ, J * Jᴴ = 1 ∧
        J * tp n DA.density * Jᴴ = (lam : ℂ) • 1 ∧
        ∃ u vO, vO = npr (k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (Jᴴ * J) (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) (bv n phi) ∧
          nm (k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (Jᴴ * J) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) *ᵥ bv n phi) = √(d * lam) ∧
          nsq u = 1 ∧ traceNorm (ou u u - ou vO vO) ≤ 2 * √(2 * α) ∧ (Jᴴ * J) * wA u = wA u ∧ tpj DR n τ * wR u = wR u ∧
          hs (wB u * (wB u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (vnEntropy DB.density - τ * Lc DB)) * (12 * ((n:ℝ) + 1) ^ Fintype.card A) := by
  classical
  have WB : wB (bv n phi) * (wB (bv n phi))ᴴ = tp n DB.density := by rw [hDB]; exact blkB n phi
  obtain ⟨sA, pA, kA⟩ := ind_proj DA n τ
  obtain ⟨sB, pB, kB⟩ := ind_proj DB n τ
  obtain ⟨sR, pR, kR⟩ := ind_proj DR n τ
  have hv := bv_nsq hphi n
  set K : ℝ := ((n:ℝ) + 1) ^ Fintype.card A with hK
  have hK0 : 0 < K := by positivity
  set PP := k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) with hPP
  have hPs : PPᴴ = PP := by rw [hPP, k3_star]; unfold tpj; rw [sA, sB, sR]
  have hPi : PP * PP = PP := by rw [hPP, k3_mul]; unfold tpj; rw [pA, pB, pR]
  obtain ⟨g, g1, g2⟩ := good_ty DA τ sR pR kR sB pB kB hv hα hα1 he
  set S := sfn DA n (cls DA τ g) with hS
  have S1 : Sᴴ = S := sfn_herm DA _
  have S3 : S * tpj DA n τ = S := by rw [hS]; unfold tpj; rw [sfn_mul]; congr 1; ext z; exact cls_ind DA τ g z
  have S4 : tpj DA n τ * S = S := by
    have := congrArg Matrix.conjTranspose S3
    rw [Matrix.conjTranspose_mul, S1] at this; unfold tpj at this ⊢; rwa [sA] at this
  set T0 := k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) S (1 : Matrix (Fin n → B) (Fin n → B) ℂ) with hT0
  set M := k3 (tpj DR n τ) S (tpj DB n τ) with hM
  change (1 - α) * nsq (T0 *ᵥ bv n phi) ≤ nsq (M *ᵥ bv n phi) at g2
  change 1 / (2 * K) ≤ nsq (T0 *ᵥ bv n phi) at g1
  have PT : PP * T0 = M := by rw [hT0, hPP, k3_mul, S4]; simp [hM]
  have q0 : 0 < nsq (T0 *ᵥ bv n phi) := lt_of_lt_of_le (by positivity) g1
  have hS0 : S ≠ 0 := by
    intro h; rw [hT0, h] at q0
    have : k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) (0 : Matrix (Fin n → A) (Fin n → A) ℂ) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) = 0 := by
      ext i j; simp [k3]
    rw [this] at q0; simp [nsq] at q0
  obtain ⟨z0, hz0, hzg⟩ := cls_wit DA hS0
  set Cg : Finset (Fin n → A) := Finset.univ.filter (fun z => Typical DA n τ z ∧ ∀ x, count z x = g x) with hCg
  have hpw : ∀ z ∈ Cg, pw DA z = pw DA z0 := by
    intro z hz
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hz
    rw [pw_eq DA h1.1, pw_eq DA hz0.1]; simp only [h2, hzg]
  have hcl : ∀ z, cls DA τ g z = if z ∈ Cg then 1 else 0 := by
    intro z; unfold cls; simp only [hCg, Finset.mem_filter, Finset.mem_univ, true_and]
  have lpos : 0 < pw DA z0 := by rw [pw_eq DA hz0.1]; positivity
  have qD : nsq (T0 *ᵥ bv n phi) = Cg.card * pw DA z0 := by
    rw [hT0, hS, nsq_sfn hDA]
    have : ∀ z, cls DA τ g z * pw DA z * cls DA τ g z = if z ∈ Cg then pw DA z0 else 0 := by
      intro z; rw [hcl]; split_ifs with h
      · rw [hpw z h]; ring
      · ring
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have cT0 : Con T0 := k3_con con_one (sfn_con DA _ (cls_abs DA τ g)) con_one
  refine ⟨Cg.card, pw DA z0, lpos, by rw [← qD]; exact g1, by rw [← qD, ← hv]; exact cT0 _, typ_hi DA hn hz0, typ_lo DA hn hz0, ?_⟩
  intro d hd0 hd hd2
  obtain ⟨s⟩ : Nonempty (Fin d ↪ {z // z ∈ Cg}) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  let s' : Fin d ↪ (Fin n → A) := s.trans (Function.Embedding.subtype _)
  have hs' : ∀ i, s' i ∈ Cg := fun i => (s i).2
  let J : Matrix (Fin d) (Fin n → A) ℂ := Matrix.of fun i x => star (Vn DA n x (s' i))
  have hJJ : J * Jᴴ = 1 := by
    ext i j
    have := congrFun (congrFun (Vn_iso DA (n := n)) (s' i)) (s' j)
    rw [Matrix.mul_apply] at this ⊢
    simp only [conjTranspose_apply, J, of_apply, star_star] at this ⊢
    rw [this]; simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  set χ : (Fin n → A) → ℝ := fun z => if z ∈ Finset.univ.map s' then 1 else 0 with hχ
  have mCg : ∀ z, z ∈ Finset.univ.map s' → z ∈ Cg := by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz; exact hs' i
  have hJT : Jᴴ * J = sfn DA n χ := by
    ext x y
    rw [Matrix.mul_apply, sfn_apply]
    have : ∀ z, ((χ z : ℝ) : ℂ) * ((∏ t, (DA.basis : Matrix A A ℂ) (x t) (z t)) * conj (∏ t, (DA.basis : Matrix A A ℂ) (y t) (z t))) =
        if z ∈ Finset.univ.map s' then Vn DA n x z * star (Vn DA n y z) else 0 := by
      intro z; simp only [hχ]; split_ifs <;> simp [Vn, tp]
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [conjTranspose_apply, J, of_apply, star_star]
  set T' := sfn DA n χ with hT'
  have χc : ∀ z, χ z * cls DA τ g z = χ z := by
    intro z; simp only [hχ, hcl]; split_ifs with h1 h2
    · simp
    · exact absurd (mCg z h1) h2
    · simp
    · simp
  have χi : ∀ z, ind DA n τ z * χ z = χ z := by
    intro z; simp only [hχ, ind]; split_ifs with h1 h2 h2
    · simp
    · simp
    · exact absurd (Finset.mem_filter.1 (mCg z h2)).2.1 h1
    · simp
  have χs : ∀ z, χ z * χ z = χ z := by intro z; simp only [hχ]; split_ifs <;> simp
  have χa : ∀ z, |χ z| ≤ 1 := by intro z; simp only [hχ]; split_ifs <;> simp
  have χp : ∀ z, pw DA z * χ z = pw DA z0 * χ z := by
    intro z; simp only [hχ]; split_ifs with h1
    · rw [hpw z (mCg z h1)]
    · simp
  have a1 : T' * S = T' := by rw [hT', hS, sfn_mul]; congr 1; ext z; exact χc z
  have a2 : tpj DA n τ * T' = T' := by rw [hT']; unfold tpj; rw [sfn_mul]; congr 1; ext z; exact χi z
  have a3 : T' * T' = T' := by rw [hT', sfn_mul]; congr 1; ext z; exact χs z
  have a4 : Con T' := sfn_con DA _ χa
  have a5 : T'ᴴ = T' := sfn_herm DA _
  have hJl : J * tp n DA.density * Jᴴ = ((pw DA z0 : ℝ) : ℂ) • 1 := by
    have e1 : tp n DA.density * T' = ((pw DA z0 : ℝ) : ℂ) • T' := by
      rw [tp_density, hT', sfn_mul, ← sfn_smul]; congr 1; ext z; exact χp z
    have e2 : T' * Jᴴ = Jᴴ := by rw [← hJT, Matrix.mul_assoc, hJJ, Matrix.mul_one]
    calc _ = J * (tp n DA.density * T') * Jᴴ := by simp only [Matrix.mul_assoc, e2]
      _ = _ := by rw [e1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, e2, hJJ]
  refine ⟨J, hJJ, hJl, ?_⟩
  rw [hJT]
  set T1 := k3 (1 : Matrix (Fin n → R) (Fin n → R) ℂ) T' (1 : Matrix (Fin n → B) (Fin n → B) ℂ) with hT1
  set M1 := k3 (tpj DR n τ) T' (tpj DB n τ) with hM1
  have b1 : PP * T1 = M1 := by rw [hPP, hT1, k3_mul, a2]; simp [hM1]
  have b2 : T1 * T0 = T1 := by rw [hT1, hT0, k3_mul, a1]; simp
  have b3 : T1 * M = M1 := by rw [hT1, hM, k3_mul, a1]; simp [hM1]
  have b4 : Con T1 := k3_con con_one a4 con_one
  have qd : nsq (T1 *ᵥ bv n phi) = d * pw DA z0 := by
    rw [hT1, hT', nsq_sfn hDA]
    have : ∀ z, χ z * pw DA z * χ z = if z ∈ Finset.univ.map s' then pw DA z0 else 0 := by
      intro z; simp only [hχ]; split_ifs with h
      · rw [hpw z (mCg z h)]; ring
      · ring
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; simp
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have q1 : 0 < nsq (T1 *ᵥ bv n phi) := by rw [qd]; positivity
  have q2 : nsq (T0 *ᵥ bv n phi) ≤ 2 * nsq (T1 *ᵥ bv n phi) := by
    rw [qD, qd]
    have : (Cg.card : ℝ) ≤ 2 * d := by exact_mod_cast hd2
    nlinarith
  have c1 : nsq (T0 *ᵥ bv n phi - M *ᵥ bv n phi) ≤ α * nsq (T0 *ᵥ bv n phi) := by
    have := pythag hPs hPi (T0 *ᵥ bv n phi)
    rw [mulVec_mulVec, PT] at this; linarith
  have c2 : nsq (T1 *ᵥ bv n phi - M1 *ᵥ bv n phi) ≤ 2 * α * nsq (T1 *ᵥ bv n phi) := by
    have e : T1 *ᵥ bv n phi - M1 *ᵥ bv n phi = T1 *ᵥ (T0 *ᵥ bv n phi - M *ᵥ bv n phi) := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, b2, b3]
    rw [e]
    refine (b4 _).trans (c1.trans ?_); nlinarith
  have c3 : (1 - 2 * α) * nsq (T1 *ᵥ bv n phi) ≤ nsq (M1 *ᵥ bv n phi) := by
    have := pythag hPs hPi (T1 *ᵥ bv n phi)
    rw [mulVec_mulVec, b1] at this; linarith
  have r1 : 0 < nsq (M1 *ᵥ bv n phi) := lt_of_lt_of_le (mul_pos (by linarith) q1) c3
  have nq : 0 < nm (T1 *ᵥ bv n phi) := Real.sqrt_pos.2 q1
  have nr : 0 < nm (M1 *ᵥ bv n phi) := Real.sqrt_pos.2 r1
  set vO := npr T1 (bv n phi) with hvO
  have hw1 : nsq vO = 1 := npr_nsq nq
  have s0 : nm (PP *ᵥ vO) = nm (M1 *ᵥ bv n phi) / nm (T1 *ᵥ bv n phi) := by rw [hvO, npr_nm _ _ _ nq, b1]
  have s1 : 0 < nm (PP *ᵥ vO) := by rw [s0]; exact div_pos nr nq
  have s2 : 1 - 2 * α ≤ nm (PP *ᵥ vO) ^ 2 := by rw [s0, div_pow, nm_sq, nm_sq, le_div_iff₀ q1]; exact c3
  have s3 := pythag hPs hPi vO
  rw [hw1, ← nm_sq, ← nm_sq] at s3
  have hu : npr PP vO = npr M1 (bv n phi) := by rw [hvO, npr_npr _ _ _ nq, b1]
  have hr3 : 1 / (12 * K) ≤ nsq (M1 *ᵥ bv n phi) := by
    refine le_trans ?_ c3
    have : 1 / (12 * K) = (1/3) * ((1/2) * (1 / (2 * K))) := by field_simp; norm_num
    rw [this]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  refine ⟨npr PP vO, vO, rfl, by unfold nm; rw [qd], npr_nsq s1, ?_, ?_, ?_, ?_⟩
  · refine (npr_close hPs hPi hw1 s1).trans ?_
    have h2 : nm (vO - PP *ᵥ vO) ≤ √(2 * α) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  · have uA : wA (npr M1 (bv n phi)) = ((nm (M1 *ᵥ bv n phi) : ℂ)⁻¹) • (T' * wA (bv n phi) * (Matrix.kronecker (tpj DR n τ) (tpj DB n τ))ᵀ) := by
      rw [← k3_wA]; rfl
    rw [hu, uA, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a3]
  · have uR : wR (npr M1 (bv n phi)) = ((nm (M1 *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DR n τ * wR (bv n phi) * (Matrix.kronecker T' (tpj DB n τ))ᵀ) := by
      rw [← k3_wR]; rfl
    have pR' : tpj DR n τ * tpj DR n τ = tpj DR n τ := pR
    rw [hu, uR, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pR']
  · have uB : wB (npr PP vO) = ((nm (M1 *ᵥ bv n phi) : ℂ)⁻¹) • (tpj DB n τ * wB (bv n phi) * (Matrix.kronecker (tpj DR n τ) T')ᵀ) := by
      rw [hu, ← k3_wB]; rfl
    refine (pur_n _ _ (con_tr (con_k kR a4)) _ (sfn_quad DB _ WB _ _ (ind_lam DB hn τ)) _ nr ?_ _ uB).trans ?_
    · rw [nm_sq, ← hs_wB, hM1, k3_wB]; rfl
    · rw [nm_sq, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_le_comm₀ r1 (by positivity), ← one_div]; exact hr3
end flat
end MP
end

set_option linter.all false
set_option linter.deprecated false
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open scoped Matrix ComplexConjugate ComplexOrder
namespace MP
section fw
open Matrix hiding swap
variable {R A B E : Type*} [Fintype R] [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- n uses of the channel -/
lemma pi_nn (n : ℕ) (N : Matrix (B × E) A ℂ) :
    piSuperop (fun _ : Fin n => (fun M => traceRight (conjSuperop N M) : Superop A B)) = fun M => traceRight (conjSuperop (Nn n N) M) := by
  funext X; ext y y'
  have h1 : ∀ (a a' : A) (b b' : B), traceRight (conjSuperop N (Matrix.single a a' 1)) b b' = ∑ e, N (b, e) a * conj (N (b', e) a') := by
    intro a a' b b'
    simp only [traceRight, of_apply, conjSuperop]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and, Finset.sum_ite_eq]
  have h2 : ∀ x x' : Fin n → A, ∏ t, ∑ e, N (y t, e) (x t) * conj (N (y' t, e) (x' t)) = ∑ e : Fin n → E, Nn n N (y, e) x * star (Nn n N (y', e) x') := by
    intro x x'
    rw [← psum (fun t e => N (y t, e) (x t) * conj (N (y' t, e) (x' t)))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Nn, of_apply, star_prod, ← Finset.prod_mul_distrib, RCLike.star_def]
  have h0 : piSuperop (fun _ : Fin n => (fun M => traceRight (conjSuperop N M) : Superop A B)) X y y' =
      ∑ x : Fin n → A, ∑ x' : Fin n → A, X x x' * ∑ e : Fin n → E, Nn n N (y, e) x * star (Nn n N (y', e) x') := by
    simp only [piSuperop, of_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    congr 1
    rw [← h2]
    exact Finset.prod_congr rfl fun t _ => h1 _ _ _ _
  have h0' : traceRight (conjSuperop (Nn n N) X) y y' =
      ∑ e : Fin n → E, ∑ x' : Fin n → A, (∑ x : Fin n → A, Nn n N (y, e) x * X x x') * star (Nn n N (y', e) x') := by
    simp only [traceRight, of_apply, conjSuperop, Matrix.mul_apply, conjTranspose_apply]
  rw [h0, h0']
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc _ = ∑ x : Fin n → A, ∑ e : Fin n → E, ∑ x' : Fin n → A, X x x' * (Nn n N (y, e) x * star (Nn n N (y', e) x')) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e : Fin n → E, ∑ x : Fin n → A, ∑ x' : Fin n → A, X x x' * (Nn n N (y, e) x * star (Nn n N (y', e) x')) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => by ring

/-- the channel output with the environment as first register -/
def ces (N : Matrix (B × E) A ℂ) (psi : EuclideanSpace ℂ (R × A)) : EuclideanSpace ℂ (E × (R × B)) :=
  WithLp.toLp 2 fun i => channelSource N psi (i.2.1, (i.2.2, i.1))

lemma ces_state {N : Matrix (B × E) A ℂ} (hN : Nᴴ * N = 1) {psi : EuclideanSpace ℂ (R × A)} (h : IsState psi) : IsState (ces N psi) := by
  apply state_of
  have h1 := nsq_state (chs_state hN h)
  rw [← h1]
  let e : E × (R × B) ≃ R × (B × E) :=
    { toFun := fun i => (i.2.1, (i.2.2, i.1))
      invFun := fun j => (j.2.2, (j.1, j.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.sum_comp e (fun j => ‖channelSource N psi j‖ ^ 2)

lemma ces_bv (n : ℕ) (N : Matrix (B × E) A ℂ) (psi : EuclideanSpace ℂ (R × A)) (e : Fin n → E) (r : Fin n → R) (b : Fin n → B) :
    bv n (ces N psi) (e, (r, b)) = ∑ a : Fin n → A, Nn n N (b, e) a * ∏ t, psi (r t, a t) := by
  rw [Nn_src]; rfl

lemma ces_m (N : Matrix (B × E) A ℂ) (psi : EuclideanSpace ℂ (R × A)) :
    traceRight (pureDensity (channelSource N psi)) = traceLeft (marginalRA (pureDensity (ces N psi))) ∧
    traceLeft (marginalRA (pureDensity (channelSource N psi))) = traceLeft (marginalRB (pureDensity (ces N psi))) ∧
    traceLeft (marginalRB (pureDensity (channelSource N psi))) = traceRight (pureDensity (ces N psi)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext r r'
    simp only [traceRight, traceLeft, marginalRA, idTensorSuperop, of_apply, pureDensity, ces, Fintype.sum_prod_type]
    exact Finset.sum_comm
  · ext r r'
    simp only [traceRight, traceLeft, marginalRA, marginalRB, idTensorSuperop, of_apply, pureDensity, ces, Fintype.sum_prod_type]
    exact Finset.sum_comm
  · ext r r'
    simp only [traceRight, traceLeft, marginalRA, marginalRB, idTensorSuperop, of_apply, pureDensity, ces, Fintype.sum_prod_type]

/-- the encoder isometry of a flat type state -/
lemma flat_W {n d : ℕ} {N : Matrix (B × E) A ℂ} (hN : Nᴴ * N = 1) (psi : EuclideanSpace ℂ (R × A)) {DA : Spectrum R}
    (hDA : DA.density = traceLeft (marginalRA (pureDensity (ces N psi)))) {lam : ℝ} (hl : 0 < lam)
    {J : Matrix (Fin d) (Fin n → R) ℂ} (hJ : J * Jᴴ = 1) (hJl : J * tp n DA.density * Jᴴ = (lam : ℂ) • 1) {k m : ℕ} (hd : d = m * k)
    (vO : (Fin n → E) × ((Fin n → R) × (Fin n → B)) → ℂ)
    (hvO : vO = npr (k3 (1 : Matrix (Fin n → E) (Fin n → E) ℂ) (Jᴴ * J) (1 : Matrix (Fin n → B) (Fin n → B) ℂ)) (bv n (ces N psi)))
    (hnm : nm (k3 (1 : Matrix (Fin n → E) (Fin n → E) ℂ) (Jᴴ * J) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) *ᵥ bv n (ces N psi)) = √(d * lam)) :
    ∃ W : Matrix (Fin n → A) (Fin d) ℂ, Wᴴ * W = 1 ∧
      ∀ e i b, cw J vO ((e, i), b) = ∑ a, Nn n N (b, e) a * W a i * (((√k)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ)) := by
  let Ψ : Matrix (Fin n → R) (Fin n → A) ℂ := Matrix.of fun r a => ∏ t, psi (r t, a t)
  let N' : Matrix (Fin n → A) ((Fin n → E) × (Fin n → B)) ℂ := Matrix.of fun a x => Nn n N (x.2, x.1) a
  have hN' : N' * N'ᴴ = 1 := by
    ext a a'
    have := congrFun (congrFun (Nn_iso hN n) a') a
    rw [Matrix.mul_apply] at this ⊢
    simp only [N', conjTranspose_apply, of_apply, Fintype.sum_prod_type] at this ⊢
    rw [Finset.sum_comm]
    simp only [mul_comm (star _)] at this
    rw [this]; simp only [Matrix.one_apply, eq_comm]
  have hwA : wA (bv n (ces N psi)) = Ψ * N' := by
    ext r ⟨e, b⟩
    simp only [wA, of_apply, ces_bv, Matrix.mul_apply, Ψ, N']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hΨ : Ψ * Ψᴴ = tp n DA.density := by
    rw [hDA, ← blkA, hwA, conjTranspose_mul]
    calc _ = Ψ * (N' * N'ᴴ) * Ψᴴ := by rw [hN', Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  set c : ℂ := ((√lam)⁻¹ : ℂ) with hc
  have hcc : star c * c = ((lam : ℝ) : ℂ)⁻¹ := by
    simp only [hc, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
  have hl0 : ((lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨Matrix.of fun a i => c * (J * Ψ) i a, ?_, ?_⟩
  · ext i j
    have h1 : (J * Ψ) * (J * Ψ)ᴴ = ((lam : ℝ) : ℂ) • 1 := by
      rw [conjTranspose_mul, ← hJl, ← hΨ]; simp only [Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 j) i
    rw [Matrix.mul_apply] at h2 ⊢
    simp only [conjTranspose_apply, of_apply, star_mul'] at h2 ⊢
    calc _ = (star c * c) * ∑ a, (J * Ψ) j a * star ((J * Ψ) i a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [h2, hcc, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hl0, one_mul]
          simp only [Matrix.one_apply, eq_comm]
  · intro e i b
    have h1 : wA vO = ((√(d * lam) : ℂ)⁻¹) • ((Jᴴ * J) * wA (bv n (ces N psi))) := by
      have : wA (k3 (1 : Matrix (Fin n → E) (Fin n → E) ℂ) (Jᴴ * J) (1 : Matrix (Fin n → B) (Fin n → B) ℂ) *ᵥ bv n (ces N psi)) = (Jᴴ * J) * wA (bv n (ces N psi)) := by
        rw [k3_wA]; simp [kronecker]
      rw [← this, hvO, ← hnm]; rfl
    have h2 : cw J vO ((e, i), b) = (J * wA vO) i (e, b) := by
      simp only [cw, Matrix.mul_apply, wA, of_apply]
    have h3 : J * ((Jᴴ * J) * wA (bv n (ces N psi))) = J * Ψ * N' := by
      calc _ = (J * Jᴴ) * (J * wA (bv n (ces N psi))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.one_mul, hwA, Matrix.mul_assoc]
    have h4 : (√(d * lam) : ℂ)⁻¹ = c * (((√k)⁻¹ : ℂ) * ((√m)⁻¹ : ℂ)) := by
      have : √((d:ℝ) * lam) = √m * √k * √lam := by
        rw [hd]; push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rw [this]; push_cast; rw [mul_inv, mul_inv]; ring
    rw [h2, h1, Matrix.mul_smul, h3, Matrix.smul_apply, smul_eq_mul, h4, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [N', of_apply]; ring
end fw

/-- choice of the two register dimensions inside a type class -/
lemma father_dims {HS HB HE δ η : ℝ} {n D : ℕ} (hδ : 0 < δ) (t : 0 ≤ (HS + HE - HB) / 2)
    (h1 : 8 ≤ n * δ) (h2 : (2:ℝ) ^ (-(n:ℝ) * (δ / 2)) ≤ η)
    (d1 : (2:ℝ) ^ ((n:ℝ) * (HS - δ / 8)) ≤ D) (d2 : (D:ℝ) ≤ (2:ℝ) ^ ((n:ℝ) * (HS + δ / 16))) :
    (n * ((HS + HB - HE) / 2 - δ) ≤ 0) ∨ ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m * k ≤ D ∧ D ≤ 2 * (m * k) ∧
      Real.logb 2 m ≤ n * ((HS + HE - HB) / 2 + δ) ∧ n * ((HS + HB - HE) / 2 - δ) ≤ Real.logb 2 k ∧
      (2:ℝ) ^ ((n:ℝ) * (HE + δ / 16)) * k * ((2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) / m) ≤ η := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set x := (2:ℝ) ^ ((n:ℝ) * ((HS + HE - HB) / 2 + δ / 2)) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow (by norm_num) (mul_nonneg hn (by linarith))
  have hxc := Nat.le_ceil x
  have hx2 := ceil_two hx1
  have hm0R : (0:ℝ) < ⌈x⌉₊ := by linarith
  have hm0 : 0 < ⌈x⌉₊ := by exact_mod_cast hm0R
  have e2 : 2 * x = (2:ℝ) ^ (1 + (n:ℝ) * ((HS + HE - HB) / 2 + δ / 2)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rcases Nat.lt_or_ge D ⌈x⌉₊ with hD | hD
  · left
    have h3 : (2:ℝ) ^ ((n:ℝ) * (HS - δ / 8)) < (2:ℝ) ^ (1 + (n:ℝ) * ((HS + HE - HB) / 2 + δ / 2)) := by
      rw [← e2]
      have : (D:ℝ) < ⌈x⌉₊ := by exact_mod_cast hD
      linarith
    rw [Real.rpow_lt_rpow_left_iff (by norm_num)] at h3
    nlinarith
  · right
    have hk0 : 0 < D / ⌈x⌉₊ := Nat.div_pos hD hm0
    have l1 : ⌈x⌉₊ * (D / ⌈x⌉₊) ≤ D := Nat.mul_div_le D _
    have l2 : D < ⌈x⌉₊ * (D / ⌈x⌉₊) + ⌈x⌉₊ := by
      have := Nat.lt_div_mul_add hm0 (a := D); rw [mul_comm] at this; exact this
    have l3 : ⌈x⌉₊ ≤ ⌈x⌉₊ * (D / ⌈x⌉₊) := Nat.le_mul_of_pos_right _ hk0
    have hkR : (0:ℝ) < ((D / ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hk0
    have l4 : (D:ℝ) ≤ 2 * (⌈x⌉₊ * ((D / ⌈x⌉₊ : ℕ) : ℝ)) := by
      have : D ≤ 2 * (⌈x⌉₊ * (D / ⌈x⌉₊)) := by omega
      exact_mod_cast this
    have l5 : ⌈x⌉₊ * ((D / ⌈x⌉₊ : ℕ) : ℝ) ≤ D := by exact_mod_cast l1
    refine ⟨⌈x⌉₊, D / ⌈x⌉₊, hm0, hk0, l1, by omega, ?_, ?_, ?_⟩
    · rw [Real.logb_le_iff_le_rpow (by norm_num) hm0R]
      refine hx2.trans ?_
      rw [e2]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    · rw [Real.le_logb_iff_rpow_le (by norm_num) hkR]
      have h5 : (2:ℝ) ^ ((n:ℝ) * ((HS + HB - HE) / 2 - δ)) * (2 * (2 * x)) ≤ D := by
        refine le_trans ?_ d1
        have : (2:ℝ) ^ ((n:ℝ) * ((HS + HB - HE) / 2 - δ)) * (2 * (2 * x)) =
            (2:ℝ) ^ ((n:ℝ) * ((HS + HB - HE) / 2 - δ) + (1 + (1 + (n:ℝ) * ((HS + HE - HB) / 2 + δ / 2)))) := by
          rw [e2]
          conv_rhs => rw [Real.rpow_add (by norm_num) _ (1 + _), Real.rpow_add (by norm_num) 1 (1 + _), Real.rpow_one]
        rw [this]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith
      have h6 : (2:ℝ) ^ ((n:ℝ) * ((HS + HB - HE) / 2 - δ)) * (2 * ⌈x⌉₊) ≤ ((D / ⌈x⌉₊ : ℕ) : ℝ) * (2 * ⌈x⌉₊) := by
        calc _ ≤ (2:ℝ) ^ ((n:ℝ) * ((HS + HB - HE) / 2 - δ)) * (2 * (2 * x)) := by gcongr
          _ ≤ D := h5
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right h6 (by positivity)
    · have h7 : ((D / ⌈x⌉₊ : ℕ) : ℝ) ≤ (2:ℝ) ^ ((n:ℝ) * (HS + δ / 16)) / x := by
        rw [le_div_iff₀ (by linarith)]
        calc _ ≤ ((D / ⌈x⌉₊ : ℕ) : ℝ) * ⌈x⌉₊ := by gcongr
          _ ≤ D := by linarith
          _ ≤ _ := d2
      calc _ ≤ (2:ℝ) ^ ((n:ℝ) * (HE + δ / 16)) * ((2:ℝ) ^ ((n:ℝ) * (HS + δ / 16)) / x) * ((2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) / x) := by gcongr
        _ = (2:ℝ) ^ ((n:ℝ) * (HE + δ / 16)) * (2:ℝ) ^ ((n:ℝ) * (HS + δ / 16)) * x⁻¹ * (2:ℝ) ^ (-(n:ℝ) * (HB - δ / 8)) * x⁻¹ := by ring
        _ = (2:ℝ) ^ (-(n:ℝ) * (δ * 3 / 4)) := by
            rw [hx, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
        _ ≤ (2:ℝ) ^ (-(n:ℝ) * (δ / 2)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            nlinarith
        _ ≤ η := h2
end MP
end

noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P19 MP
open QAlgorithms.Papers.Independent.Information100.P32 (purity)
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq

namespace MP
lemma class_size {H s σ lam K D : ℝ} {n : ℕ} (hs : s ≤ σ) (hl : 0 < lam) (hK : 0 < K) (hK2 : 2 * K ≤ (2:ℝ) ^ ((n:ℝ) * σ))
    (h1 : 1 / (2 * K) ≤ D * lam) (h2 : D * lam ≤ 1) (h3 : lam ≤ (2:ℝ) ^ (-(n:ℝ) * (H - s))) (h4 : (2:ℝ) ^ (-(n:ℝ) * (H + s)) ≤ lam) :
    (2:ℝ) ^ ((n:ℝ) * (H - 2 * σ)) ≤ D ∧ D ≤ (2:ℝ) ^ ((n:ℝ) * (H + σ)) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hD : 0 < D := by
    by_contra h; push Not at h
    have : 0 < 1 / (2 * K) := by positivity
    nlinarith
  constructor
  · have a1 : 1 ≤ D * lam * (2 * K) := by rwa [div_le_iff₀ (by positivity)] at h1
    have a2 : D * lam * (2 * K) ≤ D * (2:ℝ) ^ (-(n:ℝ) * (H - s)) * (2:ℝ) ^ ((n:ℝ) * σ) := by gcongr
    have a3 : D * (2:ℝ) ^ (-(n:ℝ) * (H - s)) * (2:ℝ) ^ ((n:ℝ) * σ) ≤ D * (2:ℝ) ^ (-((n:ℝ) * (H - 2 * σ))) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hD.le
      nlinarith
    have a4 := a1.trans (a2.trans a3)
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at a4
    exact a4
  · have a1 : D * (2:ℝ) ^ (-((n:ℝ) * (H + σ))) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) h4) hD.le) h2
      nlinarith
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at a1
    exact a1
end MP

set_option maxHeartbeats 1000000 in
theorem solution {R A B E : Type*}
    [Fintype R] [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    [Nonempty R] [Nonempty A] [Nonempty B] [Nonempty E]
    (N : Matrix (B × E) A ℂ) (hN : IsIso N)
    (psi : EuclideanSpace ℂ (R × A)) (hpsi : IsState psi) :
    ∀ eps > (0 : ℝ), ∀ delta > (0 : ℝ), ∃ N0 : ℕ, ∀ n ≥ N0,
      FatherCode (fun M => traceRight (conjSuperop N M)) n
        (mutualInformation (marginalRA (pureDensity (channelSource N psi)))/2)
        (mutualInformation (marginalRB (pureDensity (channelSource N psi)))/2) eps delta := by
  intro eps he delta hd
  have hN' : Nᴴ * N = 1 := by unfold IsIso at hN; convert hN
  have hphi := ces_state hN' hpsi
  obtain ⟨m1, m2, m3⟩ := ces_m N psi
  set phi := ces N psi with hphid
  obtain ⟨DA, DB, DR, hDA, hDB, hDR⟩ := spectra hphi
  obtain ⟨t1, t2, t3⟩ := ent_tri hphi hDA hDB hDR
  have mi1 : mutualInformation (marginalRA (pureDensity (channelSource N psi))) = vnEntropy DA.density + vnEntropy DB.density - vnEntropy DR.density := by
    rw [hDA, hDB, hDR, ← m1, ← m2, ← m3, pd_eq, ← mi_RA]
  have mi2 : mutualInformation (marginalRB (pureDensity (channelSource N psi))) = vnEntropy DA.density + vnEntropy DR.density - vnEntropy DB.density := by
    rw [hDA, hDB, hDR, ← m1, ← m2, ← m3, pd_eq, ← mi_RB]
  rw [mi1, mi2]
  set HS := vnEntropy DA.density
  set HB := vnEntropy DB.density
  set HE := vnEntropy DR.density
  set α := min (1/8) (eps ^ 2 / 32) with hα
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α ≤ 1/8 := min_le_left _ _
  have hα2 : α ≤ eps ^ 2 / 32 := min_le_right _ _
  set η := (eps / 4) ^ 4 with hη
  have hη0 : 0 < η := by positivity
  have lA := Lc_nonneg DA; have lB := Lc_nonneg DB; have lR := Lc_nonneg DR
  set L := 1 + Lc DA + Lc DB + Lc DR with hL
  have hL1 : 1 ≤ L := by linarith
  set τ := (delta / 16) / (2 * L) with hτ
  obtain ⟨ht, -, N1, hN1, H⟩ := jtx phi hphi DA DB DR hDA hDB hDR (α / 8) (by positivity) (delta / 16) (by positivity) τ rfl
  obtain ⟨N2, hN2⟩ := pow_small (c := delta / 2) (by positivity) hη0
  obtain ⟨N3, hN3⟩ := poly_exp (Fintype.card R + 4) (δ := delta / 16) (by positivity)
  have hτL : ∀ l, 0 ≤ l → l ≤ L → τ * l ≤ delta / 16 := by
    intro l h0 hl
    have : τ * L = delta / 32 := by rw [hτ]; field_simp; norm_num
    have h3 : τ * l ≤ τ * L := by gcongr
    linarith
  refine ⟨N1 + N2 + N3 + ⌈8 / delta⌉₊, fun n hn => ?_⟩
  obtain ⟨hn0, -, -, d1, -, -, -, wR', -⟩ := H n (by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hnd : 8 ≤ n * delta := by
    have : 8 / delta ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8 / delta⌉₊ ≤ n))
    rwa [div_le_iff₀ hd] at this
  have hNn := Nn_iso hN' n
  set K : ℝ := ((n:ℝ) + 1) ^ Fintype.card R with hK
  have hK0 : 0 < K := by positivity
  have hK2 : 12 * K ≤ (2:ℝ) ^ ((n:ℝ) * (delta / 16)) := by
    refine le_trans ?_ (hN3 n (by omega))
    rw [pow_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    have : (2:ℝ) ^ 4 ≤ ((n:ℝ) + 1) ^ 4 := by gcongr; linarith
    linarith
  have he' : nsq (bv n phi - k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi) ≤ α / 8 := by
    rw [← nm_sq]; have := nm_nonneg (bv n phi - k3 (tpj DR n τ) (tpj DA n τ) (tpj DB n τ) *ᵥ bv n phi); nlinarith
  obtain ⟨D, lam, hl0, D1, D2, D3, D4, HD⟩ := flat_core phi hphi DA DB DR hDA hDB hn0 hα0 (by linarith) he'
  obtain ⟨E1, E2⟩ := class_size (σ := delta / 16) (hτL _ lA (by linarith)) hl0 hK0 (by linarith) D1 D2 D3 D4
  unfold FatherCode
  rw [pi_nn]
  rcases father_dims (HS := HS) (HB := HB) (HE := HE) (δ := delta) (η := η) (n := n) (D := D) hd (by linarith) hnd (hN2 n (by omega))
    (by convert E1 using 3; ring) E2 with hz | ⟨m, k, hm, hk, d1', d2', r1, r2, r3⟩
  · obtain ⟨Enc, hE, Dec, hD, h0⟩ := father_triv (Nn n N) hNn
    refine ⟨1, 1, one_pos, one_pos, by simpa using hz, ?_, Enc, by convert hE, Dec, by convert hD, ?_⟩
    · simp only [Nat.cast_one, Real.logb_one]
      exact mul_nonneg hn'.le (by linarith)
    · exact le_trans (le_of_eq h0) he.le
  · obtain ⟨J, hJ, hJl, u, vO, v1, v2, v3, v4, v5, v6, v7⟩ := HD (m * k) (Nat.mul_pos hm hk) d1' d2'
    obtain ⟨W, hW, hWv⟩ := flat_W hN' psi hDA hl0 hJ hJl rfl vO v1 v2
    have hJc : Con J := by
      have h1 : Con Jᴴ := con_of_iso (by rw [Matrix.conjTranspose_conjTranspose]; exact hJ)
      simpa using h1.star
    have hM := mrg_herm (cw J u)
    obtain ⟨U, hU⟩ := dec_exists finProdFinEquiv hm hk hM
    have hU1 : (U : Matrix (Fin (m*k)) (Fin (m*k)) ℂ)ᴴ * (U : Matrix (Fin (m*k)) (Fin (m*k)) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 U.2
    obtain ⟨Enc, hE, Dec, hD, hbd⟩ := father_block hk hm finProdFinEquiv u vO v3 (tpj DR n τ) v6 J hJc v5 U hU1 (Nn n N) W hW hWv
    refine ⟨k, m, hk, hm, r2, r1, Enc, by convert hE, Dec, by convert hD, ?_⟩
    refine le_trans (le_of_eq (by congr 1)) (hbd.trans ?_)
    have hx : hs (tpj DR n τ) * k * dev finProdFinEquiv (mrg (cw J u)) U ≤ η := by
      rw [hs_tpj]
      refine le_trans ?_ r3
      have hz : 0 ≤ tsz DR n τ := by rw [← hs_tpj]; exact hs_nonneg _
      have h7 : hs (wB u * (wB u)ᴴ) ≤ (2:ℝ) ^ (-(n:ℝ) * (HB - delta / 8)) := by
        refine v7.trans ?_
        calc _ ≤ (2:ℝ) ^ (-(n:ℝ) * (HB - delta / 16)) * (2:ℝ) ^ ((n:ℝ) * (delta / 16)) := by
              refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hK2 (by positivity) (by positivity)
              have := hτL _ lB (by linarith)
              nlinarith
          _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have : dev finProdFinEquiv (mrg (cw J u)) U ≤ (2:ℝ) ^ (-(n:ℝ) * (HB - delta / 8)) / m := by
        refine hU.trans ?_
        rw [(cw_mrg rfl v5).2.2]; gcongr
      have hdv : 0 ≤ dev finProdFinEquiv (mrg (cw J u)) U := hs_nonneg _
      have := wR'.2
      gcongr
    have hx2 : √(√(hs (tpj DR n τ) * k * dev finProdFinEquiv (mrg (cw J u)) U)) ≤ eps / 4 := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      refine hx.trans (le_of_eq ?_)
      rw [hη]; ring
    have hx3 : √(2 * α) ≤ eps / 4 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith
