import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_residual
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive
import Definitions.Def_ShadowBootstrap_condEst
import Definitions.Def_ShadowBootstrap_recon

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section vec
variable {α : Type} [Fintype α]

lemma bk_conj (u v : α → ℂ) : star (braket u v) = braket v u := by
  simp [braket, mul_comm]

lemma bk_self (v : α → ℂ) : braket v v = (vnormSq v : ℂ) := by
  simp only [braket, vnormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl

lemma vn_nonneg (v : α → ℂ) : 0 ≤ vnormSq v := Finset.sum_nonneg fun _ _ => by positivity

lemma vn_eq (v : α → ℂ) : vnormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

lemma bk_eq (u v : α → ℂ) : braket u v =
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ α) (WithLp.toLp 2 v) := by
  simp [braket, PiLp.inner_apply, mul_comm]

lemma bk_cs (u v : α → ℂ) : ‖braket u v‖ ^ 2 ≤ vnormSq u * vnormSq v := by
  rw [bk_eq, vn_eq, vn_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

lemma fr_nonneg (A : Matrix α α ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma tr_cs (A B : Matrix α α ℂ) : ‖(A * B).trace‖ ^ 2 ≤ frobSq A * frobSq B := by
  have h := bk_cs (fun p : α × α => star (A p.1 p.2)) (fun p : α × α => B p.2 p.1)
  have h1 : braket (fun p : α × α => star (A p.1 p.2)) (fun p : α × α => B p.2 p.1)
      = (A * B).trace := by
    simp [braket, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have h2 : vnormSq (fun p : α × α => star (A p.1 p.2)) = frobSq A := by
    simp [vnormSq, frobSq, Fintype.sum_prod_type]
  have h3 : vnormSq (fun p : α × α => B p.2 p.1) = frobSq B := by
    simp only [vnormSq, frobSq, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rwa [h1, h2, h3] at h

lemma fr_split (O : Matrix α α ℂ) :
    frobSq ((1 / 2 : ℂ) • (O + star O)) + frobSq ((-Complex.I / 2) • (O - star O)) = frobSq O := by
  have key : ∀ x y : ℂ, ‖(1 / 2 : ℂ) * (x + star y)‖ ^ 2 + ‖(-Complex.I / 2) * (x - star y)‖ ^ 2
      = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    intro x y
    simp only [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h : frobSq ((1 / 2 : ℂ) • (O + star O)) + frobSq ((-Complex.I / 2) • (O - star O))
      = ∑ a, ∑ b, (‖O a b‖ ^ 2 + ‖O b a‖ ^ 2) / 2 := by
    simp only [frobSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← key]
    simp [Matrix.star_apply]
  rw [h]
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => ‖O b a‖ ^ 2)]
  simp only [frobSq]; ring

lemma psd_entry [DecidableEq α] {ρ : Matrix α α ℂ} (h : ρ.PosSemidef) (a b : α) :
    ‖ρ a b‖ ^ 2 ≤ (ρ a a).re * (ρ b b).re := by
  have hd := (h.submatrix ![a, b]).det_nonneg
  have hba : ρ b a = star (ρ a b) := (h.isHermitian.apply b a).symm
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hba,
    Complex.star_def, Complex.mul_conj'] at hd
  have ha := h.diag_nonneg (i := a)
  rw [Complex.le_def] at ha hd
  have ha2 : (ρ a a).im = 0 := by simpa using ha.2.symm
  have h1 := hd.1
  have e : ((‖ρ a b‖ : ℂ) ^ 2).re = ‖ρ a b‖ ^ 2 := by norm_cast
  rw [Complex.sub_re, Complex.mul_re, ha2, e] at h1
  simp at h1
  linarith

lemma fr_state_le [DecidableEq α] {ρ : Matrix α α ℂ} (h : ρ.PosSemidef) :
    frobSq ρ ≤ (ρ.trace).re ^ 2 := by
  have : (ρ.trace).re = ∑ a, (ρ a a).re := by simp [Matrix.trace]
  rw [this, pow_two, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => psd_entry h a b

lemma kb_psd [DecidableEq α] (v : α → ℂ) : (ketbra v v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma kb_trace (u v : α → ℂ) : (ketbra u v).trace = braket v u := by
  simp [ketbra, Matrix.trace, Matrix.vecMulVec_apply, braket, mul_comm]

lemma tr_mul_kb (A : Matrix α α ℂ) (u v : α → ℂ) :
    (A * ketbra u v).trace = braket v (A.mulVec u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketbra, Matrix.vecMulVec_apply, braket,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp; ring

lemma fr_kb (u v : α → ℂ) : frobSq (ketbra u v) = vnormSq u * vnormSq v := by
  simp [frobSq, ketbra, Matrix.vecMulVec_apply, vnormSq, mul_pow, Finset.sum_mul_sum]

lemma vn_smul (c : ℂ) (v : α → ℂ) : vnormSq (c • v) = ‖c‖ ^ 2 * vnormSq v := by
  simp [vnormSq, mul_pow, Finset.mul_sum]
end vec

section iid
variable {Ω : Type} [Fintype Ω]

lemma sum_cons {M : Type} [AddCommMonoid M] (N : ℕ) (F : (Fin (N + 1) → Ω) → M) :
    ∑ ω, F ω = ∑ x : Ω, ∑ ω' : Fin N → Ω, F (Fin.cons x ω') := by
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma iid_one (p : Ω → ℝ) (hp : ∑ x, p x = 1) (N : ℕ) :
    ∑ ω : Fin N → Ω, ∏ i, p (ω i) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one, hp]

lemma iid_mean' (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (N : ℕ) (c : ℂ) :
    ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * (∑ i, f (ω i) + c) =
      N * (∑ x, (p x : ℂ) * f x) + c := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ x : Ω, ∑ ω' : Fin N → Ω, ((p x * ∏ i, p (ω' i) : ℝ) : ℂ) *
        (f x + ∑ i, f (ω' i) + c) = p x * (N * (∑ x, (p x : ℂ) * f x) + (f x + c)) := by
      intro x
      rw [← ih (f x + c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl fun x _ => this x]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hp' : ∑ x, (p x : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp]; simp
    rw [hp']; push_cast; ring

lemma iid_var' (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (hf : ∑ x, (p x : ℂ) * f x = 0)
    (N : ℕ) (c : ℂ) :
    ∑ ω : Fin N → Ω, (∏ i, p (ω i)) * ‖∑ i, f (ω i) + c‖ ^ 2 =
      N * (∑ x, p x * ‖f x‖ ^ 2) + ‖c‖ ^ 2 := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    rw [sum_cons]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ x : Ω, ∑ ω' : Fin N → Ω, (p x * ∏ i, p (ω' i)) *
        ‖f x + ∑ i, f (ω' i) + c‖ ^ 2 = p x * (N * (∑ x, p x * ‖f x‖ ^ 2) + ‖f x + c‖ ^ 2) := by
      intro x
      rw [← ih (f x + c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [mul_assoc]; congr 3; ring_nf
    simp only [this]
    have h2 : ∀ x, ‖f x + c‖ ^ 2 = ‖f x‖ ^ 2 + ‖c‖ ^ 2 + 2 * (f x * star c).re := by
      intro x
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have h3 : ∑ x, p x * (2 * (f x * star c).re) = 0 := by
      have : (∑ x, (p x : ℂ) * f x) * star c = 0 := by rw [hf, zero_mul]
      have h4 := congrArg Complex.re this
      rw [Finset.sum_mul, Complex.re_sum] at h4
      calc _ = 2 * ∑ x, ((p x : ℂ) * f x * star c).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_assoc, Complex.re_ofReal_mul]; ring
        _ = 0 := by rw [h4]; simp
    simp only [h2, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, h3]
    push_cast; ring

lemma iid_mean (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i)) =
      ∑ x, (p x : ℂ) * f x := by
  have h := iid_mean' p hp f N 0
  simp only [add_zero] at h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  calc _ = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ ω : Fin N → Ω, ((∏ i, p (ω i) : ℝ) : ℂ) * ∑ i, f (ω i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
    _ = _ := by rw [h]; push_cast; field_simp

lemma var_eq (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (m : ℂ)
    (hm : ∑ x, (p x : ℂ) * f x = m) :
    ∑ x, p x * ‖f x - m‖ ^ 2 = ∑ x, p x * ‖f x‖ ^ 2 - ‖m‖ ^ 2 := by
  have h2 : ∀ x, ‖f x - m‖ ^ 2 = ‖f x‖ ^ 2 + ‖m‖ ^ 2 - 2 * (f x * star m).re := by
    intro x
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have h3 : ∑ x, p x * (2 * (f x * star m).re) = 2 * ‖m‖ ^ 2 := by
    have : (∑ x, (p x : ℂ) * f x) * star m = m * star m := by rw [hm]
    have h4 := congrArg Complex.re this
    rw [Finset.sum_mul, Complex.re_sum] at h4
    calc _ = 2 * ∑ x, ((p x : ℂ) * f x * star m).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_assoc, Complex.re_ofReal_mul]; ring
      _ = _ := by
          rw [h4, Complex.star_def, Complex.mul_conj']
          norm_cast
  simp only [h2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, h3]
  ring

lemma iid_var (p : Ω → ℝ) (hp : ∑ x, p x = 1) (f : Ω → ℂ) (m c : ℂ)
    (hm : ∑ x, (p x : ℂ) * f x = m) (N : ℕ) (hN : 1 ≤ N) :
    ∑ ω : Fin N → Ω, (∏ i, p (ω i)) * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 =
      ‖m - c‖ ^ 2 + 1 / N * (∑ x, p x * ‖f x‖ ^ 2 - ‖m‖ ^ 2) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hp' : ∑ x, (p x : ℂ) = 1 := by rw [← Complex.ofReal_sum, hp]; simp
  have h0 : ∑ x, (p x : ℂ) * (f x - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp', hm]; ring
  have h := iid_var' p hp (fun x => f x - m) h0 N (N * (m - c))
  have h1 : ∀ ω : Fin N → Ω, ‖∑ i, (f (ω i) - m) + N * (m - c)‖ ^ 2 =
      (N : ℝ) ^ 2 * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 := by
    intro ω
    have : ∑ i, (f (ω i) - m) + N * (m - c) =
        (N : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c) := by
      rw [Finset.sum_sub_distrib]; push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [this, norm_mul, mul_pow, Complex.norm_natCast]
  simp only [h1] at h
  rw [var_eq p hp f m hm, norm_mul, mul_pow, Complex.norm_natCast] at h
  have h5 : ∑ ω : Fin N → Ω, (∏ i, p (ω i)) *
      ((N : ℝ) ^ 2 * ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ ω : Fin N → Ω, (∏ i, p (ω i)) *
        ‖((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, f (ω i) - c‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_; ring
  rw [h5] at h
  have h6 : (N : ℝ) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h6
  rw [h]; field_simp; ring
end iid

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section chan
variable {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)

lemma mc_apply (X : Op n) : measChannel E X =
    ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b := by
  simp only [measChannel, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_smul]
  rfl

lemma inv_mc (h : IsUnit (measChannel E)) (X : Op n) :
    measChannelInv E (measChannel E X) = X := by
  have := Ring.inverse_mul_cancel _ h
  exact congrArg (fun f : Module.End ℂ (Op n) => f X) this

lemma mc_inv (h : IsUnit (measChannel E)) (X : Op n) :
    measChannel E (measChannelInv E X) = X := by
  have := Ring.mul_inverse_cancel _ h
  exact congrArg (fun f : Module.End ℂ (Op n) => f X) this

lemma mean_shadow (h : IsUnit (measChannel E)) (X : Op n) :
    ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • shadow E (i, b) = X := by
  conv_rhs => rw [← inv_mc E h X, mc_apply]
  simp only [map_sum, map_smul]
  rfl

lemma U_mul_star (i : ι) : E.mat i * star (E.mat i) = 1 := Matrix.mem_unitaryGroup_iff.mp (E.U i).2
lemma star_mul_U (i : ι) : star (E.mat i) * E.mat i = 1 := Matrix.mem_unitaryGroup_iff'.mp (E.U i).2

lemma diag_sum (i : ι) (X : Op n) : ∑ b, diagEntry E i X b = X.trace := by
  have : ∑ b, diagEntry E i X b = (E.mat i * X * star (E.mat i)).trace := rfl
  rw [this, Matrix.trace_mul_cycle, star_mul_U, one_mul]

lemma diag_sub (i : ι) (X Y : Op n) (b : Bits n) :
    diagEntry E i (X - Y) b = diagEntry E i X b - diagEntry E i Y b := by
  simp [diagEntry, mul_sub, sub_mul]

lemma diag_smul (i : ι) (c : ℂ) (X : Op n) (b : Bits n) :
    diagEntry E i (c • X) b = c * diagEntry E i X b := by
  simp [diagEntry]

lemma diag_psd {R : Op n} (hR : R.PosSemidef) (i : ι) (b : Bits n) :
    0 ≤ (diagEntry E i R b).re ∧ diagEntry E i R b = ((diagEntry E i R b).re : ℂ) := by
  have h : (E.mat i * R * star (E.mat i)).PosSemidef := hR.mul_mul_conjTranspose_same (E.mat i)
  have h2 := h.diag_nonneg (i := b)
  rw [Complex.le_def] at h2
  refine ⟨h2.1, Complex.ext (by simp) ?_⟩
  rw [Complex.ofReal_im]; exact h2.2.symm

/-- outcome expectation written with real weights -/
lemma mean_shadow_re (h : IsUnit (measChannel E)) {R : Op n} (hR : R.PosSemidef) :
    ∑ i, ∑ b, ((E.w.prob i * (diagEntry E i R b).re : ℝ) : ℂ) • shadow E (i, b) = R := by
  conv_rhs => rw [← mean_shadow E h R]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_mul, ← (diag_psd E hR i b).2]

lemma diag_sum_re {R : Op n} (hR : R.PosSemidef) (i : ι) :
    ∑ b, (diagEntry E i R b).re = R.trace.re := by
  rw [← diag_sum E i R, Complex.re_sum]

lemma tr_rot (i : ι) (X : Op n) (b : Bits n) :
    (X * rotProj E i b).trace = diagEntry E i X b := by
  have : (X * rotProj E i b).trace = (E.mat i * X * star (E.mat i) * proj b).trace := by
    rw [rotProj, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [this, proj, diagEntry, Matrix.trace_mul_single]
  simp

lemma mc_self (A B : Op n) : (A * measChannel E B).trace = (measChannel E A * B).trace := by
  rw [mc_apply, mc_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, tr_rot, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.trace_mul_comm (rotProj E i b) B, tr_rot]; ring

lemma inv_self (h : IsUnit (measChannel E)) (A B : Op n) :
    (A * measChannelInv E B).trace = (measChannelInv E A * B).trace := by
  conv_lhs => rw [← mc_inv E h A]
  rw [← mc_self, mc_inv E h]

lemma tr_shadow (h : IsUnit (measChannel E)) (X : Op n) (i : ι) (b : Bits n) :
    (X * shadow E (i, b)).trace = diagEntry E i (measChannelInv E X) b := by
  rw [shadow, inv_self E h, tr_rot]

lemma rot_star (i : ι) (b : Bits n) : star (rotProj E i b) = rotProj E i b := by
  have : star (proj b : Op n) = proj b := by
    ext a c; simp [proj, Matrix.star_apply, Matrix.single_apply, and_comm]
  simp only [rotProj, star_mul, star_star, this, mul_assoc]

lemma diag_star (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i (star X) b = star (diagEntry E i X b) := by
  have : E.mat i * star X * star (E.mat i) = star (E.mat i * X * star (E.mat i)) := by
    simp only [star_mul, star_star, mul_assoc]
  simp only [diagEntry]
  rw [this, Matrix.star_apply]

lemma mc_star (X : Op n) : measChannel E (star X) = star (measChannel E X) := by
  rw [mc_apply, mc_apply]
  simp only [star_sum, star_smul, rot_star, diag_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp

lemma shadow_star (h : IsUnit (measChannel E)) (i : ι) (b : Bits n) :
    star (shadow E (i, b)) = shadow E (i, b) := by
  have h1 : measChannel E (star (shadow E (i, b))) = measChannel E (shadow E (i, b)) := by
    rw [mc_star, shadow, mc_inv E h, rot_star]
  have := congrArg (measChannelInv E) h1
  rwa [inv_mc E h, inv_mc E h] at this

lemma tr_real {A B : Op n} (hA : star A = A) (hB : star B = B) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, hA, hB,
      Matrix.trace_mul_comm]
  exact (Complex.conj_eq_iff_re.mp this).symm

/-- the variance hypothesis -/
def VarHyp (CF : ℝ) : Prop :=
  ∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
      snapVar E ρ O ≤ CF * frobSq O

variable {E}

lemma weights_sum {R : Op n} (hR : R.PosSemidef) :
    ∑ ω, snapProb E R ω = R.trace.re := by
  simp only [snapProb]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, diag_sum_re E hR, ← Finset.sum_mul, E.w.sum_eq_one, one_mul]

lemma sm_herm (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) {O : Op n} (hO : star O = O) :
    ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 ≤ (CF + 1) * frobSq O := by
  have h1 := hv ρ hρ O hO
  have hs : ∑ ω, snapProb E ρ ω = 1 := by rw [weights_sum hρ.1, hρ.2]; simp
  have hx : ∀ ω, ‖(O * shadow E ω).trace‖ ^ 2 = snapEstimate E O ω ^ 2 := by
    rintro ⟨i, b⟩
    rw [tr_real hO (shadow_star E h i b), Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  have hmean : snapMean E ρ O = (O * ρ).trace.re := by
    conv_rhs => rw [← mean_shadow_re E h hρ.1]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [snapMean, Fintype.sum_prod_type]
    rfl
  have hm2 : snapMean E ρ O ^ 2 ≤ frobSq O := by
    rw [hmean]
    have a1 := tr_cs O ρ
    have a2 := fr_state_le hρ.1
    rw [hρ.2] at a2
    have a3 : (O * ρ).trace.re ^ 2 ≤ ‖(O * ρ).trace‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have a4 := fr_nonneg O
    simp at a2
    nlinarith
  have hvar : snapVar E ρ O = ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 - snapMean E ρ O ^ 2 := by
    have : ∀ ω, snapProb E ρ ω * (snapEstimate E O ω - snapMean E ρ O) ^ 2 =
        snapProb E ρ ω * snapEstimate E O ω ^ 2 - 2 * snapMean E ρ O *
          (snapProb E ρ ω * snapEstimate E O ω) + snapProb E ρ ω * snapMean E ρ O ^ 2 := by
      intro ω; ring
    simp only [snapVar, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs]
    have : ∑ ω, snapProb E ρ ω * snapEstimate E O ω = snapMean E ρ O := rfl
    rw [this]; ring
  simp only [hx]
  linarith

lemma sm_state (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (O : Op n) :
    ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 ≤ (CF + 1) * frobSq O := by
  set A : Op n := (1 / 2 : ℂ) • (O + star O) with hA
  set B : Op n := (-Complex.I / 2) • (O - star O) with hB
  have hAs : star A = A := by
    ext a b; simp [hA, Matrix.star_apply]; ring
  have hBs : star B = B := by
    ext a b; simp [hB, Matrix.star_apply]; ring
  have hO : O = A + Complex.I • B := by
    ext a b; simp [hA, hB, Matrix.star_apply]; ring_nf; simp; ring
  have hx : ∀ ω, ‖(O * shadow E ω).trace‖ ^ 2 =
      ‖(A * shadow E ω).trace‖ ^ 2 + ‖(B * shadow E ω).trace‖ ^ 2 := by
    rintro ⟨i, b⟩
    have e : (O * shadow E (i, b)).trace = (A * shadow E (i, b)).trace +
        Complex.I * (B * shadow E (i, b)).trace := by
      conv_lhs => rw [hO]
      rw [add_mul, Matrix.trace_add, Matrix.smul_mul Complex.I B, Matrix.trace_smul, smul_eq_mul]
    rw [e, tr_real hAs (shadow_star E h i b), tr_real hBs (shadow_star E h i b)]
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
  simp only [hx, mul_add, Finset.sum_add_distrib]
  have h1 := sm_herm h hv hρ hAs
  have h2 := sm_herm h hv hρ hBs
  have h3 := fr_split O
  rw [← hA, ← hB] at h3
  rw [← h3]; linarith

/-- homogeneous complex second-moment bound -/
lemma sm_psd (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {R : Op n}
    (hR : R.PosSemidef) (O : Op n) :
    ∑ i, ∑ b, E.w.prob i * (diagEntry E i R b).re * ‖(O * shadow E (i, b)).trace‖ ^ 2 ≤
      (CF + 1) * frobSq O * R.trace.re := by
  have ht0 : 0 ≤ R.trace := hR.trace_nonneg
  have htr : R.trace = (R.trace.re : ℂ) := by
    rw [Complex.le_def] at ht0
    exact Complex.ext (by simp) (by simpa using ht0.2.symm)
  have htn : 0 ≤ R.trace.re := by rw [Complex.le_def] at ht0; exact ht0.1
  by_cases h0 : R.trace.re = 0
  · have : R = 0 := by
      rw [← hR.trace_eq_zero_iff, htr, h0]; simp
    subst this
    simp [diagEntry]
  set t := R.trace.re with ht
  have htpos : 0 < t := lt_of_le_of_ne htn (Ne.symm h0)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast h0
  have hρ : WildeQIT.IsDensityOperator (((t⁻¹ : ℝ) : ℂ) • R) := by
    refine ⟨hR.smul ?_, ?_⟩
    · rw [Complex.le_def]; simp [htn]
    · rw [Matrix.trace_smul, htr, smul_eq_mul]; push_cast; exact inv_mul_cancel₀ htc
  have h1 := sm_state h hv hρ O
  rw [Fintype.sum_prod_type] at h1
  have h2 : ∀ i b, E.w.prob i * (diagEntry E i R b).re * ‖(O * shadow E (i, b)).trace‖ ^ 2 =
      t * (snapProb E (((t⁻¹ : ℝ) : ℂ) • R) (i, b) * ‖(O * shadow E (i, b)).trace‖ ^ 2) := by
    intro i b
    simp only [snapProb, diag_smul, Complex.re_ofReal_mul]
    field_simp
  simp only [h2, ← Finset.mul_sum]
  calc _ ≤ t * ((CF + 1) * frobSq O) := mul_le_mul_of_nonneg_left h1 htn
    _ = _ := by ring

/-- `E ‖ρ̂ v‖² ≤ (C_F+1) d ‖v‖²` -/
lemma sm_vec (h : IsUnit (measChannel E)) {CF : ℝ} (hv : VarHyp E CF) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (v : Bits n → ℂ) :
    ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v) ≤
      (CF + 1) * 2 ^ n * vnormSq v := by
  have h1 : ∀ i b, vnormSq ((shadow E (i, b)).mulVec v) =
      ∑ a, ‖(ketbra v (Pi.single a 1) * shadow E (i, b)).trace‖ ^ 2 := by
    intro i b
    rw [vnormSq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_mul_comm, tr_mul_kb]
    congr 2
    simp [braket, Pi.single_apply]
  have h2 : ∀ a : Bits n, frobSq (ketbra v (Pi.single a 1)) = vnormSq v := by
    intro a
    rw [fr_kb]
    have : vnormSq (Pi.single a (1 : ℂ)) = 1 := by
      simp only [vnormSq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [this, mul_one]
  calc _ = ∑ a : Bits n, ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re *
        ‖(ketbra v (Pi.single a 1) * shadow E (i, b)).trace‖ ^ 2 := by
        simp only [h1, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ a : Bits n, (CF + 1) * vnormSq v := by
        refine Finset.sum_le_sum fun a _ => ?_
        have := sm_psd h hv hρ.1 (ketbra v (Pi.single a 1))
        rw [h2, hρ.2] at this
        simpa using this
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ]
        simp; ring

end chan

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section adj
variable {α : Type} [Fintype α]
lemma bk_adj (A : Matrix α α ℂ) (u v : α → ℂ) :
    braket u (A.mulVec v) = braket ((star A).mulVec u) v := by
  simp only [braket, Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, Finset.sum_mul,
    Matrix.star_apply, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
end adj

section cliff
variable {n : ℕ}

lemma pauli_diag (x z : Bits n) :
    Matrix.diagonal (fun b => pauli (x, z) b b) = pauli (x, z) ∨
    Matrix.diagonal (fun b => pauli (x, z) b b) = 0 := by
  by_cases hx : x = 0
  · left
    subst hx
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
      symm
      simp only [pauli, Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
  · right
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq, pauli, Matrix.of_apply, Matrix.zero_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have : ¬ (a j = a j + x j) := by
        intro h
        apply hj
        simpa using h
      simp [this]
    · simp [Matrix.diagonal_apply_ne _ hab]

lemma one_qubit (a b c d : Fin 2) :
    ∑ z : Fin 2, ((Complex.I ^ ((a - b).val * z.val))⁻¹ * (-1 : ℂ) ^ (z.val * b.val)) *
      (Complex.I ^ ((a - b).val * z.val) *
        if c = d + (a - b) then (-1 : ℂ) ^ (z.val * d.val) else 0) =
      if c = a ∧ d = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_two] <;> norm_num

lemma single_eq (a b : Bits n) : (Matrix.single a b (1 : ℂ) : Op n) =
    ((2 : ℂ) ^ n)⁻¹ • ∑ z : Bits n, (∏ j, ((Complex.I ^ ((a j - b j).val * (z j).val))⁻¹ *
      (-1 : ℂ) ^ ((z j).val * (b j).val))) • pauli (a - b, z) := by
  ext c d
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauli, Matrix.of_apply,
    ← Finset.prod_mul_distrib, Pi.sub_apply]
  have h := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 2)))
    (fun j z => ((Complex.I ^ ((a j - b j).val * z.val))⁻¹ * (-1 : ℂ) ^ (z.val * (b j).val)) *
      (Complex.I ^ ((a j - b j).val * z.val) *
        if c j = d j + (a j - b j) then (-1 : ℂ) ^ (z.val * (d j).val) else 0))).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp only [one_qubit]
  by_cases hcd : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := hcd
    simp
  · have : ∃ j, ¬ (c j = a j ∧ d j = b j) := by
      by_contra hcon
      push Not at hcon
      exact hcd ⟨funext fun j => (hcon j).1, funext fun j => (hcon j).2⟩
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj]), mul_zero]
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩; exact hcd ⟨rfl, rfl⟩

lemma pauli_ext {f g : Op n →ₗ[ℂ] Op n} (h : ∀ l, f (pauli l) = g (pauli l)) : f = g := by
  have h1 : ∀ a b (c : ℂ), f (Matrix.single a b c) = g (Matrix.single a b c) := by
    intro a b c
    have : (Matrix.single a b c : Op n) = c • Matrix.single a b 1 := by simp [Matrix.smul_single]
    rw [this, map_smul, map_smul, single_eq]
    simp only [map_smul, map_sum, h]
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, h1]

variable {ι : Type} [Fintype ι] (E : Primitive n ι)

/-- one-basis dephasing `X ↦ U†Δ(UXU†)U` -/
noncomputable def Phi (i : ι) : Op n →ₗ[ℂ] Op n :=
  ∑ b, (diagFunctional E i b).smulRight (rotProj E i b)

lemma Phi_apply (i : ι) (X : Op n) :
    Phi E i X = ∑ b, diagEntry E i X b • rotProj E i b := by
  simp only [Phi, LinearMap.sum_apply, LinearMap.smulRight_apply]; rfl

lemma Phi_diag (i : ι) (X : Op n) :
    Phi E i X = star (E.mat i) * Matrix.diagonal (diagEntry E i X) * E.mat i := by
  have : Matrix.diagonal (diagEntry E i X) = ∑ b, diagEntry E i X b • (proj b : Op n) := by
    ext a c
    simp only [Matrix.sum_apply, Matrix.smul_apply, proj, Matrix.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hac : a = c
    · subst hac; simp
    · rw [if_neg hac]; symm
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]; · simp
      rintro ⟨rfl, rfl⟩; exact hac rfl
  rw [Phi_apply, this, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma Phi_pauli (i : ι) (hi : IsClifford (E.U i)) (l : Bits n × Bits n) :
    Phi E i (pauli l) = pauli l ∨ Phi E i (pauli l) = 0 := by
  obtain ⟨mu, hmu⟩ := hi l
  have hback : star (E.mat i) * (E.mat i * pauli l * star (E.mat i)) * E.mat i = pauli l := by
    calc _ = (star (E.mat i) * E.mat i) * pauli l * (star (E.mat i) * E.mat i) := by
          simp only [mul_assoc]
      _ = _ := by rw [star_mul_U, one_mul, mul_one]
  have hd : Matrix.diagonal (diagEntry E i (pauli l)) = E.mat i * pauli l * star (E.mat i) ∨
      Matrix.diagonal (diagEntry E i (pauli l)) = 0 := by
    have e : diagEntry E i (pauli l) = fun b => (E.mat i * pauli l * star (E.mat i)) b b := rfl
    rw [e]
    have hm : E.mat i * pauli l * star (E.mat i) = pauli mu ∨
      E.mat i * pauli l * star (E.mat i) = -pauli mu := hmu
    rcases hm with hm | hm <;> rw [hm]
    · exact pauli_diag mu.1 mu.2
    · have : Matrix.diagonal (fun b => (-pauli mu : Op n) b b) =
          -Matrix.diagonal (fun b => pauli mu b b) := by
        ext a c; by_cases h : a = c
        · subst h; simp
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [this]
      rcases pauli_diag mu.1 mu.2 with h | h
      · left; exact congrArg Neg.neg h
      · right; have h' : Matrix.diagonal (fun b => pauli mu b b) = 0 := h
        rw [h', neg_zero]
  rw [Phi_diag]
  rcases hd with h | h <;> rw [h]
  · left; exact hback
  · right; simp

lemma mc_eq_Phi (X : Op n) : measChannel E X = ∑ i, (E.w.prob i : ℂ) • Phi E i X := by
  rw [mc_apply]
  simp only [Phi_apply, Finset.smul_sum, smul_smul]

variable {E}

lemma mc_pauli (hCl : IsCliffordPrimitive E) (l : Bits n × Bits n) :
    ∃ c : ℂ, measChannel E (pauli l) = c • pauli l := by
  classical
  refine ⟨∑ i, (E.w.prob i : ℂ) * (if Phi E i (pauli l) = pauli l then 1 else 0), ?_⟩
  rw [mc_eq_Phi, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (E.w.nonneg i).lt_or_eq with hi | hi
  · split_ifs with h
    · rw [h, mul_one]
    · rw [(Phi_pauli E i (hCl i hi) l).resolve_left h]; simp
  · simp [← hi]

lemma Phi_mc (hCl : IsCliffordPrimitive E) (i : ι) (hi : 0 < E.w.prob i) (X : Op n) :
    Phi E i (measChannel E X) = measChannel E (Phi E i X) := by
  have : (Phi E i).comp (measChannel E) = (measChannel E : Op n →ₗ[ℂ] Op n).comp (Phi E i) := by
    apply pauli_ext
    intro l
    obtain ⟨c, hc⟩ := mc_pauli hCl l
    simp only [LinearMap.comp_apply]
    rcases Phi_pauli E i (hCl i hi) l with h | h
    · rw [hc, map_smul, h, hc]
    · rw [hc, map_smul, h]; simp
  exact congrArg (fun f : Op n →ₗ[ℂ] Op n => f X) this

lemma Phi_inv (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) (i : ι)
    (hi : 0 < E.w.prob i) (X : Op n) :
    measChannelInv E (Phi E i X) = Phi E i (measChannelInv E X) := by
  conv_lhs => rw [← mc_inv E h X, Phi_mc hCl i hi, inv_mc E h]

lemma vn_unitary (A : Op n) (hA : star A * A = 1) (v : Bits n → ℂ) :
    vnormSq (A.mulVec v) = vnormSq v := by
  have h : (vnormSq (A.mulVec v) : ℂ) = vnormSq v := by
    rw [← bk_self, ← bk_self]
    rw [bk_adj, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  exact_mod_cast h

lemma diag_kb (i : ι) (v : Bits n → ℂ) (b : Bits n) :
    diagEntry E i (ketbra v v) b = ((‖(E.mat i).mulVec v b‖ ^ 2 : ℝ) : ℂ) := by
  have : E.mat i * ketbra v v * star (E.mat i) =
      ketbra ((E.mat i).mulVec v) ((E.mat i).mulVec v) := by
    rw [ketbra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ketbra, Matrix.star_mulVec]; rfl
  rw [diagEntry, this, ketbra, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj']
  push_cast; rfl

/-- the conditional mean of a basis -/
noncomputable def Dbar (E : Primitive n ι) (X : Op n) (i : ι) : Op n :=
  ∑ b, diagEntry E i X b • shadow E (i, b)

lemma Dbar_eq (X : Op n) (i : ι) : Dbar E X i = measChannelInv E (Phi E i X) := by
  rw [Phi_apply, map_sum]; simp only [map_smul]; rfl

lemma Dbar_mean (h : IsUnit (measChannel E)) (X : Op n) :
    ∑ i, (E.w.prob i : ℂ) • Dbar E X i = X := by
  conv_rhs => rw [← mean_shadow E h X]
  simp only [Dbar, Finset.smul_sum, smul_smul]

lemma Dbar_vec (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) (X : Op n)
    (i : ι) (hi : 0 < E.w.prob i) (v : Bits n → ℂ) :
    vnormSq ((Dbar E X i).mulVec v) =
      ∑ b, (diagEntry E i (ketbra v v) b).re * ‖(X * shadow E (i, b)).trace‖ ^ 2 := by
  rw [Dbar_eq, Phi_inv hCl h i hi, Phi_diag, mul_assoc, ← Matrix.mulVec_mulVec,
    vn_unitary _ (by rw [star_star]; exact U_mul_star E i), ← Matrix.mulVec_mulVec]
  simp only [vnormSq]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_diagonal, diag_kb, tr_shadow E h, Complex.ofReal_re, norm_mul, mul_pow,
    mul_comm]

lemma Dbar_bound (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) (X : Op n) (v : Bits n → ℂ) :
    ∑ i, E.w.prob i * vnormSq ((Dbar E X i).mulVec v) ≤ (CF + 1) * frobSq X * vnormSq v := by
  have h1 := sm_psd h hv (kb_psd v) X
  rw [kb_trace, bk_self, Complex.ofReal_re] at h1
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (E.w.nonneg i).lt_or_eq with hi | hi
  · rw [Dbar_vec hCl h X i hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp [← hi]

lemma Dbar_var (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) (X : Op n) (v : Bits n → ℂ) :
    ∑ i, E.w.prob i * vnormSq ((Dbar E X i - X).mulVec v) ≤ (CF + 1) * frobSq X * vnormSq v := by
  refine le_trans ?_ (Dbar_bound hCl h hv X v)
  simp only [vnormSq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i a => E.w.prob i * ‖(Dbar E X i).mulVec v a‖ ^ 2)]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm : ∑ i, (E.w.prob i : ℂ) * (Dbar E X i).mulVec v a = X.mulVec v a := by
    conv_rhs => rw [← Dbar_mean h X, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec]; rfl
  have := var_eq E.w.prob E.w.sum_eq_one (fun i => (Dbar E X i).mulVec v a) _ hm
  simp only [Matrix.sub_mulVec, Pi.sub_apply]
  rw [this]
  have := sq_nonneg ‖X.mulVec v a‖
  linarith

end cliff

section shots
variable {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι}

lemma freq_sum {S : ℕ} (bs : Fin S → Bits n) (G : Bits n → ℂ) :
    ∑ z, ((empFreq bs z : ℝ) : ℂ) * G z = ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, G (bs k) := by
  have h : ∑ k, G (bs k) = ∑ z, ((Finset.univ.filter fun a => bs a = z).card : ℂ) * G z := by
    rw [← Finset.sum_fiberwise Finset.univ bs (fun k => G (bs k))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => G z)
      (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [empFreq]; push_cast; ring

lemma shots_one {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (i : ι) :
    ∑ b, (diagEntry E i ρ b).re = 1 := by
  rw [diag_sum_re E hρ.1, hρ.2]; simp

/-- mean of the residual (entrywise, in any linear functional form) -/
lemma res_mean {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (σ : Op n) (i : ι) {S : ℕ}
    (hS : 1 ≤ S) :
    ∑ bs : Fin S → Bits n, ((shotsWeight E ρ i bs : ℝ) : ℂ) • residual E σ i (empFreq bs) =
      Dbar E (ρ - σ) i := by
  ext a c
  have hr : ∀ bs : Fin S → Bits n, residual E σ i (empFreq bs) a c =
      ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, shadow E (i, bs k) a c -
        ∑ z, diagEntry E i σ z * shadow E (i, z) a c := by
    intro bs
    rw [← freq_sum bs (fun z => shadow E (i, z) a c)]
    simp only [ShadowBootstrap.residual, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
  have h1 := iid_mean (fun b => (diagEntry E i ρ b).re) (shots_one hρ i)
    (fun b => shadow E (i, b) a c) S hS
  have h2 := iid_one (fun b => (diagEntry E i ρ b).re) (shots_one hρ i) S
  have h2' : ∑ bs : Fin S → Bits n, ((shotsWeight E ρ i bs : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]; simp only [shotsWeight]; rw [h2]; simp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hr, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, h2', one_mul]
  simp only [shotsWeight]
  rw [h1]
  simp only [Dbar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diag_sub, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (diag_psd E hρ.1 i b).2]

/-- the key second-moment bound on vectors -/
lemma res_key (hCl : IsCliffordPrimitive E) (h : IsUnit (measChannel E)) {CF : ℝ}
    (hv : VarHyp E CF) {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (σ : Op n) {S : ℕ}
    (hS : 1 ≤ S) (v : Bits n → ℂ) :
    ∑ i, ∑ bs : Fin S → Bits n, E.w.prob i * shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) ≤
      (CF + 1) * (frobSq (ρ - σ) + 2 ^ n / S) * vnormSq v := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have step : ∀ i, ∑ bs : Fin S → Bits n, shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) ≤
      vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ b, (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v) := by
    intro i
    have hr : ∀ (bs : Fin S → Bits n) a, (residual E σ i (empFreq bs) - (ρ - σ)).mulVec v a =
        ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ k, (shadow E (i, bs k)).mulVec v a -
          (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) := by
      intro bs a
      rw [← freq_sum bs (fun z => (shadow E (i, z)).mulVec v a)]
      simp only [ShadowBootstrap.residual, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      ring
    have hD : ∀ a, (Dbar E (ρ - σ) i - (ρ - σ)).mulVec v a =
        ∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a -
          (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) := by
      intro a
      simp only [Dbar, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diag_sub, sub_mul, Finset.sum_sub_distrib]
      have : ∀ b, ((diagEntry E i ρ b).re : ℂ) = diagEntry E i ρ b :=
        fun b => (diag_psd E hρ.1 i b).2.symm
      simp only [this]; ring
    simp only [vnormSq, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun b a => 1 / (S : ℝ) *
      ((diagEntry E i ρ b).re * ‖(shadow E (i, b)).mulVec v a‖ ^ 2)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hr, hD]
    have := iid_var (fun b => (diagEntry E i ρ b).re) (shots_one hρ i)
      (fun b => (shadow E (i, b)).mulVec v a) _
      (∑ z, diagEntry E i σ z * (shadow E (i, z)).mulVec v a + (ρ - σ).mulVec v a) rfl S hS
    simp only [shotsWeight]
    rw [this, ← Finset.mul_sum]
    have h3 : 0 ≤ 1 / (S : ℝ) *
        ‖∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a‖ ^ 2 := by positivity
    linarith [mul_sub (1 / (S : ℝ)) (∑ b, (diagEntry E i ρ b).re * ‖(shadow E (i, b)).mulVec v a‖ ^ 2)
      (‖∑ b, ((diagEntry E i ρ b).re : ℂ) * (shadow E (i, b)).mulVec v a‖ ^ 2)]
  calc _ = ∑ i, E.w.prob i * ∑ bs : Fin S → Bits n, shotsWeight E ρ i bs *
        vnormSq ((residual E σ i (empFreq bs) - (ρ - σ)).mulVec v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_; ring
    _ ≤ ∑ i, E.w.prob i * (vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ b, (diagEntry E i ρ b).re * vnormSq ((shadow E (i, b)).mulVec v)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (E.w.nonneg i)
    _ = ∑ i, E.w.prob i * vnormSq ((Dbar E (ρ - σ) i - (ρ - σ)).mulVec v) +
        1 / S * ∑ i, ∑ b, E.w.prob i * (diagEntry E i ρ b).re *
          vnormSq ((shadow E (i, b)).mulVec v) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ (CF + 1) * frobSq (ρ - σ) * vnormSq v + 1 / S * ((CF + 1) * 2 ^ n * vnormSq v) :=
        add_le_add (Dbar_var hCl h hv _ v)
          (mul_le_mul_of_nonneg_left (sm_vec h hv hρ v) (by positivity))
    _ = _ := by field_simp

end shots

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section op
variable {α : Type} [Fintype α] [DecidableEq α]

open scoped Matrix.Norms.L2Operator in
lemma op_le_of_quad (A : Matrix α α ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ u v : α → ℂ, ‖braket u (A.mulVec v)‖ ≤ c * ((vnormSq u + vnormSq v) / 2)) :
    opNorm A ≤ c := by
  have h0 : ∀ v : α → ℂ, Real.sqrt (vnormSq (A.mulVec v)) ≤ c * Real.sqrt (vnormSq v) := by
    intro v
    set a := Real.sqrt (vnormSq (A.mulVec v)) with ha
    set b := Real.sqrt (vnormSq v) with hb
    have ha2 : a ^ 2 = vnormSq (A.mulVec v) := Real.sq_sqrt (vn_nonneg _)
    have hb2 : b ^ 2 = vnormSq v := Real.sq_sqrt (vn_nonneg _)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have key : ∀ t : ℝ, 0 ≤ t → t * a ^ 2 ≤ c * ((t ^ 2 * a ^ 2 + b ^ 2) / 2) := by
      intro t ht
      have h1 := h ((t : ℂ) • A.mulVec v) v
      have h2 : braket ((t : ℂ) • A.mulVec v) (A.mulVec v) = ((t * a ^ 2 : ℝ) : ℂ) := by
        have : braket ((t : ℂ) • A.mulVec v) (A.mulVec v) =
            (t : ℂ) * braket (A.mulVec v) (A.mulVec v) := by
          simp only [braket, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp; ring
        rw [this, bk_self, ha2]; push_cast; rfl
      rw [h2, vn_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, abs_of_nonneg (by positivity), ← ha2, ← hb2] at h1
      exact h1
    by_cases ha' : a = 0
    · rw [ha']; positivity
    have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha')
    by_cases hb' : b = 0
    · exfalso
      have h3 := key (1 / (c + 1)) (by positivity)
      rw [hb'] at h3
      have h4 : c * (((1 / (c + 1)) ^ 2 * a ^ 2 + 0 ^ 2) / 2) =
          (1 / (c + 1)) * a ^ 2 * (c / (c + 1) / 2) := by field_simp; ring
      rw [h4] at h3
      have h5 : c / (c + 1) / 2 < 1 := by
        rw [div_div, div_lt_one (by positivity)]; linarith
      have h6 : 0 < 1 / (c + 1) * a ^ 2 := by positivity
      nlinarith
    have h3 := key (b / a) (by positivity)
    have h4 : b / a * a ^ 2 = b * a := by field_simp
    have h5 : (b / a) ^ 2 * a ^ 2 = b ^ 2 := by field_simp
    rw [h4, h5] at h3
    have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb')
    have h6 : b * a ≤ b * (c * b) := by nlinarith
    exact le_of_mul_le_mul_left h6 hbpos
  rw [opNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h0 x.ofLp
  rw [vn_eq, vn_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

end op

section wt
variable {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι}

lemma shots_nonneg {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (i : ι) {S : ℕ}
    (bs : Fin S → Bits n) : 0 ≤ E.w.prob i * shotsWeight E ρ i bs :=
  mul_nonneg (E.w.nonneg i) (Finset.prod_nonneg fun a _ => (diag_psd E hρ.1 i (bs a)).1)

lemma shots_sum {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ) (S : ℕ) :
    ∑ i, ∑ bs : Fin S → Bits n, E.w.prob i * shotsWeight E ρ i bs = 1 := by
  have : ∀ i, ∑ bs : Fin S → Bits n, shotsWeight E ρ i bs = 1 := fun i =>
    iid_one (fun b => (diagEntry E i ρ b).re) (shots_one hρ i) S
  simp only [← Finset.mul_sum, this, mul_one, E.w.sum_eq_one]

lemma res_mean_tot (h : IsUnit (measChannel E)) {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ)
    (σ : Op n) {S : ℕ} (hS : 1 ≤ S) :
    ∑ i, ∑ bs : Fin S → Bits n, ((E.w.prob i * shotsWeight E ρ i bs : ℝ) : ℂ) •
      residual E σ i (empFreq bs) = ρ - σ := by
  conv_rhs => rw [← Dbar_mean h (ρ - σ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← res_mean hρ σ i hS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [smul_smul]; push_cast; rfl

lemma CF_nonneg {CF : ℝ} (hv : VarHyp E CF) {ψ : Bits n → ℂ} (hψ : IsUnitVec ψ) : 0 ≤ CF := by
  have hρ : WildeQIT.IsDensityOperator (ketbra ψ ψ) :=
    ⟨kb_psd ψ, by rw [kb_trace, bk_self, hψ]; simp⟩
  have h1 := hv _ hρ _ (kb_psd ψ).isHermitian
  rw [fr_kb, hψ] at h1
  have h2 : 0 ≤ snapVar E (ketbra ψ ψ) (ketbra ψ ψ) := by
    refine Finset.sum_nonneg fun ω _ => mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (E.w.nonneg _) (diag_psd E hρ.1 _ _).1
  linarith
end wt


open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

/-- prefix/suffix splitting -/
def concatEquiv {n j : ℕ} (hj : j ≤ n) : Bits (n - j) × Bits j ≃ Bits n where
  toFun p := concatBits p.1 p.2
  invFun z := (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨n - j + i.1, by omega⟩)
  left_inv := by
    rintro ⟨x, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp [concatBits]
    · simp [concatBits]
  right_inv := by
    intro z
    funext i
    simp only [concatBits]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; simp only; omega

lemma sum_concat {M : Type} [AddCommMonoid M] {n j : ℕ} (hj : j ≤ n) (f : Bits n → M) :
    ∑ x : Bits (n - j), ∑ b : Bits j, f (concatBits x b) = ∑ z, f z := by
  rw [← (concatEquiv hj).sum_comp, Fintype.sum_prod_type]; rfl

lemma cond_total {n j : ℕ} (hj : j ≤ n) {ψ : Bits n → ℂ} (hψ : IsUnitVec ψ) :
    ∑ x : Bits (n - j), vnormSq (cond ψ x) = 1 := by
  have := sum_concat hj (fun z => ‖ψ z‖ ^ 2)
  rw [← hψ]; exact this

lemma hist_sum {α : Type} [Fintype α] [DecidableEq α] {S : ℕ} (bs : Fin S → α) (H : α → ℂ) :
    ∑ w, ((histOf bs w : ℕ) : ℂ) * H w = ∑ k, H (bs k) := by
  rw [← Finset.sum_fiberwise Finset.univ bs (fun k => H (bs k))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => H z)
    (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.sum_const, nsmul_eq_mul]
  rfl

lemma wcs {β : Type} [Fintype β] (r : β → ℝ) (hr : ∀ b, 0 ≤ r b) (c : β → ℂ) :
    ‖∑ b, (r b : ℂ) * c b‖ ^ 2 ≤ (∑ b, r b) * ∑ b, r b * ‖c b‖ ^ 2 := by
  have h1 : ‖∑ b, (r b : ℂ) * c b‖ ≤ ∑ b, r b * ‖c b‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr b)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun b _ => hr b)
    (fun b _ => mul_nonneg (hr b) (by positivity)) (fun b _ => by ring)

lemma level_weights {n j : ℕ} (hj : j ≤ n) {ι : Type} [Fintype ι] (E : Primitive j ι)
    {ψ : Bits n → ℂ} (hψ : IsUnitVec ψ) (N S : ℕ) :
    (∀ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j), 0 ≤ levelWeight E ψ data) ∧
    ∑ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j), levelWeight E ψ data = 1 ∧
    (∀ i, ∑ w : Bits (n - j) × Bits j, levelShotProb E ψ i w = 1) ∧
    ∑ x : ι × (Fin S → Bits (n - j) × Bits j),
      E.w.prob x.1 * ∏ a, levelShotProb E ψ x.1 (x.2 a) = 1 := by
  have hnn : ∀ i w, 0 ≤ levelShotProb E ψ i w := fun i w => (diag_psd E (kb_psd _) i _).1
  have h1 : ∀ i, ∑ w : Bits (n - j) × Bits j, levelShotProb E ψ i w = 1 := by
    intro i
    rw [Fintype.sum_prod_type, ← cond_total hj hψ]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := diag_sum_re E (kb_psd (cond ψ x)) i
    rw [kb_trace, bk_self, Complex.ofReal_re] at this
    exact this
  have h2 : ∑ x : ι × (Fin S → Bits (n - j) × Bits j),
      E.w.prob x.1 * ∏ a, levelShotProb E ψ x.1 (x.2 a) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    rw [← E.w.sum_eq_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iid_one _ (h1 i) S, mul_one]
  refine ⟨fun data => Finset.prod_nonneg fun i _ => mul_nonneg (E.w.nonneg _)
    (Finset.prod_nonneg fun a _ => hnn _ _), ?_, h1, h2⟩
  exact iid_one (fun x : ι × (Fin S → Bits (n - j) × Bits j) =>
    E.w.prob x.1 * ∏ a, levelShotProb E ψ x.1 (x.2 a)) h2 N

lemma cond_est (CF : ℝ) (n j : ℕ) (hj : j ≤ n) {ι : Type} [Fintype ι] (E : Primitive j ι)
    (hinv : IsUnit (measChannel E)) (hvar : VarHyp E CF)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) (x : Bits (n - j)) (N S : ℕ) (hN : 1 ≤ N) (hS : 1 ≤ S)
    (O : Op j) :
    ∑ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
        ((levelWeight E ψ data : ℝ) : ℂ) *
          condEst E x O S (fun i => ((data i).1, histOf (data i).2))
      = (O * ketbra (cond ψ x) (cond ψ x)).trace ∧
    ∑ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
        levelWeight E ψ data *
          ‖condEst E x O S (fun i => ((data i).1, histOf (data i).2))
            - (O * ketbra (cond ψ x) (cond ψ x)).trace‖ ^ 2
      ≤ (CF + 1) * frobSq O / N *
          (vnormSq (cond ψ x) ^ 2 + vnormSq (cond ψ x) / S) := by
  classical
  set φ := cond ψ x with hφ
  set R := ketbra φ φ with hR
  have hRp : R.PosSemidef := kb_psd φ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  let Y : ι → Bits (n - j) × Bits j → ℂ :=
    fun i w => if w.1 = x then (O * shadow E (i, w.2)).trace else 0
  let G : ι × (Fin S → Bits (n - j) × Bits j) → ℂ :=
    fun d => ((1 / (S : ℝ) : ℝ) : ℂ) * ∑ a, Y d.1 (d.2 a)
  let q : ι × (Fin S → Bits (n - j) × Bits j) → ℝ :=
    fun d => E.w.prob d.1 * ∏ a, levelShotProb E ψ d.1 (d.2 a)
  obtain ⟨-, -, hl1, hq1⟩ := level_weights hj E hψ N S
  have hnn : ∀ i w, 0 ≤ levelShotProb E ψ i w := fun i w => (diag_psd E (kb_psd _) i _).1
  have hcE : ∀ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
      condEst E x O S (fun i => ((data i).1, histOf (data i).2)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, G (data i) := by
    intro data
    simp only [condEst, G]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hist_sum (data i).2 (Y (data i).1), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp [Y]
    · intro x' _ hx'; simp [Y, hx']
    · simp
  have hYsum : ∀ (i : ι) (M : Type) [AddCommMonoid M] (F : ℝ → ℂ → M), (∀ r, F r 0 = 0) →
      ∑ w, F (levelShotProb E ψ i w) (Y i w) =
        ∑ b, F (diagEntry E i R b).re (O * shadow E (i, b)).trace := by
    intro i M _ F hF
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [Y, levelShotProb, hR, hφ]
    · intro x' _ hx'; simp [Y, hx', hF]
    · simp
  let mm : ι → ℂ := fun i => ∑ b, ((diagEntry E i R b).re : ℂ) * (O * shadow E (i, b)).trace
  let V : ι → ℝ := fun i => ∑ b, (diagEntry E i R b).re * ‖(O * shadow E (i, b)).trace‖ ^ 2
  have hmi : ∀ i, ∑ w, (levelShotProb E ψ i w : ℂ) * Y i w = mm i := fun i =>
    hYsum i ℂ (fun r c => (r : ℂ) * c) (by simp)
  have hVi : ∀ i, ∑ w, levelShotProb E ψ i w * ‖Y i w‖ ^ 2 = V i := fun i =>
    hYsum i ℝ (fun r c => r * ‖c‖ ^ 2) (by simp)
  have hmtot : ∑ i, (E.w.prob i : ℂ) * mm i = (O * R).trace := by
    conv_rhs => rw [← mean_shadow_re E hinv hRp]
    simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  have hGmean : ∑ d, (q d : ℂ) * G d = (O * R).trace := by
    rw [Fintype.sum_prod_type, ← hmtot]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := iid_mean (levelShotProb E ψ i) (hl1 i) (Y i) S hS
    rw [hmi] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bs _ => ?_
    simp only [q, G]; push_cast; ring
  have hlw : ∀ data : Fin N → ι × (Fin S → Bits (n - j) × Bits j),
      levelWeight E ψ data = ∏ i, q (data i) := fun _ => rfl
  constructor
  · simp only [hcE, hlw]
    rw [iid_mean q hq1 G N hN, hGmean]
  · simp only [hcE, hlw]
    rw [iid_var q hq1 G _ _ hGmean N hN, sub_self, norm_zero]
    set p := vnormSq φ with hp
    have hp0 : 0 ≤ p := vn_nonneg _
    have htr : R.trace.re = p := by rw [hR, kb_trace, bk_self, Complex.ofReal_re]
    have hV : ∑ i, E.w.prob i * V i ≤ (CF + 1) * frobSq O * p := by
      have := sm_psd hinv hvar hRp O
      rw [htr] at this
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    have hm2 : ∀ i, ‖mm i‖ ^ 2 ≤ p * V i := by
      intro i
      have := wcs (fun b => (diagEntry E i R b).re) (fun b => (diag_psd E hRp i b).1)
        (fun b => (O * shadow E (i, b)).trace)
      rwa [diag_sum_re E hRp, htr] at this
    have hGsq : ∑ d, q d * ‖G d‖ ^ 2 ≤ (p + 1 / S) * ∑ i, E.w.prob i * V i := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := iid_var (levelShotProb E ψ i) (hl1 i) (Y i) (mm i) 0 (hmi i) S hS
      rw [hVi] at h1
      simp only [sub_zero] at h1
      have h2 : ∑ bs, q (i, bs) * ‖G (i, bs)‖ ^ 2 = E.w.prob i *
          (‖mm i‖ ^ 2 + 1 / S * (V i - ‖mm i‖ ^ 2)) := by
        rw [← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun bs _ => ?_
        simp only [q, G]; ring
      rw [h2]
      have h3 : 0 ≤ 1 / (S : ℝ) * ‖mm i‖ ^ 2 := by positivity
      have h4 : ‖mm i‖ ^ 2 + 1 / S * (V i - ‖mm i‖ ^ 2) ≤ (p + 1 / S) * V i := by
        have := hm2 i
        rw [mul_sub, add_mul]; linarith
      calc _ ≤ E.w.prob i * ((p + 1 / S) * V i) := mul_le_mul_of_nonneg_left h4 (E.w.nonneg i)
        _ = _ := by ring
    have h5 : ∑ d, q d * ‖G d‖ ^ 2 ≤ (p + 1 / S) * ((CF + 1) * frobSq O * p) :=
      hGsq.trans (mul_le_mul_of_nonneg_left hV (by positivity))
    have h6 := sq_nonneg ‖(O * R).trace‖
    calc _ ≤ 1 / (N : ℝ) * ((p + 1 / S) * ((CF + 1) * frobSq O * p)) := by
          have : (0 : ℝ) ≤ 1 / N := by positivity
          have h7 := mul_le_mul_of_nonneg_left
            (show ∑ d, q d * ‖G d‖ ^ 2 - ‖(O * R).trace‖ ^ 2 ≤
              (p + 1 / S) * ((CF + 1) * frobSq O * p) by linarith) this
          simpa using h7
      _ = _ := by field_simp


open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

section
variable {α : Type} [Fintype α]
variable [DecidableEq α]

lemma vn_mulVec (A : Matrix α α ℂ) (v : α → ℂ) :
    vnormSq (A.mulVec v) ≤ opNorm A ^ 2 * vnormSq v := by
  rw [vn_eq, vn_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [opNorm] using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v : EuclideanSpace ℂ α)) 2

open scoped Matrix.Norms.L2Operator in
lemma op_nonneg (A : Matrix α α ℂ) : 0 ≤ opNorm A := norm_nonneg A

lemma quad_le (A : Matrix α α ℂ) (v : α → ℂ) (hv : vnormSq v = 1) :
    ‖braket v (A.mulVec v)‖ ≤ opNorm A := by
  have h1 := bk_cs v (A.mulVec v)
  have h2 := vn_mulVec A v
  rw [hv] at h1 h2
  exact abs_le_of_sq_le_sq' (by linarith) (op_nonneg A) |>.2
end

theorem node_bound (D : ℕ) (φ : Bits (D + 1) → ℂ) (u : Fin 2 → Bits D → ℂ)
    (hu : ∀ c, IsUnitVec (u c)) (Bh : Matrix (Fin 2) (Fin 2) ℂ) (hBh : Bh.IsHermitian)
    (α : Fin 2 → ℂ) (hα : IsTopEigvec Bh α) :
    vnormSq φ - ‖braket φ (combine u α)‖ ^ 2 ≤
      ∑ c : Fin 2, (vnormSq (fun y : Bits D => φ (Fin.cons c y)) -
          ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ ^ 2)
        + 2 * opNorm (Bh - Bmat φ u) := by
  set b : Fin 2 → ℂ := fun a => braket (qVec u a) φ with hb
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Bits (D+1) → M),
      ∑ z, f z = ∑ c : Fin 2, ∑ y : Bits D, f (Fin.cons c y) := by
    intro M _ f
    rw [← (Fin.consEquiv (fun _ : Fin (D+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    rfl
  have hbc : ∀ c, braket φ (qVec u c) = braket (fun y : Bits D => φ (Fin.cons c y)) (u c) := by
    intro c
    simp only [braket]
    rw [hsum]
    rw [Finset.sum_eq_single c]
    · simp [qVec]
    · intro d _ hd; simp [qVec, hd]
    · simp
  have hn : vnormSq φ = ∑ c : Fin 2, vnormSq (fun y : Bits D => φ (Fin.cons c y)) := by
    simp only [vnormSq]; rw [hsum]
  have hnb : ∀ c, ‖b c‖ = ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ := by
    intro c; rw [← hbc, ← bk_conj, norm_star]
  have hquad : ∀ v : Fin 2 → ℂ, braket v ((Bmat φ u).mulVec v) = ((‖braket b v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    have h1 : (Bmat φ u).mulVec v = fun a => b a * braket b v := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Bmat, braket, hb]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := bk_conj (qVec u c) φ
      simp only [braket] at this
      rw [this]; ring
    have h2 : braket v (fun a => b a * braket b v) = braket v b * braket b v := by
      simp only [braket, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [h1, h2, ← bk_conj b v, Complex.star_def, Complex.conj_mul']
    push_cast; rfl
  have hcomb : ‖braket φ (combine u α)‖ = ‖braket b α‖ := by
    congr 1
    have : braket φ (combine u α) = α 0 * braket φ (qVec u 0) + α 1 * braket φ (qVec u 1) := by
      simp only [braket, combine, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [this, ← bk_conj (qVec u 0), ← bk_conj (qVec u 1)]
    simp only [braket, Fin.sum_univ_two, hb]; ring
  have hsplit : ∀ v, vnormSq v = 1 →
      |(braket v (Bh.mulVec v)).re - ‖braket b v‖ ^ 2| ≤ opNorm (Bh - Bmat φ u) := by
    intro v hv
    refine le_trans ?_ (quad_le (Bh - Bmat φ u) v hv)
    have : braket v ((Bh - Bmat φ u).mulVec v) = braket v (Bh.mulVec v) -
        ((‖braket b v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hquad, Matrix.sub_mulVec]
      simp [braket, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, Complex.ofReal_re]
  have key : vnormSq b ≤ ‖braket b α‖ ^ 2 + 2 * opNorm (Bh - Bmat φ u) := by
    by_cases h0 : vnormSq b = 0
    · rw [h0]; have := op_nonneg (Bh - Bmat φ u); positivity
    have hpos : 0 < vnormSq b := lt_of_le_of_ne (vn_nonneg b) (Ne.symm h0)
    set s : ℝ := (Real.sqrt (vnormSq b))⁻¹ with hs
    have hs2 : s ^ 2 * vnormSq b = 1 := by
      rw [hs, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ h0]
    have hv : vnormSq (fun a => (s : ℂ) * b a) = 1 := by
      rw [← hs2]
      simp only [vnormSq, norm_mul, mul_pow, Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
    have hbv : ‖braket b (fun a => (s : ℂ) * b a)‖ ^ 2 = vnormSq b := by
      have : braket b (fun a => (s : ℂ) * b a) = (s : ℂ) * braket b b := by
        simp only [braket, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      rw [this, bk_self, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, pow_two (vnormSq b), ← mul_assoc,
        hs2, one_mul]
    have h1 := hsplit _ hv
    have h2 := hsplit α hα.1
    have h3 := hα.2 _ hv
    rw [hbv] at h1
    rw [abs_le] at h1 h2
    linarith [h1.1, h2.2]
  have hvb : vnormSq b = ∑ c, ‖braket (fun y : Bits D => φ (Fin.cons c y)) (u c)‖ ^ 2 := by
    simp only [vnormSq, hnb]
  rw [Finset.sum_sub_distrib, ← hn, ← hvb, hcomb]
  linarith

open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

lemma op_le_frob {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    opNorm A ≤ Real.sqrt (frobSq A) := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNorm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have h1 : vnormSq (A.mulVec x.ofLp) ≤ frobSq A * vnormSq x.ofLp := by
    rw [frobSq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have := bk_cs (fun b => star (A a b)) x.ofLp
    have e1 : braket (fun b => star (A a b)) x.ofLp = A.mulVec x.ofLp a := by
      simp [braket, Matrix.mulVec, dotProduct]
    have e2 : vnormSq (fun b => star (A a b)) = ∑ b, ‖A a b‖ ^ 2 := by simp [vnormSq]
    rwa [e1, e2] at this
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (fr_nonneg A), vn_eq, vn_eq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h2
  exact h2

lemma qVec_norm {D : ℕ} (u : Bits D → ℂ) (c : Fin 2) (u' : Fin 2 → Bits D → ℂ)
    (h : u' c = u) : vnormSq (qVec u' c) = vnormSq u := by
  simp only [vnormSq]
  rw [← (Fin.consEquiv (fun _ : Fin (D+1) => Fin 2)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp [qVec, Fin.consEquiv, h]
  · intro d _ hd
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [qVec, Fin.consEquiv, hd]
  · simp

lemma combine_unit {D : ℕ} (u : Fin 2 → Bits D → ℂ) (hu : ∀ c, IsUnitVec (u c)) (α : Fin 2 → ℂ)
    (hα : vnormSq α = 1) : IsUnitVec (combine u α) := by
  have h1 : ∀ z, ‖combine u α z‖ ^ 2 = ‖α 0‖ ^ 2 * ‖qVec u 0 z‖ ^ 2 + ‖α 1‖ ^ 2 * ‖qVec u 1 z‖ ^ 2 := by
    intro z
    simp only [combine, qVec]
    have hz : z 0 = 0 ∨ z 0 = 1 := by omega
    rcases hz with h | h <;> simp [h, mul_pow]
  have h2 := qVec_norm (u 0) 0 u rfl
  have h3 := qVec_norm (u 1) 1 u rfl
  rw [hu 0] at h2
  rw [hu 1] at h3
  simp only [IsUnitVec, vnormSq, h1, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  rw [h2, h3, mul_one, mul_one]
  rw [Fin.sum_univ_two] at hα
  exact hα

/-- integrating out one coordinate of a product law -/
lemma pi_fiber {m : ℕ} {β : Fin m → Type} [∀ j, Fintype (β j)]
    (W : ∀ j, β j → ℝ) (hW0 : ∀ j y, 0 ≤ W j y) (hW1 : ∀ j, ∑ y, W j y = 1) (D : Fin m)
    (g : (∀ j, β j) → ℝ) (B : ℝ)
    (h : ∀ raw : ∀ j, β j, ∑ y, W D y * g (Function.update raw D y) ≤ B) :
    ∑ raw : ∀ j, β j, (∏ j, W j (raw j)) * g raw ≤ B := by
  classical
  have hne : Nonempty (β D) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hW1 D
    simp at this
  obtain ⟨y0⟩ := hne
  let e := (Equiv.piSplitAt D β).symm
  have heD : ∀ y r, e (y, r) D = y := by intro y r; simp [e, Equiv.piSplitAt]
  have her : ∀ y r (j : {j // j ≠ D}), e (y, r) j.1 = r j := by
    intro y r j; simp [e, Equiv.piSplitAt, j.2]
  have hup : ∀ y r, Function.update (e (y0, r)) D y = e (y, r) := by
    intro y r
    funext j
    by_cases hj : j = D
    · subst hj; rw [Function.update_self, heD]
    · rw [Function.update_of_ne hj, her y0 r ⟨j, hj⟩, her y r ⟨j, hj⟩]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hp : ∀ y r, ∏ j, W j (e (y, r) j) = W D y * ∏ j : {j // j ≠ D}, W j.1 (r j) := by
    intro y r
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ D, heD]
    simp only [her]
  have hr1 : ∑ r : (∀ j : {j // j ≠ D}, β j.1), ∏ j, W j.1 (r j) = 1 := by
    have h1 := Finset.prod_univ_sum (fun j : {j // j ≠ D} => (Finset.univ : Finset (β j.1)))
      (fun j y => W j.1 y)
    rw [Fintype.piFinset_univ] at h1
    rw [← h1]
    simp [hW1]
  calc _ = ∑ r : (∀ j : {j // j ≠ D}, β j.1), (∏ j, W j.1 (r j)) *
        ∑ y, W D y * g (Function.update (e (y0, r)) D y) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hp, hup]; ring
    _ ≤ ∑ r : (∀ j : {j // j ≠ D}, β j.1), (∏ j, W j.1 (r j)) * B :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h _)
          (Finset.prod_nonneg fun j _ => hW0 _ _)
    _ = B := by rw [← Finset.sum_mul, hr1, one_mul]

/-- appending a bit to the prefix -/
def childEquiv {n D : ℕ} (hD : D < n) : Bits (n - (D + 1)) × Fin 2 ≃ Bits (n - D) where
  toFun p := childPrefix p.1 p.2
  invFun z := (fun i => z ⟨i.1, by omega⟩, z ⟨n - (D + 1), by omega⟩)
  left_inv := by
    rintro ⟨x, c⟩
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [childPrefix]
    · simp [childPrefix]
  right_inv := by
    intro z
    funext i
    simp only [childPrefix]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; simp only; omega

lemma cond_child {n D : ℕ} (hD : D < n) (ψ : Bits n → ℂ) (x : Bits (n - (D + 1))) (c : Fin 2) :
    (fun y : Bits D => cond ψ x (Fin.cons c y : Bits (D + 1))) = cond ψ (childPrefix x c) := by
  funext y
  simp only [ShadowBootstrap.cond]
  congr 1
  funext i
  simp only [concatBits, childPrefix]
  by_cases h1 : i.1 < n - (D + 1)
  · have h2 : i.1 < n - D := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 < n - D
    · have h3 : (⟨i.1 - (n - (D + 1)), by omega⟩ : Fin (D + 1)) = 0 := by
        apply Fin.ext; simp only [Fin.val_zero]; omega
      simp only [h1, h2, dite_true, dite_false]
      rw [h3, Fin.cons_zero]
    · have h3 : (⟨i.1 - (n - (D + 1)), by omega⟩ : Fin (D + 1)) =
          Fin.succ ⟨i.1 - (n - D), by omega⟩ := by
        apply Fin.ext; simp only [Fin.succ_mk]; omega
      simp only [h1, h2, dite_false]
      rw [h3, Fin.cons_succ]

section main
variable {n : ℕ} {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  (E : (j : ℕ) → Primitive j (ι j)) (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ)
  (N S : ℕ → ℕ)

abbrev Rec (n : ℕ) (ι : ℕ → Type) (N : ℕ → ℕ) := (j : Fin n) → Fin (N (n - (j.1 + 1))) →
      ι (j.1 + 1) × (Bits (n - (j.1 + 1)) × Bits (j.1 + 1) → ℕ)

/-- the matrix of conditional estimates for given child vectors -/
noncomputable def cmat {j M : ℕ} {κ : Type} [Fintype κ] (F : Primitive (j + 1) κ)
    (x : Bits (n - (j + 1))) (u : Fin 2 → Bits j → ℂ) (s : ℕ)
    (r : Fin M → κ × (Bits (n - (j + 1)) × Bits (j + 1) → ℕ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => condEst F x (ketbra (qVec u b) (qVec u a)) s r

/-- the estimated reconstruction matrix of a node -/
noncomputable def Bhat (rec : Rec n ι N) (D : ℕ) (h : D < n) (x : Bits (n - (D + 1))) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  cmat (E (D + 1)) x (fun c => recon E choose N S rec D (childPrefix x c)) (S (n - (D + 1)))
    (rec ⟨D, h⟩)

lemma recon_succ (rec : Rec n ι N) (D : ℕ) (h : D < n) (x : Bits (n - (D + 1))) :
    recon E choose N S rec (D + 1) x =
      combine (fun c => recon E choose N S rec D (childPrefix x c))
        (choose (Bhat E choose N S rec D h x)) := by
  rw [recon]
  refine congrArg (combine _) (congrArg choose ?_)
  exact dif_pos h

lemma recon_congr (rec rec' : Rec n ι N) (D : ℕ) (hD : D ≤ n)
    (h : ∀ j : Fin n, j.1 < D → rec j = rec' j) (x : Bits (n - D)) :
    recon E choose N S rec D x = recon E choose N S rec' D x := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have hc : ∀ c, recon E choose N S rec D (childPrefix x c) =
        recon E choose N S rec' D (childPrefix x c) := fun c =>
      ih (by omega) (fun j hj => h j (by omega)) _
    rw [recon_succ E choose N S rec D (by omega), recon_succ E choose N S rec' D (by omega)]
    unfold Bhat
    simp only [hc, h ⟨D, by omega⟩ (by simp)]

lemma condEst_star {j M : ℕ} (hj : IsUnit (measChannel (E j))) (x : Bits (n - j)) (O : Op j)
    (s : ℕ) (r : Fin M → ι j × (Bits (n - j) × Bits j → ℕ)) :
    star (condEst (E j) x O s r) = condEst (E j) x (star O) s r := by
  have h1 : ∀ i b, star (O * shadow (E j) (i, b)).trace = (star O * shadow (E j) (i, b)).trace := by
    intro i b
    rw [← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul,
      shadow_star (E j) hj, Matrix.trace_mul_comm]
  simp only [condEst, star_mul', star_sum, h1]
  simp

lemma Bhat_herm (rec : Rec n ι N) (D : ℕ) (h : D < n) (hj : IsUnit (measChannel (E (D + 1))))
    (x : Bits (n - (D + 1))) : (Bhat E choose N S rec D h x).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  simp only [Bhat, cmat]
  rw [condEst_star E hj]
  congr 1
  ext p q
  simp [ketbra, Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]

lemma recon_unit (rec : Rec n ι N) (hchoose : IsTopEigRule choose)
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j))) (D : ℕ) (hD : D ≤ n)
    (x : Bits (n - D)) : IsUnitVec (recon E choose N S rec D x) := by
  induction D with
  | zero => simp [recon, IsUnitVec, vnormSq]
  | succ D ih =>
    rw [recon_succ E choose N S rec D (by omega)]
    exact combine_unit _ (fun c => ih (by omega) _) _
      (hchoose _ (Bhat_herm E choose N S rec D (by omega) (hinv _ (by omega) hD) x)).1

/-- total loss of a level -/
noncomputable def loss (ψ : Bits n → ℂ) (rec : Rec n ι N) (D : ℕ) : ℝ :=
  ∑ x : Bits (n - D), (vnormSq (cond ψ x) - ‖braket (cond ψ x) (recon E choose N S rec D x)‖ ^ 2)

/-- matrix error of a node -/
noncomputable def nerr (ψ : Bits n → ℂ) (rec : Rec n ι N) (D : ℕ) (h : D < n)
    (x : Bits (n - (D + 1))) : ℝ :=
  opNorm (Bhat E choose N S rec D h x -
    Bmat (cond ψ x) (fun c => recon E choose N S rec D (childPrefix x c)))

lemma loss_step (ψ : Bits n → ℂ) (rec : Rec n ι N) (hchoose : IsTopEigRule choose)
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j))) (D : ℕ) (hD : D < n) :
    loss E choose N S ψ rec (D + 1) ≤ loss E choose N S ψ rec D +
      ∑ x, 2 * nerr E choose N S ψ rec D hD x := by
  have h1 : loss E choose N S ψ rec D = ∑ x : Bits (n - (D + 1)), ∑ c : Fin 2,
      (vnormSq (cond ψ (childPrefix x c)) -
        ‖braket (cond ψ (childPrefix x c)) (recon E choose N S rec D (childPrefix x c))‖ ^ 2) := by
    rw [loss, ← (childEquiv hD).sum_comp, Fintype.sum_prod_type]; rfl
  rw [h1, ← Finset.sum_add_distrib, loss]
  refine Finset.sum_le_sum fun x _ => ?_
  have hH := Bhat_herm E choose N S rec D hD (hinv _ (by omega) (by omega)) x
  have := node_bound D (cond ψ x) (fun c => recon E choose N S rec D (childPrefix x c))
    (fun c => recon_unit E choose N S rec hchoose hinv D (by omega) _) _ hH _ (hchoose _ hH)
  rw [recon_succ E choose N S rec D hD]
  simp only [cond_child hD] at this
  exact this

lemma loss_total (ψ : Bits n → ℂ) (rec : Rec n ι N) (hchoose : IsTopEigRule choose)
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j))) (D : ℕ) (hD : D ≤ n) :
    loss E choose N S ψ rec D ≤ ∑ d : Fin n, if d.1 < D then
      ∑ x, 2 * nerr E choose N S ψ rec d.1 d.2 x else 0 := by
  induction D with
  | zero =>
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero]
    refine le_of_eq (Finset.sum_eq_zero fun x _ => ?_)
    simp [recon, vnormSq, braket]
  | succ D ih =>
    refine (loss_step E choose N S ψ rec hchoose hinv D (by omega)).trans ?_
    have hDn : D < n := by omega
    have h1 : ∀ d : Fin n, (if d.1 < D + 1 then ∑ x, 2 * nerr E choose N S ψ rec d.1 d.2 x else 0) =
        (if d.1 < D then ∑ x, 2 * nerr E choose N S ψ rec d.1 d.2 x else 0) +
        (if d = ⟨D, hDn⟩ then ∑ x, 2 * nerr E choose N S ψ rec d.1 d.2 x else 0) := by
      intro d
      by_cases h2 : d.1 < D
      · have h3 : d ≠ ⟨D, hDn⟩ := by intro h; rw [h] at h2; simp at h2
        simp [h2, h3, Nat.lt_succ_of_lt h2]
      · by_cases h3 : d = ⟨D, hDn⟩
        · subst h3; simp
        · have h4 : ¬ d.1 < D + 1 := by
            intro h5; apply h3; apply Fin.ext; simp only; omega
          simp [h2, h3, h4]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_le_add (ih (by omega)) le_rfl

end main

section expect
variable {n : ℕ} {ι : ℕ → Type} [∀ j, Fintype (ι j)]

lemma nerr_level (CF : ℝ) (E : (j : ℕ) → Primitive j (ι j))
    (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (N S : ℕ → ℕ) (hchoose : IsTopEigRule choose)
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j)))
    (hvar : ∀ j, 1 ≤ j → j ≤ n → VarHyp (E j) CF) (hCF : 0 ≤ CF)
    (hN : ∀ ℓ < n, 1 ≤ N ℓ) (hS : ∀ ℓ < n, 1 ≤ S ℓ)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) (D : ℕ) (hD : D < n) (x : Bits (n - (D + 1)))
    (u : Fin 2 → Bits D → ℂ) (hu : ∀ c, IsUnitVec (u c)) :
    ∑ y : Fin (N (n - (D + 1))) → ι (D + 1) ×
        (Fin (S (n - (D + 1))) → Bits (n - (D + 1)) × Bits (D + 1)),
      levelWeight (E (D + 1)) ψ y *
        opNorm (cmat (E (D + 1)) x u (S (n - (D + 1))) (fun i => ((y i).1, histOf (y i).2)) -
          Bmat (cond ψ x) u) ≤
      2 * Real.sqrt (CF + 1) * (vnormSq (cond ψ x) * (1 / Real.sqrt (N (n - (D + 1)))) +
        Real.sqrt (vnormSq (cond ψ x)) *
          Real.sqrt (1 / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1))))) := by
  have hl : n - (D + 1) < n := by omega
  have hN1 := hN _ hl
  have hS1 := hS _ hl
  set M := N (n - (D + 1)) with hM
  set s := S (n - (D + 1)) with hs
  set p := vnormSq (cond ψ x) with hp
  have hp0 : 0 ≤ p := vn_nonneg _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hN1
  have hsr : (0 : ℝ) < s := by exact_mod_cast hS1
  obtain ⟨hw0, hw1, -, -⟩ := level_weights (show D + 1 ≤ n by omega) (E (D + 1)) hψ M s
  let Z : (Fin M → ι (D + 1) × (Fin s → Bits (n - (D + 1)) × Bits (D + 1))) →
      Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    cmat (E (D + 1)) x u s (fun i => ((y i).1, histOf (y i).2)) - Bmat (cond ψ x) u
  have hq : ∀ c, vnormSq (qVec u c) = 1 := fun c => (qVec_norm (u c) c u rfl).trans (hu c)
  have hent : ∀ a b, ∑ y, levelWeight (E (D + 1)) ψ y * ‖Z y a b‖ ^ 2 ≤
      (CF + 1) / M * (p ^ 2 + p / s) := by
    intro a b
    have h1 := (cond_est CF n (D + 1) (by omega) (E (D + 1)) (hinv _ (by omega) (by omega))
      (hvar _ (by omega) (by omega)) ψ hψ x M s hN1 hS1 (ketbra (qVec u b) (qVec u a))).2
    rw [fr_kb, hq, hq, mul_one, mul_one] at h1
    refine le_trans (le_of_eq ?_) h1
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : (ketbra (qVec u b) (qVec u a) * ketbra (cond ψ x) (cond ψ x)).trace =
        Bmat (cond ψ x) u a b := by
      rw [tr_mul_kb, Bmat]
      have : (ketbra (qVec u b) (qVec u a)).mulVec (cond ψ x) =
          braket (qVec u a) (cond ψ x) • qVec u b := by
        funext z
        simp only [Matrix.mulVec, dotProduct, ketbra, Matrix.vecMulVec_apply, Pi.star_apply,
          Pi.smul_apply, smul_eq_mul, braket, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_; ring
      rw [this]
      simp only [braket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_; ring
    rw [h2]; rfl
  have hfr : ∑ y, levelWeight (E (D + 1)) ψ y * frobSq (Z y) ≤
      4 * ((CF + 1) / M * (p ^ 2 + p / s)) := by
    have h1 : ∀ y, levelWeight (E (D + 1)) ψ y * frobSq (Z y) =
        ∑ a, ∑ b, levelWeight (E (D + 1)) ψ y * ‖Z y a b‖ ^ 2 := by
      intro y; simp only [frobSq, Finset.mul_sum]
    simp only [h1, Fin.sum_univ_two, Finset.sum_add_distrib]
    have h00 := hent 0 0
    have h01 := hent 0 1
    have h10 := hent 1 0
    have h11 := hent 1 1
    linarith
  have hsq : (∑ y, levelWeight (E (D + 1)) ψ y * opNorm (Z y)) ^ 2 ≤
      4 * ((CF + 1) / M * (p ^ 2 + p / s)) := by
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun y => levelWeight (E (D + 1)) ψ y * opNorm (Z y))
      (f := fun y => levelWeight (E (D + 1)) ψ y)
      (g := fun y => levelWeight (E (D + 1)) ψ y * frobSq (Z y))
      (fun y _ => hw0 y) (fun y _ => mul_nonneg (hw0 y) (fr_nonneg _)) (fun y _ => by
        have h2 := op_le_frob (Z y)
        have h3 : opNorm (Z y) ^ 2 ≤ frobSq (Z y) := by
          rw [← Real.sq_sqrt (fr_nonneg (Z y))]
          exact pow_le_pow_left₀ (op_nonneg _) h2 2
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (levelWeight (E (D + 1)) ψ y))
        calc _ = levelWeight (E (D + 1)) ψ y ^ 2 * opNorm (Z y) ^ 2 := by ring
          _ ≤ _ := h4
          _ = _ := by ring)
    rw [hw1, one_mul] at h1
    exact h1.trans hfr
  set A := p * (1 / Real.sqrt M) with hA
  set B := Real.sqrt p * Real.sqrt (1 / ((M : ℝ) * s)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA2 : A ^ 2 = p ^ 2 / M := by
    rw [hA, mul_pow, div_pow, Real.sq_sqrt hMr.le]; ring
  have hB2 : B ^ 2 = p / (M * s) := by
    rw [hB, mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (by positivity)]; ring
  have hfin : 4 * ((CF + 1) / M * (p ^ 2 + p / s)) ≤ (2 * Real.sqrt (CF + 1) * (A + B)) ^ 2 := by
    have h1 : (2 * Real.sqrt (CF + 1) * (A + B)) ^ 2 = 4 * (CF + 1) * (A + B) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have h2 : 4 * ((CF + 1) / M * (p ^ 2 + p / s)) = 4 * (CF + 1) * (A ^ 2 + B ^ 2) := by
      rw [hA2, hB2]; field_simp
    rw [h1, h2]
    have h3 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA0 hB0]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  exact abs_le_of_sq_le_sq' (hsq.trans hfin) (by positivity) |>.2

lemma sqrt_sum_le {β : Type} [Fintype β] (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) (h1 : ∑ b, p b = 1) :
    ∑ b, Real.sqrt (p b) ≤ Real.sqrt (Fintype.card β) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun b => Real.sqrt (p b)) (f := fun _ : β => (1 : ℝ)) (g := p)
    (fun _ _ => zero_le_one) (fun b _ => hp b) (fun b _ => by rw [Real.sq_sqrt (hp b), one_mul])
  rw [h1, mul_one] at h
  apply Real.le_sqrt_of_sq_le
  simpa using h

lemma expect_level (CF : ℝ) (E : (j : ℕ) → Primitive j (ι j))
    (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (N S : ℕ → ℕ) (hchoose : IsTopEigRule choose)
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j)))
    (hvar : ∀ j, 1 ≤ j → j ≤ n → VarHyp (E j) CF) (hCF : 0 ≤ CF)
    (hN : ∀ ℓ < n, 1 ≤ N ℓ) (hS : ∀ ℓ < n, 1 ≤ S ℓ)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) (d : Fin n) :
    ∑ raw : (j : Fin n) → Fin (N (n - (j.1 + 1))) →
        ι (j.1 + 1) × (Fin (S (n - (j.1 + 1))) → Bits (n - (j.1 + 1)) × Bits (j.1 + 1)),
      (∏ j, levelWeight (E (j.1 + 1)) ψ (raw j)) *
        ∑ x, 2 * nerr E choose N S ψ (fun j i => ((raw j i).1, histOf (raw j i).2)) d.1 d.2 x ≤
      4 * Real.sqrt (CF + 1) * (1 / Real.sqrt (N (n - (d.1 + 1))) +
        Real.sqrt (2 ^ (n - (d.1 + 1)) /
          ((N (n - (d.1 + 1)) : ℝ) * S (n - (d.1 + 1))))) := by
  obtain ⟨D, hD⟩ := d
  have hlw := fun j : Fin n => level_weights (n := n) (j := j.1 + 1) (by omega) (E (j.1 + 1)) hψ
    (N (n - (j.1 + 1))) (S (n - (j.1 + 1)))
  refine pi_fiber (fun j => levelWeight (E (j.1 + 1)) ψ) (fun j y => (hlw j).1 y)
    (fun j => (hlw j).2.1) ⟨D, hD⟩ _ _ fun raw => ?_
  -- the child estimates do not depend on level `D`
  let rec0 : Rec n ι N := fun j i => ((raw j i).1, histOf (raw j i).2)
  have hchild : ∀ y (z : Bits (n - D)), recon E choose N S
      (fun j i => ((Function.update raw ⟨D, hD⟩ y j i).1,
        histOf (Function.update raw ⟨D, hD⟩ y j i).2)) D z = recon E choose N S rec0 D z := by
    intro y z
    refine recon_congr E choose N S _ _ D hD.le (fun j hj => ?_) z
    have hne : j ≠ ⟨D, hD⟩ := by intro h; rw [h] at hj; simp at hj
    funext i
    simp only [rec0, Function.update_of_ne hne]
  have hnode : ∀ x : Bits (n - (D + 1)), ∑ y, levelWeight (E (D + 1)) ψ y *
      nerr E choose N S ψ (fun j i => ((Function.update raw ⟨D, hD⟩ y j i).1,
        histOf (Function.update raw ⟨D, hD⟩ y j i).2)) D hD x ≤
      2 * Real.sqrt (CF + 1) * (vnormSq (cond ψ x) * (1 / Real.sqrt (N (n - (D + 1)))) +
        Real.sqrt (vnormSq (cond ψ x)) *
          Real.sqrt (1 / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1))))) := by
    intro x
    refine le_trans (le_of_eq ?_) (nerr_level CF E choose N S hchoose hinv hvar hCF hN hS ψ hψ D hD
      x (fun c => recon E choose N S rec0 D (childPrefix x c))
      (fun c => recon_unit E choose N S rec0 hchoose hinv D hD.le _))
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [nerr, Bhat, hchild, Function.update_self]
  have htot := cond_total (j := D + 1) (show D + 1 ≤ n by omega) hψ
  have hsq := sqrt_sum_le (fun x : Bits (n - (D + 1)) => vnormSq (cond ψ x))
    (fun x => vn_nonneg _) htot
  have hcard : (Fintype.card (Bits (n - (D + 1))) : ℝ) = 2 ^ (n - (D + 1)) := by simp
  rw [hcard] at hsq
  calc _ = 2 * ∑ x : Bits (n - (D + 1)), ∑ y, levelWeight (E (D + 1)) ψ y *
      nerr E choose N S ψ (fun j i => ((Function.update raw ⟨D, hD⟩ y j i).1,
        histOf (Function.update raw ⟨D, hD⟩ y j i).2)) D hD x := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ 2 * ∑ x : Bits (n - (D + 1)), 2 * Real.sqrt (CF + 1) *
        (vnormSq (cond ψ x) * (1 / Real.sqrt (N (n - (D + 1)))) +
        Real.sqrt (vnormSq (cond ψ x)) *
          Real.sqrt (1 / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1))))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hnode x) (by norm_num)
    _ = 4 * Real.sqrt (CF + 1) * (1 / Real.sqrt (N (n - (D + 1))) +
        (∑ x : Bits (n - (D + 1)), Real.sqrt (vnormSq (cond ψ x))) *
          Real.sqrt (1 / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1))))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, htot]
        ring
    _ ≤ _ := by
        have h1 : Real.sqrt (2 ^ (n - (D + 1)) / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1)))) =
            Real.sqrt (2 ^ (n - (D + 1))) *
              Real.sqrt (1 / ((N (n - (D + 1)) : ℝ) * S (n - (D + 1)))) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
        simp only [h1]
        gcongr

lemma expect_bound (CF : ℝ) (E : (j : ℕ) → Primitive j (ι j))
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j)))
    (hvar : ∀ j, 1 ≤ j → j ≤ n → VarHyp (E j) CF)
    (N S : ℕ → ℕ) (hN : ∀ ℓ < n, 1 ≤ N ℓ) (hS : ∀ ℓ < n, 1 ≤ S ℓ)
    (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (hchoose : IsTopEigRule choose)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) :
    initExpect E choose N S ψ (fun v => 1 - ‖braket ψ v‖ ^ 2) ≤
      4 * Real.sqrt (CF + 1) * ∑ ℓ ∈ Finset.range n,
        (1 / Real.sqrt (N ℓ) + Real.sqrt (2 ^ ℓ / ((N ℓ : ℝ) * S ℓ))) := by
  have hlw := fun j : Fin n => level_weights (n := n) (j := j.1 + 1) (by omega) (E (j.1 + 1)) hψ
    (N (n - (j.1 + 1))) (S (n - (j.1 + 1)))
  have hdet : ∀ rec : Rec n ι N, 1 - ‖braket ψ (initOutput E choose N S rec)‖ ^ 2 ≤
      ∑ d : Fin n, ∑ x, 2 * nerr E choose N S ψ rec d.1 d.2 x := by
    intro rec
    have h1 := loss_total E choose N S ψ rec hchoose hinv n le_rfl
    simp only [Fin.is_lt, if_true] at h1
    refine le_trans (le_of_eq ?_) h1
    have hc : ∀ x : Bits (n - n), cond ψ x = ψ := by
      intro x
      funext b
      simp only [ShadowBootstrap.cond]
      congr 1
      funext i
      simp [concatBits]
    haveI : IsEmpty (Fin (n - n)) := by rw [Nat.sub_self]; infer_instance
    rw [loss, Fintype.sum_unique]
    rw [hc, hψ]
    exact congrArg (fun w => 1 - ‖braket ψ (recon E choose N S rec n w)‖ ^ 2)
      (Subsingleton.elim (fun _ => 0 : Bits (n - n)) _)
  have hstep : initExpect E choose N S ψ (fun v => 1 - ‖braket ψ v‖ ^ 2) ≤
      ∑ d : Fin n, ∑ raw : (j : Fin n) → Fin (N (n - (j.1 + 1))) →
        ι (j.1 + 1) × (Fin (S (n - (j.1 + 1))) → Bits (n - (j.1 + 1)) × Bits (j.1 + 1)),
      (∏ j, levelWeight (E (j.1 + 1)) ψ (raw j)) *
        ∑ x, 2 * nerr E choose N S ψ (fun j i => ((raw j i).1, histOf (raw j i).2)) d.1 d.2 x := by
    rw [Finset.sum_comm, initExpect]
    refine Finset.sum_le_sum fun raw _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hdet _) (Finset.prod_nonneg fun j _ => (hlw j).1 _)
  refine hstep.trans ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hCF : 0 ≤ CF := by
    refine CF_nonneg (hvar 1 le_rfl hn) (ψ := Pi.single 0 1) ?_
    simp only [IsUnitVec, vnormSq]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  refine (Finset.sum_le_sum fun d _ =>
    expect_level CF E choose N S hchoose hinv hvar hCF hN hS ψ hψ d).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun d => 1 / Real.sqrt (N (n - (d + 1))) +
    Real.sqrt (2 ^ (n - (d + 1)) / ((N (n - (d + 1)) : ℝ) * S (n - (d + 1))))) n]
  rw [← Finset.sum_range_reflect (fun ℓ => 1 / Real.sqrt (N ℓ) +
    Real.sqrt (2 ^ ℓ / ((N ℓ : ℝ) * S ℓ))) n]
  refine Finset.sum_congr rfl fun d _ => ?_
  have : n - 1 - d = n - (d + 1) := by omega
  rw [this]

end expect

theorem solution (CF : ℝ) (n : ℕ) {ι : ℕ → Type} [∀ j, Fintype (ι j)]
    (E : (j : ℕ) → Primitive j (ι j))
    (hCl : ∀ j, 1 ≤ j → j ≤ n → IsCliffordPrimitive (E j))
    (hinv : ∀ j, 1 ≤ j → j ≤ n → IsUnit (measChannel (E j)))
    (hvar : ∀ j, 1 ≤ j → j ≤ n → ∀ ρ : Op j, WildeQIT.IsDensityOperator ρ →
      ∀ O : Op j, O.IsHermitian → snapVar (E j) ρ O ≤ CF * frobSq O)
    (N S : ℕ → ℕ) (hN : ∀ ℓ < n, 1 ≤ N ℓ) (hS : ∀ ℓ < n, 1 ≤ S ℓ)
    (choose : Matrix (Fin 2) (Fin 2) ℂ → Fin 2 → ℂ) (hchoose : IsTopEigRule choose)
    (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) :
    initExpect E choose N S ψ (fun v => 1 - ‖braket ψ v‖ ^ 2) ≤
      4 * Real.sqrt (CF + 1) * ∑ ℓ ∈ Finset.range n,
        (1 / Real.sqrt (N ℓ) + Real.sqrt (2 ^ ℓ / ((N ℓ : ℝ) * S ℓ))) :=
  expect_bound CF E hinv hvar N S hN hS choose hchoose ψ hψ
