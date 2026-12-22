import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_residual
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive
import Definitions.Def_ShadowBootstrap_tensorEnsemble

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
open scoped Kronecker

section tensor
variable {a b : ℕ}

/-- the tensor product of operators on the joint register -/
noncomputable def tp (X : Op a) (Y : Op b) : Op (a + b) :=
  (X ⊗ₖ Y).submatrix (splitBits a b) (splitBits a b)

lemma tp_apply (X : Op a) (Y : Op b) (p q : Bits (a + b)) : tp X Y p q =
    X (splitBits a b p).1 (splitBits a b q).1 * Y (splitBits a b p).2 (splitBits a b q).2 := rfl

lemma tp_mul (X X' : Op a) (Y Y' : Op b) : tp X Y * tp X' Y' = tp (X * X') (Y * Y') := by
  simp only [tp, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma tp_star (X : Op a) (Y : Op b) : star (tp X Y) = tp (star X) (star Y) := by
  ext p q; simp [tp_apply, Matrix.star_apply]

lemma sum_split {M : Type} [AddCommMonoid M] (f : Bits (a + b) → M) :
    ∑ p, f p = ∑ x : Bits a, ∑ y : Bits b, f ((splitBits a b).symm (x, y)) := by
  rw [← (splitBits a b).symm.sum_comp, Fintype.sum_prod_type]

lemma single_tp (p q : Bits (a + b)) : (Matrix.single p q (1 : ℂ) : Op (a + b)) =
    tp (Matrix.single (splitBits a b p).1 (splitBits a b q).1 1)
      (Matrix.single (splitBits a b p).2 (splitBits a b q).2 1) := by
  ext r s
  rw [tp_apply]
  simp only [Matrix.single_apply]
  have h : ∀ u v : Bits (a + b), u = v ↔ (splitBits a b u).1 = (splitBits a b v).1 ∧
      (splitBits a b u).2 = (splitBits a b v).2 := by
    intro u v
    rw [← Prod.ext_iff, (splitBits a b).injective.eq_iff]
  simp only [h p r, h q s]
  by_cases h1 : (splitBits a b p).1 = (splitBits a b r).1 <;>
  by_cases h2 : (splitBits a b p).2 = (splitBits a b r).2 <;>
  by_cases h3 : (splitBits a b q).1 = (splitBits a b s).1 <;>
  by_cases h4 : (splitBits a b q).2 = (splitBits a b s).2 <;> simp [h1, h2, h3, h4]

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (EA : Primitive a ιA) (EB : Primitive b ιB)

lemma te_mat (i : ιA) (j : ιB) :
    (tensorEnsemble EA EB).mat (i, j) = tp (EA.mat i) (EB.mat j) := rfl

lemma te_rot (i : ιA) (j : ιB) (z : Bits (a + b)) :
    rotProj (tensorEnsemble EA EB) (i, j) z =
      tp (rotProj EA i (splitBits a b z).1) (rotProj EB j (splitBits a b z).2) := by
  rw [rotProj, te_mat, tp_star, proj, single_tp, tp_mul, tp_mul]; rfl

lemma te_diag (i : ιA) (j : ιB) (X : Op a) (Y : Op b) (z : Bits (a + b)) :
    diagEntry (tensorEnsemble EA EB) (i, j) (tp X Y) z =
      diagEntry EA i X (splitBits a b z).1 * diagEntry EB j Y (splitBits a b z).2 := by
  rw [diagEntry, te_mat, tp_star, tp_mul, tp_mul, tp_apply]; rfl

lemma te_mc (X : Op a) (Y : Op b) :
    measChannel (tensorEnsemble EA EB) (tp X Y) = tp (measChannel EA X) (measChannel EB Y) := by
  ext p q
  rw [tp_apply, mc_apply, mc_apply, mc_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul_sum, sum_split]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [te_diag, te_rot, tp_apply, Equiv.apply_symm_apply]
  have : (tensorEnsemble EA EB).w.prob (i, j) = EA.w.prob i * EB.w.prob j := rfl
  rw [this]; push_cast; ring

variable {EA EB}

lemma te_unit (hA : IsUnit (measChannel EA)) (hB : IsUnit (measChannel EB)) :
    IsUnit (measChannel (tensorEnsemble EA EB)) := by
  rw [LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top]
  intro X
  have h1 : ∀ p q, ∃ Z, measChannel (tensorEnsemble EA EB) Z = Matrix.single p q (1 : ℂ) := by
    intro p q
    refine ⟨tp (measChannelInv EA (Matrix.single (splitBits a b p).1 (splitBits a b q).1 1))
      (measChannelInv EB (Matrix.single (splitBits a b p).2 (splitBits a b q).2 1)), ?_⟩
    rw [te_mc, mc_inv EA hA, mc_inv EB hB, ← single_tp]
  choose Z hZ using h1
  refine ⟨∑ p, ∑ q, X p q • Z p q, ?_⟩
  simp only [map_sum, map_smul, hZ]
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp [Matrix.smul_single]

lemma te_shadow (hA : IsUnit (measChannel EA)) (hB : IsUnit (measChannel EB)) (i : ιA) (j : ιB)
    (z : Bits (a + b)) : shadow (tensorEnsemble EA EB) ((i, j), z) =
      tp (shadow EA (i, (splitBits a b z).1)) (shadow EB (j, (splitBits a b z).2)) := by
  rw [shadow, te_rot]
  conv_lhs => rw [← mc_inv EA hA (rotProj EA i (splitBits a b z).1),
    ← mc_inv EB hB (rotProj EB j (splitBits a b z).2), ← te_mc, inv_mc _ (te_unit hA hB)]
  rfl

/-- blocks of a joint operator -/
def blk (O : Op (a + b)) (x x' : Bits a) : Op b :=
  fun y y' => O ((splitBits a b).symm (x, y)) ((splitBits a b).symm (x', y'))

/-- contraction of the second register against `σ` -/
noncomputable def contr (O : Op (a + b)) (σ : Op b) : Op a := fun x x' => (blk O x x' * σ).trace

lemma tr_contr (O : Op (a + b)) (τ : Op a) (σ : Op b) :
    (O * tp τ σ).trace = (contr O σ * τ).trace := by
  have h1 : (O * tp τ σ).trace = ∑ x, ∑ y, ∑ x', ∑ y',
      O ((splitBits a b).symm (x, y)) ((splitBits a b).symm (x', y')) * (τ x' x * σ y' y) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [sum_split]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sum_split]
    simp only [tp_apply, Equiv.apply_symm_apply]
  have h2 : (contr O σ * τ).trace = ∑ x, ∑ x', ∑ y, ∑ y',
      O ((splitBits a b).symm (x, y)) ((splitBits a b).symm (x', y')) * (τ x' x * σ y' y) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, contr, blk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  rw [h1, h2]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma fr_blk (O : Op (a + b)) : ∑ x, ∑ x', frobSq (blk O x x') = frobSq O := by
  have h1 : frobSq O = ∑ x, ∑ y, ∑ x', ∑ y',
      ‖O ((splitBits a b).symm (x, y)) ((splitBits a b).symm (x', y'))‖ ^ 2 := by
    rw [frobSq, sum_split]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sum_split]
  rw [h1]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

lemma quad_diag {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℂ) (ρ : Matrix β β ℂ) (x : α) :
    (A * ρ * A.conjTranspose) x x = ∑ q, ∑ p, A x p * ρ p q * star (A x q) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]

/-- the compression of the second register onto the outcome `y` of basis `j` -/
noncomputable def Kc (EB : Primitive b ιB) (j : ιB) (y : Bits b) :
    Matrix (Bits a) (Bits (a + b)) ℂ :=
  fun x p => if (splitBits a b p).1 = x then EB.mat j y (splitBits a b p).2 else 0

noncomputable def Rc (EB : Primitive b ιB) (ρ : Op (a + b)) (j : ιB) (y : Bits b) : Op a :=
  Kc (a := a) EB j y * ρ * (Kc (a := a) EB j y).conjTranspose

lemma Rc_psd {ρ : Op (a + b)} (hρ : ρ.PosSemidef) (j : ιB) (y : Bits b) :
    (Rc EB ρ j y).PosSemidef := hρ.mul_mul_conjTranspose_same _

lemma Rc_diag (ρ : Op (a + b)) (i : ιA) (j : ιB) (z : Bits (a + b)) :
    diagEntry (tensorEnsemble EA EB) (i, j) ρ z =
      diagEntry EA i (Rc EB ρ j (splitBits a b z).2) (splitBits a b z).1 := by
  have h1 : EA.mat i * Rc EB ρ j (splitBits a b z).2 * star (EA.mat i) =
      (EA.mat i * Kc (a := a) EB j (splitBits a b z).2) * ρ *
        (EA.mat i * Kc (a := a) EB j (splitBits a b z).2).conjTranspose := by
    rw [Matrix.conjTranspose_mul, Rc, Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ p, (EA.mat i * Kc (a := a) EB j (splitBits a b z).2) (splitBits a b z).1 p =
      (tensorEnsemble EA EB).mat (i, j) z p := by
    intro p
    rw [te_mat, tp_apply, Matrix.mul_apply]
    simp [Kc]
  rw [diagEntry, diagEntry, h1, Matrix.star_eq_conjTranspose, quad_diag, quad_diag]
  simp only [h2]

/-- partial trace over the first register -/
noncomputable def ptr (ρ : Op (a + b)) : Op b := ∑ x : Bits a, blk ρ x x

lemma ptr_psd {ρ : Op (a + b)} (hρ : ρ.PosSemidef) : (ptr ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => hρ.submatrix (fun y => (splitBits a b).symm (x, y))

lemma ptr_trace (ρ : Op (a + b)) : (ptr ρ).trace = ρ.trace := by
  rw [ptr, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_split]; rfl

lemma Rc_trace (ρ : Op (a + b)) (j : ιB) (y : Bits b) :
    (Rc EB ρ j y).trace = diagEntry EB j (ptr ρ) y := by
  have h1 : diagEntry EB j (ptr ρ) y = ∑ x : Bits a, diagEntry EB j (blk ρ x x) y := by
    simp only [diagEntry, ptr, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Rc, quad_diag, diagEntry, Matrix.star_eq_conjTranspose, quad_diag, sum_split,
    Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum_split, Finset.sum_eq_single x]
    · simp [Kc, blk]
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [Kc, hx']
    · simp
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
    simp [Kc, hx']
  · simp

lemma swap4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have := Finset.sum_comm (s := (Finset.univ : Finset (α × β))) (t := (Finset.univ : Finset (γ × δ)))
    (f := fun p q => f p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma te_second (hA : IsUnit (measChannel EA)) (hB : IsUnit (measChannel EB)) {CA CB : ℝ}
    (hvA : VarHyp EA CA) (hvB : VarHyp EB CB) (hCA : 0 ≤ CA) {ρ : Op (a + b)}
    (hρ : WildeQIT.IsDensityOperator ρ) (O : Op (a + b)) :
    ∑ ω, snapProb (tensorEnsemble EA EB) ρ ω *
        ‖(O * shadow (tensorEnsemble EA EB) ω).trace‖ ^ 2 ≤ (CA + 1) * (CB + 1) * frobSq O := by
  have h1 : ∑ ω, snapProb (tensorEnsemble EA EB) ρ ω *
        ‖(O * shadow (tensorEnsemble EA EB) ω).trace‖ ^ 2 =
      ∑ j, ∑ y, EB.w.prob j * ∑ i, ∑ x, EA.w.prob i * (diagEntry EA i (Rc EB ρ j y) x).re *
        ‖(contr O (shadow EB (j, y)) * shadow EA (i, x)).trace‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ i, ∑ z, snapProb (tensorEnsemble EA EB) ρ ((i, j), z) *
        ‖(O * shadow (tensorEnsemble EA EB) ((i, j), z)).trace‖ ^ 2 =
        ∑ y, ∑ x, EB.w.prob j * (EA.w.prob i * (diagEntry EA i (Rc EB ρ j y) x).re *
        ‖(contr O (shadow EB (j, y)) * shadow EA (i, x)).trace‖ ^ 2) := by
      intro i
      rw [sum_split, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [snapProb, te_shadow hA hB, tr_contr]
      simp only [Rc_diag, Equiv.apply_symm_apply]
      have : (tensorEnsemble EA EB).w.prob (i, j) = EA.w.prob i * EB.w.prob j := rfl
      rw [this]; ring
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.mul_sum]
  rw [h1]
  have hBp := ptr_psd hρ.1
  have hBt : (ptr ρ).trace.re = 1 := by rw [ptr_trace, hρ.2]; simp
  calc _ ≤ ∑ j, ∑ y, EB.w.prob j * ((CA + 1) * frobSq (contr O (shadow EB (j, y))) *
        (diagEntry EB j (ptr ρ) y).re) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ => ?_
        have := sm_psd hA hvA (Rc_psd (EB := EB) hρ.1 j y) (contr O (shadow EB (j, y)))
        rw [Rc_trace] at this
        exact mul_le_mul_of_nonneg_left this (EB.w.nonneg j)
    _ = (CA + 1) * ∑ x, ∑ x', ∑ j, ∑ y, EB.w.prob j * (diagEntry EB j (ptr ρ) y).re *
        ‖(blk O x x' * shadow EB (j, y)).trace‖ ^ 2 := by
        have h3 : ∀ j y, EB.w.prob j * ((CA + 1) * frobSq (contr O (shadow EB (j, y))) *
            (diagEntry EB j (ptr ρ) y).re) = ∑ x, ∑ x', (CA + 1) *
            (EB.w.prob j * (diagEntry EB j (ptr ρ) y).re *
              ‖(blk O x x' * shadow EB (j, y)).trace‖ ^ 2) := by
          intro j y
          simp only [← Finset.mul_sum]
          simp only [frobSq, contr]; ring
        simp only [h3]
        simp only [Finset.mul_sum]
        exact swap4 _
    _ ≤ (CA + 1) * ∑ x, ∑ x', (CB + 1) * frobSq (blk O x x') := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum fun x' _ => ?_) (by linarith)
        have := sm_psd hB hvB hBp (blk O x x')
        rwa [hBt, mul_one] at this
    _ = _ := by simp only [← Finset.mul_sum]; rw [fr_blk]; ring

lemma var_le_second {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) {ρ : Op n}
    (hρ : WildeQIT.IsDensityOperator ρ) (O : Op n) :
    snapVar E ρ O ≤ ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 := by
  have hs : ∑ ω, snapProb E ρ ω = 1 := by rw [weights_sum hρ.1, hρ.2]; simp
  have h0 : ∀ ω, 0 ≤ snapProb E ρ ω := fun ω =>
    mul_nonneg (E.w.nonneg _) (diag_psd E hρ.1 _ _).1
  have h1 : snapVar E ρ O = ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 - snapMean E ρ O ^ 2 := by
    have : ∀ ω, snapProb E ρ ω * (snapEstimate E O ω - snapMean E ρ O) ^ 2 =
        snapProb E ρ ω * snapEstimate E O ω ^ 2 - 2 * snapMean E ρ O *
          (snapProb E ρ ω * snapEstimate E O ω) + snapProb E ρ ω * snapMean E ρ O ^ 2 := by
      intro ω; ring
    simp only [snapVar, this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs]
    have : ∑ ω, snapProb E ρ ω * snapEstimate E O ω = snapMean E ρ O := rfl
    rw [this]; ring
  have h2 : ∑ ω, snapProb E ρ ω * snapEstimate E O ω ^ 2 ≤
      ∑ ω, snapProb E ρ ω * ‖(O * shadow E ω).trace‖ ^ 2 := by
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (h0 ω)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have := sq_nonneg (snapMean E ρ O)
  linarith

lemma CF_nonneg' {n : ℕ} {ι : Type} [Fintype ι] {E : Primitive n ι} {CF : ℝ}
    (hv : VarHyp E CF) : 0 ≤ CF := by
  refine CF_nonneg hv (ψ := Pi.single 0 1) ?_
  simp only [IsUnitVec, vnormSq]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp
end tensor

theorem solution {a b : ℕ} {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (EA : Primitive a ιA)
    (EB : Primitive b ιB) (hA : IsUnit (measChannel EA)) (hB : IsUnit (measChannel EB))
    (CA CB : ℝ)
    (hvarA : ∀ ρ : Op a, WildeQIT.IsDensityOperator ρ → ∀ O : Op a, O.IsHermitian →
      snapVar EA ρ O ≤ CA * frobSq O)
    (hvarB : ∀ ρ : Op b, WildeQIT.IsDensityOperator ρ → ∀ O : Op b, O.IsHermitian →
      snapVar EB ρ O ≤ CB * frobSq O) :
    IsUnit (measChannel (tensorEnsemble EA EB)) ∧
      ∀ ρ : Op (a + b), WildeQIT.IsDensityOperator ρ → ∀ O : Op (a + b), O.IsHermitian →
        snapVar (tensorEnsemble EA EB) ρ O ≤ (CA + 1) * (CB + 1) * frobSq O :=
  ⟨te_unit hA hB, fun ρ hρ O _ => (var_le_second _ hρ O).trans
    (te_second hA hB hvarA hvarB (CF_nonneg' hvarA) hρ O)⟩
