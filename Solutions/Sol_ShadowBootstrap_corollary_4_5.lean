import Mathlib
import Definitions.Def_ShadowBootstrap_braket
import Definitions.Def_ShadowBootstrap_residual
import Definitions.Def_ShadowBootstrap_stagesExpect
import Definitions.Def_ShallowShadows_ShadowNorm_IsCliffordPrimitive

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

lemma fr_proj {α : Type} [Fintype α] (ψ σ : α → ℂ) (hψ : IsUnitVec ψ) (hσ : IsUnitVec σ) :
    frobSq (ketbra ψ ψ - ketbra σ σ) = 2 * (1 - ‖braket ψ σ‖ ^ 2) := by
  have h1 : ∀ a b, ‖(ketbra ψ ψ - ketbra σ σ) a b‖ ^ 2 =
      ‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 + ‖σ a‖ ^ 2 * ‖σ b‖ ^ 2 -
        2 * ((star (σ a) * ψ a) * (star (ψ b) * σ b)).re := by
    intro a b
    simp only [Matrix.sub_apply, ketbra, Matrix.vecMulVec_apply, Pi.star_apply, Complex.sq_norm,
      Complex.normSq_apply]
    simp
    ring
  have h2 : ∑ a, ∑ b, ((star (σ a) * ψ a) * (star (ψ b) * σ b)).re = ‖braket ψ σ‖ ^ 2 := by
    simp only [← Complex.re_sum]
    rw [← Finset.sum_mul_sum]
    have e1 : ∑ a, star (σ a) * ψ a = star (braket ψ σ) := (bk_conj ψ σ).symm
    have e2 : ∑ b, star (ψ b) * σ b = braket ψ σ := rfl
    rw [e1, e2, Complex.star_def, Complex.conj_mul']
    norm_cast
  have h3 : ∑ a, ∑ b, ‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 = 1 := by
    rw [← Finset.sum_mul_sum]
    have : ∑ a, ‖ψ a‖ ^ 2 = 1 := hψ
    rw [this, one_mul]
  have h4 : ∑ a, ∑ b, ‖σ a‖ ^ 2 * ‖σ b‖ ^ 2 = 1 := by
    rw [← Finset.sum_mul_sum]
    have : ∑ a, ‖σ a‖ ^ 2 = 1 := hσ
    rw [this, one_mul]
  simp only [frobSq, h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  rw [h2]
  simp only [Finset.mul_sum] at *
  rw [h3, h4]; ring

lemma swap_vn {β α : Type} [Fintype β] [Fintype α] (w : β → ℝ) (h : β → α → ℂ) :
    ∑ x, w x * vnormSq (h x) = ∑ a, ∑ x, w x * ‖h x a‖ ^ 2 := by
  simp only [vnormSq, Finset.mul_sum]
  exact Finset.sum_comm

lemma stage_bound (CF : ℝ) (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hCl : IsCliffordPrimitive E) (hinv : IsUnit (measChannel E)) (hvar : VarHyp E CF)
    (ψ σ₀ σprev : Bits n → ℂ) (hψ : IsUnitVec ψ) (hσ₀ : IsUnitVec σ₀) (hσ : IsUnitVec σprev)
    (N S : ℕ) (hN : 1 ≤ N) (hS : 1 ≤ S) :
    ∑ data : Fin N → ι × (Fin S → Bits n), stageWeight E ψ data *
        vnormSq (stageError ψ σ₀ σprev
          (stageCorrection E σprev S fun i => ((data i).1, histOf (data i).2)))
      ≤ 2 * (CF + 1) / N * (1 - ‖braket ψ σprev‖ ^ 2 + 2 ^ n / (2 * S)) := by
  have hρ : WildeQIT.IsDensityOperator (ketbra ψ ψ) :=
    ⟨kb_psd ψ, by rw [kb_trace, bk_self, hψ]; simp⟩
  set X := ketbra ψ ψ - ketbra σprev σprev with hX
  let p : ι × (Fin S → Bits n) → ℝ := fun x => E.w.prob x.1 * shotsWeight E (ketbra ψ ψ) x.1 x.2
  have hp : ∑ x, p x = 1 := by
    rw [Fintype.sum_prod_type]; exact shots_sum hρ S
  let g : ι × (Fin S → Bits n) → Op n := fun x => residual E (ketbra σprev σprev) x.1 (empFreq x.2)
  have hg : ∑ x, (p x : ℂ) • g x = X := by
    rw [Fintype.sum_prod_type]; exact res_mean_tot hinv hρ _ hS
  have he : ∀ (data : Fin N → ι × (Fin S → Bits n)) a, stageError ψ σ₀ σprev
          (stageCorrection E σprev S fun i => ((data i).1, histOf (data i).2)) a =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ i, (g (data i)).mulVec σ₀ a - X.mulVec σ₀ a := by
    intro data a
    have : stageCorrection E σprev S (fun i => ((data i).1, histOf (data i).2)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ i, g (data i) := rfl
    rw [stageError, this, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hX]
  have hm : ∀ a, ∑ x, (p x : ℂ) * (g x).mulVec σ₀ a = X.mulVec σ₀ a := by
    intro a
    rw [← hg, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_mulVec]; rfl
  have hw : ∀ data : Fin N → ι × (Fin S → Bits n), stageWeight E ψ data = ∏ i, p (data i) :=
    fun _ => rfl
  have hmain : ∑ data : Fin N → ι × (Fin S → Bits n), stageWeight E ψ data *
        vnormSq (stageError ψ σ₀ σprev
          (stageCorrection E σprev S fun i => ((data i).1, histOf (data i).2))) =
      1 / N * ∑ x, p x * vnormSq ((g x - X).mulVec σ₀) := by
    rw [swap_vn, swap_vn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [he, hw]
    rw [iid_var p hp (fun x => (g x).mulVec σ₀ a) _ _ (hm a) N hN,
      ← var_eq p hp (fun x => (g x).mulVec σ₀ a) _ (hm a), sub_self, norm_zero]
    simp only [Matrix.sub_mulVec, Pi.sub_apply]
    ring
  rw [hmain]
  have hk := res_key hCl hinv hvar hρ (ketbra σprev σprev) hS σ₀
  rw [← hX, hσ₀, mul_one, hX, fr_proj ψ σprev hψ hσ] at hk
  have hk' : ∑ x, p x * vnormSq ((g x - X).mulVec σ₀) ≤
      (CF + 1) * (2 * (1 - ‖braket ψ σprev‖ ^ 2) + 2 ^ n / S) := by
    rw [Fintype.sum_prod_type]; exact hk
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc _ ≤ 1 / (N : ℝ) * ((CF + 1) * (2 * (1 - ‖braket ψ σprev‖ ^ 2) + 2 ^ n / S)) :=
        mul_le_mul_of_nonneg_left hk' (by positivity)
    _ = _ := by field_simp


open ClassicalShadow.Linear ShallowShadows.ShadowNorm
open scoped ComplexOrder
open ShadowBootstrap

lemma dist_line {α : Type} [Fintype α] (u x : α → ℂ) (hu : IsUnitVec u) (l : ℂ) :
    vnormSq x - ‖braket u x‖ ^ 2 ≤ vnormSq (x - l • u) := by
  have h1 : ∀ a, ‖(x - l • u) a‖ ^ 2 = ‖x a‖ ^ 2 - 2 * (star l * (star (u a) * x a)).re +
      ‖l‖ ^ 2 * ‖u a‖ ^ 2 := by
    intro a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : vnormSq (x - l • u) = vnormSq x - 2 * (star l * braket u x).re + ‖l‖ ^ 2 := by
    have hu' : ∑ a, ‖u a‖ ^ 2 = 1 := hu
    simp only [vnormSq, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hu', mul_one]
    rfl
  have h3 : ‖l - braket u x‖ ^ 2 = ‖l‖ ^ 2 - 2 * (star l * braket u x).re + ‖braket u x‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h4 := sq_nonneg ‖l - braket u x‖
  rw [h2]; linarith

lemma tilde_eq {n : ℕ} (ψ σ₀ σprev : Bits n → ℂ) (D : Op n) :
    stageTilde σ₀ σprev D = braket ψ σ₀ • ψ + stageError ψ σ₀ σprev D := by
  have h1 : (ketbra ψ ψ).mulVec σ₀ = braket ψ σ₀ • ψ := by
    funext a
    simp only [Matrix.mulVec, dotProduct, ketbra, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, braket, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_; ring
  rw [← h1, stageTilde, stageError, ← Matrix.add_mulVec]
  congr 1; abel

lemma upd_unit {n : ℕ} (σ₀ σprev : Bits n → ℂ) (hσ : IsUnitVec σprev) (D : Op n) :
    IsUnitVec (stageUpdate σ₀ σprev D) := by
  unfold stageUpdate
  split_ifs with h
  · rw [IsUnitVec, vn_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · exact hσ

lemma upd_infid {n : ℕ} (ψ σ₀ σprev : Bits n → ℂ) (hψ : IsUnitVec ψ)
    (hσ : IsUnitVec σprev) (h0 : 1 / 2 ≤ ‖braket ψ σ₀‖ ^ 2) (D : Op n) :
    1 - ‖braket ψ (stageUpdate σ₀ σprev D)‖ ^ 2 ≤ 2 * vnormSq (stageError ψ σ₀ σprev D) := by
  set e := stageError ψ σ₀ σprev D with he
  have hun := upd_unit σ₀ σprev hσ D
  have ht := tilde_eq ψ σ₀ σprev D
  rw [← he] at ht
  have hcs := bk_cs ψ (stageUpdate σ₀ σprev D)
  rw [hψ, hun] at hcs
  have hneg : ∀ w : Bits n → ℂ, vnormSq (-w) = vnormSq w := by intro w; simp [vnormSq]
  by_cases hpos : 0 < vnormSq (stageTilde σ₀ σprev D)
  · set t := stageTilde σ₀ σprev D with htd
    set u := stageUpdate σ₀ σprev D with hu
    have hu2 : u = (((Real.sqrt (vnormSq t))⁻¹ : ℝ) : ℂ) • t := by
      rw [hu, stageUpdate, if_pos hpos]
    have hsq : (Real.sqrt (vnormSq t) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have htu : t = (Real.sqrt (vnormSq t) : ℂ) • u := by
      rw [hu2, smul_smul]; push_cast; rw [mul_inv_cancel₀ hsq, one_smul]
    have h1 := dist_line u (braket ψ σ₀ • ψ) hun (Real.sqrt (vnormSq t) : ℂ)
    rw [← htu, ht] at h1
    have h2 : braket ψ σ₀ • ψ - (braket ψ σ₀ • ψ + e) = -e := by abel
    rw [h2, hneg, vn_smul, hψ] at h1
    have h3 : ‖braket u (braket ψ σ₀ • ψ)‖ ^ 2 = ‖braket ψ σ₀‖ ^ 2 * ‖braket ψ u‖ ^ 2 := by
      have : braket u (braket ψ σ₀ • ψ) = braket ψ σ₀ * braket u ψ := by
        simp only [braket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_; ring
      rw [this, norm_mul, mul_pow, ← bk_conj ψ u, norm_star]
    rw [h3] at h1
    nlinarith
  · have h1 : vnormSq (stageTilde σ₀ σprev D) = 0 := le_antisymm (not_lt.mp hpos) (vn_nonneg _)
    have h2 : stageTilde σ₀ σprev D = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp h1 a (Finset.mem_univ a)
      simpa using this
    rw [h2] at ht
    have h3 : e = -(braket ψ σ₀ • ψ) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact ht.symm
    rw [h3, hneg, vn_smul, hψ]
    have := sq_nonneg ‖braket ψ (stageUpdate σ₀ σprev D)‖
    linarith

lemma stage_weights {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) {ψ : Bits n → ℂ}
    (hψ : IsUnitVec ψ) (N S : ℕ) :
    (∀ data : Fin N → ι × (Fin S → Bits n), 0 ≤ stageWeight E ψ data) ∧
    ∑ data : Fin N → ι × (Fin S → Bits n), stageWeight E ψ data = 1 := by
  have hρ : WildeQIT.IsDensityOperator (ketbra ψ ψ) :=
    ⟨kb_psd ψ, by rw [kb_trace, bk_self, hψ]; simp⟩
  refine ⟨fun data => Finset.prod_nonneg fun i _ => shots_nonneg hρ _ _, ?_⟩
  exact iid_one (fun x : ι × (Fin S → Bits n) =>
    E.w.prob x.1 * shotsWeight E (ketbra ψ ψ) x.1 x.2)
    (by rw [Fintype.sum_prod_type]; exact shots_sum hρ S) N

lemma stages_bound (CF : ℝ) (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hCl : IsCliffordPrimitive E) (hinv : IsUnit (measChannel E)) (hvar : VarHyp E CF)
    (ψ σ₀ : Bits n → ℂ) (hψ : IsUnitVec ψ) (hσ₀ : IsUnitVec σ₀)
    (h0 : 1 / 2 ≤ ‖braket ψ σ₀‖ ^ 2) (N : ℕ) (hN : 16 * (CF + 2) ≤ N) (m : ℕ) :
    ∀ (s : ℕ) (σ : Bits n → ℂ), IsUnitVec σ →
      stagesExpect E ψ σ₀ ((List.range m).map fun t => (N, 2 ^ n * 2 ^ (s + t))) σ
        (fun σ => 1 - ‖braket ψ σ‖ ^ 2) ≤
      (1 / 4) ^ m * (1 - ‖braket ψ σ‖ ^ 2 - (1 / 2) ^ (s + 1)) + (1 / 2) ^ (s + m + 1) := by
  have hCF := CF_nonneg hvar hψ
  have hNr : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast hNr
  induction m with
  | zero => intro s σ hσ; simp [stagesExpect]
  | succ m ih =>
    intro s σ hσ
    have hl : ((List.range (m + 1)).map fun t => (N, 2 ^ n * 2 ^ (s + t))) =
        (N, 2 ^ n * 2 ^ s) :: ((List.range m).map fun t => (N, 2 ^ n * 2 ^ (s + 1 + t))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp]
      congr 3; omega
    rw [hl]
    simp only [stagesExpect]
    obtain ⟨hw0, hw1⟩ := stage_weights E hψ N (2 ^ n * 2 ^ s)
    have hsb := stage_bound CF n E hCl hinv hvar ψ σ₀ σ hψ hσ₀ hσ N (2 ^ n * 2 ^ s) hN1
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
    set I := 1 - ‖braket ψ σ‖ ^ 2 with hI
    have hI0 : 0 ≤ I := by
      have := bk_cs ψ σ; rw [hψ, hσ] at this; linarith
    have hhalf : (2 : ℝ) ^ n / (2 * ((2 ^ n * 2 ^ s : ℕ) : ℝ)) = (1 / 2) ^ (s + 1) := by
      push_cast
      rw [one_div, inv_pow, pow_succ]; field_simp
    rw [hhalf] at hsb
    set P : ℝ := (1 / 2) ^ (s + 1) with hP
    have hP0 : 0 < P := by positivity
    have hE : ∑ data : Fin N → ι × (Fin (2 ^ n * 2 ^ s) → Bits n), stageWeight E ψ data *
        (1 - ‖braket ψ (stageUpdate σ₀ σ (stageCorrection E σ (2 ^ n * 2 ^ s)
          fun i => ((data i).1, histOf (data i).2)))‖ ^ 2) ≤ (I + P) / 4 := by
      calc _ ≤ ∑ data : Fin N → ι × (Fin (2 ^ n * 2 ^ s) → Bits n), 2 * (stageWeight E ψ data *
            vnormSq (stageError ψ σ₀ σ (stageCorrection E σ (2 ^ n * 2 ^ s)
              fun i => ((data i).1, histOf (data i).2)))) := by
            refine Finset.sum_le_sum fun data _ => ?_
            have := mul_le_mul_of_nonneg_left (upd_infid ψ σ₀ σ hψ hσ h0
              (stageCorrection E σ (2 ^ n * 2 ^ s) fun i => ((data i).1, histOf (data i).2)))
              (hw0 data)
            linarith
        _ ≤ 2 * (2 * (CF + 1) / N * (I + P)) := by
            rw [← Finset.mul_sum]; linarith
        _ ≤ _ := by
            have h1 : 2 * (CF + 1) / N ≤ 1 / 8 := by
              rw [div_le_iff₀ hNr]; linarith
            have h2 : 0 ≤ I + P := by linarith
            nlinarith
    calc _ ≤ ∑ data : Fin N → ι × (Fin (2 ^ n * 2 ^ s) → Bits n), stageWeight E ψ data *
          ((1 / 4) ^ m * (1 - ‖braket ψ (stageUpdate σ₀ σ (stageCorrection E σ (2 ^ n * 2 ^ s)
            fun i => ((data i).1, histOf (data i).2)))‖ ^ 2 - (1 / 2) ^ (s + 1 + 1)) +
            (1 / 2) ^ (s + 1 + m + 1)) :=
          Finset.sum_le_sum fun data _ => mul_le_mul_of_nonneg_left
            (ih (s + 1) _ (upd_unit σ₀ σ hσ _)) (hw0 data)
      _ = (1 / 4) ^ m * (∑ data : Fin N → ι × (Fin (2 ^ n * 2 ^ s) → Bits n), stageWeight E ψ data *
          (1 - ‖braket ψ (stageUpdate σ₀ σ (stageCorrection E σ (2 ^ n * 2 ^ s)
            fun i => ((data i).1, histOf (data i).2)))‖ ^ 2) - (1 / 2) ^ (s + 1 + 1)) +
            (1 / 2) ^ (s + 1 + m + 1) := by
          have e : ∀ (w x a b c : ℝ), w * (a * (x - b) + c) = a * (w * x) + w * (c - a * b) := by
            intros; ring
          simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
          ring
      _ ≤ (1 / 4) ^ m * ((I + P) / 4 - (1 / 2) ^ (s + 1 + 1)) + (1 / 2) ^ (s + 1 + m + 1) := by
          have : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
          have := mul_le_mul_of_nonneg_left (sub_le_sub_right hE ((1 / 2) ^ (s + 1 + 1))) this
          linarith
      _ = _ := by
          have h1 : s + 1 + m + 1 = s + (m + 1) + 1 := by omega
          rw [h1, pow_succ (1 / 2 : ℝ) (s + 1), ← hP, pow_succ (1 / 4 : ℝ) m]; ring

theorem solution :
    ∀ CF : ℝ, ∃ K : ℝ, ∀ (n : ℕ) {ι : Type} [Fintype ι] (E : Primitive n ι),
      IsCliffordPrimitive E → IsUnit (measChannel E) →
      (∀ ρ : Op n, WildeQIT.IsDensityOperator ρ → ∀ O : Op n, O.IsHermitian →
        snapVar E ρ O ≤ CF * frobSq O) →
      ∀ ψ σ₀ : Bits n → ℂ, IsUnitVec ψ → IsUnitVec σ₀ → 1 / 2 ≤ ‖braket ψ σ₀‖ ^ 2 →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        stagesExpect E ψ σ₀
            ((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun t => (⌈16 * (CF + 2)⌉₊, 2 ^ n * 2 ^ t))
            σ₀ (fun σ => 1 - ‖braket ψ σ‖ ^ 2) ≤ ε ∧
        ((((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun _ => ⌈16 * (CF + 2)⌉₊).sum : ℕ) : ℝ) ≤ K * Real.log (1 / ε) ∧
        ((((List.range (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat).map
              fun t => ⌈16 * (CF + 2)⌉₊ * (2 ^ n * 2 ^ t)).sum : ℕ) : ℝ) ≤ K * 2 ^ n / ε := by
  intro CF
  set N := ⌈16 * (CF + 2)⌉₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨N / Real.log 2, ?_⟩
  intro n ι _ E hCl hinv hvar ψ σ₀ hψ hσ₀ h0 ε hε hε1
  set J := (⌈Real.logb 2 (1 / (2 * ε))⌉).toNat with hJ
  have hJge : Real.logb 2 (1 / (2 * ε)) ≤ J := by
    refine (Int.le_ceil _).trans ?_
    exact_mod_cast Int.self_le_toNat _
  have hpowge : 1 / (2 * ε) ≤ 2 ^ J := by
    have h1 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < 1 / (2 * ε))).mp hJge
    rwa [Real.rpow_natCast] at h1
  have hJle : J = 0 ∨ (J : ℝ) ≤ Real.logb 2 (1 / ε) := by
    by_cases hz : J = 0
    · left; exact hz
    right
    have hpos : 0 < ⌈Real.logb 2 (1 / (2 * ε))⌉ := by
      by_contra hcon
      exact hz (Int.toNat_eq_zero.mpr (not_lt.mp hcon))
    have h1 : (J : ℝ) = (⌈Real.logb 2 (1 / (2 * ε))⌉ : ℝ) := by
      have : (J : ℤ) = ⌈Real.logb 2 (1 / (2 * ε))⌉ := Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    have h2 := (Int.ceil_lt_add_one (Real.logb 2 (1 / (2 * ε)))).le
    have h3 : Real.logb 2 (1 / (2 * ε)) = Real.logb 2 (1 / ε) - 1 := by
      have : 1 / (2 * ε) = (1 / ε) / 2 := by field_simp
      rw [this, Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    rw [h1]; linarith
  have hinvε : 1 < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hlogpos : 0 < Real.log (1 / ε) := Real.log_pos hinvε
  refine ⟨?_, ?_, ?_⟩
  · have h1 := stages_bound CF n E hCl hinv hvar ψ σ₀ hψ hσ₀ h0 N (Nat.le_ceil _) J 0 σ₀ hσ₀
    simp only [zero_add, pow_one] at h1
    refine h1.trans ?_
    have h2 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
    have h3 : (1 / 2 : ℝ) ^ (J + 1) ≤ ε := by
      rw [one_div, inv_pow, pow_succ]
      rw [div_le_iff₀ (by positivity)] at hpowge
      rw [inv_le_comm₀ (by positivity) hε, ← one_div, div_le_iff₀ hε]
      linarith
    nlinarith
  · rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    push_cast
    rcases hJle with h | h
    · rw [h]; push_cast; rw [zero_mul]; positivity
    · rw [Real.logb] at h
      calc (J : ℝ) * N ≤ (Real.log (1 / ε) / Real.log 2) * N :=
            mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
        _ = _ := by ring
  · have h1 : ((List.range J).map fun t => N * (2 ^ n * 2 ^ t)).sum = N * 2 ^ n * (2 ^ J - 1) := by
      clear_value J
      clear hJge hpowge hJle hJ
      induction J with
      | zero => simp
      | succ J ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le this
        rw [pow_succ, hq]
        have h1 : 1 + q - 1 = q := by omega
        have h2 : (1 + q) * 2 - 1 = 2 * q + 1 := by omega
        rw [h1, h2]; ring
    rw [h1]
    have hsub : (((2 ^ J - 1 : ℕ)) : ℝ) ≤ 1 / ε := by
      rcases hJle with h | h
      · rw [h]; simp; positivity
      · have h2 := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
          (by positivity : 0 < 1 / ε)).mp h
        rw [Real.rpow_natCast] at h2
        refine le_trans ?_ h2
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
    push_cast [Nat.cast_mul] at hsub ⊢
    have hNle : (N : ℝ) ≤ N / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith
    calc (N : ℝ) * 2 ^ n * _ ≤ (N : ℝ) * 2 ^ n * (1 / ε) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ (N / Real.log 2) * 2 ^ n * (1 / ε) := by gcongr
      _ = _ := by ring
