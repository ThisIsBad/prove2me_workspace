import Mathlib
import Definitions.Def_QROMSuccinctQMA_CMAnalysis

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix
open QROMSuccinctQMA

section gen
variable {G : Type} [Fintype G] [DecidableEq G]

lemma opNorm_mul_le' (A B : Matrix G G ℂ) : opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_neg' (A : Matrix G G ℂ) : opNorm (-A) = opNorm A := by
  unfold opNorm; rw [map_neg, norm_neg]

lemma opNorm_nonneg' (A : Matrix G G ℂ) : 0 ≤ opNorm A := norm_nonneg _

lemma opNorm_proj_le_one (P : Matrix G G ℂ) (h1 : P * P = P) (h2 : Pᴴ = P) : opNorm P ≤ 1 := by
  unfold opNorm
  set p := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) P with hpdef
  have hs : star p = p := by
    rw [hpdef, ← map_star]; congr 1
  have hp : p * p = p := by rw [hpdef, ← map_mul, h1]
  have := CStarRing.norm_star_mul_self (x := p)
  rw [hs, hp] at this
  nlinarith [norm_nonneg p]

lemma opNorm_le_of (A : Matrix G G ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : G → ℂ, ∑ g, ‖(A *ᵥ v) g‖ ^ 2 ≤ c ^ 2 * ∑ g, ‖v g‖ ^ 2) : opNorm A ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h1 := h (WithLp.ofLp v)
  have h2 : ∀ g, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) A v) g = (A *ᵥ (WithLp.ofLp v)) g := by
    intro g; rfl
  simp only [h2]
  calc Real.sqrt (∑ g, ‖(A *ᵥ (WithLp.ofLp v)) g‖ ^ 2) ≤ Real.sqrt (c ^ 2 * ∑ g, ‖v g‖ ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = c * Real.sqrt (∑ g, ‖v g‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
end gen

section site
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

lemma sum_site (x : X) (D : DB X m) (F : DB X m → ℂ) :
    ∑ D' : DB X m, (if ∀ z, z ≠ x → D z = D' z then F D' else 0)
      = ∑ c : Cell m, F (Function.update D x c) := by
  have h1 : ∀ D' : DB X m, (if ∀ z, z ≠ x → D z = D' z then F D' else 0)
      = ∑ c : Cell m, if D' = Function.update D x c then F (Function.update D x c) else 0 := by
    intro D'
    by_cases h : ∀ z, z ≠ x → D z = D' z
    · rw [if_pos h]
      have hD : D' = Function.update D x (D' x) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update_of_ne hz, h z hz]
      rw [Finset.sum_eq_single (D' x)]
      · rw [if_pos hD, ← hD]
      · intro c _ hc
        rw [if_neg]
        intro h2
        apply hc
        have := congrFun h2 x
        simp at this
        exact this.symm
      · intro h2; exact absurd (Finset.mem_univ _) h2
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg]
      intro h2
      apply h
      intro z hz
      rw [h2, Function.update_of_ne hz]
  simp only [h1]
  rw [Finset.sum_comm]
  simp

lemma siteOp_mulVec (x : X) (A : Matrix (Cell m) (Cell m) ℂ) (w : DB X m → ℂ) (D : DB X m) :
    (siteOp x A *ᵥ w) D = ∑ c : Cell m, A (D x) c * w (Function.update D x c) := by
  simp only [Matrix.mulVec, dotProduct, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_site x D (fun D' => A (D x) (D' x) * w D')]
  simp

lemma siteOp_mul (x : X) (A B : Matrix (Cell m) (Cell m) ℂ) :
    (siteOp x A * siteOp x B : Matrix (DB X m) (DB X m) ℂ) = siteOp x (A * B) := by
  ext D D''
  simp only [Matrix.mul_apply, siteOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_site x D (fun D' => A (D x) (D' x) * (if ∀ z, z ≠ x → D' z = D'' z then B (D' x) (D'' x) else 0))]
  have hiff : ∀ c : Cell m, (∀ z, z ≠ x → Function.update D x c z = D'' z) ↔ (∀ z, z ≠ x → D z = D'' z) := by
    intro c
    constructor
    · intro h z hz; rw [← h z hz, Function.update_of_ne hz]
    · intro h z hz; rw [Function.update_of_ne hz, h z hz]
  simp only [hiff, Function.update_self]
  by_cases h : ∀ z, z ≠ x → D z = D'' z
  · simp [h]
  · simp [h]

lemma siteOp_zero (x : X) : (siteOp x (0 : Matrix (Cell m) (Cell m) ℂ) : Matrix (DB X m) (DB X m) ℂ) = 0 := by
  ext D D'; simp [siteOp]

lemma siteOp_conjTranspose (x : X) (A : Matrix (Cell m) (Cell m) ℂ) :
    (siteOp x A : Matrix (DB X m) (DB X m) ℂ)ᴴ = siteOp x Aᴴ := by
  ext D D'
  simp only [Matrix.conjTranspose_apply, siteOp, Matrix.of_apply]
  have : (∀ z, z ≠ x → D' z = D z) ↔ (∀ z, z ≠ x → D z = D' z) :=
    ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos (this.mpr h), if_pos h]
  · have h' : ¬ ∀ z, z ≠ x → D' z = D z := fun h2 => h (this.mp h2)
    rw [if_neg h', if_neg h]; simp

lemma siteOp_diag_comm (x : X) (A : Matrix (Cell m) (Cell m) ℂ) (d : DB X m → ℂ)
    (hd : ∀ D D' : DB X m, (∀ z, z ≠ x → D z = D' z) → d D = d D') :
    siteOp x A * Matrix.diagonal d = Matrix.diagonal d * siteOp x A := by
  ext D D'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [siteOp, Matrix.of_apply]
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos h, hd D D' h]; ring
  · rw [if_neg h]; ring

lemma hatAmp_zero (a : Bits m) : hatAmp m a (zeros m) = (((Real.sqrt 2)⁻¹ ^ m : ℝ) : ℂ) := by
  simp [hatAmp, bdot, zeros]

lemma hz_entry (a b : Bits m) : hatZeroProj m (some a) (some b) = (((2 : ℝ) ^ m)⁻¹ : ℝ) := by
  simp only [hatZeroProj, Matrix.of_apply, hatAmp_zero]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]

lemma hz_herm : (hatZeroProj m)ᴴ = hatZeroProj m := by
  ext a b
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp [Matrix.conjTranspose_apply, hatZeroProj, hatAmp_zero]

lemma hz_idem : hatZeroProj m * hatZeroProj m = hatZeroProj m := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · simp only [hz_entry]
    have : hatZeroProj m (some a) none = 0 := by simp [hatZeroProj]
    rw [this, zero_mul, zero_add, Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card (Bits m) = 2 ^ m := by simp [Bits]
    rw [hc]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
end site

section proj
variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

lemma dbDiag_idem (P : DB X m → Prop) [DecidablePred P] : dbDiag P * dbDiag P = dbDiag P := by
  unfold dbDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext D; split_ifs <;> simp

lemma dbDiag_herm (P : DB X m → Prop) [DecidablePred P] : (dbDiag P)ᴴ = dbDiag P := by
  unfold dbDiag
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext D
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma hQ1 : (1 - hatZeroProj m) * (1 - hatZeroProj m) = 1 - hatZeroProj m := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hz_idem, sub_self, sub_zero]

lemma hQ2 : (1 - hatZeroProj m)ᴴ = 1 - hatZeroProj m := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hz_herm]

lemma hQP : (1 - hatZeroProj m) * hatZeroProj m = 0 := by
  rw [sub_mul, one_mul, hz_idem, sub_self]
end proj

section gen2
variable {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

lemma opNorm_sub_le' (A B : Matrix G G ℂ) : opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma onSnd_mul (A B : Matrix H H ℂ) : (onSnd A * onSnd B : Matrix (G × H) (G × H) ℂ) = onSnd (A * B) := by
  unfold onSnd
  rw [← Matrix.mul_kronecker_mul, one_mul]

lemma onSnd_herm (A : Matrix H H ℂ) : (onSnd A : Matrix (G × H) (G × H) ℂ)ᴴ = onSnd Aᴴ := by
  unfold onSnd
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma onSnd_proj (A : Matrix H H ℂ) (h1 : A * A = A) (h2 : Aᴴ = A) :
    opNorm (onSnd A : Matrix (G × H) (G × H) ℂ) ≤ 1 := by
  apply opNorm_proj_le_one
  · rw [onSnd_mul, h1]
  · rw [onSnd_herm, h2]

lemma onSnd_apply (A : Matrix H H ℂ) (p q : G × H) :
    (onSnd A : Matrix (G × H) (G × H) ℂ) p q = if p.1 = q.1 then A p.2 q.2 else 0 := by
  unfold onSnd
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma onSnd_mulVec (A : Matrix H H ℂ) (w : G × H → ℂ) (p : G × H) :
    ((onSnd A : Matrix (G × H) (G × H) ℂ) *ᵥ w) p = (A *ᵥ fun h => w (p.1, h)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, onSnd_apply]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro g _ hg
    apply Finset.sum_eq_zero
    intro h _
    rw [if_neg (fun h' => hg h'.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma gen_decomp2 (Pt SQ J J0 Y SP : Matrix G G ℂ)
    (hcomm : SQ * J0 = J0 * SQ) (hz : SQ * SP = 0) (hY : J - J0 = Y * (J - J0) * Y) :
    Pt * SQ * J * SP * Pt = Pt * (SQ * (Y * ((J - J0) * ((Y * SP) * Pt)))) := by
  have e1 : Pt * SQ * J0 * SP * Pt = 0 := by
    rw [show Pt * SQ * J0 * SP * Pt = Pt * (SQ * J0) * SP * Pt by simp only [Matrix.mul_assoc], hcomm,
      show Pt * (J0 * SQ) * SP * Pt = Pt * J0 * (SQ * SP) * Pt by simp only [Matrix.mul_assoc], hz]
    simp
  have hJ : J = J0 + Y * (J - J0) * Y := by rw [← hY]; abel
  have : Pt * SQ * (J0 + Y * (J - J0) * Y) * SP * Pt
      = Pt * SQ * J0 * SP * Pt + Pt * (SQ * (Y * ((J - J0) * ((Y * SP) * Pt)))) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [show Pt * SQ * J * SP * Pt = Pt * SQ * (J0 + Y * (J - J0) * Y) * SP * Pt by rw [← hJ], this, e1, zero_add]

lemma gen_chain2 (Pt SQ Y K L : Matrix G G ℂ) (c : ℝ) (hc : 0 ≤ c)
    (n1 : opNorm Pt ≤ 1) (n2 : opNorm SQ ≤ 1) (n3 : opNorm Y ≤ 1) (n4 : opNorm K ≤ 2) (n5 : opNorm L ≤ c) :
    opNorm (Pt * (SQ * (Y * (K * (L * Pt))))) ≤ 2 * c := by
  have b5 : opNorm (L * Pt) ≤ c :=
    calc opNorm (L * Pt) ≤ opNorm L * opNorm Pt := opNorm_mul_le' _ _
      _ ≤ c * 1 := mul_le_mul n5 n1 (opNorm_nonneg' _) hc
      _ = _ := mul_one _
  have b4 : opNorm (K * (L * Pt)) ≤ 2 * c :=
    calc opNorm (K * (L * Pt)) ≤ opNorm K * opNorm (L * Pt) := opNorm_mul_le' _ _
      _ ≤ 2 * c := mul_le_mul n4 b5 (opNorm_nonneg' _) (by norm_num)
  have b3 : opNorm (Y * (K * (L * Pt))) ≤ 2 * c :=
    calc opNorm (Y * (K * (L * Pt))) ≤ opNorm Y * opNorm (K * (L * Pt)) := opNorm_mul_le' _ _
      _ ≤ 1 * (2 * c) := mul_le_mul n3 b4 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _
  have b2 : opNorm (SQ * (Y * (K * (L * Pt)))) ≤ 2 * c :=
    calc opNorm (SQ * (Y * (K * (L * Pt)))) ≤ opNorm SQ * opNorm (Y * (K * (L * Pt))) := opNorm_mul_le' _ _
      _ ≤ 1 * (2 * c) := mul_le_mul n2 b3 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _
  calc opNorm (Pt * (SQ * (Y * (K * (L * Pt))))) ≤ opNorm Pt * opNorm (SQ * (Y * (K * (L * Pt)))) := opNorm_mul_le' _ _
      _ ≤ 1 * (2 * c) := mul_le_mul n1 b2 (opNorm_nonneg' _) zero_le_one
      _ = _ := one_mul _
end gen2

section inv
variable {n m : ℕ}

lemma bitsVal_inj : Function.Injective (bitsVal (n := n)) := by
  intro a b hab
  have key : ∀ x : Bits n, bitsVal x
      = ∑ j ∈ (Finset.univ.filter (fun i : Fin n => x i = true)).image Fin.val, 2 ^ j := by
    intro x
    unfold bitsVal
    rw [Finset.sum_image (fun i _ j _ h => Fin.val_injective h), Finset.sum_filter]
  rw [key a, key b] at hab
  have h1 := Finset.geomSum_injective (n := 2) le_rfl hab
  have h2 := Finset.image_injective Fin.val_injective h1
  funext i
  have h3 := Finset.ext_iff.mp h2 i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- `x'` is the first element of `S`. -/
def FPs (S : Finset (Bits n)) (x' : Bits n) : Prop :=
  x' ∈ S ∧ ∀ x'', bitsVal x'' < bitsVal x' → x'' ∉ S

lemma FPs_unique (S : Finset (Bits n)) (a b : Bits n) (ha : FPs S a) (hb : FPs S b) : a = b := by
  apply bitsVal_inj
  rcases lt_trichotomy (bitsVal a) (bitsVal b) with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact h
  · exact absurd hb.1 (ha.2 b h)

lemma bxor_bxor (a c : Bits n) : bxor (bxor a c) c = a := by
  funext i; simp only [bxor]; cases a i <;> cases c i <;> rfl

open Classical in
/-- the permutation of `W = (B, M')` applied by the purified measurement. -/
noncomputable def sg (S : Finset (Bits n)) (W : Bool × Bits n) : Bool × Bits n :=
  if h : ∃ x', FPs S x' then (W.1, bxor W.2 h.choose) else (!W.1, W.2)

lemma sg_invol (S : Finset (Bits n)) (W : Bool × Bits n) : sg S (sg S W) = W := by
  unfold sg
  by_cases h : ∃ x', FPs S x'
  · simp only [dif_pos h, bxor_bxor]
  · simp only [dif_neg h, Bool.not_not]

def SY (y : Bits m) (D : DB (Bits n) m) : Finset (Bits n) := Finset.univ.filter (fun z => D z = some y)

lemma sigmaFirst_eq (y : Bits m) (x' : Bits n) (D : DB (Bits n) m) [Decidable (FPs (SY y D) x')] :
    sigmaFirst y x' D = if FPs (SY y D) x' then 1 else 0 := by
  have hiff : (D x' = some y ∧ ∀ x'' : Bits n, bitsVal x'' < bitsVal x' → D x'' ≠ some y) ↔ FPs (SY y D) x' := by
    simp [FPs, SY]
  unfold sigmaFirst
  by_cases h : FPs (SY y D) x'
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

open Classical in
lemma purMeas_entry (y : Bits m) (D D' : DB (Bits n) m) (W W' : Bool × Bits n) :
    purMeas y (D, W) (D', W') = if D = D' ∧ W' = sg (SY y D) W then 1 else 0 := by
  unfold purMeas
  simp only [Matrix.of_apply]
  by_cases hD : D = D'
  · subst hD
    simp only [if_true, true_and]
    unfold sigmaBot
    simp only [sigmaFirst_eq]
    by_cases h : ∃ x', FPs (SY y D) x'
    · have hx0 := h.choose_spec
      have hsum : ∑ x' : Bits n, (if FPs (SY y D) x' then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single h.choose]
        · rw [if_pos hx0]
        · intro b _ hb
          rw [if_neg (fun hb' => hb (FPs_unique _ _ _ hb' hx0))]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsum, sub_self, zero_mul, add_zero]
      rw [Finset.sum_eq_single h.choose]
      · rw [if_pos hx0, one_mul]
        have hs : sg (SY y D) W = (W.1, bxor W.2 h.choose) := by unfold sg; rw [dif_pos h]
        rw [hs]
        have hiff : (W.1 = W'.1 ∧ W.2 = bxor W'.2 h.choose) ↔ W' = (W.1, bxor W.2 h.choose) := by
          constructor
          · rintro ⟨h1, h2⟩
            apply Prod.ext
            · exact h1.symm
            · show W'.2 = bxor W.2 h.choose
              rw [h2, bxor_bxor]
          · intro h1
            rw [h1]
            exact ⟨rfl, (bxor_bxor _ _).symm⟩
        by_cases hc : W' = (W.1, bxor W.2 h.choose)
        · rw [if_pos hc, if_pos (hiff.mpr hc)]
        · rw [if_neg hc, if_neg (fun h' => hc (hiff.mp h'))]
      · intro b _ hb
        rw [if_neg (fun hb' => hb (FPs_unique _ _ _ hb' hx0)), zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have hall : ∀ x', ¬ FPs (SY y D) x' := fun x' hx' => h ⟨x', hx'⟩
      simp only [hall, if_false, zero_mul, Finset.sum_const_zero, sub_zero, zero_add, one_mul]
      have hs : sg (SY y D) W = (!W.1, W.2) := by unfold sg; rw [dif_neg h]
      rw [hs]
      have hiff : (W.1 = !W'.1 ∧ W.2 = W'.2) ↔ W' = (!W.1, W.2) := by
        constructor
        · rintro ⟨h1, h2⟩
          apply Prod.ext
          · show W'.1 = !W.1
            rw [h1, Bool.not_not]
          · exact h2.symm
        · intro h1
          rw [h1]
          exact ⟨(Bool.not_not _).symm, rfl⟩
      by_cases hc : W' = (!W.1, W.2)
      · rw [if_pos hc, if_pos (hiff.mpr hc)]
      · rw [if_neg hc, if_neg (fun h' => hc (hiff.mp h'))]
  · rw [if_neg hD, if_neg (fun h => hD h.1)]

abbrev II (n m : ℕ) := InvIface n m × DB (Bits n) m

/-- the basis map of a `(T, D)`-controlled map on `W`. -/
def tauM (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n) (p : II n m) : II n m :=
  ((p.1.1, σ p.1.1 p.2 p.1.2), p.2)

open Classical in
noncomputable def KM (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n) :
    Matrix (II n m) (II n m) ℂ :=
  Matrix.of fun p q => if q = tauM σ p then 1 else 0

lemma oracleInv_eq : oracleInv n m = KM (fun y D => sg (SY y D)) := by
  classical
  ext p q
  obtain ⟨⟨T, W⟩, D⟩ := p
  obtain ⟨⟨T', W'⟩, D'⟩ := q
  simp only [oracleInv, invOp, KM, Matrix.of_apply, purMeas_entry]
  show _ = if ((T', W'), D') = ((T, sg (SY T D) W), D) then 1 else 0
  by_cases hT : T = T'
  · subst hT
    simp only [if_true]
    by_cases hc : D = D' ∧ W' = sg (SY T D) W
    · rw [if_pos hc]
      refine (if_pos ?_).symm
      obtain ⟨h1, h2⟩ := hc
      subst h1
      rw [h2]
    · rw [if_neg hc]
      refine (if_neg ?_).symm
      intro h
      apply hc
      have h1 := Prod.mk.inj h
      exact ⟨h1.2.symm, (Prod.mk.inj h1.1).2⟩
  · rw [if_neg hT]
    refine (if_neg ?_).symm
    intro h
    have h1 := Prod.mk.inj h
    exact hT (Prod.mk.inj h1.1).1.symm

lemma tauM_invol (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n)
    (hσ : ∀ y D W, σ y D (σ y D W) = W) : Function.Involutive (tauM σ) := by
  intro p
  simp only [tauM, hσ]

lemma KM_mulVec (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n) (v : II n m → ℂ) (p : II n m) :
    (KM σ *ᵥ v) p = v (tauM σ p) := by
  simp [Matrix.mulVec, dotProduct, KM]

lemma KM_norm (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n)
    (hσ : ∀ y D W, σ y D (σ y D W) = W) : opNorm (KM σ) ≤ 1 := by
  apply opNorm_le_of _ _ zero_le_one
  intro v
  simp only [KM_mulVec, one_pow, one_mul]
  apply le_of_eq
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (tauM_invol σ hσ)) (fun p => ‖v p‖ ^ 2)

lemma KM_comm (x : Bits n) (A : Matrix (Cell m) (Cell m) ℂ)
    (σ : Bits m → DB (Bits n) m → Bool × Bits n → Bool × Bits n)
    (hσ : ∀ y D W, σ y D (σ y D W) = W)
    (hx : ∀ y (D D' : DB (Bits n) m), (∀ z, z ≠ x → D z = D' z) → σ y D = σ y D') :
    onSnd (siteOp x A) * KM σ = KM σ * onSnd (siteOp x A) := by
  classical
  ext p q
  have hinv := tauM_invol σ hσ
  have h1 : (onSnd (siteOp x A) * KM σ : Matrix (II n m) (II n m) ℂ) p q = onSnd (siteOp x A) p (tauM σ q) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (tauM σ q)]
    · simp [KM, hinv q]
    · intro r _ hr
      have : ¬ q = tauM σ r := fun h => hr (by rw [h, hinv r])
      simp [KM, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (KM σ * onSnd (siteOp x A) : Matrix (II n m) (II n m) ℂ) p q = onSnd (siteOp x A) (tauM σ p) q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (tauM σ p)]
    · simp [KM]
    · intro r _ hr
      simp [KM, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, onSnd_apply, onSnd_apply]
  obtain ⟨⟨T, W⟩, D⟩ := p
  obtain ⟨⟨T', W'⟩, D'⟩ := q
  simp only [tauM, siteOp, Matrix.of_apply]
  by_cases hD : ∀ z, z ≠ x → D z = D' z
  · simp only [if_pos hD]
    have hs : ∀ y, σ y D = σ y D' := fun y => hx y D D' hD
    have hiff : ((T, W) = (T', σ T' D' W')) ↔ ((T, σ T D W) = (T', W')) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb⟩
        subst ha
        exact ⟨rfl, by rw [hb, hs, hσ]⟩
      · rintro ⟨ha, hb⟩
        subst ha
        exact ⟨rfl, by rw [← hb, ← hs, hσ]⟩
    by_cases hc : (T, W) = (T', σ T' D' W')
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  · simp only [if_neg hD, ite_self]

end inv

section fin13
variable {n m : ℕ}

lemma cs_bits (f : Bits m → ℂ) : ‖∑ b : Bits m, f b‖ ^ 2 ≤ (2 : ℝ) ^ m * ∑ b : Bits m, ‖f b‖ ^ 2 := by
  calc ‖∑ b : Bits m, f b‖ ^ 2 ≤ (∑ b : Bits m, ‖f b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.univ : Finset (Bits m)).card * ∑ b : Bits m, ‖f b‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by congr 1; simp [Bits]

lemma hz_row (a : Bits m) (g : Cell m → ℂ) :
    ‖∑ c : Cell m, hatZeroProj m (some a) c * g c‖ ^ 2 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ b : Bits m, ‖g (some b)‖ ^ 2 := by
  rw [Fintype.sum_option]
  have h0 : hatZeroProj m (some a) none = 0 := by simp [hatZeroProj]
  rw [h0, zero_mul, zero_add]
  simp only [hz_entry]
  rw [← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  calc (((2 : ℝ) ^ m)⁻¹) ^ 2 * ‖∑ b : Bits m, g (some b)‖ ^ 2
      ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 * ((2 : ℝ) ^ m * ∑ b : Bits m, ‖g (some b)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (cs_bits _) (by positivity)
    _ = _ := by field_simp

open Classical in
lemma count2 {X : Type} [Fintype X] [DecidableEq X] (x : X) (y : Bits m) (h : DB X m → ℝ) (hh : ∀ D, 0 ≤ h D) :
    ∑ p : DB X m × Bits m, (if p.1 x = some y then h (Function.update p.1 x (some p.2)) else 0)
      ≤ ∑ D, h D := by
  let T : DB X m × Bits m → DB X m → ℝ := fun p D'' =>
    if p.1 = Function.update D'' x (some y) ∧ D'' x = some p.2 then h D'' else 0
  have hT : ∀ p q, 0 ≤ T p q := by
    intro p q; simp only [T]; split_ifs
    · exact hh _
    · exact le_refl _
  have h1 : ∀ p : DB X m × Bits m,
      (if p.1 x = some y then h (Function.update p.1 x (some p.2)) else 0) ≤ ∑ q, T p q := by
    intro p
    by_cases hc : p.1 x = some y
    · rw [if_pos hc]
      have : T p (Function.update p.1 x (some p.2)) = h (Function.update p.1 x (some p.2)) := by
        simp only [T]
        rw [if_pos]
        refine ⟨?_, by simp⟩
        rw [Function.update_idem, ← hc, Function.update_eq_self]
      rw [← this]
      exact Finset.single_le_sum (fun q _ => hT p q) (Finset.mem_univ _)
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun q _ => hT p q
  calc ∑ p : DB X m × Bits m, (if p.1 x = some y then h (Function.update p.1 x (some p.2)) else 0)
      ≤ ∑ p : DB X m × Bits m, ∑ q, T p q := Finset.sum_le_sum fun p _ => h1 p
    _ = ∑ q : DB X m, ∑ p : DB X m × Bits m, T p q := Finset.sum_comm
    _ ≤ ∑ q : DB X m, h q := by
        apply Finset.sum_le_sum
        intro q _
        rw [Fintype.sum_prod_type_right]
        have h2 : ∀ b : Bits m, ∑ D : DB X m, T (D, b) q = if q x = some b then h q else 0 := by
          intro b
          simp only [T]
          by_cases hA : q x = some b
          · rw [if_pos hA, Finset.sum_eq_single (Function.update q x (some y))]
            · rw [if_pos ⟨rfl, hA⟩]
            · intro D _ hD
              rw [if_neg]; intro h'; exact hD h'.1
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [if_neg hA]
            apply Finset.sum_eq_zero
            intro D _
            rw [if_neg]; intro h'; exact hA h'.2
        simp only [h2]
        rcases hx : q x with _ | b0
        · simp; exact hh _
        · rw [Finset.sum_eq_single b0]
          · simp
          · intro b _ hb
            rw [if_neg]; intro h'; apply hb; exact (Option.some.inj h').symm
          · intro h'; exact absurd (Finset.mem_univ _) h'

/-- the diagonal projector onto `D[x] = T`. -/
noncomputable def YM (x : Bits n) : Matrix (II n m) (II n m) ℂ :=
  Matrix.diagonal fun p => if p.2 x = some p.1.1 then 1 else 0

lemma YM_norm (x : Bits n) : opNorm (YM (m := m) x) ≤ 1 := by
  apply opNorm_proj_le_one
  · unfold YM; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext D; split_ifs <;> simp
  · unfold YM; rw [Matrix.diagonal_conjTranspose]; congr 1; funext D
    simp only [Pi.star_apply]; split_ifs <;> simp

lemma YSP_norm (x : Bits n) :
    opNorm (YM (m := m) x * onSnd (siteOp x (hatZeroProj m))) ≤ Real.sqrt (((2 : ℝ) ^ m)⁻¹) := by
  apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
  intro w
  rw [Real.sq_sqrt (by positivity)]
  have hu : ∀ p : II n m, ((YM (m := m) x * onSnd (siteOp x (hatZeroProj m))) *ᵥ w) p
      = (if p.2 x = some p.1.1 then 1 else 0) *
        ∑ c : Cell m, hatZeroProj m (p.2 x) c * w (p.1, Function.update p.2 x c) := by
    intro p
    rw [← Matrix.mulVec_mulVec, YM, Matrix.mulVec_diagonal, onSnd_mulVec, siteOp_mulVec]
  have hpt : ∀ p : II n m, ‖((YM (m := m) x * onSnd (siteOp x (hatZeroProj m))) *ᵥ w) p‖ ^ 2
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ b : Bits m,
          (if p.2 x = some p.1.1 then ‖w (p.1, Function.update p.2 x (some b))‖ ^ 2 else 0) := by
    intro p
    rw [hu]
    by_cases hc : p.2 x = some p.1.1
    · simp only [if_pos hc, one_mul]
      rw [hc]
      exact hz_row p.1.1 (fun c => w (p.1, Function.update p.2 x c))
    · simp [hc]
  calc ∑ p, ‖((YM (m := m) x * onSnd (siteOp x (hatZeroProj m))) *ᵥ w) p‖ ^ 2
      ≤ ∑ p : II n m, ((2 : ℝ) ^ m)⁻¹ * ∑ b : Bits m,
          (if p.2 x = some p.1.1 then ‖w (p.1, Function.update p.2 x (some b))‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ i : InvIface n m, ∑ q : DB (Bits n) m × Bits m,
          (if q.1 x = some i.1 then ‖w (i, Function.update q.1 x (some q.2))‖ ^ 2 else 0) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_prod_type]
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ i : InvIface n m, ∑ D : DB (Bits n) m, ‖w (i, D)‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        exact count2 x i.1 (fun D => ‖w (i, D)‖ ^ 2) (fun D => sq_nonneg _)
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ g, ‖w g‖ ^ 2 := by
        congr 1
        exact (Fintype.sum_prod_type (fun g : II n m => ‖w g‖ ^ 2)).symm

/-- `σ` with the cell `x` erased. -/
noncomputable def sg0 (x : Bits n) (y : Bits m) (D : DB (Bits n) m) : Bool × Bits n → Bool × Bits n :=
  sg (SY y (Function.update D x none))

lemma SY_erase (x : Bits n) (y : Bits m) (D : DB (Bits n) m) (h : D x ≠ some y) :
    SY y (Function.update D x none) = SY y D := by
  ext z
  simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hz : z = x
  · subst hz; simp [h]
  · rw [Function.update_of_ne hz]

lemma hY13 (x : Bits n) :
    oracleInv n m - KM (sg0 x) = YM x * (oracleInv n m - KM (sg0 x)) * YM x := by
  classical
  rw [oracleInv_eq]
  ext p q
  rw [YM, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, KM, Matrix.of_apply]
  by_cases hp : p.2 x = some p.1.1
  · rw [if_pos hp, one_mul]
    by_cases hq : q.2 x = some q.1.1
    · rw [if_pos hq, mul_one]
    · rw [if_neg hq, mul_zero]
      have e1 : ¬ q = tauM (fun y D => sg (SY y D)) p := by
        intro h; apply hq; rw [h]; exact hp
      have e2 : ¬ q = tauM (sg0 x) p := by
        intro h; apply hq; rw [h]; exact hp
      rw [if_neg e1, if_neg e2, sub_zero]
  · rw [if_neg hp, zero_mul, zero_mul]
    have : tauM (fun y D => sg (SY y D)) p = tauM (sg0 x) p := by
      simp only [tauM, sg0, SY_erase x p.1.1 p.2 hp]
    rw [this, sub_self]

lemma num13 (m : ℕ) : 2 * Real.sqrt (((2 : ℝ) ^ m)⁻¹) ≤ (2 : ℝ) ^ (-(m : ℝ) / 2 + 3) := by
  have e : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    have h2 : (-(m : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -(m : ℝ) := by push_cast; ring
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num), h2,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ) / 2) := by positivity
  have h1 : Real.sqrt (((2 : ℝ) ^ m)⁻¹) = (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [← e, Real.sqrt_sq hpos.le]
  rw [h1, Real.rpow_add (by norm_num)]
  have h3 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
  rw [h3]
  nlinarith

end fin13

theorem solution (n m t : ℕ) (x : Bits n) :
    opNorm (onSnd (PiSize (Bits n) m t) * onSnd (siteOp x (1 - hatZeroProj m)) * oracleInv n m *
        onSnd (siteOp x (hatZeroProj m)) * onSnd (PiSize (Bits n) m t) :
          Matrix (InvIface n m × DB (Bits n) m) (InvIface n m × DB (Bits n) m) ℂ) ≤
      (2 : ℝ) ^ (-(m : ℝ) / 2 + 3) := by
  have hσ0 : ∀ (y : Bits m) (D : DB (Bits n) m) (W : Bool × Bits n), sg0 x y D (sg0 x y D W) = W :=
    fun y D W => sg_invol _ W
  have hcomm : (onSnd (siteOp x (1 - hatZeroProj m)) * KM (sg0 x) : Matrix (II n m) (II n m) ℂ)
      = KM (sg0 x) * onSnd (siteOp x (1 - hatZeroProj m)) := by
    apply KM_comm x _ _ hσ0
    intro y D D' h
    have : Function.update D x none = Function.update D' x none := by
      funext z
      by_cases hz : z = x
      · subst hz; simp
      · rw [Function.update_of_ne hz, Function.update_of_ne hz, h z hz]
    unfold sg0
    rw [this]
  have hz : (onSnd (siteOp x (1 - hatZeroProj m)) * onSnd (siteOp x (hatZeroProj m)) :
      Matrix (II n m) (II n m) ℂ) = 0 := by
    rw [onSnd_mul, siteOp_mul, hQP, siteOp_zero]
    unfold onSnd; simp
  rw [gen_decomp2 _ _ _ _ _ _ hcomm hz (hY13 x)]
  refine le_trans (gen_chain2 _ _ _ _ _ _ (Real.sqrt_nonneg _) ?_ ?_ (YM_norm x) ?_ (YSP_norm x)) (num13 m)
  · exact onSnd_proj _ (dbDiag_idem _) (dbDiag_herm _)
  · apply onSnd_proj
    · rw [siteOp_mul, hQ1]
    · rw [siteOp_conjTranspose, hQ2]
  · refine le_trans (opNorm_sub_le' _ _) ?_
    have a1 : opNorm (oracleInv n m) ≤ 1 := by
      rw [oracleInv_eq]; exact KM_norm _ (fun y D W => sg_invol _ W)
    have a2 : opNorm (KM (m := m) (sg0 x)) ≤ 1 := KM_norm _ hσ0
    linarith
