import Definitions.Def_GerzonDimensions_Realizes
import Mathlib

open Matrix Finset

lemma sq_sum {d n : ℕ} (X : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (A : Fin d → Fin d → ℝ)
    (h : ∀ k l, A k l = ∑ i, c i * (X i k * X i l)) (u : Fin d → ℝ) :
    ∑ k, ∑ l, A k l * (u k * u l) = ∑ i, c i * (X i ⬝ᵥ u) ^ 2 := by
  simp only [h, dotProduct, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  have : ∀ k : Fin d, (∑ l, ∑ i, c i * (X i k * X i l) * (u k * u l))
      = ∑ i, ∑ l, c i * (X i k * X i l) * (u k * u l) := fun k => Finset.sum_comm
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma pair {d n : ℕ} (X : Fin n → Fin d → ℝ) (a : ℝ)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2)
    (c : Fin n → ℝ) (j : Fin n) :
    ∑ i, c i * (X i ⬝ᵥ X j) ^ 2 = (1 - a ^ 2) * c j + a ^ 2 * ∑ i, c i := by
  have : ∀ i, c i * (X i ⬝ᵥ X j) ^ 2
      = (if i = j then (1 - a ^ 2) * c i else 0) + a ^ 2 * c i := by
    intro i
    by_cases h : i = j
    · subst h; simp [hx]; ring
    · rw [ha i j h, if_neg h]; ring
  simp only [this, Finset.sum_add_distrib, Finset.mul_sum]
  simp

lemma span_sym {d n : ℕ} (hn : n = d * (d + 1) / 2) (X : Fin n → Fin d → ℝ) (a : ℝ)
    (h1 : a ^ 2 < 1)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2)
    (A : Fin d → Fin d → ℝ) (hA : ∀ k l, A k l = A l k) :
    ∃ c : Fin n → ℝ, ∀ k l, A k l = ∑ i, c i * (X i k * X i l) := by
  let f : Fin n → Sym2 (Fin d) → ℝ := fun i =>
    Sym2.lift ⟨fun k l => X i k * X i l, fun k l => mul_comm _ _⟩
  have li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∀ k l, (0:ℝ) = ∑ i, g i * (X i k * X i l) := by
      intro k l
      have := congrFun hg s(k,l)
      simpa [f, Finset.sum_apply] using this.symm
    have h2 : ∀ j, (1 - a ^ 2) * g j + a ^ 2 * ∑ i, g i = 0 := by
      intro j
      rw [← pair X a hx ha, ← sq_sum X g (fun _ _ => 0) h0]; simp
    have h3 : (1 - a ^ 2) * ∑ i, g i + n * (a ^ 2 * ∑ i, g i) = 0 := by
      have := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => h2 j)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      simpa using this
    have h4 : ∑ i, g i = 0 := by
      have : (1 - a ^ 2 + n * a ^ 2) * ∑ i, g i = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · have : (0:ℝ) ≤ n * a ^ 2 := by positivity
        linarith
      · exact h
    intro i
    have := h2 i
    rw [h4, mul_zero, add_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have hc : Fintype.card (Fin n) = Module.finrank ℝ (Sym2 (Fin d) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Fintype.card_fin,
      Nat.choose_two_right, hn, Nat.add_sub_cancel, mul_comm]
  have hs := li.span_eq_top_of_card_eq_finrank' hc
  have hm : (Sym2.lift ⟨A, hA⟩ : Sym2 (Fin d) → ℝ) ∈ Submodule.span ℝ (Set.range f) := by
    rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
  refine ⟨c, fun k l => ?_⟩
  have := congrFun hc s(k,l)
  simpa [f, Finset.sum_apply] using this.symm

lemma tight {d n : ℕ} (hd : 2 ≤ d) (hn : n = d * (d + 1) / 2) (X : Fin n → Fin d → ℝ) (a : ℝ)
    (h1 : a ^ 2 < 1)
    (hx : ∀ i, X i ⬝ᵥ X i = 1) (ha : ∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2) :
    a ^ 2 * (d + 2) = 1 ∧
    (∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0) ∧
    (∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 2 = ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u)) ∧
    (∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 4 * (d + 2) = 3 * ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u) ^ 2) := by
  have hn2 : (n:ℝ) * 2 = d * (d + 1) := by
    have : n * 2 = d * (d + 1) := by
      rw [hn]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self d).two_dvd
    exact_mod_cast this
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have tr : ∀ (c : Fin n → ℝ) (A : Fin d → Fin d → ℝ),
      (∀ k l, A k l = ∑ i, c i * (X i k * X i l)) → ∑ k, A k k = ∑ i, c i := by
    intro c A h
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have := hx i
    simp only [dotProduct] at this
    rw [this, mul_one]
  obtain ⟨c, hc⟩ := span_sym hn X a h1 hx ha (fun k l => if k = l then 1 else 0)
    (fun k l => by simp [eq_comm])
  have t1 := tr c _ hc
  simp at t1
  have c1 : ∀ j, (1 - a ^ 2) * c j + a ^ 2 * d = 1 := by
    intro j
    rw [t1, ← pair X a hx ha, ← sq_sum X c _ hc]
    simpa [dotProduct] using hx j
  have h3 : (1 - a ^ 2) * d + n * (a ^ 2 * d) = n := by
    have := Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => c1 j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← t1] at this
    simpa using this
  have a2 : a ^ 2 * (d + 2) = 1 := by
    have : (d:ℝ) * (d - 1) * (a ^ 2 * (d + 2) - 1) = 0 := by
      linear_combination 2 * h3 + (1 - a^2*d) * hn2
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h <;> linarith
    · linarith
  have c2 : ∀ j, c j * (d + 1) = 2 := by
    intro j
    have h := c1 j
    have : (d + 1:ℝ) * c j - 2 = 0 := by
      linear_combination (d+2:ℝ) * h + (c j - d) * a2
    linarith
  have fr : ∀ k l, ∑ i, X i k * X i l = if k = l then ((d:ℝ) + 1) / 2 else 0 := by
    intro k l
    have h := hc k l
    have e : ∀ i, X i k * X i l = (d + 1) / 2 * (c i * (X i k * X i l)) := by
      intro i; linear_combination (-(X i k * X i l) / 2) * c2 i
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, ← h]
    split_ifs <;> simp
  have s2 : ∀ u : Fin d → ℝ, ∑ i, (X i ⬝ᵥ u) ^ 2 = ((d:ℝ) + 1) / 2 * (u ⬝ᵥ u) := by
    intro u
    have := sq_sum X (fun _ => 1) (fun k l => if k = l then ((d:ℝ) + 1) / 2 else 0)
      (fun k l => by simp [fr]) u
    simp only [one_mul] at this
    rw [← this]
    simp [dotProduct, Finset.mul_sum]
  refine ⟨a2, fr, s2, fun u => ?_⟩
  obtain ⟨c, hc⟩ := span_sym hn X a h1 hx ha (fun k l => u k * u l) (fun k l => mul_comm _ _)
  have t := tr c _ hc
  have q : ∀ j, (X j ⬝ᵥ u) ^ 2 = (1 - a ^ 2) * c j + a ^ 2 * (u ⬝ᵥ u) := by
    intro j
    rw [show u ⬝ᵥ u = ∑ i, c i from t, ← pair X a hx ha, ← sq_sum X c _ hc]
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have r : ∑ i, c i * (X i ⬝ᵥ u) ^ 2 = (u ⬝ᵥ u) ^ 2 := by
    rw [← sq_sum X c _ hc]
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have : ∑ i, (X i ⬝ᵥ u) ^ 4
      = (1 - a ^ 2) * (u ⬝ᵥ u) ^ 2 + a ^ 2 * (u ⬝ᵥ u) * (((d:ℝ) + 1) / 2 * (u ⬝ᵥ u)) := by
    rw [← r, ← s2 u, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (X i ⬝ᵥ u) ^ 2 * q i
  rw [← Finset.sum_mul, this]
  linear_combination ((u ⬝ᵥ u) ^ 2 * ((d + 1)/2 - 1)) * a2

lemma unpack {d n : ℕ} {a : ℝ} (h : GerzonDimensions_Realizes d n a) :
    0 ≤ a ∧ a ^ 2 < 1 ∧ ∃ X : Fin n → Fin d → ℝ, (∀ i, X i ⬝ᵥ X i = 1) ∧
      (∀ i j, i ≠ j → |X i ⬝ᵥ X j| = a) ∧ (∀ i j, i ≠ j → (X i ⬝ᵥ X j) ^ 2 = a ^ 2) := by
  obtain ⟨h0, h1, x, hx, hxy⟩ := h
  have e : ∀ i j, (fun k => x i k) ⬝ᵥ (fun k => x j k) = inner ℝ (x i) (x j) := by
    intro i j
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ i j, i ≠ j → |(fun k => x i k) ⬝ᵥ (fun k => x j k)| = a := by
    intro i j hij
    rw [e]; exact hxy i j hij
  refine ⟨h0, by nlinarith, fun i k => x i k, fun i => ?_, e2, fun i j hij => ?_⟩
  · rw [e, real_inner_self_eq_norm_sq, hx]; norm_num
  · rw [← e2 i j hij, sq_abs]

/-! ### Even symmetric matrices over `ZMod 4` -/

lemma congr_even {m l : Type} [Fintype m] [Fintype l] (N : Matrix m m (ZMod 4))
    (Q : Matrix m l (ZMod 4)) :
    Qᵀ * (N + Nᵀ) * Q = Qᵀ * N * Q + (Qᵀ * N * Q)ᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc Qᵀ Nᵀ Q]

lemma even_det (k : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (_ : Fintype.card ι = 2 * k)
    (U : Matrix ι ι (ZMod 4)), (U + Uᵀ).det = 0 ∨ (U + Uᵀ).det = (-1) ^ k := by
  induction k with
  | zero =>
    intro ι _ _ hc U
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by simpa using hc)
    right; simp
  | succ k ih =>
    intro ι _ _ hc U
    by_cases hall : ∀ i j, i ≠ j → 2 * (U + Uᵀ) i j = 0
    · left
      have h2 : ∀ i j, ∃ y : ZMod 4, (U + Uᵀ) i j = 2 * y := by
        intro i j
        by_cases hij : i = j
        · subst hij; exact ⟨U i i, by simp [two_mul]⟩
        · have h := hall i j hij
          revert h
          generalize (U + Uᵀ) i j = x
          revert x; decide
      choose C hC using h2
      have : U + Uᵀ = (2 : ZMod 4) • Matrix.of C := by
        ext i j; rw [hC]; simp
      rw [this, Matrix.det_smul, hc, pow_mul, pow_succ]
      have : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [this]; simp
    · push Not at hall
      obtain ⟨i, j, hij, hb⟩ := hall
      let g : Fin 2 ⊕ {x // x ≠ i ∧ x ≠ j} → ι := Sum.elim ![i, j] Subtype.val
      have hg : Function.Bijective g := by
        constructor
        · rintro (x | ⟨x, hx1, hx2⟩) (y | ⟨y, hy1, hy2⟩) h
          · fin_cases x <;> fin_cases y <;> simp [g] at h ⊢
            · exact hij h
            · exact hij h.symm
          · fin_cases x <;> simp [g] at h
            · exact absurd h.symm hy1
            · exact absurd h.symm hy2
          · fin_cases y <;> simp [g] at h
            · exact absurd h hx1
            · exact absurd h hx2
          · simp [g] at h; simp [h]
        · intro x
          by_cases h1 : x = i
          · exact ⟨Sum.inl 0, by simp [g, h1]⟩
          · by_cases h2 : x = j
            · exact ⟨Sum.inl 1, by simp [g, h2]⟩
            · exact ⟨Sum.inr ⟨x, h1, h2⟩, rfl⟩
      let e := Equiv.ofBijective g hg
      have hc' : Fintype.card {x // x ≠ i ∧ x ≠ j} = 2 * k := by
        have := Fintype.card_congr e
        rw [Fintype.card_sum, Fintype.card_fin, hc] at this
        omega
      let M := U.submatrix e e
      let UA := M.toBlocks₁₁
      let A := UA + UAᵀ
      let Q := M.toBlocks₁₂ + M.toBlocks₂₁ᵀ
      let UD := M.toBlocks₂₂
      have hM : (U + Uᵀ).submatrix e e = Matrix.fromBlocks A Q Qᵀ (UD + UDᵀ) := by
        ext (x | x) (y | y)
        · rfl
        · rfl
        · exact add_comm _ _
        · rfl
      have hAs : Aᵀ = A := by ext x y; exact add_comm _ _
      have hA01 : A 0 1 = (U + Uᵀ) i j := by
        change (U + Uᵀ) (g (Sum.inl 0)) (g (Sum.inl 1)) = _
        rfl
      have hdA : A.det = -1 := by
        have h10 : A 1 0 = A 0 1 := by
          conv_lhs => rw [← hAs]
          rfl
        rw [Matrix.det_fin_two, h10, hA01]
        have h0 : A 0 0 = 2 * UA 0 0 := by
          change UA 0 0 + UA 0 0 = _; ring
        have h1 : A 1 1 = 2 * UA 1 1 := by
          change UA 1 1 + UA 1 1 = _; ring
        rw [h0, h1]
        revert hb
        generalize (U + Uᵀ) i j = x
        generalize UA 0 0 = y
        generalize UA 1 1 = z
        revert x y z; decide
      have hu : IsUnit A.det := by rw [hdA]; exact isUnit_one.neg
      letI : Invertible A := Matrix.invertibleOfIsUnitDet A hu
      have hinvT : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAs]
      have hinv : A⁻¹ = A⁻¹ * UA * A⁻¹ + (A⁻¹ * UA * A⁻¹)ᵀ := by
        have h1 : A⁻¹ = A⁻¹ * A * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
        have h2 : (A⁻¹ * UA * A⁻¹)ᵀ = A⁻¹ * UAᵀ * A⁻¹ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hinvT, Matrix.mul_assoc]
        rw [h2, ← Matrix.add_mul, ← Matrix.mul_add]
        exact h1
      let W := UD - Qᵀ * (A⁻¹ * UA * A⁻¹) * Q
      have hW : UD + UDᵀ - Qᵀ * A⁻¹ * Q = W + Wᵀ := by
        have h3 : Qᵀ * A⁻¹ * Q = Qᵀ * (A⁻¹ * UA * A⁻¹) * Q
            + (Qᵀ * (A⁻¹ * UA * A⁻¹) * Q)ᵀ := by
          conv_lhs => rw [hinv]
          exact congr_even _ _
        rw [h3]
        simp only [W, Matrix.transpose_sub]
        abel
      have hdet : (U + Uᵀ).det = -1 * (W + Wᵀ).det := by
        rw [← Matrix.det_submatrix_equiv_self e, hM, Matrix.det_fromBlocks₁₁, hdA,
          Matrix.invOf_eq_nonsing_inv, hW]
      rw [hdet]
      rcases ih _ hc' W with h | h <;> rw [h]
      · left; simp
      · right; ring

lemma even_det_int {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (hk : Fintype.card ι = 2 * k)
    (hke : Even k) (B : Matrix ι ι ℤ) (hs : ∀ i j, B i j = B j i) (he : ∀ i, 2 ∣ B i i) :
    B.det % 4 = 0 ∨ B.det % 4 = 1 := by
  classical
  let e := Fintype.equivFin ι
  let U : Matrix ι ι ℤ := fun i j => if i = j then B i i / 2 else if e i < e j then B i j else 0
  have hUe : ∀ i j, U i j = if i = j then B i i / 2 else if e i < e j then B i j else 0 :=
    fun _ _ => rfl
  have hU : B = U + Uᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.transpose_apply, hUe, hUe]
    by_cases hij : i = j
    · subst hij
      have := he i
      rw [if_pos rfl]; omega
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hij, Ne.symm hij, h, not_lt.2 h.le]
      · simp [hij, Ne.symm hij, h, not_lt.2 h.le, hs i j]
  have hm : ((B.det : ℤ) : ZMod 4)
      = (U.map (Int.castRingHom (ZMod 4)) + (U.map (Int.castRingHom (ZMod 4)))ᵀ).det := by
    have h1 := (Int.castRingHom (ZMod 4)).map_det B
    simp only [RingHom.mapMatrix_apply] at h1
    rw [show ((B.det : ℤ) : ZMod 4) = Int.castRingHom (ZMod 4) B.det from rfl, h1]
    congr 1
    conv_lhs => rw [hU]
    ext i j; simp
  rcases even_det k ι hk (U.map (Int.castRingHom (ZMod 4))) with h | h
  · left
    rw [← hm] at h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h
    push_cast at this; omega
  · right
    rw [← hm, hke.neg_one_pow] at h
    have : ((B.det - 1 : ℤ) : ZMod 4) = 0 := by
      rw [Int.cast_sub, h, Int.cast_one, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 this
    push_cast at this; omega

lemma mod_four {n : ℕ} (hn : n ≠ 0) (h : ∀ p, p.Prime → p ∣ n → p % 4 = 1) : n % 4 = 1 := by
  induction n using induction_on_primes with
  | zero => exact absurd rfl hn
  | one => rfl
  | prime_mul p a hp ih =>
    have h1 := h p hp (dvd_mul_right _ _)
    have h2 := ih (by rintro rfl; simp at hn) (fun r hr hra => h r hr (dvd_mul_of_dvd_right hra _))
    rw [Nat.mul_mod, h1, h2]

/-! ### Arithmetic consequences of the moment identities -/

lemma dvd_sum_pow (n : ℕ) (t : Fin n → ℤ) : ∃ F : ℤ, ∑ i, t i ^ 4 - ∑ i, t i ^ 2 = 12 * F := by
  have : ∀ x : ℤ, (12:ℤ) ∣ x ^ 4 - x ^ 2 := by
    intro x
    have h : ∀ y : ZMod 12, y ^ 4 - y ^ 2 = 0 := by decide
    have := h (x : ZMod 12)
    have h2 : ((x ^ 4 - x ^ 2 : ℤ) : ZMod 12) = 0 := by push_cast; exact this
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).1 h2
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => this _

lemma arith_odd {n : ℕ} (t : Fin n → ℤ) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (c q r : ℤ) (hc : ¬ (p:ℤ) ∣ c)
    (h2 : (p:ℤ) ^ 2 * ∑ i, t i ^ 2 = 8 * c * (3 * q) * r)
    (h4 : (p:ℤ) ^ 4 * ∑ i, t i ^ 4 = 24 * c * r ^ 2) : (p:ℤ) ^ 2 ∣ r := by
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.1 hp
  obtain ⟨F, hF⟩ := dvd_sum_pow n t
  have e : 2 * c * (r * (r - p ^ 2 * q)) = p ^ 4 * F := by
    have : (12:ℤ) * (2 * c * (r * (r - p ^ 2 * q))) = 12 * (p ^ 4 * F) := by
      linear_combination (-(p:ℤ)^2) * h2 * (-1) - h4 + (p:ℤ)^4 * hF
    linarith
  have h2c : ¬ (p:ℤ) ∣ 2 * c := by
    intro h
    rcases hpi.dvd_or_dvd h with h | h
    · have : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    · exact hc h
  have cop : IsCoprime ((p:ℤ) ^ 4) (2 * c) :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpi).2 h2c)
  have d1 : (p:ℤ) ^ 4 ∣ r * (r - p ^ 2 * q) := cop.dvd_of_dvd_mul_left ⟨F, e⟩
  have d2 : (p:ℤ) ∣ r := by
    have : (p:ℤ) ∣ r * (r - p ^ 2 * q) := (dvd_pow_self _ (by norm_num)).trans d1
    rcases hpi.dvd_or_dvd this with h | h
    · exact h
    · have h3 : (p:ℤ) ∣ p ^ 2 * q := ⟨p * q, by ring⟩
      simpa using dvd_add h h3
  obtain ⟨s, rfl⟩ := d2
  have hp0 : (p:ℤ) ≠ 0 := hpi.ne_zero
  have d3 : (p:ℤ) ^ 2 ∣ s * (s - p * q) := by
    obtain ⟨y, hy⟩ := d1
    refine ⟨y, mul_left_cancel₀ (pow_ne_zero 2 hp0) ?_⟩
    linear_combination hy
  have d4 : (p:ℤ) ∣ s := by
    have : (p:ℤ) ∣ s * (s - p * q) := (dvd_pow_self _ (by norm_num)).trans d3
    rcases hpi.dvd_or_dvd this with h | h
    · exact h
    · simpa using dvd_add h (dvd_mul_right (p:ℤ) q)
  obtain ⟨y, rfl⟩ := d4
  exact ⟨y, by ring⟩

lemma arith_two {n : ℕ} (t : Fin n → ℤ) (h c q d R : ℤ) (ht : ∀ i, 2 ∣ t i - h)
    (hc : ¬ 2 ∣ c) (hq : q % 8 = 1) (hd : d % 8 = 7) (hn : (n:ℤ) = 8 * c * d)
    (h2 : ∑ i, t i ^ 2 = 8 * c * q * R) (h4 : ∑ i, t i ^ 4 = 24 * c * R ^ 2) :
    4 ∣ R - h ^ 2 := by
  have p2 : Prime (2:ℤ) := Int.prime_two
  rcases Int.even_or_odd h with he | ho
  · have : ∀ i, ∃ s, t i = 2 * s := by
      intro i
      have := ht i
      obtain ⟨a, ha⟩ := he
      exact ⟨t i / 2, by omega⟩
    choose s hs using this
    simp only [hs, mul_pow, ← Finset.mul_sum] at h2 h4
    obtain ⟨F, hF⟩ := dvd_sum_pow n s
    have e1 : 3 * c * R ^ 2 = 2 * ∑ i, s i ^ 4 := by linarith
    have d1 : (2:ℤ) ∣ R := by
      have : (2:ℤ) ∣ 3 * c * R ^ 2 := ⟨_, e1⟩
      rcases p2.dvd_or_dvd this with h | h
      · rcases p2.dvd_or_dvd h with h | h
        · norm_num at h
        · exact absurd h hc
      · exact p2.dvd_of_dvd_pow h
    obtain ⟨r, rfl⟩ := d1
    have e2 : 3 * c * r ^ 2 = 2 * (3 * F + c * q * r) := by linarith
    have d2 : (2:ℤ) ∣ r := by
      have : (2:ℤ) ∣ 3 * c * r ^ 2 := ⟨_, e2⟩
      rcases p2.dvd_or_dvd this with h | h
      · rcases p2.dvd_or_dvd h with h | h
        · norm_num at h
        · exact absurd h hc
      · exact p2.dvd_of_dvd_pow h
    obtain ⟨y, rfl⟩ := d2
    obtain ⟨a, rfl⟩ := he
    exact ⟨y - a ^ 2, by ring⟩
  · have : ∀ i, ∃ s : ℤ, t i ^ 2 = 8 * s + 1 := by
      intro i
      have h1 := ht i
      have : Odd (t i) := by
        obtain ⟨a, ha⟩ := ho
        exact ⟨t i / 2, by omega⟩
      have := Int.sq_mod_four_eq_one_of_odd this
      obtain ⟨a, ha⟩ : Odd (t i) := by assumption
      obtain ⟨b, hb⟩ := Int.even_mul_succ_self a
      exact ⟨b, by rw [ha]; linear_combination 4 * hb⟩
    choose s hs using this
    have e : ∑ i, t i ^ 4 - 2 * ∑ i, t i ^ 2 + n = 64 * ∑ i, s i ^ 2 := by
      have : ∀ i, t i ^ 4 = 64 * s i ^ 2 + 2 * t i ^ 2 - 1 := by
        intro i
        linear_combination (t i ^ 2 + 8 * s i - 1) * hs i
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    rw [h4, h2, hn] at e
    have e2 : c * (3 * R ^ 2 - 2 * q * R + d) = 8 * ∑ i, s i ^ 2 := by linarith
    have cop : IsCoprime ((2:ℤ) ^ 3) c := IsCoprime.pow_left ((Prime.coprime_iff_not_dvd p2).2 hc)
    have d1 : (8:ℤ) ∣ 3 * R ^ 2 - 2 * q * R + d := by
      have := cop.dvd_of_dvd_mul_left (Dvd.intro _ e2.symm : (2:ℤ)^3 ∣ _)
      simpa using this
    have d2 : (8:ℤ) ∣ 3 * R ^ 2 - 2 * R - 1 := by
      obtain ⟨x, hx⟩ := d1
      refine ⟨x + 2 * (q / 8) * R - d / 8 - 1, ?_⟩
      have h1 : q = 8 * (q / 8) + 1 := by omega
      have h3 : d = 8 * (d / 8) + 7 := by omega
      linear_combination hx + 2 * R * h1 - h3
    have d3 : R % 4 = 1 := by
      have h8 : R % 8 = 0 ∨ R % 8 = 1 ∨ R % 8 = 2 ∨ R % 8 = 3 ∨ R % 8 = 4 ∨ R % 8 = 5 ∨
        R % 8 = 6 ∨ R % 8 = 7 := by omega
      obtain ⟨x, hx⟩ : ∃ x, x = R / 8 := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := d2
      rcases h8 with h | h | h | h | h | h | h | h
      all_goals first
        | omega
        | (exfalso
           obtain ⟨z, hz⟩ : ∃ z, z = R % 8 := ⟨_, rfl⟩
           have hR : R = 8 * x + z := by omega
           rw [← hz] at h
           subst h
           rw [hR] at hy
           ring_nf at hy
           omega)
    have := Int.sq_mod_four_eq_one_of_odd ho
    omega

/-! ### Maximal even lattices -/

def IsZ (x : ℝ) : Prop := ∃ z : ℤ, x = z
def IsE (x : ℝ) : Prop := ∃ z : ℤ, x = 2 * z

lemma IsE.z {x : ℝ} (h : IsE x) : IsZ x := by
  obtain ⟨z, rfl⟩ := h; exact ⟨2 * z, by push_cast; ring⟩
lemma IsZ.sub {x y : ℝ} (h : IsZ x) (h' : IsZ y) : IsZ (x - y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'; exact ⟨a - b, by push_cast; ring⟩
lemma IsZ.imul {x : ℝ} (c : ℤ) (h : IsZ x) : IsZ (c * x) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨c * a, by push_cast; ring⟩
lemma IsZ.sum {κ : Type*} (s : Finset κ) (f : κ → ℝ) (h : ∀ i, IsZ (f i)) : IsZ (∑ i ∈ s, f i) := by
  choose g hg using h
  exact ⟨∑ i ∈ s, g i, by push_cast; exact Finset.sum_congr rfl fun i _ => hg i⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bf (D : ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ k, D k * (u k * v k)

lemma bf_comm (D u v : ι → ℝ) : bf D u v = bf D v u :=
  Finset.sum_congr rfl fun k _ => by ring
lemma bf_sub_left (D u v w : ι → ℝ) : bf D (u - v) w = bf D u w - bf D v w := by
  simp only [bf, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp; ring
lemma bf_smul_left (D u w : ι → ℝ) (c : ℝ) : bf D (c • u) w = c * bf D u w := by
  simp only [bf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp; ring
lemma bf_vecMul (D : ι → ℝ) (c : ι → ℝ) (V : Matrix ι ι ℝ) (w : ι → ℝ) :
    bf D (c ᵥ* V) w = ∑ i, c i * bf D (V i) w := by
  simp only [bf, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

lemma bf_det (D : ι → ℝ) (V : Matrix ι ι ℝ) :
    (Matrix.of fun i j => bf D (V i) (V j)).det = V.det ^ 2 * ∏ k, D k := by
  have : (Matrix.of fun i j => bf D (V i) (V j)) = V * Matrix.diagonal D * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, bf]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  ring

structure Good {κ : Type} (D : ι → ℝ) (Z : κ → ι → ℝ) (V : Matrix ι ι ℝ) : Prop where
  int : ∀ i j, IsZ (bf D (V i) (V j))
  even : ∀ i, IsE (bf D (V i) (V i))
  pair : ∀ i k, IsZ (bf D (V i) (Z k))
  nz : V.det ≠ 0

lemma Good.gram {κ : Type} {D : ι → ℝ} {Z : κ → ι → ℝ} {V : Matrix ι ι ℝ} (h : Good D Z V) :
    ∃ B : Matrix ι ι ℤ, (∀ i j, bf D (V i) (V j) = B i j) ∧
      ((B.det : ℤ) : ℝ) = V.det ^ 2 * ∏ k, D k := by
  choose B hB using h.int
  refine ⟨Matrix.of B, hB, ?_⟩
  rw [← bf_det]
  have h1 := (Int.castRingHom ℝ).map_det (Matrix.of B)
  simp only [RingHom.mapMatrix_apply] at h1
  rw [show (((Matrix.of B).det : ℤ) : ℝ) = Int.castRingHom ℝ (Matrix.of B).det from rfl, h1]
  congr 1
  ext i j
  simp [hB]

lemma maximal {κ : Type} (D : ι → ℝ) (hD : ∀ k, D k ≠ 0) (Z : κ → ι → ℝ) (V₀ : Matrix ι ι ℝ)
    (h₀ : Good D Z V₀) :
    ∃ V, Good D Z V ∧ ∀ w, IsE (bf D w w) → (∀ j, IsZ (bf D w (V j))) → (∀ k, IsZ (bf D w (Z k))) →
      ∃ c : ι → ℤ, w = (fun i => (c i : ℝ)) ᵥ* V := by
  classical
  have hP : ∏ k, D k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hD k
  have key : ∀ V, Good D Z V → ∃ m : ℕ, |V.det ^ 2 * ∏ k, D k| = m := by
    intro V hV
    obtain ⟨B, -, hB⟩ := hV.gram
    exact ⟨B.det.natAbs, by rw [← hB, Nat.cast_natAbs, Int.cast_abs]⟩
  have hex : ∃ m : ℕ, ∃ V, Good D Z V ∧ |V.det ^ 2 * ∏ k, D k| = m := by
    obtain ⟨m, hm⟩ := key V₀ h₀; exact ⟨m, V₀, h₀, hm⟩
  obtain ⟨V, hV, hm⟩ := Nat.find_spec hex
  refine ⟨V, hV, fun w hw1 hw2 hw3 => ?_⟩
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hV.nz
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, w = c ᵥ* V :=
    ⟨w ᵥ* V⁻¹, by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hu, Matrix.vecMul_one]⟩
  suffices h : ∀ i, Int.fract (c i) = 0 by
    refine ⟨fun i => ⌊c i⌋, ?_⟩
    rw [hc]; congr 1; ext i
    have := Int.floor_add_fract (c i)
    rw [h i, add_zero] at this
    exact this.symm
  intro j
  by_contra hj
  let w' : ι → ℝ := w - (⌊c j⌋ : ℝ) • V j
  let V' : Matrix ι ι ℝ := V.updateRow j w'
  have e1 : ∀ v, bf D w' v = bf D w v - ⌊c j⌋ * bf D (V j) v := by
    intro v; simp only [w', bf_sub_left, bf_smul_left]
  have hjj : V' j = w' := Matrix.updateRow_self
  have hij : ∀ i, i ≠ j → V' i = V i := fun i h => Matrix.updateRow_ne h
  have i1 : ∀ i, IsZ (bf D w' (V i)) := fun i => by
    rw [e1]; exact (hw2 i).sub ((hV.int j i).imul _)
  have i2 : IsE (bf D w' w') := by
    rw [e1, bf_comm D w w', bf_comm D (V j) w', e1, e1, bf_comm D (V j) w]
    obtain ⟨x, hx⟩ := hw1
    obtain ⟨y, hy⟩ := hV.even j
    obtain ⟨z, hz⟩ := hw2 j
    rw [hx, hy, hz]
    exact ⟨x - ⌊c j⌋ * z + ⌊c j⌋ ^ 2 * y, by push_cast; ring⟩
  have hdet : V'.det = Int.fract (c j) * V.det := by
    have : w' = ∑ k, (if k = j then Int.fract (c j) else c k) • V k := by
      ext l
      simp only [w', hc, vecMul, dotProduct, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      have : ∀ k, (if k = j then Int.fract (c j) else c k) * V k l
          = c k * V k l - if k = j then (⌊c j⌋ : ℝ) * V j l else 0 := by
        intro k
        by_cases h : k = j
        · rw [if_pos h, if_pos h, h, ← Int.self_sub_floor (c j)]; ring
        · simp [h]
      simp only [this, Finset.sum_sub_distrib]
      simp
    simp only [V', this]
    rw [Matrix.det_updateRow_sum]
    simp
  have hG : Good D Z V' := by
    refine ⟨fun a b => ?_, fun a => ?_, fun a k => ?_, ?_⟩
    · by_cases ha : a = j <;> by_cases hb : b = j
      · subst ha; subst hb; rw [hjj]; exact i2.z
      · subst ha; rw [hjj, hij b hb]; exact i1 b
      · subst hb; rw [hjj, hij a ha, bf_comm]; exact i1 a
      · rw [hij a ha, hij b hb]; exact hV.int a b
    · by_cases ha : a = j
      · subst ha; rw [hjj]; exact i2
      · rw [hij a ha]; exact hV.even a
    · by_cases ha : a = j
      · subst ha; rw [hjj, e1]; exact (hw3 k).sub ((hV.pair _ k).imul _)
      · rw [hij a ha]; exact hV.pair a k
    · rw [hdet]; exact mul_ne_zero hj hV.nz
  obtain ⟨m, hm'⟩ := key V' hG
  have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨V', hG, hm'⟩
  have hle' : ((Nat.find hex : ℕ) : ℝ) ≤ m := by exact_mod_cast hle
  rw [← hm, ← hm', hdet] at hle'
  have hpos : 0 < |V.det ^ 2 * ∏ k, D k| := abs_pos.2 (mul_ne_zero (pow_ne_zero 2 hV.nz) hP)
  have e2 : |(Int.fract (c j) * V.det) ^ 2 * ∏ k, D k|
      = Int.fract (c j) ^ 2 * |V.det ^ 2 * ∏ k, D k| := by
    rw [mul_pow, mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg (Int.fract (c j)))]
  rw [e2] at hle'
  have f0 := Int.fract_nonneg (c j)
  have f1 := Int.fract_lt_one (c j)
  have : Int.fract (c j) ^ 2 < 1 := by nlinarith
  nlinarith

/-- The norm of an integral combination of vectors of an even lattice is even. -/
lemma comb_even (B : Matrix ι ι ℤ) (hs : ∀ i j, B i j = B j i) (he : ∀ i, 2 ∣ B i i) (c : ι → ℤ) :
    2 ∣ ∑ i, c i * ∑ j, B i j * c j := by
  have key : ∀ s : Finset ι, (2:ℤ) ∣ ∑ i ∈ s, c i * ∑ j ∈ s, B i j * c j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp only [Finset.sum_insert ha, mul_add, Finset.sum_add_distrib]
      have : ∑ i ∈ s, c i * (B i a * c a) = c a * ∑ j ∈ s, B a j * c j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hs i a]; ring
      rw [this]
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := he a
      rw [hx, hy]
      exact ⟨c a * y * c a + c a * ∑ j ∈ s, B a j * c j + x, by ring⟩
  exact key Finset.univ

/-- In a maximal even lattice, a prime `p` cannot divide the determinant as soon as every dual
vector `w` with `p • w` in the lattice has even norm. -/
lemma not_dvd_det {κ : Type} (D : ι → ℝ) (hD : ∀ k, D k ≠ 0) (Z : κ → ι → ℝ) (V : Matrix ι ι ℝ)
    (hZe : ∀ k, IsE (bf D (Z k) (Z k))) (hZi : ∀ k l, IsZ (bf D (Z k) (Z l)))
    (hV : Good D Z V)
    (hmax : ∀ w, IsE (bf D w w) → (∀ j, IsZ (bf D w (V j))) → (∀ k, IsZ (bf D w (Z k))) →
      ∃ c : ι → ℤ, w = (fun i => (c i : ℝ)) ᵥ* V)
    (B : Matrix ι ι ℤ) (hB : ∀ i j, bf D (V i) (V j) = B i j)
    (hs : ∀ i j, B i j = B j i) (he : ∀ i, 2 ∣ B i i)
    (p : ℕ) (hp : p.Prime)
    (hw : ∀ w, (∀ k, IsZ (bf D w (Z k))) → (∃ E : ℤ, (p:ℝ) ^ 2 * bf D w w = 2 * E) →
      IsE (bf D w w)) :
    ¬ (p:ℤ) ∣ B.det := by
  intro hdvd
  haveI := Fact.mk hp
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hV.nz
  have hdet : (B.map (Int.castRingHom (ZMod p))).det = 0 := by
    have h1 := (Int.castRingHom (ZMod p)).map_det B
    simp only [RingHom.mapMatrix_apply] at h1
    rw [← h1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let c : ι → ℤ := fun i => ((v i).val : ℤ)
  have hcv : ∀ i, ((c i : ℤ) : ZMod p) = v i := by
    intro i; simp [c]
  have hBc : ∀ i, ∃ y : ℤ, ∑ j, B i j * c j = p * y := by
    intro i
    have h := congrFun hv i
    simp only [mulVec, dotProduct, Matrix.map_apply] at h
    have : ((∑ j, B i j * c j : ℤ) : ZMod p) = 0 := by
      push_cast
      simp only [hcv]
      simpa using h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 this
  choose y hy using hBc
  let w : ι → ℝ := (fun i => (c i : ℝ) / p) ᵥ* V
  have w1 : ∀ j, bf D w (V j) = y j := by
    intro j
    simp only [w, bf_vecMul, hB]
    have h2 : ((∑ i, B j i * c i : ℤ) : ℝ) = ((p * y j : ℤ) : ℝ) := by rw [hy]
    push_cast at h2
    have : ∀ i, (c i : ℝ) / p * B i j = (1 / p) * (B j i * c i) := by
      intro i; rw [hs i j]; ring
    simp only [this, ← Finset.mul_sum, h2]
    field_simp
  have hZspan : ∀ k, ∃ e : ι → ℤ, Z k = (fun i => (e i : ℝ)) ᵥ* V := by
    intro k
    exact hmax (Z k) (hZe k) (fun j => by rw [bf_comm]; exact hV.pair j k) (hZi k)
  have w2 : ∀ k, IsZ (bf D w (Z k)) := by
    intro k
    obtain ⟨e, he⟩ := hZspan k
    rw [he, bf_comm, bf_vecMul]
    refine IsZ.sum _ _ fun i => IsZ.imul _ ?_
    rw [bf_comm, w1]; exact ⟨_, rfl⟩
  have w3 : ∃ E : ℤ, (p:ℝ) ^ 2 * bf D w w = 2 * E := by
    obtain ⟨E, hE⟩ := comb_even B hs he c
    refine ⟨E, ?_⟩
    have h1 : bf D w w = ∑ i, (c i : ℝ) / p * y i := by
      conv_lhs => rw [show w = (fun i => (c i : ℝ) / p) ᵥ* V from rfl, bf_vecMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bf_comm, w1]
    simp only [hy] at hE
    have hE' : ((∑ i, c i * (p * y i) : ℤ) : ℝ) = ((2 * E : ℤ) : ℝ) := by rw [hE]
    push_cast at hE'
    rw [h1, ← hE', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  obtain ⟨e, he'⟩ := hmax w (hw w w2 w3) (fun j => ⟨_, w1 j⟩) w2
  have hinj : (fun i => (c i : ℝ) / p) = fun i => (e i : ℝ) := by
    have := congrArg (fun x => x ᵥ* V⁻¹) he'
    simpa only [w, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V hu, Matrix.vecMul_one] using this
  apply hv0
  ext i
  have h1 : (c i : ℝ) / p = e i := congrFun hinj i
  have h2 : (c i : ℝ) = p * e i := by
    field_simp at h1; linarith
  have h3 : c i = p * e i := by exact_mod_cast h2
  rw [← hcv i, h3]; simp

/-- A spanning family contains a basis. -/
lemma exists_sub {κ : Type} (Z : κ → ι → ℝ) (h : Submodule.span ℝ (Set.range Z) = ⊤) :
    ∃ g : ι → κ, (Matrix.of fun i => Z (g i)).det ≠ 0 := by
  let b := Module.Basis.ofSpan (K := ℝ) (s := Set.range Z) h.ge
  let e := b.indexEquiv (Pi.basisFun ℝ ι)
  have hb : ∀ i, ∃ k, Z k = b (e.symm i) := by
    intro i
    exact Module.Basis.ofSpan_subset h.ge ⟨e.symm i, rfl⟩
  choose g hg using hb
  refine ⟨g, ?_⟩
  have li : LinearIndependent ℝ fun i => Z (g i) := by
    simp only [hg]
    exact b.linearIndependent.comp _ e.symm.injective
  have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun i => Z (g i))).1 li
  exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

end

/-! ### The exclusion -/

noncomputable def DD (d : ℕ) (q : ℝ) : Fin d ⊕ Unit → ℝ := Sum.elim (fun _ => q / 2) (fun _ => -2)

lemma bf_DD {d : ℕ} (q : ℝ) (u v : Fin d ⊕ Unit → ℝ) :
    bf (DD d q) u v = q / 2 * ((fun k => u (Sum.inl k)) ⬝ᵥ (fun k => v (Sum.inl k)))
      - 2 * (u (Sum.inr ()) * v (Sum.inr ())) := by
  simp [bf, DD, dotProduct, Finset.mul_sum, sub_eq_add_neg]

noncomputable def ZZ {d n : ℕ} (X : Fin n → Fin d → ℝ) : Fin n ⊕ Fin n → Fin d ⊕ Unit → ℝ :=
  Sum.elim (fun i => Sum.elim (X i) (fun _ => 1 / 2)) (fun i => Sum.elim (-X i) (fun _ => 1 / 2))

lemma bf_Z1 {d n : ℕ} (q : ℝ) (X : Fin n → Fin d → ℝ) (u : Fin d ⊕ Unit → ℝ) (i : Fin n) :
    bf (DD d q) u (ZZ X (Sum.inl i))
      = q / 2 * (X i ⬝ᵥ (fun k => u (Sum.inl k))) - u (Sum.inr ()) := by
  rw [bf_DD, dotProduct_comm]; simp [ZZ]; ring

lemma bf_Z2 {d n : ℕ} (q : ℝ) (X : Fin n → Fin d → ℝ) (u : Fin d ⊕ Unit → ℝ) (i : Fin n) :
    bf (DD d q) u (ZZ X (Sum.inr i))
      = - (q / 2 * (X i ⬝ᵥ (fun k => u (Sum.inl k)))) - u (Sum.inr ()) := by
  rw [bf_DD, dotProduct_comm]
  have : (fun k => ZZ X (Sum.inr i) (Sum.inl k)) = - X i := by ext k; simp [ZZ]
  rw [this, neg_dotProduct]; simp [ZZ]; ring

lemma exclude (b d q n : ℕ) (hb : Odd b) (hbp : ∀ p, p.Prime → p % 4 = 3 → ¬ p ∣ b)
    (hq : q = 8 * b ^ 2 + 1) (hd : d + 2 = q ^ 2) (hn : n = d * (d + 1) / 2) (a : ℝ)
    (hr : GerzonDimensions_Realizes d n a) : False := by
  have hb0 : 0 < b := hb.pos
  have hq9 : 9 ≤ q := by have : 0 < b ^ 2 := by positivity
                         omega
  have hd7 : 7 ≤ d := by nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = b ^ 2 * (4 * b ^ 2 + 1) := ⟨_, rfl⟩
  have hd1 : d + 1 = 16 * c := by
    have : d + 2 = 16 * c + 1 := by rw [hd, hq, hc]; ring
    omega
  have hn2 : n * 2 = d * (d + 1) := by
    rw [hn]; exact Nat.div_mul_cancel (Nat.even_mul_succ_self d).two_dvd
  have hn8 : n = 8 * c * d := by
    have : n * 2 = (8 * c * d) * 2 := by rw [hn2, hd1]; ring
    omega
  obtain ⟨h0, h1, X, hx, ha, ha2⟩ := unpack hr
  obtain ⟨a2, fr, s2, s4⟩ := tight (by omega) hn X a h1 hx ha2
  have hqr : (9:ℝ) ≤ q := by exact_mod_cast hq9
  have hdr : (d:ℝ) + 2 = q ^ 2 := by exact_mod_cast hd
  have hd1r : (d:ℝ) + 1 = 16 * c := by exact_mod_cast hd1
  have hqa : q * a = 1 := by
    have h : (q * a) ^ 2 = 1 := by rw [mul_pow, ← hdr]; linarith
    have h' : (0:ℝ) ≤ q * a := by positivity
    nlinarith
  -- 3 divides q
  obtain ⟨q', hq'⟩ : ∃ q', q = 3 * q' := by
    have h3 := hbp 3 Nat.prime_three (by norm_num)
    have : b ^ 2 % 3 = 1 := by
      have : b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases this with h | h <;> simp [Nat.pow_mod, h]
    exact ⟨q / 3, by omega⟩
  have hcp : ∀ p, p.Prime → p % 4 = 3 → ¬ p ∣ c := by
    intro p hp hp4 h
    rw [hc] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hbp p hp hp4 (hp.dvd_of_dvd_pow h)
    · haveI := Fact.mk hp
      have h2 : ((4 * b ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
      push_cast at h2
      have : IsSquare (-1 : ZMod p) := ⟨2 * b, by linear_combination -h2⟩
      exact ZMod.exists_sq_eq_neg_one_iff.1 this hp4
  have hc2 : ¬ 2 ∣ c := by
    intro h
    rw [hc] at h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
    · have := Nat.prime_two.dvd_of_dvd_pow h
      obtain ⟨x, hx⟩ := hb; omega
    · omega
  let D := DD d (q:ℝ)
  let Z := ZZ X
  have hD : ∀ k, D k ≠ 0 := by
    rintro (k | k)
    · simp [D, DD]; omega
    · simp [D, DD]
  have hZe : ∀ k, IsE (bf D (Z k) (Z k)) := by
    have hh : ((q:ℝ) - 1) / 2 = 2 * ((2 * b ^ 2 : ℤ) : ℝ) := by rw [hq]; push_cast; ring
    rintro (i | i)
    · refine ⟨2 * b ^ 2, ?_⟩
      rw [← hh]
      simp only [D, Z, bf_Z1]
      have : (fun k => ZZ X (Sum.inl i) (Sum.inl k)) = X i := by ext k; simp [ZZ]
      rw [this, hx]; simp [ZZ]; ring
    · refine ⟨2 * b ^ 2, ?_⟩
      rw [← hh]
      simp only [D, Z, bf_Z2]
      have : (fun k => ZZ X (Sum.inr i) (Sum.inl k)) = - X i := by ext k; simp [ZZ]
      rw [this, dotProduct_neg, hx]; simp [ZZ]; ring
  have hXX : ∀ i j, ∃ z : ℤ, (q:ℝ) / 2 * (X i ⬝ᵥ X j) = z + 1 / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨4 * b ^ 2, by rw [hx, hq]; push_cast; ring⟩
    · have h3 := ha i j hij
      rcases abs_choice (X i ⬝ᵥ X j) with h4 | h4 <;> rw [h4] at h3
      · exact ⟨0, by rw [h3]; push_cast; linarith⟩
      · refine ⟨-1, ?_⟩
        have : X i ⬝ᵥ X j = -a := by linarith
        rw [this]; push_cast; linarith
  have hZi : ∀ k l, IsZ (bf D (Z k) (Z l)) := by
    rintro (i | i) (j | j)
    · obtain ⟨z, hz⟩ := hXX j i
      refine ⟨z, ?_⟩
      simp only [D, Z, bf_Z1]
      have : (fun k => ZZ X (Sum.inl i) (Sum.inl k)) = X i := by ext k; simp [ZZ]
      rw [this, hz]; simp [ZZ]
    · obtain ⟨z, hz⟩ := hXX j i
      refine ⟨-z - 1, ?_⟩
      simp only [D, Z, bf_Z2]
      have : (fun k => ZZ X (Sum.inl i) (Sum.inl k)) = X i := by ext k; simp [ZZ]
      rw [this, hz]; simp [ZZ]; ring
    · obtain ⟨z, hz⟩ := hXX j i
      refine ⟨-z - 1, ?_⟩
      simp only [D, Z, bf_Z1]
      have : (fun k => ZZ X (Sum.inr i) (Sum.inl k)) = - X i := by ext k; simp [ZZ]
      rw [this, dotProduct_neg, mul_neg, hz]; simp [ZZ]; ring
    · obtain ⟨z, hz⟩ := hXX j i
      refine ⟨z, ?_⟩
      simp only [D, Z, bf_Z2]
      have : (fun k => ZZ X (Sum.inr i) (Sum.inl k)) = - X i := by ext k; simp [ZZ]
      rw [this, dotProduct_neg, mul_neg, hz]; simp [ZZ]
  have hnpos : 0 < n := by
    have : 0 < c := by omega
    rw [hn8]; positivity
  let i0 : Fin n := ⟨0, hnpos⟩
  have hspan : Submodule.span ℝ (Set.range Z) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have m1 : ∀ k, Z k ∈ Submodule.span ℝ (Set.range Z) := fun k =>
      Submodule.subset_span ⟨k, rfl⟩
    have hw : w = ∑ i, ((X i ⬝ᵥ (fun k => w (Sum.inl k))) / ((d:ℝ) + 1)) •
        (Z (Sum.inl i) - Z (Sum.inr i))
        + w (Sum.inr ()) • (Z (Sum.inl i0) + Z (Sum.inr i0)) := by
      ext (k | k)
      · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have e1 : ∀ i, Z (Sum.inl i) (Sum.inl k) = X i k := fun i => by simp [Z, ZZ]
        have e2 : ∀ i, Z (Sum.inr i) (Sum.inl k) = - X i k := fun i => by simp [Z, ZZ]
        simp only [e1, e2]
        have e3 : ∀ i, (X i ⬝ᵥ fun k => w (Sum.inl k)) / ((d:ℝ) + 1) * (X i k - -X i k)
            = ∑ l, 2 / ((d:ℝ) + 1) * w (Sum.inl l) * (X i l * X i k) := by
          intro i
          simp only [dotProduct, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        simp only [e3]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, fr]
        simp
        have : (d:ℝ) + 1 ≠ 0 := by positivity
        field_simp
      · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        simp [Z, ZZ]
        norm_num
    rw [hw]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.sub_mem _ (m1 _) (m1 _))) (Submodule.smul_mem _ _ (Submodule.add_mem _ (m1 _) (m1 _)))
  obtain ⟨g, hg⟩ := exists_sub Z hspan
  obtain ⟨V, hV, hmax⟩ := maximal D hD Z (Matrix.of fun i => Z (g i))
    ⟨fun i j => hZi _ _, fun i => hZe _, fun i k => hZi _ _, hg⟩
  obtain ⟨B, hB, hBdet⟩ := hV.gram
  have hBs : ∀ i j, B i j = B j i := by
    intro i j
    have : (B i j : ℝ) = B j i := by rw [← hB, ← hB, bf_comm]
    exact_mod_cast this
  have hBe : ∀ i, 2 ∣ B i i := by
    intro i
    obtain ⟨z, hz⟩ := hV.even i
    rw [hB] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  have hprime : ∀ p : ℕ, p.Prime → (p = 2 ∨ p % 4 = 3) → ¬ (p:ℤ) ∣ B.det := by
    intro p hp hp4
    refine not_dvd_det D hD Z V hZe hZi hV hmax B hB hBs hBe p hp ?_
    rintro w hw ⟨E, hE⟩
    choose A1 hA1 using fun i => hw (Sum.inl i)
    choose A2 hA2 using fun i => hw (Sum.inr i)
    simp only [D, Z, bf_Z1] at hA1
    simp only [D, Z, bf_Z2] at hA2
    obtain ⟨u, hu⟩ : ∃ u : Fin d → ℝ, u = fun k => w (Sum.inl k) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = w (Sum.inr ()) := ⟨_, rfl⟩
    have hww : bf D w w = q / 2 * (u ⬝ᵥ u) - 2 * (s * s) := by rw [bf_DD, hu, hs]
    rw [hww] at hE ⊢
    simp only [← hu, ← hs] at hA1 hA2
    obtain ⟨t, ht⟩ : ∃ t : Fin n → ℤ, t = fun i => A1 i - A2 i := ⟨_, rfl⟩
    have htr : ∀ i, (t i : ℝ) = q * (X i ⬝ᵥ u) := by
      intro i; rw [ht]; push_cast; rw [← hA1, ← hA2]; ring
    obtain ⟨h, hh⟩ : ∃ h : ℤ, h = A1 i0 + A2 i0 := ⟨_, rfl⟩
    have hhr : (h : ℝ) = - 2 * s := by
      rw [hh]; push_cast; rw [← hA1, ← hA2]; ring
    have hth : ∀ i, 2 ∣ t i - h := by
      intro i
      have : ((A1 i + A2 i : ℤ) : ℝ) = h := by
        rw [hhr]; push_cast; rw [← hA1, ← hA2]; ring
      have : A1 i + A2 i = h := by exact_mod_cast this
      refine ⟨- A2 i, ?_⟩
      rw [ht, ← this]; ring
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = q * (u ⬝ᵥ u) := ⟨_, rfl⟩
    have T2 : ∑ i, (t i : ℝ) ^ 2 = 8 * c * q * R := by
      simp only [htr, mul_pow, ← Finset.mul_sum, s2, hd1r, hR]; ring
    have T4 : ∑ i, (t i : ℝ) ^ 4 = 24 * c * R ^ 2 := by
      have h := s4 u
      rw [← Finset.sum_mul, hdr, hd1r] at h
      have hq2 : (q:ℝ) ^ 2 ≠ 0 := by positivity
      simp only [htr, mul_pow, ← Finset.mul_sum, hR]
      linear_combination (q:ℝ) ^ 2 * h
    have hE2 : (p:ℝ) ^ 2 * (R - h ^ 2) = 4 * E := by
      rw [hhr, hR]; linear_combination 2 * hE
    -- it suffices that R is an integer congruent to h ^ 2 mod 4
    suffices hfin : ∃ y : ℤ, R = y ∧ 4 ∣ y - h ^ 2 by
      obtain ⟨y, hy, z, hz⟩ := hfin
      refine ⟨z, ?_⟩
      have hz' : (y:ℝ) - h ^ 2 = 4 * z := by exact_mod_cast hz
      have : q / 2 * (u ⬝ᵥ u) - 2 * (s * s) = (R - h ^ 2) / 2 := by rw [hhr, hR]; ring
      rw [this, hy, hz']; ring
    rcases eq_or_ne p 2 with rfl | hp2
    · have hRy : R = ((E + h ^ 2 : ℤ) : ℝ) := by push_cast at hE2 ⊢; linarith
      refine ⟨_, hRy, ?_⟩
      rw [hRy] at T2 T4
      refine arith_two t h c q d _ hth (by exact_mod_cast hc2) ?_ ?_ (by exact_mod_cast hn8)
        (by exact_mod_cast T2) (by exact_mod_cast T4)
      · rw [hq]; push_cast; omega
      · have : ((d:ℤ) + 1) = 16 * c := by exact_mod_cast hd1
        omega
    · have hp3 : p % 4 = 3 := hp4.resolve_left hp2
      obtain ⟨r, hr⟩ : ∃ r : ℤ, r = 4 * E + p ^ 2 * h ^ 2 := ⟨_, rfl⟩
      have hrR : (r:ℝ) = p ^ 2 * R := by rw [hr]; push_cast; linear_combination -hE2
      have hdiv := arith_odd t p hp hp2 c q' r (by exact_mod_cast hcp p hp hp3)
        (by
          have : ((p:ℝ) ^ 2 * ∑ i, (t i:ℝ) ^ 2) = 8 * c * (3 * q') * r := by
            rw [T2, hrR, hq']; push_cast; ring
          exact_mod_cast this)
        (by
          have : ((p:ℝ) ^ 4 * ∑ i, (t i:ℝ) ^ 4) = 24 * c * r ^ 2 := by
            rw [T4, hrR]; ring
          exact_mod_cast this)
      obtain ⟨y, hy⟩ := hdiv
      have hp0 : (p:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
      refine ⟨y, ?_, ?_⟩
      · apply mul_left_cancel₀ hp0
        rw [← hrR, hy]; push_cast; ring
      · have h1 : (p:ℤ) ^ 2 * (y - h ^ 2) = 4 * E := by rw [mul_sub, ← hy, hr]; ring
        have h2 : IsCoprime (4:ℤ) ((p:ℤ) ^ 2) := by
          have : Nat.Coprime 4 (p ^ 2) := by
            apply Nat.Coprime.pow_right
            rw [show 4 = 2 ^ 2 by norm_num]
            apply Nat.Coprime.pow_left
            exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
          have := Nat.isCoprime_iff_coprime.2 this
          simpa using this
        exact h2.dvd_of_dvd_mul_left ⟨E, h1⟩
  have hneg : B.det < 0 := by
    have : ((B.det : ℤ) : ℝ) < 0 := by
      rw [hBdet]
      have h1 : 0 < V.det ^ 2 := by have := hV.nz; positivity
      have h2 : ∏ k, D k = (q / 2 : ℝ) ^ d * (-2) := by simp [D, DD, div_pow]
      rw [h2]
      have : (0:ℝ) < (q / 2) ^ d := by positivity
      nlinarith [mul_pos h1 this]
    exact_mod_cast this
  have hmod : B.det.natAbs % 4 = 1 := by
    refine mod_four (by omega) fun p hp hpd => ?_
    have h1 : (p:ℤ) ∣ B.det := Int.natCast_dvd.2 hpd
    by_contra h4
    refine hprime p hp ?_ h1
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · right; omega
  have := even_det_int (ι := Fin d ⊕ Unit) (8 * c)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    ⟨4 * c, by ring⟩ B hBs hBe
  omega

open GerzonDimensions

theorem solution :
    Set.Infinite {q : ℕ | 3 ≤ q ∧ Odd q ∧
      let d := q ^ 2 - 2
      ¬ ∃ a : ℝ, Realizes d (d * (d + 1) / 2) a} := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 8 * (5 ^ j) ^ 2 + 1) ?_ ?_
  · intro i j hij
    simp only [Nat.add_right_cancel_iff] at hij
    have h1 : (5 ^ i) ^ 2 = (5 ^ j) ^ 2 := by omega
    have h2 : 5 ^ i = 5 ^ j := Nat.pow_left_injective (n := 2) (by norm_num) h1
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 5) h2
  · intro j
    have hpos : 0 < (5 ^ j) ^ 2 := by positivity
    refine ⟨by omega, ⟨4 * (5 ^ j) ^ 2, by ring⟩, ?_⟩
    intro d
    rintro ⟨a, ha⟩
    refine exclude (5 ^ j) _ _ _ (Odd.pow (by decide)) ?_ rfl ?_ rfl a ha
    · intro p hp hp4 h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 (hp.dvd_of_dvd_pow h)
      omega
    · have h9 : 2 ≤ 8 * (5 ^ j) ^ 2 + 1 := by omega
      have := h9.trans (Nat.le_self_pow two_ne_zero _)
      change (8 * (5 ^ j) ^ 2 + 1) ^ 2 - 2 + 2 = _
      omega
