import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_FourierSampling


open QAlgorithms QCopyMono

namespace Four

variable {n : ℕ}

theorem flip_flip (x : Qubits n) (i : Fin n) : QCopyMono.flip (QCopyMono.flip x i) i = x := by
  ext j; by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, h]

theorem flip_same (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

theorem flip_ne (x : Qubits n) {i j : Fin n} (h : j ≠ i) : QCopyMono.flip x i j = x j := by
  simp [QCopyMono.flip, h]

theorem sum_flip {M : Type*} [AddCommMonoid M] (i : Fin n) (φ : Qubits n → M) :
    ∑ x, φ (QCopyMono.flip x i) = ∑ x, φ x :=
  Fintype.sum_equiv ⟨fun x => QCopyMono.flip x i, fun x => QCopyMono.flip x i,
    fun x => flip_flip x i, fun x => flip_flip x i⟩ _ _ (fun _ => rfl)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by rw [sq, sgn_mul_self]
theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]
theorem sgn_add (a b : Bool) : sgn (a + b) = sgn a * sgn b := by
  have h : a + b = xor a b := rfl
  rw [h]; cases a <;> cases b <;> simp [sgn]
theorem sgn_zero : sgn (0 : Bool) = 1 := rfl
theorem sgn_sum {ι : Type*} (s : Finset ι) (a : ι → Bool) :
    sgn (∑ i ∈ s, a i) = ∏ i ∈ s, sgn (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, sgn_add, ih]

/-- characters -/
noncomputable def chi (S : Finset (Fin n)) (x : Qubits n) : ℝ := ∏ i ∈ S, sgn (x i)

theorem chi_flip (S : Finset (Fin n)) (x : Qubits n) (i : Fin n) :
    chi S (QCopyMono.flip x i) = (if i ∈ S then -1 else 1) * chi S x := by
  unfold chi
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ h, ← Finset.mul_prod_erase S (fun i => sgn (x i)) h, flip_same,
      sgn_not]
    rw [Finset.prod_congr rfl (g := fun i => sgn (x i))]
    · ring
    · intro j hj; rw [flip_ne _ (Finset.ne_of_mem_erase hj)]
  · rw [one_mul]
    apply Finset.prod_congr rfl
    intro j hj; rw [flip_ne]; rintro rfl; exact h hj

theorem sum_chi_chi (x y : Qubits n) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then 2 ^ n else 0 := by
  have h : ∑ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (1 + sgn (x i) * sgn (y i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    rw [chi, chi, Finset.prod_mul_distrib]
  rw [h]
  split_ifs with hxy
  · subst hxy
    simp only [sgn_mul_self]
    simp; norm_num
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    revert hi
    cases x i <;> cases y i <;> simp [sgn]

/-- general coefficient -/
noncomputable def co (h : Qubits n → ℝ) (S : Finset (Fin n)) : ℝ := (∑ x, h x * chi S x) / 2 ^ n

theorem fc_eq (f : Qubits n → Bool) (S) : fourierCoeff f S = co (fun x => sgn (f x)) S := rfl

theorem parseval (h : Qubits n → ℝ) : ∑ S, co h S ^ 2 = (∑ x, h x ^ 2) / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ∀ S, co h S ^ 2 = (∑ x, ∑ y, h x * h y * (chi S x * chi S y)) / (2 ^ n * 2 ^ n) := by
    intro S
    rw [co, div_pow, sq, sq, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  simp only [this]
  rw [← Finset.sum_div, Finset.sum_comm]
  have h3 : ∀ x : Qubits n, ∑ S : Finset (Fin n), ∑ y, h x * h y * (chi S x * chi S y) =
      h x ^ 2 * 2 ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_chi_chi]
    simp [sq]
  simp only [h3]
  rw [← Finset.sum_mul]
  field_simp

theorem parseval_one (f : Qubits n → Bool) : ∑ S, fourierCoeff f S ^ 2 = 1 := by
  simp only [fc_eq, parseval, sgn_sq]
  simp

theorem co_flip (f : Qubits n → Bool) (i : Fin n) (S) :
    co (fun x => (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2) S =
      if i ∈ S then fourierCoeff f S else 0 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : ∑ x, sgn (f (QCopyMono.flip x i)) * chi S x =
      (if i ∈ S then -1 else 1) * ∑ x, sgn (f x) * chi S x := by
    rw [← sum_flip i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [flip_flip, chi_flip]; ring
  have h3 : ∑ x, (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2 * chi S x =
      (∑ x, sgn (f x) * chi S x - ∑ x, sgn (f (QCopyMono.flip x i)) * chi S x) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [co, h3, h1, fc_eq, co]
  split_ifs
  · ring
  · simp

theorem inf_eq (f : Qubits n → Bool) (i : Fin n) :
    ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) / 2 ^ n =
      ∑ S, if i ∈ S then fourierCoeff f S ^ 2 else 0 := by
  have h := parseval (fun x => (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2)
  simp only [co_flip] at h
  rw [Finset.card_filter]
  push_cast
  refine Eq.trans ?_ (h.symm.trans ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    generalize f x = a; generalize f (QCopyMono.flip x i) = b
    cases a <;> cases b <;> simp [sgn] <;> norm_num
  · apply Finset.sum_congr rfl
    intro S _; split_ifs <;> simp

theorem influence_eq (f : Qubits n → Bool) :
    influence f = ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2 := by
  unfold influence
  simp only [inf_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp

theorem influence_nonneg (f : Qubits n → Bool) : 0 ≤ influence f := by
  unfold influence; positivity

/-- the Cauchy–Schwarz bound on the level one weight -/
theorem level_one (f : Qubits n → Bool) :
    |∑ i : Fin n, fourierCoeff f {i}| ≤ Real.sqrt n := by
  have h1 : (∑ i : Fin n, fourierCoeff f {i}) ^ 2 ≤ n := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => fourierCoeff f {i})
    have h2 : ∑ i : Fin n, fourierCoeff f {i} ^ 2 ≤ 1 := by
      rw [← parseval_one f]
      have h3 : ∑ S ∈ Finset.univ.map ⟨fun i : Fin n => ({i} : Finset (Fin n)), Finset.singleton_injective⟩,
          fourierCoeff f S ^ 2 = ∑ i : Fin n, fourierCoeff f {i} ^ 2 := by
        rw [Finset.sum_map]; rfl
      rw [← h3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  exact Real.abs_le_sqrt h1

/-- signed level one: `∑ ĝ({i}) = I[f] - 2 ∑ (violations)` -/
theorem level_one_eq (f : Qubits n → Bool) :
    influence f - ∑ i : Fin n, fourierCoeff f {i} = 2 * ((Finset.univ.filter
      fun p : Qubits n × Fin n =>
      (p.1 p.2 = false ∧ f p.1 = true ∧ f (QCopyMono.flip p.1 p.2) = false) ∨
        (p.1 p.2 = true ∧ f p.1 = false ∧ f (QCopyMono.flip p.1 p.2) = true)).card : ℝ) / 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  push_cast
  rw [influence, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : fourierCoeff f {i} = (∑ x, (sgn (f x) - sgn (f (QCopyMono.flip x i))) / 2 * sgn (x i)) / 2 ^ n := by
    have := co_flip f i {i}
    simp only [Finset.mem_singleton, if_true] at this
    rw [← this, co]
    simp [chi]
  rw [h1, Finset.card_filter, ← sub_div]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  generalize f x = a; generalize f (QCopyMono.flip x i) = b; generalize x i = c
  cases a <;> cases b <;> cases c <;> simp [sgn] <;> norm_num

end Four


open QAlgorithms QCopyMono Matrix

namespace Four

variable {n : ℕ}

theorem normSq_real (r : ℝ) : Complex.normSq (r : ℂ) = r ^ 2 := by
  rw [Complex.normSq_ofReal, sq]

theorem comp_eq (f : Qubits n → Bool) (a : X n) :
    compProb f a = if a.2 = f a.1 then 1 / 2 ^ n else 0 := by
  unfold compProb fnState
  split_ifs
  · rw [normSq_real, inv_pow, Real.sq_sqrt (by positivity), one_div]
  · simp

theorem sum_comp (f : Qubits n → Bool) (W : X n → ℝ) :
    ∑ a, compProb f a * W a = (∑ x, W (x, f x)) / 2 ^ n := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [comp_eq]
  rw [Finset.sum_eq_single (f x)]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

theorem had_eq (f : Qubits n → Bool) (s : Qubits n) (b : Bool) :
    (hadMat n *ᵥ fnState f) (s, b) =
      (((Real.sqrt (2 ^ (n + 1)))⁻¹ * (Real.sqrt (2 ^ n))⁻¹ *
        ∑ x, chi (outSet s) x * sgn (b && f x) : ℝ) : ℂ) := by
  have hchi : ∀ x, sgn (dotBits s x) = chi (outSet s) x := by
    intro x
    unfold dotBits
    rw [sgn_sum, chi, outSet, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases s i <;> cases x i <;> simp [sgn]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp only [hadMat, fnState, if_true, sgn_add, hchi]
    push_cast; ring
  · intro c _ hc; simp [fnState, hc]
  · simp

theorem had_const : ((Real.sqrt (2 ^ (n + 1)))⁻¹ * (Real.sqrt (2 ^ n))⁻¹) ^ 2 =
    1 / (2 * (2 ^ n) ^ 2) := by
  rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    pow_succ]
  field_simp

theorem fp_true (f : Qubits n → Bool) (s : Qubits n) :
    fourierProb f (s, true) = fourierCoeff f (outSet s) ^ 2 / 2 := by
  unfold fourierProb
  rw [had_eq, normSq_real, mul_pow, had_const]
  simp only [Bool.true_and, QCopyMono.fourierCoeff]
  rw [div_pow]
  have : ∑ x, chi (outSet s) x * sgn (f x) = ∑ x, sgn (f x) * ∏ i ∈ outSet s, sgn (x i) := by
    apply Finset.sum_congr rfl; intro x _; rw [chi]; ring
  rw [this]; field_simp

theorem sum_outSet {M : Type*} [AddCommMonoid M] (F : Finset (Fin n) → M) :
    ∑ s : Qubits n, F (outSet s) = ∑ S, F S := by
  classical
  refine Fintype.sum_equiv ⟨outSet, fun S i => decide (i ∈ S), ?_, ?_⟩ _ _ (fun _ => rfl)
  · intro s; ext i; simp [outSet]
  · intro S; ext i; simp [outSet]

theorem fp_true_sum (f : Qubits n → Bool) : ∑ s : Qubits n, fourierProb f (s, true) = 1 / 2 := by
  simp only [fp_true]
  rw [← Finset.sum_div, sum_outSet (fun S => fourierCoeff f S ^ 2), parseval_one]

theorem fp_false_sum (f : Qubits n → Bool) : ∑ s : Qubits n, fourierProb f (s, false) = 1 / 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h := parseval_one (fun _ : Qubits n => false)
  have : ∀ s : Qubits n, fourierProb f (s, false) =
      fourierCoeff (fun _ : Qubits n => false) (outSet s) ^ 2 / 2 := by
    intro s
    rw [← fp_true]
    unfold fourierProb
    rw [had_eq, had_eq]
    simp
  simp only [this]
  rw [← Finset.sum_div, sum_outSet (fun S => fourierCoeff (fun _ : Qubits n => false) S ^ 2), h]

theorem fp_total (f : Qubits n → Bool) : ∑ a, fourierProb f a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, fp_true_sum, fp_false_sum]
  norm_num

theorem comp_total (f : Qubits n → Bool) : ∑ a, compProb f a = 1 := by
  have := sum_comp f (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp

theorem fp_Y (f : Qubits n → Bool) (r : ℝ → ℝ) (hr : r 0 = 0) :
    ∑ a, fourierProb f a * r (fourierY a) =
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 / 2 * r (2 * S.card) := by
  rw [Fintype.sum_prod_type, ← sum_outSet (fun S => fourierCoeff f S ^ 2 / 2 * r (2 * S.card))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_bool]
  simp [fourierY, fp_true, hr]

theorem fp_EY (f : Qubits n → Bool) : ∑ a, fourierProb f a * fourierY a = influence f := by
  refine (fp_Y f (fun y => y) rfl).trans ?_
  rw [influence_eq]
  apply Finset.sum_congr rfl; intro S _; ring

theorem fp_EY2 (f : Qubits n → Bool) : ∑ a, fourierProb f a * fourierY a ^ 2 =
      2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 := by
  rw [fp_Y f (fun y => y ^ 2) (by simp), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _; ring

theorem level_two_le (f : Qubits n → Bool) :
    2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 ≤ 2 * n * influence f := by
  rw [influence_eq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum; intro S _
  have h : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h)) (sq_nonneg (fourierCoeff f S))]

theorem var_le {ι : Type*} [Fintype ι] (p W : ι → ℝ) (μ : ℝ) (hp : ∑ a, p a = 1)
    (hW : ∑ a, p a * W a = μ) : ∑ a, p a * (W a - μ) ^ 2 ≤ ∑ a, p a * W a ^ 2 := by
  have : ∑ a, p a * (W a - μ) ^ 2 = ∑ a, p a * W a ^ 2 - μ ^ 2 := by
    have h : ∀ a, p a * (W a - μ) ^ 2 = p a * W a ^ 2 - 2 * μ * (p a * W a) + μ ^ 2 * p a := by
      intro a; ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, hW]
    ring
  rw [this]; linarith [sq_nonneg μ]

theorem cp_EZ (f : Qubits n → Bool) :
    ∑ a, compProb f a * estZ a = ∑ i : Fin n, fourierCoeff f {i} := by
  rw [sum_comp]
  simp only [estZ, QCopyMono.fourierCoeff, Finset.mul_sum, Finset.prod_singleton]
  rw [Finset.sum_comm, Finset.sum_div]

theorem sum_sgn_sgn (i j : Fin n) :
    ∑ x : Qubits n, sgn (x i) * sgn (x j) = if i = j then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp [sgn_mul_self]
  · have h1 := sum_flip i (fun x : Qubits n => sgn (x i) * sgn (x j))
    simp only [flip_same, flip_ne _ (Ne.symm h), sgn_not, neg_mul, Finset.sum_neg_distrib] at h1
    linarith

theorem cp_EZ2 (f : Qubits n → Bool) : ∑ a, compProb f a * estZ a ^ 2 = n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [sum_comp f (fun a => estZ a ^ 2)]
  simp only [estZ, mul_pow, sgn_sq, one_mul, sq (∑ i, sgn _), Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, ∑ x : Qubits n, ∑ j, sgn (x i) * sgn (x j) = 2 ^ n := by
    intro i; rw [Finset.sum_comm]; simp [sum_sgn_sgn]
  simp only [this]
  simp

end Four


open QAlgorithms QCopyMono

theorem solution (n : ℕ) (f : Qubits n → Bool) :
    (∀ s : Qubits n, fourierProb f (s, true) = fourierCoeff f (outSet s) ^ 2 / 2) ∧
    (∑ s : Qubits n, fourierProb f (s, true) = 1 / 2) ∧
    (∑ a : X n, fourierProb f a * fourierY a = influence f) ∧
    (∑ a : X n, fourierProb f a * (fourierY a - influence f) ^ 2 ≤
      ∑ a : X n, fourierProb f a * fourierY a ^ 2) ∧
    (∑ a : X n, fourierProb f a * fourierY a ^ 2 =
      2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2) ∧
    (2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 ≤ 2 * n * influence f) ∧
    (∀ a : X n, compProb f a = if a.2 = f a.1 then 1 / 2 ^ n else 0) ∧
    (∑ a : X n, compProb f a * estZ a = ∑ i : Fin n, fourierCoeff f {i}) ∧
    (∑ a : X n, compProb f a * (estZ a - ∑ i : Fin n, fourierCoeff f {i}) ^ 2 ≤
      ∑ a : X n, compProb f a * estZ a ^ 2) ∧
    (∑ a : X n, compProb f a * estZ a ^ 2 = n) :=
  ⟨Four.fp_true f, Four.fp_true_sum f, Four.fp_EY f,
    Four.var_le _ _ _ (Four.fp_total f) (Four.fp_EY f), Four.fp_EY2 f, Four.level_two_le f,
    Four.comp_eq f, Four.cp_EZ f, Four.var_le _ _ _ (Four.comp_total f) (Four.cp_EZ f),
    Four.cp_EZ2 f⟩

