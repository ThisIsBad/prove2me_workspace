import Mathlib
import Definitions.Def_OWFLocalDesc_HasBiasAtMost
import Definitions.Def_OWFLocalDesc_queryMatrix
import Definitions.Def_FuchsVdGraaf_entropy
set_option autoImplicit false

open OWFLocalDesc Finset Matrix

noncomputable def sgn2 (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma sgn2_add (a b : ZMod 2) : sgn2 (a + b) = sgn2 a * sgn2 b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn2, h11]

lemma sgn2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn2 (∑ i ∈ s, f i) = ∏ i ∈ s, sgn2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn2]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn2_add, ih]

lemma sgn2_add_one (a : ZMod 2) : sgn2 (a + 1) = - sgn2 a := by
  rw [sgn2_add]; simp [sgn2]

lemma abs_sgn2 (a : ZMod 2) : |sgn2 a| = 1 := by
  unfold sgn2; split_ifs <;> simp

lemma char_sum {L : ℕ} (w : Fin L → ZMod 2) :
    ∑ v : Fin L → ZMod 2, sgn2 (v ⬝ᵥ w) = if w = 0 then (2 : ℝ) ^ L else 0 := by
  split_ifs with hw
  · subst hw; simp [sgn2, Fintype.card_fun, ZMod.card]
  · obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    have hj1 : w j = 1 := by
      rcases zmod2_cases (w j) with h | h
      · exact absurd h hj
      · exact h
    have key : ∑ v : Fin L → ZMod 2, sgn2 (v ⬝ᵥ w) =
        ∑ v : Fin L → ZMod 2, sgn2 ((v + Pi.single j 1) ⬝ᵥ w) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ (fun _ => rfl)).symm
    have h2 : ∀ v : Fin L → ZMod 2, sgn2 ((v + Pi.single j 1) ⬝ᵥ w) = - sgn2 (v ⬝ᵥ w) := by
      intro v
      rw [add_dotProduct, single_dotProduct, one_mul, hj1, sgn2_add_one]
    simp only [h2, sum_neg_distrib] at key
    linarith

/-- indicator of zero via characters -/
lemma ind_zero {L : ℕ} (w : Fin L → ZMod 2) :
    (if w = 0 then (1 : ℝ) else 0) = (∑ v : Fin L → ZMod 2, sgn2 (v ⬝ᵥ w)) / 2 ^ L := by
  rw [char_sum]; split_ifs <;> simp

lemma exists_vecMul_eq_zero {m L : ℕ} (M : Matrix (Fin m) (Fin L) (ZMod 2)) (h : M.rank < m) :
    ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ c ᵥ* M = 0 := by
  have h2 : Mᵀ.rank < m := by rwa [Matrix.rank_transpose]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  rw [Module.finrank_fin_fun] at hrn
  have hk : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hrn
    unfold Matrix.rank at h2; omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨c, hc0, ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hc
  exact hc

lemma surj_of_rank {m L : ℕ} (M : Matrix (Fin m) (Fin L) (ZMod 2)) (h : ¬ M.rank < m) :
    ∀ y, ∃ u, M *ᵥ u = y := by
  have hle : M.rank ≤ m := by
    have := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [Module.finrank_fin_fun] at this
    exact this
  have heq : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; unfold Matrix.rank at h hle; omega
  intro y
  have : y ∈ LinearMap.range M.mulVecLin := by rw [heq]; trivial
  obtain ⟨u, hu⟩ := this
  exact ⟨u, hu⟩

lemma card_bits (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by
  simp [Fintype.card_fun]

lemma b_abs_le {n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (v : Fin L → ZMod 2)
    (a : ZMod 2) : |∑ z : Fin n → Bool, sgn2 (a * (S z ⬝ᵥ v))| ≤ 2 ^ n := by
  calc _ ≤ ∑ z : Fin n → Bool, |sgn2 (a * (S z ⬝ᵥ v))| := abs_sum_le_sum_abs _ _
    _ = 2 ^ n := by simp [abs_sgn2, Fintype.card_fun]

lemma bias_sum {n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (v : Fin L → ZMod 2) :
    ∑ z : Fin n → Bool, sgn2 (S z ⬝ᵥ v) =
      ∑ z : Fin n → Bool, (if v ⬝ᵥ S z = 0 then (1 : ℝ) else -1) := by
  apply sum_congr rfl; intro z _; rw [dotProduct_comm]; rfl

lemma b_abs_le' {n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (ε : ℝ)
    (hS : HasBiasAtMost S ε) (v : Fin L → ZMod 2) (hv : v ≠ 0) (a : ZMod 2) :
    |∑ z : Fin n → Bool, sgn2 (a * (S z ⬝ᵥ v))| ≤ 2 ^ n * (if a = 0 then 1 else ε) := by
  rcases zmod2_cases a with rfl | rfl
  · simpa using b_abs_le S v 0
  · have h := hS v hv
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n), div_le_iff₀ (by positivity)] at h
    have e := bias_sum S v
    simp only [one_mul, if_neg (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    rw [e]; linarith

lemma count_fix {m n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (ε : ℝ) (hε : 0 ≤ ε)
    (hS : HasBiasAtMost S ε) (c : Fin m → ZMod 2) :
    ∑ X : Fin m → Fin n → Bool, (if c ᵥ* queryMatrix S X = 0 then (1:ℝ) else 0) ≤
      (2:ℝ) ^ (m * n) / 2 ^ L + (2:ℝ) ^ (m * n) * ∏ i, (if c i = 0 then 1 else ε) := by
  simp_rw [ind_zero]
  rw [← sum_div, sum_comm]
  have hfac : ∀ v : Fin L → ZMod 2,
      ∑ X : Fin m → Fin n → Bool, sgn2 (v ⬝ᵥ (c ᵥ* queryMatrix S X)) =
        ∏ i, ∑ z : Fin n → Bool, sgn2 (c i * (S z ⬝ᵥ v)) := by
    intro v
    rw [Fintype.prod_sum]
    apply sum_congr rfl; intro X _
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct, sgn2_sum]
    rfl
  simp_rw [hfac]
  set W := ∏ i, (if c i = 0 then 1 else ε) with hW
  have hW0 : 0 ≤ W := prod_nonneg fun i _ => by split_ifs <;> linarith
  have hb : ∀ v : Fin L → ZMod 2, ∏ i, ∑ z : Fin n → Bool, sgn2 (c i * (S z ⬝ᵥ v)) ≤
      (if v = 0 then (2:ℝ) ^ (m * n) else 0) + (2:ℝ) ^ (m * n) * W := by
    intro v
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    by_cases hv : v = 0
    · rw [if_pos hv]
      have : ∏ i, |∑ z : Fin n → Bool, sgn2 (c i * (S z ⬝ᵥ v))| ≤ ∏ _i : Fin m, (2:ℝ) ^ n :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => b_abs_le S v (c i))
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n m] at this
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (m * n)) hW0]
    · rw [if_neg hv, zero_add]
      have : ∏ i, |∑ z : Fin n → Bool, sgn2 (c i * (S z ⬝ᵥ v))| ≤
          ∏ i, ((2:ℝ) ^ n * (if c i = 0 then 1 else ε)) :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => b_abs_le' S ε hS v hv (c i))
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
        mul_comm n m] at this
      exact this
  calc (∑ v : Fin L → ZMod 2, ∏ i, ∑ z : Fin n → Bool, sgn2 (c i * (S z ⬝ᵥ v))) / 2 ^ L
      ≤ (∑ v : Fin L → ZMod 2, ((if v = 0 then (2:ℝ) ^ (m * n) else 0) + (2:ℝ) ^ (m * n) * W))
          / 2 ^ L := by
        gcongr with v; exact hb v
    _ = (2:ℝ) ^ (m * n) / 2 ^ L + (2:ℝ) ^ (m * n) * W := by
        rw [sum_add_distrib, sum_ite_eq' univ (0 : Fin L → ZMod 2), if_pos (mem_univ _),
          sum_const, card_univ]
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

lemma sumW (m : ℕ) (ε : ℝ) :
    ∑ c : Fin m → ZMod 2, ∏ i, (if c i = 0 then (1:ℝ) else ε) = (1 + ε) ^ m := by
  rw [(Fintype.prod_sum (fun (_ : Fin m) (a : ZMod 2) => if a = 0 then (1:ℝ) else ε)).symm]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  show ∑ a : Fin 2, (if a = 0 then (1:ℝ) else ε) = 1 + ε
  rw [Fin.sum_univ_two]; simp

lemma part1 {n L m : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (S : (Fin n → Bool) → (Fin L → ZMod 2)) (hS : HasBiasAtMost S ε) :
    (open Classical in
      ((Finset.univ.filter fun X : Fin m → Fin n → Bool => (queryMatrix S X).rank < m).card : ℝ) /
          (2 : ℝ) ^ (m * n) ≤
        (2 : ℝ) ^ ((m : ℤ) - L) + (1 + ε) ^ m - 1) := by
  classical
  have h1 : ((Finset.univ.filter fun X : Fin m → Fin n → Bool => (queryMatrix S X).rank < m).card : ℝ)
      ≤ ∑ c ∈ univ.erase (0 : Fin m → ZMod 2),
          ∑ X : Fin m → Fin n → Bool, (if c ᵥ* queryMatrix S X = 0 then (1:ℝ) else 0) := by
    rw [card_filter, Nat.cast_sum, sum_comm]
    apply sum_le_sum; intro X _
    split_ifs with h
    · obtain ⟨c, hc0, hc⟩ := exists_vecMul_eq_zero _ h
      have := single_le_sum (f := fun c => if c ᵥ* queryMatrix S X = 0 then (1:ℝ) else 0)
        (fun c _ => by positivity) (mem_erase.mpr ⟨hc0, mem_univ c⟩)
      simp only [hc, if_true] at this
      simpa using this
    · simp only [Nat.cast_zero]
      exact sum_nonneg fun c _ => by positivity
  have h2 : ∑ c ∈ univ.erase (0 : Fin m → ZMod 2),
          ∑ X : Fin m → Fin n → Bool, (if c ᵥ* queryMatrix S X = 0 then (1:ℝ) else 0) ≤
      ∑ c ∈ univ.erase (0 : Fin m → ZMod 2),
        ((2:ℝ) ^ (m * n) / 2 ^ L + (2:ℝ) ^ (m * n) * ∏ i, (if c i = 0 then 1 else ε)) :=
    sum_le_sum fun c _ => count_fix S ε hε hS c
  have h3 := sumW m ε
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin m → ZMod 2))] at h3
  simp only [Pi.zero_apply, if_true, prod_const_one] at h3
  rw [sum_add_distrib, sum_const, ← mul_sum, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at h2
  have hpos : (0:ℝ) < 2 ^ (m * n) := by positivity
  rw [div_le_iff₀ hpos]
  have hz : (2 : ℝ) ^ ((m : ℤ) - L) = 2 ^ m / 2 ^ L := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [hz]
  have hm1 : ((2 ^ m - 1 : ℕ) : ℝ) ≤ 2 ^ m := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
  have hL : (0:ℝ) < 2 ^ L := by positivity
  have : ((2 ^ m - 1 : ℕ) : ℝ) * ((2:ℝ) ^ (m * n) / 2 ^ L) ≤ 2 ^ m / 2 ^ L * 2 ^ (m * n) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hL.le
    nlinarith
  nlinarith

lemma sum_fibers {m L : ℕ} (M : Matrix (Fin m) (Fin L) (ZMod 2)) :
    ∑ y : Fin m → ZMod 2, ((univ.filter fun u : Fin L → ZMod 2 => M *ᵥ u = y).card : ℝ) =
      2 ^ L := by
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin L → ZMod 2)))
    (t := (univ : Finset (Fin m → ZMod 2))) (f := fun u => M *ᵥ u) (fun u _ => mem_univ _)
  rw [← Nat.cast_sum, ← this, card_univ]
  simp [Fintype.card_fun]

lemma fiber_const {m L : ℕ} (M : Matrix (Fin m) (Fin L) (ZMod 2)) (h : ¬ M.rank < m)
    (y : Fin m → ZMod 2) :
    ((univ.filter fun u : Fin L → ZMod 2 => M *ᵥ u = y).card : ℝ) / 2 ^ L = 1 / 2 ^ m := by
  have hs := surj_of_rank M h
  have hK : ∀ y, (univ.filter fun u : Fin L → ZMod 2 => M *ᵥ u = y).card =
      (univ.filter fun u : Fin L → ZMod 2 => M *ᵥ u = 0).card := by
    intro y
    obtain ⟨u0, hu0⟩ := hs y
    apply Finset.card_bij (fun u _ => u - u0)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [Matrix.mulVec_sub, hu, hu0, sub_self]
    · intro a _ b _ h; simpa using h
    · intro b hb
      refine ⟨b + u0, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rw [Matrix.mulVec_add, hb, hu0, zero_add]
  have htot := sum_fibers M
  simp_rw [hK] at htot
  rw [hK y, sum_const, card_univ] at *
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at htot
  push_cast at htot
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith

lemma part2 {n L m : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (S : (Fin n → Bool) → (Fin L → ZMod 2)) (hS : HasBiasAtMost S ε) :
    (open Classical in
      (1 / 2) * ∑ X : Fin m → Fin n → Bool, ∑ y : Fin m → ZMod 2,
          |1 / (2 : ℝ) ^ (m * n) *
              (((Finset.univ.filter fun u : Fin L → ZMod 2 =>
                  (queryMatrix S X).mulVec u = y).card : ℝ) / (2 : ℝ) ^ L) -
            1 / (2 : ℝ) ^ (m * n) * (1 / (2 : ℝ) ^ m)| ≤
        (2 : ℝ) ^ ((m : ℤ) - L) + (1 + ε) ^ m - 1) := by
  classical
  refine le_trans ?_ (part1 (m := m) ε hε S hS)
  rw [card_filter, Nat.cast_sum, sum_div, mul_sum]
  apply sum_le_sum; intro X _
  split_ifs with h
  · set A : ℝ := 1 / (2 : ℝ) ^ (m * n) with hA
    have hA0 : 0 ≤ A := by positivity
    have hab : ∀ y : Fin m → ZMod 2,
        |A * (((univ.filter fun u : Fin L → ZMod 2 => (queryMatrix S X).mulVec u = y).card : ℝ)
            / 2 ^ L) - A * (1 / (2 : ℝ) ^ m)| ≤
          A * (((univ.filter fun u : Fin L → ZMod 2 => (queryMatrix S X).mulVec u = y).card : ℝ)
            / 2 ^ L) + A * (1 / (2 : ℝ) ^ m) := by
      intro y
      have h1 : 0 ≤ A * (((univ.filter fun u : Fin L → ZMod 2 =>
          (queryMatrix S X).mulVec u = y).card : ℝ) / 2 ^ L) := by positivity
      have h2 : 0 ≤ A * (1 / (2 : ℝ) ^ m) := by positivity
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    calc (1 / 2) * ∑ y : Fin m → ZMod 2, |A * (((univ.filter fun u : Fin L → ZMod 2 =>
            (queryMatrix S X).mulVec u = y).card : ℝ) / 2 ^ L) - A * (1 / (2 : ℝ) ^ m)|
        ≤ (1 / 2) * ∑ y : Fin m → ZMod 2, (A * (((univ.filter fun u : Fin L → ZMod 2 =>
            (queryMatrix S X).mulVec u = y).card : ℝ) / 2 ^ L) + A * (1 / (2 : ℝ) ^ m)) := by
          gcongr with y; exact hab y
      _ = A := by
          rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_fibers, sum_const, card_univ]
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          field_simp
          ring
      _ = ((1 : ℕ) : ℝ) / 2 ^ (m * n) := by rw [hA]; simp
  · have : ∀ y : Fin m → ZMod 2, |1 / (2 : ℝ) ^ (m * n) *
              (((Finset.univ.filter fun u : Fin L → ZMod 2 =>
                  (queryMatrix S X).mulVec u = y).card : ℝ) / (2 : ℝ) ^ L) -
            1 / (2 : ℝ) ^ (m * n) * (1 / (2 : ℝ) ^ m)| = 0 := by
      intro y; rw [fiber_const _ h y]; simp
    rw [sum_congr rfl (fun y _ => this y)]; simp

lemma log_sum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (ha : ∀ i ∈ s, 0 < a i) :
    ∑ i ∈ s, w i * Real.log (a i) ≤ Real.log (∑ i ∈ s, w i * a i) := by
  have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw hw1
    (fun i hi => Set.mem_Ioi.2 (ha i hi))
  simpa [smul_eq_mul] using this

lemma entropy_diff {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (p : α → ℝ)
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (f : α → β) :
    FuchsVdGraaf.entropy p - FuchsVdGraaf.entropy
        (fun y => ∑ v ∈ univ.filter (fun v => f v = y), p v) ≤
      Real.logb 2 (∑ v ∈ univ.filter (fun v => p v ≠ 0),
        ∑ v' ∈ univ.filter (fun v' => f v' = f v), p v') := by
  classical
  set q : β → ℝ := fun y => ∑ v ∈ univ.filter (fun v => f v = y), p v with hqd
  have hq : ∑ y, q y * Real.log (q y) = ∑ v, p v * Real.log (q (f v)) := by
    rw [← Finset.sum_fiberwise univ f (fun v => p v * Real.log (q (f v)))]
    apply sum_congr rfl; intro y _
    rw [hqd]; dsimp only; rw [sum_mul]
    apply sum_congr rfl; intro v hv; rw [(mem_filter.1 hv).2]
  set T := univ.filter (fun v => p v ≠ 0) with hT
  have hqp : ∀ v, p v ≤ q (f v) := by
    intro v
    exact single_le_sum (f := p) (fun i _ => hp i) (mem_filter.2 ⟨mem_univ v, rfl⟩)
  have hD : ∑ v, p v * Real.log (q (f v)) - ∑ v, p v * Real.log (p v) =
      ∑ v ∈ T, p v * Real.log (q (f v) / p v) := by
    rw [← sum_sub_distrib, hT, sum_filter]
    apply sum_congr rfl; intro v _
    split_ifs with h
    · have hpos : 0 < p v := lt_of_le_of_ne (hp v) (Ne.symm h)
      rw [Real.log_div (by linarith [hqp v]) h]; ring
    · push_neg at h; rw [h]; simp
  have hT1 : ∑ v ∈ T, p v = 1 := by rw [hT, sum_filter_ne_zero, hp1]
  have hJ := log_sum_le T p (fun v => q (f v) / p v) (fun v _ => hp v) hT1 (by
    intro v hv
    have h := (mem_filter.1 hv).2
    have hpos : 0 < p v := lt_of_le_of_ne (hp v) (Ne.symm h)
    exact div_pos (by linarith [hqp v]) hpos)
  have hsimp : ∑ v ∈ T, p v * (q (f v) / p v) = ∑ v ∈ T, q (f v) := by
    apply sum_congr rfl; intro v hv
    have h := (mem_filter.1 hv).2
    field_simp
  rw [hsimp] at hJ
  have key : ∑ y, q y * Real.log (q y) - ∑ v, p v * Real.log (p v) ≤
      Real.log (∑ v ∈ T, q (f v)) := by rw [hq, hD]; exact hJ
  unfold FuchsVdGraaf.entropy
  simp only [Real.logb]
  simp_rw [← mul_div_assoc]
  rw [← sum_div, ← sum_div]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ∀ P Q : ℝ, -(P / Real.log 2) - -(Q / Real.log 2) = (Q - P) / Real.log 2 := by
    intros; ring
  rw [e]
  exact div_le_div_of_nonneg_right key hl2.le

lemma mulVec_query {m n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2))
    (X : Fin m → Fin n → Bool) (u : Fin L → ZMod 2) (i : Fin m) :
    (queryMatrix S X *ᵥ u) i = S (X i) ⬝ᵥ u := rfl

lemma count_ker {m n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (ε : ℝ)
    (hS : HasBiasAtMost S ε) (u : Fin L → ZMod 2) (hu : u ≠ 0) :
    ∑ X : Fin m → Fin n → Bool, (if queryMatrix S X *ᵥ u = 0 then (1:ℝ) else 0) ≤
      (2:ℝ) ^ (m * n) * ((1 + ε) / 2) ^ m := by
  have h1 : ∀ X : Fin m → Fin n → Bool, (if queryMatrix S X *ᵥ u = 0 then (1:ℝ) else 0) =
      ∏ i, (if S (X i) ⬝ᵥ u = 0 then (1:ℝ) else 0) := by
    intro X
    by_cases h : queryMatrix S X *ᵥ u = 0
    · rw [if_pos h]; symm; apply prod_eq_one; intro i _
      rw [if_pos]; rw [← mulVec_query, h]; rfl
    · rw [if_neg h]; symm
      obtain ⟨i, hi⟩ : ∃ i, (queryMatrix S X *ᵥ u) i ≠ 0 := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      apply prod_eq_zero (mem_univ i)
      rw [if_neg]; rwa [← mulVec_query]
  simp_rw [h1]
  rw [(Fintype.prod_sum (fun (_ : Fin m) (z : Fin n → Bool) =>
    if S z ⬝ᵥ u = 0 then (1:ℝ) else 0)).symm, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∑ z : Fin n → Bool, (if S z ⬝ᵥ u = 0 then (1:ℝ) else 0) ≤ 2 ^ n * ((1 + ε) / 2) := by
    have hb := hS u hu
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n), div_le_iff₀ (by positivity)] at hb
    have e : ∀ z : Fin n → Bool, (if S z ⬝ᵥ u = 0 then (1:ℝ) else 0) =
        (1 + (if u ⬝ᵥ S z = 0 then (1:ℝ) else -1)) / 2 := by
      intro z; rw [dotProduct_comm]; split_ifs <;> norm_num
    simp_rw [e]
    rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_bits]
    have := le_abs_self (∑ z : Fin n → Bool, (if u ⬝ᵥ S z = 0 then (1:ℝ) else -1))
    nlinarith
  calc (∑ z : Fin n → Bool, (if S z ⬝ᵥ u = 0 then (1:ℝ) else 0)) ^ m
      ≤ (2 ^ n * ((1 + ε) / 2)) ^ m :=
        pow_le_pow_left₀ (sum_nonneg fun z _ => by positivity) h2 m
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n m]

lemma avg_log {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → ℝ) (hA : ∀ i, 0 < A i) :
    (∑ i, Real.logb 2 (A i)) / (Fintype.card ι : ℝ) ≤
      Real.logb 2 ((∑ i, A i) / (Fintype.card ι : ℝ)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := log_sum_le univ (fun _ => 1 / (Fintype.card ι : ℝ)) A
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => hA i)
  rw [← mul_sum, ← mul_sum] at hJ
  simp only [Real.logb]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sum_div, div_div, mul_comm (Real.log 2), ← div_div]
  apply div_le_div_of_nonneg_right _ hl2.le
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, mul_comm (∑ i, A i)]
  simpa using hJ

lemma part3 {n L m : ℕ} (ε r : ℝ) (hε : 0 ≤ ε)
    (S : (Fin n → Bool) → (Fin L → ZMod 2)) (hS : HasBiasAtMost S ε) :
    ∀ pV : (Fin L → ZMod 2) → ℝ, (∀ v, 0 ≤ pV v) → ∑ v, pV v = 1 →
      (open Classical in ((Finset.univ.filter fun v => pV v ≠ 0).card : ℝ)) ≤ (2 : ℝ) ^ r →
        FuchsVdGraaf.entropy pV - Real.logb 2 (1 + (2 : ℝ) ^ (r - m) * (1 + ε) ^ m) ≤
          (∑ X : Fin m → Fin n → Bool,
              FuchsVdGraaf.entropy (fun y : Fin m → ZMod 2 =>
                open Classical in
                ∑ v ∈ Finset.univ.filter (fun v => (queryMatrix S X).mulVec v = y), pV v)) /
            (2 : ℝ) ^ (m * n) := by
  classical
  intro p hp hp1 hT
  set T := univ.filter (fun v => p v ≠ 0) with hTd
  set A : (Fin m → Fin n → Bool) → ℝ := fun X => ∑ v ∈ T,
      ∑ v' ∈ univ.filter (fun v' => queryMatrix S X *ᵥ v' = queryMatrix S X *ᵥ v), p v' with hAd
  have hED : ∀ X, FuchsVdGraaf.entropy p - Real.logb 2 (A X) ≤ FuchsVdGraaf.entropy
      (fun y : Fin m → ZMod 2 => ∑ v ∈ univ.filter (fun v => queryMatrix S X *ᵥ v = y), p v) := by
    intro X
    have := entropy_diff p hp hp1 (fun v => queryMatrix S X *ᵥ v)
    simp only at this
    linarith
  have hT1 : ∑ v ∈ T, p v = 1 := by rw [hTd, sum_filter_ne_zero, hp1]
  have hA1 : ∀ X, 1 ≤ A X := by
    intro X
    rw [← hT1]
    apply sum_le_sum; intro v _
    exact single_le_sum (f := p) (fun i _ => hp i) (mem_filter.2 ⟨mem_univ v, rfl⟩)
  have hN : (Fintype.card (Fin m → Fin n → Bool) : ℝ) = 2 ^ (m * n) := by
    simp [Fintype.card_fun, ← pow_mul, mul_comm]
  have hNpos : (0:ℝ) < 2 ^ (m * n) := by positivity
  -- average of entropies
  have h1 : FuchsVdGraaf.entropy p - (∑ X, Real.logb 2 (A X)) / 2 ^ (m * n) ≤
      (∑ X : Fin m → Fin n → Bool, FuchsVdGraaf.entropy (fun y : Fin m → ZMod 2 =>
        ∑ v ∈ univ.filter (fun v => queryMatrix S X *ᵥ v = y), p v)) / 2 ^ (m * n) := by
    have hs := sum_le_sum (fun X (_ : X ∈ univ) => hED X)
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hN] at hs
    have e : FuchsVdGraaf.entropy p =
        (2 ^ (m * n) * FuchsVdGraaf.entropy p) / 2 ^ (m * n) := by field_simp
    rw [e, ← sub_div]
    exact div_le_div_of_nonneg_right hs hNpos.le
  have h2 := avg_log A (fun X => by linarith [hA1 X])
  rw [hN] at h2
  -- bound the average of A
  set ρ : ℝ := ((1 + ε) / 2) ^ m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hcnt : ∀ v v' : Fin L → ZMod 2,
      ∑ X : Fin m → Fin n → Bool,
        (if queryMatrix S X *ᵥ v' = queryMatrix S X *ᵥ v then (1:ℝ) else 0) ≤
      2 ^ (m * n) * ((if v' = v then 1 else 0) + ρ) := by
    intro v v'
    by_cases hvv : v' = v
    · subst hvv; simp only [if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, hN]
      nlinarith
    · have := count_ker (m := m) S ε hS (v' - v) (sub_ne_zero.2 hvv)
      simp only [Matrix.mulVec_sub, sub_eq_zero] at this
      rw [if_neg hvv, zero_add]; exact this
  have h3 : ∑ X, A X ≤ 2 ^ (m * n) * (1 + 2 ^ r * ρ) := by
    have e : ∑ X, A X = ∑ v ∈ T, ∑ v', p v' * ∑ X : Fin m → Fin n → Bool,
        (if queryMatrix S X *ᵥ v' = queryMatrix S X *ᵥ v then (1:ℝ) else 0) := by
      rw [hAd]; dsimp only
      rw [sum_comm]; apply sum_congr rfl; intro v _
      simp_rw [sum_filter, mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro v' _
      apply sum_congr rfl; intro X _
      split_ifs <;> simp
    rw [e]
    calc ∑ v ∈ T, ∑ v', p v' * ∑ X : Fin m → Fin n → Bool,
          (if queryMatrix S X *ᵥ v' = queryMatrix S X *ᵥ v then (1:ℝ) else 0)
        ≤ ∑ v ∈ T, ∑ v', p v' * (2 ^ (m * n) * ((if v' = v then 1 else 0) + ρ)) := by
          gcongr with v _ v'
          · exact hp v'
          · exact hcnt v v'
      _ = ∑ v ∈ T, 2 ^ (m * n) * (p v + ρ) := by
          apply sum_congr rfl; intro v _
          simp_rw [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, ← sum_mul]
          rw [sum_ite_eq' univ v, if_pos (mem_univ _), hp1]
          ring_nf
      _ = 2 ^ (m * n) * (1 + (T.card : ℝ) * ρ) := by
          rw [← mul_sum, sum_add_distrib, hT1, sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (m * n) * (1 + 2 ^ r * ρ) := by
          gcongr
  have h4 : (2 : ℝ) ^ r * ρ = (2 : ℝ) ^ (r - m) * (1 + ε) ^ m := by
    rw [hρ, Real.rpow_sub (by norm_num), Real.rpow_natCast, div_pow]
    field_simp
  have h5 : Real.logb 2 ((∑ X, A X) / 2 ^ (m * n)) ≤
      Real.logb 2 (1 + (2 : ℝ) ^ (r - m) * (1 + ε) ^ m) := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · apply div_pos _ hNpos
      exact sum_pos (fun X _ => by linarith [hA1 X]) univ_nonempty
    · rw [div_le_iff₀ hNpos, ← h4]; linarith
  linarith

theorem solution (n L m : ℕ) (hn : 0 < n) (hL : 0 < L) (hm : 0 < m) (ε r : ℝ) (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (S : (Fin n → Bool) → (Fin L → ZMod 2)) (hS : HasBiasAtMost S ε) :
    (open Classical in
      ((Finset.univ.filter fun X : Fin m → Fin n → Bool => (queryMatrix S X).rank < m).card : ℝ) /
          (2 : ℝ) ^ (m * n) ≤
        (2 : ℝ) ^ ((m : ℤ) - L) + (1 + ε) ^ m - 1) ∧
    (open Classical in
      (1 / 2) * ∑ X : Fin m → Fin n → Bool, ∑ y : Fin m → ZMod 2,
          |1 / (2 : ℝ) ^ (m * n) *
              (((Finset.univ.filter fun u : Fin L → ZMod 2 =>
                  (queryMatrix S X).mulVec u = y).card : ℝ) / (2 : ℝ) ^ L) -
            1 / (2 : ℝ) ^ (m * n) * (1 / (2 : ℝ) ^ m)| ≤
        (2 : ℝ) ^ ((m : ℤ) - L) + (1 + ε) ^ m - 1) ∧
    ∀ pV : (Fin L → ZMod 2) → ℝ, (∀ v, 0 ≤ pV v) → ∑ v, pV v = 1 →
      (open Classical in ((Finset.univ.filter fun v => pV v ≠ 0).card : ℝ)) ≤ (2 : ℝ) ^ r →
        FuchsVdGraaf.entropy pV - Real.logb 2 (1 + (2 : ℝ) ^ (r - m) * (1 + ε) ^ m) ≤
          (∑ X : Fin m → Fin n → Bool,
              FuchsVdGraaf.entropy (fun y : Fin m → ZMod 2 =>
                open Classical in
                ∑ v ∈ Finset.univ.filter (fun v => (queryMatrix S X).mulVec v = y), pV v)) /
            (2 : ℝ) ^ (m * n) :=
  ⟨part1 ε hε S hS, part2 ε hε S hS, part3 ε r hε S hS⟩
