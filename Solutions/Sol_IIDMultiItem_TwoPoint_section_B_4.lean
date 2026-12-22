import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Counts

open scoped BigOperators
open IIDMultiItem.TwoPoint

section Pmf
variable {n m : ℕ}

theorem setPmf_prod (p : ℝ) (m : ℕ) (S : Finset (Fin m)) :
    setPmf p m S = ∏ j, (if j ∈ S then 1 - p else p) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, Fintype.card_fin]
  unfold setPmf
  ring

theorem setPmf_sum (p : ℝ) (m : ℕ) : ∑ S : Finset (Fin m), setPmf p m S = 1 := by
  have h := Fin.sum_pow_mul_eq_add_pow (n := m) (1 - p) p
  rw [sub_add_cancel, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun S _ => by unfold setPmf; ring

end Pmf
section B4
open PowerSeries

theorem ps_deriv_prod {C : Type} [DecidableEq C] (s : Finset C) (f : C → PowerSeries ℝ) :
    d⁄dX ℝ (∏ c ∈ s, f c) = ∑ c ∈ s, d⁄dX ℝ (f c) * ∏ c' ∈ s.erase c, f c' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, add_comm]
    congr 1
    · rw [mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hac : a ≠ c := fun h => ha (h ▸ hc)
      rw [Finset.erase_insert_of_ne hac,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- The exponential generating function of weights `u` with parameter `π`. -/
noncomputable def egf (π : ℝ) (u : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => u k * (π ^ k / (k.factorial : ℝ))

theorem egf_deriv (π : ℝ) (u : ℕ → ℝ) :
    d⁄dX ℝ (egf π u) = PowerSeries.C π * egf π (fun k => u (1 + k)) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  unfold egf
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  beta_reduce
  rw [add_comm 1 k, Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp
  ring

theorem multinomial_egf {X C : Type} [Fintype X] [Fintype C] [DecidableEq C] (g : X → ℝ)
    (cat : X → C) (m : ℕ) : ∀ w : C → ℕ → ℝ,
    ∑ A : Fin m → X, (∏ j, g (A j)) * ∏ c, w c (∑ j, if cat (A j) = c then 1 else 0) =
      (m.factorial : ℝ) * PowerSeries.coeff m
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) := by
  induction m with
  | zero =>
    intro w
    rw [Fintype.sum_unique]
    simp [egf, map_prod]
  | succ m ih =>
    intro w
    have hR : ((m + 1).factorial : ℝ) * PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) =
        ∑ c0, (∑ x, if cat x = c0 then g x else 0) * ((m.factorial : ℝ) * PowerSeries.coeff m
          (∏ c, egf (∑ x, if cat x = c then g x else 0)
            (fun k => w c ((if c0 = c then 1 else 0) + k)))) := by
      have h1 := PowerSeries.coeff_derivative
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) m
      rw [ps_deriv_prod, map_sum] at h1
      rw [Nat.factorial_succ]
      push_cast
      rw [show ((m : ℝ) + 1) * m.factorial * PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) = m.factorial *
        (PowerSeries.coeff (m + 1)
        (∏ c, egf (∑ x, if cat x = c then g x else 0) (w c)) * ((m : ℝ) + 1)) by ring, ← h1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [egf_deriv, mul_assoc, PowerSeries.coeff_C_mul,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
      have : ∏ c ∈ Finset.univ.erase c0, egf (∑ x, if cat x = c then g x else 0) (w c) =
          ∏ c ∈ Finset.univ.erase c0, egf (∑ x, if cat x = c then g x else 0)
            (fun k => w c ((if c0 = c then 1 else 0) + k)) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [if_neg (Finset.ne_of_mem_erase hc).symm]
        simp
      rw [this, if_pos rfl]
      ring
    rw [hR]
    simp_rw [← ih]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => X)).sum_comp, Fintype.sum_prod_type]
    have hx : ∀ x : X, ∑ A : Fin m → X,
        (∏ j, g ((Fin.consEquiv (fun _ : Fin (m + 1) => X)) (x, A) j)) *
          ∏ c, w c (∑ j, if cat ((Fin.consEquiv (fun _ : Fin (m + 1) => X)) (x, A) j) = c
            then 1 else 0) =
        g x * ∑ A : Fin m → X, (∏ j, g (A j)) *
          ∏ c, w c ((if cat x = c then 1 else 0) + ∑ j, if cat (A j) = c then 1 else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      ring
    refine (Finset.sum_congr rfl fun x _ => hx x).trans ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ (cat x), if_pos (Finset.mem_univ _)]

open Classical in
/-- Category of an item reported high by the buyers `A`: nobody, exactly one buyer, several. -/
noncomputable def cat {n : ℕ} (A : Finset (Fin n)) : Option (Option (Fin n)) :=
  if A = ∅ then none else if h : ∃ i, A = {i} then some (some h.choose) else some none

theorem cat_none {n : ℕ} (A : Finset (Fin n)) : cat A = none ↔ A = ∅ := by
  unfold cat; split_ifs <;> simp_all

theorem cat_single {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    cat A = some (some i) ↔ A = {i} := by
  unfold cat
  split_ifs with h1 h2
  · subst h1
    simp only [reduceCtorEq, false_iff]
    exact (Finset.singleton_ne_empty i).symm
  · have := h2.choose_spec
    constructor
    · intro h
      rw [Option.some_inj, Option.some_inj] at h
      rw [h] at this; exact this
    · intro h
      rw [Option.some_inj, Option.some_inj]
      exact (Finset.singleton_injective (h.symm.trans this)).symm
  · simp only [Option.some_inj, reduceCtorEq, false_iff]
    exact fun h => h2 ⟨i, h⟩

/-- Transposition: a profile as the family of sets of buyers reporting each item. -/
def flipEquiv (n m : ℕ) : (Fin m → Finset (Fin n)) ≃ (Fin n → Finset (Fin m)) where
  toFun A i := Finset.univ.filter (fun j => i ∈ A j)
  invFun S j := Finset.univ.filter (fun i => j ∈ S i)
  left_inv A := by ext; simp
  right_inv S := by ext; simp

theorem flip_pmf (p : ℝ) (n m : ℕ) (A : Fin m → Finset (Fin n)) :
    ∏ i, setPmf p m (flipEquiv n m A i) = ∏ j, setPmf p n (A j) := by
  simp_rw [setPmf_prod]
  rw [Finset.prod_comm]
  simp [flipEquiv]

theorem flip_low (n m : ℕ) (A : Fin m → Finset (Fin n)) :
    numLow (flipEquiv n m A) = ∑ j, if cat (A j) = none then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold numLow
  congr 1
  ext j
  simp [allLow, flipEquiv, cat_none, Finset.eq_empty_iff_forall_notMem]

theorem flip_excl (n m : ℕ) (A : Fin m → Finset (Fin n)) (i : Fin n) :
    exclCount (flipEquiv n m A) i = ∑ j, if cat (A j) = some (some i) then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold exclCount
  congr 1
  ext j
  simp only [excl, flipEquiv, Equiv.coe_fn_mk, cat_single, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_erase, and_true, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk; by_contra hne; exact h2 k hne hk
    · rintro rfl; exact h1
  · intro h
    rw [h]
    exact ⟨Finset.mem_singleton_self _, fun k hk hk' => hk (Finset.mem_singleton.1 hk')⟩

theorem mass_none (p : ℝ) (n : ℕ) :
    ∑ A : Finset (Fin n), (if cat A = none then setPmf p n A else 0) = p ^ n := by
  simp_rw [cat_none]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  simp [setPmf]

theorem mass_single (p : ℝ) (n : ℕ) (i : Fin n) :
    ∑ A : Finset (Fin n), (if cat A = some (some i) then setPmf p n A else 0) =
      (1 - p) * p ^ (n - 1) := by
  simp_rw [cat_single]
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  simp [setPmf]
  ring

theorem mass_many (p : ℝ) (n : ℕ) :
    ∑ A : Finset (Fin n), (if cat A = some none then setPmf p n A else 0) =
      1 - p ^ n - n * (1 - p) * p ^ (n - 1) := by
  have h : ∑ c : Option (Option (Fin n)), ∑ A : Finset (Fin n),
      (if cat A = c then setPmf p n A else 0) = 1 := by
    rw [Finset.sum_comm, ← setPmf_sum p n]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (cat A), if_pos (Finset.mem_univ _)]
  rw [Fintype.sum_option, Fintype.sum_option, mass_none] at h
  simp_rw [mass_single] at h
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

theorem egf_trunc (π : ℝ) (K : ℕ) :
    egf π (fun k => if k < K then 1 else 0) = ((expTrunc π K : Polynomial ℝ) : PowerSeries ℝ) := by
  ext k
  unfold egf expTrunc
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> simp

theorem egf_point (π : ℝ) (c : ℕ) :
    egf π (fun k => if k = c then 1 else 0) =
      PowerSeries.C (π ^ c / (c.factorial : ℝ)) * PowerSeries.X ^ c := by
  ext k
  unfold egf
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : k = c
  · subst h; simp
  · simp [h]

/-- `Pr[|L| = c, e_i < K for all i]`. -/
theorem joint_lt (p : ℝ) (n m c K : ℕ) (hc : c ≤ m) :
    ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
      (if numLow S = c ∧ ∀ i, exclCount S i < K then 1 else 0) =
      ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
        (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
          expTrunc ((1 - p) * p ^ (n - 1)) K ^ n).coeff (m - c) := by
  let w : Option (Option (Fin n)) → ℕ → ℝ := fun o => match o with
    | none => fun k => if k = c then 1 else 0
    | some none => fun k => if k < m + 1 then 1 else 0
    | some (some _) => fun k => if k < K then 1 else 0
  have h := multinomial_egf (setPmf p n) (cat (n := n)) m w
  rw [Fintype.prod_option, Fintype.prod_option] at h
  simp only [w, mass_none, mass_many, mass_single, egf_trunc, egf_point] at h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc (PowerSeries.C _),
    PowerSeries.coeff_C_mul, ← Polynomial.coe_pow, ← Polynomial.coe_mul,
    PowerSeries.coeff_X_pow_mul', if_pos hc, Polynomial.coeff_coe] at h
  rw [← (flipEquiv n m).sum_comp]
  refine Eq.trans ?_ (h.trans (by ring))
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [flip_pmf, flip_low]
  simp_rw [flip_excl]
  congr 1
  rw [Fintype.prod_option, Fintype.prod_option]
  simp only [w]
  have hlt : (∑ j, if cat (A j) = some none then 1 else 0) < m + 1 := by
    rw [← Finset.card_filter]
    have := Finset.card_le_univ (Finset.univ.filter (fun j => cat (A j) = some none))
    rw [Fintype.card_fin] at this
    omega
  rw [if_pos hlt, one_mul]
  by_cases h1 : (∑ j, if cat (A j) = none then 1 else 0) = c
  · by_cases h2 : ∀ i, (∑ j, if cat (A j) = some (some i) then 1 else 0) < K
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, one_mul, Finset.prod_eq_one fun i _ => if_pos (h2 i)]
    · rw [if_neg (fun h => h2 h.2)]
      push Not at h2
      obtain ⟨i, hi⟩ := h2
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_lt.2 hi)), mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

theorem partB3 (n m : ℕ) (hn : 1 ≤ n) (p : ℝ) (c r : ℕ) (hc : c ≤ m) :
    lowMaxProb p n m c r =
        ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
          (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
            (expTrunc ((1 - p) * p ^ (n - 1)) (r + 1) ^ n -
              expTrunc ((1 - p) * p ^ (n - 1)) r ^ n)).coeff (m - c) := by
  rw [mul_sub, Polynomial.coeff_sub, mul_sub, ← joint_lt p n m c (r + 1) hc,
    ← joint_lt p n m c r hc, ← Finset.sum_sub_distrib]
  unfold lowMaxProb
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_sub]
  have a1 : (∀ i, exclCount S i < r + 1) ↔ maxExcl S ≤ r := by
    unfold maxExcl
    rw [Finset.sup_le_iff]
    simp [Nat.lt_succ_iff]
  have a2 : (∀ i, exclCount S i < r) ↔ maxExcl S < r := by
    unfold maxExcl
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp only [Nat.not_lt_zero, iff_false, not_forall, not_false_eq_true]
      exact ⟨⟨0, hn⟩, trivial⟩
    · rw [Finset.sup_lt_iff (by simpa using h)]
      simp
  simp only [a1, a2]
  by_cases h1 : numLow S = c
  · rcases lt_trichotomy (maxExcl S) r with h | h | h
    · rw [if_neg (fun h' => h.ne h'.2), if_pos ⟨h1, h.le⟩, if_pos ⟨h1, h⟩]; ring
    · rw [if_pos ⟨h1, h⟩, if_pos ⟨h1, h.le⟩, if_neg (fun h' => absurd h'.2 (by omega))]; ring
    · rw [if_neg (fun h' => absurd h'.2 (by omega)), if_neg (fun h' => absurd h'.2 (by omega)),
        if_neg (fun h' => absurd h'.2 (by omega))]; ring
  · rw [if_neg (fun h' => h1 h'.1), if_neg (fun h' => h1 h'.1), if_neg (fun h' => h1 h'.1)]; ring

theorem low_excl_le {n m : ℕ} (S : Fin n → Finset (Fin m)) : numLow S + maxExcl S ≤ m := by
  have hL : numLow S ≤ m := by
    unfold numLow
    simpa using Finset.card_le_univ (allLow S)
  have : maxExcl S ≤ m - numLow S := by
    unfold maxExcl
    refine Finset.sup_le fun i _ => ?_
    have hd : Disjoint (allLow S) (excl S i) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [allLow, excl, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        not_exists] at h1 h2
      exact h1 i h2.1
    have := Finset.card_le_univ (allLow S ∪ excl S i)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at this
    unfold exclCount
    unfold numLow
    omega
  omega

theorem partB2 (n m : ℕ) (a b p : ℝ) :
    revFormula a b p n m =
      m * b * (1 - p ^ n) +
        ∑ c ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range (m - c + 1),
          (c : ℝ) * lowMaxProb p n m c r * max (phi a b p c r) 0 := by
  unfold revFormula
  congr 1
  unfold lowMaxProb
  have h1 : ∀ c r : ℕ, (c : ℝ) * (∑ S : Fin n → Finset (Fin m),
      if numLow S = c ∧ maxExcl S = r then ∏ i, setPmf p m (S i) else 0) *
        max (phi a b p c r) 0 =
      ∑ S : Fin n → Finset (Fin m), if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0 := by
    intro c r
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  simp_rw [h1]
  have h2 : ∀ c, ∑ r ∈ Finset.range (m - c + 1), ∑ S : Fin n → Finset (Fin m),
      (if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0) =
      ∑ S : Fin n → Finset (Fin m), ∑ r ∈ Finset.range (m - c + 1),
      (if numLow S = c ∧ maxExcl S = r then
        (∏ i, setPmf p m (S i)) * ((c : ℝ) * max (phi a b p c r) 0) else 0) :=
    fun c => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hle := low_excl_le S
  rcases Nat.eq_zero_or_pos (numLow S) with h0 | h0
  · rw [h0, Finset.sum_eq_zero]
    · simp
    · intro c hc
      have := (Finset.mem_Icc.1 hc).1
      exact Finset.sum_eq_zero fun r _ => if_neg (fun h => by omega)
  · rw [Finset.sum_eq_single_of_mem (numLow S) (Finset.mem_Icc.2 ⟨h0, by omega⟩),
      Finset.sum_eq_single_of_mem (maxExcl S) (Finset.mem_range.2 (by omega)),
      if_pos ⟨rfl, rfl⟩]
    · intro r _ hr
      exact if_neg (fun h => hr h.2.symm)
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => if_neg (fun h => hc h.1.symm)

end B4

theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (a b p : ℝ) (ha : 0 < a) (hab : a < b)
    (hp0 : 0 < p) (hp1 : p < 1) :
    revFormula a b p n m =
      m * b * (1 - p ^ n) +
        ∑ c ∈ Finset.Icc 1 m, ∑ r ∈ Finset.range (m - c + 1),
          (c : ℝ) * lowMaxProb p n m c r * max (phi a b p c r) 0 ∧
    ∀ c r : ℕ, c ≤ m →
      lowMaxProb p n m c r =
        ((m.factorial : ℝ) * (p ^ n) ^ c / (c.factorial : ℝ)) *
          (expTrunc (1 - p ^ n - n * (1 - p) * p ^ (n - 1)) (m + 1) *
            (expTrunc ((1 - p) * p ^ (n - 1)) (r + 1) ^ n -
              expTrunc ((1 - p) * p ^ (n - 1)) r ^ n)).coeff (m - c) :=
  ⟨partB2 n m a b p, fun c r hc => partB3 n m hn p c r hc⟩
