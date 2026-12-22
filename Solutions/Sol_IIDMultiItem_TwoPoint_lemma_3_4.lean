import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Flow
import Definitions.Def_IIDMultiItem_TwoPoint_CountFlow

open scoped BigOperators
open IIDMultiItem.TwoPoint

theorem wd_identity {T : Type} [Fintype T] {m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (lam : Flow T) (hlam : lam.IsFlow Ts) (x : T → Fin m → ℝ) (s : T → ℝ) (u : T → ℝ)
    (hu : ∀ t, u t = (∑ j, Ts.val t j * x t j) - s t) :
    ((∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) - ∑ t, Ts.pmf t * s t =
        (∑ t', ∑ t, lam.ic t' t * (u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j)) +
          ∑ t, lam.ir t * u t) := by
  have h1 : ∀ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j =
      Ts.pmf t * (u t + s t) -
        ∑ t', lam.ic t' t * ∑ j, (Ts.val t' j - Ts.val t j) * x t j := by
    intro t
    have hf : Ts.pmf t ≠ 0 := (hTs.1 t).ne'
    rw [hu t, sub_add_cancel, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold Flow.virtualValue
    have : ∑ t', lam.ic t' t * ((Ts.val t' j - Ts.val t j) * x t j) =
        (∑ t', lam.ic t' t * (Ts.val t' j - Ts.val t j)) * x t j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    field_simp
  have h2 : ∀ t, Ts.pmf t * u t =
      (∑ t'', lam.ic t t'') * u t + lam.ir t * u t - (∑ t', lam.ic t' t) * u t := by
    intro t
    have := hlam.2.2 t
    linear_combination (-u t) * this
  simp_rw [h1, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, h2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun t t' => lam.ic t' t * u t),
    Finset.sum_comm (f := fun t t' => lam.ic t' t * ∑ j, (Ts.val t' j - Ts.val t j) * x t j)]
  ring

theorem lemma22 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (lam : Flow T) (hlam : lam.IsFlow Ts) (M : Mechanism T n m) (hM : M.Feasible)
    (i : Fin n) (v : Fin n → T) :
    let x : T → Fin m → ℝ := fun t => M.x (Function.update v i t) i
    let s : T → ℝ := fun t => M.s (Function.update v i t) i
    let u : T → ℝ := M.util Ts i v
    ((∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) - ∑ t, Ts.pmf t * s t =
        (∑ t', ∑ t, lam.ic t' t * (u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j)) +
          ∑ t, lam.ir t * u t) ∧
    (M.DSIC_IR Ts →
      (∑ t, Ts.pmf t * s t ≤ ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ∧
      ((∑ t, Ts.pmf t * s t = ∑ t, Ts.pmf t * ∑ j, lam.virtualValue Ts t j * x t j) ↔
        M.TightOn Ts i v lam)) := by
  intro x s u
  have key := wd_identity Ts hTs lam hlam x s u (fun t => rfl)
  refine ⟨key, fun hIC => ?_⟩
  have hp : ∀ t' t, u t' - u t - ∑ j, (Ts.val t' j - Ts.val t j) * x t j =
      M.util Ts i v t' - M.payoff Ts i v t' t := by
    intro t' t
    have : ∑ j, (Ts.val t' j - Ts.val t j) * x t j =
        ∑ j, Ts.val t' j * x t j - ∑ j, Ts.val t j * x t j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    simp only [u, Mechanism.util, Mechanism.payoff, x]
    ring
  simp_rw [hp] at key
  have n1 : ∀ t' t, 0 ≤ lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) :=
    fun t' t => mul_nonneg (hlam.1 t' t) (sub_nonneg.2 (hIC.1 i v t t'))
  have n2 : ∀ t, 0 ≤ lam.ir t * u t := fun t => mul_nonneg (hlam.2.1 t) (hIC.2 i v t)
  have N1 : 0 ≤ ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) :=
    Finset.sum_nonneg fun t' _ => Finset.sum_nonneg fun t _ => n1 t' t
  have N2 : 0 ≤ ∑ t, lam.ir t * u t := Finset.sum_nonneg fun t _ => n2 t
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    have z1 : ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) = 0 := by
      linarith
    have z2 : ∑ t, lam.ir t * u t = 0 := by linarith
    refine ⟨fun t' t ht => ?_, fun t ht => ?_⟩
    · have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun t' _ => Finset.sum_nonneg fun t _ => n1 t' t)).1 z1 t' (Finset.mem_univ _)
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => n1 t' t)).1 this t (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · linarith
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => n2 t)).1 z2 t (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · exact h
  · rintro ⟨h1, h2⟩
    have z1 : ∑ t', ∑ t, lam.ic t' t * (M.util Ts i v t' - M.payoff Ts i v t' t) = 0 := by
      refine Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun t _ => ?_
      rcases (hlam.1 t' t).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [h1 t' t h, sub_self, mul_zero]
    have z2 : ∑ t, lam.ir t * u t = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases (hlam.2.1 t).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · rw [show u t = 0 from h2 t h, mul_zero]
    linarith

theorem avg {T : Type} [Fintype T] {n : ℕ} (f : T → ℝ) (hf : ∑ t, f t = 1) (i : Fin n)
    (g : (Fin n → T) → ℝ) :
    ∑ v : Fin n → T, (∏ k, f (v k)) * g v =
      ∑ v : Fin n → T, (∏ k, f (v k)) * ∑ t, f t * g (Function.update v i t) := by
  have h1 : ∑ v : Fin n → T, (∏ k, f (v k)) * g v =
      ∑ q : (Fin n → T) × T, (∏ k, f (q.1 k)) * f q.2 * g q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, hf, mul_one]
  have hinv : Function.Involutive
      (fun q : (Fin n → T) × T => (Function.update q.1 i q.2, q.1 i)) := by
    rintro ⟨v, t⟩; simp
  rw [h1, ← Equiv.sum_comp hinv.toPerm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.Involutive.coe_toPerm]
  have e1 : ∏ k, f (Function.update v i t k) = f t * ∏ k ∈ Finset.univ.erase i, f (v k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [e1, ← Finset.mul_prod_erase _ (fun k => f (v k)) (Finset.mem_univ i)]
  ring

theorem posMax_nonneg {n : ℕ} (g : Fin n → ℝ) : 0 ≤ posMax g :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_posMax {n : ℕ} (g : Fin n → ℝ) (i : Fin n) : g i ≤ posMax g :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem cor24 {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
    (M : Mechanism T n m) (hM : M.Feasible) (hIC : M.DSIC_IR Ts)
    (lam : Fin n → (Fin n → T) → Flow T) (hflow : ∀ i v, (lam i v).IsFlow Ts)
    (hothers : ∀ i v t, lam i (Function.update v i t) = lam i v) :
    let Φ : (Fin n → T) → Fin n → Fin m → ℝ := fun v i j => (lam i v).virtualValue Ts (v i) j
    M.Rev Ts ≤ ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j) ∧
    ((∀ i v, M.TightOn Ts i v (lam i v)) →
      (∀ v j, ∑ i, Φ v i j * M.x v i j = posMax (fun i => Φ v i j)) →
      M.Rev Ts = ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, posMax (fun i => Φ v i j)) := by
  intro Φ
  have hP : ∀ v : Fin n → T, 0 ≤ ∏ i, Ts.pmf (v i) := fun v =>
    Finset.prod_nonneg fun i _ => (hTs.1 _).le
  have hRev : M.Rev Ts = ∑ i, ∑ v : Fin n → T, (∏ k, Ts.pmf (v k)) *
      ∑ t, Ts.pmf t * M.s (Function.update v i t) i := by
    unfold Mechanism.Rev
    simp_rw [Finset.mul_sum (s := Finset.univ) (f := fun i => M.s _ i)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => avg Ts.pmf hTs.2 i (fun v => M.s v i)
  have hVir : ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, ∑ i, Φ v i j * M.x v i j =
      ∑ i, ∑ v : Fin n → T, (∏ k, Ts.pmf (v k)) *
        ∑ t, Ts.pmf t * ∑ j, (lam i v).virtualValue Ts t j * M.x (Function.update v i t) i j := by
    have : ∀ v : Fin n → T, ∑ j, ∑ i, Φ v i j * M.x v i j = ∑ i, ∑ j, Φ v i j * M.x v i j :=
      fun v => Finset.sum_comm
    simp_rw [this]
    simp_rw [Finset.mul_sum (s := Finset.univ) (f := fun i => ∑ j, Φ _ i j * M.x _ i j)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [avg Ts.pmf hTs.2 i (fun v => ∑ j, Φ v i j * M.x v i j)]
    simp only [Φ, hothers, Function.update_self]
  refine ⟨?_, fun hT hx => ?_⟩
  · calc M.Rev Ts ≤ ∑ v : Fin n → T, (∏ i, Ts.pmf (v i)) * ∑ j, ∑ i, Φ v i j * M.x v i j := by
          rw [hRev, hVir]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left ?_ (hP v)
          exact ((lemma22 Ts hTs (lam i v) (hflow i v) M hM i v).2 hIC).1
      _ ≤ _ := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hP v)
          refine Finset.sum_le_sum fun j _ => ?_
          calc ∑ i, Φ v i j * M.x v i j
              ≤ ∑ i, posMax (fun i => Φ v i j) * M.x v i j :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                  (le_posMax (fun i => Φ v i j) i) (hM.1 v i j).1
            _ = posMax (fun i => Φ v i j) * ∑ i, M.x v i j := by rw [Finset.mul_sum]
            _ ≤ posMax (fun i => Φ v i j) * 1 :=
                mul_le_mul_of_nonneg_left (hM.2 v j) (posMax_nonneg _)
            _ = _ := mul_one _
  · simp_rw [← hx]
    rw [hRev, hVir]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    congr 1
    exact ((lemma22 Ts hTs (lam i v) (hflow i v) M hM i v).2 hIC).2.2 (hT i v)

section F37
variable {m : ℕ}

theorem binPmf_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binPmf N q k := by
  unfold binPmf
  have : 0 ≤ 1 - q := by linarith
  positivity

theorem binGe_nonneg (N : ℕ) (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) : 0 ≤ binGe N q k :=
  Finset.sum_nonneg fun _ _ => binPmf_nonneg N q h0 h1 _

theorem binGt_eq (N : ℕ) (q : ℝ) (r : ℕ) : binGt N q r = binGe N q (r + 1) := rfl

theorem binGe_zero (N : ℕ) (q : ℝ) : binGe N q 0 = 1 := by
  unfold binGe binPmf
  have h := add_pow q (1 - q) N
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  simp only [Nat.zero_le, Finset.filter_true]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem binGe_succ (N : ℕ) (q : ℝ) (r : ℕ) (hr : r ≤ N) :
    binGe N q r = binPmf N q r + binGe N q (r + 1) := by
  unfold binGe
  have : (Finset.range (N + 1)).filter (fun k => r ≤ k) =
      insert r ((Finset.range (N + 1)).filter (fun k => r + 1 ≤ k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp)]

theorem binGe_top (N : ℕ) (q : ℝ) : binGe N q (N + 1) = 0 := by
  unfold binGe
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro k hk
  have := Finset.mem_range.1 hk
  omega

theorem ic_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    countIC p H (insert j S) S =
      if j ∉ H then weightD p H (insert j S)
      else if S ⊆ H then mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h1 : insert j S \ S = {j} := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h2⟩
      · exact h
      · exact absurd h h2
    · rintro rfl; exact ⟨Or.inl rfl, hj⟩
  unfold countIC
  rw [if_pos ⟨Finset.subset_insert _ _, by rw [h1, Finset.card_singleton]⟩, h1]
  by_cases hH : j ∈ H
  · rw [if_neg (show ¬ Disjoint {j} H by simpa using hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos (Finset.insert_subset hH hS)]
    · rw [if_neg hS, if_neg (fun h => hS ((Finset.subset_insert _ _).trans h))]
  · rw [if_pos (by simpa using hH), if_pos hH]

theorem ic_erase (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S) :
    countIC p H S (S.erase j) =
      if j ∉ H then weightD p H S
      else if S ⊆ H then mass p H S / (S.card : ℝ) else 0 := by
  have := ic_insert p H (S.erase j) j (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at this
  rw [this]
  by_cases hH : j ∈ H
  · rw [if_neg (not_not.2 hH), if_neg (not_not.2 hH)]
    by_cases hS : S ⊆ H
    · rw [if_pos hS, if_pos ((Finset.erase_subset _ _).trans hS)]
    · rw [if_neg hS, if_neg]
      intro h
      apply hS
      rw [← Finset.insert_erase hj]
      exact Finset.insert_subset hH h
  · rw [if_pos hH, if_pos hH]

theorem ic_ne_zero (p : ℝ) (H S' S : Finset (Fin m)) (h : countIC p H S' S ≠ 0) :
    ∃ j, j ∉ S ∧ S' = insert j S := by
  unfold countIC at h
  by_cases hc : S ⊆ S' ∧ (S' \ S).card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc.2
    have hjm : j ∈ S' \ S := by rw [hj]; exact Finset.mem_singleton_self j
    refine ⟨j, (Finset.mem_sdiff.1 hjm).2, ?_⟩
    rw [Finset.insert_eq, ← hj, Finset.sdiff_union_of_subset hc.1]
  · rw [if_neg hc] at h; exact absurd rfl h

theorem in_sum (p : ℝ) (H S : Finset (Fin m)) (g : Finset (Fin m) → ℝ) :
    ∑ S', countIC p H S' S * g S' =
      ∑ j ∈ Finset.univ \ S, countIC p H (insert j S) S * g (insert j S) := by
  have hinj : Set.InjOn (fun j => insert j S) ((Finset.univ \ S : Finset (Fin m)) : Set (Fin m)) := by
    intro j hj k hk h
    have hj' : j ∉ S := by simpa using hj
    have : j ∈ insert k S := by
      have h' : insert j S = insert k S := h
      rw [← h']; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h hj'
  rw [← Finset.sum_image (f := fun S' => countIC p H S' S * g S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S' S (left_ne_zero_of_mul hne)
  exact hS' (Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩)

theorem out_sum (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S S' = ∑ j ∈ S, countIC p H S (S.erase j) := by
  have hinj : Set.InjOn (fun j => S.erase j) (S : Set (Fin m)) := Finset.erase_injOn S
  rw [← Finset.sum_image (f := fun S' => countIC p H S S') hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S' _ hS' => ?_
  by_contra hne
  obtain ⟨j, hj, rfl⟩ := ic_ne_zero p H S S' hne
  exact hS' (Finset.mem_image.2 ⟨j, Finset.mem_insert_self _ _, Finset.erase_insert hj⟩)

theorem fH_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H Q : Finset (Fin m)) : 0 < fH p H Q := by
  unfold fH
  have : 0 < 1 - p := by linarith
  positivity

theorem massAux_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : Finset (Fin m)) (k : ℕ) :
    ∀ Q, 0 ≤ massAux p H k Q := by
  induction k with
  | zero => intro Q; exact (fH_pos p hp0 hp1 H Q).le
  | succ k ih =>
    intro Q
    unfold massAux
    exact add_nonneg (fH_pos p hp0 hp1 H Q).le
      (Finset.sum_nonneg fun j _ => div_nonneg (ih _) (Nat.cast_nonneg _))

theorem mass_eq (p : ℝ) (H Q : Finset (Fin m)) :
    mass p H Q = fH p H Q + ∑ j ∈ H \ Q, mass p H (insert j Q) / ((insert j Q).card : ℝ) := by
  unfold mass
  rcases h : (H \ Q).card with _ | k
  · rw [Finset.card_eq_zero.1 h, Finset.sum_empty, add_zero]; rfl
  · rw [massAux]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (H \ insert j Q).card = k := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hj, h]; rfl
    rw [this]

theorem weightD_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S : Finset (Fin m)) :
    0 ≤ weightD p H S := by
  unfold weightD
  exact div_nonneg (mul_nonneg (fH_pos p hp0 hp1 _ _).le
    (binGe_nonneg _ _ (by linarith) (by linarith) _)) (by positivity)

theorem ic_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H S' S : Finset (Fin m)) :
    0 ≤ countIC p H S' S := by
  unfold countIC
  split_ifs
  · exact weightD_nonneg p hp0 hp1 H S'
  · exact div_nonneg (massAux_nonneg p hp0 hp1 H _ _) (Nat.cast_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem pmf_split (p : ℝ) (H S : Finset (Fin m)) :
    setPmf p m S = fH p H (S ∩ H) *
      ((1 - p) ^ (S \ H).card * p ^ ((Finset.univ \ H).card - (S \ H).card)) := by
  have h1 : (S ∩ H).card + (S \ H).card = S.card := Finset.card_inter_add_card_sdiff S H
  have h2 : H.card + (Finset.univ \ H).card = m := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have h3 : (S ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
  have h4 : (S \ H).card ≤ (Finset.univ \ H).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold setPmf fH
  rw [show m - S.card = (H.card - (S ∩ H).card) + ((Finset.univ \ H).card - (S \ H).card) by omega,
    ← h1, pow_add, pow_add]
  ring

theorem weightD_insert (p : ℝ) (H S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) (hH : j ∉ H) :
    ((Finset.univ \ H).card - (S \ H).card : ℕ) * weightD p H (insert j S) =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  have h1 : insert j S ∩ H = S ∩ H := Finset.insert_inter_of_notMem hH
  have h2 : (insert j S \ H).card = (S \ H).card + 1 := by
    rw [Finset.insert_sdiff_of_notMem _ hH, Finset.card_insert_of_notMem]
    exact fun h => hj (Finset.mem_sdiff.1 h).1
  have h4 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
    rw [← h2]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
  unfold weightD
  rw [h1, h2]
  set d := (Finset.univ \ H).card
  set r := (S \ H).card
  have hc := Nat.choose_succ_right_eq d r
  have hc' : ((d.choose (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (d.choose r : ℝ) * ((d - r : ℕ) : ℝ) := by exact_mod_cast hc
  have p1 : (0 : ℝ) < (d.choose (r + 1) : ℕ) := by exact_mod_cast Nat.choose_pos h4
  have p2 : (0 : ℝ) < (d.choose r : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
  have p3 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [mul_comm ((r + 1 : ℕ) : ℝ), hc']
  have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
    have : 0 < d - r := by omega
    exact_mod_cast this
  field_simp

theorem in_total (p : ℝ) (H S : Finset (Fin m)) :
    ∑ S', countIC p H S' S =
      fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) ((S \ H).card + 1) /
        ((Finset.univ \ H).card.choose (S \ H).card : ℝ) +
      if S ⊆ H then ∑ j ∈ H \ S, mass p H (insert j S) / ((insert j S).card : ℝ) else 0 := by
  have h0 := in_sum p H S (fun _ => 1)
  simp only [mul_one] at h0
  rw [h0]
  have hsplit : (Finset.univ \ S : Finset (Fin m)) =
      ((Finset.univ \ H) \ (S \ H)) ∪ (H \ S) := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  have hdis : Disjoint ((Finset.univ \ H) \ (S \ H)) (H \ S) := by
    rw [Finset.disjoint_left]; intro j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  rw [hsplit, Finset.sum_union hdis]
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  congr 1
  · rcases ((Finset.univ \ H) \ (S \ H)).eq_empty_or_nonempty with he | ⟨j0, hj0⟩
    · rw [he, Finset.sum_empty]
      have : (S \ H).card = (Finset.univ \ H).card := by
        rw [Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 he)]
      rw [this, binGe_top]; simp
    · have hmem : ∀ j ∈ (Finset.univ \ H) \ (S \ H), j ∉ S ∧ j ∉ H := by
        intro j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
      have hconst : ∀ j ∈ (Finset.univ \ H) \ (S \ H),
          countIC p H (insert j S) S = weightD p H (insert j0 S) := by
        intro j hj
        obtain ⟨a1, a2⟩ := hmem j hj
        obtain ⟨b1, b2⟩ := hmem j0 hj0
        rw [ic_insert p H S j a1, if_pos a2]
        unfold weightD
        rw [Finset.insert_inter_of_notMem a2, Finset.insert_inter_of_notMem b2,
          Finset.insert_sdiff_of_notMem _ a2, Finset.insert_sdiff_of_notMem _ b2,
          Finset.card_insert_of_notMem (fun h => a1 (Finset.mem_sdiff.1 h).1),
          Finset.card_insert_of_notMem (fun h => b1 (Finset.mem_sdiff.1 h).1)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hsub]
      obtain ⟨b1, b2⟩ := hmem j0 hj0
      exact weightD_insert p H S j0 b1 b2
  · split_ifs with hS
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_pos hS]
    · refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
      rw [ic_insert p H S j a2, if_neg (not_not.2 a1), if_neg hS]

theorem out_total (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' =
      if S ⊆ H then mass p H S else
        fH p H (S ∩ H) * binGe (Finset.univ \ H).card (1 - p) (S \ H).card /
          ((Finset.univ \ H).card.choose (S \ H).card : ℝ) := by
  rw [out_sum]
  split_ifs with h
  · have : ∀ j ∈ S, countIC p H S (S.erase j) = mass p H S / (S.card : ℝ) := by
      intro j hj
      rw [ic_erase p H S j hj, if_neg (not_not.2 (h hj)), if_pos h]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hS))
    field_simp
  · have hne : (S \ H).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact fun h' => h (Finset.sdiff_eq_empty_iff_subset.1 h')
    have hne' : ((S \ H).card : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [← Finset.sum_inter_add_sum_sdiff S H]
    rw [Finset.sum_eq_zero, zero_add]
    · have : ∀ j ∈ S \ H, countIC p H S (S.erase j) = weightD p H S := by
        intro j hj
        obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hj
        rw [ic_erase p H S j a1, if_pos a2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      unfold weightD
      have hsub : S \ H ⊆ Finset.univ \ H :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Finset.card_le_card hsub)).ne'
      field_simp
    · intro j hj
      obtain ⟨a1, a2⟩ := Finset.mem_inter.1 hj
      rw [ic_erase p H S j a1, if_neg (not_not.2 a2), if_neg h]

theorem flow_cons (p : ℝ) (H S : Finset (Fin m)) (hS : S ≠ ∅) :
    ∑ S', countIC p H S S' = setPmf p m S + ∑ S', countIC p H S' S := by
  have hsub : S \ H ⊆ Finset.univ \ H := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
  have hle := Finset.card_le_card hsub
  have p2 : (((Finset.univ \ H).card.choose (S \ H).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hb := binGe_succ (Finset.univ \ H).card (1 - p) (S \ H).card hle
  unfold binPmf at hb
  rw [sub_sub_cancel] at hb
  rw [out_total p H S hS, in_total, pmf_split p H S]
  split_ifs with h
  · have h0 : (S \ H).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact h
    have h1 : S ∩ H = S := Finset.inter_eq_left.2 h
    rw [h0, binGe_zero] at hb
    rw [h0, h1, mass_eq p H S]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, div_one]
      at hb ⊢
    linear_combination (fH p H S) * hb
  · rw [hb, add_zero]
    field_simp

theorem flow37 (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (H : Finset (Fin m)) :
    (countFlow p m H).IsFlow (twoPoint a b p m) ∧
    ∀ (S : Finset (Fin m)) (j : Fin m),
      (j ∈ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j = b) ∧
      (j ∉ S → j ∉ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        phi a b p ((Finset.univ \ H).card - (S \ H).card) (S \ H).card) ∧
      (j ∉ S → j ∈ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j ≤ a) := by
  have hq : 0 < 1 - p := by linarith
  have hpmf : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  refine ⟨⟨fun S' S => ic_nonneg p hp0 hp1 H S' S, ?_, ?_⟩, ?_⟩
  · intro S
    simp only [countFlow]
    split_ifs
    · exact add_nonneg (hpmf _).le (Finset.sum_nonneg fun j _ => ic_nonneg p hp0 hp1 H _ _)
    · exact le_rfl
  · intro S
    simp only [countFlow, twoPoint]
    by_cases hS : S = ∅
    · subst hS
      rw [if_pos rfl, out_sum, Finset.sum_empty, zero_add]
      congr 1
      have h0 := in_sum p H ∅ (fun _ => 1)
      simp only [mul_one, Finset.sdiff_empty, insert_empty_eq] at h0
      exact h0.symm
    · rw [if_neg hS, add_zero]
      exact flow_cons p H S hS
  · intro S j
    have hv : (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        setVal a b S j - 1 / setPmf p m S *
          ∑ k ∈ Finset.univ \ S, countIC p H (insert k S) S *
            (setVal a b (insert k S) j - setVal a b S j) := by
      unfold Flow.virtualValue
      simp only [countFlow, twoPoint]
      rw [in_sum p H S (fun S' => setVal a b S' j - setVal a b S j)]
    have hout : j ∉ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        a - 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by
      intro hj
      rw [hv, Finset.sum_eq_single_of_mem j (by simpa using hj)]
      · simp [setVal, hj]
      · intro k _ hk
        simp [setVal, hj, Ne.symm hk]
    refine ⟨fun hj => ?_, fun hj hH => ?_, fun hj hH => ?_⟩
    · rw [hv, Finset.sum_eq_zero]
      · simp [setVal, hj]
      · intro k _
        simp [setVal, hj]
    · rw [hout hj, ic_insert p H S j hj, if_pos hH, pmf_split p H S]
      have key := weightD_insert p H S j hj hH
      have hF := fH_pos p hp0 hp1 H (S ∩ H)
      have h2 : (S \ H).card + 1 ≤ (Finset.univ \ H).card := by
        rw [← Finset.card_insert_of_notMem (a := j) (s := S \ H)
          (fun h => hj (Finset.mem_sdiff.1 h).1)]
        refine Finset.card_le_card (Finset.insert_subset (by simpa using hH) ?_)
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
      set d := (Finset.univ \ H).card
      set r := (S \ H).card
      have p2 : (0 : ℝ) < (d.choose r : ℕ) := by
        exact_mod_cast Nat.choose_pos (by omega : r ≤ d)
      have p4 : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by
        have : 0 < d - r := by omega
        exact_mod_cast this
      unfold phi binPmf
      rw [if_neg (by omega : d - r ≠ 0), Nat.sub_add_cancel (by omega : r ≤ d), binGt_eq,
        sub_sub_cancel]
      have hw : weightD p H (insert j S) =
          fH p H (S ∩ H) * binGe d (1 - p) (r + 1) / (d.choose r : ℝ) / ((d - r : ℕ) : ℝ) := by
        rw [← key]; field_simp
      rw [hw]
      field_simp
    · rw [hout hj]
      have h1 := ic_nonneg p hp0 hp1 H (insert j S) S
      have h2 := hpmf S
      have h3 : 0 < b - a := sub_pos.2 hab
      have : 0 ≤ 1 / setPmf p m S * (countIC p H (insert j S) S * (b - a)) := by positivity
      linarith

end F37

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

section L34
variable {n m : ℕ}

theorem posMax_le {n : ℕ} (g : Fin n → ℝ) (z : ℝ) (h0 : 0 ≤ z) (h : ∀ i, g i ≤ z) :
    posMax g ≤ z := by
  unfold posMax
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h0
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact h i

theorem binPmf_succ (N : ℕ) (q : ℝ) (k : ℕ) :
    binPmf (N + 1) q (k + 1) = ((N : ℝ) + 1) * q / ((k : ℝ) + 1) * binPmf N q k := by
  unfold binPmf
  have h : (((N + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = ((N : ℝ) + 1) * (N.choose k : ℕ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.add_sub_add_right, pow_succ]
  field_simp
  linear_combination (1 - q) ^ (N - k) * q ^ k * q * h

theorem binPmf_pos (N : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (k : ℕ) (hk : k ≤ N) :
    0 < binPmf N q k := by
  unfold binPmf
  have h2 : 0 < 1 - q := by linarith
  have h3 : (0 : ℝ) < (N.choose k : ℕ) := by exact_mod_cast Nat.choose_pos hk
  positivity

theorem binGt_succ_le (N : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (r : ℕ) :
    binGt (N + 1) q (r + 1) ≤ ((N : ℝ) + 1) * q / ((r : ℝ) + 1) * binGt N q r := by
  unfold binGt
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', if_neg (by omega), add_zero,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : r < k
  · rw [if_pos (by omega), if_pos hk, binPmf_succ]
    refine mul_le_mul_of_nonneg_right ?_ (binPmf_nonneg N q h0.le h1.le k)
    have : (r : ℝ) ≤ k := by exact_mod_cast hk.le
    gcongr
  · rw [if_neg (by omega), if_neg hk, mul_zero]

theorem phi_le (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c r : ℕ) :
    phi a b p c r ≤ a := by
  unfold phi
  split_ifs
  · exact ha.le
  · have h1 : 0 ≤ binGt (c + r) (1 - p) r := binGe_nonneg _ _ (by linarith) (by linarith) _
    have h2 := binPmf_nonneg (c + r) (1 - p) (by linarith) (by linarith) r
    have h3 : 0 < b - a := sub_pos.2 hab
    have : 0 ≤ (b - a) * binGt (c + r) (1 - p) r / ((c : ℝ) * binPmf (c + r) (1 - p) r) := by
      positivity
    linarith

theorem phi_mono (a b p : ℝ) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ) :
    Monotone (phi a b p c) := by
  refine monotone_nat_of_le_succ fun r => ?_
  unfold phi
  split_ifs with hc
  · exact le_rfl
  · have hq0 : 0 < 1 - p := by linarith
    have hq1 : 1 - p < 1 := by linarith
    have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
    have h1 := binGt_succ_le (c + r) (1 - p) hq0 hq1 r
    have h2 := binPmf_succ (c + r) (1 - p) r
    have h3 := binPmf_pos (c + r) (1 - p) hq0 hq1 r (by omega)
    have h5 : 0 < b - a := sub_pos.2 hab
    rw [← add_assoc, h2]
    set K : ℝ := (((c + r : ℕ) : ℝ) + 1) * (1 - p) / ((r : ℝ) + 1) with hK
    have hKpos : 0 < K := by rw [hK]; positivity
    refine sub_le_sub_left ?_ a
    calc (b - a) * binGt (c + r + 1) (1 - p) (r + 1) / (↑c * (K * binPmf (c + r) (1 - p) r))
        ≤ (b - a) * (K * binGt (c + r) (1 - p) r) / (↑c * (K * binPmf (c + r) (1 - p) r)) := by
          gcongr
      _ = _ := by field_simp

theorem prob_low (p : ℝ) (j : Fin m) :
    ∑ S : Finset (Fin m), (if j ∈ S then 0 else setPmf p m S) = p := by
  have h1 : ∀ S : Finset (Fin m), (if j ∈ S then 0 else setPmf p m S) =
      ∏ k, (if k ∈ S then (if k = j then 0 else 1 - p) else p) := by
    intro S
    split_ifs with h
    · rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      rw [if_pos h, if_pos rfl]
    · rw [setPmf_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k ∈ S
      · rw [if_pos hk, if_pos hk, if_neg (fun h' : k = j => h (h' ▸ hk))]
      · rw [if_neg hk, if_neg hk]
  simp_rw [h1]
  have h2 := Finset.prod_add (fun k : Fin m => if k = j then (0 : ℝ) else 1 - p) (fun _ => p)
    Finset.univ
  rw [Finset.powerset_univ] at h2
  have h3 : ∀ S : Finset (Fin m), ∏ k, (if k ∈ S then (if k = j then 0 else 1 - p) else p) =
      (∏ k ∈ S, if k = j then (0 : ℝ) else 1 - p) * ∏ _k ∈ Finset.univ \ S, p := by
    intro S
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff]
  simp_rw [h3]
  rw [← h2, Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ hk
    simp [hk]

theorem expect_low (n m : ℕ) (p : ℝ) :
    ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) * (numLow S : ℝ) = m * p ^ n := by
  have h1 : ∀ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) * (numLow S : ℝ) =
      ∑ j, ∏ i, (if j ∈ S i then 0 else setPmf p m (S i)) := by
    intro S
    have : (numLow S : ℝ) = ∑ j : Fin m, if ∀ i, j ∉ S i then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      unfold numLow
      congr 2
      ext j; simp [allLow]
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [mul_one]
      exact Finset.prod_congr rfl fun i _ => (if_neg (h i)).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [mul_zero]
      exact (Finset.prod_eq_zero (f := fun i => if j ∈ S i then 0 else setPmf p m (S i))
        (Finset.mem_univ i) (if_pos hi)).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j : Fin m, ∑ S : Fin n → Finset (Fin m),
      ∏ i, (if j ∈ S i then 0 else setPmf p m (S i)) = p ^ n := by
    intro j
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Finset (Fin m))))
      (fun _ S => if j ∈ S then 0 else setPmf p m S)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp_rw [prob_low p j]
    simp
  simp_rw [h2]
  simp

theorem profile_sum (n m : ℕ) (p : ℝ) :
    ∑ S : Fin n → Finset (Fin m), ∏ i, setPmf p m (S i) = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Finset (Fin m))))
      (fun _ S => setPmf p m S)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp_rw [setPmf_sum]
  simp

def oppH (S : Fin n → Finset (Fin m)) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.erase i).biUnion S

theorem oppH_update (S : Fin n → Finset (Fin m)) (i : Fin n) (t : Finset (Fin m)) :
    oppH (Function.update S i t) i = oppH S i := by
  unfold oppH
  refine Finset.biUnion_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem low_card (S : Fin n → Finset (Fin m)) (i : Fin n) :
    (Finset.univ \ oppH S i).card - (S i \ oppH S i).card = numLow S := by
  rw [← Finset.card_sdiff_of_subset
    (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)]
  unfold numLow
  congr 1
  ext j
  simp only [oppH, allLow, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase, and_true, not_exists, not_and, not_forall, not_not]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    by_cases hki : k = i
    · subst hki
      obtain ⟨x, hx, hx'⟩ := h2 hk
      exact h1 x hx hx'
    · exact h1 k hki hk
  · intro h
    exact ⟨fun k _ => h k, fun h' => absurd h' (h i)⟩

theorem lem34 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (M : Mechanism (Finset (Fin m)) n m) (hM : M.Feasible) (hIC : M.DSIC_IR (twoPoint a b p m)) :
    M.Rev (twoPoint a b p m) ≤ revFormula a b p n m := by
  have hq : 0 < 1 - p := by linarith
  have hpos : ∀ S : Finset (Fin m), 0 < setPmf p m S := by
    intro S; unfold setPmf; positivity
  have hprior : (twoPoint a b p m).IsPrior := ⟨hpos, setPmf_sum p m⟩
  have h := (cor24 (twoPoint a b p m) hprior M hM hIC
    (fun i S => countFlow p m (oppH S i))
    (fun i S => (flow37 a b p hab hp0 hp1 m _).1)
    (fun i S t => by simp only [oppH_update])).1
  refine h.trans ?_
  have hb : 0 < b := ha.trans hab
  have key : ∀ S : Fin n → Finset (Fin m),
      ∑ j, posMax (fun i => (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) ≤
        ((m : ℝ) - numLow S) * b + (numLow S : ℝ) * max (phi a b p (numLow S) (maxExcl S)) 0 := by
    intro S
    have hj : ∀ j, posMax (fun i =>
        (countFlow p m (oppH S i)).virtualValue (twoPoint a b p m) (S i) j) ≤
        b + (if j ∈ allLow S then (max (phi a b p (numLow S) (maxExcl S)) 0 - b) else 0) := by
      intro j
      split_ifs with hL
      · rw [add_sub_cancel]
        refine posMax_le _ _ (le_max_right _ _) fun i => ?_
        have hL' : ∀ k, j ∉ S k := by simpa [allLow] using hL
        have hH : j ∉ oppH S i := by
          simp only [oppH, Finset.mem_biUnion, not_exists, not_and]
          exact fun k _ => hL' k
        rw [((flow37 a b p hab hp0 hp1 m (oppH S i)).2 (S i) j).2.1 (hL' i) hH, low_card]
        refine (phi_mono a b p hab hp0 hp1 (numLow S) ?_).trans (le_max_left _ _)
        exact Finset.le_sup (f := exclCount S) (Finset.mem_univ i)
      · rw [add_zero]
        refine posMax_le _ _ hb.le fun i => ?_
        have hf := (flow37 a b p hab hp0 hp1 m (oppH S i)).2 (S i) j
        by_cases h1 : j ∈ S i
        · exact (hf.1 h1).le
        · by_cases h2 : j ∈ oppH S i
          · exact (hf.2.2 h1 h2).trans hab.le
          · rw [hf.2.1 h1 h2]
            exact (phi_le a b p ha hab hp0 hp1 _ _).trans hab.le
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    unfold numLow
    ring
  calc _ ≤ ∑ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
        (((m : ℝ) - numLow S) * b +
          (numLow S : ℝ) * max (phi a b p (numLow S) (maxExcl S)) 0) :=
        Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (key S)
          (Finset.prod_nonneg fun i _ => (hpos _).le)
    _ = revFormula a b p n m := by
        unfold revFormula
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        have e : ∀ S : Fin n → Finset (Fin m), (∏ i, setPmf p m (S i)) *
            (((m : ℝ) - numLow S) * b) = m * b * (∏ i, setPmf p m (S i)) -
              b * ((∏ i, setPmf p m (S i)) * (numLow S : ℝ)) := fun S => by ring
        simp_rw [e]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, profile_sum, expect_low]
        ring

end L34

theorem solution (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (M : Mechanism (Finset (Fin m)) n m) (hM : M.Feasible) (hIC : M.DSIC_IR (twoPoint a b p m)) :
    M.Rev (twoPoint a b p m) ≤ revFormula a b p n m :=
  lem34 n m a b p ha hab hp0 hp1 M hM hIC
