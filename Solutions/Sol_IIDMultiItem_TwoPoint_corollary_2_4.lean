import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Flow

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

theorem solution {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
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
