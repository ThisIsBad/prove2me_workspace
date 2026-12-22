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

theorem solution {T : Type} [Fintype T] {n m : ℕ} (Ts : TypeSpace T m) (hTs : Ts.IsPrior)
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
