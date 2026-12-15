import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace CEDEEM

noncomputable def rho3 : WildeQIT.FinDist (Fin 3) where
  prob _ := 1/3
  nonneg _ := by norm_num
  sum_eq_one := by simp

noncomputable def rew : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1/2, 1/4], ![0, 1/2, 1], ![0, 1/8, 1/4]]

noncomputable def cm : Model (Fin 3) (Fin 3) where
  rho := rho3
  rho_pos _ := by simp [rho3]
  kappa := 0
  capacity _ := 2
  capacity_pos _ _ := by norm_num
  reward := rew
  reward_range i j := by
    fin_cases i <;> fin_cases j <;> simp [rew] <;> norm_num
  empty_reward i := by fin_cases i <;> simp [rew]
  distinct_rows := by
    intro a b h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    fin_cases a <;> fin_cases b <;> simp [rew] at h1 h2 ⊢ <;> norm_num at h1 h2

@[simp] lemma cm_reward : cm.reward = rew := rfl
@[simp] lemma cm_kappa : cm.kappa = 0 := rfl

lemma imb : Imbalance cm := by
  intro s t hs ht
  simp only [cm, rho3, Finset.sum_const, nsmul_eq_mul]
  have h1 : 1 ≤ s.card := Finset.card_pos.mpr hs
  have h2 : s.card ≤ 3 := by simpa using Finset.card_le_univ s
  have h1' : (1:ℝ) ≤ s.card := by exact_mod_cast h1
  have h2' : (s.card:ℝ) ≤ 3 := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos t.card with h | h
  · rw [h]; intro e; norm_num at e; exact hs.ne_empty e
  · have h' : (1:ℝ) ≤ t.card := by exact_mod_cast h
    intro e; linarith

lemma price_zero (j : Fin 3) : price cm j = 0 := by
  unfold price dualStar chooseOr
  split_ifs with h
  · have hz := Classical.choose_spec h
    set z := Classical.choose h
    let w : Fin 3 ⊕ Fin 3 → ℝ := fun x => match x with
      | .inl _ => 0
      | .inr i => ![1/2, 1, 1/4] i
    have hw : DualFeasible cm w := by
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · rintro (x | x)
        · simp [w]
        · fin_cases x <;> simp [w] <;> norm_num
      · rintro ⟨i, k⟩
        fin_cases i <;> fin_cases k <;>
          simp [PrimalDual.FinitePrimalDual.primalConstraintValue, benchmarkDual,
            Fintype.sum_sum_type, Fin.sum_univ_three, w, cm, rew] <;> norm_num
    have hle := hz.2 w hw
    have hf := hz.1.1
    have hk := hz.1.2
    have c := hf.2
    have n := hf.1
    have c02 := c (0, 1)
    have c12 := c (1, 2)
    have c22 := c (2, 2)
    simp [PrimalDual.FinitePrimalDual.primalConstraintValue, benchmarkDual,
      Fintype.sum_sum_type, Fin.sum_univ_three, cm, rew] at c02 c12 c22
    simp [PrimalDual.FinitePrimalDual.primalObjective, benchmarkDual,
      Fintype.sum_sum_type, Fin.sum_univ_three, cm, rew, w, rho3] at hle
    have n1 := n (.inl 1)
    have n2 := n (.inl 2)
    fin_cases j
    · exact hk
    · simp; linarith
    · simp; linarith
  · rfl

lemma sSup_fin3 (f : Fin 3 → ℝ) (j0 : Fin 3) (h : ∀ j, f j ≤ f j0) :
    sSup (Set.range f) = f j0 :=
  IsGreatest.csSup_eq ⟨⟨j0, rfl⟩, by rintro _ ⟨j, rfl⟩; exact h j⟩

lemma U_eq (i : Fin 3) : U cm i = ![1/2, 1, 1/4] i := by
  unfold U
  simp only [price_zero, sub_zero]
  fin_cases i
  · rw [sSup_fin3 _ 1] <;> [simp [cm, rew]; (intro j; fin_cases j <;> simp [cm, rew] <;> norm_num)]
  · rw [sSup_fin3 _ 2] <;> [simp [cm, rew]; (intro j; fin_cases j <;> simp [cm, rew] <;> norm_num)]
  · rw [sSup_fin3 _ 2] <;> [simp [cm, rew]; (intro j; fin_cases j <;> simp [cm, rew] <;> norm_num)]

lemma mem_best (i j : Fin 3) : j ∈ bestJobs cm i ↔ rew i j = ![1/2, 1, 1/4] i := by
  simp [bestJobs, U_eq, price_zero]

lemma mem_strong (i' : Fin 3) : i' ∈ strong cm 0 ↔ i' ≠ 0 := by
  constructor
  · rintro ⟨j, hj, hj'⟩ rfl; exact hj' hj
  · intro h
    refine ⟨1, ?_, ?_⟩
    · rw [mem_best]; simp [rew]
    · rw [mem_best]; fin_cases i' <;> simp [rew] at h ⊢ <;> norm_num

lemma rate_eq (a : WildeQIT.FinDist (Fin 3)) :
    learningRate cm 0 a = information cm a 0 1 ⊓ information cm a 0 2 := by
  unfold learningRate
  apply le_antisymm
  · exact le_inf (iInf_le_of_le ⟨1, (mem_strong 1).2 (by decide)⟩ le_rfl)
      (iInf_le_of_le ⟨2, (mem_strong 2).2 (by decide)⟩ le_rfl)
  · apply le_iInf
    rintro ⟨i', hi'⟩
    rw [mem_strong] at hi'
    fin_cases i'
    · exact absurd rfl hi'
    · exact inf_le_left
    · exact inf_le_right

noncomputable def kk : ℝ := 1/2 * Real.log ((1/2) / (1/8)) + (1 - 1/2) * Real.log ((1 - 1/2) / (1 - 1/8))

lemma kk_pos : 0 < kk := by
  unfold kk
  have h1 : Real.log ((1/2:ℝ) / (1/8)) = Real.log 4 := by norm_num
  have h2 : Real.log ((1 - 1/2:ℝ) / (1 - 1/8)) = - Real.log (7/4) := by
    rw [← Real.log_inv]; norm_num
  rw [h1, h2]
  have : Real.log (7/4) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

lemma info1 (a : WildeQIT.FinDist (Fin 3)) :
    information cm a 0 1 = ENNReal.ofReal (a.prob 2) * ⊤ := by
  simp [information, Fin.sum_univ_three, bernoulliKL, cm, rew]

lemma info2 (a : WildeQIT.FinDist (Fin 3)) :
    information cm a 0 2 = ENNReal.ofReal (a.prob 1) * ENNReal.ofReal kk := by
  simp [information, Fin.sum_univ_three, bernoulliKL, cm, rew, kk]

lemma cost_eq (a : WildeQIT.FinDist (Fin 3)) :
    learningCost cm 0 a = a.prob 0 / 2 + a.prob 2 / 4 := by
  simp [learningCost, Fin.sum_univ_three, U_eq, price_zero, rew]
  have := a.sum_eq_one
  simp [Fin.sum_univ_three] at this
  linarith

lemma ratio_top (a : WildeQIT.FinDist (Fin 3)) (h : a.prob 1 = 0 ∨ a.prob 2 = 0) :
    learningRatio cm 0 a = ⊤ := by
  have : learningRate cm 0 a = 0 := by
    rw [rate_eq, info1, info2]
    rcases h with h | h <;> simp [h]
  simp [learningRatio, this]

lemma ratio_pos (a : WildeQIT.FinDist (Fin 3)) (h1 : 0 < a.prob 1) (h2 : 0 < a.prob 2) :
    learningRatio cm 0 a =
      ENNReal.ofReal ((a.prob 0 / 2 + a.prob 2 / 4) / (a.prob 1 * kk)) := by
  have hk := kk_pos
  have hr : learningRate cm 0 a = ENNReal.ofReal (a.prob 1 * kk) := by
    rw [rate_eq, info1, info2, ENNReal.ofReal_mul h1.le]
    have : ENNReal.ofReal (a.prob 2) * ⊤ = ⊤ :=
      ENNReal.mul_top (by simpa using h2)
    rw [this, top_inf_eq]
  have hne : learningRate cm 0 a ≠ 0 := by
    rw [hr]; simpa using mul_pos h1 hk
  rw [learningRatio, if_neg hne, hr, cost_eq, ENNReal.ofReal_div_of_pos (mul_pos h1 hk)]

noncomputable def bt (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : WildeQIT.FinDist (Fin 3) where
  prob := ![0, 1 - t/2, t/2]
  nonneg j := by fin_cases j <;> simp <;> linarith
  sum_eq_one := by simp [Fin.sum_univ_three]

lemma not_attained (a : WildeQIT.FinDist (Fin 3)) : learningRatio cm 0 a ≠ Ci cm 0 := by
  intro h
  have hle : ∀ b, learningRatio cm 0 a ≤ learningRatio cm 0 b := fun b => by
    rw [h]; exact iInf_le _ b
  have hk := kk_pos
  have hs := a.sum_eq_one
  simp only [Fin.sum_univ_three] at hs
  have n0 := a.nonneg 0
  have n1 := a.nonneg 1
  have n2 := a.nonneg 2
  by_cases hc : a.prob 1 = 0 ∨ a.prob 2 = 0
  · have := hle (bt 1 one_pos le_rfl)
    rw [ratio_top a hc, ratio_pos _ (by simp [bt]; norm_num) (by simp [bt])] at this
    exact absurd this (by simp)
  · push_neg at hc
    have h1 : 0 < a.prob 1 := lt_of_le_of_ne n1 (Ne.symm hc.1)
    have h2 : 0 < a.prob 2 := lt_of_le_of_ne n2 (Ne.symm hc.2)
    have ht1 : a.prob 2 ≤ 1 := by linarith
    have := hle (bt (a.prob 2) h2 ht1)
    have hb1 : 0 < (bt (a.prob 2) h2 ht1).prob 1 := by simp [bt]; linarith
    have hb2 : 0 < (bt (a.prob 2) h2 ht1).prob 2 := by simp [bt]; linarith
    rw [ratio_pos a h1 h2, ratio_pos _ hb1 hb2] at this
    have hb : 0 ≤ ((bt (a.prob 2) h2 ht1).prob 0 / 2 + (bt (a.prob 2) h2 ht1).prob 2 / 4) /
        ((bt (a.prob 2) h2 ht1).prob 1 * kk) := by
      have := (bt (a.prob 2) h2 ht1).nonneg 0
      positivity
    have hle' := (ENNReal.ofReal_le_ofReal_iff hb).1 this
    revert hle'
    simp only [bt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [imp_false, not_le, div_lt_div_iff₀ (mul_pos (by linarith) hk) (mul_pos h1 hk)]
    have e1 : a.prob 1 < 1 - a.prob 2 / 2 := by linarith
    have e2 : (0:ℝ) / 2 + a.prob 2 / 2 / 4 < a.prob 0 / 2 + a.prob 2 / 4 := by linarith
    have := mul_lt_mul'' e2 e1 (by positivity) n1
    nlinarith [mul_pos (mul_pos h1 hk) h2]

lemma not_RA : ¬ RatioAttained cm := fun h => by
  obtain ⟨a, ha⟩ := h 0
  exact not_attained a ha

lemma not_CV : ¬ ConfirmationValid cm := fun h => not_attained _ (h 0).1

end CEDEEM

theorem solution : ¬ (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M),
    ConfirmationValid M ∧
    ((0 < C M →
      (∀ pi : ℕ → Policy J, (∀ N, 0 < N → Feasible M N (pi N)) →
        (C M : EReal) ≤ Filter.liminf (scaled M (fun N => W M N (pi N)) false) atTop) ∧
      (∃ N0 : ℕ, 0 < N0 ∧ (∀ N, N0 ≤ N → Feasible M N (deem M N)) ∧
        Filter.limsup (scaled M (fun N => W M N (deem M N)) false) atTop ≤ (C M : EReal))) ∧
    (C M = 0 → ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℕ, 0 < N0 ∧
      (∀ N, N0 ≤ N → Feasible M N (deem M N)) ∧
      Filter.limsup (scaled M (fun N => W M N (deem M N)) true) atTop ≤ (K : EReal)))) := by
  intro h
  exact CEDEEM.not_CV (h CEDEEM.cm CEDEEM.imb).1
