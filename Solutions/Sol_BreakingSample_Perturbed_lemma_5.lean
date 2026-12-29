import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model
import Definitions.Def_BreakingSample_Perturbed_Sampling
import Definitions.Def_BreakingSample_Perturbed_Absorbing

open MeasureTheory Matrix

namespace L6
open BreakingSample.Perturbed FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

lemma det_reward (π : S → A) (R : S → A → ℝ) (s : S) :
    InducedReward (detPolicy π) R s = R s (π s) := by
  simp [InducedReward, detPolicy]

lemma det_trans (π : S → A) (P : S → A → S → ℝ) (s s' : S) :
    InducedTransition (detPolicy π) P s s' = P s (π s) s' := by
  simp [InducedTransition, detPolicy]

lemma pow_stoch (Q : Matrix S S ℝ) (h0 : ∀ i j, 0 ≤ Q i j) (h1 : ∀ i, ∑ j, Q i j = 1)
    (t : ℕ) : (∀ i j, 0 ≤ (Q ^ t) i j) ∧ ∀ i, ∑ j, (Q ^ t) i j = 1 := by
  induction t with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (h0 k j)
    · simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h1, mul_one]
      exact ih.2 i

lemma occ_eq (π : S → A) (P : S → A → S → ℝ) (s0 : S) (t : ℕ) (x : S) :
    OccupationDist (detPolicy π) P s0 t x = ((policyMatrix P π) ^ t) s0 x := by
  induction t generalizing x with
  | zero => simp [OccupationDist, Matrix.one_apply, eq_comm]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [OccupationDist, ih, det_trans]
    rfl

lemma value_eq (P : S → A → S → ℝ) (R : S → A → ℝ) (γ : ℝ) (π : S → A) (s0 : S) :
    value P R γ π s0 = ∑' t : ℕ, γ ^ t * ((policyMatrix P π ^ t) *ᵥ policyReward R π) s0 := by
  unfold value PolicyValue
  congr 1; funext t; congr 1
  simp only [Matrix.mulVec, dotProduct, occ_eq, det_reward, policyReward]

lemma pm_mulVec (P : S → A → S → ℝ) (π : S → A) (v : S → ℝ) (s : S) :
    (policyMatrix P π *ᵥ v) s = ∑ s', P s (π s) s' * v s' := rfl

variable {P : S → A → S → ℝ} {γ : ℝ}

lemma value_bellman (hP : IsTransitionKernel P) (R : S → A → ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (s0 : S) :
    value P R γ π s0 = R s0 (π s0) + γ * ∑ s', P s0 (π s0) s' * value P R γ π s' := by
  have h0 : ∀ i j, 0 ≤ policyMatrix P π i j := fun i j => (hP i (π i)).1 j
  have h1 : ∀ i, ∑ j, policyMatrix P π i j = 1 := fun i => (hP i (π i)).2
  set Q := policyMatrix P π with hQ
  set r := policyReward R π with hr
  set B := ∑ x, |r x| with hB
  have hbound : ∀ (t : ℕ) (s : S), |((Q ^ t) *ᵥ r) s| ≤ B := by
    intro t s
    obtain ⟨p0, p1⟩ := pow_stoch Q h0 h1 t
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j, (Q ^ t) s j * r j| ≤ ∑ j, |(Q ^ t) s j * r j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, (Q ^ t) s j * |r j| := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [abs_mul, abs_of_nonneg (p0 s j)]
      _ ≤ ∑ j, (Q ^ t) s j * B :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun x => |r x|) (fun x _ => abs_nonneg _)
              (Finset.mem_univ j)) (p0 s j)
      _ = B := by rw [← Finset.sum_mul, p1, one_mul]
  have hsum : ∀ s : S, Summable (fun t : ℕ => γ ^ t * ((Q ^ t) *ᵥ r) s) := by
    intro s
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B)
      fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hbound t s) (pow_nonneg hγ0 t)
  have hpv : ∀ s, value P R γ π s = ∑' t : ℕ, γ ^ t * ((Q ^ t) *ᵥ r) s :=
    fun s => value_eq P R γ π s
  rw [hpv, (hsum s0).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_mulVec]
  have e1 : r s0 = R s0 (π s0) := rfl
  rw [e1]
  congr 1
  simp_rw [hpv]
  have hstep : ∀ t : ℕ, γ ^ (t + 1) * ((Q ^ (t + 1)) *ᵥ r) s0 =
      γ * ∑ s', P s0 (π s0) s' * (γ ^ t * ((Q ^ t) *ᵥ r) s') := by
    intro t
    rw [pow_succ' Q, ← Matrix.mulVec_mulVec, hQ, pm_mulVec]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  simp_rw [hstep]
  rw [tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (fun s' _ => (hsum s').mul_left _)]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [tsum_mul_left]

lemma max_principle (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A) (D : S → ℝ) (hD : ∀ s, D s ≤ γ * ∑ s', P s (π s) s' * D s') :
    ∀ s, D s ≤ 0 := by
  intro s
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ D ⟨s, Finset.mem_univ s⟩
  have h1 : ∑ s', P m (π m) s' * D s' ≤ D m := by
    calc ∑ s', P m (π m) s' * D s' ≤ ∑ s', P m (π m) s' * D m :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) ((hP m (π m)).1 j)
      _ = D m := by rw [← Finset.sum_mul, (hP m (π m)).2, one_mul]
  have h2 := hD m
  have h4 := mul_le_mul_of_nonneg_left h1 hγ0
  have h3 : D m ≤ 0 := by nlinarith
  exact le_trans (hm s (Finset.mem_univ s)) h3

lemma sub_le_value (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (π : S → A) (W : S → ℝ)
    (hW : ∀ s, W s ≤ R s (π s) + γ * ∑ s', P s (π s) s' * W s') :
    ∀ s, W s ≤ value P R γ π s := by
  have := max_principle hP hγ0 hγ1 π (fun s => W s - value P R γ π s) (by
    intro s
    have hb := value_bellman hP R hγ0 hγ1 π s
    have := hW s
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith)
  intro s; linarith [this s]

lemma value_le_super (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (π : S → A) (W : S → ℝ)
    (hW : ∀ s, R s (π s) + γ * ∑ s', P s (π s) s' * W s' ≤ W s) :
    ∀ s, value P R γ π s ≤ W s := by
  have := max_principle hP hγ0 hγ1 π (fun s => value P R γ π s - W s) (by
    intro s
    have hb := value_bellman hP R hγ0 hγ1 π s
    have := hW s
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith)
  intro s; linarith [this s]

lemma exists_opt [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) :
    ∃ π : S → A, ∀ s a, R s a + γ * ∑ s', P s a s' * value P R γ π s' ≤ value P R γ π s := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_max_image (Finset.univ : Finset (S → A))
    (fun π => ∑ s, value P R γ π s) Finset.univ_nonempty
  refine ⟨π, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨s0, a0, h⟩ := hcon
  set π' := Function.update π s0 a0 with hπ'
  have hsub : ∀ s, value P R γ π s ≤
      R s (π' s) + γ * ∑ s', P s (π' s) s' * value P R γ π s' := by
    intro s
    by_cases hs : s = s0
    · subst hs
      have : π' s = a0 := by simp [hπ']
      rw [this]; exact h.le
    · have : π' s = π s := by simp [hπ', Function.update_apply, hs]
      rw [this]; exact (value_bellman hP R hγ0 hγ1 π s).le
  have hle := sub_le_value hP hγ0 hγ1 R π' _ hsub
  have hlt : value P R γ π s0 < value P R γ π' s0 := by
    rw [value_bellman hP R hγ0 hγ1 π' s0]
    have e : π' s0 = a0 := by simp [hπ']
    rw [e]
    have : ∑ s', P s0 a0 s' * value P R γ π s' ≤ ∑ s', P s0 a0 s' * value P R γ π' s' :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) ((hP s0 a0).1 j)
    nlinarith [mul_le_mul_of_nonneg_left this hγ0]
  have hsum : ∑ s, value P R γ π s < ∑ s, value P R γ π' s :=
    Finset.sum_lt_sum (fun s _ => hle s) ⟨s0, Finset.mem_univ _, hlt⟩
  have := hπ π' (Finset.mem_univ _)
  linarith

lemma opt_facts [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) :
    ∃ π : S → A, (∀ s, optValue P R γ s = value P R γ π s) ∧
      (∀ s a, R s a + γ * ∑ s', P s a s' * value P R γ π s' ≤ value P R γ π s) := by
  obtain ⟨π, hπ⟩ := exists_opt hP hγ0 hγ1 R
  refine ⟨π, fun s => ?_, hπ⟩
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun π2 _ => ?_
    exact value_le_super hP hγ0 hγ1 R π2 (fun s => value P R γ π s) (fun s => hπ s (π2 s)) s
  · exact Finset.le_sup' (fun π => value P R γ π s) (Finset.mem_univ π)

lemma optQ_le [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (s : S) (a : A) : optQ P R γ s a ≤ optValue P R γ s := by
  obtain ⟨π, h1, h2⟩ := opt_facts hP hγ0 hγ1 R
  unfold optQ
  simp_rw [h1]
  exact h2 s a

lemma exists_optQ_eq [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (s : S) : ∃ b, optValue P R γ s = optQ P R γ s b := by
  obtain ⟨π, h1, h2⟩ := opt_facts hP hγ0 hγ1 R
  refine ⟨π s, ?_⟩
  unfold optQ
  simp_rw [h1]
  exact value_bellman hP R hγ0 hγ1 π s

lemma optimal_optQ [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (π : S → A) (hopt : IsOptimal P R γ π) (s : S) :
    optQ P R γ s (π s) = optValue P R γ s := by
  have h : ∀ s, optValue P R γ s = value P R γ π s := fun s => (hopt s).symm
  unfold optQ
  simp_rw [h]
  exact (value_bellman hP R hγ0 hγ1 π s).symm

lemma optValue_mono [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R R' : S → A → ℝ) (hRR : ∀ s a, R s a ≤ R' s a) (s : S) :
    optValue P R γ s ≤ optValue P R' γ s := by
  refine Finset.sup'_le _ _ fun π _ => ?_
  refine le_trans ?_ (Finset.le_sup' (fun π => value P R' γ π s) (Finset.mem_univ π))
  refine sub_le_value hP hγ0 hγ1 R' π (fun s => value P R γ π s) (fun s => ?_) s
  rw [value_bellman hP R hγ0 hγ1 π s]
  linarith [hRR s (π s)]

lemma optQ_diff [Nonempty A] (R R' : S → A → ℝ) (s : S) (a : A) :
    optQ P R' γ s a = optQ P R γ s a + (R' s a - R s a) +
      γ * ∑ s', P s a s' * (optValue P R' γ s' - optValue P R γ s') := by
  unfold optQ
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma slope [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R R' : S → A → ℝ) (s0 : S) (a0 : A) (Δ : ℝ) (hΔ : 0 < Δ)
    (hR' : ∀ s a, R' s a = R s a + if s = s0 ∧ a = a0 then Δ else 0) (b : A) (hb : b ≠ a0) :
    (optQ P R γ s0 a0 - optQ P R γ s0 b) + (1 - γ) * Δ ≤
      optQ P R' γ s0 a0 - optQ P R' γ s0 b := by
  set D : S → ℝ := fun s => optValue P R' γ s - optValue P R γ s with hDdef
  have hRR : ∀ s a, R s a ≤ R' s a := by
    intro s a; rw [hR']; split_ifs <;> linarith
  have hD0 : ∀ s, 0 ≤ D s := fun s => by
    simp only [hDdef]; linarith [optValue_mono hP hγ0 hγ1 R R' hRR s]
  have hPD0 : ∀ s a, 0 ≤ ∑ s', P s a s' * D s' := fun s a =>
    Finset.sum_nonneg fun j _ => mul_nonneg ((hP s a).1 j) (hD0 j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ D ⟨s0, Finset.mem_univ s0⟩
  have hPDle : ∀ s a, ∑ s', P s a s' * D s' ≤ D m := fun s a => by
    calc ∑ s', P s a s' * D s' ≤ ∑ s', P s a s' * D m :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) ((hP s a).1 j)
      _ = D m := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
  have hM : D m ≤ Δ + γ * ∑ s', P s0 a0 s' * D s' := by
    obtain ⟨c, hc⟩ := exists_optQ_eq hP hγ0 hγ1 R' m
    have hq := optQ_diff (P := P) (γ := γ) R R' m c
    have hle := optQ_le hP hγ0 hγ1 R m c
    have hDm : D m = optValue P R' γ m - optValue P R γ m := rfl
    by_cases hmc : m = s0 ∧ c = a0
    · obtain ⟨rfl, rfl⟩ := hmc
      have : R' m c - R m c = Δ := by rw [hR']; simp
      rw [this] at hq
      linarith
    · have : R' m c - R m c = 0 := by rw [hR']; simp [hmc]
      rw [this] at hq
      have h5 := mul_le_mul_of_nonneg_left (hPDle m c) hγ0
      have h6 : D m ≤ γ * D m := by linarith
      have h7 : D m ≤ 0 := by nlinarith
      have h8 := mul_nonneg hγ0 (hPD0 s0 a0)
      linarith
  have hqa := optQ_diff (P := P) (γ := γ) R R' s0 a0
  have hqb := optQ_diff (P := P) (γ := γ) R R' s0 b
  have ea : R' s0 a0 - R s0 a0 = Δ := by rw [hR']; simp
  have eb : R' s0 b - R s0 b = 0 := by rw [hR']; simp [hb]
  rw [ea] at hqa
  rw [eb] at hqb
  have h1 := mul_le_mul_of_nonneg_left (hPDle s0 b) hγ0
  have h2 := mul_le_mul_of_nonneg_left hM hγ0
  have h3 : γ * (γ * ∑ s', P s0 a0 s' * D s') ≤ γ * ∑ s', P s0 a0 s' * D s' := by
    have := hPD0 s0 a0
    have := mul_nonneg (mul_nonneg hγ0 this) (sub_nonneg.mpr hγ1.le)
    nlinarith
  have hDa : (∑ s', P s0 a0 s' * (optValue P R' γ s' - optValue P R γ s')) =
      ∑ s', P s0 a0 s' * D s' := rfl
  have hDb : (∑ s', P s0 b s' * (optValue P R' γ s' - optValue P R γ s')) =
      ∑ s', P s0 b s' * D s' := rfl
  rw [hDa] at hqa
  rw [hDb] at hqb
  nlinarith

lemma slice [Nonempty A] (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R R' : S → A → ℝ) (s0 : S) (a0 : A) (Δ : ℝ) (hΔ : 0 < Δ)
    (hR' : ∀ s a, R' s a = R s a + if s = s0 ∧ a = a0 then Δ else 0) (τ : ℝ)
    (h1 : optValue P R γ s0 ≤ optQ P R γ s0 a0)
    (h2 : ∃ b, b ≠ a0 ∧ optValue P R' γ s0 ≤ optQ P R' γ s0 b + τ) : (1 - γ) * Δ ≤ τ := by
  obtain ⟨b, hb, hb2⟩ := h2
  have := slope hP hγ0 hγ1 R R' s0 a0 Δ hΔ hR' b hb
  have := optQ_le hP hγ0 hγ1 R s0 b
  have := optQ_le hP hγ0 hγ1 R' s0 a0
  linarith

lemma value_resolvent (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (π : S → A) :
    (fun s => value P R γ π s) = BreakingSample.Perturbed.resolvent P γ π *ᵥ policyReward R π := by
  have hlin : ∀ v : S → ℝ, ((1 - γ • policyMatrix P π) *ᵥ v) =
      fun s => v s - γ * ∑ s', P s (π s) s' * v s' := by
    intro v
    funext s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pm_mulVec]
  have hunit : IsUnit (1 - γ • policyMatrix P π) := by
    refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
    simp only [hlin] at hvw
    have hfix : ∀ s, (v s - w s) = γ * ∑ s', P s (π s) s' * (v s' - w s') := by
      intro s
      have := congrFun hvw s
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have h1 := max_principle hP hγ0 hγ1 π (fun s => v s - w s) (fun s => (hfix s).le)
    have h2 := max_principle hP hγ0 hγ1 π (fun s => w s - v s) (fun s => by
      have := hfix s
      simp only [mul_sub, Finset.sum_sub_distrib] at this ⊢
      linarith)
    funext s
    linarith [h1 s, h2 s]
  have hdet : IsUnit (1 - γ • policyMatrix P π).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hMV : (1 - γ • policyMatrix P π) *ᵥ (fun s => value P R γ π s) = policyReward R π := by
    rw [hlin]
    funext s
    have := value_bellman hP R hγ0 hγ1 π s
    simp only [policyReward]
    linarith
  unfold BreakingSample.Perturbed.resolvent
  rw [← hMV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]


/-! ## Resolvent facts for a general kernel -/

section Res
variable {K : S → A → S → ℝ}

lemma one_sub_mulVec (K : S → A → S → ℝ) (γ : ℝ) (π : S → A) (v : S → ℝ) :
    ((1 - γ • policyMatrix K π) *ᵥ v) = fun s => v s - γ * ∑ s', K s (π s) s' * v s' := by
  funext s
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pm_mulVec]

lemma res_unit (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) :
    IsUnit (1 - γ • policyMatrix K π) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  simp only [one_sub_mulVec] at hvw
  have hfix : ∀ s, (v s - w s) = γ * ∑ s', K s (π s) s' * (v s' - w s') := by
    intro s
    have := congrFun hvw s
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have h1 := max_principle hK hγ0 hγ1 π (fun s => v s - w s) (fun s => (hfix s).le)
  have h2 := max_principle hK hγ0 hγ1 π (fun s => w s - v s) (fun s => by
    have := hfix s
    simp only [mul_sub, Finset.sum_sub_distrib] at this ⊢
    linarith)
  funext s
  linarith [h1 s, h2 s]

lemma res_fix (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (h : S → ℝ) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s =
      h s + γ * ∑ s', K s (π s) s' * (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s' := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (res_unit hK hγ0 hγ1 π)
  have : (1 - γ • policyMatrix K π) *ᵥ (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) = h := by
    unfold BreakingSample.Perturbed.resolvent
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 := congrFun this s
  rw [one_sub_mulVec] at h2
  simp only at h2
  linarith

lemma res_uniq (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (h X : S → ℝ) (hX : ∀ s, X s = h s + γ * ∑ s', K s (π s) s' * X s') :
    X = BreakingSample.Perturbed.resolvent K γ π *ᵥ h := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (res_unit hK hγ0 hγ1 π)
  have hMV : (1 - γ • policyMatrix K π) *ᵥ X = h := by
    rw [one_sub_mulVec]; funext s; linarith [hX s]
  unfold BreakingSample.Perturbed.resolvent
  rw [← hMV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

lemma res_nonneg (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (h : S → ℝ) (hh : ∀ s, 0 ≤ h s) (s : S) :
    0 ≤ (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s := by
  have := max_principle hK hγ0 hγ1 π
    (fun s => -(BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s) (by
    intro s
    have h1 := res_fix hK hγ0 hγ1 π h s
    have h2 := hh s
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith)
  linarith [this s]

lemma res_entry_nonneg (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (s j : S) : 0 ≤ BreakingSample.Perturbed.resolvent K γ π s j := by
  have := res_nonneg hK hγ0 hγ1 π (fun k => if k = j then 1 else 0)
    (fun k => by split_ifs <;> norm_num) s
  simpa [Matrix.mulVec, dotProduct] using this

lemma res_row (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A) (s : S) :
    ∑ j, BreakingSample.Perturbed.resolvent K γ π s j = 1 / (1 - γ) := by
  have h1g : 1 - γ ≠ 0 := by linarith
  have := res_uniq hK hγ0 hγ1 π (fun _ => 1) (fun _ => 1 / (1 - γ)) (by
    intro s
    rw [← Finset.sum_mul, (hK s (π s)).2]
    field_simp; ring)
  have h2 := congrFun this s
  simp only [Matrix.mulVec, dotProduct, mul_one] at h2
  linarith

lemma res_mono (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (h h' : S → ℝ) (hle : ∀ s, h s ≤ h' s) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s ≤
      (BreakingSample.Perturbed.resolvent K γ π *ᵥ h') s :=
  Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hle j) (res_entry_nonneg hK hγ0 hγ1 π s j)

lemma res_const (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (c : ℝ) (s : S) : (BreakingSample.Perturbed.resolvent K γ π *ᵥ fun _ => c) s = c / (1 - γ) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_mul, res_row hK hγ0 hγ1 π s]; ring

lemma res_le (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (h : S → ℝ) (c : ℝ) (hle : ∀ s, h s ≤ c) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ h) s ≤ c / (1 - γ) := by
  rw [← res_const hK hγ0 hγ1 π c s]; exact res_mono hK hγ0 hγ1 π _ _ hle s

lemma mulVec_lin (M : Matrix S S ℝ) (a b : ℝ) (f g : S → ℝ) (s : S) :
    (M *ᵥ fun j => a * f j + b * g j) s = a * (M *ᵥ f) s + b * (M *ᵥ g) s := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma var_eq (K : S → A → S → ℝ) (hK : IsTransitionKernel K) (π : S → A) (W : S → ℝ) (s : S) :
    varPi K π W s = ∑ s', K s (π s) s' * (W s' - ∑ j, K s (π s) j * W j) ^ 2 := by
  unfold varPi varP
  have h1 : ∀ μ : ℝ, ∑ s', K s (π s) s' * (W s' - μ) ^ 2 =
      ∑ s', K s (π s) s' * W s' ^ 2 - 2 * μ * ∑ s', K s (π s) s' * W s' +
        μ ^ 2 * ∑ s', K s (π s) s' := by
    intro μ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [h1 (∑ j, K s (π s) j * W j), (hK s (π s)).2]; ring

lemma var_nonneg (hK : IsTransitionKernel K) (π : S → A) (W : S → ℝ) (s : S) :
    0 ≤ varPi K π W s := by
  rw [var_eq K hK π W s]
  exact Finset.sum_nonneg fun j _ => mul_nonneg ((hK s (π s)).1 j) (sq_nonneg _)

lemma var_le_sq (hK : IsTransitionKernel K) (π : S → A) (W : S → ℝ) (M : ℝ)
    (hW : ∀ s, |W s| ≤ M) (s : S) : varPi K π W s ≤ M ^ 2 := by
  unfold varPi varP
  have : ∑ s', K s (π s) s' * W s' ^ 2 ≤ ∑ s', K s (π s) s' * M ^ 2 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by have := hW j; nlinarith [abs_nonneg (W j), sq_abs (W j)]) ((hK s (π s)).1 j)
  rw [← Finset.sum_mul, (hK s (π s)).2, one_mul] at this
  nlinarith [sq_nonneg (∑ s', K s (π s) s' * W s')]

/-- The total-variance bound `(I-γP)⁻¹ Var(W) ≤ M²/γ` for `W = (I-γP)⁻¹ u`, `u ≥ 0`, `W ≤ M`. -/
lemma var_bound (hK : IsTransitionKernel K) (hγ0' : 0 < γ) (hγ1 : γ < 1) (π : S → A)
    (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) (M : ℝ)
    (hM : ∀ s, (BreakingSample.Perturbed.resolvent K γ π *ᵥ u) s ≤ M) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ
      varPi K π (BreakingSample.Perturbed.resolvent K γ π *ᵥ u)) s ≤ M ^ 2 / γ := by
  have hγ0 := hγ0'.le
  set R := BreakingSample.Perturbed.resolvent K γ π with hR
  set W := R *ᵥ u with hW
  have hW0 : ∀ s, 0 ≤ W s := res_nonneg hK hγ0 hγ1 π u hu
  have hfix : ∀ s, W s = u s + γ * ∑ s', K s (π s) s' * W s' := res_fix hK hγ0 hγ1 π u
  set D : S → ℝ := fun s => W s ^ 2 - γ * ∑ s', K s (π s) s' * W s' ^ 2 with hD
  have hpt : ∀ s, γ * varPi K π W s + 1 * D s ≤ 2 * M * u s + 0 * u s := by
    intro s
    unfold varPi varP
    simp only [hD]
    have h1 := hfix s
    have hm : γ * (∑ s', K s (π s) s' * W s') = W s - u s := by linarith
    have h2 : (W s - u s) ^ 2 ≤ γ * (∑ s', K s (π s) s' * W s') ^ 2 := by
      rw [← hm]
      have := sq_nonneg (∑ s', K s (π s) s' * W s')
      have : γ ^ 2 ≤ γ := by nlinarith
      nlinarith
    have h3 : u s * W s ≤ M * u s := by nlinarith [hu s, hM s]
    nlinarith [sq_nonneg (u s)]
  have hDR : R *ᵥ D = fun s => W s ^ 2 :=
    (res_uniq hK hγ0 hγ1 π D (fun s => W s ^ 2) (fun s => by simp only [hD]; ring)).symm
  have hmono := res_mono hK hγ0 hγ1 π _ _ hpt s
  rw [mulVec_lin, mulVec_lin, hDR] at hmono
  simp only [one_mul, zero_mul, add_zero] at hmono
  have hWs := hM s
  have hRR : (R *ᵥ varPi K π W) s =
      (BreakingSample.Perturbed.resolvent K γ π *ᵥ varPi K π W) s := rfl
  rw [hRR, le_div_iff₀ hγ0']
  nlinarith [hW0 s, sq_nonneg (M - W s)]

lemma res_sqrt_le (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : S → A)
    (v : S → ℝ) (hv : ∀ s, 0 ≤ v s) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ fun j => Real.sqrt (v j)) s ≤
      Real.sqrt ((BreakingSample.Perturbed.resolvent K γ π *ᵥ v) s / (1 - γ)) := by
  set R := BreakingSample.Perturbed.resolvent K γ π with hR
  have hR0 := res_entry_nonneg hK hγ0 hγ1 π s
  have hrow := res_row hK hγ0 hγ1 π s
  have hcs : (∑ j, R s j * Real.sqrt (v j)) ^ 2 ≤ (∑ j, R s j) * (∑ j, R s j * v j) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (R s j))
      (fun j => Real.sqrt (R s j) * Real.sqrt (v j))
    have e1 : ∀ j, Real.sqrt (R s j) * (Real.sqrt (R s j) * Real.sqrt (v j)) =
        R s j * Real.sqrt (v j) := fun j => by
      rw [← mul_assoc, Real.mul_self_sqrt (hR0 j)]
    have e2 : ∀ j, Real.sqrt (R s j) ^ 2 = R s j := fun j => Real.sq_sqrt (hR0 j)
    have e3 : ∀ j, (Real.sqrt (R s j) * Real.sqrt (v j)) ^ 2 = R s j * v j := fun j => by
      rw [mul_pow, Real.sq_sqrt (hR0 j), Real.sq_sqrt (hv j)]
    simp only [e1, e2, e3] at this
    exact this
  have hnn : 0 ≤ ∑ j, R s j * Real.sqrt (v j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hR0 j) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (R *ᵥ v) s / (1 - γ) := by
    apply div_nonneg _ (by linarith)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hR0 j) (hv j)
  show ∑ j, R s j * Real.sqrt (v j) ≤ _
  rw [Real.le_sqrt hnn hnn2]
  rw [hrow] at hcs
  calc _ ≤ 1 / (1 - γ) * ∑ j, R s j * v j := hcs
    _ = (R *ᵥ v) s / (1 - γ) := by simp only [Matrix.mulVec, dotProduct]; ring

/-- One step of the auxiliary chain: `‖(I-γP)⁻¹ √Var(W)‖ ≤ M/√(γ(1-γ))`. -/
lemma aux_step (hK : IsTransitionKernel K) (hγ0' : 0 < γ) (hγ1 : γ < 1) (π : S → A)
    (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ s, (BreakingSample.Perturbed.resolvent K γ π *ᵥ u) s ≤ M) (s : S) :
    (BreakingSample.Perturbed.resolvent K γ π *ᵥ fun j =>
      Real.sqrt (varPi K π (BreakingSample.Perturbed.resolvent K γ π *ᵥ u) j)) s ≤
      M / Real.sqrt (γ * (1 - γ)) := by
  have hγ0 := hγ0'.le
  refine le_trans (res_sqrt_le hK hγ0 hγ1 π _ (fun s => var_nonneg hK π _ s) s) ?_
  have hb := var_bound hK hγ0' hγ1 π u hu M hM s
  have h1g : 0 < 1 - γ := by linarith
  calc Real.sqrt (_ / (1 - γ)) ≤ Real.sqrt (M ^ 2 / γ / (1 - γ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hb h1g.le)
    _ = M / Real.sqrt (γ * (1 - γ)) := by
        rw [div_div, Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM0]

end Res


/-! ## Concentration for the generative model -/

section Conc
variable {N : ℕ}

lemma sampleWeight_nonneg (hP : IsTransitionKernel P) (x : Samples S A N) :
    0 ≤ sampleWeight P x :=
  Finset.prod_nonneg fun s _ => Finset.prod_nonneg fun a _ =>
    Finset.prod_nonneg fun i _ => (hP s a).1 _

lemma ite_w_nonneg (hP : IsTransitionKernel P) (E : Prop) {_ : Decidable E} (x : Samples S A N) :
    0 ≤ (if E then sampleWeight P x else 0) := by
  split_ifs
  · exact sampleWeight_nonneg hP x
  · exact le_refl 0

lemma sampleProb_mono (hP : IsTransitionKernel P) (E F : Samples S A N → Prop)
    (h : ∀ x, E x → F x) : sampleProb P N E ≤ sampleProb P N F := by
  unfold sampleProb
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]; exact ite_w_nonneg hP _ x

lemma sampleProb_union (hP : IsTransitionKernel P) {ι : Type} (I : Finset ι)
    (E : ι → Samples S A N → Prop) :
    sampleProb P N (fun x => ∃ i ∈ I, E i x) ≤ ∑ i ∈ I, sampleProb P N (E i) := by
  unfold sampleProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : ∃ i ∈ I, E i x
  · rw [if_pos h]
    obtain ⟨i, hi, hEi⟩ := h
    classical
    have hsingle := Finset.single_le_sum (s := I)
      (f := fun j => if E j x then sampleWeight P x else 0) (fun j _ => ite_w_nonneg hP _ x) hi
    simp only [if_pos hEi] at hsingle
    exact hsingle
  · rw [if_neg h]; exact Finset.sum_nonneg fun j _ => ite_w_nonneg hP _ x

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  have := (abs_le.mp this).2
  linarith

lemma mgf_le (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (g : S → ℝ) (lam : ℝ)
    (hg0 : ∑ y, P s0 a0 y * g y = 0) (hb : ∀ y, |lam * g y| ≤ 1) :
    ∑ y, P s0 a0 y * Real.exp (lam * g y) ≤ Real.exp (lam ^ 2 * ∑ y, P s0 a0 y * g y ^ 2) := by
  calc ∑ y, P s0 a0 y * Real.exp (lam * g y)
        ≤ ∑ y, P s0 a0 y * (1 + lam * g y + (lam * g y) ^ 2) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (exp_le_quad _ (hb y)) ((hP s0 a0).1 y)
    _ = ∑ y, P s0 a0 y + lam * ∑ y, P s0 a0 y * g y + lam ^ 2 * ∑ y, P s0 a0 y * g y ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_; ring
    _ = lam ^ 2 * ∑ y, P s0 a0 y * g y ^ 2 + 1 := by rw [(hP s0 a0).2, hg0]; ring
    _ ≤ _ := Real.add_one_le_exp _

lemma sum_prod_samples (h : S → A → S → ℝ) :
    ∑ x : Samples S A N, ∏ s, ∏ a, ∏ i, h s a (x s a i) =
      ∏ s, ∏ a, ∏ _i : Fin N, ∑ y, h s a y := by
  rw [show (∏ s, ∏ a, ∏ _i : Fin N, ∑ y, h s a y) =
      ∏ s, ∏ a, ∑ z : Fin N → S, ∏ i, h s a (z i) from by
        refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun a _ => ?_
        exact Fintype.prod_sum (fun (_ : Fin N) (y : S) => h s a y)]
  rw [show (∏ s, ∏ a, ∑ z : Fin N → S, ∏ i, h s a (z i)) =
      ∏ s, ∑ w : A → Fin N → S, ∏ a, ∏ i, h s a (w a i) from by
        refine Finset.prod_congr rfl fun s _ => ?_
        exact Fintype.prod_sum (fun (a : A) (z : Fin N → S) => ∏ i, h s a (z i))]
  exact (Fintype.prod_sum (fun (s : S) (w : A → Fin N → S) => ∏ a, ∏ i, h s a (w a i))).symm

lemma chernoff (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (g : S → ℝ) (lam c : ℝ)
    (hlam : 0 ≤ lam) :
    sampleProb P N (fun x => c < ∑ i, g (x s0 a0 i)) ≤
      Real.exp (-(lam * c)) * (∑ y, P s0 a0 y * Real.exp (lam * g y)) ^ N := by
  have hrow : ∀ s a, ∑ y, P s a y = 1 := fun s a => (hP s a).2
  set h : S → A → S → ℝ := fun s a y =>
    P s a y * (if s = s0 ∧ a = a0 then Real.exp (lam * g y) else 1) with hh
  have key : ∀ x : Samples S A N, ∀ (_ : Decidable (c < ∑ i, g (x s0 a0 i))),
      (if c < ∑ i, g (x s0 a0 i) then sampleWeight P x else 0) ≤
      Real.exp (-(lam * c)) * ∏ s, ∏ a, ∏ i, h s a (x s a i) := by
    intro x _
    have hprod : ∏ s, ∏ a, ∏ i, h s a (x s a i) =
        sampleWeight P x * Real.exp (lam * ∑ i, g (x s0 a0 i)) := by
      simp only [hh, Finset.prod_mul_distrib]
      unfold sampleWeight
      congr 1
      rw [Fintype.prod_eq_single s0, Fintype.prod_eq_single a0]
      · rw [Finset.mul_sum, Real.exp_sum]; simp
      all_goals (intro z hz; simp [hz])
    rw [hprod]
    have hw := sampleWeight_nonneg hP x
    split_ifs with hc
    · have : 1 ≤ Real.exp (-(lam * c)) * Real.exp (lam * ∑ i, g (x s0 a0 i)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      nlinarith
    · positivity
  calc sampleProb P N _ ≤
        ∑ x : Samples S A N, Real.exp (-(lam * c)) * ∏ s, ∏ a, ∏ i, h s a (x s a i) := by
        unfold sampleProb; exact Finset.sum_le_sum fun x _ => key x _
    _ = Real.exp (-(lam * c)) * ∏ s, ∏ a, ∏ _i : Fin N, ∑ y, h s a y := by
        rw [← Finset.mul_sum, sum_prod_samples]
    _ = _ := by
        congr 1
        rw [Fintype.prod_eq_single s0, Fintype.prod_eq_single a0]
        · simp [hh]
        all_goals (intro z hz; simp [hh, hz, hrow])

lemma sampleProb_false : sampleProb P N (fun _ => False) = 0 := by
  simp [sampleProb]

/-- One-sided Bernstein-type tail bound for one row of the empirical kernel. -/
lemma dev_tail (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (f : S → ℝ) (μ σ2 B L : ℝ)
    (hμ : μ = ∑ y, P s0 a0 y * f y) (hσ : σ2 = ∑ y, P s0 a0 y * (f y - μ) ^ 2)
    (hB0 : 0 ≤ B) (hB : ∀ y, |f y - μ| ≤ B) (hL : 0 < L) (hN : 0 < N) :
    sampleProb P N (fun x => (N:ℝ) * (2 * Real.sqrt σ2 * Real.sqrt (L / N) + 2 * B * (L / N)) <
      ∑ i, (f (x s0 a0 i) - μ)) ≤ Real.exp (-L) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hσ0 : 0 ≤ σ2 := by
    rw [hσ]; exact Finset.sum_nonneg fun y _ => mul_nonneg ((hP s0 a0).1 y) (sq_nonneg _)
  set σ := Real.sqrt σ2 with hσdef
  have hσ0' : 0 ≤ σ := Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = σ2 := Real.sq_sqrt hσ0
  set ε := Real.sqrt (L / N) with hεdef
  have hε0 : 0 < ε := Real.sqrt_pos.mpr (div_pos hL hNr)
  have hεsq : ε ^ 2 = L / N := Real.sq_sqrt (div_pos hL hNr).le
  have hNε : (N:ℝ) * ε ^ 2 = L := by rw [hεsq]; field_simp
  have hg0 : ∑ y, P s0 a0 y * (fun y => f y - μ) y = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP s0 a0).2, one_mul]
    rw [hμ]; ring
  have hσg : ∑ y, P s0 a0 y * (fun y => f y - μ) y ^ 2 = σ2 := by rw [hσ]
  rcases eq_or_lt_of_le hB0 with hB00 | hBpos
  · -- degenerate case: `f` is constant on the support bound
    have hz : ∀ y, f y - μ = 0 := fun y => by
      have := hB y; rw [← hB00] at this; exact abs_nonpos_iff.mp this
    refine le_trans (sampleProb_mono hP _ (fun _ => False) (fun x hx => ?_)) ?_
    · simp only [hz, Finset.sum_const_zero] at hx
      have : 0 ≤ (N:ℝ) * (2 * σ * ε + 2 * B * (L / N)) := by
        rw [← hB00]; positivity
      linarith
    · rw [sampleProb_false]; exact (Real.exp_pos _).le
  · -- choose the Chernoff parameter
    have main : ∀ lam : ℝ, 0 ≤ lam → lam * B ≤ 1 →
        -(lam * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N)))) + N * (lam ^ 2 * σ2) ≤ -L →
        sampleProb P N (fun x => (N:ℝ) * (2 * σ * ε + 2 * B * (L / N)) <
          ∑ i, (f (x s0 a0 i) - μ)) ≤ Real.exp (-L) := by
      intro lam hlam hlamB hexp
      have hb : ∀ y, |lam * (fun y => f y - μ) y| ≤ 1 := fun y => by
        rw [abs_mul, abs_of_nonneg hlam]
        calc lam * |(fun y => f y - μ) y| ≤ lam * B := mul_le_mul_of_nonneg_left (hB y) hlam
          _ ≤ 1 := hlamB
      have h1 := chernoff (N := N) hP s0 a0 (fun y => f y - μ) lam ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N))) hlam
      have h2 := mgf_le hP s0 a0 (fun y => f y - μ) lam hg0 hb
      rw [hσg] at h2
      have hM0 : 0 ≤ ∑ y, P s0 a0 y * Real.exp (lam * (fun y => f y - μ) y) :=
        Finset.sum_nonneg fun y _ => mul_nonneg ((hP s0 a0).1 y) (Real.exp_pos _).le
      refine le_trans h1 ?_
      calc Real.exp (-(lam * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N))))) *
            (∑ y, P s0 a0 y * Real.exp (lam * (fun y => f y - μ) y)) ^ N
          ≤ Real.exp (-(lam * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N))))) *
            Real.exp (lam ^ 2 * σ2) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 h2 N) (Real.exp_pos _).le
        _ = Real.exp (-(lam * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N)))) +
              N * (lam ^ 2 * σ2)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp
    by_cases hcase : B * ε ≤ σ
    · have hσpos : 0 < σ := lt_of_lt_of_le (mul_pos hBpos hε0) hcase
      apply main (ε / σ) (div_nonneg hε0.le hσ0')
      · rw [div_mul_eq_mul_div, div_le_one hσpos]; linarith
      · have e1 : ε / σ * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N))) =
            2 * (N * ε ^ 2) + 2 * B * (L / N) * N * ε / σ := by
          field_simp
        have e2 : (N:ℝ) * ((ε / σ) ^ 2 * σ2) = N * ε ^ 2 := by
          rw [← hσsq]; field_simp
        rw [e1, e2, hNε]
        have : 0 ≤ 2 * B * (L / N) * N * ε / σ := by positivity
        linarith
    · push_neg at hcase
      apply main (1 / B) (by positivity)
      · rw [div_mul_cancel₀ _ hBpos.ne']
      · have e1 : 1 / B * ((N:ℝ) * (2 * σ * ε + 2 * B * (L / N))) =
            2 * N * σ * ε / B + 2 * (N * (L / N)) := by
          field_simp
        have e2 : (N:ℝ) * ((1 / B) ^ 2 * σ2) = N * (σ / B) ^ 2 := by
          rw [← hσsq]; field_simp
        have e3 : (σ / B) ^ 2 ≤ ε ^ 2 := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          nlinarith
        have e4 : (N:ℝ) * (L / N) = L := by field_simp
        rw [e1, e2, e4]
        have : 0 ≤ 2 * N * σ * ε / B := by positivity
        have : (N:ℝ) * (σ / B) ^ 2 ≤ N * ε ^ 2 := mul_le_mul_of_nonneg_left e3 hNr.le
        linarith

lemma emp_sum (x : Samples S A N) (s0 : S) (a0 : A) (f : S → ℝ) :
    ∑ s', empKernel x s0 a0 s' * f s' = (∑ i, f (x s0 a0 i)) / N := by
  unfold empKernel
  have : ∀ s', ((Finset.univ.filter (fun i => x s0 a0 i = s')).card : ℝ) / N * f s' =
      (∑ i ∈ Finset.univ.filter (fun i => x s0 a0 i = s'), f (x s0 a0 i)) / N := by
    intro s'
    rw [Finset.sum_congr rfl (g := fun _ => f s')
      (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_fiberwise]

lemma emp_kernel (hN : 0 < N) (x : Samples S A N) : IsTransitionKernel (empKernel x) := by
  intro s a
  refine ⟨fun s' => by unfold empKernel; positivity, ?_⟩
  have := emp_sum x s a (fun _ => 1)
  simp only [mul_one] at this
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self (by exact_mod_cast hN.ne')]

end Conc


/-! ## Real-number bookkeeping -/

lemma unroll (Y Kn : ℕ → ℝ) (θ q c : ℝ) (l0 : ℕ) (hθ : 0 ≤ θ) (hq : 0 ≤ q)
    (hstep : ∀ m, m < l0 → Y m ≤ c * Kn (m + 1) + θ * Y (m + 1))
    (hK : ∀ m, θ * Kn (m + 1) ≤ q * Kn m) (hKn : ∀ m, 0 ≤ Kn m) (hcq : c + 3 / 2 * q ≤ 3 / 2) :
    Y 0 ≤ 3 / 2 * Kn 1 + θ ^ l0 * Y l0 := by
  suffices h : ∀ j m, m + j = l0 → Y m ≤ 3 / 2 * Kn (m + 1) + θ ^ j * Y l0 by
    simpa using h l0 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro m hm
    simp only [add_zero] at hm
    subst hm
    simp only [pow_zero, one_mul]
    linarith [hKn (m + 1)]
  | succ j ih =>
    intro m hm
    have h1 := ih (m + 1) (by omega)
    have h2 := hstep m (by omega)
    have h3 := hK (m + 1)
    have h4 := hKn (m + 1)
    have h5 : θ * Y (m + 1) ≤ θ * (3 / 2 * Kn (m + 1 + 1) + θ ^ j * Y l0) :=
      mul_le_mul_of_nonneg_left h1 hθ
    have h6 : θ * (θ ^ j * Y l0) = θ ^ (j + 1) * Y l0 := by ring
    have h7 : (c + 3 / 2 * q) * Kn (m + 1) ≤ 3 / 2 * Kn (m + 1) :=
      mul_le_mul_of_nonneg_right hcq h4
    nlinarith

lemma tailK (Kn : ℕ → ℝ) (θ q : ℝ) (hθ : 0 ≤ θ) (hq : 0 ≤ q)
    (hK : ∀ m, θ * Kn (m + 1) ≤ q * Kn m) : ∀ j, θ ^ j * Kn (j + 1) ≤ q ^ j * Kn 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hK (j + 1)
    calc θ ^ (j + 1) * Kn (j + 1 + 1) = θ ^ j * (θ * Kn (j + 1 + 1)) := by ring
      _ ≤ θ ^ j * (q * Kn (j + 1)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hθ j)
      _ = q * (θ ^ j * Kn (j + 1)) := by ring
      _ ≤ q * (q ^ j * Kn 1) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (j + 1) * Kn 1 := by ring

lemma e_sq_ge : (7:ℝ) ≤ Real.exp 1 ^ 2 := by
  have := Real.exp_one_gt_d9
  nlinarith

lemma q_facts (γ ε : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε)
    (hε : ε ^ 2 * (32 * Real.exp 1 ^ 2) ≤ 1 - γ) :
    0 ≤ 2 * γ * ε / Real.sqrt (γ * (1 - γ)) ∧ 2 * γ * ε / Real.sqrt (γ * (1 - γ)) ≤ 1 / 7 ∧
      (1 + 2 * γ * ε ^ 2 / (1 - γ)) + 3 / 2 * (2 * γ * ε / Real.sqrt (γ * (1 - γ))) ≤ 3 / 2 := by
  have h1g : 0 < 1 - γ := by linarith
  have hρ : 0 < Real.sqrt (γ * (1 - γ)) := Real.sqrt_pos.mpr (mul_pos hγ0 h1g)
  have hρsq : Real.sqrt (γ * (1 - γ)) ^ 2 = γ * (1 - γ) := Real.sq_sqrt (mul_pos hγ0 h1g).le
  have he := e_sq_ge
  set q := 2 * γ * ε / Real.sqrt (γ * (1 - γ)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hqsq : q ^ 2 = 4 * γ * ε ^ 2 / (1 - γ) := by
    rw [hqdef, div_pow, hρsq]; field_simp; ring
  have hε2 : ε ^ 2 ≤ (1 - γ) / 224 := by
    have : ε ^ 2 * 224 ≤ ε ^ 2 * (32 * Real.exp 1 ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε); nlinarith
    linarith
  have hq2 : q ^ 2 ≤ 1 / 49 := by
    rw [hqsq, div_le_iff₀ h1g]
    nlinarith
  have hq7 : q ≤ 1 / 7 := by nlinarith
  refine ⟨hq0, hq7, ?_⟩
  have hc : 2 * γ * ε ^ 2 / (1 - γ) ≤ 1 / 100 := by
    rw [div_le_iff₀ h1g]; nlinarith
  linarith

lemma tail_arith (γ q : ℝ) (l0 : ℕ) (hγ1 : γ < 1) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 7)
    (hl0 : -Real.log (1 - γ) ≤ l0) : q ^ l0 ≤ 1 - γ := by
  have h1g : 0 < 1 - γ := by linarith
  have h7 : (1:ℝ) / 7 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  calc q ^ l0 ≤ Real.exp (-1) ^ l0 := pow_le_pow_left₀ hq0 (le_trans hq h7) l0
    _ = Real.exp (-(l0:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log (1 - γ)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 - γ := Real.exp_log h1g

lemma link2_arith (γ ε K0 K1 : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε0 : 0 ≤ ε)
    (hε : ε ^ 2 * (32 * Real.exp 1 ^ 2) ≤ 1 - γ) (hK00 : 0 ≤ K0) (hK0 : K0 ≤ 1 / (1 - γ))
    (hK1 : K1 ≤ K0 / Real.sqrt (γ * (1 - γ))) :
    4 * γ * (Real.sqrt 2 * ε) * K1 + 2 * γ * ε ^ 2 / (1 - γ) * K0 ≤
      6 * (Real.sqrt 2 * ε / Real.sqrt ((1 - γ) ^ 3)) := by
  have h1g : 0 < 1 - γ := by linarith
  set a := Real.sqrt (1 - γ) with ha
  set g := Real.sqrt γ with hg
  have ha0 : 0 < a := Real.sqrt_pos.mpr h1g
  have hg0 : 0 < g := Real.sqrt_pos.mpr hγ0
  have hasq : a ^ 2 = 1 - γ := Real.sq_sqrt h1g.le
  have hgsq : g ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hg1 : g ≤ 1 := by nlinarith
  have hρ : Real.sqrt (γ * (1 - γ)) = g * a := Real.sqrt_mul hγ0.le _
  have ha3 : Real.sqrt ((1 - γ) ^ 3) = a ^ 3 := by
    rw [show (1 - γ) ^ 3 = (a ^ 3) ^ 2 by rw [← hasq]; ring]
    exact Real.sqrt_sq (by positivity)
  have he := e_sq_ge
  have hεa : ε ≤ a := by
    have : ε ^ 2 ≤ a ^ 2 := by rw [hasq]; nlinarith
    nlinarith
  have hs2 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [hρ] at hK1
  rw [ha3]
  have hK1' : K1 ≤ 1 / (g * a ^ 3) := by
    calc K1 ≤ K0 / (g * a) := hK1
      _ ≤ (1 / (1 - γ)) / (g * a) := div_le_div_of_nonneg_right hK0 (by positivity)
      _ = 1 / (g * a ^ 3) := by rw [← hasq]; field_simp
  have hK0' : K0 ≤ 1 / a ^ 2 := by rw [hasq]; exact hK0
  calc 4 * γ * (Real.sqrt 2 * ε) * K1 + 2 * γ * ε ^ 2 / (1 - γ) * K0
      ≤ 4 * γ * (Real.sqrt 2 * ε) * (1 / (g * a ^ 3)) + 2 * γ * ε ^ 2 / (1 - γ) * (1 / a ^ 2) := by
        gcongr
    _ = (4 * Real.sqrt 2 * g * ε * a + 2 * g ^ 2 * ε ^ 2) / a ^ 4 := by
        rw [← hasq, ← hgsq]; field_simp; try ring
    _ ≤ (6 * Real.sqrt 2 * ε * a) / a ^ 4 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : 4 * Real.sqrt 2 * g * ε * a ≤ 4 * Real.sqrt 2 * ε * a := by
          have := mul_le_mul_of_nonneg_left hg1 (by positivity : 0 ≤ 4 * Real.sqrt 2 * ε * a)
          nlinarith
        have h2 : 2 * g ^ 2 * ε ^ 2 ≤ 2 * Real.sqrt 2 * ε * a := by
          have : g ^ 2 ≤ 1 := by nlinarith
          have : ε ^ 2 ≤ ε * a := by nlinarith
          have : ε * a ≤ Real.sqrt 2 * ε * a := by nlinarith [mul_nonneg hε0 ha0.le]
          nlinarith [sq_nonneg ε]
        linarith
    _ = 6 * (Real.sqrt 2 * ε / a ^ 3) := by field_simp; try ring


/-! ## The auxiliary chain -/

section Chain
variable (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A)

lemma auxV_rep (hr : ∀ s a, 0 ≤ r s a) (l : ℕ) :
    ∃ v : S → ℝ, (∀ s, 0 ≤ v s) ∧ auxV P r γ π l = BreakingSample.Perturbed.resolvent P γ π *ᵥ v := by
  cases l with
  | zero => exact ⟨policyReward r π, fun s => hr s (π s), rfl⟩
  | succ m => exact ⟨_, fun s => Real.sqrt_nonneg _, rfl⟩

lemma abs_le_norm' (W : S → ℝ) (s : S) : |W s| ≤ ‖W‖ := by
  have := norm_le_pi_norm W s; rwa [Real.norm_eq_abs] at this

lemma le_norm' (W : S → ℝ) (s : S) : W s ≤ ‖W‖ := le_trans (le_abs_self _) (abs_le_norm' W s)

lemma norm_le_of (W : S → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ s, |W s| ≤ C) : ‖W‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun s => by rw [Real.norm_eq_abs]; exact h s

variable {P r γ π}

lemma auxV_nonneg (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ r s a) (l : ℕ) (s : S) : 0 ≤ auxV P r γ π l s := by
  obtain ⟨v, hv, he⟩ := auxV_rep P r γ π hr l
  rw [he]; exact res_nonneg hP hγ0 hγ1 π v hv s

lemma auxV_step (hP : IsTransitionKernel P) (hγ0' : 0 < γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ r s a) (l : ℕ) :
    ‖auxV P r γ π (l + 1)‖ ≤ ‖auxV P r γ π l‖ / Real.sqrt (γ * (1 - γ)) := by
  have h1g : 0 < 1 - γ := by linarith
  apply norm_le_of _ _ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  intro s
  rw [abs_of_nonneg (auxV_nonneg hP hγ0'.le hγ1 hr (l + 1) s)]
  obtain ⟨v, hv, he⟩ := auxV_rep P r γ π hr l
  show (BreakingSample.Perturbed.resolvent P γ π *ᵥ
    fun s => Real.sqrt (varPi P π (auxV P r γ π l) s)) s ≤ _
  rw [he]
  exact aux_step hP hγ0' hγ1 π v hv _ (norm_nonneg _) (fun s => le_norm' _ s) s

lemma auxV0_le (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) : ‖auxV P r γ π 0‖ ≤ 1 / (1 - γ) := by
  have h1g : 0 < 1 - γ := by linarith
  apply norm_le_of _ _ (by positivity)
  intro s
  rw [abs_of_nonneg (auxV_nonneg hP hγ0 hγ1 (fun s a => (hr s a).1) 0 s)]
  exact res_le hP hγ0 hγ1 π _ 1 (fun s => (hr s (π s)).2) s

lemma u_le (hP : IsTransitionKernel P) (l : ℕ) (s : S) :
    Real.sqrt (varPi P π (auxV P r γ π l) s) ≤ ‖auxV P r γ π l‖ := by
  calc Real.sqrt (varPi P π (auxV P r γ π l) s) ≤ Real.sqrt (‖auxV P r γ π l‖ ^ 2) :=
        Real.sqrt_le_sqrt (var_le_sq hP π _ _ (abs_le_norm' _) s)
    _ = ‖auxV P r γ π l‖ := Real.sqrt_sq (norm_nonneg _)

lemma emp_id {Q : S → A → S → ℝ} (hP : IsTransitionKernel P) (hQ : IsTransitionKernel Q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (u : S → ℝ) (s : S) :
    (BreakingSample.Perturbed.resolvent Q γ π *ᵥ u) s =
      (BreakingSample.Perturbed.resolvent P γ π *ᵥ u) s +
      (BreakingSample.Perturbed.resolvent Q γ π *ᵥ fun s => γ *
        (∑ s', Q s (π s) s' * (BreakingSample.Perturbed.resolvent P γ π *ᵥ u) s' -
          ∑ s', P s (π s) s' * (BreakingSample.Perturbed.resolvent P γ π *ᵥ u) s')) s := by
  set Rh := BreakingSample.Perturbed.resolvent Q γ π with hRh
  set W := BreakingSample.Perturbed.resolvent P γ π *ᵥ u with hW
  have hX := res_uniq hQ hγ0 hγ1 π
    (fun s => γ * (∑ s', Q s (π s) s' * W s' - ∑ s', P s (π s) s' * W s'))
    (fun s => (Rh *ᵥ u) s - W s) (by
      intro s
      have h1 := res_fix hQ hγ0 hγ1 π u s
      have h2 := res_fix hP hγ0 hγ1 π u s
      rw [← hRh] at h1
      rw [← hW] at h2
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith)
  have := congrFun hX s
  try simp only at this
  linarith

lemma val_id {Q : S → A → S → ℝ} (hP : IsTransitionKernel P) (hQ : IsTransitionKernel Q)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    value Q r γ π s - value P r γ π s =
      (BreakingSample.Perturbed.resolvent Q γ π *ᵥ fun s => γ *
        (∑ s', Q s (π s) s' * value P r γ π s' - ∑ s', P s (π s) s' * value P r γ π s')) s := by
  have hX := res_uniq hQ hγ0 hγ1 π
    (fun s => γ * (∑ s', Q s (π s) s' * value P r γ π s' - ∑ s', P s (π s) s' * value P r γ π s'))
    (fun s => value Q r γ π s - value P r γ π s) (by
      intro s
      have h1 := value_bellman hQ r hγ0 hγ1 π s
      have h2 := value_bellman hP r hγ0 hγ1 π s
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith)
  exact congrFun hX s

lemma chain {Q : S → A → S → ℝ} (hP : IsTransitionKernel P) (hQ : IsTransitionKernel Q)
    (hγ0' : 0 < γ) (hγ1 : γ < 1) (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε ^ 2 * (32 * Real.exp 1 ^ 2) ≤ 1 - γ) (l0 : ℕ) (hl0 : 1 ≤ l0)
    (hl0' : -Real.log (1 - γ) ≤ l0)
    (hdev : ∀ k, k ≤ l0 → ∀ s, (∑ s', Q s (π s) s' * auxV P r γ π k s' -
        ∑ s', P s (π s) s' * auxV P r γ π k s') ≤
        2 * ε * Real.sqrt (varPi P π (auxV P r γ π k) s) + 2 * ε ^ 2 * ‖auxV P r γ π k‖)
    (hdev0 : ∀ s, -(2 * ε * Real.sqrt (varPi P π (auxV P r γ π 0) s) +
        2 * ε ^ 2 * ‖auxV P r γ π 0‖) ≤
        (∑ s', Q s (π s) s' * auxV P r γ π 0 s' - ∑ s', P s (π s) s' * auxV P r γ π 0 s')) :
    ∀ s, |value Q r γ π s - value P r γ π s| ≤
      4 * γ * (Real.sqrt 2 * ε) * ‖auxV P r γ π 1‖ +
        2 * γ * ε ^ 2 / (1 - γ) * ‖auxV P r γ π 0‖ := by
  have hγ0 := hγ0'.le
  have h1g : 0 < 1 - γ := by linarith
  have hr0 : ∀ s a, 0 ≤ r s a := fun s a => (hr s a).1
  set W := auxV P r γ π with hWdef
  set Kn : ℕ → ℝ := fun l => ‖W l‖ with hKn
  set u : ℕ → S → ℝ := fun l s => Real.sqrt (varPi P π (W l) s) with hu
  set Rh := BreakingSample.Perturbed.resolvent Q γ π with hRh
  set Y : ℕ → ℝ := fun l => ‖Rh *ᵥ u l‖ with hY
  have hV : (fun s => value P r γ π s) = W 0 := value_resolvent hP hγ0 hγ1 r π
  have hVs : ∀ s, value P r γ π s = W 0 s := fun s => congrFun hV s
  set ρ := Real.sqrt (γ * (1 - γ)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hγ0' h1g)
  have hρ1 : ρ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  set θ := 2 * γ * ε with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set q := θ / ρ with hq
  set c := 1 + 2 * γ * ε ^ 2 / (1 - γ) with hc
  obtain ⟨hq0, hq7, hcq⟩ := q_facts γ ε hγ0' hγ1 hε0 hε
  have hKn0 : ∀ m, 0 ≤ Kn m := fun m => norm_nonneg _
  have hK : ∀ m, θ * Kn (m + 1) ≤ q * Kn m := by
    intro m
    have := auxV_step (π := π) hP hγ0' hγ1 hr0 m
    calc θ * Kn (m + 1) ≤ θ * (Kn m / ρ) := mul_le_mul_of_nonneg_left this hθ0
      _ = q * Kn m := by rw [hq]; ring
  have hu0 : ∀ l s, 0 ≤ u l s := fun l s => Real.sqrt_nonneg _
  have hy0 : ∀ l s, 0 ≤ (Rh *ᵥ u l) s := fun l s => res_nonneg hQ hγ0 hγ1 π _ (hu0 l) s
  have hyY : ∀ l s, (Rh *ᵥ u l) s ≤ Y l := fun l s => le_norm' _ s
  have hWK : ∀ l s, W l s ≤ Kn l := fun l s => le_norm' _ s
  have hstep : ∀ m, m < l0 → Y m ≤ c * Kn (m + 1) + θ * Y (m + 1) := by
    intro m hm
    apply norm_le_of _ _ (by have := hKn0 (m + 1); have : 0 ≤ Y (m + 1) := norm_nonneg _; positivity)
    intro s
    rw [abs_of_nonneg (hy0 m s)]
    have hid := emp_id (π := π) hP hQ hγ0 hγ1 (u m) s
    have hWm : BreakingSample.Perturbed.resolvent P γ π *ᵥ u m = W (m + 1) := rfl
    rw [hWm] at hid
    rw [← hRh] at hid
    have hmono := res_mono hQ hγ0 hγ1 π
      (fun s => γ * (∑ s', Q s (π s) s' * W (m + 1) s' - ∑ s', P s (π s) s' * W (m + 1) s'))
      (fun j => θ * u (m + 1) j + (2 * γ * ε ^ 2 * Kn (m + 1)) * (fun _ => (1:ℝ)) j)
      (fun j => by
        have h0 := mul_le_mul_of_nonneg_left (hdev (m + 1) (by omega) j) hγ0
        simp only [hθ, hu, hKn]
        exact le_trans h0 (le_of_eq (by ring))) s
    rw [mulVec_lin, res_const hQ hγ0 hγ1 π] at hmono
    rw [← hRh] at hmono
    have h1 := hWK (m + 1) s
    have h2 := hyY (m + 1) s
    have h3 : θ * (Rh *ᵥ u (m + 1)) s ≤ θ * Y (m + 1) := mul_le_mul_of_nonneg_left h2 hθ0
    have h4 : c * Kn (m + 1) = Kn (m + 1) + 2 * γ * ε ^ 2 * Kn (m + 1) * (1 / (1 - γ)) := by
      rw [hc]; ring
    rw [hid]
    linarith
  have htail : Y l0 ≤ Kn l0 / (1 - γ) := by
    apply norm_le_of _ _ (div_nonneg (hKn0 l0) h1g.le)
    intro s
    rw [abs_of_nonneg (hy0 l0 s)]
    exact res_le hQ hγ0 hγ1 π _ _ (fun s => u_le hP l0 s) s
  have hun := unroll Y Kn θ q c l0 hθ0 hq0 hstep hK hKn0 hcq
  have hqpow := tail_arith γ q l0 hγ1 hq0 hq7 hl0'
  have hθρ : θ = q * ρ := by rw [hq]; field_simp
  obtain ⟨j, rfl⟩ : ∃ j, l0 = j + 1 := ⟨l0 - 1, by omega⟩
  have htK := tailK Kn θ q hθ0 hq0 hK j
  have hT : θ ^ (j + 1) * Y (j + 1) ≤ Kn 1 := by
    calc θ ^ (j + 1) * Y (j + 1) ≤ θ ^ (j + 1) * (Kn (j + 1) / (1 - γ)) :=
          mul_le_mul_of_nonneg_left htail (pow_nonneg hθ0 _)
      _ = θ * (θ ^ j * Kn (j + 1)) / (1 - γ) := by ring
      _ ≤ θ * (q ^ j * Kn 1) / (1 - γ) := by
          apply div_le_div_of_nonneg_right _ h1g.le
          exact mul_le_mul_of_nonneg_left htK hθ0
      _ = q ^ (j + 1) * ρ * Kn 1 / (1 - γ) := by
          rw [hθρ]; ring
      _ ≤ (1 - γ) * 1 * Kn 1 / (1 - γ) := by
          apply div_le_div_of_nonneg_right _ h1g.le
          apply mul_le_mul_of_nonneg_right _ (hKn0 1)
          exact mul_le_mul hqpow hρ1 hρ0.le h1g.le
      _ = Kn 1 := by field_simp
  have hY0 : Y 0 ≤ 5 / 2 * Kn 1 := by linarith
  -- the value difference
  intro s
  rw [hVs s]
  show |value Q r γ π s - W 0 s| ≤ 4 * γ * (Real.sqrt 2 * ε) * Kn 1 +
    2 * γ * ε ^ 2 / (1 - γ) * Kn 0
  have hX := val_id (r := r) (π := π) hP hQ hγ0 hγ1 s
  simp only [hVs] at hX
  have hbound : ∀ j, (fun s => γ * (∑ s', Q s (π s) s' * W 0 s' - ∑ s', P s (π s) s' * W 0 s')) j
      ≤ (fun j => θ * u 0 j + (2 * γ * ε ^ 2 * Kn 0) * (fun _ => (1:ℝ)) j) j := fun j => by
    have h0 := mul_le_mul_of_nonneg_left (hdev 0 (by omega) j) hγ0
    simp only [hθ, hu, hKn]
    exact le_trans h0 (le_of_eq (by ring))
  have hbound' : ∀ j, (fun j => -1 * (fun s => γ * (∑ s', Q s (π s) s' * W 0 s' -
      ∑ s', P s (π s) s' * W 0 s')) j + 0 * (fun _ => (1:ℝ)) j) j
      ≤ (fun j => θ * u 0 j + (2 * γ * ε ^ 2 * Kn 0) * (fun _ => (1:ℝ)) j) j := fun j => by
    have h0 := mul_le_mul_of_nonneg_left (hdev0 j) hγ0
    simp only [hθ, hu, hKn]
    have e : γ * -(2 * ε * Real.sqrt (varPi P π (W 0) j) + 2 * ε ^ 2 * ‖W 0‖) =
        -(2 * γ * ε * Real.sqrt (varPi P π (W 0) j) + 2 * γ * ε ^ 2 * ‖W 0‖ * 1) := by ring
    linarith
  have hm1 := res_mono hQ hγ0 hγ1 π _ _ hbound s
  have hm2 := res_mono hQ hγ0 hγ1 π _ _ hbound' s
  rw [mulVec_lin, res_const hQ hγ0 hγ1 π] at hm1 hm2
  rw [mulVec_lin, res_const hQ hγ0 hγ1 π] at hm2
  rw [← hRh] at hm1 hm2 hX
  have hy := hyY 0 s
  have h5 : θ * (Rh *ᵥ u 0) s ≤ θ * (5 / 2 * Kn 1) :=
    mul_le_mul_of_nonneg_left (le_trans hy hY0) hθ0
  have hs2 : (5:ℝ) / 4 ≤ Real.sqrt 2 := by
    rw [show (5:ℝ) / 4 = Real.sqrt ((5 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h6 : θ * (5 / 2 * Kn 1) ≤ 4 * γ * (Real.sqrt 2 * ε) * Kn 1 := by
    rw [hθ]
    have := mul_nonneg (mul_nonneg hγ0 hε0) (hKn0 1)
    nlinarith
  have h7 : 2 * γ * ε ^ 2 * Kn 0 * (1 / (1 - γ)) = 2 * γ * ε ^ 2 / (1 - γ) * Kn 0 := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

end Chain

end L6
open MeasureTheory Matrix
namespace L6
open BreakingSample.Perturbed FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable {P : S → A → S → ℝ} {N : ℕ}

section Row

/-- Replace the samples of the row `(s0,a0)` by `y`. -/
def rowUpd (x : Samples S A N) (s0 : S) (a0 : A) (y : Fin N → S) : Samples S A N :=
  fun s a => if s = s0 ∧ a = a0 then y else x s a

lemma rowUpd_self (x : Samples S A N) (s0 : S) (a0 : A) (y : Fin N → S) :
    rowUpd x s0 a0 y s0 a0 = y := by simp [rowUpd]

lemma rowUpd_ne (x : Samples S A N) (s0 : S) (a0 : A) (y : Fin N → S) (s : S) (a : A)
    (h : ¬ (s = s0 ∧ a = a0)) : rowUpd x s0 a0 y s a = x s a := by simp [rowUpd, h]

lemma rowUpd_invol (s0 : S) (a0 : A) :
    Function.Involutive (fun p : Samples S A N × (Fin N → S) =>
      (rowUpd p.1 s0 a0 p.2, p.1 s0 a0)) := by
  intro p
  obtain ⟨x, y⟩ := p
  simp only [rowUpd_self, Prod.mk.injEq, and_true]
  funext s a
  by_cases h : s = s0 ∧ a = a0
  · obtain ⟨rfl, rfl⟩ := h; simp [rowUpd]
  · simp [rowUpd, h]

/-- Weight of one row. -/
noncomputable def rowW (P : S → A → S → ℝ) (s0 : S) (a0 : A) (y : Fin N → S) : ℝ :=
  ∏ i, P s0 a0 (y i)

lemma rowW_sum (hP : IsTransitionKernel P) (s0 : S) (a0 : A) :
    ∑ y : Fin N → S, rowW P s0 a0 y = 1 := by
  unfold rowW
  rw [← Fintype.prod_sum (fun (_ : Fin N) (j : S) => P s0 a0 j)]
  simp [(hP s0 a0).2]

lemma weight_split (s0 : S) (a0 : A) (x : Samples S A N) :
    sampleWeight P x = rowW P s0 a0 (x s0 a0) *
      ∏ p ∈ (Finset.univ : Finset (S × A)).erase (s0, a0), ∏ i, P p.1 p.2 (x p.1 p.2 i) := by
  unfold sampleWeight rowW
  rw [← Fintype.prod_prod_type' (f := fun s a => ∏ i, P s a (x s a i))]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (s0, a0))]

lemma weight_swap (s0 : S) (a0 : A) (x : Samples S A N) (y : Fin N → S) :
    sampleWeight P x * rowW P s0 a0 y =
      sampleWeight P (rowUpd x s0 a0 y) * rowW P s0 a0 (x s0 a0) := by
  rw [weight_split s0 a0 x, weight_split s0 a0 (rowUpd x s0 a0 y), rowUpd_self]
  have : ∏ p ∈ (Finset.univ : Finset (S × A)).erase (s0, a0),
      ∏ i, P p.1 p.2 (rowUpd x s0 a0 y p.1 p.2 i) =
      ∏ p ∈ (Finset.univ : Finset (S × A)).erase (s0, a0), ∏ i, P p.1 p.2 (x p.1 p.2 i) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : p ≠ (s0, a0) := Finset.ne_of_mem_erase hp
    rw [rowUpd_ne]
    intro h; apply hne; obtain ⟨h1, h2⟩ := h; ext <;> simp [h1, h2]
  rw [this]; ring

lemma total_mass (hP : IsTransitionKernel P) : ∑ x : Samples S A N, sampleWeight P x = 1 := by
  unfold sampleWeight
  rw [sum_prod_samples]
  simp [(hP _ _).2]

/-- Resampling one row does not change expectations. -/
lemma resample (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (G : Samples S A N → ℝ) :
    ∑ x, sampleWeight P x * G x =
      ∑ x, sampleWeight P x * ∑ y, rowW P s0 a0 y * G (rowUpd x s0 a0 y) := by
  set Φ := (rowUpd_invol (N := N) s0 a0).toPerm _ with hΦ
  have h1 : ∑ x, sampleWeight P x * ∑ y, rowW P s0 a0 y * G (rowUpd x s0 a0 y) =
      ∑ p : Samples S A N × (Fin N → S),
        sampleWeight P (Φ p).1 * rowW P s0 a0 (Φ p).2 * G (Φ p).1 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hΦ, Function.Involutive.coe_toPerm]
    rw [← mul_assoc, weight_swap]
  rw [h1, Equiv.sum_comp Φ (fun p => sampleWeight P p.1 * rowW P s0 a0 p.2 * G p.1)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only
  rw [show (∑ y, sampleWeight P x * rowW P s0 a0 y * G x) =
      sampleWeight P x * G x * ∑ y, rowW P s0 a0 y by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring]
  rw [rowW_sum hP, mul_one]

lemma sampleProb_eq (E : Samples S A N → Prop) [DecidablePred E] :
    sampleProb P N E = ∑ x, sampleWeight P x * (if E x then 1 else 0) := by
  unfold sampleProb
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma row_prob (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (E : (Fin N → S) → Prop)
    [DecidablePred E] :
    ∑ y, rowW P s0 a0 y * (if E y then 1 else 0) = sampleProb P N (fun x => E (x s0 a0)) := by
  classical
  rw [sampleProb_eq, resample hP s0 a0]
  simp only [rowUpd_self]
  rw [← Finset.sum_mul, total_mass hP, one_mul]

/-- Tail bound for a row when the test function does not depend on that row. -/
lemma cond_tail (hP : IsTransitionKernel P) (s0 : S) (a0 : A) (L : ℝ) (hL : 0 < L) (hN : 0 < N)
    (F : Samples S A N → S → ℝ) (B : Samples S A N → ℝ)
    (hF : ∀ x y, F (rowUpd x s0 a0 y) = F x) (hBi : ∀ x y, B (rowUpd x s0 a0 y) = B x)
    (hB0 : ∀ x, 0 ≤ B x)
    (hB : ∀ x z, |F x z - ∑ j, P s0 a0 j * F x j| ≤ B x) :
    sampleProb P N (fun x => (N:ℝ) * (2 * Real.sqrt (∑ j, P s0 a0 j * (F x j -
        ∑ j, P s0 a0 j * F x j) ^ 2) * Real.sqrt (L / N) + 2 * B x * (L / N)) <
      ∑ i, (F x (x s0 a0 i) - ∑ j, P s0 a0 j * F x j)) ≤ Real.exp (-L) := by
  classical
  rw [sampleProb_eq, resample hP s0 a0]
  have hw := fun x => sampleWeight_nonneg (N := N) hP x
  calc ∑ x, sampleWeight P x * ∑ y, rowW P s0 a0 y * _ ≤
      ∑ x, sampleWeight P x * Real.exp (-L) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
        simp only [hF, hBi, rowUpd_self]
        rw [row_prob hP s0 a0]
        exact dev_tail hP s0 a0 (F x) _ _ (B x) L rfl rfl (hB0 x) (hB x) hL hN
    _ = Real.exp (-L) := by rw [← Finset.sum_mul, total_mass hP, one_mul]

lemma sampleProb_le_one (hP : IsTransitionKernel P) (E : Samples S A N → Prop) :
    sampleProb P N E ≤ 1 := by
  classical
  rw [sampleProb_eq]
  calc ∑ x, sampleWeight P x * (if E x then 1 else 0) ≤ ∑ x : Samples S A N, sampleWeight P x := by
        refine Finset.sum_le_sum fun x _ => ?_
        have := sampleWeight_nonneg (N := N) hP x
        split_ifs <;> simp [this]
    _ = 1 := total_mass hP

lemma sampleProb_or (hP : IsTransitionKernel P) (E F : Samples S A N → Prop) :
    sampleProb P N (fun x => E x ∨ F x) ≤ sampleProb P N E + sampleProb P N F := by
  classical
  rw [sampleProb_eq, sampleProb_eq, sampleProb_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := sampleWeight_nonneg (N := N) hP x
  by_cases h1 : E x <;> by_cases h2 : F x <;> simp [h1, h2] <;> linarith

end Row
end L6
open MeasureTheory Matrix
namespace L6
open BreakingSample.Perturbed FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

section Absorb
variable {K : S → A → S → ℝ} {γ : ℝ}

lemma abs_kernel (hK : IsTransitionKernel K) (s0 : S) (a0 : A) :
    IsTransitionKernel (absorbKernel K s0 a0) := by
  intro s a
  by_cases h : s = s0 ∧ a = a0
  · simp only [absorbKernel, h, and_self, if_true]
    refine ⟨fun s' => by split_ifs <;> norm_num, ?_⟩
    simp
  · simp only [absorbKernel, h, if_false]; exact hK s a

lemma optValue_bounds [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (hR : ∀ s a, 0 ≤ R s a ∧ R s a ≤ 1) (s : S) :
    0 ≤ optValue K R γ s ∧ optValue K R γ s ≤ 1 / (1 - γ) := by
  obtain ⟨π, h1, -⟩ := opt_facts hK hγ0 hγ1 R
  have e : value K R γ π s = (BreakingSample.Perturbed.resolvent K γ π *ᵥ policyReward R π) s :=
    congrFun (value_resolvent hK hγ0 hγ1 R π) s
  rw [h1 s, e]
  exact ⟨res_nonneg hK hγ0 hγ1 π _ (fun s => (hR s (π s)).1) s,
    res_le hK hγ0 hγ1 π _ 1 (fun s => (hR s (π s)).2) s⟩

lemma bellman_char [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (W : S → ℝ) (π : S → A)
    (hsup : ∀ s a, R s a + γ * ∑ s', K s a s' * W s' ≤ W s)
    (heq : ∀ s, W s = R s (π s) + γ * ∑ s', K s (π s) s' * W s') :
    ∀ s, optValue K R γ s = W s := by
  intro s
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun π2 _ => ?_
    exact value_le_super hK hγ0 hγ1 R π2 W (fun s => hsup s (π2 s)) s
  · refine le_trans ?_ (Finset.le_sup' (fun π => value K R γ π s) (Finset.mem_univ π))
    exact sub_le_value hK hγ0 hγ1 R π W (fun s => (heq s).le) s

lemma abs_star [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (s0 : S) (a0 : A) (ha0 : optQ K R γ s0 a0 = optValue K R γ s0) :
    ∀ s, optValue (absorbKernel K s0 a0) (absorbReward R s0 a0 ((1 - γ) * optValue K R γ s0)) γ s =
      optValue K R γ s := by
  obtain ⟨π, h1, -⟩ := opt_facts hK hγ0 hγ1 R
  have hopt : IsOptimal K R γ π := fun s => (h1 s).symm
  have habs : ∀ W : S → ℝ, ∑ s', (if s' = s0 then (1:ℝ) else 0) * W s' = W s0 := by
    intro W; simp
  refine bellman_char (abs_kernel hK s0 a0) hγ0 hγ1 _ _ (Function.update π s0 a0) ?_ ?_
  · intro s a
    by_cases h : s = s0 ∧ a = a0
    · obtain ⟨rfl, rfl⟩ := h
      simp only [absorbReward, absorbKernel, and_self, if_true, habs]
      linarith
    · simp only [absorbReward, absorbKernel, h, if_false]
      exact optQ_le hK hγ0 hγ1 R s a
  · intro s
    by_cases hs : s = s0
    · subst hs
      simp only [Function.update_self, absorbReward, absorbKernel, and_self, if_true, habs]
      ring
    · have h : ¬ (s = s0 ∧ Function.update π s0 a0 s = a0) := fun h => hs h.1
      simp only [absorbReward, absorbKernel, h, if_false]
      rw [Function.update_of_ne hs]
      exact (optimal_optQ hK hγ0 hγ1 R π hopt s).symm

lemma optValue_lip [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R1 R2 : S → A → ℝ) (c : ℝ) (hc : ∀ s a, R2 s a ≤ R1 s a + c) (s : S) :
    optValue K R2 γ s ≤ optValue K R1 γ s + c / (1 - γ) := by
  have h1g : 0 < 1 - γ := by linarith
  refine Finset.sup'_le _ _ fun π _ => ?_
  have hv : value K R2 γ π s ≤ value K R1 γ π s + c / (1 - γ) := by
    refine value_le_super hK hγ0 hγ1 R2 π (fun s => value K R1 γ π s + c / (1 - γ)) (fun s => ?_) s
    have hb := value_bellman hK R1 hγ0 hγ1 π s
    have e : ∑ s', K s (π s) s' * (value K R1 γ π s' + c / (1 - γ)) =
        ∑ s', K s (π s) s' * value K R1 γ π s' + c / (1 - γ) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hK s (π s)).2, one_mul]
    rw [e]
    have e2 : γ * (c / (1 - γ)) + c = c / (1 - γ) := by field_simp; ring
    have := hc s (π s)
    nlinarith
  have : value K R1 γ π s ≤ optValue K R1 γ s :=
    Finset.le_sup' (fun π => value K R1 γ π s) (Finset.mem_univ π)
  linarith

lemma optQ_lip [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R1 R2 : S → A → ℝ) (c : ℝ) (hc : ∀ s a, |R1 s a - R2 s a| ≤ c) (s : S) (a : A) :
    |optQ K R1 γ s a - optQ K R2 γ s a| ≤ c / (1 - γ) := by
  have h1g : 0 < 1 - γ := by linarith
  have hV : ∀ s', |optValue K R1 γ s' - optValue K R2 γ s'| ≤ c / (1 - γ) := by
    intro s'
    have h1 := optValue_lip hK hγ0 hγ1 R1 R2 c (fun s a => by
      have := hc s a; rw [abs_le] at this; linarith) s'
    have h2 := optValue_lip hK hγ0 hγ1 R2 R1 c (fun s a => by
      have := hc s a; rw [abs_le] at this; linarith) s'
    rw [abs_le]; constructor <;> linarith
  rw [optQ_diff (P := K) (γ := γ) R2 R1 s a]
  have hs : |∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s')| ≤ c / (1 - γ) := by
    calc |∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s')|
        ≤ ∑ s', |K s a s' * (optValue K R1 γ s' - optValue K R2 γ s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', K s a s' * (c / (1 - γ)) := Finset.sum_le_sum fun s' _ => by
          rw [abs_mul, abs_of_nonneg ((hK s a).1 s')]
          exact mul_le_mul_of_nonneg_left (hV s') ((hK s a).1 s')
      _ = c / (1 - γ) := by rw [← Finset.sum_mul, (hK s a).2, one_mul]
  have h3 := hc s a
  have e : optQ K R2 γ s a + (R1 s a - R2 s a) +
      γ * ∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s') - optQ K R2 γ s a =
      (R1 s a - R2 s a) + γ * ∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s') := by ring
  rw [e]
  have e2 : c + γ * (c / (1 - γ)) = c / (1 - γ) := by field_simp; ring
  calc |(R1 s a - R2 s a) + γ * ∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s')|
      ≤ |R1 s a - R2 s a| + |γ * ∑ s', K s a s' * (optValue K R1 γ s' - optValue K R2 γ s')| :=
        abs_add_le _ _
    _ ≤ c + γ * (c / (1 - γ)) := by
        rw [abs_mul, abs_of_nonneg hγ0]
        have := mul_le_mul_of_nonneg_left hs hγ0
        linarith
    _ = c / (1 - γ) := e2

lemma argmax_eq (Q1 Q2 : S → A → ℝ) (π1 π2 : S → A) (ω η : ℝ) (hω : 0 < ω)
    (hsep : ∀ s, ∃ a₀, ∀ a, a ≠ a₀ → Q1 s a + ω ≤ Q1 s a₀)
    (h1 : ∀ s a, Q1 s a ≤ Q1 s (π1 s)) (h2 : ∀ s a, Q2 s a ≤ Q2 s (π2 s))
    (hη : ∀ s a, |Q1 s a - Q2 s a| ≤ η) (hηω : 2 * η < ω) : π1 = π2 := by
  funext s
  obtain ⟨a₀, ha₀⟩ := hsep s
  have e1 : π1 s = a₀ := by
    by_contra hne
    have := ha₀ _ hne
    have := h1 s a₀
    linarith
  have e2 : π2 s = a₀ := by
    by_contra hne
    have h3 := ha₀ _ hne
    have h4 := h2 s a₀
    have h5 := (abs_le.mp (hη s a₀)).2
    have h6 := (abs_le.mp (hη s (π2 s))).1
    linarith
  rw [e1, e2]

lemma loo_policy [Nonempty A] (hK : IsTransitionKernel K) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (R : S → A → ℝ) (ω : ℝ) (hω : 0 < ω) (hsep : IsSeparated K R γ ω)
    (π : S → A) (hπ : IsOptimal K R γ π) (s0 : S) (u : ℝ)
    (hu : |u - (1 - γ) * optValue K R γ s0| < ω * (1 - γ) / 2)
    (π2 : S → A) (hπ2 : IsOptimal (absorbKernel K s0 (π s0)) (absorbReward R s0 (π s0) u) γ π2) :
    π = π2 := by
  have h1g : 0 < 1 - γ := by linarith
  have hKa := abs_kernel hK s0 (π s0)
  have hstar := abs_star hK hγ0 hγ1 R s0 (π s0) (optimal_optQ hK hγ0 hγ1 R π hπ s0)
  set a0 := π s0 with ha0
  set us := (1 - γ) * optValue K R γ s0 with hus
  have hQ : ∀ s a, optQ (absorbKernel K s0 a0) (absorbReward R s0 a0 us) γ s a = optQ K R γ s a := by
    intro s a
    unfold optQ
    simp_rw [hstar]
    by_cases h : s = s0 ∧ a = a0
    · obtain ⟨rfl, rfl⟩ := h
      simp only [absorbReward, absorbKernel, and_self, if_true]
      have := optimal_optQ hK hγ0 hγ1 R π hπ s
      unfold optQ at this
      rw [this, hus]; simp; ring
    · simp only [absorbReward, absorbKernel, h, if_false]
  refine argmax_eq (optQ K R γ) (optQ (absorbKernel K s0 a0) (absorbReward R s0 a0 u) γ) π π2 ω
    (|u - us| / (1 - γ)) hω hsep ?_ ?_ ?_ ?_
  · intro s a
    rw [optimal_optQ hK hγ0 hγ1 R π hπ s]; exact optQ_le hK hγ0 hγ1 R s a
  · intro s a
    rw [optimal_optQ hKa hγ0 hγ1 _ π2 hπ2 s]; exact optQ_le hKa hγ0 hγ1 _ s a
  · intro s a
    rw [← hQ s a]
    refine optQ_lip hKa hγ0 hγ1 _ _ _ (fun s a => ?_) s a
    simp only [absorbReward]
    split_ifs
    · rw [abs_sub_comm]
    · simp
  · rw [mul_div_assoc', div_lt_iff₀ h1g]
    linarith

end Absorb
end L6
open MeasureTheory Matrix
namespace L6
open BreakingSample.Perturbed FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable {P : S → A → S → ℝ} {N : ℕ}

section Good

/-- The one-sided deviation event of row `(s,a)` for the test function `G` with scale `B`. -/
def devEv (P : S → A → S → ℝ) (L : ℝ) (x : Samples S A N) (s : S) (a : A) (G : S → ℝ) (B : ℝ) :
    Prop :=
  (N:ℝ) * (2 * Real.sqrt (∑ j, P s a j * (G j - ∑ j, P s a j * G j) ^ 2) * Real.sqrt (L / N) +
    2 * B * (L / N)) < ∑ i, (G (x s a i) - ∑ j, P s a j * G j)

lemma emp_rowUpd (x : Samples S A N) (s0 : S) (a0 : A) (y : Fin N → S) :
    absorbKernel (empKernel (rowUpd x s0 a0 y)) s0 a0 = absorbKernel (empKernel x) s0 a0 := by
  funext s a s'
  by_cases h : s = s0 ∧ a = a0
  · simp [absorbKernel, h]
  · simp only [absorbKernel, h, if_false, empKernel, rowUpd_ne x s0 a0 y s a h]

lemma abs_dev_le (hP : IsTransitionKernel P) (W : S → ℝ) (hW : ∀ y, 0 ≤ W y) (s : S) (a : A)
    (z : S) : |W z - ∑ j, P s a j * W j| ≤ ‖W‖ ∧
      |(fun y => -W y) z - ∑ j, P s a j * (fun y => -W y) j| ≤ ‖W‖ := by
  have hμ0 : 0 ≤ ∑ j, P s a j * W j :=
    Finset.sum_nonneg fun y _ => mul_nonneg ((hP s a).1 y) (hW y)
  have hμ1 : ∑ j, P s a j * W j ≤ ‖W‖ := by
    calc ∑ j, P s a j * W j ≤ ∑ j, P s a j * ‖W‖ :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le_norm' _ y) ((hP s a).1 y)
      _ = ‖W‖ := by rw [← Finset.sum_mul, (hP s a).2, one_mul]
  have h1 := le_norm' W z
  have h2 := hW z
  have e : (fun y => -W y) z - ∑ j, P s a j * (fun y => -W y) j = -(W z - ∑ j, P s a j * W j) := by
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [e, abs_neg]
  have : |W z - ∑ j, P s a j * W j| ≤ ‖W‖ := by rw [abs_le]; constructor <;> linarith
  exact ⟨this, this⟩

/-- Index of the deviation events: `j = 0` is the lower tail of `V⁽⁰⁾`, `j = k+1` the upper
tail of `V⁽ᵏ⁾`. -/
def badEv (P : S → A → S → ℝ) (r : S → A → ℝ) (γ L : ℝ) {ι : Type}
    (Pol : ι → S → A → Samples S A N → (S → A)) (q : S × A × ι × ℕ) (x : Samples S A N) : Prop :=
  if q.2.2.2 = 0 then
    devEv P L x q.1 q.2.1 (fun y => -auxV P r γ (Pol q.2.2.1 q.1 q.2.1 x) 0 y)
      ‖auxV P r γ (Pol q.2.2.1 q.1 q.2.1 x) 0‖
  else
    devEv P L x q.1 q.2.1 (auxV P r γ (Pol q.2.2.1 q.1 q.2.1 x) (q.2.2.2 - 1))
      ‖auxV P r γ (Pol q.2.2.1 q.1 q.2.1 x) (q.2.2.2 - 1)‖

lemma badEv_prob (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ r s a) (L : ℝ) (hL : 0 < L) (hN : 0 < N) {ι : Type}
    (Pol : ι → S → A → Samples S A N → (S → A))
    (hPol : ∀ p s a x y, Pol p s a (rowUpd x s a y) = Pol p s a x) (q : S × A × ι × ℕ) :
    sampleProb P N (badEv P r γ L Pol q) ≤ Real.exp (-L) := by
  obtain ⟨s, a, p, j⟩ := q
  have hWnn : ∀ (π : S → A) k y, 0 ≤ auxV P r γ π k y := fun π k y => auxV_nonneg hP hγ0 hγ1 hr k y
  by_cases hj : j = 0
  · have := cond_tail hP s a L hL hN (fun x => fun y => -auxV P r γ (Pol p s a x) 0 y)
      (fun x => ‖auxV P r γ (Pol p s a x) 0‖) (fun x y => by simp only [hPol])
      (fun x y => by simp only [hPol]) (fun x => norm_nonneg _)
      (fun x z => (abs_dev_le hP _ (hWnn _ 0) s a z).2)
    refine le_trans (le_of_eq ?_) this
    unfold sampleProb badEv devEv
    simp only [hj, if_true]
  · have := cond_tail hP s a L hL hN (fun x => auxV P r γ (Pol p s a x) (j - 1))
      (fun x => ‖auxV P r γ (Pol p s a x) (j - 1)‖) (fun x y => by simp only [hPol])
      (fun x y => by simp only [hPol]) (fun x => norm_nonneg _)
      (fun x z => (abs_dev_le hP _ (hWnn _ (j - 1)) s a z).1)
    refine le_trans (le_of_eq ?_) this
    unfold sampleProb badEv devEv
    simp only [hj, if_false]

lemma dev_up (hP : IsTransitionKernel P) (hN : 0 < N) (L : ℝ) (hL : 0 < L) (x : Samples S A N)
    (π : S → A) (s : S) (W : S → ℝ) (h : ¬ devEv P L x s (π s) W ‖W‖) :
    ∑ s', empKernel x s (π s) s' * W s' - ∑ s', P s (π s) s' * W s' ≤
      2 * Real.sqrt (L / N) * Real.sqrt (varPi P π W s) + 2 * Real.sqrt (L / N) ^ 2 * ‖W‖ := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  unfold devEv at h
  rw [not_lt] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [emp_sum x s (π s) W, var_eq P hP π W s, Real.sq_sqrt (div_pos hL hNr).le]
  rw [div_sub' (by positivity), div_le_iff₀ hNr]
  have e3 : (N:ℝ) * (2 * Real.sqrt (∑ j, P s (π s) j * (W j - ∑ j, P s (π s) j * W j) ^ 2) *
      Real.sqrt (L / N) + 2 * ‖W‖ * (L / N)) =
      (2 * Real.sqrt (L / N) * Real.sqrt (∑ j, P s (π s) j * (W j - ∑ j, P s (π s) j * W j) ^ 2) +
        2 * (L / N) * ‖W‖) * N := by ring
  linarith

lemma dev_lo (hP : IsTransitionKernel P) (hN : 0 < N) (L : ℝ) (hL : 0 < L) (x : Samples S A N)
    (π : S → A) (s : S) (W : S → ℝ) (h : ¬ devEv P L x s (π s) (fun y => -W y) ‖W‖) :
    -(2 * Real.sqrt (L / N) * Real.sqrt (varPi P π W s) + 2 * Real.sqrt (L / N) ^ 2 * ‖W‖) ≤
      ∑ s', empKernel x s (π s) s' * W s' - ∑ s', P s (π s) s' * W s' := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  unfold devEv at h
  rw [not_lt] at h
  have e1 : ∑ j, P s (π s) j * ((fun y => -W y) j - ∑ j, P s (π s) j * (fun y => -W y) j) ^ 2 =
      ∑ j, P s (π s) j * (W j - ∑ j, P s (π s) j * W j) ^ 2 := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ((fun y => -W y) (x s (π s) i) - ∑ j, P s (π s) j * (fun y => -W y) j) =
      -(∑ i, W (x s (π s) i) - N * ∑ j, P s (π s) j * W j) := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e1, e2] at h
  rw [emp_sum x s (π s) W, var_eq P hP π W s, Real.sq_sqrt (div_pos hL hNr).le]
  rw [div_sub' (by positivity), le_div_iff₀ hNr]
  have e3 : (N:ℝ) * (2 * Real.sqrt (∑ j, P s (π s) j * (W j - ∑ j, P s (π s) j * W j) ^ 2) *
      Real.sqrt (L / N) + 2 * ‖W‖ * (L / N)) =
      (2 * Real.sqrt (L / N) * Real.sqrt (∑ j, P s (π s) j * (W j - ∑ j, P s (π s) j * W j) ^ 2) +
        2 * (L / N) * ‖W‖) * N := by ring
  linarith

/-- On the good event, every policy covered by the family is evaluated accurately. -/
lemma good_value (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ : ℝ) (hγ0' : 0 < γ) (hγ1 : γ < 1)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (L : ℝ) (hL : 0 < L) (hN : 0 < N)
    (hε : L / N * (32 * Real.exp 1 ^ 2) ≤ 1 - γ) (l0 : ℕ) (hl0 : 1 ≤ l0)
    (hl0' : -Real.log (1 - γ) ≤ l0) {ι : Type} (Pol : ι → S → A → Samples S A N → (S → A))
    (I : Finset ι) (x : Samples S A N)
    (hgood : ¬ ∃ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ I ×ˢ
      Finset.range (l0 + 2), badEv P r γ L Pol q x)
    (π : S → A) (hπ : ∀ s, ∃ p ∈ I, Pol p s (π s) x = π) :
    ‖(fun s => value (empKernel x) r γ π s - value P r γ π s)‖ ≤
      6 * (Real.sqrt 2 * Real.sqrt (L / N) / Real.sqrt ((1 - γ) ^ 3)) := by
  have hγ0 := hγ0'.le
  have h1g : 0 < 1 - γ := by linarith
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hQ := emp_kernel hN x
  set ε := Real.sqrt (L / N) with hεdef
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hεsq : ε ^ 2 = L / N := Real.sq_sqrt (div_pos hL hNr).le
  have hε' : ε ^ 2 * (32 * Real.exp 1 ^ 2) ≤ 1 - γ := by rw [hεsq]; exact hε
  have hdev : ∀ k, k ≤ l0 → ∀ s, (∑ s', empKernel x s (π s) s' * auxV P r γ π k s' -
      ∑ s', P s (π s) s' * auxV P r γ π k s') ≤
      2 * ε * Real.sqrt (varPi P π (auxV P r γ π k) s) + 2 * ε ^ 2 * ‖auxV P r γ π k‖ := by
    intro k hk s
    obtain ⟨p, hp, hpe⟩ := hπ s
    refine dev_up hP hN L hL x π s _ (fun hE => hgood ⟨(s, π s, p, k + 1), ?_, ?_⟩)
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨hp, by omega⟩
    · simp only [badEv, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hpe]; exact hE
  have hdev0 : ∀ s, -(2 * ε * Real.sqrt (varPi P π (auxV P r γ π 0) s) +
      2 * ε ^ 2 * ‖auxV P r γ π 0‖) ≤
      (∑ s', empKernel x s (π s) s' * auxV P r γ π 0 s' - ∑ s', P s (π s) s' * auxV P r γ π 0 s') := by
    intro s
    obtain ⟨p, hp, hpe⟩ := hπ s
    refine dev_lo hP hN L hL x π s _ (fun hE => hgood ⟨(s, π s, p, 0), ?_, ?_⟩)
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨hp, by omega⟩
    · simp only [badEv, if_true, hpe]; exact hE
  have hc := chain hP hQ hγ0' hγ1 hr ε hε0 hε' l0 hl0 hl0' hdev hdev0
  have hlink2 := link2_arith γ ε ‖auxV P r γ π 0‖ ‖auxV P r γ π 1‖ hγ0' hγ1 hε0 hε' (norm_nonneg _)
    (auxV0_le hP hγ0 hγ1 hr) (auxV_step hP hγ0' hγ1 (fun s a => (hr s a).1) 0)
  exact le_trans (norm_le_of _ _ (by
    have := norm_nonneg (auxV P r γ π 1); have := norm_nonneg (auxV P r γ π 0); positivity) hc)
    hlink2

end Good
end L6
open MeasureTheory Matrix
namespace L6
open BreakingSample.Perturbed FoundationsML.ReinforcementLearning

/-- The leave-one-out policy family: for `p ≤ M` an optimal policy of the empirical
`(s,a)`-absorbing MDP with absorbing reward `p h`; for `p > M` the fixed policy `πs`. -/
noncomputable def polFam {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    [Nonempty A] {N : ℕ} (r : S → A → ℝ) (γ h : ℝ) (M : ℕ) (πs : S → A) (p : ℕ) (s : S) (a : A)
    (x : Samples S A N) : S → A :=
  if p ≤ M then Classical.epsilon (fun π => IsOptimal (absorbKernel (empKernel x) s a)
    (absorbReward r s a (p * h)) γ π) else πs

lemma l5_L (nS nA γ ω δ Nr : ℝ) (hS1 : 1 ≤ nS) (hA1 : 1 ≤ nA) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hδ0 : 0 < δ) (hδ3 : δ < 1 / 3) (hNr : 0 < Nr)
    (hN : 224 * Real.exp 1 ^ 2 * Real.log (nS * nA / ((1 - γ) * δ * ω)) / (1 - γ) ≤ Nr) :
    0 < Real.log (32 * nS * nA / ((1 - γ) ^ 3 * ω * δ)) ∧
    Real.log (32 * nS * nA / ((1 - γ) ^ 3 * ω * δ)) / Nr * (32 * Real.exp 1 ^ 2) ≤ 1 - γ := by
  have h1g : 0 < 1 - γ := by linarith
  have hSA : 1 ≤ nS * nA := by nlinarith
  have hgω : (1 - γ) * ω < 1 := by nlinarith
  set X := nS * nA / ((1 - γ) * δ * ω) with hX
  have hX0 : 0 < X := by positivity
  have hX3 : 3 < X := by
    rw [hX, lt_div_iff₀ (by positivity)]
    have : (1 - γ) * δ * ω < δ := by nlinarith
    linarith
  have hlogX : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hXg : 1 / (1 - γ) ≤ X := by
    rw [hX, div_le_div_iff₀ h1g (by positivity)]
    have : δ * ω ≤ 1 := by nlinarith
    nlinarith
  have hg1 : 1 ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1g]; linarith
  set L := Real.log (32 * nS * nA / ((1 - γ) ^ 3 * ω * δ)) with hL
  have hY : 32 * nS * nA / ((1 - γ) ^ 3 * ω * δ) = 32 * X * (1 / (1 - γ)) ^ 2 := by
    rw [hX]; field_simp
  have hYge : 1 < 32 * nS * nA / ((1 - γ) ^ 3 * ω * δ) := by
    rw [hY]
    have : 1 ≤ (1 / (1 - γ)) ^ 2 := one_le_pow₀ hg1
    nlinarith
  have hLpos : 0 < L := Real.log_pos hYge
  have hLle : L ≤ 7 * Real.log X := by
    have h1 : 32 * nS * nA / ((1 - γ) ^ 3 * ω * δ) ≤ 32 * X ^ 3 := by
      rw [hY]
      have : (1 / (1 - γ)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hXg 2
      nlinarith
    have h2 : L ≤ Real.log (32 * X ^ 3) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    linarith
  refine ⟨hLpos, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hNr]
  have h := hN
  rw [div_le_iff₀ h1g] at h
  have := mul_le_mul_of_nonneg_left hLle (by positivity : (0:ℝ) ≤ 32 * Real.exp 1 ^ 2)
  nlinarith

lemma l5_levels (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    1 ≤ ⌈-Real.log (1 - γ)⌉₊ ∧ -Real.log (1 - γ) ≤ (⌈-Real.log (1 - γ)⌉₊ : ℝ) ∧
      ((⌈-Real.log (1 - γ)⌉₊ : ℝ) + 2) * (1 - γ) ≤ 3 := by
  have h1g : 0 < 1 - γ := by linarith
  set l0 := ⌈-Real.log (1 - γ)⌉₊ with hl0def
  have hlog1 : Real.log (1 - γ) < 0 := Real.log_neg h1g (by linarith)
  have hl0' : -Real.log (1 - γ) ≤ l0 := Nat.le_ceil _
  have hl0 : 1 ≤ l0 := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (l0:ℝ) = 0 := by rw [h0]; simp
    linarith)
  have hl0lt : (l0:ℝ) < -Real.log (1 - γ) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogle : -Real.log (1 - γ) ≤ 1 / (1 - γ) - 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / (1 - γ))
    rwa [Real.log_div (by norm_num) h1g.ne', Real.log_one, zero_sub] at this
  refine ⟨hl0, hl0', ?_⟩
  have : (l0:ℝ) * (1 - γ) ≤ 1 := by
    have h' : (l0:ℝ) ≤ 1 / (1 - γ) := by linarith
    rw [le_div_iff₀ h1g] at h'; linarith
  nlinarith

lemma l5_net (γ ω : ℝ) (hγ1 : γ < 1) (hγ0 : 0 < γ) (hω0 : 0 < ω) (hω1 : ω < 1) :
    ((⌈1 / (ω * (1 - γ) / 2)⌉₊ : ℝ) + 2) * (ω * (1 - γ)) ≤ 5 := by
  have h1g : 0 < 1 - γ := by linarith
  have hgω : (1 - γ) * ω < 1 := by nlinarith
  have hh : 0 < ω * (1 - γ) / 2 := by positivity
  have hMlt : (⌈1 / (ω * (1 - γ) / 2)⌉₊ : ℝ) < 1 / (ω * (1 - γ) / 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have : (⌈1 / (ω * (1 - γ) / 2)⌉₊ : ℝ) * (ω * (1 - γ) / 2) < 1 + ω * (1 - γ) / 2 := by
    have := mul_lt_mul_of_pos_right hMlt hh
    rwa [add_mul, one_div_mul_cancel hh.ne', one_mul] at this
  generalize (⌈1 / (ω * (1 - γ) / 2)⌉₊ : ℝ) = m at this ⊢
  linarith

lemma l5_count (nS nA γ ω δ m2 l2 : ℝ) (hS : 0 < nS) (hA : 0 < nA) (hγ1 : γ < 1) (hγ0 : 0 < γ)
    (hω0 : 0 < ω) (hδ0 : 0 < δ) (hm2 : m2 * (ω * (1 - γ)) ≤ 5) (hl2 : l2 * (1 - γ) ≤ 3)
    (hm0 : 0 ≤ m2) (hl0 : 0 ≤ l2) :
    nS * nA * m2 * l2 * ((1 - γ) ^ 3 * ω * δ / (32 * nS * nA)) ≤ δ := by
  have h1g : 0 < 1 - γ := by linarith
  calc nS * nA * m2 * l2 * ((1 - γ) ^ 3 * ω * δ / (32 * nS * nA))
      = (m2 * (ω * (1 - γ))) * (l2 * (1 - γ)) * (1 - γ) * δ / 32 := by
        field_simp
    _ ≤ 5 * 3 * 1 * δ / 32 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ hδ0.le
        apply mul_le_mul _ (by linarith) h1g.le (by norm_num)
        exact mul_le_mul hm2 hl2 (by positivity) (by norm_num)
    _ ≤ δ := by linarith

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
variable {N : ℕ}

lemma l5_cover (r : S → A → ℝ) (γ ω : ℝ)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hω0 : 0 < ω)
    (hN0 : 0 < N) (πs : S → A) (x : Samples S A N)
    (hsepx : IsSeparated (empKernel x) r γ ω) (π : S → A) (hπ : IsOptimal (empKernel x) r γ π)
    (s : S) : ∃ p ∈ Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2),
      polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs p s (π s) x = π := by
  have h1g : 0 < 1 - γ := by linarith
  have hQ := emp_kernel hN0 x
  set h := ω * (1 - γ) / 2 with hhdef
  have hh : 0 < h := by positivity
  set M := ⌈1 / h⌉₊ with hMdef
  have hb := optValue_bounds hQ hγ0.le hγ1 r hr s
  set us := (1 - γ) * optValue (empKernel x) r γ s with hus
  have hus0 : 0 ≤ us := mul_nonneg h1g.le hb.1
  have hus1 : us ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hb.2 h1g.le
    rwa [mul_one_div_cancel h1g.ne'] at this
  set p := ⌊us / h⌋₊ with hp
  have hp1 : (p:ℝ) * h ≤ us := by
    have := Nat.floor_le (div_nonneg hus0 hh.le)
    rwa [← hp, le_div_iff₀ hh] at this
  have hp2 : us < ((p:ℝ) + 1) * h := by
    have := Nat.lt_floor_add_one (us / h)
    rwa [← hp, div_lt_iff₀ hh] at this
  have hpM : p ≤ M := by
    have h1 : p ≤ ⌊1 / h⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hus1 hh.le)
    exact le_trans h1 (Nat.floor_le_ceil _)
  refine ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
  have hex : ∃ π' : S → A, IsOptimal (absorbKernel (empKernel x) s (π s))
      (absorbReward r s (π s) (p * h)) γ π' := by
    obtain ⟨π', h1, -⟩ := opt_facts (abs_kernel hQ s (π s)) hγ0.le hγ1
      (absorbReward r s (π s) (p * h))
    exact ⟨π', fun s => (h1 s).symm⟩
  have hspec := Classical.epsilon_spec hex
  have hPe : polFam r γ h M πs p s (π s) x = Classical.epsilon (fun π' => IsOptimal
      (absorbKernel (empKernel x) s (π s)) (absorbReward r s (π s) (p * h)) γ π') := by
    simp only [polFam, if_pos hpM]
  rw [hPe]
  symm
  refine loo_policy hQ hγ0.le hγ1 r ω hω0 hsepx π hπ s (p * h) ?_ _ hspec
  have : h = ω * (1 - γ) / 2 := hhdef
  rw [abs_lt]; constructor <;> nlinarith

lemma l5_good {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ ω L : ℝ)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hω0 : 0 < ω)
    (hN0 : 0 < N) (hL : 0 < L) (hε : L / N * (32 * Real.exp 1 ^ 2) ≤ 1 - γ)
    (πs : S → A) (hπs1 : ∀ s, optValue P r γ s = value P r γ πs s) (x : Samples S A N)
    (hsepx : IsSeparated (empKernel x) r γ ω)
    (hgood : ¬ ∃ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ
      Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2) ×ˢ Finset.range (⌈-Real.log (1 - γ)⌉₊ + 2),
      badEv P r γ L (polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs) q x)
    (π : S → A) (hπ : IsOptimal (empKernel x) r γ π) :
    ‖(fun s => value (empKernel x) r γ π s - value P r γ π s)‖ ≤
        6 * Real.sqrt (2 * L / (N * (1 - γ) ^ 3)) ∧
      ∀ s, optValue P r γ s - value P r γ π s ≤ 12 * Real.sqrt (2 * L / (N * (1 - γ) ^ 3)) := by
  have h1g : 0 < 1 - γ := by linarith
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  obtain ⟨hl0, hl0', -⟩ := l5_levels γ hγ0 hγ1
  have hBeq : Real.sqrt (2 * L / (N * (1 - γ) ^ 3)) =
      Real.sqrt 2 * Real.sqrt (L / N) / Real.sqrt ((1 - γ) ^ 3) := by
    have : 2 * L / (N * (1 - γ) ^ 3) = 2 * (L / N) / (1 - γ) ^ 3 := by field_simp
    rw [this, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have cover := l5_cover r γ ω hr hγ0 hγ1 hω0 hN0 πs x hsepx π hπ
  have cover_s : ∀ s, ∃ p ∈ Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2),
      polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs p s (πs s) x = πs := by
    intro s
    refine ⟨⌈1 / (ω * (1 - γ) / 2)⌉₊ + 1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [polFam, show ¬ (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 1 ≤ ⌈1 / (ω * (1 - γ) / 2)⌉₊) by omega,
      if_false]
  have hv1 := good_value hP r γ hγ0 hγ1 hr L hL hN0 hε _ hl0 hl0' _ _ x hgood π cover
  have hv2 := good_value hP r γ hγ0 hγ1 hr L hL hN0 hε _ hl0 hl0' _ _ x hgood πs cover_s
  rw [hBeq]
  refine ⟨hv1, fun s => ?_⟩
  have a1 := le_trans (abs_le_norm' _ s) hv1
  have a2 := le_trans (abs_le_norm' _ s) hv2
  try simp only at a1 a2
  have a3 : value (empKernel x) r γ πs s ≤ value (empKernel x) r γ π s := by
    rw [hπ s]; exact Finset.le_sup' (fun π => value (empKernel x) r γ π s) (Finset.mem_univ πs)
  rw [hπs1 s]
  rw [abs_le] at a1 a2
  linarith [a1.1, a2.2]

lemma l5_bad [Nonempty S] {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (r : S → A → ℝ) (γ ω δ L : ℝ)
    (hr : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hδ0 : 0 < δ) (hN0 : 0 < N) (hL : 0 < L)
    (hexpL : Real.exp (-L) = (1 - γ) ^ 3 * ω * δ /
      (32 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) (πs : S → A) :
    sampleProb P N (fun x => ∃ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ
      Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2) ×ˢ Finset.range (⌈-Real.log (1 - γ)⌉₊ + 2),
      badEv P r γ L (polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs) q x) ≤ δ := by
  have hPolI : ∀ p s a (x : Samples S A N) y,
      polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs p s a (rowUpd x s a y) =
      polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs p s a x := by
    intro p s a x y; simp only [polFam, emp_rowUpd]
  obtain ⟨-, -, hl2⟩ := l5_levels γ hγ0 hγ1
  have hm2 := l5_net γ ω hγ1 hγ0 hω0 hω1
  have hS : (0:ℝ) < Fintype.card S := by
    have := (Fintype.card_pos (α := S)); exact_mod_cast this
  have hA : (0:ℝ) < Fintype.card A := by
    have := (Fintype.card_pos (α := A)); exact_mod_cast this
  calc _ ≤ ∑ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ
      Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2) ×ˢ Finset.range (⌈-Real.log (1 - γ)⌉₊ + 2),
        sampleProb P N (badEv P r γ L
          (polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs) q) :=
        sampleProb_union hP _ _
    _ ≤ ∑ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ
      Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2) ×ˢ Finset.range (⌈-Real.log (1 - γ)⌉₊ + 2),
        Real.exp (-L) := Finset.sum_le_sum fun q _ =>
          badEv_prob hP r γ hγ0.le hγ1 (fun s a => (hr s a).1) L hL hN0 _ hPolI q
    _ = (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((⌈1 / (ω * (1 - γ) / 2)⌉₊ : ℝ) + 2) *
          ((⌈-Real.log (1 - γ)⌉₊ : ℝ) + 2) *
          ((1 - γ) ^ 3 * ω * δ / (32 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ))) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_product, Finset.card_product,
          Finset.card_univ, Finset.card_univ, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, hexpL]
        push_cast; ring
    _ ≤ δ := l5_count _ _ γ ω δ _ _ hS hA hγ1 hγ0 hω0 hδ0 hm2 hl2 (by positivity) (by positivity)

end L6

open BreakingSample.Perturbed L6

theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S A : Type) [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]
      [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ),
      IsDiscountedMDP P r γ →
    ∀ (ω δ : ℝ) (N : ℕ), 0 < ω → ω < 1 → 0 < δ → 0 < N →
      sampleProb P N (fun x => ¬ IsSeparated (empKernel x) r γ ω) ≤ δ →
      c₀ * Real.log ((Fintype.card S : ℝ) * Fintype.card A /
        ((1 - γ) * δ * ω)) / (1 - γ) ≤ (N : ℝ) →
      sampleProb P N (fun x => ¬ ∀ π : S → A,
        IsOptimal (empKernel x) r γ π →
          ‖(fun s => value (empKernel x) r γ π s - value P r γ π s)‖ ≤
            6 * Real.sqrt (2 * Real.log
              (32 * Fintype.card S * Fintype.card A /
                ((1 - γ) ^ 3 * ω * δ)) / (N * (1 - γ) ^ 3)) ∧
          ∀ s, optValue P r γ s - value P r γ π s ≤
            12 * Real.sqrt (2 * Real.log
              (32 * Fintype.card S * Fintype.card A /
                ((1 - γ) ^ 3 * ω * δ)) / (N * (1 - γ) ^ 3))) ≤
        3 * δ := by
  refine ⟨224 * Real.exp 1 ^ 2, by positivity, ?_⟩
  intro S A _ _ _ _ _ _ P r γ hM ω δ N hω0 hω1 hδ0 hN0 hsep hN
  obtain ⟨hP, hr, hγ0', hγ1, -, -⟩ := hM
  by_cases hδ3 : 1 / 3 ≤ δ
  · exact le_trans (sampleProb_le_one hP _) (by linarith)
  rw [not_le] at hδ3
  have hS1 : (1:ℝ) ≤ Fintype.card S := Nat.one_le_cast.mpr Fintype.card_pos
  have hA1 : (1:ℝ) ≤ Fintype.card A := Nat.one_le_cast.mpr Fintype.card_pos
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  obtain ⟨hLpos, hε⟩ := l5_L _ _ γ ω δ N hS1 hA1 hγ0' hγ1 hω0 hω1 hδ0 hδ3 hNr hN
  have hexpL : Real.exp (-Real.log (32 * Fintype.card S * Fintype.card A /
      ((1 - γ) ^ 3 * ω * δ))) = (1 - γ) ^ 3 * ω * δ /
        (32 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log (by
      have h1g : 0 < 1 - γ := by linarith
      positivity), inv_div]
  obtain ⟨πs, hπs1, -⟩ := opt_facts hP hγ0'.le hγ1 r
  have hbad := l5_bad (N := N) hP r γ ω δ _ hr hγ0' hγ1 hω0 hω1 hδ0 hN0 hLpos hexpL πs
  calc _ ≤ sampleProb P N (fun x => ¬ IsSeparated (empKernel x) r γ ω ∨
        ∃ q ∈ (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset A) ×ˢ
          Finset.range (⌈1 / (ω * (1 - γ) / 2)⌉₊ + 2) ×ˢ Finset.range (⌈-Real.log (1 - γ)⌉₊ + 2),
          badEv P r γ _ (polFam r γ (ω * (1 - γ) / 2) ⌈1 / (ω * (1 - γ) / 2)⌉₊ πs) q x) := by
        refine sampleProb_mono hP _ _ (fun x hx => ?_)
        by_contra hc
        rw [not_or, not_not] at hc
        exact hx (l5_good hP r γ ω _ hr hγ0' hγ1 hω0 hN0 hLpos hε πs hπs1 x hc.1 hc.2)
    _ ≤ δ + δ := le_trans (sampleProb_or hP _ _) (add_le_add hsep hbad)
    _ ≤ 3 * δ := by linarith
