import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model
import Definitions.Def_BreakingSample_Perturbed_Sampling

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


/-- The unit vector at the coordinate `(s0, a0)`. -/
def ev (s0 : S) (a0 : A) : S → A → ℝ := fun s a => if s = s0 ∧ a = a0 then 1 else 0

lemma cube_meas (ξ : ℝ) :
    MeasurableSet (Set.univ.pi fun _ : S => Set.univ.pi fun _ : A => Set.Icc (0:ℝ) ξ) :=
  MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma vol_box (L : S → A → ℝ) (hL : ∀ s a, 0 ≤ L s a) :
    volume (Set.univ.pi fun s : S => Set.univ.pi fun a : A => Set.Icc (0:ℝ) (L s a)) =
      ENNReal.ofReal (∏ s, ∏ a, L s a) := by
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg
    (fun s _ => Finset.prod_nonneg fun a _ => hL s a)]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [volume_pi_pi, ENNReal.ofReal_prod_of_nonneg (fun a _ => hL s a)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Real.volume_Icc, sub_zero]

lemma box_bound (ξ w : ℝ) (hξ : 0 < ξ) (hw : 0 < w) (s0 : S) (a0 : A)
    (F : Set (S → A → ℝ)) (hF : MeasurableSet F)
    (hsep : ∀ ζ : S → A → ℝ, ∀ Δ : ℝ, w ≤ Δ → ζ ∈ F → ζ + Δ • ev s0 a0 ∈ F → False)
    (K : ℕ) (hK : 0 < K) :
    unifCube S A ξ F ≤ ENNReal.ofReal (1 / K + w / ξ) := by
  set C := (Set.univ.pi fun _ : S => Set.univ.pi fun _ : A => Set.Icc (0:ℝ) ξ) with hC
  set G := C ∩ F with hG
  have hGm : MeasurableSet G := (cube_meas ξ).inter hF
  set e := ev s0 a0 with he
  set T : ℕ → Set (S → A → ℝ) := fun k => (fun ζ => ζ + (-((k:ℝ) * w)) • e) ⁻¹' G with hT
  have hTm : ∀ k, MeasurableSet (T k) := fun k => hGm.preimage (measurable_add_const _)
  have hTμ : ∀ k, volume (T k) = volume G := fun k => measure_preimage_add_right _ _ _
  have key : ∀ ζ : S → A → ℝ, ∀ j k : ℕ, j < k → ζ ∈ T j → ζ ∈ T k → False := by
    intro ζ j k hlt hj hk
    have hjG : ζ + (-((j:ℝ) * w)) • e ∈ G := hj
    have hkG : ζ + (-((k:ℝ) * w)) • e ∈ G := hk
    apply hsep (ζ + (-((k:ℝ) * w)) • e) (((k:ℝ) - j) * w) _ hkG.2
    · have : ζ + (-((k:ℝ) * w)) • e + (((k:ℝ) - j) * w) • e = ζ + (-((j:ℝ) * w)) • e := by
        rw [add_assoc, ← add_smul]; congr 2; ring
      rw [this]; exact hjG.2
    · have : (1:ℝ) ≤ (k:ℝ) - j := by
        have : (j:ℝ) + 1 ≤ k := by exact_mod_cast hlt
        linarith
      nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K)) T := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro ζ hj hk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact key ζ j k hlt hj hk
    · exact key ζ k j hlt hk hj
  set q : ℝ := 1 + K * w / ξ with hq
  have hq1 : 1 ≤ q := by
    have : 0 ≤ K * w / ξ := by positivity
    linarith
  set c : S → A → ℝ := fun s a => if s = s0 ∧ a = a0 then q else 1 with hc
  set L : S → A → ℝ := fun s a => ξ * c s a with hL
  have hc0 : ∀ s a, 0 ≤ c s a := fun s a => by
    simp only [hc]; split_ifs <;> linarith
  have hL0 : ∀ s a, 0 ≤ L s a := fun s a => mul_nonneg hξ.le (hc0 s a)
  have hsub : (⋃ k ∈ Finset.range K, T k) ⊆
      Set.univ.pi fun s : S => Set.univ.pi fun a : A => Set.Icc (0:ℝ) (L s a) := by
    intro ζ hζ
    simp only [Set.mem_iUnion, Finset.mem_range] at hζ
    obtain ⟨k, hk, hζk⟩ := hζ
    have hC' : ζ + (-((k:ℝ) * w)) • e ∈ C := hζk.1
    simp only [hC, Set.mem_univ_pi, Set.mem_Icc] at hC' ⊢
    intro s a
    have h1 := hC' s a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, ev] at h1
    simp only [hL, hc]
    by_cases hsa : s = s0 ∧ a = a0
    · rw [if_pos hsa] at h1 ⊢
      have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk.le
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have : ξ * q = ξ + K * w := by rw [hq]; field_simp
      rw [this]
      constructor
      · nlinarith
      · nlinarith
    · rw [if_neg hsa] at h1 ⊢
      simp only [mul_zero, add_zero, mul_one] at h1 ⊢
      exact h1
  set p : ℝ := ∏ s : S, ∏ a : A, ξ with hp
  have hppos : 0 < p := Finset.prod_pos fun s _ => Finset.prod_pos fun a _ => hξ
  have hprodL : ∏ s, ∏ a, L s a = p * q := by
    have h1 : ∏ s, ∏ a, L s a = p * ∏ s, ∏ a, c s a := by
      simp only [hL, hp, Finset.prod_mul_distrib]
    have h2 : ∏ s, ∏ a, c s a = q := by
      rw [Fintype.prod_eq_single s0]
      · rw [Fintype.prod_eq_single a0]
        · simp [hc]
        · intro a ha; simp [hc, ha]
      · intro s hs
        simp [hc, hs]
    rw [h1, h2]
  have hμC : volume C = ENNReal.ofReal p := by
    rw [hC, hp]; exact vol_box (fun _ _ => ξ) (fun _ _ => hξ.le)
  have hKG : (K : ENNReal) * volume G ≤ ENNReal.ofReal (p * q) := by
    rw [← hprodL, ← vol_box L hL0]
    calc (K : ENNReal) * volume G = ∑ k ∈ Finset.range K, volume (T k) := by
          simp [hTμ]
      _ = volume (⋃ k ∈ Finset.range K, T k) :=
          (measure_biUnion_finset hdisj fun k _ => hTm k).symm
      _ ≤ _ := measure_mono hsub
  have hGfin : volume G ≠ ⊤ := by
    have : volume G ≤ volume C := measure_mono Set.inter_subset_left
    rw [hμC] at this
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
  have hunif : unifCube S A ξ F = (ENNReal.ofReal p)⁻¹ * volume G := by
    unfold unifCube
    rw [ProbabilityTheory.cond_apply (cube_meas ξ), ← hC, hμC]
  rw [hunif]
  have hfin : (ENNReal.ofReal p)⁻¹ * volume G ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hppos).ne') hGfin
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hppos.le]
  set g := (volume G).toReal with hg
  have hKg : (K:ℝ) * g ≤ p * q := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKG
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hg' : g ≤ p * q / K := by rw [le_div_iff₀ hKpos]; linarith
  calc p⁻¹ * g ≤ p⁻¹ * (p * q / K) := mul_le_mul_of_nonneg_left hg' (inv_nonneg.mpr hppos.le)
    _ = 1 / K + w / ξ := by rw [hq]; field_simp

end L6

open BreakingSample.Perturbed L6

theorem solution {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ ξ δ : ℝ)
    (hM : IsDiscountedMDP P r γ) (hξ : 0 < ξ) (hδ : 0 < δ) :
    unifCube S A ξ {ζ | ¬ ∀ π : S → A,
      IsOptimal P (fun s a => r s a + ζ s a) γ π →
      ∀ s a, a ≠ π s →
        optQ P (fun s a => r s a + ζ s a) γ s a +
          ξ * δ * (1 - γ) / (3 * Fintype.card S * (Fintype.card A : ℝ) ^ 2) <
        optQ P (fun s a => r s a + ζ s a) γ s (π s)} ≤
      ENNReal.ofReal δ := by
  obtain ⟨hP, -, hγ0', hγ1, -, -⟩ := hM
  have hγ0 := hγ0'.le
  set nS : ℝ := (Fintype.card S : ℝ) with hnS
  set nA : ℝ := (Fintype.card A : ℝ) with hnA
  have hSpos : (0:ℝ) < nS := Nat.cast_pos.mpr Fintype.card_pos
  have hA1 : (1:ℝ) ≤ nA := Nat.one_le_cast.mpr Fintype.card_pos
  set τ := ξ * δ * (1 - γ) / (3 * nS * nA ^ 2) with hτ
  have hτpos : 0 < τ := by
    rw [hτ]
    have : 0 < 1 - γ := by linarith
    positivity
  set w := 2 * τ / (1 - γ) with hw
  have hwpos : 0 < w := div_pos (by linarith) (by linarith)
  have hw2 : (1 - γ) * w = 2 * τ := by
    rw [hw]
    have : (1 - γ) ≠ 0 := by linarith
    field_simp
  set E : S → A → Set (S → A → ℝ) := fun s0 a0 =>
    {ζ | optValue P (fun s a => r s a + ζ s a) γ s0 ≤ optQ P (fun s a => r s a + ζ s a) γ s0 a0} ∩
      ⋃ b ∈ ({a0}ᶜ : Set A),
        {ζ | optValue P (fun s a => r s a + ζ s a) γ s0 ≤
          optQ P (fun s a => r s a + ζ s a) γ s0 b + τ} with hE
  have hincl : {ζ : S → A → ℝ | ¬ ∀ π : S → A,
      IsOptimal P (fun s a => r s a + ζ s a) γ π →
      ∀ s a, a ≠ π s →
        optQ P (fun s a => r s a + ζ s a) γ s a + τ <
        optQ P (fun s a => r s a + ζ s a) γ s (π s)} ⊆ ⋃ p : S × A, E p.1 p.2 := by
    intro ζ hζ
    simp only [Set.mem_setOf_eq, not_forall, not_lt] at hζ
    obtain ⟨π, hopt, s, a, hne, hle⟩ := hζ
    simp only [Set.mem_iUnion]
    refine ⟨(s, π s), ?_⟩
    have hq := optimal_optQ hP hγ0 hγ1 _ π hopt s
    refine ⟨hq.ge, ?_⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨a, hne, by rw [← hq]; exact hle⟩
  have hcont_val : ∀ (π : S → A) (s : S),
      Continuous fun ζ : S → A → ℝ => value P (fun s a => r s a + ζ s a) γ π s := by
    intro π s
    have : (fun ζ : S → A → ℝ => value P (fun s a => r s a + ζ s a) γ π s) =
        fun ζ => ∑ s', BreakingSample.Perturbed.resolvent P γ π s s' *
          (r s' (π s') + ζ s' (π s')) := by
      funext ζ
      exact (congrFun (value_resolvent hP hγ0 hγ1 (fun s a => r s a + ζ s a) π) s).trans rfl
    rw [this]
    exact continuous_finset_sum _ fun s' _ => continuous_const.mul
      (continuous_const.add ((continuous_apply (π s')).comp (continuous_apply s')))
  have hcont_opt : ∀ s, Continuous fun ζ : S → A → ℝ =>
      optValue P (fun s a => r s a + ζ s a) γ s := by
    intro s
    unfold optValue
    exact Continuous.finset_sup'_apply _ (fun π _ => hcont_val π s)
  have hcont_Q : ∀ s a, Continuous fun ζ : S → A → ℝ =>
      optQ P (fun s a => r s a + ζ s a) γ s a := by
    intro s a
    unfold optQ
    have h3 : Continuous fun ζ : S → A → ℝ =>
        ∑ s', P s a s' * optValue P (fun s a => r s a + ζ s a) γ s' :=
      continuous_finset_sum _ fun s' _ => continuous_const.mul (hcont_opt s')
    have h4 : Continuous fun ζ : S → A → ℝ => r s a + ζ s a :=
      continuous_const.add ((continuous_apply a).comp (continuous_apply s))
    have h5 : Continuous fun ζ : S → A → ℝ =>
        γ * ∑ s', P s a s' * optValue P (fun s a => r s a + ζ s a) γ s' :=
      continuous_const.mul h3
    exact h4.add h5
  have hEm : ∀ s0 a0, MeasurableSet (E s0 a0) := by
    intro s0 a0
    exact (measurableSet_le (hcont_opt s0).measurable (hcont_Q s0 a0).measurable).inter
      (MeasurableSet.biUnion (Set.to_countable _) fun b _ =>
        measurableSet_le (hcont_opt s0).measurable ((hcont_Q s0 b).measurable.add_const τ))
  have hsep : ∀ s0 a0, ∀ ζ : S → A → ℝ, ∀ Δ : ℝ, w ≤ Δ → ζ ∈ E s0 a0 →
      ζ + Δ • ev s0 a0 ∈ E s0 a0 → False := by
    intro s0 a0 ζ Δ hΔ h1 h2
    have hΔpos : 0 < Δ := lt_of_lt_of_le hwpos hΔ
    have hR' : ∀ s a, (fun s a => r s a + (ζ + Δ • ev s0 a0) s a) s a =
        (fun s a => r s a + ζ s a) s a + if s = s0 ∧ a = a0 then Δ else 0 := by
      intro s a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev]
      split_ifs <;> ring
    have h2' := h2.2
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff] at h2'
    obtain ⟨b, hb, hb2⟩ := h2'
    have := slice hP hγ0 hγ1 (fun s a => r s a + ζ s a)
      (fun s a => r s a + (ζ + Δ • ev s0 a0) s a) s0 a0 Δ hΔpos hR' τ h1.1 ⟨b, hb, hb2⟩
    have : (1 - γ) * w ≤ (1 - γ) * Δ := mul_le_mul_of_nonneg_left hΔ (by linarith)
    linarith
  set K : ℕ := ⌈3 * nS * nA / δ⌉₊ + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos _
  have hKr : 3 * nS * nA / δ ≤ (K:ℝ) := by
    have := Nat.le_ceil (3 * nS * nA / δ)
    rw [hK]; push_cast; linarith
  have hbox : ∀ p : S × A, unifCube S A ξ (E p.1 p.2) ≤ ENNReal.ofReal (1 / K + w / ξ) :=
    fun p => box_bound ξ w hξ hwpos p.1 p.2 (E p.1 p.2) (hEm p.1 p.2) (hsep p.1 p.2) K hKpos
  have hKr' : (0:ℝ) < K := by exact_mod_cast hKpos
  have harith : (Fintype.card (S × A) : ℝ) * (1 / K + w / ξ) ≤ δ := by
    rw [Fintype.card_prod, Nat.cast_mul, ← hnS, ← hnA]
    have e1 : nS * nA * (1 / K) ≤ δ / 3 := by
      rw [div_le_iff₀ hδ] at hKr
      rw [mul_one_div, div_le_iff₀ hKr']
      linarith
    have e2 : nS * nA * (w / ξ) = 2 * δ / (3 * nA) := by
      rw [hw, hτ]
      have : (1 - γ) ≠ 0 := by linarith
      field_simp
    have e3 : 2 * δ / (3 * nA) ≤ 2 * δ / 3 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    rw [mul_add]
    linarith
  calc unifCube S A ξ _ ≤ unifCube S A ξ (⋃ p : S × A, E p.1 p.2) := measure_mono hincl
    _ ≤ ∑ p : S × A, unifCube S A ξ (E p.1 p.2) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ p : S × A, ENNReal.ofReal (1 / K + w / ξ) := Finset.sum_le_sum fun p _ => hbox p
    _ = ENNReal.ofReal ((Fintype.card (S × A) : ℝ) * (1 / K + w / ξ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal harith
