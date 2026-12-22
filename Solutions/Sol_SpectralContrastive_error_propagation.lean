import Mathlib
import Definitions.Def_SpectralContrastive_Basic

open Finset
namespace ECh

/-- the coarea functional -/
noncomputable def Psi {V : Type*} (U : Finset V) (q p : V → V → ℝ) (a : V → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, (q u v * min (a u) (a v) + p u v * (a u + a v))

noncomputable def ind {V : Type*} [DecidableEq V] (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

lemma layer {V : Type*} [DecidableEq V] (U : Finset V) (q p : V → V → ℝ) :
    ∀ (n : ℕ) (a : V → ℝ), (∀ v ∈ U, 0 ≤ a v) → (U.filter fun v => 0 < a v).card = n →
      n ≠ 0 → Psi U q p a ≤ 0 →
      ∃ A : Finset V, A.Nonempty ∧ A ⊆ U ∧ (∀ v ∈ A, 0 < a v) ∧ Psi U q p (ind A) ≤ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha hn hn0 hP
  set A := U.filter fun v => 0 < a v with hA
  have hAne : A.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image A a hAne
  have hmpos : 0 < a m := (Finset.mem_filter.1 hm).2
  by_cases h1 : Psi U q p (ind A) ≤ 0
  · exact ⟨A, hAne, Finset.filter_subset _ _, fun v hv => (Finset.mem_filter.1 hv).2, h1⟩
  push Not at h1
  set a' : V → ℝ := fun v => a v - a m * ind A v with ha'
  have key : ∀ v ∈ U, (v ∈ A ∧ a m ≤ a v) ∨ (v ∉ A ∧ a v = 0) := by
    intro v hv
    by_cases h : v ∈ A
    · exact Or.inl ⟨h, hmin v h⟩
    · refine Or.inr ⟨h, ?_⟩
      have : ¬ 0 < a v := fun h' => h (Finset.mem_filter.2 ⟨hv, h'⟩)
      linarith [ha v hv]
  have hdec : Psi U q p a = a m * Psi U q p (ind A) + Psi U q p a' := by
    unfold Psi
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h2 : min (a u) (a v) = a m * min (ind A u) (ind A v) + min (a' u) (a' v) := by
      simp only [ha', ind]
      rcases key u hu with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases key v hv with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        simp only [h, g, if_true, if_false, h', g']
      · rw [min_self, mul_one, min_sub_sub_right]; ring
      · rw [min_eq_right (by linarith), min_eq_right (by norm_num), min_eq_right (by linarith)]; ring
      · rw [min_eq_left (by linarith), min_eq_left (by norm_num), min_eq_left (by linarith)]; ring
      · simp
    have h3 : a u + a v = a m * (ind A u + ind A v) + (a' u + a' v) := by simp only [ha']; ring
    rw [h2, h3]; ring
  have hP' : Psi U q p a' < 0 := by nlinarith [mul_pos hmpos h1]
  have ha'0 : ∀ v ∈ U, 0 ≤ a' v := by
    intro v hv
    simp only [ha', ind]
    rcases key v hv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  have hsub : (U.filter fun v => 0 < a' v) ⊆ A.erase m := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · rintro rfl; simp [ha', ind, hm] at hv2
    · rcases key v hv1 with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact h
      · simp [ha', ind, h, h'] at hv2
  have hcard : (U.filter fun v => 0 < a' v).card < n := by
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    rw [Finset.card_erase_of_mem hm]; omega
  have hne : (U.filter fun v => 0 < a' v).card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero] at h0
    have hz : ∀ v ∈ U, a' v = 0 := by
      intro v hv
      by_contra hne
      have : v ∈ U.filter fun v => 0 < a' v :=
        Finset.mem_filter.2 ⟨hv, lt_of_le_of_ne (ha'0 v hv) (Ne.symm hne)⟩
      rw [h0] at this; simp at this
    have : Psi U q p a' = 0 := by
      unfold Psi
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      simp [hz u hu, hz v hv]
    linarith
  obtain ⟨B, hB, hBU, hB1, hB2⟩ := ih _ hcard a' ha'0 rfl hne hP'.le
  refine ⟨B, hB, hBU, fun v hv => ?_, hB2⟩
  have h1 := hB1 v hv
  have : 0 ≤ ind A v := by unfold ind; split_ifs <;> norm_num
  simp only [ha'] at h1
  nlinarith [mul_nonneg hmpos.le this]

lemma abs_sub_min (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- consistent sampling, carved greedily -/
lemma carve {V Ω : Type*} [DecidableEq V] [Fintype Ω] (a : V → Ω → ℝ)
    (ha : ∀ v ω, 0 ≤ a v ω) (ha1 : ∀ v, ∑ ω, a v ω = 1) (c b : V → V → ℝ)
    (hc : ∀ u v, 0 ≤ c u v) (hb : ∀ u v, 0 ≤ b u v) :
    ∀ (n : ℕ) (U : Finset V), U.card = n → ∃ σ : V → V, (∀ v ∈ U, σ v ∈ U) ∧
      ∑ u ∈ U, ∑ v ∈ U, (if σ u = σ v then b u v else c u v) ≤
        ∑ u ∈ U, ∑ v ∈ U, (c u v * ∑ ω, |a u ω - a v ω| + b u v * ∑ ω, min (a u ω) (a v ω)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, by simp, by simp⟩
  set M : V → V → ℝ := fun u v => c u v * ∑ ω, |a u ω - a v ω| + b u v * ∑ ω, min (a u ω) (a v ω)
    with hM
  have hM0 : ∀ u v, 0 ≤ M u v := fun u v => add_nonneg
    (mul_nonneg (hc u v) (Finset.sum_nonneg fun ω _ => abs_nonneg _))
    (mul_nonneg (hb u v) (Finset.sum_nonneg fun ω _ => le_min (ha u ω) (ha v ω)))
  -- cost − released budget
  set q : V → V → ℝ := fun u v => b u v - 2 * c u v + M u v
  set p : V → V → ℝ := fun u v => c u v - M u v
  have hsum : ∑ ω, Psi U q p (fun v => a v ω) ≤ 0 := by
    unfold Psi
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun v hv => ?_
    have e1 : ∑ ω, (q u v * min (a u ω) (a v ω) + p u v * (a u ω + a v ω)) =
        q u v * (∑ ω, min (a u ω) (a v ω)) + p u v * 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ha1, ha1]; norm_num
    have e2 : ∑ ω, |a u ω - a v ω| = 2 - 2 * ∑ ω, min (a u ω) (a v ω) := by
      simp_rw [abs_sub_min]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha1, ha1, Finset.mul_sum]; norm_num
    have e3 : ∑ ω, min (a u ω) (a v ω) ≤ 1 := by
      rw [← ha1 u]; exact Finset.sum_le_sum fun ω _ => min_le_left _ _
    rw [e1]
    have e4 : M u v = c u v * (2 - 2 * ∑ ω, min (a u ω) (a v ω)) +
      b u v * ∑ ω, min (a u ω) (a v ω) := by simp only [hM, e2]
    have : q u v * (∑ ω, min (a u ω) (a v ω)) + p u v * 2 =
        M u v * (∑ ω, min (a u ω) (a v ω) - 1) := by
      simp only [q, p]; linear_combination (1:ℝ) * (-e4)
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (hM0 u v) (by linarith)
  obtain ⟨v0, hv0⟩ := hne
  have hex : ∃ ω, (U.filter fun v => 0 < a v ω).card ≠ 0 ∧ Psi U q p (fun v => a v ω) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ ω, (U.filter fun v => 0 < a v ω).card = 0 → Psi U q p (fun v => a v ω) = 0 := by
      intro ω h0
      rw [Finset.card_eq_zero] at h0
      have hz : ∀ v ∈ U, a v ω = 0 := by
        intro v hv
        by_contra hne
        have : v ∈ U.filter fun v => 0 < a v ω :=
          Finset.mem_filter.2 ⟨hv, lt_of_le_of_ne (ha v ω) (Ne.symm hne)⟩
        rw [h0] at this; simp at this
      unfold Psi
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      simp [hz u hu, hz v hv]
    have hge : ∀ ω, 0 ≤ Psi U q p (fun v => a v ω) := by
      intro ω
      by_cases h : (U.filter fun v => 0 < a v ω).card = 0
      · exact (hz ω h).ge
      · exact (hcon ω h).le
    have hpos : ∃ ω, 0 < a v0 ω := by
      by_contra h
      push Not at h
      have := ha1 v0
      rw [Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (ha v0 ω)] at this
      norm_num at this
    obtain ⟨ω0, hω0⟩ := hpos
    have : 0 < Psi U q p (fun v => a v ω0) := by
      refine hcon ω0 ?_
      rw [Finset.card_ne_zero]
      exact ⟨v0, Finset.mem_filter.2 ⟨hv0, hω0⟩⟩
    have := Finset.sum_pos' (fun ω _ => hge ω) ⟨ω0, Finset.mem_univ _, this⟩
    linarith
  obtain ⟨ω, hω, hPω⟩ := hex
  obtain ⟨A, ⟨x0, hx0⟩, hAU, -, hAP⟩ := layer U q p _ (fun v => a v ω) (fun v _ => ha v ω) rfl hω hPω
  have hlt : (U \ A).card < n := by
    rw [← hU]
    exact Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (h (hAU hx0))).2 hx0⟩
  obtain ⟨τ, hτ, hτ2⟩ := ih _ hlt (U \ A) rfl
  refine ⟨fun v => if v ∈ A then x0 else τ v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ A
    · simp [h, hAU hx0]
    · simp only [h, if_false]; exact (Finset.mem_sdiff.1 (hτ v (Finset.mem_sdiff.2 ⟨hv, h⟩))).1
  have hsd : ∀ f : V → V → ℝ, ∑ u ∈ U \ A, ∑ v ∈ U \ A, f u v =
      ∑ u ∈ U, ∑ v ∈ U, (1 - ind A u) * (1 - ind A v) * f u v := by
    intro f
    rw [← Finset.sum_sdiff hAU, add_comm, Finset.sum_eq_zero (s := A), zero_add]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_sdiff hAU, add_comm, Finset.sum_eq_zero (s := A), zero_add]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [ind, (Finset.mem_sdiff.1 hu).2, (Finset.mem_sdiff.1 hv).2]
      · intro v hv; simp [ind, hv]
    · intro u hu
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [ind, hu]
  rw [hsd, hsd] at hτ2
  have hfin : ∑ u ∈ U, ∑ v ∈ U, (if (if u ∈ A then x0 else τ u) = (if v ∈ A then x0 else τ v)
        then b u v else c u v) =
      ∑ u ∈ U, ∑ v ∈ U, ((1 - ind A u) * (1 - ind A v) * (if τ u = τ v then b u v else c u v)) +
      (Psi U q p (ind A) + ∑ u ∈ U, ∑ v ∈ U, (1 - (1 - ind A u) * (1 - ind A v)) * M u v) := by
    unfold Psi
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hne : ∀ w ∈ U, w ∉ A → τ w ≠ x0 := fun w hw hwA h =>
      (Finset.mem_sdiff.1 (hτ w (Finset.mem_sdiff.2 ⟨hw, hwA⟩))).2 (h ▸ hx0)
    by_cases h : u ∈ A <;> by_cases g : v ∈ A
    · simp [ind, h, g, q, p]; ring
    · simp [ind, h, g, q, p, (hne v hv g).symm]
    · simp [ind, h, g, q, p, (hne u hu h)]
    · simp [ind, h, g, q, p]
  have hfin2 : ∑ u ∈ U, ∑ v ∈ U, M u v =
      ∑ u ∈ U, ∑ v ∈ U, ((1 - ind A u) * (1 - ind A v) * M u v) +
      ∑ u ∈ U, ∑ v ∈ U, (1 - (1 - ind A u) * (1 - ind A v)) * M u v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    ring
  change ∑ u ∈ U, ∑ v ∈ U, (if (if u ∈ A then x0 else τ u) = (if v ∈ A then x0 else τ v)
        then b u v else c u v) ≤ ∑ u ∈ U, ∑ v ∈ U, M u v
  rw [hfin, hfin2]
  linarith

end ECh

open Finset
namespace ECh

noncomputable def bt (y : ℝ) (b : Bool) : ℝ :=
  if b then Real.cos (Real.pi / 4 + y / 2) else Real.sin (Real.pi / 4 + y / 2)

lemma bt_nonneg {y : ℝ} (hy : |y| ≤ 1) (b : Bool) : 0 ≤ bt y b := by
  have h := abs_le.1 hy
  have hp := Real.pi_gt_three
  unfold bt
  split_ifs
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

lemma bt_sum (x y : ℝ) : ∑ b, bt x b * bt y b = Real.cos ((x - y) / 2) := by
  have : (x - y) / 2 = (Real.pi / 4 + x / 2) - (Real.pi / 4 + y / 2) := by ring
  rw [this, Real.cos_sub]
  simp [bt]

noncomputable def ps {J : Type*} [Fintype J] (z : J → ℝ) (ω : J → Bool) : ℝ := ∏ j, bt (z j) (ω j)

lemma ps_nonneg {J : Type*} [Fintype J] {z : J → ℝ} (hz : ∀ j, |z j| ≤ 1) (ω : J → Bool) :
    0 ≤ ps z ω := Finset.prod_nonneg fun j _ => bt_nonneg (hz j) _

lemma ps_inner {J : Type*} [Fintype J] [DecidableEq J] (z z' : J → ℝ) :
    ∑ ω, ps z ω * ps z' ω = ∏ j, Real.cos ((z j - z' j) / 2) := by
  unfold ps
  simp_rw [← Finset.prod_mul_distrib, ← bt_sum]
  rw [Fintype.prod_sum]

lemma ps_one {J : Type*} [Fintype J] [DecidableEq J] (z : J → ℝ) :
    ∑ ω, ps z ω ^ 2 = 1 := by
  simp_rw [sq, ps_inner]; simp

lemma ps_min {J : Type*} [Fintype J] [DecidableEq J] {z z' : J → ℝ}
    (hz : ∀ j, |z j| ≤ 1) (hz' : ∀ j, |z' j| ≤ 1) :
    ∑ ω, min (ps z ω ^ 2) (ps z' ω ^ 2) ≤ Real.exp (-(∑ j, (z j - z' j) ^ 2) / 10) := by
  calc ∑ ω, min (ps z ω ^ 2) (ps z' ω ^ 2) ≤ ∑ ω, ps z ω * ps z' ω := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have h1 := ps_nonneg hz ω
        have h2 := ps_nonneg hz' ω
        rcases le_total (ps z ω) (ps z' ω) with h | h
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
    _ = ∏ j, Real.cos ((z j - z' j) / 2) := ps_inner z z'
    _ ≤ ∏ j, Real.exp (-(z j - z' j) ^ 2 / 10) := by
        have hb : ∀ j, |(z j - z' j) / 2| ≤ 1 := by
          intro j
          have h1 := abs_le.1 (hz j)
          have h2 := abs_le.1 (hz' j)
          rw [abs_le]; constructor <;> linarith
        refine Finset.prod_le_prod (fun j _ => (Real.cos_pos_of_le_one (hb j)).le) fun j _ => ?_
        set t := (z j - z' j) / 2 with ht
        have h1 := (abs_le.1 (Real.cos_bound (hb j))).2
        have h2 : |t| ^ 4 ≤ t ^ 2 := by
          have : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hb j)
          have h3 : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
          rw [h3, sq_abs] at *
          nlinarith [sq_nonneg t]
        have h3 := Real.add_one_le_exp (-(z j - z' j) ^ 2 / 10)
        have h4 : (z j - z' j) ^ 2 = 4 * t ^ 2 := by rw [ht]; ring
        have h5 : -(z j - z' j) ^ 2 / 10 = -(2/5) * t ^ 2 := by rw [neg_div, h4]; ring
        rw [h5] at h3 ⊢
        nlinarith [sq_nonneg t]
    _ = Real.exp (-(∑ j, (z j - z' j) ^ 2) / 10) := by
        rw [← Real.exp_sum]; congr 1
        rw [← Finset.sum_neg_distrib, Finset.sum_div]

lemma prod_lower {J : Type*} (s : Finset J) (x : J → ℝ) (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 1) :
    1 - ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 - x j) := by
  classical
  have : 1 - ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 - x j) ∧ ∏ j ∈ s, (1 - x j) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hp : 0 ≤ ∏ j ∈ s, (1 - x j) := Finset.prod_nonneg fun j _ => by linarith [h1 j]
      constructor <;> nlinarith [h0 a, h1 a, ih.1, ih.2]
  exact this.1

lemma ps_tv {J : Type*} [Fintype J] [DecidableEq J] {z z' : J → ℝ}
    (hz : ∀ j, |z j| ≤ 1) (hz' : ∀ j, |z' j| ≤ 1) :
    ∑ ω, |ps z ω ^ 2 - ps z' ω ^ 2| ≤ Real.sqrt (∑ j, (z j - z' j) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  set B := ∑ ω, ps z ω * ps z' ω with hB
  have h1 : (∑ ω, |ps z ω ^ 2 - ps z' ω ^ 2|) ^ 2 ≤
      (∑ ω, (ps z ω - ps z' ω) ^ 2) * ∑ ω, (ps z ω + ps z' ω) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => |ps z ω - ps z' ω|)
      (fun ω => |ps z ω + ps z' ω|)
    have e : ∀ ω, |ps z ω ^ 2 - ps z' ω ^ 2| = |ps z ω - ps z' ω| * |ps z ω + ps z' ω| := by
      intro ω; rw [← abs_mul]; congr 1; ring
    simp only [e]
    simpa only [sq_abs] using this
  have h2 : ∑ ω, (ps z ω - ps z' ω) ^ 2 = 2 - 2 * B := by
    have : ∀ ω, (ps z ω - ps z' ω) ^ 2 = ps z ω ^ 2 + ps z' ω ^ 2 - 2 * (ps z ω * ps z' ω) := by
      intro ω; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ps_one, ps_one, ← Finset.mul_sum]; norm_num
    rfl
  have h3 : ∑ ω, (ps z ω + ps z' ω) ^ 2 = 2 + 2 * B := by
    have : ∀ ω, (ps z ω + ps z' ω) ^ 2 = ps z ω ^ 2 + ps z' ω ^ 2 + 2 * (ps z ω * ps z' ω) := by
      intro ω; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ps_one, ps_one, ← Finset.mul_sum]; norm_num
    rfl
  have h4 : 1 - (∑ j, (z j - z' j) ^ 2) / 4 ≤ B ^ 2 := by
    rw [hB, ps_inner, ← Finset.prod_pow]
    simp_rw [Real.cos_sq']
    refine le_trans ?_ (prod_lower _ _ (fun j => sq_nonneg _) (fun j => Real.sin_sq_le_one _))
    rw [Finset.sum_div]
    have : ∑ j, Real.sin ((z j - z' j) / 2) ^ 2 ≤ ∑ j, (z j - z' j) ^ 2 / 4 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := Real.abs_sin_le_abs (x := (z j - z' j) / 2)
      have := sq_le_sq.2 this
      calc _ ≤ _ := this
        _ = _ := by ring
    linarith
  rw [h2, h3] at h1
  nlinarith
end ECh

open Finset
namespace ECh

lemma radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    ‖x‖ * ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp [norm_smul, this]; linarith [norm_nonneg x]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : ‖x‖ • ((‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)) = (x - y) + ((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx', sub_mul, mul_inv_cancel₀ hy', sub_smul]
    simp
  have h2 : ‖((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hy', mul_one,
      Real.norm_eq_abs, norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  calc ‖x‖ * ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ = ‖‖x‖ • ((‖x‖⁻¹ • x) - (‖y‖⁻¹ • y))‖ := by
        rw [norm_smul, norm_norm]
    _ ≤ ‖x - y‖ + ‖((‖y‖ - ‖x‖) * ‖y‖⁻¹) • y‖ := by rw [h1]; exact norm_add_le _ _
    _ ≤ _ := by linarith

lemma radial2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    (‖x‖ ^ 2 + ‖y‖ ^ 2) * ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ 2 * (‖x - y‖ * (‖x‖ + ‖y‖)) := by
  have h1 := radial x y
  have h2 := radial y x
  rw [norm_sub_rev, norm_sub_rev y x] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg x), mul_le_mul_of_nonneg_left h2 (norm_nonneg y)]

lemma energy_bound {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u) (F : V → E) (s lam : ℝ)
    (h0 : 0 ≤ s) (hl : 0 ≤ lam)
    (hmass : ∑ v, (∑ u, w v u) * ‖F v‖ ^ 2 = s)
    (hen : ∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2 ≤ 2 * s * lam) :
    ∑ u, ∑ v, w u v * (‖F u - F v‖ * (‖F u‖ + ‖F v‖)) ≤ 3 * s * Real.sqrt lam := by
  have e1 : ∑ u, ∑ v, w u v * ‖F u‖ ^ 2 = s := by
    rw [← hmass]; exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  have e2 : ∑ u, ∑ v, w u v * ‖F v‖ ^ 2 = s := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs]
  have e3 : ∑ u, ∑ v, w u v * (‖F u‖ + ‖F v‖) ^ 2 ≤ 4 * s := by
    calc _ ≤ ∑ u, ∑ v, (2 * (w u v * ‖F u‖ ^ 2) + 2 * (w u v * ‖F v‖ ^ 2)) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          nlinarith [mul_nonneg (hw u v) (sq_nonneg (‖F u‖ - ‖F v‖))]
      _ = 4 * s := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [e1, e2]; ring
  have hCS : (∑ u, ∑ v, w u v * (‖F u - F v‖ * (‖F u‖ + ‖F v‖))) ^ 2 ≤
      (∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2) * ∑ u, ∑ v, w u v * (‖F u‖ + ‖F v‖) ^ 2 := by
    simp only [← Finset.sum_product']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => ?_) (fun p _ => ?_) (fun p _ => le_of_eq ?_)
    · exact mul_nonneg (hw _ _) (sq_nonneg _)
    · exact mul_nonneg (hw _ _) (sq_nonneg _)
    · ring
  have hA : 0 ≤ ∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hw _ _) (sq_nonneg _)
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have hsq := Real.sq_sqrt hl
  calc _ ≤ _ := hCS
    _ ≤ (2 * s * lam) * (4 * s) := mul_le_mul hen e3
        (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hw _ _) (sq_nonneg _))
        (by positivity)
    _ ≤ (3 * s * Real.sqrt lam) ^ 2 := by
        rw [mul_pow, hsq]; nlinarith [mul_nonneg (mul_nonneg h0 h0) hl]

set_option maxHeartbeats 1600000 in
lemma partition_exists {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) (hs : ∀ u v, w u v = w v u)
    (F : V → EuclideanSpace ℝ ι) (s lam ε : ℝ) (T : ℕ)
    (h0 : 0 < s) (hl : 0 < lam) (hT0 : 1 ≤ T) (hε : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hT : 2 * s ^ 2 * Real.exp (-(T * ε) / 40) ≤ ε / 2)
    (hiso : ∀ z : EuclideanSpace ℝ ι, ∑ v, (∑ u, w v u) * (inner ℝ (F v) z) ^ 2 ≤ ‖z‖ ^ 2)
    (hmass : ∑ v, (∑ u, w v u) * ‖F v‖ ^ 2 = s)
    (hen : ∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2 ≤ 2 * s * lam) :
    ∃ σ : V → V, ∑ u, ∑ v, (if σ u = σ v then 0 else w u v * (‖F u‖ ^ 2 + ‖F v‖ ^ 2)) ≤
        12 * s * (Real.sqrt T * Real.sqrt lam) ∧
      ∀ j, ∑ v ∈ univ.filter (fun v => σ v = j), (∑ u, w v u) * ‖F v‖ ^ 2 ≤ 1 + ε := by
  classical
  set d : V → ℝ := fun v => ∑ u, w v u with hd
  have hd0 : ∀ v, 0 ≤ d v := fun v => Finset.sum_nonneg fun u _ => hw _ _
  set m : V → ℝ := fun v => d v * ‖F v‖ ^ 2 with hm
  have hm0 : ∀ v, 0 ≤ m v := fun v => mul_nonneg (hd0 v) (sq_nonneg _)
  set X : V → EuclideanSpace ℝ ι := fun v => ‖F v‖⁻¹ • F v with hX
  have hX1 : ∀ v, ‖X v‖ ≤ 1 := by
    intro v; simp only [hX]; rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hFX : ∀ v, F v = ‖F v‖ • X v := by
    intro v; simp only [hX]; rw [smul_smul]
    by_cases h : F v = 0
    · simp [h]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  set z : V → Fin T × ι → ℝ := fun v p => X v p.2 with hz
  have hz1 : ∀ v j, |z v j| ≤ 1 := by
    intro v j
    have := PiLp.norm_apply_le (X v) j.2
    rw [Real.norm_eq_abs] at this
    exact this.trans (hX1 v)
  have hzd : ∀ u v, ∑ j, (z u j - z v j) ^ 2 = T * ‖X u - X v‖ ^ 2 := by
    intro u v
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
    simp [hz]
  set far : V → V → ℝ := fun u v => if ε / 4 < ‖X u - X v‖ ^ 2 then m u * m v else 0 with hfar
  have hfar0 : ∀ u v, 0 ≤ far u v := by
    intro u v; simp only [hfar]; split_ifs; exacts [mul_nonneg (hm0 u) (hm0 v), le_rfl]
  set Xb : ℝ := 6 * s * (Real.sqrt T * Real.sqrt lam) with hXb
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT0
  have hXpos : 0 < Xb := by
    have := Real.sqrt_pos.2 hTpos; have := Real.sqrt_pos.2 hl; positivity
  set Yb : ℝ := s ^ 2 * Real.exp (-(T * ε) / 40) with hYb
  have hYpos : 0 < Yb := by positivity
  set sp : V → V → ℝ := fun u v => w u v * (‖F u‖ ^ 2 + ‖F v‖ ^ 2) with hsp
  have hsp0 : ∀ u v, 0 ≤ sp u v := fun u v => mul_nonneg (hw _ _) (by positivity)
  obtain ⟨σ, -, hσ⟩ := carve (fun v ω => ps (z v) ω ^ 2) (fun v ω => sq_nonneg _)
    (fun v => ps_one _) (fun u v => sp u v * Yb) (fun u v => far u v * Xb)
    (fun u v => mul_nonneg (hsp0 u v) hYpos.le) (fun u v => mul_nonneg (hfar0 u v) hXpos.le)
    _ univ rfl
  have hms : ∑ u, ∑ v, m u * m v = s ^ 2 := by
    rw [← Finset.sum_mul_sum, hmass, sq]
  have hB : ∑ u, ∑ v, (sp u v * Yb * ∑ ω, |ps (z u) ω ^ 2 - ps (z v) ω ^ 2| +
      far u v * Xb * ∑ ω, min (ps (z u) ω ^ 2) (ps (z v) ω ^ 2)) ≤ 2 * (Xb * Yb) := by
    calc _ ≤ ∑ u, ∑ v, (2 * Real.sqrt T * Yb * (w u v * (‖F u - F v‖ * (‖F u‖ + ‖F v‖))) +
          Real.exp (-(T * ε) / 40) * Xb * (m u * m v)) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => add_le_add ?_ ?_
          · have h1 := ps_tv (hz1 u) (hz1 v)
            rw [hzd, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
            have h2 := radial2 (F u) (F v)
            calc sp u v * Yb * ∑ ω, |ps (z u) ω ^ 2 - ps (z v) ω ^ 2|
                ≤ sp u v * Yb * (Real.sqrt T * ‖X u - X v‖) :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg (hsp0 u v) hYpos.le)
              _ = (w u v * Yb * Real.sqrt T) * ((‖F u‖ ^ 2 + ‖F v‖ ^ 2) * ‖X u - X v‖) := by
                  simp only [hsp]; ring
              _ ≤ (w u v * Yb * Real.sqrt T) * (2 * (‖F u - F v‖ * (‖F u‖ + ‖F v‖))) :=
                  mul_le_mul_of_nonneg_left h2
                    (mul_nonneg (mul_nonneg (hw _ _) hYpos.le) (Real.sqrt_nonneg _))
              _ = _ := by ring
          · simp only [hfar]
            split_ifs with hf
            · have h1 := ps_min (hz1 u) (hz1 v)
              rw [hzd] at h1
              have h2 : Real.exp (-(T * ‖X u - X v‖ ^ 2) / 10) ≤ Real.exp (-(T * ε) / 40) := by
                apply Real.exp_le_exp.2
                have := mul_le_mul_of_nonneg_left hf.le hTpos.le
                linarith
              calc _ ≤ m u * m v * Xb * Real.exp (-(T * ε) / 40) :=
                    mul_le_mul_of_nonneg_left (h1.trans h2)
                      (mul_nonneg (mul_nonneg (hm0 u) (hm0 v)) hXpos.le)
                _ = _ := by ring
            · rw [zero_mul, zero_mul]
              exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) hXpos.le) (mul_nonneg (hm0 u) (hm0 v))
      _ = 2 * Real.sqrt T * Yb * (∑ u, ∑ v, w u v * (‖F u - F v‖ * (‖F u‖ + ‖F v‖))) +
          Real.exp (-(T * ε) / 40) * Xb * s ^ 2 := by
          rw [← hms]; simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * Real.sqrt T * Yb * (3 * s * Real.sqrt lam) + Real.exp (-(T * ε) / 40) * Xb * s ^ 2 := by
          have := energy_bound w hw hs F s lam h0.le hl.le hmass hen
          gcongr
      _ = 2 * (Xb * Yb) := by rw [hXb, hYb]; ring
  have hJ := hσ.trans hB
  have hsep : ∑ u, ∑ v, (if σ u = σ v then 0 else sp u v) ≤ 2 * Xb := by
    have : (∑ u, ∑ v, (if σ u = σ v then 0 else sp u v)) * Yb ≤ 2 * (Xb * Yb) := by
      refine le_trans ?_ hJ
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · simpa using mul_nonneg (hfar0 u v) hXpos.le
      · exact le_rfl
    nlinarith
  have hfarS : ∑ u, ∑ v, (if σ u = σ v then far u v else 0) ≤ ε / 2 := by
    have : (∑ u, ∑ v, (if σ u = σ v then far u v else 0)) * Xb ≤ 2 * (Xb * Yb) := by
      refine le_trans ?_ hJ
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · exact le_rfl
      · simpa using mul_nonneg (hsp0 u v) hYpos.le
    have h2 : ∑ u, ∑ v, (if σ u = σ v then far u v else 0) ≤ 2 * Yb := by nlinarith
    rw [hYb] at h2; linarith
  refine ⟨σ, by rw [hXb] at hsep; linarith, fun j => ?_⟩
  set S := univ.filter (fun v => σ v = j) with hS
  set μ := ∑ v ∈ S, m v with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun v _ => hm0 v
  change μ ≤ 1 + ε
  have h1 : ∑ u ∈ S, ∑ v ∈ S, m u * m v * (inner ℝ (X v) (X u)) ^ 2 ≤ μ := by
    refine Finset.sum_le_sum fun u _ => ?_
    have h2 := hiso (X u)
    have h3 : ∑ v ∈ S, m v * (inner ℝ (X v) (X u)) ^ 2 ≤ 1 := by
      calc _ ≤ ∑ v, m v * (inner ℝ (X v) (X u)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun v _ _ => mul_nonneg (hm0 v) (sq_nonneg _)
        _ = ∑ v, d v * (inner ℝ (F v) (X u)) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            conv_rhs => rw [hFX v, real_inner_smul_left]
            simp only [hm]; ring
        _ ≤ ‖X u‖ ^ 2 := h2
        _ ≤ 1 := pow_le_one₀ (norm_nonneg _) (hX1 u)
    calc _ = m u * ∑ v ∈ S, m v * (inner ℝ (X v) (X u)) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ m u := mul_le_of_le_one_right (hm0 u) h3
  have h2 : ∑ u ∈ S, ∑ v ∈ S, ((1 - ε / 4) * (m u * m v) - far u v) ≤ μ := by
    refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_) h1
    simp only [hfar]
    have hmm := mul_nonneg (hm0 u) (hm0 v)
    split_ifs with hf
    · nlinarith [mul_nonneg hmm (sq_nonneg (inner ℝ (X v) (X u))), mul_nonneg hmm hε.le]
    · by_cases hu : F u = 0
      · simp [hm, hu]
      by_cases hv : F v = 0
      · simp [hm, hv]
      have hnu : ‖X u‖ = 1 := by
        simp only [hX]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
      have hnv : ‖X v‖ = 1 := by
        simp only [hX]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      have h3 := norm_sub_sq_real (X v) (X u)
      rw [hnu, hnv, norm_sub_rev] at h3
      push Not at hf
      have h4 : 1 - ε / 4 ≤ (inner ℝ (X v) (X u)) ^ 2 := by
        nlinarith [sq_nonneg (1 - inner ℝ (X v) (X u))]
      nlinarith [mul_le_mul_of_nonneg_left h4 hmm]
  have h3 : ∑ u ∈ S, ∑ v ∈ S, far u v ≤ ε / 2 := by
    refine le_trans ?_ hfarS
    calc ∑ u ∈ S, ∑ v ∈ S, far u v = ∑ u ∈ S, ∑ v ∈ S, (if σ u = σ v then far u v else 0) := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
          rw [if_pos ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)]
      _ ≤ ∑ u ∈ S, ∑ v, (if σ u = σ v then far u v else 0) := by
          refine Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => ?_
          split_ifs; exacts [hfar0 u v, le_rfl]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
          Finset.sum_nonneg fun v _ => by split_ifs; exacts [hfar0 u v, le_rfl]
  have h4 : ∑ u ∈ S, ∑ v ∈ S, ((1 - ε / 4) * (m u * m v) - far u v) =
      (1 - ε / 4) * μ ^ 2 - ∑ u ∈ S, ∑ v ∈ S, far u v := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sq]
  rw [h4] at h2
  by_contra hcon
  push Not at hcon
  have a1 : 0 ≤ (1 - ε / 4) * (μ - (1 + ε)) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ ε * (1 / 8 - ε) := mul_nonneg hε.le (by linarith)
  have h5 : ε / 2 ≤ (1 - ε / 4) * μ - 1 := by nlinarith only [a1, a2, hε]
  have a3 := mul_le_mul_of_nonneg_left h5 hμ0
  have a4 : 0 < ε * (μ - 1) := mul_pos hε (by linarith)
  nlinarith only [a3, a4, h2, h3]
end ECh

open Finset
namespace ECh
open SpectralContrastive

noncomputable def ct {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ∑ x' ∈ Sᶜ, w x x'
noncomputable def vl {V : Type*} [Fintype V] (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, degree w x

lemma sweep {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hs : ∀ u v, w u v = w v u) (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v) (R : ℝ)
    (hpos : 0 < ∑ v, degree w v * h v)
    (hR : ∑ u, ∑ v, w u v * |h u - h v| ≤ R * ∑ v, degree w v * h v) :
    ∃ A : Finset V, A.Nonempty ∧ (∀ v ∈ A, 0 < h v) ∧ ct w A ≤ R / 2 * vl w A := by
  have key : ∀ a : V → ℝ, ∑ u, ∑ v, w u v * (a u + a v) = 2 * ∑ v, degree w v * a v := by
    intro a
    have e1 : ∑ u, ∑ v, w u v * a u = ∑ v, degree w v * a v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [degree, Finset.sum_mul]
    have e2 : ∑ u, ∑ v, w u v * a v = ∑ v, degree w v * a v := by
      rw [Finset.sum_comm, ← e1]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [e1, e2]; ring
  have key2 : ∀ a : V → ℝ, Psi univ (fun u v => -2 * w u v) (fun u v => w u v * (1 - R / 2)) a =
      ∑ u, ∑ v, w u v * |a u - a v| - R * ∑ v, degree w v * a v := by
    intro a
    have : R * ∑ v, degree w v * a v = ∑ u, ∑ v, R / 2 * (w u v * (a u + a v)) := by
      simp only [← Finset.mul_sum]; rw [key]; ring
    rw [this, ← Finset.sum_sub_distrib]
    unfold Psi
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [abs_sub_min]; ring
  have hne : (univ.filter fun v => 0 < h v).card ≠ 0 := by
    intro hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    have : ∑ v, degree w v * h v = 0 := Finset.sum_eq_zero fun v hv => by
      rw [le_antisymm (not_lt.1 (hc hv)) (h0 v), mul_zero]
    linarith
  obtain ⟨A, hA, -, hA1, hA2⟩ := layer univ (fun u v => -2 * w u v)
    (fun u v => w u v * (1 - R / 2)) _ h (fun v _ => h0 v) rfl hne (by rw [key2]; linarith)
  refine ⟨A, hA, hA1, ?_⟩
  rw [key2] at hA2
  have hv : ∑ v, degree w v * ind A v = vl w A := by
    simp [ind, vl, Finset.sum_ite_mem]
  have hc1 : ∑ u, ∑ v, w u v * (ind A u * (1 - ind A v)) = ct w A := by
    unfold ct
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        simp [ind, hu, Finset.mem_compl.1 hv]
      · intro v _ hv
        have : v ∈ A := by simpa using hv
        simp [ind, this]
    · intro u _ hu
      exact Finset.sum_eq_zero fun v _ => by simp [ind, hu]
  have hc2 : ∑ u, ∑ v, w u v * |ind A u - ind A v| = 2 * ct w A := by
    have : ∀ u v, w u v * |ind A u - ind A v| =
        w u v * (ind A u * (1 - ind A v)) + w v u * (ind A v * (1 - ind A u)) := by
      intro u v
      rw [hs v u]
      by_cases h : u ∈ A <;> by_cases g : v ∈ A <;> simp [ind, h, g]
    simp only [this, Finset.sum_add_distrib]
    rw [hc1, Finset.sum_comm (f := fun u v => w v u * (ind A v * (1 - ind A u))), hc1]; ring
  rw [hc2, hv] at hA2
  linarith

lemma lower_set {κ : Type*} [DecidableEq κ] (H : Finset κ) (f : κ → ℝ) :
    ∀ n ≤ H.card, ∃ J ⊆ H, J.card = n ∧ ∀ a ∈ J, ∀ b ∈ H \ J, f a ≤ f b := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, by simp, rfl, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨J, hJ, hJn, hJ2⟩ := ih (by omega)
    have hne : (H \ J).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hJ]; omega
    obtain ⟨b, hb, hbm⟩ := Finset.exists_min_image (H \ J) f hne
    have hb' := Finset.mem_sdiff.1 hb
    refine ⟨insert b J, Finset.insert_subset hb'.1 hJ, by
      rw [Finset.card_insert_of_notMem hb'.2, hJn], ?_⟩
    intro a ha c hc
    have hc' : c ∈ H \ J := by
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc ⊢
      exact ⟨hc.1, hc.2.2⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hbm c hc'
    · exact hJ2 a ha c hc'

/-- from many disjoint sparse sets to a sparse partition -/
lemma assemble {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ] (w : V → V → ℝ)
    (hG : IsWeightedGraph w) (σ : V → κ) (H : Finset κ) (A : κ → Finset V)
    (hA : ∀ j ∈ H, (A j).Nonempty) (hAσ : ∀ j ∈ H, ∀ v ∈ A j, σ v = j) (r ζ : ℝ) (hr : 0 ≤ r)
    (hζ : 0 < ζ) (n : ℕ) (hcut : ∀ j ∈ H, ct w (A j) ≤ r * vl w (A j))
    (hcard : ((n : ℝ) + 1) + 3 / 8 * ζ * (n + 1) ≤ H.card) :
    ∃ τ : V → Fin (n + 1), Function.Surjective τ ∧ ∀ i : Fin (n + 1),
        conductance w (Finset.univ.filter fun x => τ x = i) ≤ 3 * (1 + 1 / ζ) * r := by
  classical
  obtain ⟨hw, hs, hd⟩ := hG
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hz1 : 0 < 3 / 8 * ζ * (n + 1) := by positivity
  have hcard' : n + 1 ≤ H.card := by
    have : ((n + 1 : ℕ) : ℝ) ≤ H.card := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨J, hJ, hJn, hJ2⟩ := lower_set H (fun j => vl w (A j)) n (by omega)
  have hbig : r ≤ 3 * (1 + 1 / ζ) * r := by
    have : 0 ≤ 1 / ζ := by positivity
    nlinarith [mul_nonneg this hr]
  have hvpos : ∀ S : Finset V, S.Nonempty → 0 < vl w S := fun S hS =>
    Finset.sum_pos (fun x _ => hd x) hS
  have hcond : ∀ S : Finset V, conductance w S = ct w S / vl w S := fun S => rfl
  set e : J ≃ Fin n := Finset.equivFinOfCardEq hJn with he
  set τ : V → Fin (n + 1) := fun v =>
    if h : σ v ∈ J ∧ v ∈ A (σ v) then (e ⟨σ v, h.1⟩).castSucc else Fin.last n with hτ
  set C := J.biUnion A with hC
  have hfl : (univ.filter fun x => τ x = Fin.last n) = Cᶜ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hC,
      Finset.mem_biUnion, not_exists, not_and]
    constructor
    · intro h j hj hv
      have hσ := hAσ j (hJ hj) v hv
      subst hσ
      simp only [hτ, dif_pos (show σ v ∈ J ∧ v ∈ A (σ v) from ⟨hj, hv⟩)] at h
      exact absurd h (Fin.castSucc_ne_last _)
    · intro h
      simp only [hτ]
      rw [dif_neg]
      rintro ⟨h1, h2⟩
      exact h _ h1 h2
  have hfc : ∀ k : Fin n, (univ.filter fun x => τ x = k.castSucc) = A (e.symm k).1 := by
    intro k
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      simp only [hτ] at h
      split_ifs at h with h'
      · have := Fin.castSucc_injective _ h
        rw [← this, Equiv.symm_apply_apply]
        exact h'.2
      · exact absurd h.symm (Fin.castSucc_ne_last _)
    · intro hv
      have hσ := hAσ _ (hJ (e.symm k).2) v hv
      have h' : σ v ∈ J ∧ v ∈ A (σ v) := by rw [hσ]; exact ⟨(e.symm k).2, hv⟩
      simp only [hτ, dif_pos h']
      congr 1
      rw [← Equiv.eq_symm_apply]
      exact Subtype.ext hσ
  -- the volume of the rest
  have hdisj : ∀ I ⊆ H, (I : Set κ).PairwiseDisjoint A := by
    intro I hI a ha b hb hab
    refine Finset.disjoint_left.2 fun v hva hvb => hab ?_
    rw [← hAσ a (hI ha) v hva, hAσ b (hI hb) v hvb]
  have hcne : (H \ J).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hJ]; omega
  have hsubC : (H \ J).biUnion A ⊆ Cᶜ := by
    intro v hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv
    rw [Finset.mem_compl]
    intro hvC
    obtain ⟨j', hj', hvj'⟩ := Finset.mem_biUnion.1 hvC
    have h1 := hAσ j (Finset.mem_sdiff.1 hj).1 v hvj
    have h2 := hAσ j' (hJ hj') v hvj'
    exact (Finset.mem_sdiff.1 hj).2 (h1 ▸ h2 ▸ hj')
  have hCne : (Cᶜ).Nonempty := by
    obtain ⟨j, hj⟩ := hcne
    obtain ⟨v, hv⟩ := hA j (Finset.mem_sdiff.1 hj).1
    exact ⟨v, hsubC (Finset.mem_biUnion.2 ⟨j, hj, hv⟩)⟩
  have hvolrest : ∑ j ∈ H \ J, vl w (A j) ≤ vl w Cᶜ := by
    unfold vl
    rw [← Finset.sum_biUnion (hdisj _ Finset.sdiff_subset)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubC fun v _ _ => (hd v).le
  have hcutrest : ct w Cᶜ ≤ ∑ j ∈ J, ct w (A j) := by
    unfold ct
    rw [compl_compl, Finset.sum_comm, Finset.sum_biUnion (hdisj _ hJ)]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun x _ => ?_
    calc ∑ y ∈ Cᶜ, w y x = ∑ y ∈ Cᶜ, w x y := Finset.sum_congr rfl fun y _ => hs _ _
      _ ≤ ∑ y ∈ (A j)ᶜ, w x y := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.compl_subset_compl.2 (Finset.subset_biUnion_of_mem A hj)) fun y _ _ => hw _ _
  have hlast : ct w Cᶜ ≤ 3 * (1 + 1 / ζ) * r * vl w Cᶜ := by
    obtain ⟨b, hb, hbm⟩ := Finset.exists_min_image (H \ J) (fun j => vl w (A j)) hcne
    have hb0 : 0 < vl w (A b) := hvpos _ (hA b (Finset.mem_sdiff.1 hb).1)
    have h1 : ∑ j ∈ J, ct w (A j) ≤ n * (r * vl w (A b)) := by
      calc _ ≤ ∑ j ∈ J, r * vl w (A b) := Finset.sum_le_sum fun j hj =>
            (hcut j (hJ hj)).trans (mul_le_mul_of_nonneg_left (hJ2 j hj b hb) hr)
        _ = _ := by rw [Finset.sum_const, hJn, nsmul_eq_mul]
    have h2 : ((H \ J).card : ℝ) * vl w (A b) ≤ ∑ j ∈ H \ J, vl w (A j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => hbm j hj
    have h3 : 3 / 8 * ζ * (n + 1) ≤ ((H \ J).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hJ, Nat.cast_sub (Finset.card_le_card hJ), hJn]; linarith
    have h4 : 3 / 8 * ζ * (n + 1) * vl w (A b) ≤ vl w Cᶜ :=
      (mul_le_mul_of_nonneg_right h3 hb0.le).trans (h2.trans hvolrest)
    have h5 : (n:ℝ) * vl w (A b) ≤ 3 * (1 + 1 / ζ) * vl w Cᶜ := by
      have h6 : (n:ℝ) * vl w (A b) ≤ 8 / (3 * ζ) * (3 / 8 * ζ * (n + 1) * vl w (A b)) := by
        have : 8 / (3 * ζ) * (3 / 8 * ζ * (n + 1) * vl w (A b)) = (n + 1) * vl w (A b) := by
          field_simp
        rw [this]; nlinarith
      have h7 : 8 / (3 * ζ) ≤ 3 * (1 + 1 / ζ) := by
        have : 8 / (3 * ζ) = 8 / 3 * (1 / ζ) := by field_simp
        rw [this]
        have : 0 < 1 / ζ := by positivity
        linarith
      calc _ ≤ _ := h6
        _ ≤ 8 / (3 * ζ) * vl w Cᶜ := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right h7 (hvpos _ hCne).le
    nlinarith [mul_le_mul_of_nonneg_left h5 hr]
  refine ⟨τ, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · obtain ⟨v, hv⟩ := hCne
      rw [← hfl] at hv
      exact ⟨v, (Finset.mem_filter.1 hv).2⟩
    · obtain ⟨v, hv⟩ := hA _ (hJ (e.symm k).2)
      rw [← hfc] at hv
      exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [hfl, hcond, div_le_iff₀ (hvpos _ hCne)]; exact hlast
    · have hj := hJ (e.symm k).2
      rw [hfc, hcond, div_le_iff₀ (hvpos _ (hA _ hj))]
      exact (hcut _ hj).trans (mul_le_mul_of_nonneg_right hbig (hvpos _ (hA _ hj)).le)

lemma merge {V : Type*} [Fintype V] [DecidableEq V] (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v)
    (m : V → ℝ) (K M : ℝ) (hM : 0 ≤ M)
    (h : ∃ σ : V → V, ∑ u, ∑ v, (if σ u = σ v then 0 else c u v) ≤ K ∧
      ∀ j, ∑ v ∈ univ.filter (fun v => σ v = j), m v ≤ M) :
    ∃ σ : V → V, ∑ u, ∑ v, (if σ u = σ v then 0 else c u v) ≤ K ∧
      (∀ j, ∑ v ∈ univ.filter (fun v => σ v = j), m v ≤ M) ∧
      ∀ i ∈ univ.image σ, ∀ j ∈ univ.image σ, i ≠ j →
        M < ∑ v ∈ univ.filter (fun v => σ v = i), m v +
          ∑ v ∈ univ.filter (fun v => σ v = j), m v := by
  classical
  obtain ⟨σ0, h0⟩ := h
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image
    (univ.filter fun σ : V → V => ∑ u, ∑ v, (if σ u = σ v then 0 else c u v) ≤ K ∧
      ∀ j, ∑ v ∈ univ.filter (fun v => σ v = j), m v ≤ M) (fun σ => (univ.image σ).card)
    ⟨σ0, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨σ, h1, h2, fun i hi j hj hij => ?_⟩
  by_contra hcon
  push Not at hcon
  set τ : V → V := fun v => if σ v = j then i else σ v with hτ
  have hτ1 : ∑ u, ∑ v, (if τ u = τ v then 0 else c u v) ≤ K := by
    refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_) h1
    by_cases h : σ u = σ v
    · simp [hτ, h]
    · rw [if_neg h]; split_ifs; exacts [hc u v, le_rfl]
  have hτ2 : ∀ l, ∑ v ∈ univ.filter (fun v => τ v = l), m v ≤ M := by
    intro l
    by_cases hli : l = i
    · subst hli
      have : univ.filter (fun v => τ v = l) =
          univ.filter (fun v => σ v = l) ∪ univ.filter (fun v => σ v = j) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hτ]
        by_cases h : σ v = j <;> simp [h]
      rw [this, Finset.sum_union]
      · exact hcon
      · refine Finset.disjoint_left.2 fun v hv hv' => hij ?_
        rw [← (Finset.mem_filter.1 hv).2, (Finset.mem_filter.1 hv').2]
    · by_cases hlj : l = j
      · subst hlj
        rw [Finset.sum_eq_zero]
        · exact hM
        · intro v hv
          exfalso
          have := (Finset.mem_filter.1 hv).2
          simp only [hτ] at this
          split_ifs at this with h
          · exact hij this
          · exact h this
      · have : univ.filter (fun v => τ v = l) = univ.filter (fun v => σ v = l) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτ]
          by_cases h : σ v = j
          · simp [h, Ne.symm hli, Ne.symm hlj]
          · simp [h]
        rw [this]; exact h2 l
  have h3 := hmin τ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ1, hτ2⟩)
  have h4 : univ.image τ ⊆ (univ.image σ).erase j := by
    intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hl
    simp only [hτ]
    split_ifs with h
    · exact Finset.mem_erase.2 ⟨hij, hi⟩
    · exact Finset.mem_erase.2 ⟨h, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h5 := Finset.card_le_card h4
  rw [Finset.card_erase_of_mem hj] at h5
  have h6 : 0 < (univ.image σ).card := Finset.card_pos.2 ⟨j, hj⟩
  omega

end ECh

open Finset
namespace ECh
open SpectralContrastive

set_option maxHeartbeats 1600000 in
lemma core {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (w : V → V → ℝ) (hG : IsWeightedGraph w) (n s : ℕ) (ζ : ℝ) (hζ : 0 < ζ)
    (hst : (1 + ζ) * ((n:ℝ) + 1) = s)
    (F : V → EuclideanSpace ℝ ι) (lam : ℝ) (T : ℕ) (hl : 0 < lam) (hT0 : 1 ≤ T)
    (hT : 2 * (s:ℝ) ^ 2 * Real.exp (-(T * (ζ / (8 * (1 + ζ)))) / 40) ≤ ζ / (8 * (1 + ζ)) / 2)
    (hiso : ∀ z : EuclideanSpace ℝ ι, ∑ v, degree w v * (inner ℝ (F v) z) ^ 2 ≤ ‖z‖ ^ 2)
    (hmass : ∑ v, degree w v * ‖F v‖ ^ 2 = s)
    (hen : ∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2 ≤ 2 * s * lam) :
    ∃ τ : V → Fin (n + 1), Function.Surjective τ ∧ ∀ i : Fin (n + 1),
        conductance w (Finset.univ.filter fun x => τ x = i) ≤
          360 * (1 + 1 / ζ) ^ 2 * (Real.sqrt T * Real.sqrt lam) := by
  classical
  have hG' := hG
  obtain ⟨hw, hs, hd⟩ := hG'
  set ε := ζ / (8 * (1 + ζ)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 8 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hs0 : (0:ℝ) < s := by rw [← hst]; positivity
  have hzt : 1 ≤ ζ * ((n:ℝ) + 1) := by
    have h1 : ((n + 1 : ℕ) : ℝ) < s := by
      rw [← hst]; push_cast; nlinarith [mul_pos hζ hn1]
    have h2 : n + 1 + 1 ≤ s := by exact_mod_cast h1
    have h3 : ((n + 1 + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast h2
    push_cast at h3; nlinarith
  have hεs : ε * s = ζ * ((n:ℝ) + 1) / 8 := by
    rw [hε, ← hst]; field_simp
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT0
  set X := Real.sqrt T * Real.sqrt lam with hX
  have hXpos : 0 < X := mul_pos (Real.sqrt_pos.2 hTpos) (Real.sqrt_pos.2 hl)
  set m : V → ℝ := fun v => degree w v * ‖F v‖ ^ 2 with hm
  have hm0 : ∀ v, 0 ≤ m v := fun v => mul_nonneg (hd v).le (sq_nonneg _)
  obtain ⟨σ, hsep, hle, hpair⟩ := merge (fun u v => w u v * (‖F u‖ ^ 2 + ‖F v‖ ^ 2))
    (fun u v => mul_nonneg (hw _ _) (by positivity)) m (12 * s * X) (1 + ε) (by linarith)
    (partition_exists w hw hs F s lam ε T hs0 hl hT0 hε0 hε1 hT hiso hmass hen)
  set I := univ.image σ with hI
  set μ : V → ℝ := fun j => ∑ v ∈ univ.filter (fun v => σ v = j), m v with hμ
  have hμs : ∑ j ∈ I, μ j = s := by
    rw [← hmass]
    exact Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v)) m
  set h : V → V → ℝ := fun j v => if σ v = j then ‖F v‖ ^ 2 else 0 with hh
  have hh0 : ∀ j v, 0 ≤ h j v := by
    intro j v; simp only [hh]; split_ifs; exacts [sq_nonneg _, le_rfl]
  have hdh : ∀ j, ∑ v, degree w v * h j v = μ j := by
    intro j; simp only [hμ, hh, hm, Finset.sum_filter, mul_ite, mul_zero]
  set E : V → ℝ := fun j => ∑ u, ∑ v, w u v * |h j u - h j v| with hE
  have hE0 : ∀ j, 0 ≤ E j := fun j => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hw _ _) (abs_nonneg _)
  set P : ℝ := 15 * s * X with hP
  have hPpos : 0 < P := by positivity
  have hEP : ∑ j ∈ I, E j ≤ P := by
    have hmemI : ∀ v, σ v ∈ I := fun v => Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have h1 : ∀ u v, ∑ j ∈ I, |h j u - h j v| ≤ ‖F u - F v‖ * (‖F u‖ + ‖F v‖) +
        (if σ u = σ v then 0 else ‖F u‖ ^ 2 + ‖F v‖ ^ 2) := by
      intro u v
      have hsum : ∀ v, ∑ j ∈ I, h j v = ‖F v‖ ^ 2 := by
        intro v; simp only [hh]; rw [Finset.sum_ite_eq, if_pos (hmemI v)]
      by_cases huv : σ u = σ v
      · rw [if_pos huv, add_zero]
        have : ∀ j, |h j u - h j v| = if σ u = j then |‖F u‖ ^ 2 - ‖F v‖ ^ 2| else 0 := by
          intro j; simp only [hh, huv]; split_ifs <;> simp
        simp only [this]
        rw [Finset.sum_ite_eq, if_pos (hmemI u)]
        have : ‖F u‖ ^ 2 - ‖F v‖ ^ 2 = (‖F u‖ - ‖F v‖) * (‖F u‖ + ‖F v‖) := by ring
        rw [this, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F u‖ + ‖F v‖)]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
      · rw [if_neg huv]
        have : ∑ j ∈ I, |h j u - h j v| ≤ ∑ j ∈ I, (h j u + h j v) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_le]; constructor <;> linarith [hh0 j u, hh0 j v]
        rw [Finset.sum_add_distrib, hsum, hsum] at this
        have h2 : 0 ≤ ‖F u - F v‖ * (‖F u‖ + ‖F v‖) := by positivity
        linarith
    have h2 : ∑ j ∈ I, E j = ∑ u, ∑ v, w u v * ∑ j ∈ I, |h j u - h j v| := by
      simp only [hE, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [h2]
    calc _ ≤ ∑ u, ∑ v, (w u v * (‖F u - F v‖ * (‖F u‖ + ‖F v‖)) +
          (if σ u = σ v then 0 else w u v * (‖F u‖ ^ 2 + ‖F v‖ ^ 2))) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          refine (mul_le_mul_of_nonneg_left (h1 u v) (hw u v)).trans (le_of_eq ?_)
          split_ifs <;> ring
      _ ≤ 3 * s * Real.sqrt lam + 12 * s * X := by
          simp only [Finset.sum_add_distrib]
          exact add_le_add (energy_bound w hw hs F s lam hs0.le hl.le hmass hen) hsep
      _ ≤ P := by
          have : Real.sqrt lam ≤ X := by
            rw [hX]
            refine le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_
            rw [Real.one_le_sqrt]; exact_mod_cast hT0
          rw [hP]; nlinarith
  set Ig := I.filter (fun j => 1 / 4 ≤ μ j) with hIg
  have hN : (s:ℝ) ≤ Ig.card * (1 + ε) + 1 / 4 := by
    rw [← hμs, ← Finset.sum_filter_add_sum_filter_not I (fun j => 1 / 4 ≤ μ j)]
    refine add_le_add ?_ ?_
    · rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun j _ => hle j
    · have hc : (I.filter (fun j => ¬ 1 / 4 ≤ μ j)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        have := hpair a ha1 b hb1 hab
        change 1 + ε < μ a + μ b at this
        push Not at ha2 hb2
        linarith
      have hc' : ((I.filter (fun j => ¬ 1 / 4 ≤ μ j)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      refine (Finset.sum_le_card_nsmul _ _ (1/4) fun j hj => ?_).trans ?_
      · have := (Finset.mem_filter.1 hj).2; push Not at this; exact this.le
      · rw [nsmul_eq_mul]; linarith
  set ztt := ζ * ((n:ℝ) + 1) with hztt
  have hztp : 0 < ztt := by linarith
  set H := Ig.filter (fun j => E j ≤ 4 * P / ztt) with hH
  have hbad : ((Ig.filter (fun j => ¬ E j ≤ 4 * P / ztt)).card : ℝ) ≤ ztt / 4 := by
    have h1 : ((Ig.filter (fun j => ¬ E j ≤ 4 * P / ztt)).card : ℝ) * (4 * P / ztt) ≤ P := by
      refine le_trans ?_ hEP
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ E _ fun j hj => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hE0 j)
      · have := (Finset.mem_filter.1 hj).2; push Not at this; exact this.le
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h2 : 0 < 4 * P / ztt := by positivity
    have h3 : ztt / 4 * (4 * P / ztt) = P := by field_simp
    exact le_of_mul_le_mul_right (h1.trans h3.ge) h2
  have hHc : ((n:ℝ) + 1) + 3 / 8 * ζ * (n + 1) ≤ H.card := by
    have h1 : (Ig.card : ℝ) = H.card + (Ig.filter (fun j => ¬ E j ≤ 4 * P / ztt)).card := by
      rw [hH]; exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
    have h2 : (s:ℝ) = (n + 1) + ztt := by rw [← hst, hztt]; ring
    have h3 : (s:ℝ) - 1 / 4 - ztt / 8 ≤ Ig.card := by
      by_contra hcon
      push Not at hcon
      have : ε * Ig.card ≤ ε * s := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      linarith
    have h4 : 3 / 8 * ζ * ((n:ℝ) + 1) = 3 / 8 * ztt := by rw [hztt]; ring
    rw [h4]; linarith
  have hsw : ∀ j ∈ H, ∃ A : Finset V, A.Nonempty ∧ (∀ v ∈ A, 0 < h j v) ∧
      ct w A ≤ (16 * P / ztt) / 2 * vl w A := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have hj3 := (Finset.mem_filter.1 hj1).2
    refine sweep w hs (h j) (hh0 j) _ (by rw [hdh]; linarith) ?_
    rw [hdh]
    refine hj2.trans ?_
    calc 4 * P / ztt = 16 * P / ztt * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hj3 (by positivity)
  choose! A hA1 hA2 hA3 using hsw
  obtain ⟨τ, hτ, hτ2⟩ := assemble w hG σ H A hA1 (fun j hj v hv => by
      have := hA2 j hj v hv
      simp only [hh] at this
      by_contra hne
      rw [if_neg hne] at this
      exact lt_irrefl _ this) ((16 * P / ztt) / 2) ζ (by positivity) hζ n hA3 hHc
  refine ⟨τ, hτ, fun i => (hτ2 i).trans (le_of_eq ?_)⟩
  rw [hP, ← hst, hztt]
  field_simp
  ring

end ECh

open Finset
namespace ECh
open SpectralContrastive Matrix

lemma normAdj_symm {V : Type*} [Fintype V] (w : V → V → ℝ)
    (hs : ∀ u v, w u v = w v u) (x y : V) : normAdj w x y = normAdj w y x := by
  unfold normAdj; rw [hs x y, mul_comm (degree w x)]

lemma sort_ofFn_antitone {n : ℕ} (g : Fin n → ℝ) (hg : Antitone g) :
    (Multiset.map g univ.val).sort (· ≥ ·) = List.ofFn g := by
  simp_rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hg.sortedGE_ofFn

lemma sort_ofFn_monotone {n : ℕ} (g : Fin n → ℝ) (hg : Monotone g) :
    (Multiset.map g univ.val).sort (· ≤ ·) = List.ofFn g := by
  simp_rw [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]
  exact hg.sortedLE_ofFn

/-- roots of the characteristic polynomial, by eigenvalues of `normAdj` -/
lemma spec_basis {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hs : ∀ u v, w u v = w v u) :
    ∃ (γ : Fin (Fintype.card V) → ℝ) (b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V)),
      Antitone γ ∧ (∀ i x, ∑ y, normAdj w x y * b i y = γ i * b i x) ∧
      (∀ i : ℕ, ∀ h : i < Fintype.card V, adjEig w (i + 1) = γ ⟨i, h⟩) ∧
      (∀ i : ℕ, ∀ h : i < Fintype.card V, lapEig w (i + 1) = 1 - γ ⟨i, h⟩) := by
  classical
  have hN : (normAdj w).IsHermitian := by
    ext x y; simp [Matrix.conjTranspose_apply, normAdj_symm w hs y x]
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hev : ∀ i, hN.eigenvalues (e i) = hN.eigenvalues₀ i := by
    intro i; simp [Matrix.IsHermitian.eigenvalues, he]
  refine ⟨hN.eigenvalues₀, hN.eigenvectorBasis.reindex e.symm, hN.eigenvalues₀_antitone, ?_, ?_, ?_⟩
  · intro i x
    have := congrFun (hN.mulVec_eigenvectorBasis (e i)) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hev] at this
    simpa using this
  · intro i h
    have h1 := hN.roots_charpoly_eq_eigenvalues₀
    unfold adjEig
    rw [h1]
    have : (RCLike.ofReal ∘ hN.eigenvalues₀ : Fin (Fintype.card V) → ℝ) = hN.eigenvalues₀ := by
      ext i; simp
    rw [this, sort_ofFn_antitone _ hN.eigenvalues₀_antitone]
    simp [h]
  · intro i h
    have hsa : IsSelfAdjoint (normAdj w) := hN
    have hcf : normLap w = cfc (fun x : ℝ => 1 - x) (normAdj w) := by
      rw [cfc_sub (fun _ : ℝ => (1:ℝ)) (fun x => x) (normAdj w), cfc_const_one ℝ (normAdj w),
        cfc_id' ℝ (normAdj w)]
      rfl
    have h1 : (normLap w).charpoly.roots =
        Multiset.map (fun j => 1 - hN.eigenvalues₀ j) univ.val := by
      rw [hcf, hN.charpoly_cfc_eq, Polynomial.roots_prod]
      · have : (univ : Finset V).val = Multiset.map e univ.val := by
          rw [← Finset.map_univ_equiv e]; rfl
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        rw [this, Multiset.map_map]
        refine Multiset.map_congr rfl fun j _ => ?_
        simp only [Function.comp_apply, hev]
        rfl
      · exact Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _
    unfold lapEig
    rw [h1, sort_ofFn_monotone]
    · simp [h]
    · intro a b hab
      have := hN.eigenvalues₀_antitone hab
      simp only; linarith

/-- the Dirichlet form -/
lemma dirichlet {V : Type*} [Fintype V] (w : V → V → ℝ) (hG : IsWeightedGraph w) (a : V → ℝ) :
    ∑ x, ∑ y, w x y * (a x / Real.sqrt (degree w x) - a y / Real.sqrt (degree w y)) ^ 2 =
      2 * (∑ x, a x ^ 2 - ∑ x, ∑ y, normAdj w x y * a x * a y) := by
  obtain ⟨hw, hs, hd⟩ := hG
  have hsq : ∀ x, Real.sqrt (degree w x) ^ 2 = degree w x := fun x => Real.sq_sqrt (hd x).le
  have hsp : ∀ x, Real.sqrt (degree w x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hd x)).ne'
  have e1 : ∑ x, ∑ y, w x y * (a x / Real.sqrt (degree w x)) ^ 2 = ∑ x, a x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, div_pow, hsq]
    change degree w x * _ = _
    field_simp [(hd x).ne']
  have e2 : ∑ x, ∑ y, w x y * (a y / Real.sqrt (degree w y)) ^ 2 = ∑ x, a x ^ 2 := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hs]
  have e3 : ∀ x y, w x y * (a x / Real.sqrt (degree w x) - a y / Real.sqrt (degree w y)) ^ 2 =
      w x y * (a x / Real.sqrt (degree w x)) ^ 2 + w x y * (a y / Real.sqrt (degree w y)) ^ 2
      - 2 * (normAdj w x y * a x * a y) := by
    intro x y
    unfold normAdj
    rw [Real.sqrt_mul (hd x).le]
    field_simp [hsp x, hsp y]
    ring
  simp only [e3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2]; ring

lemma eu_inner {V : Type*} [Fintype V] (x y : EuclideanSpace ℝ V) :
    inner ℝ x y = ∑ v, x v * y v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]

lemma basis_orth {V : Type*} [Fintype V] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V)) (i j : Fin n) :
    ∑ x, b i x * b j x = if i = j then 1 else 0 := by
  rw [← eu_inner, b.inner_eq_ite]

/-- the spectral embedding -/
lemma embedding {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (hG : IsWeightedGraph w)
    (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ Fintype.card V) (lam : ℝ) (hlam : lapEig w s ≤ lam) :
    ∃ F : V → EuclideanSpace ℝ (Fin s),
      (∀ z : EuclideanSpace ℝ (Fin s), ∑ v, degree w v * (inner ℝ (F v) z) ^ 2 ≤ ‖z‖ ^ 2) ∧
      ∑ v, degree w v * ‖F v‖ ^ 2 = s ∧
      ∑ u, ∑ v, w u v * ‖F u - F v‖ ^ 2 ≤ 2 * s * lam := by
  have hG' := hG
  obtain ⟨hw, hs, hd⟩ := hG'
  obtain ⟨γ, b, hγ, hb, -, hl⟩ := spec_basis w hs
  have hsq : ∀ x, Real.sqrt (degree w x) ^ 2 = degree w x := fun x => Real.sq_sqrt (hd x).le
  set c : Fin s → Fin (Fintype.card V) := Fin.castLE hsn with hc
  have hcinj : Function.Injective c := Fin.castLE_injective hsn
  refine ⟨fun x => WithLp.toLp 2 fun i => b (c i) x / Real.sqrt (degree w x), ?_, ?_, ?_⟩
  · intro z
    apply le_of_eq
    have h1 : ∀ x, degree w x * (inner ℝ (WithLp.toLp 2 fun i => b (c i) x / Real.sqrt (degree w x) :
        EuclideanSpace ℝ (Fin s)) z) ^ 2 = (∑ i, b (c i) x * z i) ^ 2 := by
      intro x
      rw [eu_inner]
      have : ∑ i, (WithLp.toLp 2 fun i => b (c i) x / Real.sqrt (degree w x) :
          EuclideanSpace ℝ (Fin s)) i * z i = (∑ i, b (c i) x * z i) / Real.sqrt (degree w x) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only []; ring
      rw [this, div_pow, hsq]
      field_simp [(hd x).ne']
    simp only [h1]
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ x, (∑ i, b (c i) x * z i) ^ 2
        = ∑ x, ∑ i, ∑ j, z i * z j * (b (c i) x * b (c j) x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, z i * z j * ∑ x, b (c i) x * b (c j) x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = ∑ i, ‖z i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [basis_orth, hcinj.eq_iff]
          simp [sq]
  · have h1 : ∀ x, degree w x * ‖(WithLp.toLp 2 fun i => b (c i) x / Real.sqrt (degree w x) :
        EuclideanSpace ℝ (Fin s))‖ ^ 2 = ∑ i, b (c i) x * b (c i) x := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      rw [div_pow, hsq]
      field_simp [(hd x).ne']
    simp only [h1]
    rw [Finset.sum_comm]
    simp [basis_orth]
  · have h1 : ∀ x y, w x y * ‖(WithLp.toLp 2 fun i => b (c i) x / Real.sqrt (degree w x) :
        EuclideanSpace ℝ (Fin s)) - WithLp.toLp 2 fun i => b (c i) y / Real.sqrt (degree w y)‖ ^ 2 =
        ∑ i, w x y * (b (c i) x / Real.sqrt (degree w x) - b (c i) y / Real.sqrt (degree w y)) ^ 2 := by
      intro x y
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Real.norm_eq_abs, sq_abs]
    simp only [h1]
    have h2 : ∑ x, ∑ y, ∑ i, w x y *
        (b (c i) x / Real.sqrt (degree w x) - b (c i) y / Real.sqrt (degree w y)) ^ 2 =
        ∑ i, 2 * (1 - γ (c i)) := by
      calc _ = ∑ i, ∑ x, ∑ y, w x y *
          (b (c i) x / Real.sqrt (degree w x) - b (c i) y / Real.sqrt (degree w y)) ^ 2 := by
            exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [dirichlet w hG (fun x => b (c i) x)]
            have e1 : ∑ x, b (c i) x ^ 2 = 1 := by
              have := basis_orth b (c i) (c i); simpa [sq] using this
            have e2 : ∑ x, ∑ y, normAdj w x y * b (c i) x * b (c i) y = γ (c i) := by
              calc _ = ∑ x, b (c i) x * (γ (c i) * b (c i) x) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [← hb, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun y _ => by ring
                _ = γ (c i) * ∑ x, b (c i) x ^ 2 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
                _ = _ := by rw [e1, mul_one]
            rw [e1, e2]
    rw [h2]
    have h3 : ∀ i : Fin s, 2 * (1 - γ (c i)) ≤ 2 * lam := by
      intro i
      have h4 := hl (s - 1) (by omega)
      rw [Nat.sub_add_cancel hs1] at h4
      have h5 : γ ⟨s - 1, by omega⟩ ≤ γ (c i) := by
        apply hγ
        rw [Fin.le_def]; simp only [hc, Fin.val_castLE]
        have := i.2; omega
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h3 i).trans (le_of_eq ?_)
    simp; ring
end ECh

open Finset
namespace ECh
open SpectralContrastive

lemma T_choice (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (n s : ℕ) (hn : 1 ≤ n)
    (hst : (1 + ζ) * ((n:ℝ) + 1) = s) :
    ∃ T : ℕ, 1 ≤ T ∧
      2 * (s:ℝ) ^ 2 * Real.exp (-(T * (ζ / (8 * (1 + ζ)))) / 40) ≤ ζ / (8 * (1 + ζ)) / 2 ∧
      Real.sqrt T ≤ 60 * (1 + 1 / ζ) * Real.sqrt (Real.log ((n:ℝ) + 1)) := by
  set t : ℝ := (n:ℝ) + 1 with ht
  have ht2 : 2 ≤ t := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                         linarith
  set ε := ζ / (8 * (1 + ζ)) with hε
  have hε0 : 0 < ε := by positivity
  have hzt : 1 ≤ ζ * t := by
    have h1 : ((n + 1 : ℕ) : ℝ) < s := by
      rw [← hst]; push_cast; nlinarith
    have h2 : n + 1 + 1 ≤ s := by exact_mod_cast h1
    have h3 : ((n + 1 + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast h2
    push_cast at h3; nlinarith
  have hinv : 1 / ε = 8 * (1 + 1 / ζ) := by rw [hε]; field_simp; ring
  have hz1 : 1 / ζ ≤ t := by rw [div_le_iff₀ hζ]; linarith
  have hz2 : 1 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hlog : 1 / 2 ≤ Real.log t := by
    have := Real.log_two_gt_d9
    have h2 := Real.log_le_log (by norm_num) ht2
    linarith
  set Q : ℝ := 440 * Real.log t * (1 / ε) with hQ
  have hQ1 : 1 ≤ Q := by
    rw [hQ, hinv]; nlinarith
  refine ⟨⌈Q⌉₊, ?_, ?_, ?_⟩
  · exact Nat.one_le_ceil_iff.2 (by linarith)
  · have h1 : Q ≤ (⌈Q⌉₊ : ℝ) := Nat.le_ceil Q
    have h2 : -((⌈Q⌉₊ : ℝ) * ε) / 40 ≤ -(11 * Real.log t) := by
      have h3 : Q * ε = 440 * Real.log t := by rw [hQ]; field_simp
      have h4 := mul_le_mul_of_nonneg_right h1 hε0.le
      linarith
    have h5 : Real.exp (-(11 * Real.log t)) = 1 / t ^ 11 := by
      rw [Real.exp_neg, one_div]
      congr 1
      rw [show (11:ℝ) * Real.log t = ((11:ℕ):ℝ) * Real.log t by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    have h6 : (s:ℝ) ≤ 2 * t := by rw [← hst]; nlinarith
    have h7 : 4 * (s:ℝ) ^ 2 * (1 / ε) ≤ t ^ 11 := by
      have h8 : (s:ℝ) ^ 2 ≤ 4 * t ^ 2 := by
        have : (0:ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith
      have h9 : 1 / ε ≤ 12 * t := by rw [hinv]; linarith
      have h10 : (256:ℝ) ≤ t ^ 8 := by
        calc (256:ℝ) = 2 ^ 8 := by norm_num
          _ ≤ t ^ 8 := by gcongr
      calc 4 * (s:ℝ) ^ 2 * (1 / ε) ≤ 4 * (4 * t ^ 2) * (12 * t) := by gcongr
        _ = 192 * t ^ 3 := by ring
        _ ≤ t ^ 8 * t ^ 3 := by gcongr; linarith
        _ = t ^ 11 := by ring
    calc 2 * (s:ℝ) ^ 2 * Real.exp (-((⌈Q⌉₊ : ℝ) * ε) / 40) ≤ 2 * (s:ℝ) ^ 2 * (1 / t ^ 11) := by
          rw [← h5]; gcongr
      _ ≤ ε / 2 := by
          have h11 : 0 < t ^ 11 := by positivity
          rw [mul_one_div, div_le_iff₀ h11]
          have h12 := mul_le_mul_of_nonneg_left h7 hε0.le
          have h13 : ε * (4 * (s:ℝ) ^ 2 * (1 / ε)) = 4 * (s:ℝ) ^ 2 := by field_simp
          rw [h13] at h12; linarith
  · have h1 : (⌈Q⌉₊ : ℝ) ≤ Q + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hlog0 : 0 ≤ Real.log t := by linarith
    have hz0 : 0 ≤ 60 * (1 + 1 / ζ) := by linarith
    rw [← Real.sqrt_sq hz0, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    calc (⌈Q⌉₊ : ℝ) ≤ Q + 1 := h1
      _ ≤ 3536 * (1 + 1 / ζ) * Real.log t := by
          rw [hQ, hinv]; nlinarith
      _ ≤ (60 * (1 + 1 / ζ)) ^ 2 * Real.log t := by
          gcongr
          nlinarith

lemma sqrt_max (a : ℝ) : Real.sqrt (max a 0) = Real.sqrt a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
  · rw [max_eq_left h]

lemma cheeger_le_one {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hG : IsWeightedGraph w) (n s : ℕ) (hn : 1 ≤ n) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hst : (1 + ζ) * ((n:ℝ) + 1) = s) (hsV : s ≤ Fintype.card V) :
    ∃ τ : V → Fin (n + 1), Function.Surjective τ ∧ ∀ i : Fin (n + 1),
        conductance w (Finset.univ.filter fun x => τ x = i) ≤
          21600 * (1 + 1 / ζ) ^ 3 * Real.sqrt (lapEig w s * Real.log ((n:ℝ) + 1)) := by
  classical
  have hs1 : 1 ≤ s := by
    have : (0:ℝ) < s := by rw [← hst]; positivity
    exact_mod_cast this
  have hlog : 0 < Real.log ((n:ℝ) + 1) := Real.log_pos (by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  obtain ⟨T, hT1, hT2, hT3⟩ := T_choice ζ hζ hζ1 n s hn hst
  set K := 21600 * (1 + 1 / ζ) ^ 3 * Real.sqrt (Real.log ((n:ℝ) + 1)) with hK
  have hKpos : 0 < K := by have := Real.sqrt_pos.2 hlog; positivity
  set l0 := max (lapEig w s) 0 with hl0
  have hl00 : 0 ≤ l0 := le_max_right _ _
  have hall : ∀ lam, l0 < lam → ∃ τ : V → Fin (n + 1), Function.Surjective τ ∧ ∀ i : Fin (n + 1),
        conductance w (Finset.univ.filter fun x => τ x = i) ≤ K * Real.sqrt lam := by
    intro lam hlam
    obtain ⟨F, h1, h2, h3⟩ := embedding w hG s hs1 hsV lam ((le_max_left _ _).trans hlam.le)
    obtain ⟨τ, hτ, hτ2⟩ := core w hG n s ζ hζ hst F lam T (lt_of_le_of_lt hl00 hlam) hT1 hT2 h1 h2 h3
    refine ⟨τ, hτ, fun i => (hτ2 i).trans ?_⟩
    calc 360 * (1 + 1 / ζ) ^ 2 * (Real.sqrt T * Real.sqrt lam)
        ≤ 360 * (1 + 1 / ζ) ^ 2 * ((60 * (1 + 1 / ζ) * Real.sqrt (Real.log ((n:ℝ) + 1))) *
          Real.sqrt lam) := by gcongr
      _ = K * Real.sqrt lam := by rw [hK]; ring
  have hgoal : 21600 * (1 + 1 / ζ) ^ 3 * Real.sqrt (lapEig w s * Real.log ((n:ℝ) + 1)) =
      K * Real.sqrt l0 := by
    rw [hl0, sqrt_max, Real.sqrt_mul' _ hlog.le, hK]; ring
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  choose! g hg using hcon
  set S : Finset (V → Fin (n + 1)) := univ.filter Function.Surjective with hS
  have hSne : S.Nonempty := by
    obtain ⟨τ, hτ, -⟩ := hall (l0 + 1) (by linarith)
    exact ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩⟩
  obtain ⟨τ0, hτ0, hmin⟩ := Finset.exists_min_image S
    (fun τ => conductance w (Finset.univ.filter fun x => τ x = g τ) - K * Real.sqrt l0) hSne
  set δ := conductance w (Finset.univ.filter fun x => τ0 x = g τ0) - K * Real.sqrt l0 with hδ
  have hδ0 : 0 < δ := by
    have := hg τ0 (Finset.mem_filter.1 hτ0).2
    rw [hδ]; linarith
  set x := δ / (2 * K) with hx
  have hx0 : 0 < x := by positivity
  obtain ⟨τ, hτ, hτ2⟩ := hall (l0 + x ^ 2) (by have := pow_pos hx0 2; linarith)
  have h1 := hmin τ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩)
  have h2 := hτ2 (g τ)
  have h3 : Real.sqrt (l0 + x ^ 2) ≤ Real.sqrt l0 + x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt hl00
    have := Real.sqrt_nonneg l0
    nlinarith
  have h4 : K * x = δ / 2 := by rw [hx]; field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hKpos.le
  have h6 : δ ≤ conductance w (Finset.univ.filter fun x => τ x = g τ) - K * Real.sqrt l0 := h1
  nlinarith

end ECh

open SpectralContrastive ECh in
theorem cheeger_aux :
    ∃ (C : ℝ) (K : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → V → ℝ),
      IsWeightedGraph w → ∀ (t s : ℕ) (ζ : ℝ), 0 < ζ → 1 ≤ t → (1 + ζ) * (t : ℝ) = s →
      s ≤ Fintype.card V →
      ∃ σ : V → Fin t, Function.Surjective σ ∧ ∀ i : Fin t,
        conductance w (Finset.univ.filter fun x => σ x = i) ≤
          C * (1 + 1 / ζ) ^ K * Real.sqrt (lapEig w s * Real.log t) := by
  classical
  refine ⟨172800, 3, ?_⟩
  intro V _ _ w hG t s ζ hζ ht hst hsV
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  push_cast at hst ⊢
  have hz : 0 < 1 / ζ := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs1 : 0 < s := by
      have : (0:ℝ) < s := by rw [← hst]; positivity
      exact_mod_cast this
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine ⟨fun _ => 0, fun i => ⟨Classical.arbitrary V, by omega⟩, fun i => ?_⟩
    have : (Finset.univ.filter fun _ : V => (0 : Fin (0 + 1)) = i) = Finset.univ := by
      refine Finset.filter_true_of_mem fun x _ => Fin.ext ?_
      have h1 := i.2
      have h2 : (i : ℕ) = 0 := by omega
      rw [h2]; rfl
    rw [this]
    simp [conductance]
  · by_cases h1 : ζ ≤ 1
    · obtain ⟨τ, hτ, hτ2⟩ := cheeger_le_one w hG n s hn ζ hζ h1 hst hsV
      refine ⟨τ, hτ, fun i => (hτ2 i).trans ?_⟩
      gcongr
      norm_num
    · push Not at h1
      have h2 : 2 * (n + 1) ≤ s := by
        have : ((2 * (n + 1) : ℕ) : ℝ) ≤ s := by rw [← hst]; push_cast; nlinarith
        exact_mod_cast this
      obtain ⟨τ, hτ, hτ2⟩ := cheeger_le_one w hG n (2 * (n + 1)) hn 1 one_pos le_rfl
        (by push_cast; ring) (h2.trans hsV)
      refine ⟨τ, hτ, fun i => (hτ2 i).trans ?_⟩
      have hmono : lapEig w (2 * (n + 1)) ≤ lapEig w s := by
        obtain ⟨γ, b, hγ, -, -, hl⟩ := spec_basis w hG.2.1
        have e1 := hl (2 * (n + 1) - 1) (by omega)
        have e2 := hl (s - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e1 e2
        rw [e1, e2]
        have : γ ⟨s - 1, by omega⟩ ≤ γ ⟨2 * (n + 1) - 1, by omega⟩ := by
          apply hγ; rw [Fin.le_def]; simp only []; omega
        linarith
      have hlog : 0 ≤ Real.log ((n:ℝ) + 1) := Real.log_nonneg (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      have h3 : (1:ℝ) ≤ (1 + 1 / ζ) ^ 3 := one_le_pow₀ (by linarith)
      have h4 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmono hlog)
      have h5 := Real.sqrt_nonneg (lapEig w (2 * (n + 1)) * Real.log ((n:ℝ) + 1))
      calc 21600 * (1 + 1 / (1:ℝ)) ^ 3 * Real.sqrt (lapEig w (2 * (n + 1)) * Real.log ((n:ℝ) + 1))
          = 172800 * 1 * Real.sqrt (lapEig w (2 * (n + 1)) * Real.log ((n:ℝ) + 1)) := by norm_num
        _ ≤ 172800 * (1 + 1 / ζ) ^ 3 * Real.sqrt (lapEig w s * Real.log ((n:ℝ) + 1)) := by
          gcongr

open Finset
namespace SCL
open SpectralContrastive

section abs
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) (N : E →ₗ[ℝ] E)
  (γ : ι → ℝ) (g : κ → ℝ) (NZ : Finset κ) (Top : Finset ι)

/-- mass of `b i` outside the span of the `c j`, `j ∈ NZ` -/
noncomputable def qq (i : ι) : ℝ := ∑ j ∈ NZᶜ, (inner ℝ (b i) (c j)) ^ 2

lemma qq_nonneg (i : ι) : 0 ≤ qq b c NZ i := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qq_le_one (i : ι) : qq b c NZ i ≤ 1 := by
  have h := c.sum_sq_inner_left (b i)
  rw [b.norm_eq_one, one_pow] at h
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

lemma coef (hN : ∀ x y, inner ℝ (N x) y = inner ℝ x (N y)) (hb : ∀ i, N (b i) = γ i • b i)
    (i : ι) (x : E) : inner ℝ (b i) (N x) = γ i * inner ℝ (b i) x := by
  rw [← hN, hb, real_inner_smul_left]

lemma star (hN : ∀ x y, inner ℝ (N x) y = inner ℝ x (N y)) (hb : ∀ i, N (b i) = γ i • b i)
    (hγ0 : ∀ i, 0 ≤ γ i) (hg : ∀ j ∉ NZ, g j = 0) (θ ε : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ i ∉ Top, γ i ≤ θ) (hcard : Fintype.card ι = Fintype.card κ)
    (hc : NZ.card ≤ Top.card ∨ θ = 0)
    (hε : ∑ j, ‖N (c j) - g j • c j‖ ^ 2 ≤ ∑ i ∈ Topᶜ, γ i ^ 2 + ε) :
    ∑ i ∈ Top, (γ i ^ 2 - θ ^ 2) * qq b c NZ i + ∑ j ∈ NZ, ‖N (c j) - g j • c j‖ ^ 2 ≤ ε := by
  have h1 : ∑ j ∈ NZᶜ, ‖N (c j) - g j • c j‖ ^ 2 = ∑ i, γ i ^ 2 * qq b c NZ i := by
    calc _ = ∑ j ∈ NZᶜ, ∑ i, γ i ^ 2 * (inner ℝ (b i) (c j)) ^ 2 := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hg j (Finset.mem_compl.1 hj), zero_smul, sub_zero, ← b.sum_sq_inner_right]
          exact Finset.sum_congr rfl fun i _ => by rw [coef b N γ hN hb]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [qq, Finset.mul_sum]
  have h2 : ∑ i, qq b c NZ i = (Fintype.card κ : ℝ) - NZ.card := by
    unfold qq
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (inner ℝ (b i) (c j)) ^ 2 = 1 := by
      intro j; rw [b.sum_sq_inner_right, c.norm_eq_one, one_pow]
    simp only [this]
    rw [Finset.sum_const, Finset.card_compl, nsmul_eq_mul, mul_one, Nat.cast_sub (Finset.card_le_univ _)]
  rw [← Finset.sum_add_sum_compl NZ, h1, ← Finset.sum_add_sum_compl Top] at hε
  rw [← Finset.sum_add_sum_compl Top] at h2
  have h3 : ∑ i ∈ Topᶜ, γ i ^ 2 - ∑ i ∈ Topᶜ, γ i ^ 2 * qq b c NZ i ≤
      θ ^ 2 * ∑ i ∈ Topᶜ, (1 - qq b c NZ i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have := hθ i (Finset.mem_compl.1 hi)
    have h4 : γ i ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (hγ0 i) this 2
    have h5 := qq_le_one b c NZ i
    nlinarith
  have h6 : θ ^ 2 * ∑ i ∈ Topᶜ, (1 - qq b c NZ i) ≤ θ ^ 2 * ∑ i ∈ Top, qq b c NZ i := by
    rcases hc with hc | hc
    · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Finset.card_le_univ _), hcard]
      have : (NZ.card : ℝ) ≤ Top.card := by exact_mod_cast hc
      linarith
    · simp [hc]
  have h7 : ∑ i ∈ Top, (γ i ^ 2 - θ ^ 2) * qq b c NZ i =
      ∑ i ∈ Top, γ i ^ 2 * qq b c NZ i - θ ^ 2 * ∑ i ∈ Top, qq b c NZ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma residual (hN : ∀ x y, inner ℝ (N x) y = inner ℝ x (N y)) (hb : ∀ i, N (b i) = γ i • b i)
    (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i ≤ 1) (hg : ∀ j ∉ NZ, g j = 0) (θ ε δ L : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ i ∉ Top, γ i ≤ θ) (hθ' : ∀ i ∈ Top, θ ≤ γ i)
    (hcard : Fintype.card ι = Fintype.card κ)
    (hc : NZ.card ≤ Top.card ∨ θ = 0)
    (hε : ∑ j, ‖N (c j) - g j • c j‖ ^ 2 ≤ ∑ i ∈ Topᶜ, γ i ^ 2 + ε)
    (Q : Finset ι) (hQ : Q ⊆ Top) (hδ : 0 < δ) (hQδ : ∀ i ∈ Q, δ ≤ γ i ^ 2 - θ ^ 2)
    (hL : 0 < L) (hQL : ∀ i ∉ Q, L ≤ 1 - γ i) (u : E) :
    ∑ j, (1 - g j) ^ 2 * (inner ℝ (c j) u) ^ 2 ≤
      2 * ((inner ℝ u u - inner ℝ u (N u)) / L) + 2 * (inner ℝ u u - inner ℝ u (N u)) +
        2 * ‖u‖ ^ 2 * (ε / δ + ε) := by
  have hstar := star b c N γ g NZ Top hN hb hγ0 hg θ ε hθ0 hθ hcard hc hε
  have hT0 : ∀ i ∈ Top, 0 ≤ (γ i ^ 2 - θ ^ 2) * qq b c NZ i := fun i hi =>
    mul_nonneg (by have := pow_le_pow_left₀ hθ0 (hθ' i hi) 2; linarith) (qq_nonneg _ _ _ _)
  have hNZ0 : 0 ≤ ∑ j ∈ NZ, ‖N (c j) - g j • c j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTop0 := Finset.sum_nonneg hT0
  have he : ∑ j ∈ NZ, ‖N (c j) - g j • c j‖ ^ 2 ≤ ε := by linarith
  have hq : ∑ i ∈ Q, qq b c NZ i ≤ ε / δ := by
    rw [le_div_iff₀ hδ, Finset.sum_mul]
    calc _ ≤ ∑ i ∈ Q, (γ i ^ 2 - θ ^ 2) * qq b c NZ i := Finset.sum_le_sum fun i hi => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hQδ i hi) (qq_nonneg _ _ _ _)
      _ ≤ ∑ i ∈ Top, (γ i ^ 2 - θ ^ 2) * qq b c NZ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ fun i hi _ => hT0 i hi
      _ ≤ ε := by linarith
  set φ := inner ℝ u u - inner ℝ u (N u) with hφ
  have hφs : φ = ∑ i, (1 - γ i) * (inner ℝ (b i) u) ^ 2 := by
    rw [hφ, ← b.sum_inner_mul_inner u u, ← b.sum_inner_mul_inner u (N u), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coef b N γ hN hb, real_inner_comm (b i) u]; ring
  have hφ1 : ‖u - N u‖ ^ 2 ≤ φ := by
    rw [hφs, ← b.sum_sq_inner_right]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [inner_sub_right, coef b N γ hN hb]
    have h1 := hγ0 i
    have h2 := hγ1 i
    have h3 : (1 - γ i) ^ 2 ≤ 1 - γ i := by nlinarith
    calc _ = (1 - γ i) ^ 2 * (inner ℝ (b i) u) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hrest : ∑ i ∈ Qᶜ, (inner ℝ (b i) u) ^ 2 ≤ φ / L := by
    rw [le_div_iff₀ hL, Finset.sum_mul, hφs]
    calc _ ≤ ∑ i ∈ Qᶜ, (1 - γ i) * (inner ℝ (b i) u) ^ 2 := Finset.sum_le_sum fun i hi => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hQL i (Finset.mem_compl.1 hi)) (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (by linarith [hγ1 i]) (sq_nonneg _)
  have hin : ∑ j ∈ NZ, (1 - g j) ^ 2 * (inner ℝ (c j) u) ^ 2 ≤ 2 * φ + 2 * ‖u‖ ^ 2 * ε := by
    calc _ ≤ ∑ j ∈ NZ, (2 * (inner ℝ (c j) (u - N u)) ^ 2 +
          2 * ‖u‖ ^ 2 * ‖N (c j) - g j • c j‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : (1 - g j) * inner ℝ (c j) u = inner ℝ (c j) (u - N u) +
              inner ℝ (N (c j) - g j • c j) u := by
            rw [inner_sub_right, inner_sub_left, hN, real_inner_smul_left]; ring
          have h2 : (inner ℝ (N (c j) - g j • c j) u) ^ 2 ≤ ‖N (c j) - g j • c j‖ ^ 2 * ‖u‖ ^ 2 := by
            rw [← mul_pow]
            exact sq_le_sq.2 (by
              rw [abs_of_nonneg (mul_nonneg (norm_nonneg (N (c j) - g j • c j)) (norm_nonneg u))]
              exact abs_real_inner_le_norm _ _)
          rw [← mul_pow, h1]
          nlinarith [sq_nonneg (inner ℝ (c j) (u - N u) - inner ℝ (N (c j) - g j • c j) u)]
      _ ≤ 2 * φ + 2 * ‖u‖ ^ 2 * ε := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left (le_trans ?_ hφ1) (by norm_num))
            (mul_le_mul_of_nonneg_left he (by positivity))
          rw [← c.sum_sq_inner_right]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hout : ∑ j ∈ NZᶜ, (1 - g j) ^ 2 * (inner ℝ (c j) u) ^ 2 ≤
      2 * (φ / L) + 2 * ‖u‖ ^ 2 * (ε / δ) := by
    set u1 := ∑ i ∈ Q, inner ℝ (b i) u • b i with hu1
    set u2 := ∑ i ∈ Qᶜ, inner ℝ (b i) u • b i with hu2
    have hu : u = u1 + u2 := by
      rw [hu1, hu2, Finset.sum_add_sum_compl]; exact (b.sum_repr' u).symm
    have h2 : ‖u2‖ ^ 2 = ∑ i ∈ Qᶜ, (inner ℝ (b i) u) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hu2, b.orthonormal.inner_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [sq]
    have h1 : ∀ j, (inner ℝ (c j) u1) ^ 2 ≤ ‖u‖ ^ 2 * ∑ i ∈ Q, (inner ℝ (b i) (c j)) ^ 2 := by
      intro j
      rw [hu1, inner_sum]
      simp only [real_inner_smul_right]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      simp only [real_inner_comm (b _) (c j)]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← b.sum_sq_inner_right]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    calc _ ≤ ∑ j ∈ NZᶜ, (2 * (inner ℝ (c j) u2) ^ 2 +
          2 * (‖u‖ ^ 2 * ∑ i ∈ Q, (inner ℝ (b i) (c j)) ^ 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [hg j (Finset.mem_compl.1 hj)]
          have h3 := h1 j
          have h4 : inner ℝ (c j) u = inner ℝ (c j) u1 + inner ℝ (c j) u2 := by
            conv_lhs => rw [hu]
            rw [inner_add_right]
          rw [h4]
          nlinarith [sq_nonneg (inner ℝ (c j) u1 - inner ℝ (c j) u2)]
      _ = 2 * ∑ j ∈ NZᶜ, (inner ℝ (c j) u2) ^ 2 + 2 * (‖u‖ ^ 2 * ∑ i ∈ Q, qq b c NZ i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          unfold qq; rw [Finset.sum_comm]
      _ ≤ 2 * (φ / L) + 2 * (‖u‖ ^ 2 * (ε / δ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (le_trans ?_ hrest) (by norm_num))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) (by norm_num))
          rw [← h2, ← c.sum_sq_inner_right]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = _ := by ring
  rw [← Finset.sum_add_sum_compl NZ]
  linarith

end abs
end SCL

open Finset
namespace SCL
open SpectralContrastive ECh

section abs2
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) (N : E →ₗ[ℝ] E)
  (γ : ι → ℝ) (g : κ → ℝ) (NZ : Finset κ) (Top : Finset ι)

lemma g_le (hN : ∀ x y, inner ℝ (N x) y = inner ℝ x (N y)) (hb : ∀ i, N (b i) = γ i • b i)
    (hγ0 : ∀ i, 0 ≤ γ i) (hγ1 : ∀ i, γ i ≤ 1) (hg : ∀ j ∉ NZ, g j = 0) (θ ε : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ i ∉ Top, γ i ≤ θ) (hθ' : ∀ i ∈ Top, θ ≤ γ i)
    (hcard : Fintype.card ι = Fintype.card κ)
    (hc : NZ.card ≤ Top.card ∨ θ = 0)
    (hε : ∑ j, ‖N (c j) - g j • c j‖ ^ 2 ≤ ∑ i ∈ Topᶜ, γ i ^ 2 + ε) (j : κ) :
    g j ≤ 1 + Real.sqrt ε := by
  by_cases hj : j ∈ NZ
  · have hstar := star b c N γ g NZ Top hN hb hγ0 hg θ ε hθ0 hθ hcard hc hε
    have hT0 : 0 ≤ ∑ i ∈ Top, (γ i ^ 2 - θ ^ 2) * qq b c NZ i := Finset.sum_nonneg fun i hi =>
      mul_nonneg (by have := pow_le_pow_left₀ hθ0 (hθ' i hi) 2; linarith) (qq_nonneg _ _ _ _)
    have h1 : ‖N (c j) - g j • c j‖ ^ 2 ≤ ε := by
      have : ‖N (c j) - g j • c j‖ ^ 2 ≤ ∑ j ∈ NZ, ‖N (c j) - g j • c j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖N (c j) - g j • c j‖ ^ 2) (fun _ _ => sq_nonneg _) hj
      linarith
    have h2 : ‖N (c j) - g j • c j‖ ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le h1
    have h3 : inner ℝ (c j) (N (c j)) ≤ 1 := by
      rw [← b.sum_inner_mul_inner (c j) (N (c j))]
      have h5 : ∑ i, inner ℝ (c j) (b i) ^ 2 = 1 := by
        rw [b.sum_sq_inner_left, c.norm_eq_one, one_pow]
      rw [← h5]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [coef b N γ hN hb, real_inner_comm (c j) (b i)]
      nlinarith [sq_nonneg (inner ℝ (c j) (b i)), hγ1 i]
    have h4 := abs_real_inner_le_norm (c j) (N (c j) - g j • c j)
    rw [c.norm_eq_one, one_mul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      c.norm_eq_one] at h4
    have := (abs_le.1 h4).1
    linarith
  · rw [hg j hj]; positivity
end abs2

/-- the linear map of a matrix on Euclidean space -/
noncomputable def LN {X : Type*} [Fintype X] (M : X → X → ℝ) :
    EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X where
  toFun x := WithLp.toLp 2 (fun v => ∑ y, M v y * x y)
  map_add' x y := by ext v; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    ext v; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma LN_apply {X : Type*} [Fintype X] (M : X → X → ℝ) (x : EuclideanSpace ℝ X) (v : X) :
    LN M x v = ∑ y, M v y * x y := rfl

lemma LN_symm {X : Type*} [Fintype X] (M : X → X → ℝ) (hM : ∀ x y, M x y = M y x)
    (x y : EuclideanSpace ℝ X) : inner ℝ (LN M x) y = inner ℝ x (LN M y) := by
  rw [eu_inner, eu_inner]
  simp only [LN_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hM]; ring

lemma frob {X κ : Type*} [Fintype X] [Fintype κ] (M : X → X → ℝ)
    (c : OrthonormalBasis κ ℝ (EuclideanSpace ℝ X)) :
    ∑ j, ‖LN M (c j)‖ ^ 2 = ∑ x, ∑ y, M x y ^ 2 := by
  have h1 : ∀ j, ‖LN M (c j)‖ ^ 2 =
      ∑ x, (inner ℝ (WithLp.toLp 2 (M x) : EuclideanSpace ℝ X) (c j)) ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eu_inner, Real.norm_eq_abs, sq_abs, LN_apply]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [c.sum_sq_inner_left, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun y _ => by rw [Real.norm_eq_abs, sq_abs]

section model
variable {Xbar X : Type*} [Fintype Xbar] [Fintype X] [DecidableEq X]

lemma deg_eq (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) (x : X) :
    degree (augWeight P A) x = ∑ xb, P xb * A xb x := by
  obtain ⟨-, -, -, hA1, -⟩ := hM
  unfold degree augWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun xb _ => by rw [← Finset.mul_sum, hA1, mul_one]

lemma aug_graph (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) :
    IsWeightedGraph (augWeight P A) := by
  have hM' := hM
  obtain ⟨hP, hP1, hA, hA1, hsupp⟩ := hM'
  refine ⟨fun x y => Finset.sum_nonneg fun xb _ => mul_nonneg (mul_nonneg (hP _) (hA _ _)) (hA _ _),
    fun x y => Finset.sum_congr rfl fun xb _ => by ring, fun x => ?_⟩
  rw [deg_eq P A hM]
  obtain ⟨xb, h1, h2⟩ := hsupp x
  exact Finset.sum_pos' (fun xb _ => mul_nonneg (hP _) (hA _ _)) ⟨xb, Finset.mem_univ _, mul_pos h1 h2⟩

lemma deg_sum (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) :
    ∑ x, degree (augWeight P A) x = 1 := by
  have hM' := hM
  obtain ⟨hP, hP1, hA, hA1, hsupp⟩ := hM'
  simp only [deg_eq P A hM]
  rw [Finset.sum_comm, ← hP1]
  exact Finset.sum_congr rfl fun xb _ => by rw [← Finset.mul_sum, hA1, mul_one]

lemma aug_psd (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) (a : X → ℝ) :
    0 ≤ ∑ x, ∑ y, normAdj (augWeight P A) x y * a x * a y := by
  have hd := (aug_graph P A hM).2.2
  have : ∑ x, ∑ y, normAdj (augWeight P A) x y * a x * a y =
      ∑ xb, P xb * (∑ x, A xb x * (a x / Real.sqrt (degree (augWeight P A) x))) ^ 2 := by
    calc _ = ∑ x, ∑ y, ∑ xb, P xb * ((A xb x * (a x / Real.sqrt (degree (augWeight P A) x))) *
          (A xb y * (a y / Real.sqrt (degree (augWeight P A) y)))) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          unfold normAdj
          rw [Real.sqrt_mul (hd x).le]
          conv_lhs => rw [show augWeight P A x y = ∑ xb, P xb * A xb x * A xb y from rfl]
          rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun xb _ => ?_
          have h1 := (Real.sqrt_pos.2 (hd x)).ne'
          have h2 := (Real.sqrt_pos.2 (hd y)).ne'
          field_simp
      _ = ∑ x, ∑ xb, ∑ y, P xb * ((A xb x * (a x / Real.sqrt (degree (augWeight P A) x))) *
          (A xb y * (a y / Real.sqrt (degree (augWeight P A) y)))) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun xb _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [this]
  exact Finset.sum_nonneg fun xb _ => mul_nonneg (hM.1 _) (sq_nonneg _)

lemma eig_quad (w : X → X → ℝ) {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ X))
    (γ : Fin n → ℝ) (hb : ∀ i x, ∑ y, normAdj w x y * b i y = γ i * b i x) (i : Fin n) :
    ∑ x, ∑ y, normAdj w x y * b i x * b i y = γ i := by
  have e1 : ∑ x, b i x * b i x = 1 := by rw [basis_orth]; simp
  calc _ = ∑ x, b i x * (γ i * b i x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hb, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = γ i * ∑ x, b i x * b i x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = _ := by rw [e1, mul_one]

lemma eig_range (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ X)) (γ : Fin n → ℝ)
    (hb : ∀ i x, ∑ y, normAdj (augWeight P A) x y * b i y = γ i * b i x) (i : Fin n) :
    0 ≤ γ i ∧ γ i ≤ 1 := by
  have h1 := eig_quad _ b γ hb i
  have h2 := aug_psd P A hM (fun x => b i x)
  have h3 := dirichlet _ (aug_graph P A hM) (fun x => b i x)
  have h4 : 0 ≤ ∑ x, ∑ y, augWeight P A x y * (b i x / Real.sqrt (degree (augWeight P A) x) -
      b i y / Real.sqrt (degree (augWeight P A) y)) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((aug_graph P A hM).1 _ _) (sq_nonneg _)
  have e1 : ∑ x, b i x ^ 2 = 1 := by
    have := basis_orth b i i; simpa [sq] using this
  simp only at h2 h3
  rw [h1] at h2 h3
  rw [h3, e1] at h4
  constructor <;> linarith

/-- the spectral contrastive loss is the matrix factorization loss up to a constant -/
lemma sc_mf {k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A) (f F : X → Fin k → ℝ)
    (hF : ∀ x i, F x i = Real.sqrt (degree (augWeight P A) x) * f x i) :
    scLoss P A f = ∑ x, ∑ y, (normAdj (augWeight P A) x y - ∑ i, F x i * F y i) ^ 2 -
      ∑ x, ∑ y, normAdj (augWeight P A) x y ^ 2 := by
  have hd := (aug_graph P A hM).2.2
  have h1 : ∑ xb, P xb * ∑ x, ∑ x', A xb x * A xb x' * ∑ i, f x i * f x' i =
      ∑ x, ∑ y, augWeight P A x y * ∑ i, f x i * f y i := by
    simp only [Finset.mul_sum (s := (univ : Finset X)), augWeight, Finset.sum_mul (s := (univ : Finset Xbar))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun xb _ => by ring
  have h2 : ∑ xb, ∑ xb', P xb * P xb' * ∑ x, ∑ x', A xb x * A xb' x' * (∑ i, f x i * f x' i) ^ 2 =
      ∑ x, ∑ y, degree (augWeight P A) x * degree (augWeight P A) y * (∑ i, f x i * f y i) ^ 2 := by
    simp only [deg_eq P A hM]
    have e : ∀ x y, (∑ xb, P xb * A xb x) * (∑ xb, P xb * A xb y) * (∑ i, f x i * f y i) ^ 2 =
        ∑ xb, ∑ xb', P xb * P xb' * (A xb x * A xb' y * (∑ i, f x i * f y i) ^ 2) := by
      intro x y
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xb _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun xb' _ => by ring
    simp only [e, Finset.mul_sum (s := (univ : Finset X))]
    calc _ = ∑ xb, ∑ x, ∑ xb', ∑ y, P xb * P xb' * (A xb x * A xb' y * (∑ i, f x i * f y i) ^ 2) :=
          Finset.sum_congr rfl fun xb _ => Finset.sum_comm
      _ = ∑ x, ∑ xb, ∑ xb', ∑ y, P xb * P xb' * (A xb x * A xb' y * (∑ i, f x i * f y i) ^ 2) :=
          Finset.sum_comm
      _ = ∑ x, ∑ xb, ∑ y, ∑ xb', P xb * P xb' * (A xb x * A xb' y * (∑ i, f x i * f y i) ^ 2) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun xb _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  unfold scLoss
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 : ∑ i, F x i * F y i = (Real.sqrt (degree (augWeight P A) x) *
      Real.sqrt (degree (augWeight P A) y)) * ∑ i, f x i * f y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hF, hF]; ring
  rw [e1]
  unfold normAdj
  rw [Real.sqrt_mul (hd x).le]
  have h3 := (Real.sqrt_pos.2 (hd x)).ne'
  have h4 := (Real.sqrt_pos.2 (hd y)).ne'
  have h5 := Real.sq_sqrt (hd x).le
  have h6 := Real.sq_sqrt (hd y).le
  set sx := Real.sqrt (degree (augWeight P A) x)
  set sy := Real.sqrt (degree (augWeight P A) y)
  rw [← h5, ← h6]
  field_simp
  ring

/-- the loss of the best rank-`k` approximation -/
lemma opt_loss {k n : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ X)) (γ : Fin n → ℝ)
    (hb : ∀ i x, ∑ y, normAdj (augWeight P A) x y * b i y = γ i * b i x) :
    ∃ f : X → Fin k → ℝ, scLoss P A f + ∑ x, ∑ y, normAdj (augWeight P A) x y ^ 2 =
      ∑ i ∈ (univ.filter fun i : Fin n => (i : ℕ) < k)ᶜ, γ i ^ 2 := by
  have hd := (aug_graph P A hM).2.2
  have hγ := eig_range P A hM b γ hb
  set F : X → Fin k → ℝ := fun x l => if h : (l : ℕ) < n then Real.sqrt (γ ⟨l, h⟩) * b ⟨l, h⟩ x else 0
    with hF
  refine ⟨fun x l => F x l / Real.sqrt (degree (augWeight P A) x), ?_⟩
  rw [sc_mf P A hM _ F (fun x i => by
    have := (Real.sqrt_pos.2 (hd x)).ne'
    field_simp), sub_add_cancel, ← frob (fun x y => normAdj (augWeight P A) x y - ∑ i, F x i * F y i) b,
    ← Finset.sum_add_sum_compl (univ.filter fun i : Fin n => (i : ℕ) < k)]
  have key : ∀ i : Fin n, ∀ x, LN (fun x y => normAdj (augWeight P A) x y - ∑ i, F x i * F y i) (b i) x =
      if (i : ℕ) < k then 0 else γ i * b i x := by
    intro i x
    rw [LN_apply]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [hb]
    have h1 : ∑ y, (∑ l, F x l * F y l) * b i y = ∑ l : Fin k, F x l * ∑ y, F y l * b i y := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∀ l : Fin k, F x l * ∑ y, F y l * b i y = if (l : ℕ) = i then γ i * b i x else 0 := by
      intro l
      by_cases h : (l : ℕ) < n
      · simp only [hF, dif_pos h]
        have h3 : ∑ y, Real.sqrt (γ ⟨l, h⟩) * b ⟨l, h⟩ y * b i y =
            Real.sqrt (γ ⟨l, h⟩) * (if (⟨l, h⟩ : Fin n) = i then 1 else 0) := by
          rw [← basis_orth b, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [h3]
        by_cases h4 : (l : ℕ) = i
        · have h5 : (⟨l, h⟩ : Fin n) = i := Fin.ext h4
          rw [if_pos h5, if_pos h4, h5]
          have := Real.mul_self_sqrt (hγ i).1
          linear_combination (b i x) * this
        · have h5 : (⟨l, h⟩ : Fin n) ≠ i := fun h' => h4 (congrArg Fin.val h')
          rw [if_neg h5, if_neg h4]; ring
      · have : (l : ℕ) ≠ i := by have := i.2; omega
        simp [hF, h, this]
    rw [h1]
    simp only [h2]
    by_cases hi : (i : ℕ) < k
    · rw [if_pos hi, Finset.sum_eq_single (⟨i, hi⟩ : Fin k)]
      · simp
      · intro l _ hl
        rw [if_neg]; intro h; exact hl (Fin.ext h)
      · simp
    · rw [if_neg hi, Finset.sum_eq_zero, sub_zero]
      intro l _; rw [if_neg]; have := l.2; omega
  have hn : ∀ i : Fin n, ‖LN (fun x y => normAdj (augWeight P A) x y - ∑ i, F x i * F y i) (b i)‖ ^ 2 =
      if (i : ℕ) < k then 0 else γ i ^ 2 := by
    intro i
    rw [EuclideanSpace.norm_sq_eq]
    simp only [key]
    split_ifs with h
    · simp
    · have e1 : ∑ x, b i x * b i x = 1 := by rw [basis_orth]; simp
      calc _ = γ i ^ 2 * ∑ x, b i x * b i x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [Real.norm_eq_abs, sq_abs]; ring
        _ = _ := by rw [e1, mul_one]
  simp only [hn]
  rw [Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg]; simpa using hi
  · intro i hi; rw [if_pos (Finset.mem_filter.1 hi).2]

lemma onehot {r : ℕ} (a b : Fin r) :
    ∑ c, ((if c = a then (1:ℝ) else 0) - (if c = b then 1 else 0)) ^ 2 = 2 * if b ≠ a then 1 else 0 := by
  by_cases h : b = a
  · subst h; simp
  · have : ∀ c, ((if c = a then (1:ℝ) else 0) - (if c = b then 1 else 0)) ^ 2 =
        (if c = a then 1 else 0) + (if c = b then 1 else 0) := by
      intro c
      by_cases h1 : c = a
      · have : c ≠ b := fun h2 => h (h2.symm.trans h1)
        simp [h1, Ne.symm h]
      · by_cases h2 : c = b <;> simp [h1, h2, h]
    simp only [this, Finset.sum_add_distrib]
    simp [h]; norm_num

lemma probe_split {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (yhat : X → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    probeSqLoss P A y f B ≤ 4 * labelDisagree P A y yhat +
      2 * ∑ x, degree (augWeight P A) x *
        ∑ c, ((if yhat x = c then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2 := by
  have h1 : ∑ x, degree (augWeight P A) x *
        ∑ c, ((if yhat x = c then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2 =
      ∑ xb, P xb * ∑ x, A xb x *
        ∑ c, ((if yhat x = c then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2 := by
    simp only [deg_eq P A hM, Finset.sum_mul (s := (univ : Finset Xbar)), Finset.mul_sum (s := (univ : Finset X))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun xb _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  unfold probeSqLoss labelDisagree
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun xb _ => ?_
  have h2 : ∀ x, ∑ c, ((if c = y xb then (1:ℝ) else 0) - Matrix.vecMul (f x) B c) ^ 2 ≤
      4 * (if yhat x ≠ y xb then 1 else 0) +
        2 * ∑ c, ((if yhat x = c then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2 := by
    intro x
    have h3 := onehot (y xb) (yhat x)
    have h4 : 4 * (if yhat x ≠ y xb then (1:ℝ) else 0) = 2 *
      ∑ c, ((if c = y xb then (1:ℝ) else 0) - (if c = yhat x then 1 else 0)) ^ 2 := by
      rw [h3]; ring
    rw [h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    simp only [eq_comm (a := yhat x) (b := c)]
    set p := (if c = y xb then (1:ℝ) else 0)
    set q := (if c = yhat x then (1:ℝ) else 0)
    nlinarith [sq_nonneg (p - q - (q - Matrix.vecMul (f x) B c))]
  calc _ ≤ P xb * ∑ x, A xb x * (4 * (if yhat x ≠ y xb then 1 else 0) +
        2 * ∑ c, ((if yhat x = c then 1 else 0) - Matrix.vecMul (f x) B c) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (h2 x) (hM.2.2.1 _ _)) (hM.1 _)
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum (s := (univ : Finset X))]
        congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring

set_option maxHeartbeats 1600000 in
lemma master {r k n : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (hn : n = Fintype.card X)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ X)) (γ : Fin n → ℝ)
    (hb : ∀ i x, ∑ y, normAdj (augWeight P A) x y * b i y = γ i * b i x)
    (f : X → Fin k → ℝ) (ε : ℝ) (hmin : ∀ f' : X → Fin k → ℝ, scLoss P A f ≤ scLoss P A f' + ε)
    (θ δ L : ℝ) (hθ0 : 0 ≤ θ) (hθ : ∀ i : Fin n, k ≤ i → γ i ≤ θ)
    (hθ' : ∀ i : Fin n, (i : ℕ) < k → θ ≤ γ i) (hc : k ≤ n ∨ θ = 0)
    (Q : Finset (Fin n)) (hQ : ∀ i ∈ Q, (i : ℕ) < k) (hδ : 0 < δ)
    (hQδ : ∀ i ∈ Q, δ ≤ γ i ^ 2 - θ ^ 2) (hL : 0 < L) (hQL : ∀ i ∉ Q, L ≤ 1 - γ i)
    (y : Xbar → Fin r) (yhat : X → Fin r) :
    ∃ B : Matrix (Fin k) (Fin r) ℝ, frobNorm B ^ 2 ≤ 1 + Real.sqrt ε ∧
      probeSqLoss P A y f B ≤ 4 * labelDisagree P A y yhat +
        4 * (cutWeight (augWeight P A) yhat / L) + 4 * cutWeight (augWeight P A) yhat +
          4 * (ε / δ + ε) := by
  classical
  have hG := aug_graph P A hM
  have hd := hG.2.2
  have hγ := eig_range P A hM b γ hb
  set w := augWeight P A with hw
  set sd : X → ℝ := fun x => Real.sqrt (degree w x) with hsd
  have hsd0 : ∀ x, sd x ≠ 0 := fun x => (Real.sqrt_pos.2 (hd x)).ne'
  have hsd2 : ∀ x, sd x ^ 2 = degree w x := fun x => Real.sq_sqrt (hd x).le
  set F : Matrix X (Fin k) ℝ := fun x i => sd x * f x i with hF
  set Gm : Matrix X X ℝ := F * F.transpose with hGm
  have hGm' : ∀ x y, Gm x y = ∑ i, F x i * F y i := fun x y => by
    rw [hGm, Matrix.mul_apply]; rfl
  have hGs : ∀ x y, Gm x y = Gm y x := fun x y => by
    rw [hGm', hGm']; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hGh : Gm.IsHermitian := by ext x y; simp [Matrix.conjTranspose_apply, hGs y x]
  set c := hGh.eigenvectorBasis with hcdef
  set g := hGh.eigenvalues with hg
  set NZ : Finset X := univ.filter fun j => g j ≠ 0 with hNZ
  obtain ⟨nA, hnA⟩ : ∃ nA : X → X → ℝ, ∀ x y, nA x y = normAdj w x y := ⟨normAdj w, fun _ _ => rfl⟩
  obtain ⟨GA, hGA⟩ : ∃ GA : X → X → ℝ, ∀ x y, GA x y = Gm x y := ⟨Gm, fun _ _ => rfl⟩
  set N := LN nA with hNdef
  set G := LN GA with hGdef
  have hgc : ∀ j, G (c j) = g j • c j := by
    intro j
    ext x
    have := congrFun (hGh.mulVec_eigenvectorBasis j) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    change ∑ y, GA x y * c j y = g j * c j x
    simp only [hGA]
    exact this
  have hNs : ∀ x y, inner ℝ (N x) y = inner ℝ x (N y) := LN_symm _ fun x y => by
    rw [hnA, hnA]; exact normAdj_symm w hG.2.1 x y
  have hGsym : ∀ x y, inner ℝ (G x) y = inner ℝ x (G y) := LN_symm _ fun x y => by
    rw [hGA, hGA]; exact hGs x y
  have hNb : ∀ i, N (b i) = γ i • b i := by
    intro i; ext x
    change ∑ y, nA x y * b i y = γ i * b i x
    simp only [hnA]; exact hb i x
  have hNZc : NZ.card ≤ k := by
    have h1 := hGh.rank_eq_card_non_zero_eigs
    rw [Fintype.card_subtype] at h1
    rw [hNZ, ← h1, hGm]
    exact (Matrix.rank_mul_le_left _ _).trans (F.rank_le_card_width.trans (by simp))
  set Top : Finset (Fin n) := univ.filter fun i => (i : ℕ) < k with hTop
  have hTc : k ≤ n → Top.card = k := by
    intro h
    have : Top = univ.map (Fin.castLEEmb h) := by
      ext i
      simp only [hTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, by ext; simp⟩
      · rintro ⟨j, rfl⟩; simp
    rw [this]; simp
  have hε : ∑ j, ‖N (c j) - g j • c j‖ ^ 2 ≤ ∑ i ∈ Topᶜ, γ i ^ 2 + ε := by
    obtain ⟨f', hf'⟩ := opt_loss (k := k) P A hM b γ hb
    have h1 := hmin f'
    rw [sc_mf P A hM f F (fun x i => rfl)] at h1
    have h2 : ∑ j, ‖N (c j) - g j • c j‖ ^ 2 =
        ∑ x, ∑ y, (normAdj w x y - ∑ i, F x i * F y i) ^ 2 := by
      rw [← frob _ c]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      rw [← hgc]
      ext x
      change (∑ y, nA x y * c j y) - (∑ y, GA x y * c j y) =
        ∑ y, (normAdj w x y - ∑ i, F x i * F y i) * c j y
      simp only [hnA, hGA, hGm', sub_mul, Finset.sum_sub_distrib]
    rw [h2]
    rw [← hTop] at hf'
    linarith
  have hc' : NZ.card ≤ Top.card ∨ θ = 0 := by
    rcases hc with h | h
    · left; rw [hTc h]; exact hNZc
    · exact Or.inr h
  have hgNZ : ∀ j ∉ NZ, g j = 0 := by
    intro j hj
    by_contra h; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hθT : ∀ i ∉ Top, γ i ≤ θ := fun i hi => hθ i (by simpa [hTop] using hi)
  have hθT' : ∀ i ∈ Top, θ ≤ γ i := fun i hi => hθ' i (Finset.mem_filter.1 hi).2
  have hcard : Fintype.card (Fin n) = Fintype.card X := by simp [hn]
  have hres := residual b c N γ g NZ Top hNs hNb (fun i => (hγ i).1) (fun i => (hγ i).2) hgNZ θ ε δ L
    hθ0 hθT hθT' hcard hc' hε Q (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ i hi⟩) hδ hQδ hL hQL
  have hgle := g_le b c N γ g NZ Top hNs hNb (fun i => (hγ i).1) (fun i => (hγ i).2) hgNZ θ ε
    hθ0 hθT hθT' hcard hc' hε
  set u : Fin r → EuclideanSpace ℝ X := fun a => WithLp.toLp 2 fun x => sd x * if yhat x = a then 1 else 0
    with hu
  have hux : ∀ a x, u a x = sd x * if yhat x = a then 1 else 0 := fun a x => rfl
  set B : Matrix (Fin k) (Fin r) ℝ := fun i a => ∑ x, F x i * u a x with hB
  have hGu : ∀ a x, G (u a) x = sd x * Matrix.vecMul (f x) B a := by
    intro a x
    change ∑ z, GA x z * u a z = sd x * ∑ i, f x i * ∑ z, F z i * u a z
    simp only [hGA, hGm', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
    rw [show F x i = sd x * f x i from rfl]; ring
  have hunorm : ∑ a, ‖u a‖ ^ 2 = 1 := by
    rw [← deg_sum P A hM, ← hw]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hux]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (yhat x)]
    · rw [if_pos rfl, mul_one, hsd2]
    · intro a _ ha; rw [if_neg (Ne.symm ha)]; ring
    · simp
  have hφ : ∑ a, (inner ℝ (u a) (u a) - inner ℝ (u a) (N (u a))) = cutWeight w yhat := by
    have h1 : ∀ a, inner ℝ (u a) (u a) - inner ℝ (u a) (N (u a)) =
        1 / 2 * ∑ x, ∑ z, w x z * ((if yhat x = a then 1 else 0) - (if yhat z = a then 1 else 0)) ^ 2 := by
      intro a
      have h2 := dirichlet w hG (fun x => u a x)
      have h3 : ∀ x, u a x / Real.sqrt (degree w x) = if yhat x = a then 1 else 0 := by
        intro x; rw [hux]; exact mul_div_cancel_left₀ _ (hsd0 x)
      simp only [h3] at h2
      rw [h2, eu_inner, eu_inner]
      have h4 : ∑ x, u a x * N (u a) x = ∑ x, ∑ z, normAdj w x z * u a x * u a z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        change u a x * ∑ z, nA x z * u a z = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [hnA]; ring
      rw [h4]
      have h5 : ∑ x, u a x * u a x = ∑ x, u a x ^ 2 := Finset.sum_congr rfl fun x _ => by ring
      rw [h5]; ring
    simp only [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    unfold cutWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    have h6 := onehot (yhat x) (yhat z)
    simp only [eq_comm (a := yhat x), eq_comm (a := yhat z)]
    rw [h6]
    simp only [ne_eq, eq_comm (a := yhat z) (b := yhat x)]
    ring
  refine ⟨B, ?_, ?_⟩
  · unfold frobNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_comm]
    have h1 : ∀ a, ∑ i, B i a ^ 2 ≤ (1 + Real.sqrt ε) * ‖u a‖ ^ 2 := by
      intro a
      have h2 : ∑ i, B i a ^ 2 = inner ℝ (u a) (G (u a)) := by
        rw [eu_inner]
        simp only [hGu, Matrix.vecMul, dotProduct]
        have : ∀ i, B i a ^ 2 = ∑ x, u a x * (sd x * (f x i * B i a)) := by
          intro i
          rw [sq]
          conv_lhs => rw [show B i a = ∑ x, F x i * u a x from rfl, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by simp only [hF, hB]; ring
        simp only [this]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.mul_sum]
      rw [h2, ← c.sum_inner_mul_inner, ← c.sum_sq_inner_right, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [coef c G g hGsym hgc, real_inner_comm (c j) (u a)]
      nlinarith [hgle j, sq_nonneg (inner ℝ (c j) (u a))]
    calc _ ≤ ∑ a, (1 + Real.sqrt ε) * ‖u a‖ ^ 2 := Finset.sum_le_sum fun a _ => h1 a
      _ = _ := by rw [← Finset.mul_sum, hunorm, mul_one]
  · refine (probe_split P A hM y yhat f B).trans ?_
    have h1 : ∑ x, degree (augWeight P A) x *
        ∑ a, ((if yhat x = a then 1 else 0) - Matrix.vecMul (f x) B a) ^ 2 =
        ∑ a, ∑ j, (1 - g j) ^ 2 * (inner ℝ (c j) (u a)) ^ 2 := by
      have h2 : ∀ a, ∑ j, (1 - g j) ^ 2 * (inner ℝ (c j) (u a)) ^ 2 = ‖u a - G (u a)‖ ^ 2 := by
        intro a
        rw [← c.sum_sq_inner_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_sub_right, coef c G g hGsym hgc]; ring
      simp only [h2, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hw, ← hsd2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hGu, hux]; ring
    have h3 : ∑ a, ∑ j, (1 - g j) ^ 2 * (inner ℝ (c j) (u a)) ^ 2 ≤
        2 * (cutWeight w yhat / L) + 2 * cutWeight w yhat + 2 * (ε / δ + ε) := by
      refine (Finset.sum_le_sum fun a _ => hres (u a)).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, hφ, ← Finset.sum_mul, ← Finset.mul_sum, hunorm, mul_one]
    rw [h1]
    linarith
end model
end SCL

open Finset
namespace SCL
open SpectralContrastive ECh

section fin
variable {Xbar X : Type*} [Fintype Xbar] [Fintype X] [DecidableEq X]

lemma loss_nonneg {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    0 ≤ probeSqLoss P A y f B :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hM.1 _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hM.2.2.1 _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma dis_nonneg {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (g : X → Fin r) : 0 ≤ labelDisagree P A y g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hM.1 _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hM.2.2.1 _ _) (by split_ifs <;> norm_num))

lemma pred_err {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) (g : X → Fin r)
    (hg : IsProbePred f B g) : labelDisagree P A y g ≤ 2 * probeSqLoss P A y f B := by
  unfold labelDisagree probeSqLoss
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun xb _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hM.1 _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hM.2.2.1 _ _)
  have h0 : 0 ≤ ∑ c, ((if c = y xb then (1:ℝ) else 0) - Matrix.vecMul (f x) B c) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  split_ifs with h
  · have h1 := hg x (y xb)
    have h2 : ∑ c ∈ ({y xb, g x} : Finset (Fin r)),
        ((if c = y xb then (1:ℝ) else 0) - Matrix.vecMul (f x) B c) ^ 2 ≤
        ∑ c, ((if c = y xb then (1:ℝ) else 0) - Matrix.vecMul (f x) B c) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [Finset.sum_pair (Ne.symm h), if_pos rfl, if_neg h] at h2
    set p := Matrix.vecMul (f x) B (y xb)
    set q := Matrix.vecMul (f x) B (g x)
    nlinarith [sq_nonneg (1 - p - q), sq_nonneg (1 - p + (0 - q)), sq_nonneg (q - p),
      sq_nonneg (1 - p - (q - p))]
  · linarith

lemma ens_err {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (g : X → Fin r) (gb : Xbar → Fin r) (hg : IsEnsemblePred A g gb) :
    ensembleError P y gb ≤ 2 * labelDisagree P A y g := by
  unfold ensembleError labelDisagree
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun xb _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hM.1 _)
  have hA := hM.2.2.1 xb
  have hA1 := hM.2.2.2.1 xb
  have h0 : 0 ≤ ∑ x, A xb x * (if g x ≠ y xb then (1:ℝ) else 0) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hA x) (by split_ifs <;> norm_num)
  split_ifs with h
  · have h1 := hg xb (y xb)
    unfold votes at h1
    have h2 : ∑ x, A xb x * (if g x = gb xb then (1:ℝ) else 0) ≤
        ∑ x, A xb x * (if g x ≠ y xb then (1:ℝ) else 0) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hA x)
      by_cases h3 : g x = gb xb
      · rw [if_pos h3, if_pos (by rw [h3]; exact h)]
      · rw [if_neg h3]; split_ifs <;> norm_num
    have h4 : ∑ x, A xb x * (if g x ≠ y xb then (1:ℝ) else 0) +
        ∑ x, A xb x * (if g x = y xb then (1:ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans hA1
      by_cases h3 : g x = y xb <;> simp [h3]
    linarith
  · linarith

lemma ens_le_one {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (gb : Xbar → Fin r) : ensembleError P y gb ≤ 1 := by
  unfold ensembleError
  refine le_trans (Finset.sum_le_sum fun xb _ => mul_le_of_le_one_right (hM.1 _) ?_) hM.2.1.le
  split_ifs <;> norm_num

lemma ens_nonneg {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (gb : Xbar → Fin r) : 0 ≤ ensembleError P y gb :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hM.1 _) (by split_ifs <;> norm_num)

lemma probeError_le {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    probeError P A y f B ≤ 4 * probeSqLoss P A y f B := by
  refine Real.iSup_le (fun c => ?_) (by have := loss_nonneg P A hM y f B; linarith)
  have h1 := pred_err P A hM y f B _ c.2.1
  have h2 := ens_err P A hM y _ _ c.2.2
  linarith

lemma probeError_le_one {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    probeError P A y f B ≤ 1 :=
  Real.iSup_le (fun _ => ens_le_one P A hM y _) zero_le_one

lemma linear_le {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (f : X → Fin k → ℝ) (B : Matrix (Fin k) (Fin r) ℝ) :
    linearProbeError P A y f ≤ probeError P A y f B := by
  refine ciInf_le ⟨0, ?_⟩ B
  rintro _ ⟨B', rfl⟩
  exact Real.iSup_nonneg fun _ => ens_nonneg P A hM y _

lemma cut_le {r : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (y : Xbar → Fin r) (g : X → Fin r) :
    cutWeight (augWeight P A) g ≤ 2 * labelDisagree P A y g := by
  obtain ⟨hP, hP1, hA, hA1, -⟩ := hM
  have h1 : cutWeight (augWeight P A) g =
      ∑ xb, P xb * ∑ x, ∑ x', A xb x * A xb x' * (if g x ≠ g x' then 1 else 0) := by
    unfold cutWeight augWeight
    simp only [Finset.mul_sum (s := (univ : Finset X)), Finset.sum_mul (s := (univ : Finset Xbar))]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun xb _ => by ring
  rw [h1]
  unfold labelDisagree
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun xb _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hP _)
  set e : X → ℝ := fun x => if g x ≠ y xb then 1 else 0 with he
  calc _ ≤ ∑ x, ∑ x', (A xb x * e x * A xb x' + A xb x * (A xb x' * e x')) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => ?_
        have h2 : (if g x ≠ g x' then (1:ℝ) else 0) ≤ e x + e x' := by
          simp only [he]
          by_cases h3 : g x = y xb <;> by_cases h4 : g x' = y xb
          · simp [h3, h4]
          · simp only [h3, h4]; split_ifs <;> norm_num
          · simp only [h3, h4]; split_ifs <;> norm_num
          · rw [if_pos h3, if_pos h4]; split_ifs <;> norm_num
        have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hA xb x) (hA xb x'))
        linarith
    _ = 2 * ∑ x, A xb x * e x := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hA1]; ring

lemma cond_nonneg (w : X → X → ℝ) (hG : IsWeightedGraph w) (S : Finset X) : 0 ≤ conductance w S :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hG.1 _ _)
    (Finset.sum_nonneg fun _ _ => (hG.2.2 _).le)

lemma cond_le_one (w : X → X → ℝ) (hG : IsWeightedGraph w) (S : Finset X) : conductance w S ≤ 1 := by
  refine div_le_one_of_le₀ (Finset.sum_le_sum fun x _ => ?_)
    (Finset.sum_nonneg fun _ _ => (hG.2.2 _).le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hG.1 _ _

lemma sparsest_le (w : X → X → ℝ) (hG : IsWeightedGraph w) (t : ℕ) (σ : X → Fin t)
    (hσ : Function.Surjective σ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ i, conductance w (univ.filter fun x => σ x = i) ≤ M) : sparsestPartition w t ≤ M := by
  refine (ciInf_le ⟨0, ?_⟩ (⟨σ, hσ⟩ : {σ : X → Fin t // Function.Surjective σ})).trans
    (Real.iSup_le h hM)
  rintro _ ⟨τ, rfl⟩
  exact Real.iSup_nonneg fun _ => cond_nonneg w hG _

lemma sparsest_le_one (w : X → X → ℝ) (hG : IsWeightedGraph w) (t : ℕ) :
    sparsestPartition w t ≤ 1 := by
  by_cases h : Nonempty {σ : X → Fin t // Function.Surjective σ}
  · obtain ⟨σ, hσ⟩ := h
    exact sparsest_le w hG t σ hσ 1 zero_le_one fun _ => cond_le_one w hG _
  · rw [not_nonempty_iff] at h
    unfold sparsestPartition
    rw [Real.iInf_of_isEmpty]; exact zero_le_one

/-- exact minimizers -/
lemma exact_min {r k : ℕ} (P : Xbar → ℝ) (A : Xbar → X → ℝ) (hM : IsAugModel P A)
    (f : X → Fin k → ℝ) (hmin : ∀ f' : X → Fin k → ℝ, scLoss P A f ≤ scLoss P A f')
    (L : ℝ) (hL : 0 < L) (hL1 : L ≤ 1)
    (hLk : k + 1 ≤ Fintype.card X → L ≤ lapEig (augWeight P A) (k + 1))
    (y : Xbar → Fin r) (yhat : X → Fin r) :
    ∃ B : Matrix (Fin k) (Fin r) ℝ, frobNorm B ≤ 1 ∧
      probeSqLoss P A y f B ≤ 4 * labelDisagree P A y yhat +
        8 * (cutWeight (augWeight P A) yhat / L) := by
  classical
  have hG := aug_graph P A hM
  obtain ⟨γ, b, hγ, hb, -, hl⟩ := spec_basis (augWeight P A) hG.2.1
  have hr := eig_range P A hM b γ hb
  set θ : ℝ := if h : k < Fintype.card X then γ ⟨k, h⟩ else 0 with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; split_ifs with h; exacts [(hr _).1, le_rfl]
  have hθL : L ≤ 1 - θ := by
    rw [hθ]; split_ifs with h
    · rw [← hl k h]; exact hLk h
    · linarith
  set Q : Finset (Fin (Fintype.card X)) := univ.filter fun i => (i : ℕ) < k ∧ θ < γ i with hQ
  obtain ⟨δ, hδ, hQδ⟩ : ∃ δ > 0, ∀ i ∈ Q, δ ≤ γ i ^ 2 - θ ^ 2 := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i0, hi0, hm⟩ := Finset.exists_min_image Q (fun i => γ i ^ 2 - θ ^ 2) h
      refine ⟨_, ?_, hm⟩
      have := (Finset.mem_filter.1 hi0).2.2
      have := pow_lt_pow_left₀ this hθ0 two_ne_zero
      linarith
  have hθ1 : ∀ i : Fin (Fintype.card X), k ≤ i → γ i ≤ θ := by
    intro i hi
    have h : k < Fintype.card X := lt_of_le_of_lt hi i.2
    rw [hθ, dif_pos h]
    exact hγ (Fin.le_def.2 hi)
  have hθ2 : ∀ i : Fin (Fintype.card X), (i : ℕ) < k → θ ≤ γ i := by
    intro i hi
    rw [hθ]; split_ifs with h
    · exact hγ (Fin.le_def.2 hi.le)
    · exact (hr i).1
  obtain ⟨B, hB1, hB2⟩ := master P A hM rfl b γ hb f 0 (fun f' => by simpa using hmin f') θ δ L hθ0
    hθ1 hθ2
    (by by_cases h : k < Fintype.card X
        · exact Or.inl h.le
        · right; rw [hθ, dif_neg h]) Q (fun i hi => (Finset.mem_filter.1 hi).2.1) hδ hQδ hL
    (fun i hi => by
      have : γ i ≤ θ := by
        by_cases h : (i : ℕ) < k
        · by_contra h'
          push Not at h'
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)
        · exact hθ1 i (not_lt.1 h)
      linarith) y yhat
  refine ⟨B, ?_, hB2.trans ?_⟩
  · rw [Real.sqrt_zero, add_zero] at hB1
    exact (sq_le_one_iff₀ (Real.sqrt_nonneg _)).1 hB1
  · have h0 : 0 ≤ cutWeight (augWeight P A) yhat :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hG.1 _ _) (by split_ifs <;> norm_num)
    have : cutWeight (augWeight P A) yhat ≤ cutWeight (augWeight P A) yhat / L := by
      rw [le_div_iff₀ hL]; nlinarith
    simp only [zero_div, add_zero, mul_zero]
    linarith
end fin

/-- Cheeger in the form of a lower bound on the eigenvalue -/
lemma lam_lower : ∃ (D : ℝ) (K : ℕ), 1 ≤ D ∧ ∀ (X : Type) [Fintype X] [DecidableEq X] (w : X → X → ℝ),
    IsWeightedGraph w → ∀ (t s : ℕ) (ζ : ℝ), 0 < ζ → 1 ≤ t → (1 + ζ) * (t : ℝ) = s →
      s ≤ Fintype.card X → ∀ ρ : ℝ, 0 < ρ → ρ ≤ sparsestPartition w t →
      0 < lapEig w s ∧ ρ ^ 2 ≤ D * (1 + 1 / ζ) ^ K * Real.log t * lapEig w s := by
  obtain ⟨C, K, hC⟩ := cheeger_aux
  refine ⟨C ^ 2 + 1, K * 2, by nlinarith [sq_nonneg C], ?_⟩
  intro X _ _ w hG t s ζ hζ ht hst hs ρ hρ hρ2
  obtain ⟨σ, hσ, hσ2⟩ := hC X w hG t s ζ hζ ht hst hs
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
  have hz : 0 < (1 + 1 / ζ) ^ K := by positivity
  set R := Real.sqrt (lapEig w s * Real.log t) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have h1 : sparsestPartition w t ≤ |C| * (1 + 1 / ζ) ^ K * R := by
    refine sparsest_le w hG t σ hσ _ (by positivity) fun i => (hσ2 i).trans ?_
    gcongr; exact le_abs_self C
  have h2 : 0 < |C| * (1 + 1 / ζ) ^ K * R := lt_of_lt_of_le hρ (hρ2.trans h1)
  have hRpos : 0 < R := by
    rcases hR0.eq_or_lt with h | h
    · rw [← h, mul_zero] at h2; exact absurd h2 (lt_irrefl _)
    · exact h
  have h3 : 0 < lapEig w s * Real.log t := Real.sqrt_pos.1 hRpos
  have h4 : 0 < lapEig w s := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hlog
    linarith
  refine ⟨h4, ?_⟩
  calc ρ ^ 2 ≤ (|C| * (1 + 1 / ζ) ^ K * R) ^ 2 := pow_le_pow_left₀ hρ.le (hρ2.trans h1) 2
    _ = C ^ 2 * (1 + 1 / ζ) ^ (K * 2) * (lapEig w s * Real.log t) := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, hR, Real.sq_sqrt h3.le]
    _ ≤ (C ^ 2 + 1) * (1 + 1 / ζ) ^ (K * 2) * (lapEig w s * Real.log t) := by
        gcongr; linarith
    _ = _ := by ring

lemma log_half {n : ℕ} (h : 2 ≤ n) : 1 / 2 ≤ Real.log n := by
  have := Real.log_two_gt_d9
  have h2 := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ n by exact_mod_cast h)
  linarith

/-- the eigenvalue threshold used for exact minimizers -/
lemma thresh : ∃ (D : ℝ) (K : ℕ), 1 ≤ D ∧ ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X]
    (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A → ∀ (k t : ℕ) (ζ : ℝ), 1 ≤ k → 0 < ζ → 1 ≤ t →
      (1 + ζ) * (t : ℝ) = k + 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ sparsestPartition (augWeight P A) t →
      ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ (k + 1 ≤ Fintype.card X → L ≤ lapEig (augWeight P A) (k + 1)) ∧
        1 / L ≤ D * (1 + 1 / ζ) ^ K * Real.log (k + 1) / ρ ^ 2 := by
  obtain ⟨D, K, hD, h⟩ := lam_lower
  refine ⟨2 * D, K, by linarith, ?_⟩
  intro Xbar X _ _ _ P A hM k t ζ hk hζ ht hst ρ hρ hρ2
  have hG := aug_graph P A hM
  have hz : 1 ≤ (1 + 1 / ζ) ^ K := one_le_pow₀ (by have : 0 < 1 / ζ := by positivity
                                                   linarith)
  have hlog : 1 / 2 ≤ Real.log ((k:ℝ) + 1) := by
    have := log_half (n := k + 1) (by omega); push_cast at this; exact this
  by_cases hc : k + 1 ≤ Fintype.card X
  · obtain ⟨h1, h2⟩ := h X (augWeight P A) hG t (k + 1) ζ hζ ht (by push_cast; exact hst) hc ρ hρ hρ2
    refine ⟨lapEig (augWeight P A) (k + 1), h1, ?_, fun _ => le_rfl, ?_⟩
    · obtain ⟨γ, b, hγ, hb, -, hl⟩ := spec_basis (augWeight P A) hG.2.1
      rw [hl k hc]
      have := (eig_range P A hM b γ hb ⟨k, hc⟩).1
      linarith
    · rw [div_le_div_iff₀ h1 (by positivity), one_mul]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ h1.le)
      have ht0 : (0:ℝ) < t := by exact_mod_cast ht
      have h3 : Real.log t ≤ Real.log ((k:ℝ) + 1) := by
        apply Real.log_le_log ht0
        rw [← hst]; nlinarith
      calc D * (1 + 1 / ζ) ^ K * Real.log t ≤ D * (1 + 1 / ζ) ^ K * Real.log ((k:ℝ) + 1) := by gcongr
        _ ≤ 2 * D * (1 + 1 / ζ) ^ K * Real.log ((k:ℝ) + 1) := by
            have : 0 ≤ D * (1 + 1 / ζ) ^ K * Real.log ((k:ℝ) + 1) := by positivity
            linarith
  · refine ⟨1, one_pos, le_rfl, fun h' => absurd h' hc, ?_⟩
    have hρ1 : ρ ≤ 1 := hρ2.trans (sparsest_le_one _ hG t)
    rw [div_one, le_div_iff₀ (by positivity)]
    have h1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h2 : 1 ≤ D * (1 + 1 / ζ) ^ K := one_le_mul_of_one_le_of_one_le hD hz
    nlinarith
end SCL

open SpectralContrastive SCL ECh in
set_option maxHeartbeats 1600000 in
theorem solution :
    ∃ C : ℝ, ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X] (r k : ℕ)
      (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A → 4 * r + 2 ≤ k →
      k ≤ Fintype.card X →
      ∀ (y : Xbar → Fin r) (α : ℝ), 0 < α → (∃ g : X → Fin r, labelDisagree P A y g ≤ α) →
      0 < sparsestPartition (augWeight P A) (k / 2) →
      0 < adjEig (augWeight P A) (3 * k / 4) - adjEig (augWeight P A) k →
      ∀ fstar : X → Fin k → ℝ, (∀ f' : X → Fin k → ℝ, scLoss P A fstar ≤ scLoss P A f') →
      ∀ (ε : ℝ), 0 < ε → ∀ fhat : X → Fin k → ℝ, scLoss P A fhat < scLoss P A fstar + ε →
      ∃ B : Matrix (Fin k) (Fin r) ℝ,
        (lapEig (augWeight P A) k < 1 →
          frobNorm B ≤ 2 * (k + 1) / (1 - lapEig (augWeight P A) k)) ∧
        probeError P A y fhat B ≤
          C * (α / sparsestPartition (augWeight P A) (k / 2) ^ 2 * Real.log k +
            k * ε / (adjEig (augWeight P A) (3 * k / 4) - adjEig (augWeight P A) k) ^ 2) := by
  classical
  obtain ⟨D, K, hD, hT⟩ := lam_lower
  refine ⟨160 * D * 4 ^ K, ?_⟩
  intro Xbar X _ _ _ r k P A hM hrk hkn y α hα hg hρ hgap fstar hstar ε hε fhat hfhat
  obtain ⟨g, hg⟩ := hg
  have hG := aug_graph P A hM
  have hXb : Nonempty Xbar := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hM.2.1
    simp at this
  have hr : 1 ≤ r := by
    have := (y (Classical.arbitrary Xbar)).2
    omega
  have hk6 : 6 ≤ k := by omega
  have hk0 : (6:ℝ) ≤ k := by exact_mod_cast hk6
  set ρ := sparsestPartition (augWeight P A) (k / 2) with hρdef
  set q := 3 * k / 4 with hq
  set t := k / 2 with ht
  obtain ⟨γ, b, hγ, hb, ha, hl⟩ := spec_basis (augWeight P A) hG.2.1
  have hrg := eig_range P A hM b γ hb
  have hq1 : q - 1 < Fintype.card X := by omega
  have hk1 : k - 1 < Fintype.card X := by omega
  have haq := ha (q - 1) hq1
  have hak := ha (k - 1) hk1
  have hlq := hl (q - 1) hq1
  have hlk := hl (k - 1) hk1
  rw [Nat.sub_add_cancel (by omega)] at haq hak hlq hlk
  rw [haq, hak] at hgap ⊢
  set gap := γ ⟨q - 1, hq1⟩ - γ ⟨k - 1, hk1⟩ with hgapdef
  have hgap1 : gap ≤ 1 := by
    have := (hrg ⟨q - 1, hq1⟩).2
    have := (hrg ⟨k - 1, hk1⟩).1
    linarith
  have hgap2 : gap ^ 2 ≤ 1 := pow_le_one₀ hgap.le hgap1
  have hlog : 1 / 2 ≤ Real.log k := log_half (by omega)
  have h4K : (1:ℝ) ≤ 4 ^ K := one_le_pow₀ (by norm_num)
  have hDK : 1 ≤ D * 4 ^ K := one_le_mul_of_one_le_of_one_le hD h4K
  have hA0 : 0 ≤ α / ρ ^ 2 * Real.log k := by positivity
  have hE0 : ε / gap ^ 2 ≤ k * ε / gap ^ 2 := by gcongr; nlinarith
  have hE1 : ε ≤ ε / gap ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hnorm : lapEig (augWeight P A) k < 1 → ∀ x : ℝ, x ≤ 2 →
      x ≤ 2 * (k + 1) / (1 - lapEig (augWeight P A) k) := by
    intro hlt x hx
    have h0 : 0 ≤ lapEig (augWeight P A) k := by rw [hlk]; linarith [(hrg ⟨k - 1, hk1⟩).2]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  by_cases hε1 : 1 < ε
  · refine ⟨0, fun hlt => hnorm hlt _ ?_, (probeError_le_one P A hM y fhat 0).trans ?_⟩
    · simp [frobNorm]
    · have h1 : 1 ≤ k * ε / gap ^ 2 := by linarith
      calc (1:ℝ) ≤ 160 * D * 4 ^ K * 1 := by linarith
        _ ≤ _ := by gcongr; linarith
  push Not at hε1
  have ht1 : 1 ≤ t := by omega
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht1
  have hqt : 4 * t ≤ 3 * q := by omega
  have hqt' : 4 * (t:ℝ) ≤ 3 * q := by exact_mod_cast hqt
  set ζ : ℝ := q / t - 1 with hζ
  have hζ1 : 1 / 3 ≤ ζ := by
    have : 4 / 3 ≤ (q:ℝ) / t := by rw [le_div_iff₀ ht0]; linarith
    rw [hζ]; linarith
  have hζ0 : 0 < ζ := by linarith
  obtain ⟨hL, hLb⟩ := hT X (augWeight P A) hG t q ζ hζ0 ht1 (by rw [hζ]; field_simp; ring)
    (by omega) ρ hρ le_rfl
  set L := lapEig (augWeight P A) q with hLdef
  obtain ⟨B, hB1, hB2⟩ := master P A hM rfl b γ hb fhat ε
    (fun f' => by have := hstar f'; linarith) (γ ⟨k - 1, hk1⟩) (gap ^ 2) L (hrg _).1
    (fun i hi => hγ (Fin.le_def.2 (by simp only []; omega)))
    (fun i hi => hγ (Fin.le_def.2 (by simp only []; omega))) (Or.inl hkn)
    (Finset.univ.filter fun i => (i : ℕ) < q) (fun i hi => by
      have := (Finset.mem_filter.1 hi).2; omega) (by positivity)
    (fun i hi => by
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 : γ ⟨q - 1, hq1⟩ ≤ γ i := hγ (Fin.le_def.2 (by simp only []; omega))
      have h3 := (hrg ⟨k - 1, hk1⟩).1
      have h4 : gap ≤ γ i - γ ⟨k - 1, hk1⟩ := by linarith
      nlinarith) hL
    (fun i hi => by
      have h1 : ¬ (i : ℕ) < q := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h2 : γ i ≤ γ ⟨q - 1, hq1⟩ := hγ (Fin.le_def.2 (by simp only []; omega))
      linarith) y g
  refine ⟨B, fun hlt => hnorm hlt _ ?_, (probeError_le P A hM y fhat B).trans ?_⟩
  · have h1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
    have h2 : 0 ≤ frobNorm B := Real.sqrt_nonneg _
    have h3 : frobNorm B ^ 2 ≤ 2 ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ h2 (by norm_num) two_ne_zero).1 h3
  · have h2 := cut_le P A hM y g
    have hz : (1 + 1 / ζ) ^ K ≤ 4 ^ K := by
      have h3 : 1 / ζ ≤ 3 := by rw [div_le_iff₀ hζ0]; linarith
      have h4 : 0 < 1 / ζ := by positivity
      gcongr; linarith
    have hlogt : Real.log t ≤ Real.log k := by
      apply Real.log_le_log ht0
      have : t ≤ k := by omega
      exact_mod_cast this
    have hlogt0 : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht1)
    have hL1 : L ≤ 1 := by rw [hlq]; linarith [(hrg ⟨q - 1, hq1⟩).1]
    have hLb2 : 1 / L ≤ D * 4 ^ K * (Real.log k / ρ ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hL (by positivity), one_mul]
      refine hLb.trans ?_
      gcongr
    have hL2 : 1 ≤ 1 / L := by rw [le_div_iff₀ hL]; linarith
    have h5 : cutWeight (augWeight P A) g / L ≤ 2 * α * (1 / L) := by
      rw [div_eq_mul_one_div]; gcongr; linarith
    have h6 : 4 * probeSqLoss P A y fhat B ≤ 80 * (α * (1 / L)) + 32 * (ε / gap ^ 2) := by nlinarith
    have h7 : α * (1 / L) ≤ D * 4 ^ K * (α / ρ ^ 2 * Real.log k) := by
      calc _ ≤ α * (D * 4 ^ K * (Real.log k / ρ ^ 2)) := by gcongr
        _ = _ := by ring
    have h8 : ε / gap ^ 2 ≤ D * 4 ^ K * (k * ε / gap ^ 2) := by
      have : 0 ≤ k * ε / gap ^ 2 := by positivity
      nlinarith
    have h9 : 0 ≤ D * 4 ^ K * (α / ρ ^ 2 * Real.log k) := by positivity
    have h10 : 0 ≤ D * 4 ^ K * (k * ε / gap ^ 2) := by positivity
    calc _ ≤ _ := h6
      _ ≤ 160 * (D * 4 ^ K * (α / ρ ^ 2 * Real.log k) + D * 4 ^ K * (k * ε / gap ^ 2)) := by linarith
      _ = _ := by ring

