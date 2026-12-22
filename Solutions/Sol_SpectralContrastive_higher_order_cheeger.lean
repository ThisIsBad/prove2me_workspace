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
theorem solution :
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

