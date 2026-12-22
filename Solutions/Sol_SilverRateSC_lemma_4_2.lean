import Mathlib
import Definitions.Def_SilverRateSC_IsRepairSelection
import Definitions.Def_SilverRateSC_repairChain

open SilverRateSC

lemma s4_chi (κ : ℝ) (hκ : 0 < κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) :
    0 < chiGap κ hs ∧ chiGap κ hs ≤ 1 ∧ 1 - hs.sum / κ ≤ chiGap κ hs := by
  induction hs with
  | nil => simp [chiGap]
  | cons h hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, b⟩ := hh h List.mem_cons_self
    have c1 : 0 ≤ h / κ := div_nonneg a hκ.le
    have c2 : h / κ < 1 := (div_lt_one hκ).2 b
    have e : chiGap κ (h :: hs) = (1 - h / κ) * chiGap κ hs := by simp [chiGap]
    rw [e]
    refine ⟨mul_pos (by linarith) i1, by nlinarith, ?_⟩
    rw [List.sum_cons, add_div]
    nlinarith

lemma s4_step (κ : ℝ) (hκ : 4 ≤ κ) (hs : List ℝ) (hh : ∀ h ∈ hs, 0 ≤ h ∧ h < κ) (b ℓ D : ℝ)
    (hb : 0 < b) (hℓ : 0 ≤ ℓ) (hD : 0 < D) (hsum : hs.sum / κ ≤ 1 / 4)
    (hq : hs.sum / κ * (ℓ / D) ≤ 1 / 4) :
    0 < etaGap κ hs ℓ D ∧ 0 ≤ (repairStep κ hs b ℓ D).1 ∧ 0 < (repairStep κ hs b ℓ D).2 ∧
    3 / 64 * (b / (2 + hs.sum)) ≤ (repairStep κ hs b ℓ D).2 / D ∧
    (repairStep κ hs b ℓ D).1 / (repairStep κ hs b ℓ D).2 ≤ 2 * hs.sum / b := by
  have hκ0 : 0 < κ := by linarith
  have hs0 : 0 ≤ hs.sum := List.sum_nonneg (fun x hx => (hh x hx).1)
  obtain ⟨c1, c2, c3⟩ := s4_chi κ hκ0 hs hh
  have hr : 0 ≤ ℓ / D := by positivity
  have hη : 1 / 2 ≤ etaGap κ hs ℓ D := by
    unfold etaGap
    have : (1 - chiGap κ hs) * (ℓ / D) ≤ hs.sum / κ * (ℓ / D) :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    have e : (1 - chiGap κ hs) * ℓ / D = (1 - chiGap κ hs) * (ℓ / D) := by ring
    rw [e]; linarith
  set χ := chiGap κ hs with hχ
  set η := etaGap κ hs ℓ D with hηe
  set s := hs.sum
  have hk1 : (κ - 1) * (1 - χ) ≤ s := by
    have : (κ - 1) * (1 - χ) ≤ κ * (s / κ) := by nlinarith
    rwa [mul_div_cancel₀ _ hκ0.ne'] at this
  have hk0 : 0 ≤ (κ - 1) * (1 - χ) := mul_nonneg (by linarith) (by linarith)
  have hk2 : 3 / 4 ≤ 1 - 1 / κ := by
    have : 1 / κ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκ
    linarith
  have hη0 : 0 < η := by linarith
  have hδ : deltaH κ hs ℓ D = D * η / (2 + (κ - 1) * (1 - χ)) := rfl
  have hδ0 : 0 < deltaH κ hs ℓ D := by rw [hδ]; positivity
  have h2 : (repairStep κ hs b ℓ D).2 =
      D * ((1 - 1 / κ) * b * χ * η / (2 * (2 + (κ - 1) * (1 - χ)))) := rfl
  have h1 : (repairStep κ hs b ℓ D).1 = (κ - 1) * (1 - χ) * deltaH κ hs ℓ D / 2 := rfl
  have hk3 : 0 < 1 - 1 / κ := by linarith
  have h2p : 0 < (repairStep κ hs b ℓ D).2 := by rw [h2]; positivity
  refine ⟨hη0, by rw [h1]; positivity, h2p, ?_, ?_⟩
  · rw [h2, mul_div_cancel_left₀ _ hD.ne']
    have e : 3 / 64 * (b / (2 + s)) = 3 / 32 * b / (2 * (2 + s)) := by field_simp; ring
    rw [e]
    apply div_le_div₀ (by positivity)
    · have a1 : 3 / 4 * (3 / 4) ≤ (1 - 1 / κ) * χ :=
        mul_le_mul hk2 (by linarith) (by norm_num) hk3.le
      have a2 : 3 / 4 * (3 / 4) * (1 / 2) ≤ (1 - 1 / κ) * χ * η :=
        mul_le_mul a1 hη (by norm_num) (by positivity)
      calc 3 / 32 * b ≤ (1 - 1 / κ) * χ * η * b := by nlinarith
        _ = _ := by ring
    · positivity
    · linarith
  · rw [div_le_div_iff₀ h2p hb, h1, h2, hδ]
    set K := 2 + (κ - 1) * (1 - χ) with hK
    have hK0 : 0 < K := by positivity
    have e1 : (κ - 1) * (1 - χ) * (D * η / K) / 2 * b = (D * η * b / (2 * K)) * ((κ - 1) * (1 - χ)) := by
      field_simp
    have e2 : 2 * s * (D * ((1 - 1 / κ) * b * χ * η / (2 * K))) =
        (D * η * b / (2 * K)) * (s * (2 * ((1 - 1 / κ) * χ))) := by field_simp
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a1 : 3 / 4 * (3 / 4) ≤ (1 - 1 / κ) * χ :=
      mul_le_mul hk2 (by linarith) (by norm_num) hk3.le
    nlinarith

lemma s4_list_sum (h : ℕ → ℝ) (a n : ℕ) :
    ((List.range' a n).map h).sum = ∑ i ∈ Finset.Ico a (a + n), h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih, ← add_assoc,
      Finset.sum_Ico_succ_top (by omega)]
    simp

lemma s4_gap (h : ℕ → ℝ) (ts : List ℕ) (i : ℕ) (hlt : ckpt ts (i - 1) < ckpt ts i) :
    (gapList h ts i).sum = ∑ j ∈ Finset.Ioo (ckpt ts (i - 1)) (ckpt ts i), h j := by
  unfold gapList
  rw [s4_list_sum]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Ioo]
  omega

lemma s4_gap_mem (h : ℕ → ℝ) (ts : List ℕ) (i : ℕ) (x : ℝ) (hx : x ∈ gapList h ts i) :
    ∃ j, ckpt ts (i - 1) < j ∧ j < ckpt ts i ∧ x = h j := by
  unfold gapList at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range'_1] at hj
  exact ⟨j, by omega, by omega, rfl⟩

set_option maxHeartbeats 1000000 in
theorem solution (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ ξ₀ c₀ : ℝ, 0 < ξ₀ ∧ ξ₀ < 1 ∧ 0 < c₀ ∧
      ∀ κ S₀ : ℝ, 4 ≤ κ → 1 ≤ S₀ → S₀ ≤ ξ₀ * κ / C₀ →
      ∀ (r : ℕ) (h : ℕ → ℝ), (∀ t ∈ Finset.Icc 1 r, 0 ≤ h t) →
        S₀ ≤ ∑ t ∈ Finset.Icc 1 r, h t → ∑ t ∈ Finset.Icc 1 r, h t ≤ C₀ * S₀ →
      ∀ ts : List ℕ, IsRepairSelection S₀ r h ts →
      ∀ ℓ₁ D₁ : ℝ, 0 ≤ ℓ₁ → 0 < D₁ → ℓ₁ / D₁ ≤ 32 * C₀ →
        (∀ i ∈ Finset.Icc 1 ts.length,
          0 < etaGap κ (gapList h ts i) (repairChain κ h ts ℓ₁ D₁ (i - 1)).1
            (repairChain κ h ts ℓ₁ D₁ (i - 1)).2 ∧
          0 < (repairChain κ h ts ℓ₁ D₁ i).2) ∧
        c₀ * ((r : ℝ) + 1) ^ (-4 : ℤ) ≤ (repairChain κ h ts ℓ₁ D₁ ts.length).2 / D₁ ∧
        (repairChain κ h ts ℓ₁ D₁ ts.length).1 / (repairChain κ h ts ℓ₁ D₁ ts.length).2 ≤
          32 * C₀ ∧
        ∑ t ∈ Finset.Icc (ckpt ts ts.length + 1) r, h t ≤ S₀ / 4 := by
  have hC0 : 0 < C₀ := by linarith
  refine ⟨1 / (200 * C₀), 1 / (100000000 * C₀), by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  intro κ S₀ hκ hS1 hSκ r h hh hS2 hS3 ts hts ℓ₁ D₁ hℓ hD hℓD
  have hκ0 : 0 < κ := by linarith
  have hS0 : 0 < S₀ := by linarith
  set S := ∑ t ∈ Finset.Icc 1 r, h t with hSdef
  -- `S ≤ κ / (200 C₀)`
  have hSκ' : 200 * C₀ * S ≤ κ := by
    rw [le_div_iff₀ hC0, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hSκ
    nlinarith
  have hSpos : 0 < S := by linarith
  -- subsums
  have hsub : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 r → 0 ≤ ∑ t ∈ A, h t ∧ ∑ t ∈ A, h t ≤ S :=
    fun A hA => ⟨Finset.sum_nonneg (fun t ht => hh t (hA ht)),
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun t ht _ => hh t ht)⟩
  have hhκ : ∀ t ∈ Finset.Icc 1 r, h t < κ := by
    intro t ht
    have := Finset.single_le_sum hh ht
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra hcon
    have : r = 0 := by omega
    rw [hSdef, this] at hSpos
    simp at hSpos
  have hr1' : (1:ℝ) ≤ r := by exact_mod_cast hr1
  -- the suffix
  have hj1 : 1 ≤ suffixStart S₀ r h := by
    apply Nat.le_findGreatest hr1
    linarith
  have htail : ∀ t, suffixStart S₀ r h ≤ t → ∑ x ∈ Finset.Icc (t + 1) r, h x ≤ S₀ / 4 := by
    intro t ht
    rcases Nat.lt_or_ge r (suffixStart S₀ r h + 1) with h1 | h1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have h2 := Nat.findGreatest_is_greatest (P := fun j => S₀ / 8 < ∑ t ∈ Finset.Icc j r, h t)
        (n := r) (k := suffixStart S₀ r h + 1) (Nat.lt_succ_self _) h1
      push Not at h2
      have h3 : ∑ x ∈ Finset.Icc (t + 1) r, h x ≤ ∑ x ∈ Finset.Icc (suffixStart S₀ r h + 1) r, h x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Icc_subset_Icc_left (by omega)
        · intro x hx _
          have := Finset.mem_Icc.1 hx
          exact hh x (Finset.mem_Icc.2 ⟨by omega, this.2⟩)
      linarith
  have hpow : ((r:ℝ) + 1) ^ (-4 : ℤ) = 1 / ((r:ℝ) + 1) ^ 4 := by
    rw [zpow_neg]; norm_cast; rw [one_div]
  rw [hpow]
  have hgapS : ∀ ts : List ℕ, ∀ i, ckpt ts (i - 1) < ckpt ts i → ckpt ts i ≤ r →
      0 ≤ (gapList h ts i).sum ∧ (gapList h ts i).sum ≤ S ∧
        ∀ x ∈ gapList h ts i, 0 ≤ x ∧ x < κ := by
    intro ts i h1 h2
    have hA : Finset.Ioo (ckpt ts (i - 1)) (ckpt ts i) ⊆ Finset.Icc 1 r := by
      intro x hx
      have := Finset.mem_Ioo.1 hx
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [s4_gap h ts i h1]
    refine ⟨(hsub _ hA).1, (hsub _ hA).2, fun x hx => ?_⟩
    obtain ⟨j, j1, j2, rfl⟩ := s4_gap_mem h ts i x hx
    have hj : j ∈ Finset.Icc 1 r := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    exact ⟨hh j hj, hhκ j hj⟩
  -- the first gap
  have hfirst : ∀ s, 0 ≤ s → s ≤ S → s / κ ≤ 1 / 4 ∧ s / κ * (ℓ₁ / D₁) ≤ 1 / 4 := by
    intro s hs0 hs
    have a1 : s / κ ≤ 1 / (200 * C₀) := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]; nlinarith
    have a2 : 1 / (200 * C₀) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨a1.trans a2, ?_⟩
    calc s / κ * (ℓ₁ / D₁) ≤ 1 / (200 * C₀) * (32 * C₀) :=
          mul_le_mul a1 hℓD (by positivity) (by positivity)
      _ = 32 / 200 := by field_simp
      _ ≤ 1 / 4 := by norm_num
  have hS3' : 2 + S ≤ 3 * C₀ * S₀ := by nlinarith
  rcases hts with ⟨_, t, rfl, ht1, ht2, ht3⟩ | ⟨_, t₁, t₂, rfl, h12, ht1, ht2, hb1, hb2, hs2⟩
  · have e1 : ckpt [t] 1 = t := by simp [ckpt]
    have e0 : ckpt [t] (1 - 1) = 0 := by simp [ckpt]
    obtain ⟨g1, g2, g3⟩ := hgapS [t] 1 (by rw [e0, e1]; omega) (by rw [e1]; exact ht2)
    set s := (gapList h [t] 1).sum with hs
    have hb : 0 < h t := by linarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := s4_step κ hκ (gapList h [t] 1) g3 (h t) ℓ₁ D₁ hb hℓ hD
      (hfirst s g1 g2).1 (hfirst s g1 g2).2
    have ec : repairChain κ h [t] ℓ₁ D₁ 1 = repairStep κ (gapList h [t] 1) (h t) ℓ₁ D₁ := by
      simp only [repairChain, zero_add, e1]
    simp only [List.length_singleton]
    rw [ec, e1]
    refine ⟨fun i hi => ?_, ?_, ?_, htail t ht1⟩
    · have : i = 1 := by have := Finset.mem_Icc.1 hi; omega
      subst this
      rw [ec]
      exact ⟨k1, k3⟩
    · refine le_trans ?_ k4
      rw [← hs]
      have a1 : 1 / (48 * C₀) ≤ h t / (2 + s) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have a2 : 1 / ((r:ℝ) + 1) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by linarith)
      calc 1 / (100000000 * C₀) * (1 / ((r:ℝ) + 1) ^ 4) ≤ 1 / (100000000 * C₀) * 1 :=
            mul_le_mul_of_nonneg_left a2 (by positivity)
        _ ≤ 3 / 64 * (1 / (48 * C₀)) := by
            rw [mul_one, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ _ := by linarith
    · refine k5.trans ?_
      rw [← hs, div_le_iff₀ hb]
      nlinarith
  · have e0 : ckpt [t₁, t₂] (1 - 1) = 0 := by simp [ckpt]
    have e1 : ckpt [t₁, t₂] 1 = t₁ := by simp [ckpt]
    have e1' : ckpt [t₁, t₂] (2 - 1) = t₁ := by simp [ckpt]
    have e2 : ckpt [t₁, t₂] 2 = t₂ := by simp [ckpt]
    obtain ⟨g1, g2, g3⟩ := hgapS [t₁, t₂] 1 (by rw [e0, e1]; omega) (by rw [e1]; omega)
    obtain ⟨g1', g2', g3'⟩ := hgapS [t₁, t₂] 2 (by rw [e1', e2]; omega) (by rw [e2]; omega)
    have hsg := s4_gap h [t₁, t₂] 2 (by rw [e1', e2]; omega)
    rw [e1', e2] at hsg
    rw [← hsg] at hs2
    set s := (gapList h [t₁, t₂] 1).sum with hs
    set s' := (gapList h [t₁, t₂] 2).sum with hs'
    have hB0 : 0 < S₀ / (64 * (r:ℝ) ^ 2) := by positivity
    have hb1' : 0 < h t₁ := by linarith
    have hb2' : 0 < h t₂ := by linarith
    obtain ⟨k1, k2, k3, k4, k5⟩ := s4_step κ hκ (gapList h [t₁, t₂] 1) g3 (h t₁) ℓ₁ D₁ hb1' hℓ hD
      (hfirst s g1 g2).1 (hfirst s g1 g2).2
    set st := repairStep κ (gapList h [t₁, t₂] 1) (h t₁) ℓ₁ D₁ with hst
    have hs2a : s' ≤ h t₁ := hs2.trans (min_le_left _ _)
    have hs2b : s' ≤ h t₂ := hs2.trans (min_le_right _ _)
    have hq2 : s' / κ * (st.1 / st.2) ≤ 1 / 4 := by
      rw [← hs] at k5
      calc s' / κ * (st.1 / st.2) ≤ h t₁ / κ * (2 * s / h t₁) :=
            mul_le_mul (div_le_div_of_nonneg_right hs2a hκ0.le) k5 (by positivity) (by positivity)
        _ = 2 * (s / κ) := by field_simp
        _ ≤ 1 / 4 := by
            have : s / κ ≤ 1 / 8 := by rw [div_le_div_iff₀ hκ0 (by norm_num)]; nlinarith
            linarith
    obtain ⟨m1, m2, m3, m4, m5⟩ := s4_step κ hκ (gapList h [t₁, t₂] 2) g3' (h t₂) st.1 st.2 hb2'
      k2 k3 (hfirst s' g1' g2').1 hq2
    have ec : repairChain κ h [t₁, t₂] ℓ₁ D₁ 1 = st := by
      simp only [repairChain, zero_add, e1]; rfl
    have ec2 : repairChain κ h [t₁, t₂] ℓ₁ D₁ 2 =
        repairStep κ (gapList h [t₁, t₂] 2) (h t₂) st.1 st.2 := by
      rw [← ec]; simp only [repairChain, zero_add, Nat.reduceAdd, e2, e1]
    set st2 := repairStep κ (gapList h [t₁, t₂] 2) (h t₂) st.1 st.2 with hst2
    have el : [t₁, t₂].length = 2 := rfl
    rw [el, ec2, e2]
    refine ⟨fun i hi => ?_, ?_, ?_, htail t₂ (by omega)⟩
    · have hi' := Finset.mem_Icc.1 hi
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [ec]; exact ⟨k1, k3⟩
      · rw [ec2]
        have : (2 - 1 : ℕ) = 1 := rfl
        rw [this, ec]
        exact ⟨m1, m3⟩
    · rw [← hs] at k4
      rw [← hs'] at m4
      have hr2 : (1:ℝ) ≤ (r:ℝ) ^ 2 := one_le_pow₀ hr1'
      have a1 : 1 / (192 * C₀ * (r:ℝ) ^ 2) ≤ h t₁ / (2 + s) := by
        rw [div_le_iff₀ (by positivity)] at hb1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have b1 : 1 * (2 + s) ≤ 3 * C₀ * S₀ := by linarith
        have b2 : 3 * C₀ * S₀ ≤ 3 * C₀ * (h t₁ * (64 * (r:ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
        calc _ ≤ _ := b1.trans b2
          _ = _ := by ring
      have a2 : 1 / (129 * (r:ℝ) ^ 2) ≤ h t₂ / (2 + s') := by
        rw [div_le_iff₀ (by positivity)] at hb2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : h t₂ ≤ h t₂ * (r:ℝ) ^ 2 := le_mul_of_one_le_right hb2'.le hr2
        linarith
      have a3 : 3 / 64 * (1 / (192 * C₀ * (r:ℝ) ^ 2)) ≤ st.2 / D₁ := by linarith
      have a4 : 3 / 64 * (1 / (129 * (r:ℝ) ^ 2)) ≤ st2.2 / st.2 := by linarith
      have e5 : st2.2 / D₁ = st.2 / D₁ * (st2.2 / st.2) := by field_simp
      rw [e5]
      refine le_trans ?_ (mul_le_mul a3 a4 (by positivity) (by positivity))
      have e6 : 3 / 64 * (1 / (192 * C₀ * (r:ℝ) ^ 2)) * (3 / 64 * (1 / (129 * (r:ℝ) ^ 2))) =
          9 / (101449728 * C₀ * (r:ℝ) ^ 4) := by field_simp; norm_num
      rw [e6, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have e7 : (r:ℝ) ^ 4 ≤ ((r:ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      have e8 : 0 < (r:ℝ) ^ 4 := by positivity
      have e9 := mul_le_mul_of_nonneg_left e7 hC0.le
      have e10 : 0 < C₀ * ((r:ℝ) + 1) ^ 4 := by positivity
      generalize ((r:ℝ) + 1) ^ 4 = Q at e9 e10 ⊢
      linarith
    · refine m5.trans ?_
      rw [← hs', div_le_iff₀ hb2']
      have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C₀ by linarith) hb2'.le
      linarith
