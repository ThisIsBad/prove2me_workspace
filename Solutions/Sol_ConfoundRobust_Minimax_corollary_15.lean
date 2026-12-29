import Mathlib
import Definitions.Def_ConfoundRobust_Minimax_Setting

open MeasureTheory

open MeasureTheory

namespace Gc5D

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem one_mgf_le {B : Set Ω} (hB : MeasurableSet B) (σ : ℝ) (hσ : |σ| ≤ 1) :
    ∫ z, Real.exp (σ * (B.indicator (fun _ => (1:ℝ)) z - μ.real B)) ∂μ ≤
      Real.exp (μ.real B * σ ^ 2) := by
  set q := μ.real B with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hfun : (fun z => Real.exp (σ * (B.indicator (fun _ => (1:ℝ)) z - q))) =
      fun z => Real.exp (-(σ * q)) +
        B.indicator (fun _ => Real.exp (σ * (1 - q)) - Real.exp (-(σ * q))) z := by
    funext z
    by_cases hz : z ∈ B
    · simp only [Set.indicator_of_mem hz]; ring_nf
    · simp only [Set.indicator_of_notMem hz]; ring_nf
  rw [hfun, integral_add (integrable_const _) ((integrable_const _).indicator hB),
    integral_const, integral_indicator_const _ hB]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [← hq]
  have h1 : Real.exp (σ * (1 - q)) = Real.exp σ * Real.exp (-(σ * q)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]
  have h2 : Real.exp (-(σ * q)) + q * (Real.exp σ * Real.exp (-(σ * q)) - Real.exp (-(σ * q))) =
      Real.exp (-(σ * q)) * (q * (Real.exp σ - 1) + 1) := by ring
  rw [h2]
  have h3 : q * (Real.exp σ - 1) + 1 ≤ Real.exp (q * (Real.exp σ - 1)) := Real.add_one_le_exp _
  have h4 : Real.exp σ - 1 - σ ≤ σ ^ 2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hσ)
  calc Real.exp (-(σ * q)) * (q * (Real.exp σ - 1) + 1)
      ≤ Real.exp (-(σ * q)) * Real.exp (q * (Real.exp σ - 1)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (q * (Real.exp σ - 1 - σ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (q * σ ^ 2) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hq0)

theorem cnt_meas {n : ℕ} {B : Set Ω} (hB : MeasurableSet B) :
    Measurable (fun ω : Fin n → Ω => ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j)) :=
  Finset.measurable_sum _ (fun j _ => (measurable_const.indicator hB).comp (measurable_pi_apply j))

theorem cnt_bounds {n : ℕ} (B : Set Ω) (ω : Fin n → Ω) :
    0 ≤ ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) ∧ ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) ≤ n := by
  constructor
  · exact Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · calc ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) ≤ ∑ _j : Fin n, (1:ℝ) :=
          Finset.sum_le_sum (fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans
            (by simp))
      _ = n := by simp

theorem sum_mgf_le {n : ℕ} {B : Set Ω} (hB : MeasurableSet B) (σ : ℝ) (hσ : |σ| ≤ 1) :
    ∫ ω, Real.exp (σ * (∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) - n * μ.real B))
      ∂(Measure.pi (fun _ : Fin n => μ)) ≤ Real.exp (n * μ.real B * σ ^ 2) := by
  have hfun : (fun ω : Fin n → Ω => Real.exp (σ * (∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) -
      n * μ.real B))) = fun ω => ∏ j : Fin n,
        Real.exp (σ * (B.indicator (fun _ => (1:ℝ)) (ω j) - μ.real B)) := by
    funext ω
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hprod := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ)
    (fun (_ : Fin n) (z : Ω) => Real.exp (σ * (B.indicator (fun _ => (1:ℝ)) z - μ.real B)))
  rw [hfun, hprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∫ z, Real.exp (σ * (B.indicator (fun _ => (1:ℝ)) z - μ.real B)) ∂μ) ^ n
      ≤ (Real.exp (μ.real B * σ ^ 2)) ^ n :=
        pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) (one_mgf_le μ hB σ hσ) n
    _ = Real.exp (n * μ.real B * σ ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf

theorem markov_side {n : ℕ} {B : Set Ω} (hB : MeasurableSet B) (σ : ℝ) (hσ : |σ| ≤ 1) (a : ℝ) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {ω | a ≤ σ * (∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) - n * μ.real B)} ≤
      Real.exp (n * μ.real B * σ ^ 2 - a) := by
  set P := Measure.pi (fun _ : Fin n => μ)
  set S := fun ω : Fin n → Ω => ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j)
  have hSm : Measurable S := cnt_meas hB
  have hfm : Measurable (fun ω => Real.exp (σ * (S ω - n * μ.real B))) :=
    Real.measurable_exp.comp ((hSm.sub_const _).const_mul σ)
  have hbd : ∀ ω, |σ * (S ω - n * μ.real B)| ≤ 2 * n := by
    intro ω
    have h1 := cnt_bounds B ω
    have hq0 : 0 ≤ μ.real B := measureReal_nonneg
    have hq1 : μ.real B ≤ 1 := measureReal_le_one
    rw [abs_mul]
    have : |S ω - n * μ.real B| ≤ 2 * n := by
      rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2]
    calc |σ| * |S ω - n * μ.real B| ≤ 1 * (2 * n) := by gcongr
      _ = 2 * n := one_mul _
  have hint : Integrable (fun ω => Real.exp (σ * (S ω - n * μ.real B))) P := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (Real.exp (2 * n)) ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hbd ω))
  have hsub : {ω | a ≤ σ * (S ω - n * μ.real B)} ⊆
      {ω | Real.exp a ≤ Real.exp (σ * (S ω - n * μ.real B))} := by
    intro ω hω; exact Real.exp_le_exp.2 hω
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => (Real.exp_pos (σ * (S ω - n * μ.real B))).le)) hint
    (Real.exp a)
  have hle := (measureReal_mono hsub).trans
    ((le_div_iff₀' (Real.exp_pos a)).2 (hM.trans (sum_mgf_le μ hB σ hσ)))
  calc P.real {ω | a ≤ σ * (S ω - n * μ.real B)} ≤ Real.exp (n * μ.real B * σ ^ 2) / Real.exp a := hle
    _ = Real.exp (n * μ.real B * σ ^ 2 - a) := by rw [Real.exp_sub]

/-- Bernstein-type tail bound for the empirical frequency of a measurable set. -/
theorem tail {B : Set Ω} (hB : MeasurableSet B) (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    Measure.pi (fun _ : Fin n => μ) {ω | 2 * Real.sqrt (μ.real B * x / n) + 2 * x / n <
      |(n : ℝ)⁻¹ * ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j) - μ.real B|} ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  set P := Measure.pi (fun _ : Fin n => μ)
  set q := μ.real B with hq
  set S := fun ω : Fin n → Ω => ∑ j, B.indicator (fun _ => (1:ℝ)) (ω j)
  set η := 2 * Real.sqrt (q * x / n) + 2 * x / n with hη
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := measureReal_nonneg
  -- choice of the exponent
  obtain ⟨s, hs0, hs1, hexp⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ n * q * s ^ 2 - s * (n * η) ≤ -x := by
    have hnη : 2 * x ≤ n * η := by
      have : 0 ≤ n * (2 * Real.sqrt (q * x / n)) := by positivity
      rw [hη, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hnr.ne']
      linarith
    by_cases hc : n * q ≤ x
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      nlinarith
    · push Not at hc
      have hq : 0 < q := by
        by_contra h; push Not at h
        have : q = 0 := le_antisymm h hq0
        rw [this, mul_zero] at hc; linarith
      have hnq : 0 < n * q := by positivity
      refine ⟨Real.sqrt (x / (n * q)), Real.sqrt_nonneg _, ?_, ?_⟩
      · rw [Real.sqrt_le_one]; rw [div_le_one hnq]; exact hc.le
      · have hs2 : Real.sqrt (x / (n * q)) ^ 2 = x / (n * q) := Real.sq_sqrt (by positivity)
        have hprod : Real.sqrt (x / (n * q)) * Real.sqrt (q * x / n) = x / n := by
          rw [← Real.sqrt_mul (by positivity)]
          have : x / (n * q) * (q * x / n) = (x / n) ^ 2 := by field_simp
          rw [this, Real.sqrt_sq (by positivity)]
        have h1 : n * q * Real.sqrt (x / (n * q)) ^ 2 = x := by
          rw [hs2]; field_simp
        have h2 : Real.sqrt (x / (n * q)) * (n * η) ≥ 2 * x := by
          rw [hη]
          have : Real.sqrt (x / (n * q)) * (n * (2 * Real.sqrt (q * x / n) + 2 * x / n)) =
              2 * n * (Real.sqrt (x / (n * q)) * Real.sqrt (q * x / n)) +
                Real.sqrt (x / (n * q)) * (2 * x) := by
            field_simp
          rw [this, hprod]
          have : 0 ≤ Real.sqrt (x / (n * q)) * (2 * x) := by positivity
          field_simp
          linarith
        linarith
  have hsub : {ω | η < |(n : ℝ)⁻¹ * S ω - q|} ⊆
      {ω | s * (n * η) ≤ s * (S ω - n * q)} ∪ {ω | s * (n * η) ≤ (-s) * (S ω - n * q)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases lt_abs.1 hω with h | h
    · left
      simp only [Set.mem_ofPred_eq]
      apply mul_le_mul_of_nonneg_left _ hs0
      have : η * n < ((n : ℝ)⁻¹ * S ω - q) * n := mul_lt_mul_of_pos_right h hnr
      rw [sub_mul, mul_comm ((n:ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hnr.ne', mul_one] at this
      linarith
    · right
      simp only [Set.mem_ofPred_eq]
      rw [neg_mul, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hs0
      have : η * n < (-((n : ℝ)⁻¹ * S ω - q)) * n := mul_lt_mul_of_pos_right h hnr
      rw [neg_sub, sub_mul, mul_comm ((n:ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hnr.ne', mul_one] at this
      linarith
  have hA1 := markov_side μ (n := n) hB s (by rw [abs_of_nonneg hs0]; exact hs1) (s * (n * η))
  have hA2 := markov_side μ (n := n) hB (-s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1)
    (s * (n * η))
  rw [neg_sq] at hA2
  have he : Real.exp (n * q * s ^ 2 - s * (n * η)) ≤ Real.exp (-x) := Real.exp_le_exp.2 hexp
  calc P {ω | η < |(n : ℝ)⁻¹ * S ω - q|}
      ≤ P ({ω | s * (n * η) ≤ s * (S ω - n * q)} ∪ {ω | s * (n * η) ≤ (-s) * (S ω - n * q)}) :=
        measure_mono hsub
    _ ≤ P {ω | s * (n * η) ≤ s * (S ω - n * q)} + P {ω | s * (n * η) ≤ (-s) * (S ω - n * q)} :=
        measure_union_le _ _
    _ = ENNReal.ofReal (P.real {ω | s * (n * η) ≤ s * (S ω - n * q)}) +
          ENNReal.ofReal (P.real {ω | s * (n * η) ≤ (-s) * (S ω - n * q)}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) := by
        gcongr
        · exact hA1.trans he
        · exact hA2.trans he
    _ = ENNReal.ofReal (2 * Real.exp (-x)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

end Tail

end Gc5D

open MeasureTheory Set Filter Topology

namespace Gc5D

section UpSets

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def Wset (α : ℝ) : Set ℝ := {σ | ν.real (Ioi σ) < α}

def Vset (β : ℝ) : Set ℝ := {σ | ν.real (Ici σ) ≤ β}

theorem W_upper (α : ℝ) : IsUpperSet (Wset ν α) := by
  intro a b hab ha
  exact lt_of_le_of_lt (measureReal_mono (Ioi_subset_Ioi hab)) ha

theorem V_upper (β : ℝ) : IsUpperSet (Vset ν β) := by
  intro a b hab ha
  exact le_trans (measureReal_mono (Ici_subset_Ici.2 hab)) ha

theorem upper_meas {U : Set ℝ} (hU : IsUpperSet U) : MeasurableSet U :=
  hU.ordConnected.measurableSet

theorem upper_sub_Ioi {U : Set ℝ} (hU : IsUpperSet U) {σ : ℝ} (hσ : σ ∉ U) : U ⊆ Ioi σ := by
  intro τ hτ
  by_contra h
  have h' : τ ≤ σ := not_lt.1 h
  exact hσ (hU h' hτ)

theorem W_sub {U : Set ℝ} (hU : IsUpperSet U) {α : ℝ} (h : α ≤ ν.real U) : Wset ν α ⊆ U := by
  intro σ hσ
  by_contra hn
  have := measureReal_mono (μ := ν) (upper_sub_Ioi hU hn)
  have hσ' : ν.real (Ioi σ) < α := hσ
  linarith

theorem sub_W {U : Set ℝ} (hU : IsUpperSet U) {α : ℝ} (h : ν.real U < α) : U ⊆ Wset ν α := by
  intro σ hσ
  have : Ioi σ ⊆ U := fun τ hτ => hU (le_of_lt hτ) hσ
  exact lt_of_le_of_lt (measureReal_mono this) h

theorem sub_V {U : Set ℝ} (hU : IsUpperSet U) {β : ℝ} (h : ν.real U ≤ β) : U ⊆ Vset ν β := by
  intro σ hσ
  have : Ici σ ⊆ U := fun τ hτ => hU hτ hσ
  exact le_trans (measureReal_mono this) h

theorem W_mono {α α' : ℝ} (h : α ≤ α') : Wset ν α ⊆ Wset ν α' :=
  fun _ hσ => lt_of_lt_of_le hσ h

theorem W_zero : Wset ν 0 = ∅ := by
  ext σ
  simp only [mem_empty_iff_false, iff_false]
  intro h
  have h' : ν.real (Ioi σ) < 0 := h
  linarith [measureReal_nonneg (μ := ν) (s := Ioi σ)]

theorem W_ge {α : ℝ} (hα : α ≤ 1) : α ≤ ν.real (Wset ν α) := by
  by_cases hall : Wset ν α = univ
  · rw [hall, probReal_univ]; exact hα
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 ∉ Wset ν α := by
    by_contra h; push Not at h; exact hall (eq_univ_of_forall h)
  by_cases hne : (Wset ν α).Nonempty
  · have hbdd : BddBelow (Wset ν α) :=
      ⟨σ0, fun τ hτ => (upper_sub_Ioi (W_upper ν α) hσ0 hτ).le⟩
    have hIoi : Ioi (sInf (Wset ν α)) ⊆ Wset ν α := by
      intro τ hτ
      obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne hτ
      exact W_upper ν α hlt.le hs
    by_cases hc : sInf (Wset ν α) ∈ Wset ν α
    · set c := sInf (Wset ν α) with hcdef
      have hIci : Ici c ⊆ Wset ν α := fun τ hτ => W_upper ν α hτ hc
      have hlow : ∀ σ < c, α ≤ ν.real (Ioi σ) := by
        intro σ hσ
        by_contra h; push Not at h
        exact absurd (csInf_le hbdd (show σ ∈ Wset ν α from h)) (not_le.2 hσ)
      have hlim : Tendsto (fun k : ℕ => ν (Ioi (c - 1 / ((k:ℝ) + 1)))) atTop
          (𝓝 (ν (⋂ k : ℕ, Ioi (c - 1 / ((k:ℝ) + 1))))) := by
        apply tendsto_measure_iInter_atTop
        · intro k; exact measurableSet_Ioi.nullMeasurableSet
        · intro k l hkl
          apply Ioi_subset_Ioi
          have : (k:ℝ) ≤ l := by exact_mod_cast hkl
          have : 1 / ((l:ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        · exact ⟨0, measure_ne_top _ _⟩
      have hinter : (⋂ k : ℕ, Ioi (c - 1 / ((k:ℝ) + 1))) = Ici c := by
        ext τ
        simp only [mem_iInter, mem_Ioi, mem_Ici]
        constructor
        · intro h
          by_contra hτ; push Not at hτ
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hτ)
          have := h k; linarith
        · intro h k
          have : 0 < 1 / ((k:ℝ) + 1) := by positivity
          linarith
      rw [hinter] at hlim
      have hge : ENNReal.ofReal α ≤ ν (Ici c) := by
        apply ge_of_tendsto' hlim
        intro k
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hlow _ (by
          have : 0 < 1 / ((k:ℝ) + 1) := by positivity
          linarith))
      have : α ≤ ν.real (Ici c) := by
        rw [measureReal_def]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hge
      exact this.trans (measureReal_mono hIci)
    · have : α ≤ ν.real (Ioi (sInf (Wset ν α))) := by
        by_contra h; push Not at h; exact hc h
      exact this.trans (measureReal_mono hIoi)
  · have hS : Wset ν α = ∅ := not_nonempty_iff_eq_empty.1 hne
    have hall' : ∀ σ : ℝ, α ≤ ν.real (Ioi σ) := by
      intro σ; by_contra h; push Not at h
      exact hne ⟨σ, h⟩
    have hlim : Tendsto (fun k : ℕ => ν (Ioi (k:ℝ))) atTop (𝓝 (ν (⋂ k : ℕ, Ioi (k:ℝ)))) := by
      apply tendsto_measure_iInter_atTop
      · intro k; exact measurableSet_Ioi.nullMeasurableSet
      · intro k l hkl; exact Ioi_subset_Ioi (by exact_mod_cast hkl)
      · exact ⟨0, measure_ne_top _ _⟩
    have hinter : (⋂ k : ℕ, Ioi (k:ℝ)) = ∅ := by
      ext τ
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      obtain ⟨k, hk⟩ := exists_nat_ge τ
      exact ⟨k, hk⟩
    rw [hinter, measure_empty] at hlim
    have hle : ENNReal.ofReal α ≤ 0 := by
      apply ge_of_tendsto' hlim
      intro k
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hall' _)
    rw [hS, measureReal_empty]
    exact ENNReal.ofReal_eq_zero.1 (le_antisymm hle bot_le)

theorem V_le {β : ℝ} (hβ : 0 ≤ β) : ν.real (Vset ν β) ≤ β := by
  by_cases hne : (Vset ν β).Nonempty
  · by_cases hbdd : BddBelow (Vset ν β)
    · by_cases hc : sInf (Vset ν β) ∈ Vset ν β
      · have hsub : Vset ν β ⊆ Ici (sInf (Vset ν β)) := fun τ hτ => csInf_le hbdd hτ
        exact (measureReal_mono hsub).trans hc
      · set c := sInf (Vset ν β) with hcdef
        have hsub : Vset ν β ⊆ Ioi c := fun τ hτ =>
          lt_of_le_of_ne (csInf_le hbdd hτ) (fun h => hc (by rw [hcdef, h]; exact hτ))
        have hmem : ∀ k : ℕ, c + 1 / ((k:ℝ) + 1) ∈ Vset ν β := by
          intro k
          have : c < c + 1 / ((k:ℝ) + 1) := by
            have : 0 < 1 / ((k:ℝ) + 1) := by positivity
            linarith
          obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hne this
          exact V_upper ν β hlt.le hs
        have hlim : Tendsto (fun k : ℕ => ν (Ici (c + 1 / ((k:ℝ) + 1)))) atTop
            (𝓝 (ν (⋃ k : ℕ, Ici (c + 1 / ((k:ℝ) + 1))))) := by
          apply tendsto_measure_iUnion_atTop
          intro k l hkl
          apply Ici_subset_Ici.2
          have : (k:ℝ) ≤ l := by exact_mod_cast hkl
          have : 1 / ((l:ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        have hunion : (⋃ k : ℕ, Ici (c + 1 / ((k:ℝ) + 1))) = Ioi c := by
          ext τ
          simp only [mem_iUnion, mem_Ici, mem_Ioi]
          constructor
          · rintro ⟨k, hk⟩
            have : 0 < 1 / ((k:ℝ) + 1) := by positivity
            linarith
          · intro h
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
            exact ⟨k, by linarith⟩
        rw [hunion] at hlim
        have hle : ν (Ioi c) ≤ ENNReal.ofReal β := by
          apply le_of_tendsto' hlim
          intro k
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hmem k)
        have : ν.real (Ioi c) ≤ β := by
          rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hβ hle
        exact (measureReal_mono hsub).trans this
    · have hS : Vset ν β = univ := by
        apply eq_univ_of_forall
        intro τ
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨s, hs, hlt⟩ := hbdd τ
        exact V_upper ν β hlt.le hs
      have hmem : ∀ k : ℕ, -(k:ℝ) ∈ Vset ν β := fun k => by rw [hS]; exact mem_univ _
      have hlim : Tendsto (fun k : ℕ => ν (Ici (-(k:ℝ)))) atTop
          (𝓝 (ν (⋃ k : ℕ, Ici (-(k:ℝ))))) := by
        apply tendsto_measure_iUnion_atTop
        intro k l hkl
        apply Ici_subset_Ici.2
        have : (k:ℝ) ≤ l := by exact_mod_cast hkl
        linarith
      have hunion : (⋃ k : ℕ, Ici (-(k:ℝ))) = univ := by
        apply eq_univ_of_forall
        intro τ
        simp only [mem_iUnion, mem_Ici]
        obtain ⟨k, hk⟩ := exists_nat_ge (-τ)
        exact ⟨k, by linarith⟩
      rw [hunion] at hlim
      have hle : ν univ ≤ ENNReal.ofReal β := by
        apply le_of_tendsto' hlim
        intro k
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hmem k)
      rw [hS, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hβ hle
  · rw [not_nonempty_iff_eq_empty.1 hne, measureReal_empty]; exact hβ

end UpSets

section Reduce

/-- step-function approximation of a monotone `u : ℝ → [0,1]` -/
theorem count_floor (N : ℕ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∑ j ∈ Finset.range N, (if ((j:ℝ) + 1) / N ≤ y then (1:ℝ) else 0) = ⌊(N:ℝ) * y⌋₊ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range N).filter (fun j : ℕ => ((j:ℝ) + 1) / N ≤ y) = Finset.range ⌊(N:ℝ) * y⌋₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have hfl : ⌊(N:ℝ) * y⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
    constructor
    · rintro ⟨_, h⟩
      rw [div_le_iff₀ hNr] at h
      have : j + 1 ≤ ⌊(N:ℝ) * y⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    · intro h
      refine ⟨lt_of_lt_of_le h hfl, ?_⟩
      rw [div_le_iff₀ hNr]
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ ⌊(N:ℝ) * y⌋₊ := by exact_mod_cast h
      have h3 : (⌊(N:ℝ) * y⌋₊ : ℝ) ≤ N * y := Nat.floor_le (by positivity)
      push_cast at h2
      linarith
  rw [this, Finset.card_range]

end Reduce


section Chain

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def Dset (k i : ℕ) : Set ℝ :=
  Wset ν ((i : ℝ) / (32:ℝ) ^ (k+1)) \ Wset ν (((i / 32 : ℕ) : ℝ) / (32:ℝ) ^ k)

def Fset (K i : ℕ) : Set ℝ :=
  Vset ν (((i : ℝ) + 1) / (32:ℝ) ^ K) \ Wset ν ((i : ℝ) / (32:ℝ) ^ K)

theorem W_meas (α : ℝ) : MeasurableSet (Wset ν α) := upper_meas (W_upper ν α)

theorem V_meas (β : ℝ) : MeasurableSet (Vset ν β) := upper_meas (V_upper ν β)

theorem chain (Pn : Set ℝ → ℝ) (hP0 : ∀ S, 0 ≤ Pn S) (hP1 : ∀ S S', S ⊆ S' → Pn S ≤ Pn S')
    (hP2 : ∀ S S', S ⊆ S' → Pn S' = Pn S + Pn (S' \ S)) (hPu : Pn univ = 1)
    (K : ℕ) (e0 : ℝ) (h : ℕ → ℝ → ℝ) (hF : ℝ → ℝ)
    (hmono : ∀ k q q', q ≤ q' → h k q ≤ h k q') (hFmono : ∀ q q', q ≤ q' → hF q ≤ hF q')
    (H0 : |Pn (Wset ν 1)ᶜ - ν.real (Wset ν 1)ᶜ| ≤ e0)
    (Hk : ∀ k < K, ∀ i ≤ 32 ^ (k+1),
      |Pn (Dset ν k i) - ν.real (Dset ν k i)| ≤ h k (ν.real (Dset ν k i)))
    (HF : ∀ i ≤ 32 ^ K, |Pn (Fset ν K i) - ν.real (Fset ν K i)| ≤ hF (ν.real (Fset ν K i)))
    (U : Set ℝ) (hU : IsUpperSet U) :
    |Pn U - ν.real U| ≤ e0 + ∑ k ∈ Finset.range K, h k ((1/32:ℝ) ^ k) + (1/32:ℝ) ^ K +
      hF ((1/32:ℝ) ^ K) := by
  have hUm : MeasurableSet U := upper_meas hU
  set a := ν.real U with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hPe : Pn ∅ = 0 := by
    have := hP2 ∅ ∅ (subset_refl _)
    rw [sdiff_self] at this
    linarith
  have hpow : ∀ k, (0:ℝ) < (32:ℝ) ^ k := fun k => by positivity
  obtain ⟨ii, hiidef⟩ : ∃ ii : ℕ → ℕ, ii = fun k => ⌊(32:ℝ) ^ k * a⌋₊ := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k => (ii k : ℝ) / (32:ℝ) ^ k := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → Set ℝ, L = fun k => Wset ν (α k) := ⟨_, rfl⟩
  have hfl : ∀ k, (ii k : ℝ) ≤ (32:ℝ) ^ k * a := fun k => by
    rw [hiidef]; exact Nat.floor_le (by positivity)
  have hfl2 : ∀ k, (32:ℝ) ^ k * a < (ii k : ℝ) + 1 := fun k => by
    rw [hiidef]; exact Nat.lt_floor_add_one _
  have hii_le : ∀ k, ii k ≤ 32 ^ k := fun k => by
    rw [hiidef]; apply Nat.floor_le_of_le; push_cast; nlinarith [hpow k]
  have hα_le : ∀ k, α k ≤ a := by
    intro k
    rw [hαdef]; dsimp only
    rw [div_le_iff₀ (hpow k)]
    linarith [hfl k]
  have hα_gt : ∀ k, a < α k + (1/32:ℝ) ^ k := by
    intro k
    rw [hαdef]; dsimp only
    rw [one_div_pow, ← add_div, lt_div_iff₀ (hpow k)]
    linarith [hfl2 k]
  have hL_sub : ∀ k, L k ⊆ U := fun k => by rw [hLdef]; exact W_sub ν hU (hα_le k)
  have hL_ge : ∀ k, α k ≤ ν.real (L k) := fun k => by
    rw [hLdef]; exact W_ge ν ((hα_le k).trans ha1)
  have hL_le : ∀ k, ν.real (L k) ≤ a := fun k => measureReal_mono (hL_sub k)
  have hL_meas : ∀ k, MeasurableSet (L k) := fun k => by rw [hLdef]; exact W_meas ν _
  have hii : ∀ k, ii k = ii (k+1) / 32 := by
    intro k
    rw [hiidef]
    dsimp only
    rw [← Nat.floor_div_natCast]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  have hL_mono : ∀ k, L k ⊆ L (k+1) := by
    intro k
    rw [hLdef]
    apply W_mono
    rw [hαdef]
    dsimp only
    rw [hii k]
    have h1 : ((ii (k+1) / 32 : ℕ) : ℝ) * 32 ≤ ii (k+1) := by exact_mod_cast Nat.div_mul_le_self _ _
    rw [div_le_div_iff₀ (hpow k) (hpow (k+1)), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h1 (hpow k).le]
  have hDeq : ∀ k, L (k+1) \ L k = Dset ν k (ii (k+1)) := by
    intro k
    rw [hLdef, hαdef]
    dsimp only
    rw [hii k]
    rfl
  have hDmass : ∀ k, ν.real (Dset ν k (ii (k+1))) ≤ (1/32:ℝ) ^ k := by
    intro k
    rw [← hDeq k, measureReal_sdiff (hL_mono k) (hL_meas k)]
    linarith [hL_le (k+1), hL_ge k, hα_gt k]
  have hdstep : ∀ k, Pn (L (k+1)) - ν.real (L (k+1)) =
      (Pn (L k) - ν.real (L k)) + (Pn (Dset ν k (ii (k+1))) - ν.real (Dset ν k (ii (k+1)))) := by
    intro k
    rw [← hDeq k, hP2 _ _ (hL_mono k), measureReal_sdiff (hL_mono k) (hL_meas k)]
    ring
  have htel : ∀ K', Pn (L K') - ν.real (L K') = (Pn (L 0) - ν.real (L 0)) +
      ∑ k ∈ Finset.range K', (Pn (Dset ν k (ii (k+1))) - ν.real (Dset ν k (ii (k+1)))) := by
    intro K'
    induction K' with
    | zero => simp
    | succ K' ih => rw [Finset.sum_range_succ, hdstep, ih]; ring
  have he0 : 0 ≤ e0 := (abs_nonneg _).trans H0
  have hL0 : |Pn (L 0) - ν.real (L 0)| ≤ e0 := by
    by_cases ha' : a < 1
    · have h0 : ii 0 = 0 := by
        rw [hiidef]; dsimp only; rw [pow_zero, one_mul]; exact Nat.floor_eq_zero.2 ha'
      have : L 0 = ∅ := by
        rw [hLdef, hαdef]; dsimp only; rw [h0]; simp only [Nat.cast_zero, zero_div]
        exact W_zero ν
      rw [this, hPe, measureReal_empty, sub_zero, abs_zero]
      exact he0
    · have ha'' : a = 1 := le_antisymm ha1 (not_lt.1 ha')
      have h0 : ii 0 = 1 := by
        rw [hiidef]; dsimp only; rw [pow_zero, one_mul, ha'']; simp
      have hL0 : L 0 = Wset ν 1 := by
        rw [hLdef, hαdef]; dsimp only; rw [h0]; simp
      rw [hL0]
      have h1 := hP2 (Wset ν 1) univ (subset_univ _)
      rw [hPu, ← compl_eq_univ_sdiff] at h1
      have h2 := measureReal_add_measureReal_compl (μ := ν) (W_meas ν 1)
      rw [probReal_univ] at h2
      have : Pn (Wset ν 1) - ν.real (Wset ν 1) = -(Pn (Wset ν 1)ᶜ - ν.real (Wset ν 1)ᶜ) := by
        linarith
      rw [this, abs_neg]
      exact H0
  -- final level
  have hUV : U ⊆ Vset ν (((ii K : ℝ) + 1) / (32:ℝ) ^ K) := by
    apply sub_V ν hU
    rw [le_div_iff₀ (hpow K)]
    linarith [hfl2 K]
  have hLK : L K = Wset ν ((ii K : ℝ) / (32:ℝ) ^ K) := by rw [hLdef, hαdef]
  have hsubF : U \ L K ⊆ Fset ν K (ii K) := by
    rw [hLK]
    exact sdiff_subset_sdiff_left hUV
  have hFmass : ν.real (Fset ν K (ii K)) ≤ (1/32:ℝ) ^ K := by
    have hLV : L K ⊆ Vset ν (((ii K : ℝ) + 1) / (32:ℝ) ^ K) := (hL_sub K).trans hUV
    have : Fset ν K (ii K) = Vset ν (((ii K : ℝ) + 1) / (32:ℝ) ^ K) \ L K := by rw [hLK]; rfl
    rw [this, measureReal_sdiff hLV (hL_meas K)]
    have hV := V_le ν (show (0:ℝ) ≤ ((ii K : ℝ) + 1) / (32:ℝ) ^ K by positivity)
    have hge := hL_ge K
    have : α K = (ii K : ℝ) / (32:ℝ) ^ K := by rw [hαdef]
    rw [this] at hge
    have : ((ii K : ℝ) + 1) / (32:ℝ) ^ K = (ii K : ℝ) / (32:ℝ) ^ K + (1/32:ℝ) ^ K := by
      rw [one_div_pow, ← add_div]
    linarith
  have hFdev := (HF (ii K) (hii_le K)).trans (hFmono _ _ hFmass)
  have hFnn : 0 ≤ hF ((1/32:ℝ) ^ K) := (abs_nonneg _).trans hFdev
  have hfin : |Pn (U \ L K) - ν.real (U \ L K)| ≤ (1/32:ℝ) ^ K + hF ((1/32:ℝ) ^ K) := by
    rw [abs_le]
    have hmass : ν.real (U \ L K) = a - ν.real (L K) := measureReal_sdiff (hL_sub K) (hL_meas K)
    constructor
    · have := hP0 (U \ L K)
      linarith [hL_ge K, hα_gt K]
    · have h1 := hP1 _ _ hsubF
      have h2 := (abs_le.1 hFdev).2
      have h3 : 0 ≤ ν.real (U \ L K) := measureReal_nonneg
      linarith
  have hU_eq : Pn U - ν.real U = (Pn (L K) - ν.real (L K)) + (Pn (U \ L K) - ν.real (U \ L K)) := by
    rw [hP2 _ _ (hL_sub K), measureReal_sdiff (hL_sub K) (hL_meas K)]
    ring
  have hsum : |∑ k ∈ Finset.range K, (Pn (Dset ν k (ii (k+1))) - ν.real (Dset ν k (ii (k+1))))| ≤
      ∑ k ∈ Finset.range K, h k ((1/32:ℝ) ^ k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hkK : k < K := Finset.mem_range.1 hk
    exact (Hk k hkK (ii (k+1)) (hii_le (k+1))).trans (hmono _ _ _ (hDmass k))
  rw [hU_eq, htel K]
  calc |(Pn (L 0) - ν.real (L 0)) + ∑ k ∈ Finset.range K,
        (Pn (Dset ν k (ii (k+1))) - ν.real (Dset ν k (ii (k+1)))) +
        (Pn (U \ L K) - ν.real (U \ L K))|
      ≤ |Pn (L 0) - ν.real (L 0)| + |∑ k ∈ Finset.range K,
        (Pn (Dset ν k (ii (k+1))) - ν.real (Dset ν k (ii (k+1))))| +
        |Pn (U \ L K) - ν.real (U \ L K)| := abs_add_three _ _ _
    _ ≤ e0 + ∑ k ∈ Finset.range K, h k ((1/32:ℝ) ^ k) + ((1/32:ℝ) ^ K + hF ((1/32:ℝ) ^ K)) := by
        gcongr
    _ = _ := by ring

end Chain


section Reduce2

theorem reduce (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ)
    (T : ℝ)
    (hT : ∀ U : Set ℝ, IsUpperSet U →
      |(n:ℝ)⁻¹ * ∑ j, U.indicator (fun _ => (1:ℝ)) (y j) - ν.real U| ≤ T)
    (u : ℝ → ℝ) (hu : Monotone u) (hu01 : ∀ s, 0 ≤ u s ∧ u s ≤ 1) :
    |(n:ℝ)⁻¹ * ∑ j, u (y j) - ∫ σ, u σ ∂ν| ≤ T := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hum : Measurable u := hu.measurable
  have huint : Integrable u ν := Integrable.of_bound hum.aestronglyMeasurable 1
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu01 s).1]; exact (hu01 s).2)
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM0, hMε⟩ : ∃ M : ℕ, 0 < M ∧ 1 / (M:ℝ) < ε :=
    ⟨N + 1, Nat.succ_pos _, by push_cast; exact hN⟩
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  obtain ⟨Uj, hUjdef⟩ : ∃ Uj : ℕ → Set ℝ, Uj = fun j : ℕ => {σ | ((j:ℝ) + 1) / M ≤ u σ} := ⟨_, rfl⟩
  have hUup : ∀ j, IsUpperSet (Uj j) := fun j a b hab ha => by
    rw [hUjdef] at ha ⊢; exact le_trans ha (hu hab)
  have hUm : ∀ j, MeasurableSet (Uj j) := fun j => upper_meas (hUup j)
  obtain ⟨uN, huNdef⟩ : ∃ uN : ℝ → ℝ, uN = fun σ => (1 / (M:ℝ)) *
      ∑ j ∈ Finset.range M, (Uj j).indicator (fun _ => (1:ℝ)) σ := ⟨_, rfl⟩
  have huN : ∀ σ, uN σ ≤ u σ ∧ u σ ≤ uN σ + 1 / M := by
    intro σ
    have hc := count_floor M (u σ) (hu01 σ).1 (hu01 σ).2
    have hcs : ∑ j ∈ Finset.range M, (Uj j).indicator (fun _ => (1:ℝ)) σ = ⌊(M:ℝ) * u σ⌋₊ := by
      rw [← hc]
      apply Finset.sum_congr rfl
      intro j _
      rw [hUjdef]
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    have h1 : (⌊(M:ℝ) * u σ⌋₊ : ℝ) ≤ M * u σ := Nat.floor_le (by nlinarith [(hu01 σ).1])
    have h2 : (M:ℝ) * u σ < ⌊(M:ℝ) * u σ⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [huNdef]
    dsimp only
    rw [hcs]
    constructor
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hMr]; linarith
    · rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ hMr.ne' hMr.ne', le_div_iff₀ (by positivity)]
      nlinarith
  have huNint : Integrable uN ν := by
    rw [huNdef]
    exact (integrable_finsetSum _ (fun j _ => (integrable_const (1:ℝ)).indicator (hUm j))).const_mul _
  -- the empirical and population means of uN
  have hEn : (n:ℝ)⁻¹ * ∑ j, uN (y j) = (1 / (M:ℝ)) * ∑ l ∈ Finset.range M,
      ((n:ℝ)⁻¹ * ∑ j, (Uj l).indicator (fun _ => (1:ℝ)) (y j)) := by
    rw [huNdef]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hE : ∫ σ, uN σ ∂ν = (1 / (M:ℝ)) * ∑ l ∈ Finset.range M, ν.real (Uj l) := by
    rw [huNdef]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (integrable_const (1:ℝ)).indicator (hUm j))]
    congr 1
    apply Finset.sum_congr rfl; intro l _
    rw [integral_indicator_const _ (hUm l), smul_eq_mul, mul_one]
  have hdiff : |(n:ℝ)⁻¹ * ∑ j, uN (y j) - ∫ σ, uN σ ∂ν| ≤ T := by
    rw [hEn, hE, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (M:ℝ) * |∑ l ∈ Finset.range M,
          ((n:ℝ)⁻¹ * ∑ j, (Uj l).indicator (fun _ => (1:ℝ)) (y j) - ν.real (Uj l))|
        ≤ 1 / (M:ℝ) * ∑ l ∈ Finset.range M, T := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hT _ (hUup l))
      _ = T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hs1 : (n:ℝ)⁻¹ * ∑ j, u (y j) ≤ (n:ℝ)⁻¹ * ∑ j, uN (y j) + 1 / M := by
    have : ∑ j, u (y j) ≤ ∑ j, (uN (y j) + 1 / M) := Finset.sum_le_sum fun j _ => (huN (y j)).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    have h := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hnr.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hnr.ne', one_mul] at h
    exact h
  have hs2 : (n:ℝ)⁻¹ * ∑ j, uN (y j) ≤ (n:ℝ)⁻¹ * ∑ j, u (y j) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (huN (y j)).1) (inv_nonneg.2 hnr.le)
  have hi1 : ∫ σ, uN σ ∂ν ≤ ∫ σ, u σ ∂ν := integral_mono huNint huint (fun σ => (huN σ).1)
  have hi2 : ∫ σ, u σ ∂ν ≤ ∫ σ, uN σ ∂ν + 1 / M := by
    have := integral_mono huint (huNint.add (integrable_const (1 / (M:ℝ)))) (fun σ => (huN σ).2)
    have h2 : ∫ σ, (uN σ + 1 / (M:ℝ)) ∂ν = ∫ σ, uN σ ∂ν + 1 / M := by
      rw [integral_add huNint (integrable_const _), integral_const, probReal_univ, one_smul]
    exact this.trans_eq h2
  have := abs_le.1 hdiff
  rw [abs_lt]
  constructor <;> linarith

end Reduce2

end Gc5D

namespace Gc5D

theorem geom4 (K : ℕ) : ∑ k ∈ Finset.range K, (1/4:ℝ) ^ k + (4/3) * (1/4:ℝ) ^ K = 4/3 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem geom2 (K : ℕ) : ∑ k ∈ Finset.range K, (1/2:ℝ) ^ k + 2 * (1/2:ℝ) ^ K = 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith

theorem natC (j : ℕ) : 12 * j ^ 2 + 78 * j + 126 ≤ 128 * 32 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h : 32 ^ (j + 1) = 32 ^ j * 32 := pow_succ 32 j
    rw [h]
    nlinarith

theorem five_le (K : ℕ) (hK : 1 ≤ K) : (5:ℝ) + 5 * K ≤ 32 ^ K := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 31 by norm_num) K
  have : (1:ℝ) ≤ K := by exact_mod_cast hK
  norm_num at h
  linarith

theorem ten_le (k : ℕ) : (10:ℝ) + 6 * k ≤ 16 * 2 ^ k := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) k
  norm_num at h
  have : (0:ℝ) ≤ k := by positivity
  linarith

/-- the numerical part of the chaining bound -/
theorem numerics (L nr t : ℝ) (hL : 0 ≤ L) (hn : 0 < nr) (ht : t = Real.sqrt (L / nr))
    (K : ℕ) (hK : 1 ≤ K) (ht1 : 18 * t < 1) (hK1 : 1 ≤ (32:ℝ) ^ K * t)
    (hK2 : (32:ℝ) ^ (K - 1) * t < 1) :
    2 * (((4:ℕ):ℝ) * L) / nr +
      ∑ k ∈ Finset.range K, (2 * Real.sqrt ((1/32:ℝ) ^ k * (((10 + 6 * k : ℕ) : ℝ) * L) / nr) +
        2 * (((10 + 6 * k : ℕ) : ℝ) * L) / nr) + (1/32:ℝ) ^ K +
      (2 * Real.sqrt ((1/32:ℝ) ^ K * (((5 + 5 * K : ℕ) : ℝ) * L) / nr) +
        2 * (((5 + 5 * K : ℕ) : ℝ) * L) / nr) ≤ 18 * t := by
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have hs : L / nr = t ^ 2 := by rw [ht, Real.sq_sqrt (div_nonneg hL hn.le)]
  have hrw : ∀ c q : ℝ, q * (c * L) / nr = q * c * t ^ 2 := fun c q => by
    rw [← hs]; ring
  have hrw2 : ∀ c : ℝ, 2 * (c * L) / nr = 2 * c * t ^ 2 := fun c => by
    rw [← hs]; ring
  -- chain square-root terms
  have hsq : ∀ k : ℕ, Real.sqrt ((1/32:ℝ) ^ k * (((10 + 6 * k : ℕ) : ℝ) * L) / nr) ≤
      4 * (1/4:ℝ) ^ k * t := by
    intro k
    rw [hrw]
    have h1 : (1/32:ℝ) ^ k * ((10 + 6 * k : ℕ) : ℝ) * t ^ 2 ≤ (4 * (1/4:ℝ) ^ k * t) ^ 2 := by
      have h2 := ten_le k
      have h3 : (1/32:ℝ) ^ k * ((10 + 6 * k : ℕ) : ℝ) ≤ 16 * (1/16:ℝ) ^ k := by
        push_cast
        have e1 : (1/32:ℝ) ^ k = (1/16:ℝ) ^ k * (1/2:ℝ) ^ k := by rw [← mul_pow]; norm_num
        have e2 : (1/2:ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [e1]
        have h4 : (1/2:ℝ) ^ k * ((10:ℝ) + 6 * k) ≤ 16 := by
          calc (1/2:ℝ) ^ k * ((10:ℝ) + 6 * k) ≤ (1/2:ℝ) ^ k * (16 * 2 ^ k) := by gcongr
            _ = 16 := by rw [mul_left_comm, e2, mul_one]
        have h5 : (0:ℝ) ≤ (1/16:ℝ) ^ k := by positivity
        nlinarith
      have e3 : (4 * (1/4:ℝ) ^ k * t) ^ 2 = 16 * (1/16:ℝ) ^ k * t ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      rw [e3]
      have : 0 ≤ t ^ 2 := by positivity
      nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hsum1 : ∑ k ∈ Finset.range K, 2 * Real.sqrt ((1/32:ℝ) ^ k * (((10 + 6 * k : ℕ) : ℝ) * L) / nr)
      ≤ 32 / 3 * t := by
    calc _ ≤ ∑ k ∈ Finset.range K, 8 * t * (1/4:ℝ) ^ k :=
          Finset.sum_le_sum fun k _ => by have := hsq k; linarith
      _ = 8 * t * ∑ k ∈ Finset.range K, (1/4:ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ 8 * t * (4/3) := by
          gcongr
          have := geom4 K
          have : (0:ℝ) ≤ (1/4:ℝ) ^ K := by positivity
          linarith
      _ = 32 / 3 * t := by ring
  have hsum2 : ∑ k ∈ Finset.range K, 2 * (((10 + 6 * k : ℕ) : ℝ) * L) / nr ≤
      K * (2 * (10 + 6 * K) * t ^ 2) := by
    calc _ ≤ ∑ k ∈ Finset.range K, (2 * (10 + 6 * K) * t ^ 2) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [hrw2]
          have : (k:ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.1 hk).le
          push_cast
          have : 0 ≤ t ^ 2 := by positivity
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hfin1 : (1/32:ℝ) ^ K ≤ t := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hfin2 : Real.sqrt ((1/32:ℝ) ^ K * (((5 + 5 * K : ℕ) : ℝ) * L) / nr) ≤ t := by
    rw [hrw]
    have h1 : (1/32:ℝ) ^ K * ((5 + 5 * K : ℕ) : ℝ) ≤ 1 := by
      push_cast
      rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      exact five_le K hK
    have h2 : (1/32:ℝ) ^ K * ((5 + 5 * K : ℕ) : ℝ) * t ^ 2 ≤ t ^ 2 := by
      have : 0 ≤ t ^ 2 := by positivity
      nlinarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq ht0)
  have hfin3 : 2 * (((5 + 5 * K : ℕ) : ℝ) * L) / nr = 2 * (5 + 5 * K) * t ^ 2 := by
    rw [hrw2]; push_cast; ring
  have he0 : 2 * (((4:ℕ):ℝ) * L) / nr = 8 * t ^ 2 := by rw [hrw2]; push_cast; ring
  -- quadratic terms
  have hC : (12 * (K:ℝ) ^ 2 + 30 * K + 18) * t ≤ 4 := by
    rcases Nat.lt_or_ge K 2 with hK' | hK'
    · have : K = 1 := by omega
      subst this
      norm_num
      linarith
    · obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
      have h1 := natC j
      have h2 : (12 * (j:ℝ) ^ 2 + 78 * j + 126) ≤ 128 * 32 ^ j := by exact_mod_cast h1
      have h3 : (j + 2 - 1) = j + 1 := by omega
      rw [h3, pow_succ] at hK2
      push_cast
      have h4 : (12 * ((j:ℝ) + 2) ^ 2 + 30 * ((j:ℝ) + 2) + 18) = 12 * (j:ℝ) ^ 2 + 78 * j + 126 := by
        ring
      rw [h4]
      have h5 : (0:ℝ) ≤ 32 ^ j := by positivity
      nlinarith
  have hq : 8 * t ^ 2 + K * (2 * (10 + 6 * K) * t ^ 2) + 2 * (5 + 5 * K) * t ^ 2 ≤ 4 * t := by
    have : 8 * t ^ 2 + K * (2 * (10 + 6 * K) * t ^ 2) + 2 * (5 + 5 * K) * t ^ 2 =
        ((12 * (K:ℝ) ^ 2 + 30 * K + 18) * t) * t := by ring
    rw [this]
    nlinarith
  rw [Finset.sum_add_distrib, he0, hfin3]
  linarith

end Gc5D

namespace Gc5D

section Core

theorem prob_num (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1/2) (K : ℕ) :
    2 * p ^ 4 + ∑ k ∈ Finset.range K, ((32:ℝ) ^ (k+1) + 1) * (2 * p ^ (10 + 6 * k)) +
      ((32:ℝ) ^ K + 1) * (2 * p ^ (5 + 5 * K)) ≤ p := by
  have hpow : ∀ c : ℕ, p ^ (c + 1) ≤ p * (1/2:ℝ) ^ c := fun c => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le hp c) hp0.le
  have h0 : 2 * p ^ 4 ≤ p / 4 := by
    have := hpow 3; norm_num at this ⊢; linarith
  have hk : ∀ k : ℕ, ((32:ℝ) ^ (k+1) + 1) * (2 * p ^ (10 + 6 * k)) ≤ p / 4 * (1/2:ℝ) ^ k := by
    intro k
    have h1 : (1:ℝ) ≤ 32 ^ (k+1) := one_le_pow₀ (by norm_num)
    have h2 := hpow (9 + 6 * k)
    rw [show 9 + 6 * k + 1 = 10 + 6 * k by ring] at h2
    have h3 : (1/2:ℝ) ^ (9 + 6 * k) = (1/32:ℝ) ^ (k+1) * ((1/2:ℝ) ^ k * (1/16)) := by
      rw [show 9 + 6 * k = 5 * (k+1) + (k + 4) by ring, pow_add, pow_mul]; norm_num; ring
    have h4 : (32:ℝ) ^ (k+1) * (1/32:ℝ) ^ (k+1) = 1 := by rw [← mul_pow]; norm_num
    have h5 : 0 ≤ p ^ (10 + 6*k) := by positivity
    calc ((32:ℝ) ^ (k+1) + 1) * (2 * p ^ (10 + 6 * k))
        ≤ (2 * 32 ^ (k+1)) * (2 * p ^ (10 + 6 * k)) := by gcongr; linarith
      _ ≤ (2 * 32 ^ (k+1)) * (2 * (p * (1/2:ℝ) ^ (9 + 6 * k))) := by gcongr
      _ = 4 * p * ((32:ℝ) ^ (k+1) * (1/32:ℝ) ^ (k+1)) * (1/2:ℝ) ^ k * (1/16) := by rw [h3]; ring
      _ = p / 4 * (1/2:ℝ) ^ k := by rw [h4]; ring
  have hF : ((32:ℝ) ^ K + 1) * (2 * p ^ (5 + 5 * K)) ≤ p / 4 := by
    have h1 : (1:ℝ) ≤ 32 ^ K := one_le_pow₀ (by norm_num)
    have h2 := hpow (4 + 5 * K)
    rw [show 4 + 5 * K + 1 = 5 + 5 * K by ring] at h2
    have h3 : (1/2:ℝ) ^ (4 + 5 * K) = (1/32:ℝ) ^ K * (1/16) := by
      rw [pow_add, pow_mul]; norm_num; ring
    have h4 : (32:ℝ) ^ K * (1/32:ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
    have h5 : 0 ≤ p ^ (5 + 5 * K) := by positivity
    calc ((32:ℝ) ^ K + 1) * (2 * p ^ (5 + 5 * K))
        ≤ (2 * 32 ^ K) * (2 * p ^ (5 + 5 * K)) := by gcongr; linarith
      _ ≤ (2 * 32 ^ K) * (2 * (p * (1/2:ℝ) ^ (4 + 5 * K))) := by gcongr
      _ = 4 * p * ((32:ℝ) ^ K * (1/32:ℝ) ^ K) * (1/16) := by rw [h3]; ring
      _ = p / 4 := by rw [h4]; ring
  have hsum : ∑ k ∈ Finset.range K, ((32:ℝ) ^ (k+1) + 1) * (2 * p ^ (10 + 6 * k)) ≤ p / 2 := by
    calc _ ≤ ∑ k ∈ Finset.range K, p / 4 * (1/2:ℝ) ^ k := Finset.sum_le_sum fun k _ => hk k
      _ = p / 4 * ∑ k ∈ Finset.range K, (1/2:ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ p / 4 * 2 := by
          gcongr
          have := geom2 K
          have : (0:ℝ) ≤ (1/2:ℝ) ^ K := by positivity
          linarith
      _ = p / 2 := by ring
  linarith

theorem ind_split {S S' : Set ℝ} (h : S ⊆ S') (y : ℝ) :
    S'.indicator (fun _ => (1:ℝ)) y =
      S.indicator (fun _ => (1:ℝ)) y + (S' \ S).indicator (fun _ => (1:ℝ)) y := by
  by_cases hy : y ∈ S
  · have hy' : y ∈ S' := h hy
    simp [hy, hy']
  · by_cases hy' : y ∈ S'
    · simp [hy, hy']
    · simp [hy, hy']

theorem core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → ℝ) (hφ : Measurable φ) (n : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ E : Set (Fin n → Ω), MeasurableSet E ∧
      ENNReal.ofReal (1 - p) ≤ Measure.pi (fun _ : Fin n => μ) E ∧
      ∀ ω ∈ E, ∀ u : ℝ → ℝ, Monotone u → (∀ s, 0 ≤ u s ∧ u s ≤ 1) →
        |(n : ℝ)⁻¹ * ∑ i, u (φ (ω i)) - ∫ z, u (φ z) ∂μ| ≤
          9 * Real.sqrt (2 * Real.pi * Real.log (1 / p) / n) := by
  classical
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log (1 / p) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : 0 < L := by rw [hLdef]; exact Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  have hL0 : 0 ≤ L := hL.le
  obtain ⟨t, htdef⟩ : ∃ t, t = Real.sqrt (L / n) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact Real.sqrt_pos.2 (div_pos hL hnr)
  have hTt : 18 * t ≤ 9 * Real.sqrt (2 * Real.pi * L / n) := by
    have e : Real.sqrt (2 * Real.pi * L / n) = Real.sqrt (2 * Real.pi) * t := by
      rw [htdef, ← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [e]
    have : 2 ≤ Real.sqrt (2 * Real.pi) :=
      (Real.le_sqrt' (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
    nlinarith
  have hdev1 : ∀ ω : Fin n → Ω, ∀ u : ℝ → ℝ, (∀ s, 0 ≤ u s ∧ u s ≤ 1) →
      |(n : ℝ)⁻¹ * ∑ i, u (φ (ω i)) - ∫ z, u (φ z) ∂μ| ≤ 1 := by
    intro ω u hu01
    have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, u (φ (ω i)) :=
      mul_nonneg (inv_nonneg.2 hnr.le) (Finset.sum_nonneg fun i _ => (hu01 _).1)
    have h2 : (n : ℝ)⁻¹ * ∑ i, u (φ (ω i)) ≤ 1 := by
      have : ∑ i, u (φ (ω i)) ≤ n := by
        calc ∑ i, u (φ (ω i)) ≤ ∑ i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (hu01 _).2
          _ = n := by simp
      rw [inv_mul_le_iff₀ hnr]; linarith
    have h3 : 0 ≤ ∫ z, u (φ z) ∂μ := integral_nonneg fun z => (hu01 _).1
    have h4 : ∫ z, u (φ z) ∂μ ≤ 1 := by
      have := integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (hu01 (φ z)).1)
        (integrable_const (μ := μ) (1:ℝ)) (Filter.Eventually.of_forall fun z => (hu01 (φ z)).2)
      simpa using this
    rw [abs_le]; constructor <;> linarith
  by_cases hT1 : 1 ≤ 9 * Real.sqrt (2 * Real.pi * L / n)
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun ω _ u _ hu01 => (hdev1 ω u hu01).trans hT1⟩
    rw [measure_univ]; exact ENNReal.ofReal_le_one.2 (by linarith)
  have ht1 : 18 * t < 1 := lt_of_le_of_lt hTt (not_le.1 hT1)
  have hex : ∃ K : ℕ, 1 ≤ (32:ℝ) ^ K * t := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / t) (by norm_num : (1:ℝ) < 32)
    exact ⟨K, by rw [div_lt_iff₀ ht0] at hK; linarith⟩
  obtain ⟨K, hK1, hKmin⟩ : ∃ K : ℕ, 1 ≤ (32:ℝ) ^ K * t ∧ ∀ K' < K, ¬ 1 ≤ (32:ℝ) ^ K' * t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun K' hK' => Nat.find_min hex hK'⟩
  have hKpos : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, pow_zero, one_mul] at hK1; linarith
    · exact h
  have hK2 : (32:ℝ) ^ (K - 1) * t < 1 := not_le.1 (hKmin _ (by omega))
  set ν := μ.map φ with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hφ.aemeasurable
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set ℝ → ℝ → Set (Fin n → Ω), Bad = fun S x =>
      {ω | 2 * Real.sqrt (μ.real (φ ⁻¹' S) * x / n) + 2 * x / n <
        |(n : ℝ)⁻¹ * ∑ j, (φ ⁻¹' S).indicator (fun _ => (1:ℝ)) (ω j) - μ.real (φ ⁻¹' S)|} :=
    ⟨_, rfl⟩
  have hBadm : ∀ S x, MeasurableSet S → MeasurableSet (Bad S x) := by
    intro S x hS
    rw [hBad]
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_const.mul (cnt_meas (hφ hS))).sub
        measurable_const))
  have hBadP : ∀ S x, MeasurableSet S → 0 ≤ x →
      (Measure.pi (fun _ : Fin n => μ)).real (Bad S x) ≤ 2 * Real.exp (-x) := by
    intro S x hS hx
    rw [hBad]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (tail μ (hφ hS) n hn x hx)
  have hgood : ∀ ω S x, MeasurableSet S → ω ∉ Bad S x →
      |(n:ℝ)⁻¹ * ∑ j, S.indicator (fun _ => (1:ℝ)) (φ (ω j)) - ν.real S| ≤
        2 * Real.sqrt (ν.real S * x / n) + 2 * x / n := by
    intro ω S x hS hω
    simp only [hBad, Set.mem_setOf_eq, not_lt] at hω
    rw [hν, map_measureReal_apply hφ hS]
    exact hω
  have hDm : ∀ k i, MeasurableSet (Dset ν k i) := fun k i => (W_meas ν _).diff (W_meas ν _)
  have hFm : ∀ i, MeasurableSet (Fset ν K i) := fun i => (V_meas ν _).diff (W_meas ν _)
  obtain ⟨BadAll, hBadAll⟩ : ∃ B : Set (Fin n → Ω), B = Bad (Wset ν 1)ᶜ (((4:ℕ):ℝ) * L) ∪
      (⋃ k ∈ Finset.range K, ⋃ i ∈ Finset.range (32 ^ (k+1) + 1),
        Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L)) ∪
      ⋃ i ∈ Finset.range (32 ^ K + 1), Bad (Fset ν K i) (((5 + 5 * K : ℕ) : ℝ) * L) := ⟨_, rfl⟩
  have hBAm : MeasurableSet BadAll := by
    rw [hBadAll]
    refine ((hBadm _ _ (W_meas ν 1).compl).union ?_).union ?_
    · exact Finset.measurableSet_biUnion _ fun k _ =>
        Finset.measurableSet_biUnion _ fun i _ => hBadm _ _ (hDm k i)
    · exact Finset.measurableSet_biUnion _ fun i _ => hBadm _ _ (hFm i)
  have hexp : ∀ c : ℕ, Real.exp (-((c:ℝ) * L)) = p ^ c := by
    intro c
    rw [show -((c:ℝ) * L) = (c:ℝ) * (-L) by ring, Real.exp_nat_mul, hLdef, one_div, Real.log_inv,
      neg_neg, Real.exp_log hp0]
  set P := Measure.pi (fun _ : Fin n => μ) with hP
  have hPB : P.real BadAll ≤ p := by
    have h1 : P.real (Bad (Wset ν 1)ᶜ (((4:ℕ):ℝ) * L)) ≤ 2 * p ^ 4 :=
      (hBadP _ _ (W_meas ν 1).compl (by positivity)).trans_eq (by rw [hexp])
    have h2 : P.real (⋃ k ∈ Finset.range K, ⋃ i ∈ Finset.range (32 ^ (k+1) + 1),
        Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L)) ≤
        ∑ k ∈ Finset.range K, ((32:ℝ) ^ (k+1) + 1) * (2 * p ^ (10 + 6 * k)) := by
      refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ i ∈ Finset.range (32 ^ (k+1) + 1), P.real (Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L))
          ≤ ∑ i ∈ Finset.range (32 ^ (k+1) + 1), 2 * p ^ (10 + 6 * k) := by
            apply Finset.sum_le_sum; intro i _
            exact (hBadP _ _ (hDm k i) (by positivity)).trans_eq (by rw [hexp])
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have h3 : P.real (⋃ i ∈ Finset.range (32 ^ K + 1), Bad (Fset ν K i) (((5 + 5 * K : ℕ) : ℝ) * L))
        ≤ ((32:ℝ) ^ K + 1) * (2 * p ^ (5 + 5 * K)) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ i ∈ Finset.range (32 ^ K + 1), P.real (Bad (Fset ν K i) (((5 + 5 * K : ℕ) : ℝ) * L))
          ≤ ∑ i ∈ Finset.range (32 ^ K + 1), 2 * p ^ (5 + 5 * K) := by
            apply Finset.sum_le_sum; intro i _
            exact (hBadP _ _ (hFm i) (by positivity)).trans_eq (by rw [hexp])
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hBadAll]
    have hu1 := measureReal_union_le (μ := P) (Bad (Wset ν 1)ᶜ (((4:ℕ):ℝ) * L) ∪
      (⋃ k ∈ Finset.range K, ⋃ i ∈ Finset.range (32 ^ (k+1) + 1),
        Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L)))
      (⋃ i ∈ Finset.range (32 ^ K + 1), Bad (Fset ν K i) (((5 + 5 * K : ℕ) : ℝ) * L))
    have hu2 := measureReal_union_le (μ := P) (Bad (Wset ν 1)ᶜ (((4:ℕ):ℝ) * L))
      (⋃ k ∈ Finset.range K, ⋃ i ∈ Finset.range (32 ^ (k+1) + 1),
        Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L))
    linarith [prob_num p hp0 hp K]
  refine ⟨BadAllᶜ, hBAm.compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub hBAm]
    have h1 : P BadAll ≤ ENNReal.ofReal p := by
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hPB
    rw [ENNReal.ofReal_sub _ hp0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h1 1
  intro ω hω u hu hu01
  have hω' : ω ∉ BadAll := hω
  have h0 : ω ∉ Bad (Wset ν 1)ᶜ (((4:ℕ):ℝ) * L) := by
    intro hmem; apply hω'; rw [hBadAll]; exact Or.inl (Or.inl hmem)
  have hD : ∀ k < K, ∀ i ≤ 32 ^ (k+1), ω ∉ Bad (Dset ν k i) (((10 + 6 * k : ℕ) : ℝ) * L) := by
    intro k hk i hi hmem
    apply hω'
    rw [hBadAll]
    refine Or.inl (Or.inr ?_)
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk,
      Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hmem⟩⟩
  have hF : ∀ i ≤ 32 ^ K, ω ∉ Bad (Fset ν K i) (((5 + 5 * K : ℕ) : ℝ) * L) := by
    intro i hi hmem
    apply hω'
    rw [hBadAll]
    exact Or.inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hmem⟩)
  obtain ⟨Pn, hPn⟩ : ∃ Pn : Set ℝ → ℝ,
      Pn = fun S => (n:ℝ)⁻¹ * ∑ j, S.indicator (fun _ => (1:ℝ)) (φ (ω j)) := ⟨_, rfl⟩
  have hP0 : ∀ S, 0 ≤ Pn S := fun S => by
    rw [hPn]
    exact mul_nonneg (inv_nonneg.2 hnr.le)
      (Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hP1 : ∀ S S', S ⊆ S' → Pn S ≤ Pn S' := fun S S' h => by
    rw [hPn]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      Set.indicator_le_indicator_apply_of_subset h zero_le_one) (inv_nonneg.2 hnr.le)
  have hP2 : ∀ S S', S ⊆ S' → Pn S' = Pn S + Pn (S' \ S) := fun S S' h => by
    rw [hPn]
    dsimp only
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ind_split h _
  have hPu : Pn Set.univ = 1 := by
    rw [hPn]
    dsimp only
    simp only [Set.indicator_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hnr.ne'
  have hW1 : ν.real (Wset ν 1)ᶜ = 0 := by
    have h1 := W_ge ν (le_refl (1:ℝ))
    have h2 := measureReal_add_measureReal_compl (μ := ν) (W_meas ν 1)
    rw [probReal_univ] at h2
    linarith [measureReal_nonneg (μ := ν) (s := (Wset ν 1)ᶜ),
      measureReal_le_one (μ := ν) (s := Wset ν 1)]
  have hT : ∀ U : Set ℝ, IsUpperSet U →
      |(n:ℝ)⁻¹ * ∑ j, U.indicator (fun _ => (1:ℝ)) ((fun j => φ (ω j)) j) - ν.real U| ≤
        9 * Real.sqrt (2 * Real.pi * L / n) := by
    intro U hU
    have H0 : |Pn (Wset ν 1)ᶜ - ν.real (Wset ν 1)ᶜ| ≤ 2 * (((4:ℕ):ℝ) * L) / n := by
      have := hgood ω _ _ (W_meas ν 1).compl h0
      rw [hW1, zero_mul, zero_div, Real.sqrt_zero, mul_zero, zero_add] at this
      rw [hPn, hW1]; exact this
    have hch := chain ν Pn hP0 hP1 hP2 hPu K (2 * (((4:ℕ):ℝ) * L) / n)
      (fun k q => 2 * Real.sqrt (q * (((10 + 6 * k : ℕ) : ℝ) * L) / n) +
        2 * (((10 + 6 * k : ℕ) : ℝ) * L) / n)
      (fun q => 2 * Real.sqrt (q * (((5 + 5 * K : ℕ) : ℝ) * L) / n) +
        2 * (((5 + 5 * K : ℕ) : ℝ) * L) / n)
      (fun k q q' hq => by gcongr)
      (fun q q' hq => by gcongr)
      H0
      (fun k hk i hi => by rw [hPn]; exact hgood ω _ _ (hDm k i) (hD k hk i hi))
      (fun i hi => by rw [hPn]; exact hgood ω _ _ (hFm i) (hF i hi))
      U hU
    rw [hPn] at hch
    refine hch.trans ?_
    exact (numerics L n t hL0 hnr htdef K hKpos ht1 hK1 hK2).trans hTt
  have hred := reduce ν n hn (fun j => φ (ω j)) _ hT u hu hu01
  rw [hν, integral_map hφ.aemeasurable hu.measurable.aestronglyMeasurable] at hred
  exact hred

end Core

end Gc5D

namespace Gc5S

open ConfoundRobust.Minimax

variable {𝒳 : Type} [MeasurableSpace 𝒳] {m : ℕ}

theorem meas_fin {α : Type*} [MeasurableSpace α] {g : Fin m → α → ℝ} (hg : ∀ t, Measurable (g t))
    {T : α → Fin m} (hT : Measurable T) : Measurable (fun z => g (T z) z) := by
  have : Measurable (fun p : α × Fin m => g p.2 p.1) :=
    measurable_from_prod_countable_left (fun t => hg t)
  exact this.comp (measurable_id.prodMk hT)

theorem hTmeas (t : Fin m) : MeasurableSet {z : Obs 𝒳 m | z.2.1 = t} :=
  measurable_snd.fst (measurableSet_singleton t)

theorem score_meas {π π0 : 𝒳 → Fin m → ℝ} (hπ : IsPolicy π) (hπ0 : IsPolicy π0) :
    Measurable (score π π0) := by
  have h : Measurable (fun z : Obs 𝒳 m => π z.1 z.2.1 - π0 z.1 z.2.1) :=
    meas_fin (g := fun t (z : Obs 𝒳 m) => π z.1 t - π0 z.1 t)
      (fun t => ((hπ.1 t).comp measurable_fst).sub ((hπ0.1 t).comp measurable_fst))
      measurable_snd.fst
  exact measurable_snd.snd.mul h

end Gc5S

open ConfoundRobust.Minimax in
theorem solution {𝒳 : Type} [MeasurableSpace 𝒳] (m n : ℕ) (hn : 0 < n)
    (μ : Measure (Obs 𝒳 m)) [IsProbabilityMeasure μ]
    (π π0 : 𝒳 → Fin m → ℝ) (hπ : IsPolicy π) (hπ0 : IsPolicy π0) (t : Fin m)
    (p : ℝ) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ E : Set (Fin n → Obs 𝒳 m), MeasurableSet E ∧
      ENNReal.ofReal (1 - p) ≤ Measure.pi (fun _ : Fin n => μ) E ∧
      ∀ ω ∈ E, ∀ u : ℝ → ℝ, IsUnitMonotone u →
        |(n : ℝ)⁻¹ * ∑ i, (if (ω i).2.1 = t then u (score π π0 (ω i)) else 0) -
            ∫ z, (if z.2.1 = t then u (score π π0 z) else 0) ∂μ| ≤
          9 * Real.sqrt (2 * Real.pi * Real.log (1 / p) / n) := by
  classical
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Obs 𝒳 m → ℝ,
      ψ = fun z => if z.2.1 = t then Real.arctan (score π π0 z) else -2 := ⟨_, rfl⟩
  have hψ : Measurable ψ := by
    rw [hψdef]
    exact Measurable.ite (Gc5S.hTmeas t)
      (Real.continuous_arctan.measurable.comp (Gc5S.score_meas hπ hπ0)) measurable_const
  obtain ⟨E, hE, hPE, hdev⟩ := Gc5D.core μ ψ hψ n hn p hp0 hp
  refine ⟨E, hE, hPE, fun ω hω u hu => ?_⟩
  have hpi2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → ℝ, v = fun y =>
      if y ≤ -(Real.pi / 2) then 0 else if y < Real.pi / 2 then u (Real.tan y) else 1 := ⟨_, rfl⟩
  have hv01 : ∀ s, 0 ≤ v s ∧ v s ≤ 1 := by
    intro s
    rw [hvdef]
    dsimp only
    split_ifs
    · exact ⟨le_refl _, zero_le_one⟩
    · exact hu.2 _
    · exact ⟨zero_le_one, le_refl _⟩
  have hvmono : Monotone v := by
    intro a b hab
    by_cases ha : a ≤ -(Real.pi / 2)
    · have : v a = 0 := by rw [hvdef]; dsimp only; rw [if_pos ha]
      rw [this]; exact (hv01 b).1
    by_cases ha2 : a < Real.pi / 2
    · have hva : v a = u (Real.tan a) := by rw [hvdef]; dsimp only; rw [if_neg ha, if_pos ha2]
      have hb : ¬ b ≤ -(Real.pi / 2) := fun h => ha (hab.trans h)
      by_cases hb2 : b < Real.pi / 2
      · have hvb : v b = u (Real.tan b) := by rw [hvdef]; dsimp only; rw [if_neg hb, if_pos hb2]
        rw [hva, hvb]
        apply hu.1
        exact Real.strictMonoOn_tan.monotoneOn ⟨not_le.1 ha, ha2⟩ ⟨not_le.1 hb, hb2⟩ hab
      · have hvb : v b = 1 := by rw [hvdef]; dsimp only; rw [if_neg hb, if_neg hb2]
        rw [hva, hvb]; exact (hu.2 _).2
    · have hb : ¬ b ≤ -(Real.pi / 2) := fun h => ha (hab.trans h)
      have hb2 : ¬ b < Real.pi / 2 := fun h => ha2 (lt_of_le_of_lt hab h)
      have hva : v a = 1 := by rw [hvdef]; dsimp only; rw [if_neg ha, if_neg ha2]
      have hvb : v b = 1 := by rw [hvdef]; dsimp only; rw [if_neg hb, if_neg hb2]
      rw [hva, hvb]
  have hcomp : ∀ z : Obs 𝒳 m, v (ψ z) = if z.2.1 = t then u (score π π0 z) else 0 := by
    intro z
    rw [hψdef]
    dsimp only
    by_cases hz : z.2.1 = t
    · rw [if_pos hz, if_pos hz, hvdef]
      dsimp only
      have h1 := Real.neg_pi_div_two_lt_arctan (score π π0 z)
      have h2 := Real.arctan_lt_pi_div_two (score π π0 z)
      rw [if_neg (not_le.2 h1), if_pos h2, Real.tan_arctan]
    · rw [if_neg hz, if_neg hz, hvdef]
      dsimp only
      rw [if_pos (by linarith)]
  have := hdev ω hω v hvmono hv01
  simp only [hcomp] at this
  exact this
