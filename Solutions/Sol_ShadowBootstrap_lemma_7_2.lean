import Mathlib
import Definitions.Def_ShadowBootstrap_select

open MeasureTheory
open ShadowBootstrap

lemma sel_good {X : Type} [PseudoMetricSpace X] {R : ℕ} (r : ℝ) (v : Fin (R + 1) → X) (xs : X)
    (T : Finset (Fin (R + 1))) (hT : ∀ i ∈ T, dist (v i) xs ≤ r) (hc : R + 1 < 2 * T.card) :
    dist (select r v) xs ≤ 3 * r := by
  classical
  have hne : T.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hne
  have hgood : R + 1 < 2 * (Finset.univ.filter fun j => dist (v i0) (v j) ≤ 2 * r).card := by
    refine lt_of_lt_of_le hc (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := hT i0 hi0
    have h2 := hT j hj
    have := dist_triangle_right (v i0) (v j) xs
    linarith
  unfold select
  split
  · rename_i i hi
    have hp := List.find?_some hi
    have hp' : R + 1 < 2 * (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r).card := by
      have := of_decide_eq_true hp
      convert this
    have hint : (T ∩ (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.card_union_add_card_inter T
        (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r)
      have h2 : (T ∪ (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r)).card ≤ R + 1 := by
        simpa using Finset.card_le_univ (T ∪ (Finset.univ.filter fun j => dist (v i) (v j) ≤ 2 * r))
      omega
    obtain ⟨j, hj⟩ := hint
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 := hT j hj.1
    have := dist_triangle (v i) (v j) xs
    linarith [hj.2]
  · rename_i hi
    rw [List.find?_eq_none] at hi
    exfalso
    refine hi i0 (List.mem_finRange i0) ?_
    apply decide_eq_true
    convert hgood

theorem solution :
    ∃ c : ℝ, ∀ (X : Type) [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (xstar : X) (r : ℝ),
      (2 / 3 : ENNReal) ≤ μ (Metric.closedBall xstar r) →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ R : ℕ, c * Real.log (1 / δ) ≤ (R : ℝ) + 1 →
        Measure.pi (fun _ : Fin (R + 1) => μ) {v | 3 * r < dist (select r v) xstar}
          ≤ ENNReal.ofReal δ := by
  classical
  have hlog : 0 < Real.log (18 / 17) := Real.log_pos (by norm_num)
  refine ⟨1 / Real.log (18 / 17), ?_⟩
  intro X _ _ _ μ _ xs r hμ δ hδ hδ2 R hR
  set A : Set X := Metric.closedBall xs r with hA
  have hAm : MeasurableSet A := measurableSet_closedBall
  have hq : (2 / 3 : ℝ) ≤ μ.real A := by
    have := ENNReal.toReal_mono (measure_ne_top μ A) hμ
    simpa [Measure.real] using this
  let g : X → ℝ := fun x => 3 / 2 - A.indicator (fun _ => (5 / 6 : ℝ)) x
  have hgi : Integrable g μ :=
    (integrable_const _).sub ((integrable_const _).indicator hAm)
  have hgin : g = fun x => if x ∈ A then (2 / 3 : ℝ) else 3 / 2 := by
    funext x; simp only [g, Set.indicator_apply]; split_ifs <;> norm_num
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x; rw [hgin]; dsimp only; split_ifs <;> norm_num
  have hgint : ∫ x, g x ∂μ ≤ 17 / 18 := by
    simp only [g]
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hAm),
      integral_indicator_const _ hAm]
    simp
    linarith
  have hgint0 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  let F : (Fin (R + 1) → X) → ℝ := fun v => ∏ i, g (v i)
  have hF0 : ∀ v, 0 ≤ F v := fun v => Finset.prod_nonneg fun i _ => hg0 _
  have hFi : Integrable F (Measure.pi (fun _ : Fin (R + 1) => μ)) :=
    Integrable.fintype_prod (f := fun _ => g) (fun _ => hgi)
  have hFint : ∫ v, F v ∂(Measure.pi (fun _ : Fin (R + 1) => μ)) ≤ (17 / 18) ^ (R + 1) := by
    have := integral_fintype_prod_eq_prod (μ := fun _ : Fin (R + 1) => μ) (fun _ : Fin (R + 1) => g)
    simp only [F]
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ hgint0 hgint _
  have hsub : {v : Fin (R + 1) → X | 3 * r < dist (select r v) xs} ⊆ {v | 1 ≤ F v} := by
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    set T := Finset.univ.filter fun i => v i ∈ A with hT
    set B := Finset.univ.filter fun i => ¬ v i ∈ A with hB
    have hcard : T.card + B.card = R + 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (R+1))))
        (fun i => v i ∈ A)
      simpa using this
    have hle : 2 * T.card ≤ R + 1 := by
      by_contra hcon
      push Not at hcon
      have := sel_good r v xs T (fun i hi => by simpa [hT, hA] using hi) hcon
      linarith
    have hFe : F v = (2 / 3) ^ T.card * (3 / 2) ^ B.card := by
      simp only [F, hgin]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const]
      rfl
    rw [hFe]
    obtain ⟨k, hk⟩ : ∃ k, B.card = T.card + k := ⟨B.card - T.card, by omega⟩
    rw [hk, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
    exact one_le_pow₀ (by norm_num)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi (fun _ : Fin (R + 1) => μ))
    (Filter.Eventually.of_forall hF0) hFi 1
  rw [one_mul] at hmk
  have hfin : (17 / 18 : ℝ) ^ (R + 1) ≤ δ := by
    rw [← Real.log_le_log_iff (by positivity) hδ, Real.log_pow]
    have h1 : Real.log (17 / 18) = - Real.log (18 / 17) := by
      rw [← Real.log_inv]; norm_num
    have h2 : Real.log (1 / δ) = - Real.log δ := by rw [one_div, Real.log_inv]
    rw [h2, one_div_mul_eq_div, div_le_iff₀ hlog] at hR
    rw [h1]; push_cast; linarith
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {v | 1 ≤ F v})]
  exact ENNReal.ofReal_le_ofReal (hmk.trans (hFint.trans hfin))
