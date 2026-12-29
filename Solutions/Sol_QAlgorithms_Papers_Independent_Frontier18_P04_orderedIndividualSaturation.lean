import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P04

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators Topology NNReal ENNReal Pointwise

open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gc4

abbrev V (n : ℕ) := Fin n → Fin 1 → ℝ

def EB {n : ℕ} (c : V n) (s : ℝ) : Set (V n) := {x | ∑ t, (x t 0 - c t 0) ^ 2 ≤ s}

instance instVHaar (n : ℕ) : (volume : Measure (V n)).IsAddHaarMeasure := by
  rw [volume_pi]
  exact Measure.pi.isAddHaarMeasure _

lemma finrank_V (n : ℕ) : Module.finrank ℝ (V n) = n := by
  rw [Module.finrank_pi_fintype]; simp

lemma EB_meas {n : ℕ} (c : V n) (s : ℝ) : MeasurableSet (EB c s) := by
  unfold EB
  exact measurableSet_le (by fun_prop) measurable_const

lemma EB_zero_smul {n : ℕ} (r : ℝ) (hr : 0 < r) :
    EB (0 : V n) (r ^ 2) = r • EB (0 : V n) 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hr)]
  simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
  have h : ∑ t, (r⁻¹ * x t 0) ^ 2 = (∑ t, (x t 0) ^ 2) / r ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    field_simp
  rw [h, div_le_one (by positivity)]

lemma EB_translate {n : ℕ} (c : V n) (s : ℝ) :
    EB c s = (fun x => x + (-c)) ⁻¹' EB 0 s := by
  ext x
  simp [EB, sub_eq_add_neg]

lemma vol_EB {n : ℕ} (c : V n) (r : ℝ) (hr : 0 < r) :
    volume (EB c (r ^ 2)) = ENNReal.ofReal (r ^ n) * volume (EB (0 : V n) 1) := by
  rw [EB_translate, measure_preimage_add_right, EB_zero_smul r hr, Measure.addHaar_smul,
    finrank_V, abs_of_pos (by positivity)]

lemma vol_EB_one_pos (n : ℕ) : volume (EB (0 : V n) 1) ≠ 0 := by
  have hopen : IsOpen {x : V n | ∑ t, (x t 0) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hne : ({x : V n | ∑ t, (x t 0) ^ 2 < 1} : Set (V n)).Nonempty := ⟨0, by simp⟩
  have hsub : {x : V n | ∑ t, (x t 0) ^ 2 < 1} ⊆ EB (0 : V n) 1 := by
    intro x hx
    simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero] at hx ⊢
    exact hx.le
  exact ne_of_gt (lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub))

lemma vol_EB_one_lt_top (n : ℕ) : volume (EB (0 : V n) 1) ≠ ∞ := by
  have hsub : EB (0 : V n) 1 ⊆ Metric.closedBall 0 1 := by
    intro x hx
    simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun t => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun q => ?_)
    have hq : q = 0 := Subsingleton.elim _ _
    subst hq
    have h1 : (x t 0) ^ 2 ≤ 1 := by
      calc (x t 0) ^ 2 ≤ ∑ s, (x s 0) ^ 2 :=
            Finset.single_le_sum (f := fun s => (x s 0) ^ 2) (fun s _ => sq_nonneg _)
              (Finset.mem_univ t)
        _ ≤ 1 := hx
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)


lemma pi_cheb {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Fin n → Ω → ℝ) (hX : ∀ t, MemLp (X t) 2 ν) {c : ℝ} (hc : 0 < c) :
    (Measure.pi (fun _ : Fin n => ν)) {ω | c ≤ |(∑ t, X t (ω t)) - ∑ t, ∫ u, X t u ∂ν|}
      ≤ ENNReal.ofReal ((∑ t, Var[X t; ν]) / c ^ 2) := by
  set μ := Measure.pi (fun _ : Fin n => ν) with hμ
  have hmem : ∀ t, MemLp (fun ω : Fin n → Ω => X t (ω t)) 2 μ := fun t =>
    (hX t).comp_measurePreserving (measurePreserving_eval _ t)
  have hS : MemLp (∑ t, fun ω : Fin n → Ω => X t (ω t)) 2 μ :=
    memLp_finsetSum' _ (fun t _ => hmem t)
  have hmean : μ[∑ t, fun ω : Fin n → Ω => X t (ω t)] = ∑ t, ∫ u, X t u ∂ν := by
    rw [show (∑ t, fun ω : Fin n → Ω => X t (ω t)) = fun ω => ∑ t, X t (ω t) from by
      ext; simp [Finset.sum_apply]]
    rw [integral_finsetSum _ (fun t _ => (hmem t).integrable one_le_two)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have he := (measurePreserving_eval (fun _ : Fin n => ν) t)
    have h1 : ∫ u, X t u ∂(μ.map (Function.eval t)) = ∫ ω, X t (ω t) ∂μ :=
      integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact (hX t).aestronglyMeasurable)
    rw [he.map_eq] at h1
    exact h1.symm
  have hvar := variance_sum_pi (μ := fun _ : Fin n => ν) hX
  have key := meas_ge_le_variance_div_sq hS hc
  rw [hmean, hvar] at key
  calc _ = μ {ω | c ≤ |(∑ t, fun ω : Fin n → Ω => X t (ω t)) ω - ∑ t, ∫ u, X t u ∂ν|} := by
        congr 1; ext ω; simp [Finset.sum_apply]
    _ ≤ _ := key

section gauss
variable (v : ℝ≥0)

noncomputable abbrev nu : Measure (Fin 1 → ℝ) := Measure.pi (fun _ : Fin 1 => gaussianReal 0 v)

lemma nu_integral (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (gaussianReal 0 v)) :
    ∫ w, f (w 0) ∂(nu v) = ∫ u, f u ∂(gaussianReal 0 v) := by
  have he := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 v) 0)
  have h1 : ∫ u, f u ∂((nu v).map (Function.eval 0)) = ∫ w, f (w 0) ∂(nu v) :=
    integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact hf)
  rw [he.map_eq] at h1
  exact h1.symm

lemma nu_memLp (f : ℝ → ℝ) (hf : MemLp f 2 (gaussianReal 0 v)) :
    MemLp (fun w : Fin 1 → ℝ => f (w 0)) 2 (nu v) :=
  hf.comp_measurePreserving (measurePreserving_eval _ 0)

lemma gauss_memLp_sq : MemLp (fun u : ℝ => u ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
  refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
  simp only [id, Real.norm_eq_abs]
  rw [← pow_mul, show (2 * 2 : ℕ) = 4 from rfl, Even.pow_abs ⟨2, rfl⟩]

lemma gauss_memLp_id : MemLp (fun u : ℝ => u) 2 (gaussianReal 0 v) := by
  exact memLp_id_gaussianReal (μ := 0) (v := v) 2

lemma gauss_mean_sq : ∫ u, u ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_eq_sub (gauss_memLp_id v)
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at h
  simp only [Pi.pow_apply] at h
  linarith

lemma nu_var_lin (a : ℝ) : Var[fun w : Fin 1 → ℝ => a * w 0; nu v] = a ^ 2 * v := by
  rw [variance_const_mul]
  congr 1
  have he := (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 v) 0)
  have h := variance_map (X := fun u : ℝ => u) (μ := nu v) (Y := Function.eval 0)
    (by rw [he.map_eq]; fun_prop) he.measurable.aemeasurable
  rw [he.map_eq, variance_fun_id_gaussianReal] at h
  exact h.symm

end gauss



lemma true_fail {n : ℕ} (hn : 0 < n) (v : ℝ≥0) (P g β δ : ℝ) (hP : 0 ≤ P) (hβ : 0 < β)
    (hγ : 0 < 1 - β * g) (hδ : 0 < δ) (x : V n) (hx : ∑ t, (x t 0) ^ 2 ≤ n * P) :
    (Measure.pi (fun _ : Fin n => nu v))
      {z | (n : ℝ) * ((1 - β * g) ^ 2 * P + β ^ 2 * v + δ) <
        ∑ t, (x t 0 - β * (g * x t 0 + z t 0)) ^ 2}
    ≤ ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v]) / (δ ^ 2 * n)) := by
  set γ := 1 - β * g with hγdef
  set V2 := Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v] with hV2
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  set c1 : ℝ := n * δ / (4 * γ * β) with hc1
  set c2 : ℝ := n * δ / (2 * β ^ 2) with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set X1 : Fin n → (Fin 1 → ℝ) → ℝ := fun t w => x t 0 * w 0 with hX1
  set X2 : Fin n → (Fin 1 → ℝ) → ℝ := fun _ w => (w 0) ^ 2 with hX2
  have hX1m : ∀ t, MemLp (X1 t) 2 (nu v) := fun t =>
    nu_memLp v (fun u => x t 0 * u) ((gauss_memLp_id v).const_mul _)
  have hX2m : ∀ t, MemLp (X2 t) 2 (nu v) := fun t => nu_memLp v (fun u => u ^ 2) (gauss_memLp_sq v)
  have hI1 : ∀ t, ∫ w, X1 t w ∂(nu v) = 0 := by
    intro t
    simp only [hX1]
    rw [nu_integral v (fun u => x t 0 * u) (by fun_prop), integral_const_mul,
      integral_id_gaussianReal, mul_zero]
  have hI2 : ∀ t, ∫ w, X2 t w ∂(nu v) = v := by
    intro t
    simp only [hX2]
    rw [nu_integral v (fun u => u ^ 2) (by fun_prop), gauss_mean_sq]
  have hA := pi_cheb (nu v) X1 hX1m hc1p
  have hB := pi_cheb (nu v) X2 hX2m hc2p
  simp only [hI1, hI2, Finset.sum_const_zero, sub_zero] at hA hB
  have hV1 : ∑ t, Var[X1 t; nu v] ≤ n * P * v := by
    have : ∀ t, Var[X1 t; nu v] = (x t 0) ^ 2 * v := fun t => nu_var_lin v (x t 0)
    simp only [this, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hx hv
  have hV2' : ∑ t, Var[X2 t; nu v] = n * V2 := by simp [hX2, hV2]
  -- inclusion
  have hsub : {z : V n | (n : ℝ) * (γ ^ 2 * P + β ^ 2 * v + δ) <
        ∑ t, (x t 0 - β * (g * x t 0 + z t 0)) ^ 2} ⊆
      {ω | c1 ≤ |∑ t, X1 t (ω t)|} ∪ {ω | c2 ≤ |∑ t, X2 t (ω t) - ∑ _t : Fin n, (v : ℝ)|} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hexp : ∀ t, (x t 0 - β * (g * x t 0 + z t 0)) ^ 2 =
        γ ^ 2 * (x t 0) ^ 2 - 2 * γ * β * (x t 0 * z t 0) + β ^ 2 * (z t 0) ^ 2 := by
      intro t; simp only [hγdef]; ring
    rw [Finset.sum_congr rfl (fun t _ => hexp t), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hz
    simp only [hX1, hX2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    have e1 := (abs_lt.1 h1).1
    have e2 := (abs_lt.1 h2).2
    have hγβ : 0 < 2 * γ * β := by positivity
    have f1 : -(2 * γ * β * ∑ t, x t 0 * z t 0) < 2 * γ * β * c1 := by nlinarith
    have f2 : β ^ 2 * ∑ t, (z t 0) ^ 2 < β ^ 2 * (n * v + c2) := by
      have : ∑ t, (z t 0) ^ 2 < n * v + c2 := by linarith
      exact mul_lt_mul_of_pos_left this (by positivity)
    have f3 : γ ^ 2 * ∑ t, (x t 0) ^ 2 ≤ γ ^ 2 * (n * P) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    have g1 : 2 * γ * β * c1 = n * δ / 2 := by
      simp only [hc1]; field_simp; ring
    have g2 : β ^ 2 * c2 = n * δ / 2 := by
      simp only [hc2]; field_simp
    nlinarith
  calc _ ≤ (Measure.pi (fun _ : Fin n => nu v)) ({ω | c1 ≤ |∑ t, X1 t (ω t)|} ∪
        {ω | c2 ≤ |∑ t, X2 t (ω t) - ∑ _t : Fin n, (v : ℝ)|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((∑ t, Var[X1 t; nu v]) / c1 ^ 2) +
        ENNReal.ofReal ((∑ t, Var[X2 t; nu v]) / c2 ^ 2) := add_le_add hA hB
    _ = ENNReal.ofReal ((∑ t, Var[X1 t; nu v]) / c1 ^ 2 + (∑ t, Var[X2 t; nu v]) / c2 ^ 2) := by
        rw [ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg (fun t _ => variance_nonneg _ _))
          (sq_nonneg _)) (div_nonneg (Finset.sum_nonneg (fun t _ => variance_nonneg _ _))
          (sq_nonneg _))]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hV2']
        have hV2n : 0 ≤ V2 := variance_nonneg _ _
        have k1 : (∑ t, Var[X1 t; nu v]) / c1 ^ 2 ≤ n * P * v / c1 ^ 2 :=
          div_le_div_of_nonneg_right hV1 (by positivity)
        have k2 : n * P * v / c1 ^ 2 + n * V2 / c2 ^ 2 =
            (16 * γ ^ 2 * β ^ 2 * P * v + 4 * β ^ 4 * V2) / (δ ^ 2 * n) := by
          simp only [hc1, hc2]
          field_simp
          ring
        linarith

end Gc4


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gc4

section dec
open Classical

noncomputable def decAux {α : Type*} {M : ℕ} (p : Fin M → Set α) (d : Fin M) :
    List (Fin M) → α → Fin M
  | [], _ => d
  | k :: l, a => if a ∈ p k then k else decAux p d l a

lemma decAux_meas {α : Type*} [MeasurableSpace α] {M : ℕ} (p : Fin M → Set α)
    (hp : ∀ k, MeasurableSet (p k)) (d : Fin M) (l : List (Fin M)) :
    Measurable (decAux p d l) := by
  induction l with
  | nil => exact measurable_const
  | cons k l ih =>
    have h : decAux p d (k :: l) = fun a => if a ∈ p k then k else decAux p d l a := by
      funext a; simp [decAux]
    rw [h]
    exact Measurable.ite (hp k) measurable_const ih

lemma decAux_eq {α : Type*} {M : ℕ} (p : Fin M → Set α) (d m : Fin M) (a : α)
    (hm : a ∈ p m) (ho : ∀ k, k ≠ m → a ∉ p k) :
    ∀ l : List (Fin M), m ∈ l → decAux p d l a = m
  | [], h => absurd h List.not_mem_nil
  | k :: l, h => by
    by_cases hk : k = m
    · subst hk; simp [decAux, hm]
    · have hl : m ∈ l := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd h'.symm hk
        · exact h'
      simp only [decAux, if_neg (ho k hk)]
      exact decAux_eq p d m a hm ho l hl

lemma decAux_ne {α : Type*} {M : ℕ} (p : Fin M → Set α) (d m : Fin M) (a : α)
    (h : decAux p d (List.finRange M) a ≠ m) : a ∉ p m ∨ ∃ k, k ≠ m ∧ a ∈ p k := by
  by_contra hc
  push_neg at hc
  exact h (decAux_eq p d m a hc.1 (fun k hk hak => hc.2 k hk hak) _ (List.mem_finRange m))

end dec

lemma vol_EB_zero_ne {n : ℕ} (R : ℝ) (hR : 0 < R) : volume (EB (0 : V n) (R ^ 2)) ≠ 0 := by
  rw [vol_EB 0 R hR]
  exact mul_ne_zero (by simp; positivity) (vol_EB_one_pos n)

lemma vol_EB_zero_ne_top {n : ℕ} (R : ℝ) (hR : 0 < R) : volume (EB (0 : V n) (R ^ 2)) ≠ ∞ := by
  rw [vol_EB 0 R hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vol_EB_one_lt_top n)

lemma unifB_prob (n : ℕ) (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure ((volume : Measure (V n))[|EB 0 (R ^ 2)]) :=
  cond_isProbabilityMeasure_of_finite (vol_EB_zero_ne R hR) (vol_EB_zero_ne_top R hR)

lemma unifB_compl (n : ℕ) (R : ℝ) :
    ((volume : Measure (V n))[|EB 0 (R ^ 2)]) (EB 0 (R ^ 2))ᶜ = 0 := by
  rw [cond_apply (EB_meas _ _)]
  simp

lemma unifB_le (n : ℕ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (c : V n) :
    ((volume : Measure (V n))[|EB 0 (R ^ 2)]) (EB c (r ^ 2)) ≤ ENNReal.ofReal ((r / R) ^ n) := by
  rw [cond_apply (EB_meas _ _)]
  calc (volume (EB (0 : V n) (R ^ 2)))⁻¹ * volume (EB 0 (R ^ 2) ∩ EB c (r ^ 2))
      ≤ (volume (EB (0 : V n) (R ^ 2)))⁻¹ * volume (EB c (r ^ 2)) := by
        gcongr; exact Set.inter_subset_right
    _ = ENNReal.ofReal ((r / R) ^ n) := by
        rw [vol_EB 0 R hR, vol_EB c r hr]
        have hw0 := vol_EB_one_pos n
        have hwt := vol_EB_one_lt_top n
        have hR0 : ENNReal.ofReal (R ^ n) ≠ 0 := by simp; positivity
        rw [ENNReal.mul_inv (Or.inl hR0) (Or.inl ENNReal.ofReal_ne_top)]
        calc (ENNReal.ofReal (R ^ n))⁻¹ * (volume (EB (0 : V n) 1))⁻¹ *
              (ENNReal.ofReal (r ^ n) * volume (EB (0 : V n) 1))
            = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal (R ^ n))⁻¹ *
              ((volume (EB (0 : V n) 1))⁻¹ * volume (EB (0 : V n) 1)) := by ring
          _ = ENNReal.ofReal (r ^ n) / ENNReal.ofReal (R ^ n) := by
              rw [ENNReal.inv_mul_cancel hw0 hwt, mul_one, div_eq_mul_inv]
          _ = ENNReal.ofReal ((r / R) ^ n) := by
              rw [← ENNReal.ofReal_div_of_pos (by positivity), div_pow]

lemma pair_law {M : ℕ} {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (k m : Fin M) (hkm : k ≠ m) :
    (Measure.pi (fun _ : Fin M => μ)).map (fun X => (X k, X m)) = μ.prod μ := by
  have hind : iIndepFun (fun i (ω : Fin M → E) => ω i) (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have h2 := hind.indepFun hkm
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
    (measurable_pi_apply m).aemeasurable).1 h2]
  have ek : (fun ω : Fin M → E => ω k) = Function.eval k := rfl
  have em : (fun ω : Fin M → E => ω m) = Function.eval m := rfl
  rw [ek, em, (measurePreserving_eval _ k).map_eq, (measurePreserving_eval _ m).map_eq]

lemma pass_bound {n M : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ] (k m : Fin M)
    (hkm : k ≠ m) (c : V n → V n) (hc : Measurable c) (s : ℝ) (q : ℝ≥0∞)
    (hq : ∀ x, μ (EB (c x) s) ≤ q) :
    (Measure.pi (fun _ : Fin M => μ)) {X | X k ∈ EB (c (X m)) s} ≤ q := by
  set T : Set (V n × V n) := {p | ∑ t, (p.1 t 0 - c p.2 t 0) ^ 2 ≤ s} with hTdef
  have hT : MeasurableSet T := by
    refine measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ (fun t _ => ?_)
    have h1 : Measurable fun p : V n × V n => p.1 t 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_fst)
    have h2 : Measurable fun p : V n × V n => c p.2 t 0 :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp (hc.comp measurable_snd))
    exact (h1.sub h2).pow_const 2
  have hmeas : Measurable (fun X : Fin M → V n => (X k, X m)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply m)
  have hpre : {X : Fin M → V n | X k ∈ EB (c (X m)) s} = (fun X => (X k, X m)) ⁻¹' T := by
    ext X; simp [EB, hTdef]
  rw [hpre, ← Measure.map_apply hmeas hT, pair_law μ k m hkm, Measure.prod_apply_symm hT]
  calc ∫⁻ x, μ ((fun x' => (x', x)) ⁻¹' T) ∂μ ≤ ∫⁻ _x, q ∂μ := by
        refine lintegral_mono (fun x => ?_)
        have : (fun x' => (x', x)) ⁻¹' T = EB (c x) s := by ext x'; simp [EB, hTdef]
        rw [this]; exact hq x
    _ = q := by simp

end Gc4


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gc4

def pset {n M : ℕ} (X : Fin M → V n) (β s : ℝ) (k : Fin M) : Set (V n) :=
  {y | ∑ t, (X k t 0 - β * y t 0) ^ 2 ≤ s}

lemma pset_meas {n M : ℕ} (X : Fin M → V n) (β s : ℝ) (k : Fin M) :
    MeasurableSet (pset X β s k) := by
  unfold pset
  exact measurableSet_le (by fun_prop) measurable_const

noncomputable def decF {n M : ℕ} (hM : 0 < M) (X : Fin M → V n) (β s : ℝ) : V n → Fin M :=
  decAux (pset X β s) ⟨0, hM⟩ (List.finRange M)

lemma decF_meas {n M : ℕ} (hM : 0 < M) (X : Fin M → V n) (β s : ℝ) :
    Measurable (decF hM X β s) :=
  decAux_meas _ (pset_meas X β s) _ _

def outF {n M : ℕ} (g : ℝ) (X : Fin M → V n) (m : Fin M) (z : V n) : V n :=
  fun t q => g * X m t q + z t q

lemma meas_coord {n M : ℕ} (k : Fin M) (t : Fin n) :
    Measurable (fun p : (Fin M → V n) × V n => p.1 k t 0) :=
  (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp
    ((measurable_pi_apply k).comp measurable_fst))

lemma meas_coord2 {n M : ℕ} (t : Fin n) :
    Measurable (fun p : (Fin M → V n) × V n => p.2 t 0) :=
  (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_snd)

theorem good_codebook (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (v : ℝ≥0) (P g β δ : ℝ)
    (hP : 0 < P) (hβ : 0 < β) (hγ : 0 < 1 - β * g) (hδ : 0 < δ) :
    ∃ X : Fin M → V n, (∀ k, ∑ t, (X k t 0) ^ 2 ≤ n * P) ∧
      ∑ m, (Measure.pi (fun _ : Fin n => nu v))
        {z | decF hM X β (n * ((1 - β * g) ^ 2 * P + β ^ 2 * v + δ)) (outF g X m z) ≠ m}
      ≤ M * (ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v]) / (δ ^ 2 * n)) +
        ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt (n * ((1 - β * g) ^ 2 * P +
          β ^ 2 * v + δ)) / Real.sqrt (n * P)) ^ n)) := by
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * v + δ with hτ
  set Kn := ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v]) / (δ ^ 2 * n)) with hKn
  set R := Real.sqrt (n * P) with hR
  set r := Real.sqrt (n * τ) with hr
  set q := ENNReal.ofReal ((r / R) ^ n) with hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  have hτp : 0 < τ := by positivity
  have hRp : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hrp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = n * P := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = n * τ := Real.sq_sqrt (by positivity)
  set B : Set (V n) := EB 0 (R ^ 2) with hB
  set μB : Measure (V n) := (volume : Measure (V n))[|B] with hμB
  have : IsProbabilityMeasure μB := unifB_prob n R hRp
  set μX : Measure (Fin M → V n) := Measure.pi (fun _ : Fin M => μB) with hμX
  set μZ : Measure (V n) := Measure.pi (fun _ : Fin n => nu v) with hμZ
  have hBmem : ∀ x : V n, x ∈ B ↔ ∑ t, (x t 0) ^ 2 ≤ n * P := by
    intro x; simp [hB, EB, hR2]
  set Fail : Fin M → Set ((Fin M → V n) × V n) := fun m =>
    {p | (n : ℝ) * τ < ∑ t, (p.1 m t 0 - β * (g * p.1 m t 0 + p.2 t 0)) ^ 2} with hFail
  set Pass : Fin M → Fin M → Set ((Fin M → V n) × V n) := fun m k =>
    {p | ∑ t, (p.1 k t 0 - β * (g * p.1 m t 0 + p.2 t 0)) ^ 2 ≤ (n : ℝ) * τ} with hPass
  have hFm : ∀ m, MeasurableSet (Fail m) := by
    intro m
    refine measurableSet_lt measurable_const (Finset.measurable_sum _ (fun t _ => ?_))
    exact ((meas_coord m t).sub (measurable_const.mul
      ((measurable_const.mul (meas_coord m t)).add (meas_coord2 t)))).pow_const 2
  have hPm : ∀ m k, MeasurableSet (Pass m k) := by
    intro m k
    refine measurableSet_le (Finset.measurable_sum _ (fun t _ => ?_)) measurable_const
    exact ((meas_coord k t).sub (measurable_const.mul
      ((measurable_const.mul (meas_coord m t)).add (meas_coord2 t)))).pow_const 2
  set H : (Fin M → V n) → ℝ≥0∞ := fun X => ∑ m, (μZ (Prod.mk X ⁻¹' Fail m) +
      ∑ k ∈ Finset.univ.erase m, μZ (Prod.mk X ⁻¹' Pass m k)) with hH
  -- pointwise bound
  have hpt : ∀ X : Fin M → V n, ∀ m : Fin M,
      μZ {z | decF hM X β (n * τ) (outF g X m z) ≠ m} ≤
        μZ (Prod.mk X ⁻¹' Fail m) + ∑ k ∈ Finset.univ.erase m, μZ (Prod.mk X ⁻¹' Pass m k) := by
    intro X m
    have hsub : {z | decF hM X β (n * τ) (outF g X m z) ≠ m} ⊆
        (Prod.mk X ⁻¹' Fail m) ∪ ⋃ k ∈ Finset.univ.erase m, (Prod.mk X ⁻¹' Pass m k) := by
      intro z hz
      rcases decAux_ne _ _ m _ hz with h1 | ⟨k, hk, h2⟩
      · left
        simp only [pset, Set.mem_setOf_eq, not_le, outF] at h1
        simpa [hFail] using h1
      · right
        simp only [pset, Set.mem_setOf_eq, outF] at h2
        simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨k, hk, by simpa [hPass] using h2⟩
    calc _ ≤ μZ ((Prod.mk X ⁻¹' Fail m) ∪ ⋃ k ∈ Finset.univ.erase m, (Prod.mk X ⁻¹' Pass m k)) :=
          measure_mono hsub
      _ ≤ μZ (Prod.mk X ⁻¹' Fail m) + μZ (⋃ k ∈ Finset.univ.erase m, (Prod.mk X ⁻¹' Pass m k)) :=
          measure_union_le _ _
      _ ≤ _ := by gcongr; exact measure_biUnion_finset_le _ _
  -- measurability of H
  have hHm : Measurable H := by
    refine Finset.measurable_sum _ (fun m _ => ?_)
    refine (measurable_measure_prodMk_left (hFm m)).add ?_
    exact Finset.measurable_sum _ (fun k _ => measurable_measure_prodMk_left (hPm m k))
  -- a.e. codewords in the ball
  have hae : ∀ m : Fin M, ∀ᵐ X ∂μX, X m ∈ B := by
    intro m
    rw [ae_iff]
    have : {a : Fin M → V n | ¬ a m ∈ B} = Function.eval m ⁻¹' Bᶜ := by ext; simp
    rw [this, (measurePreserving_eval (fun _ : Fin M => μB) m).measure_preimage
      (EB_meas _ _).compl.nullMeasurableSet]
    exact unifB_compl n R
  -- bound on the fail term
  have hF : ∀ m, ∫⁻ X, μZ (Prod.mk X ⁻¹' Fail m) ∂μX ≤ Kn := by
    intro m
    calc ∫⁻ X, μZ (Prod.mk X ⁻¹' Fail m) ∂μX ≤ ∫⁻ _X, Kn ∂μX := by
          refine lintegral_mono_ae ((hae m).mono (fun X hX => ?_))
          have h1 := true_fail hn v P g β δ hP.le hβ hγ hδ (X m) ((hBmem _).1 hX)
          exact h1
      _ = Kn := by simp
  -- bound on the pass term
  have hPb : ∀ m k, k ≠ m → ∫⁻ X, μZ (Prod.mk X ⁻¹' Pass m k) ∂μX ≤ q := by
    intro m k hkm
    rw [← Measure.prod_apply (hPm m k), Measure.prod_apply_symm (hPm m k)]
    calc ∫⁻ z, μX ((fun X => (X, z)) ⁻¹' Pass m k) ∂μZ ≤ ∫⁻ _z, q ∂μZ := by
          refine lintegral_mono (fun z => ?_)
          have hc : Measurable (fun x : V n => (fun t q' => β * (g * x t q' + z t q') : V n)) := by
            fun_prop
          have hset : (fun X => (X, z)) ⁻¹' Pass m k =
              {X : Fin M → V n | X k ∈ EB ((fun x : V n => (fun t q' => β * (g * x t q' + z t q')
                : V n)) (X m)) (n * τ)} := by
            ext X; simp [hPass, EB]
          rw [hset]
          refine pass_bound μB k m hkm _ hc _ q (fun x => ?_)
          rw [← hr2]
          exact unifB_le n R r hRp hrp _
      _ = q := by simp
  -- integral of H
  have hint : ∫⁻ X, H X ∂μX ≤ M * (Kn + ((M - 1 : ℕ) : ℝ≥0∞) * q) := by
    simp only [hH]
    rw [lintegral_finset_sum]
    swap
    · intro m _
      exact (measurable_measure_prodMk_left (hFm m)).add
        (Finset.measurable_sum _ (fun k _ => measurable_measure_prodMk_left (hPm m k)))
    calc ∑ m, ∫⁻ X, (μZ (Prod.mk X ⁻¹' Fail m) +
          ∑ k ∈ Finset.univ.erase m, μZ (Prod.mk X ⁻¹' Pass m k)) ∂μX
        ≤ ∑ _m : Fin M, (Kn + ((M - 1 : ℕ) : ℝ≥0∞) * q) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [lintegral_add_left (measurable_measure_prodMk_left (hFm m)),
            lintegral_finset_sum _ (fun k _ => measurable_measure_prodMk_left (hPm m k))]
          gcongr
          · exact hF m
          · calc ∑ k ∈ Finset.univ.erase m, ∫⁻ X, μZ (Prod.mk X ⁻¹' Pass m k) ∂μX
                ≤ ∑ _k ∈ Finset.univ.erase m, q :=
                  Finset.sum_le_sum (fun k hk => hPb m k (Finset.ne_of_mem_erase hk))
              _ = ((M - 1 : ℕ) : ℝ≥0∞) * q := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = M * (Kn + ((M - 1 : ℕ) : ℝ≥0∞) * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- choose a good codebook
  have hN : μX {X | ∃ k, X k ∉ B} = 0 := by
    have : {X : Fin M → V n | ∃ k, X k ∉ B} = ⋃ k, {X | X k ∉ B} := by ext; simp
    rw [this]
    exact measure_iUnion_null (fun k => by
      have := hae k
      rw [ae_iff] at this
      exact this)
  obtain ⟨X, hXN, hXH⟩ := exists_notMem_null_le_lintegral hHm.aemeasurable hN
  refine ⟨X, fun k => ?_, ?_⟩
  · have : X k ∈ B := by
      by_contra hc
      exact hXN ⟨k, hc⟩
    exact (hBmem _).1 this
  · calc ∑ m, μZ {z | decF hM X β (n * τ) (outF g X m z) ≠ m} ≤ H X :=
          Finset.sum_le_sum (fun m _ => hpt X m)
      _ ≤ _ := hXH
      _ ≤ _ := hint

end Gc4


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gc4

open QAlgorithms.Papers.Independent.Frontier18.P04

theorem code_exists (n M : ℕ) (hn : 0 < n) (hM : 0 < M) (v : ℝ≥0) (η P β δ : ℝ)
    (hη : 0 < η) (hP : 0 < P) (hβ : 0 < β) (hγ : 0 < 1 - β * Real.sqrt η) (hδ : 0 < δ) :
    ∃ c : GaussianCode 1 1 n, (∀ i, c.messages i = M) ∧
      (∀ i, inputCost c (fun _ => 1 / (n : ℝ)) i ≤ P) ∧
      measuredBlockError c v (fun _ => η) ≤
        (16 * (1 - β * Real.sqrt η) ^ 2 * β ^ 2 * P * v +
          4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v]) / (δ ^ 2 * n) +
        ((M - 1 : ℕ) : ℝ) * (Real.sqrt (n * ((1 - β * Real.sqrt η) ^ 2 * P +
          β ^ 2 * v + δ)) / Real.sqrt (n * P)) ^ n := by
  set g := Real.sqrt η with hg
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * v + δ with hτ
  set Kc := 16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
          4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v] with hKc
  set qr := (Real.sqrt (n * τ) / Real.sqrt (n * P)) ^ n with hqr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  have hKc0 : 0 ≤ Kc := by
    have := variance_nonneg (fun w : Fin 1 → ℝ => (w 0) ^ 2) (nu v)
    positivity
  have hqr0 : 0 ≤ qr := by positivity
  obtain ⟨X, hXB, hXerr⟩ := good_codebook n M hn hM v P g β δ hP hβ hγ hδ
  let c : GaussianCode 1 1 n :=
    { messages := fun _ => M
      messagesPositive := fun _ => hM
      encode := fun _ k => X k
      decode := fun y _ => decF hM X β (n * τ) y
      measurableDecode := measurable_pi_lambda _ (fun _ => decF_meas hM X β _) }
  refine ⟨c, fun _ => rfl, ?_, ?_⟩
  · intro i
    simp only [inputCost, c, Fin.sum_univ_one]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_iff₀ hM']
    calc ∑ k : Fin M, ∑ t, 1 / (n : ℝ) * (X k t 0) ^ 2 ≤ ∑ _k : Fin M, P := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hnr]
          linarith [hXB k]
      _ = P * M := by simp [mul_comm]
  · -- error
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hset : ∀ msg : (i : Fin 1) → Fin (c.messages i),
        {z | c.decode (measuredOutput c (fun _ => η) msg z) ≠ msg} =
        {z | decF hM X β (n * τ) (outF g X (msg 0) z) ≠ msg 0} := by
      intro msg
      ext z
      simp only [Set.mem_setOf_eq]
      have hout : measuredOutput c (fun _ => η) msg z = outF g X (msg 0) z := by
        funext t q
        simp [measuredOutput, outF, c, hg]
      rw [hout]
      constructor
      · intro h1 h2
        apply h1
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        exact h2
      · intro h1 h2
        apply h1
        exact congrFun h2 0
    unfold measuredBlockError
    simp only [hset]
    have hprod : ∏ i : Fin 1, (c.messages i : ℝ) = M := by simp [c]
    rw [hprod]
    have hsum : ∑ msg : (i : Fin 1) → Fin (c.messages i),
        ((Measure.pi (fun _ : Fin n => nu v))
          {z | decF hM X β (n * τ) (outF g X (msg 0) z) ≠ msg 0}).toReal =
        ∑ k : Fin M, ((Measure.pi (fun _ : Fin n => nu v))
          {z | decF hM X β (n * τ) (outF g X k z) ≠ k}).toReal := by
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin M)) _ _ (fun msg => rfl)
    have hbn : blockNoise 1 n v = Measure.pi (fun _ : Fin n => nu v) := rfl
    rw [hbn, hsum, div_le_iff₀ hM']
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
    have hfin : (M : ℝ≥0∞) * (ENNReal.ofReal (Kc / (δ ^ 2 * n)) +
        ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal qr) ≠ ∞ := by
      refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩)
    have h1 := ENNReal.toReal_mono hfin hXerr
    refine le_trans h1 (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hqr0]
    simp only [ENNReal.toReal_natCast]
    ring

end Gc4


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gc4

open QAlgorithms.Papers.Independent.Frontier18.P04

theorem awgn_rate (v : ℝ≥0) (hv : 0 < (v : ℝ)) (η P : ℝ) (hη : 0 < η) (hP : 0 < P) (Rt : ℝ)
    (hR0 : 0 ≤ Rt) (hRC : Rt < (1 / 2) * Real.log (1 + η * P / v)) (ε : ℝ) (hε : 0 < ε)
    (n0 : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n0 ≤ n ∧ ∃ c : GaussianCode 1 1 n,
      (∀ i, inputCost c (fun _ => 1 / (n : ℝ)) i ≤ P) ∧
      measuredBlockError c v (fun _ => η) ≤ ε ∧
      ∀ i, Rt ≤ Real.log (c.messages i : ℝ) / (n : ℝ) := by
  set g := Real.sqrt η with hg
  have hgp : 0 < g := Real.sqrt_pos.2 hη
  have hg2 : g ^ 2 = η := Real.sq_sqrt hη.le
  set a := η * P with ha
  have hap : 0 < a := by positivity
  set α := a / (a + v) with hα
  set β := α / g with hβ
  have hβp : 0 < β := by positivity
  have hβg : β * g = α := by simp only [hβ]; field_simp
  have hγ : 0 < 1 - β * g := by
    rw [hβg, hα, sub_pos, div_lt_one (by positivity)]; linarith
  set L := Real.exp (2 * Rt) with hL
  have hLp : 0 < L := Real.exp_pos _
  have hLv : L * (v / (a + v)) < 1 := by
    have h1 : 2 * Rt < Real.log (1 + a / v) := by linarith
    have h2 : L < 1 + a / v := by
      rw [hL]; exact (Real.lt_log_iff_exp_lt (by positivity)).1 h1
    have h3 : 1 + a / v = (a + v) / v := by field_simp; ring
    rw [h3] at h2
    calc L * (v / (a + v)) < (a + v) / v * (v / (a + v)) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 1 := by field_simp
  set δ := P * (1 - L * (v / (a + v))) / (2 * L) with hδ
  have hδp : 0 < δ := by
    have : 0 < 1 - L * (v / (a + v)) := by linarith
    positivity
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * v + δ with hτ
  have hτeq : τ = P * v / (a + v) + δ := by
    simp only [hτ, hβg]
    have : β ^ 2 = α ^ 2 / η := by rw [hβ, div_pow, hg2]
    rw [this, hα, ha]
    field_simp
    ring
  have hτp : 0 < τ := by rw [hτeq]; positivity
  set θ := Real.exp Rt * Real.sqrt (τ / P) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    have hsq : θ ^ 2 = L * (τ / P) := by
      rw [hθ, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      simp [hL]
    have hlt : L * (τ / P) < 1 := by
      rw [hτeq]
      have : L * ((P * v / (a + v) + δ) / P) = L * (v / (a + v)) + (1 - L * (v / (a + v))) / 2 := by
        rw [hδ]; field_simp
      rw [this]; linarith
    nlinarith
  set Kc := 16 * (1 - β * Real.sqrt η) ^ 2 * β ^ 2 * P * v +
          4 * β ^ 4 * Var[fun w : Fin 1 → ℝ => (w 0) ^ 2; nu v] with hKc
  have h1 : Tendsto (fun n : ℕ => (Kc / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  have he1 := h1.eventually (Iic_mem_nhds (half_pos hε))
  have he2 := h2.eventually (Iic_mem_nhds (half_pos hε))
  have he3 := eventually_ge_atTop (max n0 1)
  obtain ⟨n, hn1, hn2, hn3⟩ := (Filter.eventually_and.2 ⟨he1, Filter.eventually_and.2 ⟨he2, he3⟩⟩).exists
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hn3)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := Real.exp Rt with hlam
  set M := ⌈lam ^ n⌉₊ with hMdef
  have hlamn : 0 < lam ^ n := by positivity
  have hM : 0 < M := Nat.ceil_pos.2 hlamn
  obtain ⟨c, hcM, hcost, herr⟩ := code_exists n M hn hM v η P β δ hη hP hβp hγ hδp
  refine ⟨n, hn, le_trans (le_max_left _ _) hn3, c, hcost, ?_, ?_⟩
  · refine le_trans herr ?_
    have hsq : Real.sqrt (n * ((1 - β * Real.sqrt η) ^ 2 * P + β ^ 2 * v + δ)) /
        Real.sqrt (n * P) = Real.sqrt (τ / P) := by
      rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ n * P)]
      congr 1
      rw [hτ]; field_simp; rw [hg]; ring
    rw [hsq]
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ lam ^ n := by
      have : (M : ℝ) < lam ^ n + 1 := Nat.ceil_lt_add_one hlamn.le
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 hM))]
      simp only [Nat.cast_one]; linarith
    have hA : Kc / (δ ^ 2 * n) = (Kc / δ ^ 2) / n := by rw [div_div]
    have hB : ((M - 1 : ℕ) : ℝ) * Real.sqrt (τ / P) ^ n ≤ θ ^ n := by
      calc ((M - 1 : ℕ) : ℝ) * Real.sqrt (τ / P) ^ n ≤ lam ^ n * Real.sqrt (τ / P) ^ n :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = θ ^ n := by rw [hθ, mul_pow]
    rw [hA]
    linarith
  · intro i
    rw [hcM i, le_div_iff₀ hnr]
    have : Real.log (lam ^ n) ≤ Real.log M :=
      Real.log_le_log hlamn (Nat.le_ceil _)
    rw [Real.log_pow, hlam, Real.log_exp] at this
    linarith

/-- Trivial one-message code. -/
theorem trivial_code (n : ℕ) (v : ℝ≥0) (η P : ℝ) (hP : 0 ≤ P) :
    ∃ c : GaussianCode 1 1 n, (∀ i, c.messages i = 1) ∧
      (∀ i, inputCost c (fun _ => 1 / (n : ℝ)) i ≤ P) ∧
      measuredBlockError c v (fun _ => η) ≤ 0 := by
  let c : GaussianCode 1 1 n :=
    { messages := fun _ => 1
      messagesPositive := fun _ => one_pos
      encode := fun _ _ _ _ => 0
      decode := fun _ _ => 0
      measurableDecode := measurable_const }
  refine ⟨c, fun _ => rfl, fun i => ?_, ?_⟩
  · simp [inputCost, c, hP]
  · have : ∀ msg : (i : Fin 1) → Fin (c.messages i),
        {z | c.decode (measuredOutput c (fun _ => η) msg z) ≠ msg} = ∅ := by
      intro msg
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      funext i
      exact Subsingleton.elim _ _
    simp [measuredBlockError, this]

theorem awgn_capacity_mem (v : ℝ≥0) (hv : 0 < (v : ℝ)) (η P : ℝ) (hη : 0 < η) (hP : 0 ≤ P) :
    (fun _ : Fin 1 => (1 / 2) * Real.log (1 + η * P / v)) ∈
      gaussianCapacity 1 v (fun _ => η) (fun _ => P) := by
  apply subset_closure
  have hC0 : 0 ≤ (1 / 2) * Real.log (1 + η * P / v) := by
    have : 0 ≤ Real.log (1 + η * P / v) := Real.log_nonneg (by
      have : 0 ≤ η * P / v := by positivity
      linarith)
    linarith
  refine ⟨fun _ => hC0, fun ε hε n0 => ?_⟩
  rcases hP.eq_or_lt with hP0 | hPp
  · -- zero power
    subst hP0
    obtain ⟨c, hcM, hcost, herr⟩ := trivial_code (max n0 1) v η 0 le_rfl
    refine ⟨max n0 1, by omega, le_max_left _ _, c, hcost, le_trans herr hε.le, fun i => ?_⟩
    simp [hcM i]; linarith
  · set C := (1 / 2) * Real.log (1 + η * P / v) with hC
    have hCp : 0 < C := by
      have : 0 < Real.log (1 + η * P / v) := Real.log_pos (by
        have : 0 < η * P / v := by positivity
        linarith)
      linarith
    obtain ⟨n, hn, hn0, c, hcost, herr, hrate⟩ := awgn_rate v hv η P hη hPp (max 0 (C - ε / 2))
      (le_max_left _ _) (max_lt hCp (by linarith)) ε hε n0
    refine ⟨n, hn, hn0, c, hcost, herr, fun i => ?_⟩
    have := hrate i
    have : C - ε / 2 ≤ max 0 (C - ε / 2) := le_max_right _ _
    linarith

end Gc4


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace Gc4
open QAlgorithms.Papers.Independent.Frontier18.P04

lemma helperSqueeze_eq (nB : ℝ) (hnB : 0 ≤ nB) : helperSqueeze nB = Real.arsinh (Real.sqrt nB) := by
  rw [helperSqueeze, Real.arsinh, Real.sq_sqrt hnB, add_comm 1 nB]

lemma sinh_helperSqueeze_sq (nB : ℝ) (hnB : 0 ≤ nB) : (Real.sinh (helperSqueeze nB)) ^ 2 = nB := by
  rw [helperSqueeze_eq nB hnB, Real.sinh_arsinh, Real.sq_sqrt hnB]

lemma helperNoise_pos (eta nB z : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    0 < helperNoise eta nB z := by
  unfold helperNoise
  have h1 : 0 < eta * Real.exp (-2 * z) := by positivity
  have h2 : 0 ≤ (1 - eta) * Real.exp (-2 * helperSqueeze nB) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma helperRate_eq (eta nA nB z : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    helperRate eta nA nB z = (1 / 2) * Real.log (1 + eta * (nA - (Real.sinh z) ^ 2) /
      ((Real.toNNReal (helperNoise eta nB z) : ℝ≥0) : ℝ)) := by
  rw [Real.coe_toNNReal _ (helperNoise_pos eta nB z heta0 heta1).le]
  unfold helperRate helperNoise
  congr 2
  have h1 : 0 < Real.exp (-2 * z) := Real.exp_pos _
  have h2 : 0 ≤ (1 - eta) * Real.exp (-2 * helperSqueeze nB) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have hd1 : 0 < Real.exp (-2 * z) + (1 - eta) * Real.exp (-2 * helperSqueeze nB) / eta := by
    have : 0 ≤ (1 - eta) * Real.exp (-2 * helperSqueeze nB) / eta := div_nonneg h2 heta0.le
    linarith
  have hd2 : 0 < eta * Real.exp (-2 * z) + (1 - eta) * Real.exp (-2 * helperSqueeze nB) := by
    have : 0 < eta * Real.exp (-2 * z) := by positivity
    linarith
  field_simp

lemma helperRate_nonneg (eta nA nB z : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hbudget : (Real.sinh z) ^ 2 ≤ nA) : 0 ≤ helperRate eta nA nB z := by
  rw [helperRate_eq eta nA nB z heta0 heta1]
  have hv := helperNoise_pos eta nB z heta0 heta1
  rw [Real.coe_toNNReal _ hv.le]
  have : 0 ≤ eta * (nA - (Real.sinh z) ^ 2) / helperNoise eta nB z :=
    div_nonneg (mul_nonneg heta0.le (by linarith)) hv.le
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + eta * (nA - (Real.sinh z) ^ 2) / helperNoise eta nB z by linarith)
  linarith

lemma helper_mem (eta nA nB z : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hbudget : (Real.sinh z) ^ 2 ≤ nA) :
    (fun _ : Fin 1 => helperRate eta nA nB z) ∈ helperCapacity eta nA nB z := by
  have hv := helperNoise_pos eta nB z heta0 heta1
  have hv' : 0 < ((Real.toNNReal (helperNoise eta nB z) : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hv.le]; exact hv
  have := awgn_capacity_mem (Real.toNNReal (helperNoise eta nB z)) hv' eta
    (nA - (Real.sinh z) ^ 2) heta0 (by linarith)
  rw [helperRate_eq eta nA nB z heta0 heta1]
  exact this

end Gc4



open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace Gc4
open QAlgorithms.Papers.Independent.Frontier18.P04
open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)

lemma sinh_sq_eq (z : ℝ) : (Real.sinh z) ^ 2 = (Real.exp (2 * z) + Real.exp (-2 * z) - 2) / 4 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (2 * z) = Real.exp z ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-2 * z) = Real.exp (-z) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]
  nlinarith [h3]

lemma exp_two_sel (nA : ℝ) (hnA : 0 < nA) : Real.exp (2 * selectedSqueeze nA) = 2 * nA + 1 := by
  unfold selectedSqueeze
  rw [show 2 * (Real.log (2 * nA + 1) / 2) = Real.log (2 * nA + 1) by ring,
    Real.exp_log (by linarith)]

lemma exp_negtwo_sel (nA : ℝ) (hnA : 0 < nA) :
    Real.exp (-2 * selectedSqueeze nA) = 1 / (2 * nA + 1) := by
  rw [show -2 * selectedSqueeze nA = -(2 * selectedSqueeze nA) by ring, Real.exp_neg,
    exp_two_sel nA hnA, one_div]

lemma sinh_sel_sq (nA : ℝ) (hnA : 0 < nA) :
    (Real.sinh (selectedSqueeze nA)) ^ 2 = nA ^ 2 / (2 * nA + 1) := by
  rw [sinh_sq_eq, exp_two_sel nA hnA, exp_negtwo_sel nA hnA]
  field_simp
  ring

lemma sel_nonneg (nA : ℝ) (hnA : 0 < nA) : 0 ≤ selectedSqueeze nA := by
  unfold selectedSqueeze
  have : 0 ≤ Real.log (2 * nA + 1) := Real.log_nonneg (by linarith)
  linarith

lemma sel_budget (nA : ℝ) (hnA : 0 < nA) : (Real.sinh (selectedSqueeze nA)) ^ 2 ≤ nA := by
  rw [sinh_sel_sq nA hnA, div_le_iff₀ (by linarith)]
  nlinarith

lemma helperSqueeze_tendsto : Tendsto helperSqueeze atTop atTop := by
  unfold helperSqueeze
  refine Real.tendsto_log_atTop.comp ?_
  exact Filter.tendsto_atTop_mono (fun x => le_add_of_nonneg_left (Real.sqrt_nonneg x))
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))

lemma exp_helper_tendsto :
    Tendsto (fun nB => Real.exp (-2 * helperSqueeze nB)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (helperSqueeze_tendsto.const_mul_atTop_of_neg (by norm_num))

lemma part2 (eta : ℝ) (heta0 : 0 < eta) (nA : ℝ) (hnA : 0 < nA) :
    Tendsto (fun nB : ℝ => helperRate eta nA nB (selectedSqueeze nA) / thermalEntropy nA)
      atTop (𝓝 (Real.log (1 + 2 * nA) / thermalEntropy nA)) := by
  refine Tendsto.div_const ?_ _
  set e1 := Real.exp (-2 * selectedSqueeze nA) with he1
  set Pst := nA - (Real.sinh (selectedSqueeze nA)) ^ 2 with hPst
  have he1p : 0 < e1 := Real.exp_pos _
  have hden : Tendsto (fun nB => e1 + (1 - eta) * Real.exp (-2 * helperSqueeze nB) / eta) atTop
      (𝓝 (e1 + (1 - eta) * 0 / eta)) :=
    tendsto_const_nhds.add ((exp_helper_tendsto.const_mul _).div_const _)
  have hd0 : e1 + (1 - eta) * 0 / eta = e1 := by ring
  rw [hd0] at hden
  have hfrac : Tendsto (fun nB => 1 + 4 * Pst / (e1 + (1 - eta) * Real.exp (-2 * helperSqueeze nB) / eta))
      atTop (𝓝 (1 + 4 * Pst / e1)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div hden he1p.ne')
  have hPst : Pst = nA * (nA + 1) / (2 * nA + 1) := by
    rw [hPst, sinh_sel_sq nA hnA]; field_simp; ring
  have hval : 1 + 4 * Pst / e1 = (1 + 2 * nA) ^ 2 := by
    rw [hPst, he1, exp_negtwo_sel nA hnA]; field_simp; ring
  have hpos : (1 + 4 * Pst / e1) ≠ 0 := by rw [hval]; positivity
  have hlog := (hfrac.log hpos).const_mul (1 / 2)
  have hlim : 1 / 2 * Real.log (1 + 4 * Pst / e1) = Real.log (1 + 2 * nA) := by
    rw [hval, Real.log_pow]; push_cast; ring
  rw [hlim] at hlog
  refine hlog.congr (fun nB => ?_)
  rfl

lemma ratio_tendsto (c : ℝ) (hc1 : 1 ≤ c) :
    Tendsto (fun x : ℝ => Real.log (1 + c * x) / thermalEntropy x) atTop (𝓝 1) := by
  have hL : Tendsto (fun x : ℝ => Real.log (x + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  set A : ℝ → ℝ := fun x => Real.log (1 + c * x) - Real.log (x + 1) with hA
  set B : ℝ → ℝ := fun x => thermalEntropy x - Real.log (x + 1) with hB
  have hAb : ∀ x : ℝ, 0 < x → 0 ≤ A x ∧ A x ≤ Real.log c := by
    intro x hx
    simp only [hA]
    constructor
    · have : Real.log (x + 1) ≤ Real.log (1 + c * x) :=
        Real.log_le_log (by linarith) (by nlinarith)
      linarith
    · have h1 : Real.log (1 + c * x) ≤ Real.log (c * (x + 1)) :=
        Real.log_le_log (by nlinarith) (by nlinarith)
      rw [Real.log_mul (by linarith) (by linarith)] at h1
      linarith
  have hBb : ∀ x : ℝ, 0 < x → 0 ≤ B x ∧ B x ≤ 1 := by
    intro x hx
    have hBe : B x = x * (Real.log (x + 1) - Real.log x) := by
      simp only [hB, thermalEntropy]; ring
    rw [hBe]
    have hd : Real.log (x + 1) - Real.log x = Real.log ((x + 1) / x) := by
      rw [Real.log_div (by linarith) hx.ne']
    constructor
    · have : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx (by linarith)
      nlinarith
    · rw [hd]
      have h1 : Real.log ((x + 1) / x) ≤ (x + 1) / x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
      rw [h2] at h1
      calc x * Real.log ((x + 1) / x) ≤ x * (1 / x) := mul_le_mul_of_nonneg_left h1 hx.le
        _ = 1 := by field_simp
  have hev : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  have hAL : Tendsto (fun x => A x / Real.log (x + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Tendsto.div_atTop (tendsto_const_nhds : Tendsto (fun _ : ℝ => Real.log c) atTop
        (𝓝 (Real.log c))) hL) ?_ ?_
    · filter_upwards [hev] with x hx
      exact div_nonneg (hAb x hx).1 (Real.log_nonneg (by linarith))
    · filter_upwards [hev] with x hx
      exact div_le_div_of_nonneg_right (hAb x hx).2 (Real.log_nonneg (by linarith))
  have hBL : Tendsto (fun x => B x / Real.log (x + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Tendsto.div_atTop (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop
        (𝓝 1)) hL) ?_ ?_
    · filter_upwards [hev] with x hx
      exact div_nonneg (hBb x hx).1 (Real.log_nonneg (by linarith))
    · filter_upwards [hev] with x hx
      exact div_le_div_of_nonneg_right (hBb x hx).2 (Real.log_nonneg (by linarith))
  have hq : Tendsto (fun x => (1 + A x / Real.log (x + 1)) / (1 + B x / Real.log (x + 1))) atTop
      (𝓝 ((1 + 0) / (1 + 0))) :=
    (tendsto_const_nhds.add hAL).div (tendsto_const_nhds.add hBL) (by norm_num)
  rw [show ((1 : ℝ) + 0) / (1 + 0) = 1 by norm_num] at hq
  refine hq.congr' ?_
  filter_upwards [hev] with x hx
  have hLp : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hB0 := (hBb x hx).1
  have e1 : Real.log (1 + c * x) = Real.log (x + 1) + A x := by simp only [hA]; ring
  have e2 : thermalEntropy x = Real.log (x + 1) + B x := by simp only [hB]; ring
  rw [e1, e2]
  field_simp

end Gc4

open QAlgorithms.Papers.Independent.Frontier18.P04 in
open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy) in
theorem solution (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (∀ nA nB : ℝ, 0 < nA → 0 ≤ nB →
      0 ≤ selectedSqueeze nA ∧ (Real.sinh (selectedSqueeze nA)) ^ 2 ≤ nA ∧
      (fun _ : Fin 1 => helperRate eta nA nB (selectedSqueeze nA))
        ∈ helperCapacity eta nA nB (selectedSqueeze nA)) ∧
    (∀ nA : ℝ, 0 < nA →
      Tendsto (fun nB : ℝ => helperRate eta nA nB (selectedSqueeze nA) / thermalEntropy nA)
        atTop (𝓝 (Real.log (1 + 2 * nA) / thermalEntropy nA))) ∧
    Tendsto (fun nA : ℝ => Real.log (1 + 2 * nA) / thermalEntropy nA)
      atTop (𝓝 1) :=
  ⟨fun nA nB hnA _ => ⟨Gc4.sel_nonneg nA hnA, Gc4.sel_budget nA hnA,
    Gc4.helper_mem eta nA nB _ heta0 heta1 (Gc4.sel_budget nA hnA)⟩,
   fun nA hnA => Gc4.part2 eta heta0 nA hnA,
   Gc4.ratio_tendsto 2 (by norm_num)⟩
