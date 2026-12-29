import Definitions.Def_QAlgorithms_Papers_Independent_Frontier18_P04

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped BigOperators Topology NNReal ENNReal Pointwise

open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

abbrev W (d n : ℕ) := Fin n → Fin d → ℝ

def EB {d n : ℕ} (c : W d n) (s : ℝ) : Set (W d n) :=
  {x | ∑ t, ∑ q, (x t q - c t q) ^ 2 ≤ s}

instance instWHaar (d n : ℕ) : (volume : Measure (W d n)).IsAddHaarMeasure := by
  rw [volume_pi]
  exact Measure.pi.isAddHaarMeasure _

lemma finrank_W (d n : ℕ) : Module.finrank ℝ (W d n) = n * d := by
  rw [Module.finrank_pi_fintype]; simp

lemma EB_meas {d n : ℕ} (c : W d n) (s : ℝ) : MeasurableSet (EB c s) := by
  unfold EB
  exact measurableSet_le (by fun_prop) measurable_const

lemma EB_zero_smul {d n : ℕ} (r : ℝ) (hr : 0 < r) :
    EB (0 : W d n) (r ^ 2) = r • EB (0 : W d n) 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hr)]
  simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
  have h : ∑ t, ∑ q, (r⁻¹ * x t q) ^ 2 = (∑ t, ∑ q, (x t q) ^ 2) / r ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    field_simp
  rw [h, div_le_one (by positivity)]

lemma EB_translate {d n : ℕ} (c : W d n) (s : ℝ) :
    EB c s = (fun x => x + (-c)) ⁻¹' EB 0 s := by
  ext x
  simp [EB, sub_eq_add_neg]

lemma vol_EB {d n : ℕ} (c : W d n) (r : ℝ) (hr : 0 < r) :
    volume (EB c (r ^ 2)) = ENNReal.ofReal (r ^ (n * d)) * volume (EB (0 : W d n) 1) := by
  rw [EB_translate, measure_preimage_add_right, EB_zero_smul r hr, Measure.addHaar_smul,
    finrank_W, abs_of_pos (by positivity)]

lemma vol_EB_one_pos (d n : ℕ) : volume (EB (0 : W d n) 1) ≠ 0 := by
  have hopen : IsOpen {x : W d n | ∑ t, ∑ q, (x t q) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hne : ({x : W d n | ∑ t, ∑ q, (x t q) ^ 2 < 1} : Set (W d n)).Nonempty := ⟨0, by simp⟩
  have hsub : {x : W d n | ∑ t, ∑ q, (x t q) ^ 2 < 1} ⊆ EB (0 : W d n) 1 := by
    intro x hx
    simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero] at hx ⊢
    exact hx.le
  exact ne_of_gt (lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub))

lemma sq_le_dsum {d n : ℕ} (x : W d n) (t : Fin n) (q : Fin d) :
    (x t q) ^ 2 ≤ ∑ s, ∑ p, (x s p) ^ 2 := by
  calc (x t q) ^ 2 ≤ ∑ p, (x t p) ^ 2 :=
        Finset.single_le_sum (f := fun p => (x t p) ^ 2) (fun p _ => sq_nonneg _)
          (Finset.mem_univ q)
    _ ≤ ∑ s, ∑ p, (x s p) ^ 2 :=
        Finset.single_le_sum (f := fun s => ∑ p, (x s p) ^ 2)
          (fun s _ => Finset.sum_nonneg (fun p _ => sq_nonneg _)) (Finset.mem_univ t)

lemma vol_EB_one_lt_top (d n : ℕ) : volume (EB (0 : W d n) 1) ≠ ∞ := by
  have hsub : EB (0 : W d n) 1 ⊆ Metric.closedBall 0 1 := by
    intro x hx
    simp only [EB, Set.mem_setOf_eq, Pi.zero_apply, sub_zero] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun t => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun q => ?_)
    have h1 : (x t q) ^ 2 ≤ 1 := le_trans (sq_le_dsum x t q) hx
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

section pi
variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

lemma pi_sum_memLp (X : Fin k → Ω → ℝ) (hX : ∀ t, MemLp (X t) 2 ν) :
    MemLp (fun ω : Fin k → Ω => ∑ t, X t (ω t)) 2 (Measure.pi (fun _ : Fin k => ν)) :=
  memLp_finsetSum _ (fun t _ => (hX t).comp_measurePreserving (measurePreserving_eval _ t))

lemma pi_sum_integral (X : Fin k → Ω → ℝ) (hX : ∀ t, Integrable (X t) ν) :
    ∫ ω, ∑ t, X t (ω t) ∂(Measure.pi (fun _ : Fin k => ν)) = ∑ t, ∫ u, X t u ∂ν := by
  rw [integral_finsetSum]
  swap
  · intro t _
    exact (measurePreserving_eval (fun _ : Fin k => ν) t).integrable_comp_of_integrable (hX t)
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have he := (measurePreserving_eval (fun _ : Fin k => ν) t)
  have h1 : ∫ u, X t u ∂((Measure.pi (fun _ : Fin k => ν)).map (Function.eval t)) =
      ∫ ω, X t (ω t) ∂(Measure.pi (fun _ : Fin k => ν)) :=
    integral_map he.measurable.aemeasurable (by rw [he.map_eq]; exact (hX t).aestronglyMeasurable)
  rw [he.map_eq] at h1
  exact h1.symm

lemma pi_sum_var (X : Fin k → Ω → ℝ) (hX : ∀ t, MemLp (X t) 2 ν) :
    Var[fun ω : Fin k → Ω => ∑ t, X t (ω t); Measure.pi (fun _ : Fin k => ν)] =
      ∑ t, Var[X t; ν] := by
  have h := variance_sum_pi (μ := fun _ : Fin k => ν) hX
  rw [← h]
  congr 1
  ext ω; simp [Finset.sum_apply]

lemma pi_cheb (X : Fin k → Ω → ℝ) (hX : ∀ t, MemLp (X t) 2 ν) {c : ℝ} (hc : 0 < c) :
    (Measure.pi (fun _ : Fin k => ν)) {ω | c ≤ |(∑ t, X t (ω t)) - ∑ t, ∫ u, X t u ∂ν|}
      ≤ ENNReal.ofReal ((∑ t, Var[X t; ν]) / c ^ 2) := by
  have key := meas_ge_le_variance_div_sq (pi_sum_memLp ν X hX) hc
  rw [pi_sum_integral ν X (fun t => (hX t).integrable one_le_two), pi_sum_var ν X hX] at key
  exact key

end pi

section gauss
variable (v : ℝ≥0)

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

noncomputable abbrev nuD (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 v)

/-- variance of the squared Gaussian. -/
noncomputable def V2 : ℝ := Var[fun u : ℝ => u ^ 2; gaussianReal 0 v]

lemma V2_nonneg : 0 ≤ V2 v := variance_nonneg _ _

end gauss

lemma true_fail {d n : ℕ} (hn : 0 < n) (v : ℝ≥0) (P g β δ : ℝ) (hβ : 0 < β)
    (hγ : 0 < 1 - β * g) (hδ : 0 < δ) (x : W d n) (hx : ∑ t, ∑ q, (x t q) ^ 2 ≤ n * P) :
    (Measure.pi (fun _ : Fin n => nuD v d))
      {z | (n : ℝ) * ((1 - β * g) ^ 2 * P + β ^ 2 * (d * v) + δ) <
        ∑ t, ∑ q, (x t q - β * (g * x t q + z t q)) ^ 2}
    ≤ ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * (d * V2 v)) / (δ ^ 2 * n)) := by
  set γ := 1 - β * g with hγdef
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  set c1 : ℝ := n * δ / (4 * γ * β) with hc1
  set c2 : ℝ := n * δ / (2 * β ^ 2) with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set X1 : Fin n → (Fin d → ℝ) → ℝ := fun t w => ∑ q, x t q * w q with hX1
  set X2 : Fin n → (Fin d → ℝ) → ℝ := fun _ w => ∑ q, (w q) ^ 2 with hX2
  have hlin : ∀ t q, MemLp (fun u : ℝ => x t q * u) 2 (gaussianReal 0 v) :=
    fun t q => (gauss_memLp_id v).const_mul _
  have hX1m : ∀ t, MemLp (X1 t) 2 (nuD v d) := fun t =>
    pi_sum_memLp (gaussianReal 0 v) (fun q u => x t q * u) (hlin t)
  have hX2m : ∀ t, MemLp (X2 t) 2 (nuD v d) := fun t =>
    pi_sum_memLp (gaussianReal 0 v) (fun _ u => u ^ 2) (fun _ => gauss_memLp_sq v)
  have hI1 : ∀ t, ∫ w, X1 t w ∂(nuD v d) = 0 := by
    intro t
    simp only [hX1]
    rw [pi_sum_integral (gaussianReal 0 v) (fun q u => x t q * u)
      (fun q => (hlin t q).integrable one_le_two)]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    show ∫ u, x t q * u ∂(gaussianReal 0 v) = 0
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hI2 : ∀ t, ∫ w, X2 t w ∂(nuD v d) = d * v := by
    intro t
    simp only [hX2]
    rw [pi_sum_integral (gaussianReal 0 v) (fun _ u => u ^ 2)
      (fun _ => (gauss_memLp_sq v).integrable one_le_two)]
    have hq : ∀ q : Fin d, ∫ u, (fun (_ : Fin d) (u : ℝ) => u ^ 2) q u ∂(gaussianReal 0 v) = v :=
      fun q => gauss_mean_sq v
    rw [Finset.sum_congr rfl (fun q _ => hq q)]
    simp
  have hA := pi_cheb (nuD v d) X1 hX1m hc1p
  have hB := pi_cheb (nuD v d) X2 hX2m hc2p
  simp only [hI1, hI2, Finset.sum_const_zero, sub_zero] at hA hB
  have hV1 : ∑ t, Var[X1 t; nuD v d] ≤ n * P * v := by
    have : ∀ t, Var[X1 t; nuD v d] = (∑ q, (x t q) ^ 2) * v := by
      intro t
      rw [hX1, pi_sum_var (gaussianReal 0 v) (fun q u => x t q * u) (hlin t), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [variance_const_mul, variance_fun_id_gaussianReal]
    simp only [this, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hx hv
  have hV2' : ∑ t, Var[X2 t; nuD v d] = n * (d * V2 v) := by
    have : ∀ t, Var[X2 t; nuD v d] = d * V2 v := by
      intro t
      rw [hX2, pi_sum_var (gaussianReal 0 v) (fun _ u => u ^ 2) (fun _ => gauss_memLp_sq v)]
      simp [V2]
    simp [this]
  have hsub : {z : W d n | (n : ℝ) * (γ ^ 2 * P + β ^ 2 * (d * v) + δ) <
        ∑ t, ∑ q, (x t q - β * (g * x t q + z t q)) ^ 2} ⊆
      {ω | c1 ≤ |∑ t, X1 t (ω t)|} ∪
        {ω | c2 ≤ |∑ t, X2 t (ω t) - ∑ _t : Fin n, (d * (v : ℝ))|} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    by_contra hcon
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hexp : ∀ t q, (x t q - β * (g * x t q + z t q)) ^ 2 =
        γ ^ 2 * (x t q) ^ 2 - 2 * γ * β * (x t q * z t q) + β ^ 2 * (z t q) ^ 2 := by
      intro t q; simp only [hγdef]; ring
    have hsum : ∑ t, ∑ q, (x t q - β * (g * x t q + z t q)) ^ 2 =
        γ ^ 2 * (∑ t, ∑ q, (x t q) ^ 2) - 2 * γ * β * (∑ t, ∑ q, x t q * z t q) +
          β ^ 2 * (∑ t, ∑ q, (z t q) ^ 2) := by
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum] at hz
    simp only [hX1, hX2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
    have e1 := (abs_lt.1 h1).1
    have e2 := (abs_lt.1 h2).2
    have hγβ : 0 < 2 * γ * β := by positivity
    have f1 : -(2 * γ * β * ∑ t, ∑ q, x t q * z t q) < 2 * γ * β * c1 := by nlinarith
    have f2 : β ^ 2 * ∑ t, ∑ q, (z t q) ^ 2 < β ^ 2 * (n * (d * v) + c2) := by
      have : ∑ t, ∑ q, (z t q) ^ 2 < n * (d * v) + c2 := by linarith
      exact mul_lt_mul_of_pos_left this (by positivity)
    have f3 : γ ^ 2 * ∑ t, ∑ q, (x t q) ^ 2 ≤ γ ^ 2 * (n * P) :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    have g1 : 2 * γ * β * c1 = n * δ / 2 := by
      simp only [hc1]; field_simp; ring
    have g2 : β ^ 2 * c2 = n * δ / 2 := by
      simp only [hc2]; field_simp
    nlinarith
  have hVn1 : 0 ≤ (∑ t, Var[X1 t; nuD v d]) / c1 ^ 2 :=
    div_nonneg (Finset.sum_nonneg (fun t _ => variance_nonneg _ _)) (sq_nonneg _)
  have hVn2 : 0 ≤ (∑ t, Var[X2 t; nuD v d]) / c2 ^ 2 :=
    div_nonneg (Finset.sum_nonneg (fun t _ => variance_nonneg _ _)) (sq_nonneg _)
  calc _ ≤ (Measure.pi (fun _ : Fin n => nuD v d)) ({ω | c1 ≤ |∑ t, X1 t (ω t)|} ∪
        {ω | c2 ≤ |∑ t, X2 t (ω t) - ∑ _t : Fin n, (d * (v : ℝ))|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((∑ t, Var[X1 t; nuD v d]) / c1 ^ 2) +
        ENNReal.ofReal ((∑ t, Var[X2 t; nuD v d]) / c2 ^ 2) := add_le_add hA hB
    _ = ENNReal.ofReal ((∑ t, Var[X1 t; nuD v d]) / c1 ^ 2 +
          (∑ t, Var[X2 t; nuD v d]) / c2 ^ 2) := by
        rw [ENNReal.ofReal_add hVn1 hVn2]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [hV2']
        have k1 : (∑ t, Var[X1 t; nuD v d]) / c1 ^ 2 ≤ n * P * v / c1 ^ 2 :=
          div_le_div_of_nonneg_right hV1 (by positivity)
        have k2 : n * P * v / c1 ^ 2 + n * (d * V2 v) / c2 ^ 2 =
            (16 * γ ^ 2 * β ^ 2 * P * v + 4 * β ^ 4 * (d * V2 v)) / (δ ^ 2 * n) := by
          simp only [hc1, hc2]
          field_simp
          ring
        linarith

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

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

lemma vol_EB_zero_ne {d n : ℕ} (R : ℝ) (hR : 0 < R) : volume (EB (0 : W d n) (R ^ 2)) ≠ 0 := by
  rw [vol_EB 0 R hR]
  exact mul_ne_zero (by simp; positivity) (vol_EB_one_pos d n)

lemma vol_EB_zero_ne_top {d n : ℕ} (R : ℝ) (hR : 0 < R) : volume (EB (0 : W d n) (R ^ 2)) ≠ ∞ := by
  rw [vol_EB 0 R hR]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vol_EB_one_lt_top d n)

lemma unifB_prob (d n : ℕ) (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure ((volume : Measure (W d n))[|EB 0 (R ^ 2)]) :=
  cond_isProbabilityMeasure_of_finite (vol_EB_zero_ne R hR) (vol_EB_zero_ne_top R hR)

lemma unifB_compl (d n : ℕ) (R : ℝ) :
    ((volume : Measure (W d n))[|EB 0 (R ^ 2)]) (EB 0 (R ^ 2))ᶜ = 0 := by
  rw [cond_apply (EB_meas _ _)]
  simp

lemma unifB_le (d n : ℕ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (c : W d n) :
    ((volume : Measure (W d n))[|EB 0 (R ^ 2)]) (EB c (r ^ 2)) ≤
      ENNReal.ofReal ((r / R) ^ (n * d)) := by
  rw [cond_apply (EB_meas _ _)]
  calc (volume (EB (0 : W d n) (R ^ 2)))⁻¹ * volume (EB 0 (R ^ 2) ∩ EB c (r ^ 2))
      ≤ (volume (EB (0 : W d n) (R ^ 2)))⁻¹ * volume (EB c (r ^ 2)) := by
        gcongr; exact Set.inter_subset_right
    _ = ENNReal.ofReal ((r / R) ^ (n * d)) := by
        rw [vol_EB 0 R hR, vol_EB c r hr]
        have hw0 := vol_EB_one_pos d n
        have hwt := vol_EB_one_lt_top d n
        have hR0 : ENNReal.ofReal (R ^ (n * d)) ≠ 0 := by simp; positivity
        rw [ENNReal.mul_inv (Or.inl hR0) (Or.inl ENNReal.ofReal_ne_top)]
        calc (ENNReal.ofReal (R ^ (n * d)))⁻¹ * (volume (EB (0 : W d n) 1))⁻¹ *
              (ENNReal.ofReal (r ^ (n * d)) * volume (EB (0 : W d n) 1))
            = ENNReal.ofReal (r ^ (n * d)) * (ENNReal.ofReal (R ^ (n * d)))⁻¹ *
              ((volume (EB (0 : W d n) 1))⁻¹ * volume (EB (0 : W d n) 1)) := by ring
          _ = ENNReal.ofReal (r ^ (n * d)) / ENNReal.ofReal (R ^ (n * d)) := by
              rw [ENNReal.inv_mul_cancel hw0 hwt, mul_one, div_eq_mul_inv]
          _ = ENNReal.ofReal ((r / R) ^ (n * d)) := by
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

lemma pass_bound {d n M : ℕ} (μ : Measure (W d n)) [IsProbabilityMeasure μ] (k m : Fin M)
    (hkm : k ≠ m) (c : W d n → W d n) (hc : Measurable c) (s : ℝ) (q : ℝ≥0∞)
    (hq : ∀ x, μ (EB (c x) s) ≤ q) :
    (Measure.pi (fun _ : Fin M => μ)) {X | X k ∈ EB (c (X m)) s} ≤ q := by
  set T : Set (W d n × W d n) := {p | ∑ t, ∑ q, (p.1 t q - c p.2 t q) ^ 2 ≤ s} with hTdef
  have hT : MeasurableSet T := by
    refine measurableSet_le ?_ measurable_const
    refine Finset.measurable_sum _ (fun t _ => Finset.measurable_sum _ (fun q _ => ?_))
    have h1 : Measurable fun p : W d n × W d n => p.1 t q :=
      (measurable_pi_apply q).comp ((measurable_pi_apply t).comp measurable_fst)
    have h2 : Measurable fun p : W d n × W d n => c p.2 t q :=
      (measurable_pi_apply q).comp ((measurable_pi_apply t).comp (hc.comp measurable_snd))
    exact (h1.sub h2).pow_const 2
  have hmeas : Measurable (fun X : Fin M → W d n => (X k, X m)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply m)
  have hpre : {X : Fin M → W d n | X k ∈ EB (c (X m)) s} = (fun X => (X k, X m)) ⁻¹' T := by
    ext X; simp [EB, hTdef]
  rw [hpre, ← Measure.map_apply hmeas hT, pair_law μ k m hkm, Measure.prod_apply_symm hT]
  calc ∫⁻ x, μ ((fun x' => (x', x)) ⁻¹' T) ∂μ ≤ ∫⁻ _x, q ∂μ := by
        refine lintegral_mono (fun x => ?_)
        have : (fun x' => (x', x)) ⁻¹' T = EB (c x) s := by ext x'; simp [EB, hTdef]
        rw [this]; exact hq x
    _ = q := by simp

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

def pset {d n M : ℕ} (X : Fin M → W d n) (β s : ℝ) (k : Fin M) : Set (W d n) :=
  {y | ∑ t, ∑ q, (X k t q - β * y t q) ^ 2 ≤ s}

lemma pset_meas {d n M : ℕ} (X : Fin M → W d n) (β s : ℝ) (k : Fin M) :
    MeasurableSet (pset X β s k) := by
  unfold pset
  exact measurableSet_le (by fun_prop) measurable_const

noncomputable def decF {d n M : ℕ} (hM : 0 < M) (X : Fin M → W d n) (β s : ℝ) : W d n → Fin M :=
  decAux (pset X β s) ⟨0, hM⟩ (List.finRange M)

lemma decF_meas {d n M : ℕ} (hM : 0 < M) (X : Fin M → W d n) (β s : ℝ) :
    Measurable (decF hM X β s) :=
  decAux_meas _ (pset_meas X β s) _ _

def outF {d n M : ℕ} (g : ℝ) (X : Fin M → W d n) (m : Fin M) (z : W d n) : W d n :=
  fun t q => g * X m t q + z t q

lemma meas_coord {d n M : ℕ} (k : Fin M) (t : Fin n) (q : Fin d) :
    Measurable (fun p : (Fin M → W d n) × W d n => p.1 k t q) :=
  (measurable_pi_apply q).comp ((measurable_pi_apply t).comp
    ((measurable_pi_apply k).comp measurable_fst))

lemma meas_coord2 {d n M : ℕ} (t : Fin n) (q : Fin d) :
    Measurable (fun p : (Fin M → W d n) × W d n => p.2 t q) :=
  (measurable_pi_apply q).comp ((measurable_pi_apply t).comp measurable_snd)

theorem good_codebook (d n M : ℕ) (hn : 0 < n) (hM : 0 < M) (v : ℝ≥0) (P g β δ : ℝ)
    (hP : 0 < P) (hβ : 0 < β) (hγ : 0 < 1 - β * g) (hδ : 0 < δ) :
    ∃ X : Fin M → W d n, (∀ k, ∑ t, ∑ q, (X k t q) ^ 2 ≤ n * P) ∧
      ∑ m, (Measure.pi (fun _ : Fin n => nuD v d))
        {z | decF hM X β (n * ((1 - β * g) ^ 2 * P + β ^ 2 * (d * v) + δ)) (outF g X m z) ≠ m}
      ≤ M * (ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * (d * V2 v)) / (δ ^ 2 * n)) +
        ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((Real.sqrt (n * ((1 - β * g) ^ 2 * P +
          β ^ 2 * (d * v) + δ)) / Real.sqrt (n * P)) ^ (n * d))) := by
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * (d * v) + δ with hτ
  set Kn := ENNReal.ofReal ((16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
        4 * β ^ 4 * (d * V2 v)) / (δ ^ 2 * n)) with hKn
  set R := Real.sqrt (n * P) with hR
  set r := Real.sqrt (n * τ) with hr
  set q := ENNReal.ofReal ((r / R) ^ (n * d)) with hq
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  have hτp : 0 < τ := by positivity
  have hRp : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hrp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = n * P := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = n * τ := Real.sq_sqrt (by positivity)
  set B : Set (W d n) := EB 0 (R ^ 2) with hB
  set μB : Measure (W d n) := (volume : Measure (W d n))[|B] with hμB
  have : IsProbabilityMeasure μB := unifB_prob d n R hRp
  set μX : Measure (Fin M → W d n) := Measure.pi (fun _ : Fin M => μB) with hμX
  set μZ : Measure (W d n) := Measure.pi (fun _ : Fin n => nuD v d) with hμZ
  have hBmem : ∀ x : W d n, x ∈ B ↔ ∑ t, ∑ q, (x t q) ^ 2 ≤ n * P := by
    intro x; simp [hB, EB, hR2]
  set Fail : Fin M → Set ((Fin M → W d n) × W d n) := fun m =>
    {p | (n : ℝ) * τ < ∑ t, ∑ q, (p.1 m t q - β * (g * p.1 m t q + p.2 t q)) ^ 2} with hFail
  set Pass : Fin M → Fin M → Set ((Fin M → W d n) × W d n) := fun m k =>
    {p | ∑ t, ∑ q, (p.1 k t q - β * (g * p.1 m t q + p.2 t q)) ^ 2 ≤ (n : ℝ) * τ} with hPass
  have hFm : ∀ m, MeasurableSet (Fail m) := by
    intro m
    refine measurableSet_lt measurable_const (Finset.measurable_sum _ (fun t _ =>
      Finset.measurable_sum _ (fun q _ => ?_)))
    exact ((meas_coord m t q).sub (measurable_const.mul
      ((measurable_const.mul (meas_coord m t q)).add (meas_coord2 t q)))).pow_const 2
  have hPm : ∀ m k, MeasurableSet (Pass m k) := by
    intro m k
    refine measurableSet_le (Finset.measurable_sum _ (fun t _ =>
      Finset.measurable_sum _ (fun q _ => ?_))) measurable_const
    exact ((meas_coord k t q).sub (measurable_const.mul
      ((measurable_const.mul (meas_coord m t q)).add (meas_coord2 t q)))).pow_const 2
  set H : (Fin M → W d n) → ℝ≥0∞ := fun X => ∑ m, (μZ (Prod.mk X ⁻¹' Fail m) +
      ∑ k ∈ Finset.univ.erase m, μZ (Prod.mk X ⁻¹' Pass m k)) with hH
  -- pointwise bound
  have hpt : ∀ X : Fin M → W d n, ∀ m : Fin M,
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
    have : {a : Fin M → W d n | ¬ a m ∈ B} = Function.eval m ⁻¹' Bᶜ := by ext; simp
    rw [this, (measurePreserving_eval (fun _ : Fin M => μB) m).measure_preimage
      (EB_meas _ _).compl.nullMeasurableSet]
    exact unifB_compl d n R
  -- bound on the fail term
  have hF : ∀ m, ∫⁻ X, μZ (Prod.mk X ⁻¹' Fail m) ∂μX ≤ Kn := by
    intro m
    calc ∫⁻ X, μZ (Prod.mk X ⁻¹' Fail m) ∂μX ≤ ∫⁻ _X, Kn ∂μX := by
          refine lintegral_mono_ae ((hae m).mono (fun X hX => ?_))
          have h1 := true_fail hn v P g β δ hβ hγ hδ (X m) ((hBmem _).1 hX)
          exact h1
      _ = Kn := by simp
  -- bound on the pass term
  have hPb : ∀ m k, k ≠ m → ∫⁻ X, μZ (Prod.mk X ⁻¹' Pass m k) ∂μX ≤ q := by
    intro m k hkm
    rw [← Measure.prod_apply (hPm m k), Measure.prod_apply_symm (hPm m k)]
    calc ∫⁻ z, μX ((fun X => (X, z)) ⁻¹' Pass m k) ∂μZ ≤ ∫⁻ _z, q ∂μZ := by
          refine lintegral_mono (fun z => ?_)
          have hc : Measurable (fun x : W d n => (fun t q' => β * (g * x t q' + z t q') : W d n)) := by
            fun_prop
          have hset : (fun X => (X, z)) ⁻¹' Pass m k =
              {X : Fin M → W d n | X k ∈ EB ((fun x : W d n => (fun t q' => β * (g * x t q' + z t q')
                : W d n)) (X m)) (n * τ)} := by
            ext X; simp [hPass, EB]
          rw [hset]
          refine pass_bound μB k m hkm _ hc _ q (fun x => ?_)
          rw [← hr2]
          exact unifB_le d n R r hRp hrp _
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
    have : {X : Fin M → W d n | ∃ k, X k ∉ B} = ⋃ k, {X | X k ∉ B} := by ext; simp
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

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

structure SCode (d k : ℕ) where
  M : ℕ
  hM : 0 < M
  enc : Fin M → W d k
  dec : W d k → Fin M
  hdec : Measurable dec

noncomputable def SCode.err {d k : ℕ} (c : SCode d k) (v : ℝ≥0) (η : ℝ) : ℝ :=
  (∑ a : Fin c.M, ((blockNoise d k v)
    {w | c.dec (fun t q => Real.sqrt η * c.enc a t q + w t q) ≠ a}).toReal) / c.M

noncomputable def SCode.energy {d k : ℕ} (c : SCode d k) : ℝ :=
  (∑ a : Fin c.M, ∑ t, ∑ q, (c.enc a t q) ^ 2) / c.M

lemma SCode.energy_nonneg {d k : ℕ} (c : SCode d k) : 0 ≤ c.energy := by
  unfold SCode.energy
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) (Nat.cast_nonneg _)

lemma SCode.err_nonneg {d k : ℕ} (c : SCode d k) (v : ℝ≥0) (η : ℝ) : 0 ≤ c.err v η := by
  unfold SCode.err
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Nat.cast_nonneg _)

noncomputable def SCode.triv (d k : ℕ) : SCode d k where
  M := 1
  hM := one_pos
  enc := fun _ => 0
  dec := fun _ => 0
  hdec := measurable_const

lemma SCode.triv_energy (d k : ℕ) : (SCode.triv d k).energy = 0 := by
  simp [SCode.energy, SCode.triv]

lemma SCode.triv_err (d k : ℕ) (v : ℝ≥0) (η : ℝ) : (SCode.triv d k).err v η = 0 := by
  have : ∀ a : Fin 1, {w : W d k | (0 : Fin 1) ≠ a} = ∅ := by
    intro a; ext w; simp [Subsingleton.elim a 0]
  simp [SCode.err, SCode.triv, this]

theorem scode_exists (d n M : ℕ) (hn : 0 < n) (hM : 0 < M) (v : ℝ≥0) (η P β δ : ℝ)
    (hP : 0 < P) (hβ : 0 < β) (hγ : 0 < 1 - β * Real.sqrt η) (hδ : 0 < δ) :
    ∃ c : SCode d n, c.M = M ∧ c.energy ≤ n * P ∧
      c.err v η ≤
        (16 * (1 - β * Real.sqrt η) ^ 2 * β ^ 2 * P * v +
          4 * β ^ 4 * (d * V2 v)) / (δ ^ 2 * n) +
        ((M - 1 : ℕ) : ℝ) * (Real.sqrt (n * ((1 - β * Real.sqrt η) ^ 2 * P +
          β ^ 2 * (d * v) + δ)) / Real.sqrt (n * P)) ^ (n * d) := by
  set g := Real.sqrt η with hg
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * (d * v) + δ with hτ
  set Kc := 16 * (1 - β * g) ^ 2 * β ^ 2 * P * v +
          4 * β ^ 4 * (d * V2 v) with hKc
  set qr := (Real.sqrt (n * τ) / Real.sqrt (n * P)) ^ (n * d) with hqr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (0 : ℝ) ≤ v := v.2
  have hKc0 : 0 ≤ Kc := by
    have := V2_nonneg v
    positivity
  have hqr0 : 0 ≤ qr := by positivity
  obtain ⟨X, hXB, hXerr⟩ := good_codebook d n M hn hM v P g β δ hP hβ hγ hδ
  refine ⟨⟨M, hM, X, decF hM X β (n * τ), decF_meas hM X β _⟩, rfl, ?_, ?_⟩
  · simp only [SCode.energy]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_iff₀ hM']
    calc ∑ k : Fin M, ∑ t, ∑ q, (X k t q) ^ 2 ≤ ∑ _k : Fin M, (n * P) :=
          Finset.sum_le_sum (fun k _ => hXB k)
      _ = n * P * M := by simp [mul_comm]
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    simp only [SCode.err]
    have hbn : blockNoise d n v = Measure.pi (fun _ : Fin n => nuD v d) := rfl
    rw [hbn, div_le_iff₀ hM']
    rw [← ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
    have hfin : (M : ℝ≥0∞) * (ENNReal.ofReal (Kc / (δ ^ 2 * n)) +
        ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal qr) ≠ ∞ := by
      refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩)
    have h1 := ENNReal.toReal_mono hfin hXerr
    refine le_trans (le_of_eq ?_) (le_trans h1 (le_of_eq ?_))
    · rfl
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hqr0]
    simp only [ENNReal.toReal_natCast]
    ring

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

theorem scode_rate_ev (d : ℕ) (hd : 0 < d) (v : ℝ≥0) (hv : 0 < (v : ℝ)) (η P : ℝ) (hη : 0 < η)
    (hP : 0 < P) (Rt : ℝ) (hR0 : 0 ≤ Rt)
    (hRC : Rt < (d / 2) * Real.log (1 + η * P / (d * v))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : SCode d n,
      c.energy ≤ n * P ∧ c.err v η ≤ ε ∧ Rt * n ≤ Real.log (c.M : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set v' : ℝ := d * v with hv'
  have hv'p : 0 < v' := by positivity
  set g := Real.sqrt η with hg
  have hgp : 0 < g := Real.sqrt_pos.2 hη
  have hg2 : g ^ 2 = η := Real.sq_sqrt hη.le
  set a := η * P with ha
  have hap : 0 < a := by positivity
  set α := a / (a + v') with hα
  set β := α / g with hβ
  have hβp : 0 < β := by positivity
  have hβg : β * g = α := by simp only [hβ]; field_simp
  have hγ : 0 < 1 - β * g := by
    rw [hβg, hα, sub_pos, div_lt_one (by positivity)]; linarith
  set L := Real.exp (2 * Rt / d) with hL
  have hLp : 0 < L := Real.exp_pos _
  have hLv : L * (v' / (a + v')) < 1 := by
    have h1 : 2 * Rt / d < Real.log (1 + a / v') := by
      rw [div_lt_iff₀ hdr]; nlinarith
    have h2 : L < 1 + a / v' := by
      rw [hL]; exact (Real.lt_log_iff_exp_lt (by positivity)).1 h1
    have h3 : 1 + a / v' = (a + v') / v' := by field_simp; ring
    rw [h3] at h2
    calc L * (v' / (a + v')) < (a + v') / v' * (v' / (a + v')) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 1 := by field_simp
  set δ := P * (1 - L * (v' / (a + v'))) / (2 * L) with hδ
  have hδp : 0 < δ := by
    have : 0 < 1 - L * (v' / (a + v')) := by linarith
    positivity
  set τ := (1 - β * g) ^ 2 * P + β ^ 2 * v' + δ with hτ
  have hτeq : τ = P * v' / (a + v') + δ := by
    simp only [hτ, hβg]
    have : β ^ 2 = α ^ 2 / η := by rw [hβ, div_pow, hg2]
    rw [this, hα, ha]
    field_simp
    ring
  have hτp : 0 < τ := by rw [hτeq]; positivity
  set base := Real.exp (Rt / d) * Real.sqrt (τ / P) with hbase
  have hb0 : 0 ≤ base := by positivity
  have hb1 : base < 1 := by
    have hsq : base ^ 2 = L * (τ / P) := by
      rw [hbase, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, hL]
      congr 2; push_cast; ring
    have hlt : L * (τ / P) < 1 := by
      rw [hτeq]
      have : L * ((P * v' / (a + v') + δ) / P) =
          L * (v' / (a + v')) + (1 - L * (v' / (a + v'))) / 2 := by
        rw [hδ]; field_simp
      rw [this]; linarith
    nlinarith
  set θ := base ^ d with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := pow_lt_one₀ hb0 hb1 hd.ne'
  set Kc := 16 * (1 - β * Real.sqrt η) ^ 2 * β ^ 2 * P * v + 4 * β ^ 4 * (d * V2 v) with hKc
  have h1 : Tendsto (fun n : ℕ => (Kc / δ ^ 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  have he1 := h1.eventually (Iic_mem_nhds (half_pos hε))
  have he2 := h2.eventually (Iic_mem_nhds (half_pos hε))
  have he3 := eventually_ge_atTop 1
  filter_upwards [he1, he2, he3] with n hn1 hn2 hn3
  have hn : 0 < n := hn3
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := Real.exp Rt with hlam
  set M := ⌈lam ^ n⌉₊ with hMdef
  have hlamn : 0 < lam ^ n := by positivity
  have hM : 0 < M := Nat.ceil_pos.2 hlamn
  obtain ⟨c, hcM, hcost, herr⟩ := scode_exists d n M hn hM v η P β δ hP hβp hγ hδp
  refine ⟨c, hcost, ?_, ?_⟩
  · refine le_trans herr ?_
    have hsq : Real.sqrt (n * ((1 - β * Real.sqrt η) ^ 2 * P + β ^ 2 * (d * v) + δ)) /
        Real.sqrt (n * P) = Real.sqrt (τ / P) := by
      rw [← Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ n * P)]
      congr 1
      rw [hτ]; field_simp; rw [hg, hv']; ring
    rw [hsq]
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ lam ^ n := by
      have : (M : ℝ) < lam ^ n + 1 := Nat.ceil_lt_add_one hlamn.le
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 hM))]
      simp only [Nat.cast_one]; linarith
    have hA : Kc / (δ ^ 2 * n) = (Kc / δ ^ 2) / n := by rw [div_div]
    have hlamd : lam ^ n = Real.exp (Rt / d) ^ (n * d) := by
      rw [hlam, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; field_simp
    have hB : ((M - 1 : ℕ) : ℝ) * Real.sqrt (τ / P) ^ (n * d) ≤ θ ^ n := by
      calc ((M - 1 : ℕ) : ℝ) * Real.sqrt (τ / P) ^ (n * d)
            ≤ lam ^ n * Real.sqrt (τ / P) ^ (n * d) :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = θ ^ n := by
            rw [hlamd, ← mul_pow, ← hbase, hθ, ← pow_mul, mul_comm n d]
    rw [hA]
    have hn1' : Kc / δ ^ 2 / n ≤ ε / 2 := hn1
    have hn2' : θ ^ n ≤ ε / 2 := hn2
    linarith
  · rw [hcM]
    have : Real.log (lam ^ n) ≤ Real.log M :=
      Real.log_le_log hlamn (Nat.le_ceil _)
    rw [Real.log_pow, hlam, Real.log_exp] at this
    linarith

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

lemma pi_map_inj {k n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (g : Fin k → Fin n) (hg : Function.Injective g) :
    (Measure.pi (fun _ : Fin n => ν)).map (fun z t => z (g t)) =
      Measure.pi (fun _ : Fin k => ν) := by
  have h : iIndepFun (fun i (ω : Fin n → Ω) => ω i) (Measure.pi (fun _ => ν)) :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have h2 := h.precomp hg
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (g i)).aemeasurable)] at h2
  rw [h2]
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : Fin n => ν) (g i)).map_eq

def viewA {d kA kB : ℕ} (y : W d (kA + kB)) : W d kA := fun t => y (Fin.castAdd kB t)
def viewB {d kA kB : ℕ} (y : W d (kA + kB)) : W d kB := fun t => y (Fin.natAdd kA t)

lemma viewA_meas {d kA kB : ℕ} : Measurable (viewA (d := d) (kA := kA) (kB := kB)) :=
  measurable_pi_lambda _ (fun t => measurable_pi_apply _)
lemma viewB_meas {d kA kB : ℕ} : Measurable (viewB (d := d) (kA := kA) (kB := kB)) :=
  measurable_pi_lambda _ (fun t => measurable_pi_apply _)

instance blockNoise_prob (d n : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (blockNoise d n v) := by
  unfold blockNoise; infer_instance

lemma noise_viewA (d kA kB : ℕ) (v : ℝ≥0) (S : Set (W d kA)) (hS : MeasurableSet S) :
    (blockNoise d (kA + kB) v) (viewA ⁻¹' S) = (blockNoise d kA v) S := by
  have h : (Measure.pi (fun _ : Fin (kA + kB) => nuD v d)).map viewA =
      Measure.pi (fun _ : Fin kA => nuD v d) :=
    pi_map_inj (nuD v d) (Fin.castAdd kB : Fin kA → Fin (kA + kB)) (Fin.castAdd_injective kA kB)
  have h2 := congrArg (fun μ : Measure (W d kA) => μ S) h
  rw [Measure.map_apply viewA_meas hS] at h2
  exact h2

lemma noise_viewB (d kA kB : ℕ) (v : ℝ≥0) (S : Set (W d kB)) (hS : MeasurableSet S) :
    (blockNoise d (kA + kB) v) (viewB ⁻¹' S) = (blockNoise d kB v) S := by
  have h : (Measure.pi (fun _ : Fin (kA + kB) => nuD v d)).map viewB =
      Measure.pi (fun _ : Fin kB => nuD v d) :=
    pi_map_inj (nuD v d) (Fin.natAdd kA : Fin kB → Fin (kA + kB)) (Fin.natAdd_injective kB kA)
  have h2 := congrArg (fun μ : Measure (W d kB) => μ S) h
  rw [Measure.map_apply viewB_meas hS] at h2
  exact h2

noncomputable def tdma {d kA kB : ℕ} (cA : SCode d kA) (cB : SCode d kB) :
    GaussianCode 2 d (kA + kB) where
  messages := ![cA.M, cB.M]
  messagesPositive := fun i => by
    fin_cases i
    · exact cA.hM
    · exact cB.hM
  encode := Fin.cases
    (motive := fun i => Fin (![cA.M, cB.M] i) → Fin (kA + kB) → Fin d → ℝ)
    (fun msg => Fin.addCases (motive := fun _ => Fin d → ℝ) (cA.enc msg) (fun _ _ => 0))
    (fun j => Fin.cases
      (motive := fun j : Fin 1 => Fin (![cA.M, cB.M] j.succ) → Fin (kA + kB) → Fin d → ℝ)
      (fun msg => Fin.addCases (motive := fun _ => Fin d → ℝ) (fun _ _ => 0) (cB.enc msg))
      (fun k => k.elim0) j)
  decode := fun y => Fin.cases (motive := fun i => Fin (![cA.M, cB.M] i))
    (cA.dec (viewA y))
    (fun j => Fin.cases (motive := fun j : Fin 1 => Fin (![cA.M, cB.M] j.succ))
      (cB.dec (viewB y)) (fun k => k.elim0) j)
  measurableDecode := by
    refine measurable_pi_iff.2 (fun i => ?_)
    fin_cases i
    · have h : Measurable (fun y : W d (kA + kB) => cA.dec (viewA y)) :=
        cA.hdec.comp viewA_meas
      exact h
    · have h : Measurable (fun y : W d (kA + kB) => cB.dec (viewB y)) :=
        cB.hdec.comp viewB_meas
      exact h

section
variable {d kA kB : ℕ} (cA : SCode d kA) (cB : SCode d kB)

lemma tdma_msg0 : (tdma cA cB).messages 0 = cA.M := rfl
lemma tdma_msg1 : (tdma cA cB).messages 1 = cB.M := rfl

lemma tdma_enc0 (msg : Fin ((tdma cA cB).messages 0)) :
    (tdma cA cB).encode 0 msg =
      Fin.addCases (motive := fun _ => Fin d → ℝ) (cA.enc msg) (fun _ _ => 0) := rfl
lemma tdma_enc1 (msg : Fin ((tdma cA cB).messages 1)) :
    (tdma cA cB).encode 1 msg =
      Fin.addCases (motive := fun _ => Fin d → ℝ) (fun _ _ => 0) (cB.enc msg) := rfl
lemma tdma_dec0 (y : W d (kA + kB)) : (tdma cA cB).decode y 0 = cA.dec (viewA y) := rfl
lemma tdma_dec1 (y : W d (kA + kB)) : (tdma cA cB).decode y 1 = cB.dec (viewB y) := rfl

lemma tdma_cost0 (w : ℝ) :
    inputCost (tdma cA cB) (fun _ => w) 0 = w * cA.energy := by
  simp only [inputCost, SCode.energy, ← Finset.mul_sum]
  rw [mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl (fun msg _ => ?_)
  rw [tdma_enc0, Fin.sum_univ_add]
  simp

lemma tdma_cost1 (w : ℝ) :
    inputCost (tdma cA cB) (fun _ => w) 1 = w * cB.energy := by
  simp only [inputCost, SCode.energy, ← Finset.mul_sum]
  rw [mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl (fun msg _ => ?_)
  rw [tdma_enc1, Fin.sum_univ_add]
  simp

lemma tdma_err (v : ℝ≥0) (η0 η1 : ℝ) :
    measuredBlockError (tdma cA cB) v ![η0, η1] ≤ cA.err v η0 + cB.err v η1 := by
  set EA : Fin cA.M → ℝ := fun a => ((blockNoise d kA v)
    {w | cA.dec (fun t q => Real.sqrt η0 * cA.enc a t q + w t q) ≠ a}).toReal with hEA
  set EB' : Fin cB.M → ℝ := fun b => ((blockNoise d kB v)
    {w | cB.dec (fun t q => Real.sqrt η1 * cB.enc b t q + w t q) ≠ b}).toReal with hEB
  have key : ∀ msg : (i : Fin 2) → Fin ((tdma cA cB).messages i),
      ((blockNoise d (kA + kB) v) {z | (tdma cA cB).decode (measuredOutput (tdma cA cB) ![η0, η1] msg z) ≠ msg}).toReal
        ≤ EA (msg 0) + EB' (msg 1) := by
    intro msg
    set SA : Set (W d kA) :=
      {w | cA.dec (fun t q => Real.sqrt η0 * cA.enc (msg 0) t q + w t q) ≠ msg 0} with hSA
    set SB : Set (W d kB) :=
      {w | cB.dec (fun t q => Real.sqrt η1 * cB.enc (msg 1) t q + w t q) ≠ msg 1} with hSB
    have hSAm : MeasurableSet SA := by
      have : Measurable (fun w : W d kA =>
          cA.dec (fun t q => Real.sqrt η0 * cA.enc (msg 0) t q + w t q)) := by
        refine cA.hdec.comp ?_
        refine measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun q => ?_))
        exact measurable_const.add ((measurable_pi_apply q).comp (measurable_pi_apply t))
      exact (measurableSet_singleton (msg 0)).compl.preimage this
    have hSBm : MeasurableSet SB := by
      have : Measurable (fun w : W d kB =>
          cB.dec (fun t q => Real.sqrt η1 * cB.enc (msg 1) t q + w t q)) := by
        refine cB.hdec.comp ?_
        refine measurable_pi_lambda _ (fun t => measurable_pi_lambda _ (fun q => ?_))
        exact measurable_const.add ((measurable_pi_apply q).comp (measurable_pi_apply t))
      exact (measurableSet_singleton (msg 1)).compl.preimage this
    have hsub : {z | (tdma cA cB).decode (measuredOutput (tdma cA cB) ![η0, η1] msg z) ≠ msg} ⊆
        viewA ⁻¹' SA ∪ viewB ⁻¹' SB := by
      intro z hz
      by_contra hcon
      simp only [Set.mem_union, Set.mem_preimage, hSA, hSB, Set.mem_setOf_eq, not_or,
        not_not] at hcon
      apply hz
      funext i
      fin_cases i
      · change cA.dec (viewA (measuredOutput (tdma cA cB) ![η0, η1] msg z)) = msg 0
        refine Eq.trans (congrArg cA.dec ?_) hcon.1
        funext t q
        simp only [viewA, measuredOutput, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [tdma_enc0, tdma_enc1]
        simp
      · change cB.dec (viewB (measuredOutput (tdma cA cB) ![η0, η1] msg z)) = msg 1
        refine Eq.trans (congrArg cB.dec ?_) hcon.2
        funext t q
        simp only [viewB, measuredOutput, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [tdma_enc0, tdma_enc1]
        simp
    have h1 : (blockNoise d (kA + kB) v) {z | (tdma cA cB).decode (measuredOutput (tdma cA cB) ![η0, η1] msg z) ≠ msg}
        ≤ (blockNoise d kA v) SA + (blockNoise d kB v) SB := by
      calc _ ≤ (blockNoise d (kA + kB) v) (viewA ⁻¹' SA ∪ viewB ⁻¹' SB) := measure_mono hsub
        _ ≤ (blockNoise d (kA + kB) v) (viewA ⁻¹' SA) +
            (blockNoise d (kA + kB) v) (viewB ⁻¹' SB) := measure_union_le _ _
        _ = _ := by rw [noise_viewA d kA kB v SA hSAm, noise_viewB d kA kB v SB hSBm]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    exact h2
  have hMA : (0 : ℝ) < cA.M := by exact_mod_cast cA.hM
  have hMB : (0 : ℝ) < cB.M := by exact_mod_cast cB.hM
  unfold measuredBlockError
  rw [Fin.prod_univ_two]
  have hprod : ((tdma cA cB).messages 0 : ℝ) * ((tdma cA cB).messages 1 : ℝ) = cA.M * cB.M := rfl
  rw [hprod, div_le_iff₀ (by positivity)]
  calc ∑ msg : (i : Fin 2) → Fin ((tdma cA cB).messages i),
        ((blockNoise d (kA + kB) v) {z | (tdma cA cB).decode (measuredOutput (tdma cA cB) ![η0, η1] msg z) ≠ msg}).toReal
      ≤ ∑ msg : (i : Fin 2) → Fin ((tdma cA cB).messages i), (EA (msg 0) + EB' (msg 1)) :=
        Finset.sum_le_sum (fun msg _ => key msg)
    _ = ∑ p : Fin cA.M × Fin cB.M, (EA p.1 + EB' p.2) := by
        refine Fintype.sum_equiv (piFinTwoEquiv (fun i => Fin ((tdma cA cB).messages i))) _ _ ?_
        intro msg; rfl
    _ = cB.M * ∑ a, EA a + cA.M * ∑ b, EB' b := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ = (cA.err v η0 + cB.err v η1) * (cA.M * cB.M) := by
        simp only [SCode.err]
        field_simp
        rfl

end

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

lemma het_cap (η P : ℝ) :
    ((2 : ℕ) : ℝ) / 2 * Real.log (1 + η * P / ((2 : ℕ) * (((1 / 2 : ℝ≥0)) : ℝ))) =
      Real.log (1 + η * P) := by
  norm_num

lemma floor_le_self (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (N : ℕ) : ⌊lam * N⌋₊ ≤ N := by
  have h1 : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
  have h2 : lam * N ≤ N := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  exact_mod_cast h1.trans h2

/-- user A part of the time-sharing scheme -/
lemma userA_ev (η nA lam r ε θ : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) (hA : 0 ≤ nA) (hη : 0 ≤ η)
    (hl0 : 0 ≤ lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcap : 0 < η * nA → 0 < lam ∧ r < Real.log (1 + η * (nA * (1 - θ) / lam)))
    (hzero : η * nA = 0 → lam = 0) :
    ∀ᶠ N : ℕ in atTop, ∃ cA : SCode 2 ⌊lam * N⌋₊, cA.energy / N ≤ nA ∧
      cA.err (1 / 2) η ≤ ε / 2 ∧ lam * r - ε ≤ Real.log cA.M / N := by
  rcases (mul_nonneg hη hA).eq_or_lt with h0 | hpos
  · have hl := hzero h0.symm
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine ⟨SCode.triv 2 _, ?_, ?_, ?_⟩
    · rw [SCode.triv_energy]; simpa using hA
    · rw [SCode.triv_err]; linarith
    · simp [SCode.triv, hl]; linarith
  · obtain ⟨hlp, hrc⟩ := hcap hpos
    have hηp : 0 < η := by
      rcases hη.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    have hAp : 0 < nA := by
      rcases hA.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    set PA := nA * (1 - θ) / lam with hPA
    have hPAp : 0 < PA := by
      have : 0 < 1 - θ := by linarith
      positivity
    have hev := scode_rate_ev 2 two_pos (1 / 2) (by norm_num) η PA hηp hPAp r hr
      (by rw [het_cap]; exact hrc) (ε / 2) (half_pos hε)
    have htend : Tendsto (fun N : ℕ => ⌊lam * N⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hlp tendsto_natCast_atTop_atTop)
    have h2 := htend.eventually hev
    have h3 : ∀ᶠ N : ℕ in atTop, r / ε ≤ N := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h2, h3, eventually_ge_atTop 1] with N hN hN3 hN1
    obtain ⟨c, hce, hcerr, hcr⟩ := hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hfl : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
    have hfl2 : lam * N - 1 < (⌊lam * N⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (lam * N); linarith
    refine ⟨c, ?_, hcerr, ?_⟩
    · rw [div_le_iff₀ hNr]
      calc c.energy ≤ ⌊lam * N⌋₊ * PA := hce
        _ ≤ lam * N * PA := mul_le_mul_of_nonneg_right hfl hPAp.le
        _ = nA * (1 - θ) * N := by rw [hPA]; field_simp
        _ ≤ nA * N := by
            have : 0 ≤ nA * θ * N := by positivity
            nlinarith
    · rw [le_div_iff₀ hNr]
      have hrN : r ≤ ε * N := by rwa [div_le_iff₀ hε, mul_comm] at hN3
      nlinarith

lemma userB_ev (η nB lam r ε θ : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) (hB : 0 ≤ nB) (hη : η ≤ 1)
    (hl1 : lam ≤ 1) (hl0 : 0 ≤ lam) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcap : 0 < (1 - η) * nB → lam < 1 ∧
      r < Real.log (1 + (1 - η) * (nB * (1 - θ) / (1 - lam))))
    (hzero : (1 - η) * nB = 0 → lam = 1) :
    ∀ᶠ N : ℕ in atTop, ∃ cB : SCode 2 (N - ⌊lam * N⌋₊), cB.energy / N ≤ nB ∧
      cB.err (1 / 2) (1 - η) ≤ ε / 2 ∧ (1 - lam) * r - ε ≤ Real.log cB.M / N := by
  have hη' : 0 ≤ 1 - η := by linarith
  rcases (mul_nonneg hη' hB).eq_or_lt with h0 | hpos
  · have hl := hzero h0.symm
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine ⟨SCode.triv 2 _, ?_, ?_, ?_⟩
    · rw [SCode.triv_energy]; simpa using hB
    · rw [SCode.triv_err]; linarith
    · simp [SCode.triv, hl]; linarith
  · obtain ⟨hlp, hrc⟩ := hcap hpos
    have hl' : 0 < 1 - lam := by linarith
    have hηp : 0 < 1 - η := by
      rcases hη'.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    have hBp : 0 < nB := by
      rcases hB.eq_or_lt with h | h
      · rw [← h] at hpos; simp at hpos
      · exact h
    set PB := nB * (1 - θ) / (1 - lam) with hPB
    have hPBp : 0 < PB := by
      have : 0 < 1 - θ := by linarith
      positivity
    have hev := scode_rate_ev 2 two_pos (1 / 2) (by norm_num) (1 - η) PB hηp hPBp r hr
      (by rw [het_cap]; exact hrc) (ε / 2) (half_pos hε)
    have htend : Tendsto (fun N : ℕ => N - ⌊lam * N⌋₊) atTop atTop := by
      refine tendsto_atTop_atTop.2 (fun K => ⟨⌈K / (1 - lam)⌉₊, fun N hN => ?_⟩)
      have hNK : (K : ℝ) / (1 - lam) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      have hle := floor_le_self lam hl0 hl1 N
      have hfl : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
      have : (K : ℝ) ≤ ((N - ⌊lam * N⌋₊ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        rw [div_le_iff₀ hl'] at hNK
        nlinarith
      exact_mod_cast this
    have h2 := htend.eventually hev
    have h3 : ∀ᶠ N : ℕ in atTop, (1 - θ) / (θ * (1 - lam)) ≤ N :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h2, h3, eventually_ge_atTop 1] with N hN hN3 hN1
    obtain ⟨c, hce, hcerr, hcr⟩ := hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hle := floor_le_self lam hl0 hl1 N
    have hfl : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
    have hfl2 : lam * N - 1 < (⌊lam * N⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (lam * N); linarith
    have hkB : ((N - ⌊lam * N⌋₊ : ℕ) : ℝ) = N - ⌊lam * N⌋₊ := Nat.cast_sub hle
    refine ⟨c, ?_, hcerr, ?_⟩
    · rw [div_le_iff₀ hNr]
      have hN3' : 1 - θ ≤ θ * (1 - lam) * N := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hN3
      calc c.energy ≤ ((N - ⌊lam * N⌋₊ : ℕ) : ℝ) * PB := hce
        _ ≤ ((1 - lam) * N + 1) * PB := by
            rw [hkB]; exact mul_le_mul_of_nonneg_right (by linarith) hPBp.le
        _ = nB * (1 - θ) * N + nB * (1 - θ) / (1 - lam) := by
            rw [hPB]; field_simp
        _ ≤ nB * N := by
            have : nB * (1 - θ) / (1 - lam) ≤ nB * θ * N := by
              rw [div_le_iff₀ hl']; nlinarith
            nlinarith
    · rw [le_div_iff₀ hNr]
      have : (1 - lam) * N ≤ ((N - ⌊lam * N⌋₊ : ℕ) : ℝ) := by rw [hkB]; linarith
      nlinarith

lemma tdma_achievable (η nA nB lam r θ : ℝ) (hr : 0 ≤ r) (hA : 0 ≤ nA) (hB : 0 ≤ nB)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcapA : 0 < η * nA → 0 < lam ∧ r < Real.log (1 + η * (nA * (1 - θ) / lam)))
    (hzeroA : η * nA = 0 → lam = 0)
    (hcapB : 0 < (1 - η) * nB → lam < 1 ∧
      r < Real.log (1 + (1 - η) * (nB * (1 - θ) / (1 - lam))))
    (hzeroB : (1 - η) * nB = 0 → lam = 1) :
    GaussianAchievable 2 (1 / 2) (![η, 1 - η] : Fin 2 → ℝ) (![nA, nB] : Fin 2 → ℝ)
      ![lam * r, (1 - lam) * r] := by
  refine ⟨fun i => ?_, fun ε hε n0 => ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact mul_nonneg (by linarith) hr
  have hevA := userA_ev η nA lam r ε θ hε hr hA hη0 hl0 hθ0 hθ1 hcapA hzeroA
  have hevB := userB_ev η nB lam r ε θ hε hr hB hη1 hl1 hl0 hθ0 hθ1 hcapB hzeroB
  obtain ⟨N, ⟨cA, hA1, hA2, hA3⟩, ⟨cB, hB1, hB2, hB3⟩, hN⟩ :=
    (hevA.and (hevB.and (eventually_ge_atTop (n0 + 1)))).exists
  have hle := floor_le_self lam hl0 hl1 N
  have hnN : ⌊lam * N⌋₊ + (N - ⌊lam * N⌋₊) = N := Nat.add_sub_of_le hle
  have hnr : ((⌊lam * N⌋₊ + (N - ⌊lam * N⌋₊) : ℕ) : ℝ) = N := by rw [hnN]
  refine ⟨⌊lam * N⌋₊ + (N - ⌊lam * N⌋₊), by omega, by omega, tdma cA cB, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [tdma_cost0, hnr]
      rw [one_div_mul_eq_div]; exact hA1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [tdma_cost1, hnr]
      rw [one_div_mul_eq_div]; exact hB1
  · refine le_trans (tdma_err cA cB (1 / 2) η (1 - η)) ?_
    linarith
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [tdma_msg0, hnr]; exact hA3
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [tdma_msg1, hnr]; exact hB3

theorem het_sum_mem (η nA nB : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hA : 0 ≤ nA) (hB : 0 ≤ nB) :
    Real.log (1 + η * nA + (1 - η) * nB) ∈ heterodyneSums η nA nB := by
  set a := η * nA with ha_def
  set b := (1 - η) * nB with hb_def
  have ha : 0 ≤ a := mul_nonneg h0 hA
  have hb : 0 ≤ b := mul_nonneg (by linarith) hB
  rcases (add_nonneg ha hb).eq_or_lt with hS | hS
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    refine ⟨0, subset_closure ?_, ?_⟩
    · refine ⟨fun i => le_refl 0, fun ε hε n0 => ⟨n0 + 1 + 0, by omega, by omega,
        tdma (SCode.triv 2 (n0 + 1)) (SCode.triv 2 0), ?_, ?_, ?_⟩⟩
      · intro i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [tdma_cost0, SCode.triv_energy, mul_zero]; exact hA
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [tdma_cost1, SCode.triv_energy, mul_zero]; exact hB
      · refine le_trans (tdma_err _ _ (1 / 2) η (1 - η)) ?_
        rw [SCode.triv_err, SCode.triv_err]; linarith
      · intro i
        fin_cases i
        · simp only [Fin.zero_eta]
          rw [tdma_msg0]; simp [SCode.triv]; linarith
        · simp only [Fin.mk_one]
          rw [tdma_msg1]; simp [SCode.triv]; linarith
    · simp [ha0, hb0]
  · set S := a + b with hS_def
    set L := Real.log (1 + S) with hL_def
    have hL : 0 < L := Real.log_pos (by linarith)
    set lam := a / S with hlam
    have hl0 : 0 ≤ lam := div_nonneg ha hS.le
    have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hS]; linarith
    set f : ℝ → (Fin 2 → ℝ) := fun r => ![lam * r, (1 - lam) * r] with hf
    refine ⟨f L, ?_, ?_⟩
    · have hcont : Tendsto f (𝓝[<] L) (𝓝 (f L)) := by
        refine tendsto_pi_nhds.2 (fun i => ?_)
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        fin_cases i
        · simp only [hf, Fin.zero_eta, Matrix.cons_val_zero]
          exact ((continuous_const.mul continuous_id).tendsto L)
        · simp only [hf, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact ((continuous_const.mul continuous_id).tendsto L)
      refine mem_closure_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT hL] with r hr
      have hexp : Real.exp r < 1 + S := by
        have := Real.exp_lt_exp.2 hr.2
        rwa [hL_def, Real.exp_log (by linarith)] at this
      have hexp1 : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr.1
      set θ := (1 - (Real.exp r - 1) / S) / 2 with hθ
      have hq : (Real.exp r - 1) / S < 1 := by rw [div_lt_one hS]; linarith
      have hq0 : 0 < (Real.exp r - 1) / S := div_pos (by linarith) hS
      have hθ0 : 0 < θ := by rw [hθ]; linarith
      have hθ1 : θ < 1 := by rw [hθ]; linarith
      have hkey : r < Real.log (1 + S * (1 - θ)) := by
        rw [Real.lt_log_iff_exp_lt (by nlinarith)]
        have : S * (1 - θ) = (S + (Real.exp r - 1)) / 2 := by
          rw [hθ]; field_simp; ring
        rw [this]; linarith
      refine tdma_achievable η nA nB lam r θ hr.1.le hA hB h0 h1 hl0 hl1 hθ0 hθ1 ?_ ?_ ?_ ?_
      · intro hpos
        have hlp : 0 < lam := div_pos hpos hS
        refine ⟨hlp, ?_⟩
        have : η * (nA * (1 - θ) / lam) = S * (1 - θ) := by
          rw [hlam]
          have : η * nA = a := rfl
          have hane : a ≠ 0 := by rw [← this]; exact hpos.ne'
          field_simp
          rw [this]; ring
        rw [this]; exact hkey
      · intro h; rw [hlam, show a = 0 from h, zero_div]
      · intro hpos
        have h1l : 1 - lam = b / S := by rw [hlam]; field_simp; ring
        have hlp : lam < 1 := by
          have : 0 < b / S := div_pos hpos hS
          linarith
        refine ⟨hlp, ?_⟩
        have : (1 - η) * (nB * (1 - θ) / (1 - lam)) = S * (1 - θ) := by
          rw [h1l]
          have : (1 - η) * nB = b := rfl
          have hbne : b ≠ 0 := by rw [← this]; exact hpos.ne'
          field_simp
          rw [this]; ring
        rw [this]; exact hkey
      · intro h
        rw [hlam, hS_def, show b = 0 from h, add_zero, div_self (by linarith)]
    · simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hL_def, hS_def, ← add_assoc]
      ring

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

lemma lintegral_fin_prod {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    ∀ (k : ℕ) (f : Fin k → E → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin k => μ) = ∏ i, ∫⁻ x, f i x ∂μ
  | 0, f, _ => by simp
  | k + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
    rw [← hmp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hpt : ∀ a : E × (Fin k → E),
        ∏ i, f i ((MeasurableEquiv.piFinSuccAbove (fun _ => E) 0).symm a i) =
          f 0 a.1 * ∏ i : Fin k, f i.succ (a.2 i) := by
      intro a
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp_rw [hpt]
    rw [Fin.prod_univ_succ]
    have hm2 : Measurable (fun x : Fin k → E => ∏ i : Fin k, f i.succ (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hf _).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin k → E => ∏ i : Fin k, f i.succ (x i))
      (hf 0).aemeasurable hm2.aemeasurable]
    rw [lintegral_fin_prod μ k (fun i => f i.succ) (fun i => hf _)]

lemma pi_withDensity_fin {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (k : ℕ)
    (f : E → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : Fin k => μ.withDensity f) =
      (Measure.pi fun _ : Fin k => μ).withDensity (fun x => ∏ i, f (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  have hps : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hps, ← lintegral_indicator hps]
  have : (Set.pi Set.univ s).indicator (fun x : Fin k → E => ∏ i, f (x i)) =
      fun x => ∏ i, (s i).indicator f (x i) := by
    funext x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [this, lintegral_fin_prod μ k _ (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

def nsq {d n : ℕ} (y : W d n) : ℝ := ∑ t, ∑ q, (y t q) ^ 2

lemma nsq_nonneg {d n : ℕ} (y : W d n) : 0 ≤ nsq y :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma nsq_meas {d n : ℕ} : Measurable (nsq : W d n → ℝ) :=
  Finset.measurable_sum _ (fun t _ => Finset.measurable_sum _ (fun q _ =>
    ((measurable_pi_apply q).comp (measurable_pi_apply t)).pow_const 2))

noncomputable def gc (v : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹

lemma gc_pos (v : ℝ) (hv : 0 < v) : 0 < gc v := by
  unfold gc; have : 0 < 2 * Real.pi * v := by positivity
  positivity

noncomputable def bdens (d n : ℕ) (v : ℝ≥0) (y : W d n) : ℝ≥0∞ :=
  ∏ t, ∏ q, gaussianPDF 0 v (y t q)

lemma bdens_meas (d n : ℕ) (v : ℝ≥0) : Measurable (bdens d n v) :=
  Finset.measurable_prod _ (fun t _ => Finset.measurable_prod _ (fun q _ =>
    (measurable_gaussianPDF 0 v).comp ((measurable_pi_apply q).comp (measurable_pi_apply t))))

lemma blockNoise_density (d n : ℕ) (v : ℝ≥0) (hv : v ≠ 0) :
    blockNoise d n v = (volume : Measure (W d n)).withDensity (bdens d n v) := by
  have hg : (fun _ : Fin d => gaussianReal 0 v) =
      fun _ => (volume : Measure ℝ).withDensity (gaussianPDF 0 v) := by
    funext _; exact gaussianReal_of_var_ne_zero 0 hv
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 v)) := by
    rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  have hin : Measure.pi (fun _ : Fin d => gaussianReal 0 v) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun u => ∏ q, gaussianPDF 0 v (u q)) := by
    rw [hg, pi_withDensity_fin volume d _ (measurable_gaussianPDF 0 v)]
    rfl
  have hinm : Measurable (fun u : Fin d → ℝ => ∏ q, gaussianPDF 0 v (u q)) :=
    Finset.measurable_prod _ (fun q _ => (measurable_gaussianPDF 0 v).comp (measurable_pi_apply q))
  haveI : SigmaFinite ((volume : Measure (Fin d → ℝ)).withDensity
      (fun u => ∏ q, gaussianPDF 0 v (u q))) := by
    rw [← hin]; infer_instance
  unfold blockNoise
  rw [hin, pi_withDensity_fin volume n _ hinm]
  rfl

lemma bdens_eq (d n : ℕ) (v : ℝ≥0) (y : W d n) :
    bdens d n v y = ENNReal.ofReal (gc v ^ (n * d) * Real.exp (-(nsq y) / (2 * v))) := by
  unfold bdens gaussianPDF
  have h1 : ∀ t, ∏ q, ENNReal.ofReal (gaussianPDFReal 0 v (y t q)) =
      ENNReal.ofReal (∏ q, gaussianPDFReal 0 v (y t q)) := fun t =>
    (ENNReal.ofReal_prod_of_nonneg (fun q _ => gaussianPDFReal_nonneg 0 v _)).symm
  simp_rw [h1]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ => Finset.prod_nonneg
    (fun q _ => gaussianPDFReal_nonneg 0 v _))]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  rw [← pow_mul, mul_comm d n]
  congr 2
  simp only [nsq, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

lemma noise_le_vol (d n : ℕ) (v : ℝ≥0) (hv : 0 < (v : ℝ)) (r2 : ℝ) (E : Set (W d n))
    (hE : MeasurableSet E) (hsub : ∀ y ∈ E, r2 ≤ nsq y) :
    blockNoise d n v E ≤
      ENNReal.ofReal (gc v ^ (n * d) * Real.exp (-r2 / (2 * v))) * volume E := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h] at hv; simp at hv
  rw [blockNoise_density d n v hv0, withDensity_apply _ hE]
  calc ∫⁻ y in E, bdens d n v y ≤ ∫⁻ _y in E,
        ENNReal.ofReal (gc v ^ (n * d) * Real.exp (-r2 / (2 * v))) := by
        refine setLIntegral_mono' hE (fun y hy => ?_)
        rw [bdens_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (gc_pos v hv).le _)
        refine Real.exp_le_exp.2 ?_
        have := hsub y hy
        rw [div_le_div_iff_of_pos_right (by positivity)]
        linarith
    _ = _ := setLIntegral_const _ _

lemma vol_ball_le (d n : ℕ) (s : ℝ≥0) (hs : 0 < (s : ℝ)) (ρ2 : ℝ) :
    volume (EB (0 : W d n) ρ2) *
      ENNReal.ofReal (gc s ^ (n * d) * Real.exp (-ρ2 / (2 * s))) ≤ 1 := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hE : MeasurableSet (EB (0 : W d n) ρ2) := EB_meas 0 ρ2
  have h1 : blockNoise d n s (EB (0 : W d n) ρ2) ≤ 1 := prob_le_one
  rw [blockNoise_density d n s hs0, withDensity_apply _ hE] at h1
  refine le_trans ?_ h1
  rw [mul_comm, ← setLIntegral_const]
  refine setLIntegral_mono (bdens_meas d n s) (fun y hy => ?_)
  rw [bdens_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (gc_pos s hs).le _)
  refine Real.exp_le_exp.2 ?_
  have : nsq y ≤ ρ2 := by
    simpa [EB, nsq] using hy
  rw [div_le_div_iff_of_pos_right (by positivity)]
  linarith

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

lemma tail_nsq (d n : ℕ) (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    blockNoise d n v {z | c ≤ |nsq z - n * (d * v)|} ≤
      ENNReal.ofReal (n * (d * V2 v) / c ^ 2) := by
  set X2 : Fin n → (Fin d → ℝ) → ℝ := fun _ w => ∑ q, (w q) ^ 2 with hX2
  have hX2m : ∀ t, MemLp (X2 t) 2 (nuD v d) := fun t =>
    pi_sum_memLp (gaussianReal 0 v) (fun _ u => u ^ 2) (fun _ => gauss_memLp_sq v)
  have hI2 : ∀ t, ∫ w, X2 t w ∂(nuD v d) = d * v := by
    intro t
    simp only [hX2]
    rw [pi_sum_integral (gaussianReal 0 v) (fun _ u => u ^ 2)
      (fun _ => (gauss_memLp_sq v).integrable one_le_two)]
    have hq : ∀ q : Fin d, ∫ u, (fun (_ : Fin d) (u : ℝ) => u ^ 2) q u ∂(gaussianReal 0 v) = v :=
      fun q => gauss_mean_sq v
    rw [Finset.sum_congr rfl (fun q _ => hq q)]
    simp
  have hV2' : ∑ t, Var[X2 t; nuD v d] = n * (d * V2 v) := by
    have : ∀ t, Var[X2 t; nuD v d] = d * V2 v := by
      intro t
      rw [hX2, pi_sum_var (gaussianReal 0 v) (fun _ u => u ^ 2) (fun _ => gauss_memLp_sq v)]
      simp [V2]
    simp [this]
  have hB := pi_cheb (nuD v d) X2 hX2m hc
  simp only [hI2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
  rw [hV2'] at hB
  exact hB

lemma tail_lin (d n : ℕ) (v : ℝ≥0) (w : W d n) {c : ℝ} (hc : 0 < c) :
    blockNoise d n v {z | c ≤ |∑ t, ∑ q, w t q * z t q|} ≤
      ENNReal.ofReal (v * nsq w / c ^ 2) := by
  set X1 : Fin n → (Fin d → ℝ) → ℝ := fun t u => ∑ q, w t q * u q with hX1
  have hlin : ∀ t q, MemLp (fun u : ℝ => w t q * u) 2 (gaussianReal 0 v) :=
    fun t q => (gauss_memLp_id v).const_mul _
  have hX1m : ∀ t, MemLp (X1 t) 2 (nuD v d) := fun t =>
    pi_sum_memLp (gaussianReal 0 v) (fun q u => w t q * u) (hlin t)
  have hI1 : ∀ t, ∫ u, X1 t u ∂(nuD v d) = 0 := by
    intro t
    simp only [hX1]
    rw [pi_sum_integral (gaussianReal 0 v) (fun q u => w t q * u)
      (fun q => (hlin t q).integrable one_le_two)]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    show ∫ u, w t q * u ∂(gaussianReal 0 v) = 0
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hV : ∑ t, Var[X1 t; nuD v d] = v * nsq w := by
    have : ∀ t, Var[X1 t; nuD v d] = (∑ q, (w t q) ^ 2) * v := by
      intro t
      rw [hX1, pi_sum_var (gaussianReal 0 v) (fun q u => w t q * u) (hlin t), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [variance_const_mul, variance_fun_id_gaussianReal]
    simp only [this, ← Finset.sum_mul, nsq]
    ring
  have hA := pi_cheb (nuD v d) X1 hX1m hc
  simp only [hI1, Finset.sum_const_zero, sub_zero] at hA
  rw [hV] at hA
  exact hA

lemma gc_sq (v : ℝ) (hv : 0 < v) : gc v ^ 2 = 1 / (2 * Real.pi * v) := by
  unfold gc
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

set_option maxHeartbeats 2000000 in
theorem packing (n : ℕ) (hn : 0 < n) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (G : Finset ι) (x : ι → W 2 n)
    (μ0 : W 2 n) (dec : W 2 n → ι) (hdec : Measurable dec) (P δ : ℝ) (hP : 0 ≤ P)
    (hδ : 0 < δ)
    (hgood : ∀ j ∈ G, blockNoise 2 n (1 / 2) {z | dec (x j + z) ≠ j} ≤ ENNReal.ofReal (1 / 4) ∧
      nsq (x j - μ0) ≤ n * P)
    (htail : n * (2 * V2 (1 / 2)) / (n * δ) ^ 2 + (1 / 2) * (n * P) / (n * δ) ^ 2 ≤ 1 / 4) :
    (G.card : ℝ) ≤ 2 * (1 + P + 3 * δ) ^ n * Real.exp (n * δ) := by
  set ν := blockNoise 2 n (1 / 2) with hν
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < (n : ℝ) * δ := by positivity
  have hvr : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  set a1 := n * (2 * V2 (1 / 2)) / (n * δ) ^ 2 with ha1
  set a2 := (1 / 2) * (n * P) / (n * δ) ^ 2 with ha2
  have ha1n : 0 ≤ a1 := by have := V2_nonneg (1 / 2); rw [ha1]; positivity
  have ha2n : 0 ≤ a2 := by rw [ha2]; positivity
  set B1 := {z : W 2 n | (n : ℝ) * δ ≤ |nsq z - n * (((2 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))|}
    with hB1
  have hB1m : ν B1 ≤ ENNReal.ofReal a1 := by
    have := tail_nsq 2 n (1 / 2) hc
    refine le_trans this (le_of_eq ?_)
    rw [ha1]; norm_num
  set B2 : ι → Set (W 2 n) := fun j => {z | (n : ℝ) * δ ≤ |∑ t, ∑ q, (x j - μ0) t q * z t q|}
    with hB2
  have hB2m : ∀ j ∈ G, ν (B2 j) ≤ ENNReal.ofReal a2 := by
    intro j hj
    refine le_trans (tail_lin 2 n (1 / 2) (x j - μ0) hc) (ENNReal.ofReal_le_ofReal ?_)
    rw [hvr, ha2]
    have := (hgood j hj).2
    have hsq : 0 < ((n : ℝ) * δ) ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hsq]
    linarith
  set T : ι → Set (W 2 n) := fun j => {z | dec (x j + z) = j} with hT
  set Gd : ι → Set (W 2 n) := fun j => T j ∩ B1ᶜ ∩ (B2 j)ᶜ with hGd
  have hTm : ∀ j, MeasurableSet (T j) := fun j =>
    (measurableSet_singleton j).preimage (hdec.comp (measurable_const_add (x j)))
  have hB1meas : MeasurableSet B1 :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (nsq_meas.sub measurable_const))
  have hB2meas : ∀ j, MeasurableSet (B2 j) := fun j =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum _ (fun t _ => Finset.measurable_sum _ (fun q _ =>
        measurable_const.mul ((measurable_pi_apply q).comp (measurable_pi_apply t))))))
  have hGdm : ∀ j, MeasurableSet (Gd j) := fun j =>
    ((hTm j).inter hB1meas.compl).inter (hB2meas j).compl
  have hGd_ge : ∀ j ∈ G, ENNReal.ofReal (1 / 2) ≤ ν (Gd j) := by
    intro j hj
    have hcompl : (Gd j)ᶜ ⊆ {z | dec (x j + z) ≠ j} ∪ B1 ∪ B2 j := by
      intro z hz
      simp only [hGd, hT, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_setOf_eq, not_and,
        not_not] at hz
      simp only [Set.mem_union, Set.mem_setOf_eq]
      by_cases h1 : dec (x j + z) = j
      · by_cases h2 : z ∈ B1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (hz ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h1)
    have h1 : ν (Gd j)ᶜ ≤ ENNReal.ofReal (1 / 2) :=
      calc ν (Gd j)ᶜ ≤ ν ({z | dec (x j + z) ≠ j} ∪ B1 ∪ B2 j) := measure_mono hcompl
        _ ≤ ν {z | dec (x j + z) ≠ j} + ν B1 + ν (B2 j) :=
            le_trans (measure_union_le _ _) (add_le_add_left (measure_union_le _ _) _)
        _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal a1 + ENNReal.ofReal a2 :=
            add_le_add (add_le_add (hgood j hj).1 hB1m) (hB2m j hj)
        _ = ENNReal.ofReal (1 / 4 + a1 + a2) := by
            rw [ENNReal.ofReal_add (add_nonneg (by norm_num) ha1n) ha2n,
              ENNReal.ofReal_add (by norm_num) ha1n]
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ν (Gd j) = 1 - ν (Gd j)ᶜ := by
      rw [← prob_compl_eq_one_sub (hGdm j).compl, compl_compl]
    rw [h2]
    calc ENNReal.ofReal (1 / 2) = 1 - ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ 1 - ν (Gd j)ᶜ := tsub_le_tsub_left h1 1
  -- properties of good noise
  have hGd_prop : ∀ j, ∀ z ∈ Gd j, dec (x j + z) = j ∧ (n : ℝ) * (1 - δ) ≤ nsq z ∧
      nsq z ≤ n * (1 + δ) ∧ |∑ t, ∑ q, (x j - μ0) t q * z t q| ≤ n * δ := by
    intro j z hz
    simp only [hGd, hT, hB1, hB2, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq,
      not_le] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    rw [hvr] at h2
    have h2' := abs_lt.1 h2
    have e5 : (n : ℝ) * (((2 : ℕ) : ℝ) * (1 / 2)) = n := by push_cast; ring
    rw [e5] at h2'
    have e6 : (n : ℝ) * (1 - δ) = n - n * δ := by ring
    have e7 : (n : ℝ) * (1 + δ) = n + n * δ := by ring
    refine ⟨h1, ?_, ?_, h3.le⟩
    · rw [e6]; linarith [h2'.1]
    · rw [e7]; linarith [h2'.2]
  set k := gc ((1 / 2 : ℝ≥0) : ℝ) ^ (n * 2) *
    Real.exp (-((n : ℝ) * (1 - δ)) / (2 * ((1 / 2 : ℝ≥0) : ℝ))) with hk
  set K := ENNReal.ofReal k with hK
  have hKb : ∀ j, ν (Gd j) ≤ K * volume (Gd j) := fun j =>
    noise_le_vol 2 n (1 / 2) (by norm_num) _ (Gd j) (hGdm j) (fun y hy => (hGd_prop j y hy).2.1)
  set Y : ι → Set (W 2 n) := fun j => (fun y => y + (-x j)) ⁻¹' Gd j with hY
  have hYvol : ∀ j, volume (Y j) = volume (Gd j) := fun j =>
    measure_preimage_add_right _ _ _
  have hYm : ∀ j, MeasurableSet (Y j) := fun j => (hGdm j).preimage (measurable_add_const _)
  have hYdec : ∀ j, ∀ y ∈ Y j, dec y = j := by
    intro j y hy
    have := (hGd_prop j _ hy).1
    have e : x j + (y + -x j) = y := by abel
    rwa [e] at this
  have hdisj : Set.PairwiseDisjoint (↑G : Set ι) Y := by
    intro j _ j' _ hjj'
    refine Set.disjoint_left.2 (fun y hy hy' => hjj' ?_)
    rw [← hYdec j y hy, ← hYdec j' y hy']
  set Q := 1 + P + 3 * δ with hQ
  have hQp : 0 < Q := by positivity
  set ρ2 := (n : ℝ) * Q with hρ2
  have hYball : ∀ j ∈ G, Y j ⊆ EB μ0 ρ2 := by
    intro j hj y hy
    obtain ⟨_, _, hz2, hz3⟩ := hGd_prop j _ hy
    have hw := (hgood j hj).2
    set z := y + -x j with hz
    have hexp : ∑ t, ∑ q, (y t q - μ0 t q) ^ 2 =
        nsq (x j - μ0) + 2 * ∑ t, ∑ q, (x j - μ0) t q * z t q + nsq z := by
      simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun q _ => ?_))
      simp only [hz, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    show ∑ t, ∑ q, (y t q - μ0 t q) ^ 2 ≤ ρ2
    rw [hexp, hρ2, hQ]
    have := (abs_le.1 hz3).2
    have e8 : (n : ℝ) * (1 + P + 3 * δ) = n + n * P + 3 * (n * δ) := by ring
    have e9 : (n : ℝ) * (1 + δ) = n + n * δ := by ring
    rw [e8]; rw [e9] at hz2
    linarith
  have hsum_vol : ∑ j ∈ G, volume (Y j) ≤ volume (EB (0 : W 2 n) ρ2) := by
    rw [← measure_biUnion_finset hdisj (fun j _ => hYm j)]
    calc volume (⋃ j ∈ G, Y j) ≤ volume (EB μ0 ρ2) := measure_mono (Set.iUnion₂_subset hYball)
      _ = volume (EB (0 : W 2 n) ρ2) := by rw [EB_translate, measure_preimage_add_right]
  set s : ℝ≥0 := ⟨Q / 2, by positivity⟩ with hs
  have hsr : (s : ℝ) = Q / 2 := rfl
  have hball := vol_ball_le 2 n s (by rw [hsr]; positivity) ρ2
  set k' := gc s ^ (n * 2) * Real.exp (-ρ2 / (2 * s)) with hk'
  set K' := ENNReal.ofReal k' with hK'
  have hchain : (G.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) ≤ K * volume (EB (0 : W 2 n) ρ2) := by
    calc (G.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = ∑ j ∈ G, ENNReal.ofReal (1 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, ν (Gd j) := Finset.sum_le_sum hGd_ge
      _ ≤ ∑ j ∈ G, K * volume (Y j) := Finset.sum_le_sum (fun j _ => by
          rw [hYvol]; exact hKb j)
      _ = K * ∑ j ∈ G, volume (Y j) := by rw [Finset.mul_sum]
      _ ≤ K * volume (EB (0 : W 2 n) ρ2) := by gcongr
  have hchain2 : (G.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) * K' ≤ K := by
    calc (G.card : ℝ≥0∞) * ENNReal.ofReal (1 / 2) * K'
        ≤ K * volume (EB (0 : W 2 n) ρ2) * K' := by gcongr
      _ = K * (volume (EB (0 : W 2 n) ρ2) * K') := by rw [mul_assoc]
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one _
  -- convert to reals
  have hk'0 : 0 ≤ k' := by
    have := gc_pos s (by rw [hsr]; positivity); rw [hk']; positivity
  have hk0 : 0 ≤ k := by
    have := gc_pos ((1 / 2 : ℝ≥0) : ℝ) (by norm_num); rw [hk]; positivity
  have hreal : (G.card : ℝ) * (1 / 2) * k' ≤ k := by
    have h3 : ENNReal.ofReal ((G.card : ℝ) * (1 / 2) * k') ≤ ENNReal.ofReal k := by
      have hc0 : (0 : ℝ) ≤ (G.card : ℝ) * (1 / 2) := by positivity
      have hc1 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
      rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_mul hc1, ENNReal.ofReal_natCast]
      exact hchain2
    exact (ENNReal.ofReal_le_ofReal_iff hk0).1 h3
  have e1 : gc ((1 / 2 : ℝ≥0) : ℝ) ^ (n * 2) = (1 / Real.pi) ^ n := by
    rw [pow_mul', gc_sq _ (by norm_num), hvr]
    congr 1; field_simp
  have e2 : gc s ^ (n * 2) = (1 / Real.pi) ^ n * (1 / Q) ^ n := by
    rw [pow_mul', gc_sq _ (by rw [hsr]; positivity), hsr, ← mul_pow]
    congr 1; field_simp
  have e3 : Real.exp (-((n : ℝ) * (1 - δ)) / (2 * ((1 / 2 : ℝ≥0) : ℝ))) =
      Real.exp (-(n : ℝ)) * Real.exp (n * δ) := by
    rw [hvr, ← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-ρ2 / (2 * s)) = Real.exp (-(n : ℝ)) := by
    rw [hsr, hρ2]; congr 1; field_simp
  rw [hk, hk', e1, e2, e3, e4] at hreal
  set A := (1 / Real.pi) ^ n * Real.exp (-(n : ℝ)) with hA
  have hApos : 0 < A := by rw [hA]; positivity
  have h4 : ((G.card : ℝ) * (1 / 2) * (1 / Q) ^ n) * A ≤ Real.exp (n * δ) * A := by
    rw [hA]
    calc ((G.card : ℝ) * (1 / 2) * (1 / Q) ^ n) * ((1 / Real.pi) ^ n * Real.exp (-(n : ℝ)))
        = (G.card : ℝ) * (1 / 2) * ((1 / Real.pi) ^ n * (1 / Q) ^ n * Real.exp (-(n : ℝ))) := by
          ring
      _ ≤ (1 / Real.pi) ^ n * (Real.exp (-(n : ℝ)) * Real.exp (n * δ)) := hreal
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hApos
  have hQn : (1 / Q) ^ n * Q ^ n = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hQp.ne', one_pow]
  have hQn0 : 0 < Q ^ n := by positivity
  calc (G.card : ℝ) = ((G.card : ℝ) * (1 / 2) * (1 / Q) ^ n) * (2 * Q ^ n) := by
        rw [show ((G.card : ℝ) * (1 / 2) * (1 / Q) ^ n) * (2 * Q ^ n) =
          (G.card : ℝ) * ((1 / Q) ^ n * Q ^ n) by ring, hQn, mul_one]
    _ ≤ Real.exp (n * δ) * (2 * Q ^ n) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 2 * Q ^ n * Real.exp (n * δ) := by ring

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal ENNReal Pointwise

namespace Gd

open QAlgorithms.Papers.Independent.Frontier18.P04

lemma sum_sq_center (M : ℕ) (hM : 0 < M) (f : Fin M → ℝ) :
    ∑ m, (f m - (∑ k, f k) / M) ^ 2 ≤ ∑ m, (f m) ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ k, f k) / M := ⟨_, rfl⟩
  rw [← ha]
  have hsum : ∑ k, f k = M * a := by rw [ha]; field_simp
  have e : ∀ m, (f m - a) ^ 2 = (f m) ^ 2 - 2 * a * f m + a ^ 2 := fun m => by ring
  have : ∑ m, (f m - a) ^ 2 = ∑ m, (f m) ^ 2 - M * a ^ 2 := by
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  rw [this]
  have : 0 ≤ (M : ℝ) * a ^ 2 := by positivity
  linarith

lemma sum_center_zero (M : ℕ) (hM : 0 < M) (f : Fin M → ℝ) :
    ∑ m, (f m - (∑ k, f k) / M) = 0 := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma pair_sum (M0 M1 : ℕ) (U0 : Fin M0 → ℝ) (U1 : Fin M1 → ℝ) (h0 : ∑ a, U0 a = 0)
    (α β : ℝ) :
    ∑ p : Fin M0 × Fin M1, (α * U0 p.1 + β * U1 p.2) ^ 2 =
      M1 * (α ^ 2 * ∑ a, (U0 a) ^ 2) + M0 * (β ^ 2 * ∑ b, (U1 b) ^ 2) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ a b, (α * U0 a + β * U1 b) ^ 2 =
      α ^ 2 * (U0 a) ^ 2 + β ^ 2 * (U1 b) ^ 2 + (2 * α * β * U0 a) * U1 b := fun a b => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h0]
  ring

lemma swap3 {α : Type*} [Fintype α] {n d : ℕ} (f : α → Fin n → Fin d → ℝ) :
    ∑ t, ∑ q, ∑ a, f a t q = ∑ a, ∑ t, ∑ q, f a t q := by
  calc ∑ t, ∑ q, ∑ a, f a t q = ∑ t, ∑ a, ∑ q, f a t q :=
        Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
    _ = ∑ a, ∑ t, ∑ q, f a t q := Finset.sum_comm

noncomputable def cw {d n : ℕ} (c : GaussianCode 2 d n) (eta : Fin 2 → ℝ)
    (msg : (i : Fin 2) → Fin (c.messages i)) : W d n :=
  fun t q => ∑ i, Real.sqrt (eta i) * c.encode i (msg i) t q

noncomputable def cmean {d n : ℕ} (c : GaussianCode 2 d n) (i : Fin 2) : W d n :=
  fun t q => (∑ m, c.encode i m t q) / (c.messages i)

noncomputable def cmu {d n : ℕ} (c : GaussianCode 2 d n) (eta : Fin 2 → ℝ) : W d n :=
  fun t q => ∑ i, Real.sqrt (eta i) * cmean c i t q

lemma center_bound {d n : ℕ} (c : GaussianCode 2 d n) (eta : Fin 2 → ℝ) (h0 : 0 ≤ eta 0)
    (h1 : 0 ≤ eta 1) :
    ∑ msg : (i : Fin 2) → Fin (c.messages i), nsq (cw c eta msg - cmu c eta) ≤
      c.messages 1 * (eta 0 * ∑ a, nsq (c.encode 0 a)) +
        c.messages 0 * (eta 1 * ∑ b, nsq (c.encode 1 b)) := by
  set M0 := c.messages 0
  set M1 := c.messages 1
  have hM0 := c.messagesPositive 0
  have hM1 := c.messagesPositive 1
  set U0 : Fin n → Fin d → Fin M0 → ℝ := fun t q a => c.encode 0 a t q - cmean c 0 t q with hU0
  set U1 : Fin n → Fin d → Fin M1 → ℝ := fun t q b => c.encode 1 b t q - cmean c 1 t q with hU1
  calc ∑ msg : (i : Fin 2) → Fin (c.messages i), nsq (cw c eta msg - cmu c eta)
      = ∑ t, ∑ q, ∑ msg : (i : Fin 2) → Fin (c.messages i),
          (cw c eta msg t q - cmu c eta t q) ^ 2 := by
        unfold nsq
        rw [swap3 (fun msg t q => (cw c eta msg t q - cmu c eta t q) ^ 2)]
        rfl
    _ = ∑ t, ∑ q, ∑ p : Fin M0 × Fin M1,
          (Real.sqrt (eta 0) * U0 t q p.1 + Real.sqrt (eta 1) * U1 t q p.2) ^ 2 := by
        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun q _ => ?_))
        refine Fintype.sum_equiv (piFinTwoEquiv (fun i => Fin (c.messages i))) _ _ ?_
        intro msg
        simp only [cw, cmu, Fin.sum_univ_two, hU0, hU1, piFinTwoEquiv_apply]
        ring
    _ = ∑ t, ∑ q, (M1 * (eta 0 * ∑ a, (U0 t q a) ^ 2) + M0 * (eta 1 * ∑ b, (U1 t q b) ^ 2)) := by
        refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun q _ => ?_))
        rw [pair_sum M0 M1 (U0 t q) (U1 t q) (sum_center_zero M0 hM0 _),
          Real.sq_sqrt h0, Real.sq_sqrt h1]
    _ ≤ ∑ t, ∑ q, (M1 * (eta 0 * ∑ a, (c.encode 0 a t q) ^ 2) +
          M0 * (eta 1 * ∑ b, (c.encode 1 b t q) ^ 2)) := by
        refine Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun q _ => ?_))
        have k0 := sum_sq_center M0 hM0 (fun a => c.encode 0 a t q)
        have k1 := sum_sq_center M1 hM1 (fun b => c.encode 1 b t q)
        have hM0r : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
        have hM1r : (0 : ℝ) ≤ M1 := Nat.cast_nonneg _
        have ka : eta 0 * ∑ a, (U0 t q a) ^ 2 ≤ eta 0 * ∑ a, (c.encode 0 a t q) ^ 2 :=
          mul_le_mul_of_nonneg_left k0 h0
        have kb : eta 1 * ∑ b, (U1 t q b) ^ 2 ≤ eta 1 * ∑ b, (c.encode 1 b t q) ^ 2 :=
          mul_le_mul_of_nonneg_left k1 h1
        have := mul_le_mul_of_nonneg_left ka hM1r
        have := mul_le_mul_of_nonneg_left kb hM0r
        linarith
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, nsq]
        rw [swap3 (fun a t q => (c.encode 0 a t q) ^ 2), swap3 (fun b t q => (c.encode 1 b t q) ^ 2)]

lemma cost_bound {m d n : ℕ} (c : GaussianCode m d n) (i : Fin m) (hn : 0 < n) (P : ℝ)
    (h : inputCost c (fun _ => 1 / (n : ℝ)) i ≤ P) :
    ∑ a, nsq (c.encode i a) ≤ n * P * c.messages i := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (0 : ℝ) < c.messages i := by exact_mod_cast c.messagesPositive i
  unfold inputCost at h
  rw [div_le_iff₀ hM] at h
  have e : ∑ a : Fin (c.messages i), ∑ t, 1 / (n : ℝ) * ∑ q, (c.encode i a t q) ^ 2 =
      1 / (n : ℝ) * ∑ a, nsq (c.encode i a) := by
    simp only [← Finset.mul_sum, nsq]
  rw [e] at h
  have : ∑ a, nsq (c.encode i a) = n * (1 / (n : ℝ) * ∑ a, nsq (c.encode i a)) := by
    field_simp
  rw [this]
  calc (n : ℝ) * (1 / (n : ℝ) * ∑ a, nsq (c.encode i a)) ≤ n * (P * c.messages i) :=
        mul_le_mul_of_nonneg_left h hnr.le
    _ = n * P * c.messages i := by ring

lemma count_markov {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (c : ℝ) :
    ((Finset.univ.filter (fun a => c < f a)).card : ℝ) * c ≤ ∑ a, f a := by
  calc ((Finset.univ.filter (fun a => c < f a)).card : ℝ) * c
      = ∑ a ∈ Finset.univ.filter (fun a => c < f a), c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => c < f a), f a :=
        Finset.sum_le_sum (fun a ha => (Finset.mem_filter.1 ha).2.le)
    _ ≤ ∑ a, f a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => hf a)

set_option maxHeartbeats 1000000 in
theorem mac_conv (n : ℕ) (hn : 0 < n) (c : GaussianCode 2 2 n) (η nA nB ε δ : ℝ)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (hA : 0 ≤ nA) (hB : 0 ≤ nB) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : ε ≤ δ / 16)
    (hcost : ∀ i, inputCost c (fun _ => 1 / (n : ℝ)) i ≤ (![nA, nB] : Fin 2 → ℝ) i)
    (herr : measuredBlockError c (1 / 2) (![η, 1 - η] : Fin 2 → ℝ) ≤ ε)
    (htail : n * (2 * V2 (1 / 2)) / (n * δ) ^ 2 +
      (1 / 2) * (n * ((η * nA + (1 - η) * nB) * (1 + δ) + δ)) / (n * δ) ^ 2 ≤ 1 / 4) :
    Real.log (c.messages 0) + Real.log (c.messages 1) ≤
      Real.log (8 / δ) + n * Real.log (1 + (η * nA + (1 - η) * nB) * (1 + δ) + 4 * δ) +
        n * δ := by
  obtain ⟨S, hS⟩ : ∃ S, S = η * nA + (1 - η) * nB := ⟨_, rfl⟩
  rw [← hS] at htail ⊢
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := mul_nonneg h0 hA
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hB
    linarith
  obtain ⟨P', hP'⟩ : ∃ P', P' = S * (1 + δ) + δ := ⟨_, rfl⟩
  rw [← hP'] at htail
  have hP'pos : 0 < P' := by rw [hP']; positivity
  have he0 : 0 ≤ (![η, 1 - η] : Fin 2 → ℝ) 0 := h0
  have he1 : 0 ≤ (![η, 1 - η] : Fin 2 → ℝ) 1 := by show 0 ≤ 1 - η; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (Fintype.card ((i : Fin 2) → Fin (c.messages i)) : ℝ) =
      (c.messages 0 : ℝ) * c.messages 1 := by
    simp [Fintype.card_pi, Fin.prod_univ_two]
  have hM0 : (0 : ℝ) < c.messages 0 := by exact_mod_cast c.messagesPositive 0
  have hM1 : (0 : ℝ) < c.messages 1 := by exact_mod_cast c.messagesPositive 1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ((i : Fin 2) → Fin (c.messages i)) := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN, hcard]; positivity
  set eta : Fin 2 → ℝ := ![η, 1 - η] with heta
  set e : ((i : Fin 2) → Fin (c.messages i)) → ℝ := fun msg =>
    ((blockNoise 2 n (1 / 2)) {z | c.decode (cw c eta msg + z) ≠ msg}).toReal with he
  have he_nonneg : ∀ msg, 0 ≤ e msg := fun _ => ENNReal.toReal_nonneg
  have hsum_e : ∑ msg, e msg ≤ ε * N := by
    have : measuredBlockError c (1 / 2) eta = (∑ msg, e msg) / N := by
      rw [hN, hcard, ← Fin.prod_univ_two (fun i => (c.messages i : ℝ))]
      rfl
    rw [this, div_le_iff₀ hNpos] at herr
    exact herr
  have hpow : ∑ msg, nsq (cw c eta msg - cmu c eta) ≤ N * (n * S) := by
    have hcb := center_bound c eta he0 he1
    have hc0 := cost_bound c 0 hn nA (hcost 0)
    have hc1 := cost_bound c 1 hn nB (hcost 1)
    have k0 : (c.messages 1 : ℝ) * (eta 0 * ∑ a, nsq (c.encode 0 a)) ≤
        c.messages 1 * (eta 0 * (n * nA * c.messages 0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc0 he0) hM1.le
    have k1 : (c.messages 0 : ℝ) * (eta 1 * ∑ b, nsq (c.encode 1 b)) ≤
        c.messages 0 * (eta 1 * (n * nB * c.messages 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 he1) hM0.le
    have e0 : eta 0 = η := rfl
    have e1 : eta 1 = 1 - η := rfl
    have heq : (c.messages 1 : ℝ) * (eta 0 * (n * nA * c.messages 0)) +
        c.messages 0 * (eta 1 * (n * nB * c.messages 1)) = N * (n * S) := by
      rw [hN, hcard, hS, e0, e1]; ring
    linarith
  set G := Finset.univ.filter (fun msg : (i : Fin 2) → Fin (c.messages i) =>
    e msg ≤ 1 / 4 ∧ nsq (cw c eta msg - cmu c eta) ≤ n * P') with hG
  set A1 := Finset.univ.filter (fun msg : (i : Fin 2) → Fin (c.messages i) => 1 / 4 < e msg)
    with hA1
  set A2 := Finset.univ.filter (fun msg : (i : Fin 2) → Fin (c.messages i) =>
    n * P' < nsq (cw c eta msg - cmu c eta)) with hA2
  have hcover : (Finset.univ : Finset ((i : Fin 2) → Fin (c.messages i))) ⊆ G ∪ (A1 ∪ A2) := by
    intro msg _
    rw [Finset.mem_union, Finset.mem_union, hG, hA1, hA2, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases k1 : e msg ≤ 1 / 4
    · by_cases k2 : nsq (cw c eta msg - cmu c eta) ≤ n * P'
      · exact Or.inl ⟨Finset.mem_univ _, k1, k2⟩
      · exact Or.inr (Or.inr ⟨Finset.mem_univ _, lt_of_not_ge k2⟩)
    · exact Or.inr (Or.inl ⟨Finset.mem_univ _, lt_of_not_ge k1⟩)
  have hcard_le : N ≤ G.card + A1.card + A2.card := by
    have k1 := Finset.card_le_card hcover
    have k2 := Finset.card_union_le G (A1 ∪ A2)
    have k3 := Finset.card_union_le A1 A2
    rw [Finset.card_univ] at k1
    have : Fintype.card ((i : Fin 2) → Fin (c.messages i)) ≤ G.card + A1.card + A2.card := by
      omega
    rw [hN]; exact_mod_cast this
  have hA1b : (A1.card : ℝ) * (1 / 4) ≤ ε * N := le_trans (count_markov e he_nonneg (1 / 4)) hsum_e
  have hA2b : (A2.card : ℝ) * (n * P') ≤ N * (n * S) :=
    le_trans (count_markov (fun msg => nsq (cw c eta msg - cmu c eta)) (fun _ => nsq_nonneg _)
      (n * P')) hpow
  have hA2c : (A2.card : ℝ) * P' ≤ N * S := by
    have : (n : ℝ) * ((A2.card : ℝ) * P') ≤ n * (N * S) := by
      calc (n : ℝ) * ((A2.card : ℝ) * P') = (A2.card : ℝ) * (n * P') := by ring
        _ ≤ N * (n * S) := hA2b
        _ = n * (N * S) := by ring
    exact le_of_mul_le_mul_left this hnr
  have hA2d : (A2.card : ℝ) * (1 + δ) ≤ N := by
    have k1 : (A2.card : ℝ) * (1 + δ) * P' ≤ N * P' := by
      calc (A2.card : ℝ) * (1 + δ) * P' = ((A2.card : ℝ) * P') * (1 + δ) := by ring
        _ ≤ (N * S) * (1 + δ) := mul_le_mul_of_nonneg_right hA2c (by linarith)
        _ = N * (S * (1 + δ)) := by ring
        _ ≤ N * P' := mul_le_mul_of_nonneg_left (by rw [hP']; linarith) hNpos.le
    exact le_of_mul_le_mul_right k1 hP'pos
  have hA2e : (A2.card : ℝ) ≤ N - N * δ / 2 := by
    have k3 : (A2.card : ℝ) * (1 + δ) * (1 - δ / 2) ≤ N * (1 - δ / 2) :=
      mul_le_mul_of_nonneg_right hA2d (by linarith)
    have k4 : (A2.card : ℝ) * (1 + δ) * (1 - δ / 2) = A2.card + A2.card * (δ * (1 - δ)) / 2 := by
      ring
    have k5 : 0 ≤ (A2.card : ℝ) * (δ * (1 - δ)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ.le (by linarith))
    have k6 : N * (1 - δ / 2) = N - N * δ / 2 := by ring
    rw [k4, k6] at k3
    linarith
  have hA1e : (A1.card : ℝ) ≤ N * δ / 4 := by
    have k1 : ε * N ≤ δ / 16 * N := mul_le_mul_of_nonneg_right hε hNpos.le
    have k2 : δ / 16 * N = N * δ / 16 := by ring
    linarith
  have hGcard : N * δ / 4 ≤ G.card := by linarith
  have hgood : ∀ j ∈ G, blockNoise 2 n (1 / 2) {z | c.decode (cw c eta j + z) ≠ j} ≤
      ENNReal.ofReal (1 / 4) ∧ nsq (cw c eta j - cmu c eta) ≤ n * P' := by
    intro j hj
    rw [hG, Finset.mem_filter] at hj
    refine ⟨?_, hj.2.2⟩
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).2 hj.2.1
  have hpack := packing n hn G (cw c eta) (cmu c eta) c.decode c.measurableDecode P' δ
    hP'pos.le hδ hgood htail
  -- conclude
  set Q := 1 + P' + 3 * δ with hQ
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hNb : N ≤ 8 / δ * Q ^ n * Real.exp (n * δ) := by
    have k1 : N * δ / 4 ≤ 2 * Q ^ n * Real.exp (n * δ) := le_trans hGcard hpack
    have k2 : N = (N * δ / 4) * (4 / δ) := by field_simp
    rw [k2]
    calc (N * δ / 4) * (4 / δ) ≤ (2 * Q ^ n * Real.exp (n * δ)) * (4 / δ) :=
          mul_le_mul_of_nonneg_right k1 (by positivity)
      _ = 8 / δ * Q ^ n * Real.exp (n * δ) := by ring
  have hlog := Real.log_le_log hNpos hNb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp] at hlog
  have hlogN : Real.log N = Real.log (c.messages 0) + Real.log (c.messages 1) := by
    rw [hN, hcard, Real.log_mul hM0.ne' hM1.ne']
  have hQ' : Q = 1 + S * (1 + δ) + 4 * δ := by rw [hQ, hP']; ring
  rw [← hlogN, ← hQ']
  linarith

theorem sum_rate_le (η nA nB : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hA : 0 ≤ nA) (hB : 0 ≤ nB)
    (R : Fin 2 → ℝ)
    (hR : GaussianAchievable 2 (1 / 2) (![η, 1 - η] : Fin 2 → ℝ) (![nA, nB] : Fin 2 → ℝ) R)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    R 0 + R 1 ≤ Real.log (1 + (η * nA + (1 - η) * nB) * (1 + δ) + 4 * δ) + 2 * δ := by
  obtain ⟨S, hS⟩ : ∃ S, S = η * nA + (1 - η) * nB := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := mul_nonneg h0 hA
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hB
    linarith
  obtain ⟨P', hP'⟩ : ∃ P', P' = S * (1 + δ) + δ := ⟨_, rfl⟩
  have hP'pos : 0 < P' := by rw [hP']; positivity
  have hV := V2_nonneg (1 / 2)
  have hl8 : 0 < Real.log (8 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = 2 * Real.log (8 / δ) / δ := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 4 * (2 * V2 (1 / 2) + P' / 2) / δ ^ 2 := ⟨_, rfl⟩
  have hK1n : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2n : 0 ≤ K2 := by rw [hK2]; positivity
  obtain ⟨n, hn, hn0, c, hcost, herr, hrate⟩ := hR.2 (δ / 16) (by positivity) (⌈K1 + K2⌉₊ + 1)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnK : K1 + K2 ≤ n := by
    have k1 : K1 + K2 ≤ (⌈K1 + K2⌉₊ : ℝ) := Nat.le_ceil _
    have k2 : ((⌈K1 + K2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈K1 + K2⌉₊ ≤ n)
    linarith
  have htail : n * (2 * V2 (1 / 2)) / (n * δ) ^ 2 +
      (1 / 2) * (n * ((η * nA + (1 - η) * nB) * (1 + δ) + δ)) / (n * δ) ^ 2 ≤ 1 / 4 := by
    rw [← hS, ← hP']
    have e : n * (2 * V2 (1 / 2)) / (n * δ) ^ 2 + (1 / 2) * (n * P') / (n * δ) ^ 2 =
        (2 * V2 (1 / 2) + P' / 2) / (n * δ ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have k : K2 * δ ^ 2 = 4 * (2 * V2 (1 / 2) + P' / 2) := by rw [hK2]; field_simp
    have k2 : K2 * δ ^ 2 ≤ n * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hconv := mac_conv n hn c η nA nB (δ / 16) δ h0 h1 hA hB hδ hδ1 le_rfl hcost herr htail
  rw [← hS] at hconv
  have r0 := hrate 0
  have r1 := hrate 1
  have hsum : R 0 + R 1 - 2 * (δ / 16) ≤
      (Real.log (c.messages 0) + Real.log (c.messages 1)) * (n : ℝ)⁻¹ := by
    rw [add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]; linarith
  have hbound : (Real.log (c.messages 0) + Real.log (c.messages 1)) * (n : ℝ)⁻¹ ≤
      Real.log (8 / δ) / n + Real.log (1 + S * (1 + δ) + 4 * δ) + δ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hnr]
    have : (Real.log (8 / δ) / n + Real.log (1 + S * (1 + δ) + 4 * δ) + δ) * n =
        Real.log (8 / δ) + n * Real.log (1 + S * (1 + δ) + 4 * δ) + n * δ := by
      field_simp
    rw [this]; exact hconv
  have hl : Real.log (8 / δ) / n ≤ δ / 2 := by
    rw [div_le_iff₀ hnr]
    have k : K1 * δ = 2 * Real.log (8 / δ) := by rw [hK1]; field_simp
    have k2 : K1 * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    nlinarith
  linarith

theorem het_sum_upper (η nA nB : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hA : 0 ≤ nA) (hB : 0 ≤ nB) :
    ∀ s ∈ heterodyneSums η nA nB, s ≤ Real.log (1 + η * nA + (1 - η) * nB) := by
  rintro s ⟨R, hR, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = η * nA + (1 - η) * nB := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    have := mul_nonneg h0 hA
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) hB
    linarith
  have hL : Real.log (1 + η * nA + (1 - η) * nB) = Real.log (1 + S) := by rw [hS, add_assoc]
  rw [hL]
  have hsub : {R : Fin 2 → ℝ | GaussianAchievable 2 (1 / 2) (![η, 1 - η] : Fin 2 → ℝ)
      (![nA, nB] : Fin 2 → ℝ) R} ⊆ {R : Fin 2 → ℝ | R 0 + R 1 ≤ Real.log (1 + S)} := by
    intro R hR
    have hc : ContinuousAt (fun δ : ℝ => Real.log (1 + S * (1 + δ) + 4 * δ) + 2 * δ) 0 := by
      have k1 : ContinuousAt (fun δ : ℝ => 1 + S * (1 + δ) + 4 * δ) 0 := by fun_prop
      have k2 : (fun δ : ℝ => 1 + S * (1 + δ) + 4 * δ) 0 ≠ 0 := by
        simp only [add_zero, mul_one, mul_zero]; linarith
      exact (k1.log k2).add (by fun_prop)
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [add_zero, mul_one, mul_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
    have := sum_rate_le η nA nB h0 h1 hA hB R hR δ hδ.1 hδ.2
    rw [← hS] at this
    exact this
  have hclosed : IsClosed {R : Fin 2 → ℝ | R 0 + R 1 ≤ Real.log (1 + S)} :=
    isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  exact closure_minimal hsub hclosed hR

end Gd


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace Gd
open QAlgorithms.Papers.Independent.Frontier18.P04
open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy)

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

end Gd

open QAlgorithms.Papers.Independent.Frontier18.P04 in
open QAlgorithms.Papers.Independent.Information100.P49 (thermalEntropy) in
theorem solution :
    (∀ eta nA nB : ℝ, 0 ≤ eta → eta ≤ 1 → 0 ≤ nA → 0 ≤ nB →
      IsGreatest (heterodyneSums eta nA nB) (Real.log (1 + eta * nA + (1 - eta) * nB))) ∧
    Tendsto (fun x : ℝ => Real.log (1 + x) / thermalEntropy x) atTop (𝓝 1) := by
  refine ⟨fun eta nA nB h0 h1 hA hB =>
    ⟨Gd.het_sum_mem eta nA nB h0 h1 hA hB, Gd.het_sum_upper eta nA nB h0 h1 hA hB⟩, ?_⟩
  simpa only [one_mul] using Gd.ratio_tendsto 1 le_rfl
