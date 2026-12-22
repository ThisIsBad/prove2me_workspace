import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_History
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy
import Definitions.Def_DynamicAssortment_Separation_AssumptionOne

open MeasureTheory

namespace DynamicAssortment.Separation

/-! ### Choice probabilities form a probability distribution -/

lemma cdf_mul (g h : ℝ → ℝ) (hg : Integrable g) (hh : Integrable h) (a : ℝ) :
    (∫ x in Set.Iic a, g x) * (∫ x in Set.Iic a, h x) =
      ∫ y in Set.Iic a, ((∫ x in Set.Iic y, g x) * h y + g y * (∫ x in Set.Iic y, h x)) := by
  set ν := (volume : Measure ℝ).restrict (Set.Iic a) with hν
  have hg' : Integrable g ν := hg.integrableOn
  have hh' : Integrable h ν := hh.integrableOn
  have hK : Integrable (fun z : ℝ × ℝ => g z.1 * h z.2) (ν.prod ν) := hg'.mul_prod hh'
  have hm1 : MeasurableSet {z : ℝ × ℝ | z.1 ≤ z.2} := measurableSet_le measurable_fst measurable_snd
  have hm2 : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} := measurableSet_lt measurable_snd measurable_fst
  have i1 := hK.indicator hm1
  have i2 := hK.indicator hm2
  have e1 : ∀ y, (∫ x, ({z : ℝ × ℝ | z.1 ≤ z.2}.indicator
      (fun z : ℝ × ℝ => g z.1 * h z.2)) (x, y) ∂ν) = (∫ x in Set.Iic a ∩ Set.Iic y, g x) * h y := by
    intro y
    have : (fun x => ({z : ℝ × ℝ | z.1 ≤ z.2}.indicator
      (fun z : ℝ × ℝ => g z.1 * h z.2)) (x, y)) = (Set.Iic y).indicator (fun x => g x * h y) := by
      funext x
      simp [Set.indicator_apply]
    rw [this, integral_indicator measurableSet_Iic, hν, Measure.restrict_restrict measurableSet_Iic,
      integral_mul_const, Set.inter_comm]
  have e2 : ∀ x, (∫ y, ({z : ℝ × ℝ | z.2 < z.1}.indicator
      (fun z : ℝ × ℝ => g z.1 * h z.2)) (x, y) ∂ν) = g x * (∫ y in Set.Iic a ∩ Set.Iio x, h y) := by
    intro x
    have : (fun y => ({z : ℝ × ℝ | z.2 < z.1}.indicator
      (fun z : ℝ × ℝ => g z.1 * h z.2)) (x, y)) = (Set.Iio x).indicator (fun y => g x * h y) := by
      funext y
      simp [Set.indicator_apply]
    rw [this, integral_indicator measurableSet_Iio, hν, Measure.restrict_restrict measurableSet_Iio,
      integral_const_mul, Set.inter_comm]
  have j1 := i1.integral_prod_right
  have j2 := i2.integral_prod_left
  have s1 := integral_prod_symm _ i1
  have s2 := integral_prod _ i2
  simp only [e1] at j1 s1
  simp only [e2] at j2 s2
  have split : (∫ z, g z.1 * h z.2 ∂(ν.prod ν)) =
      (∫ z, ({z : ℝ × ℝ | z.1 ≤ z.2}.indicator (fun z : ℝ × ℝ => g z.1 * h z.2)) z ∂(ν.prod ν)) +
      (∫ z, ({z : ℝ × ℝ | z.2 < z.1}.indicator (fun z : ℝ × ℝ => g z.1 * h z.2)) z ∂(ν.prod ν)) := by
    rw [← integral_add i1 i2]
    congr 1
    funext z
    by_cases hz : z.1 ≤ z.2
    · simp [Set.indicator_apply, hz, not_lt.2 hz]
    · simp [Set.indicator_apply, hz, not_le.1 hz]
  rw [← integral_prod_mul, split, s1, s2, ← integral_add j1 j2]
  apply setIntegral_congr_fun measurableSet_Iic
  intro y hy
  have hy' : y ≤ a := hy
  have a1 : Set.Iic a ∩ Set.Iic y = Set.Iic y := by
    rw [Set.Iic_inter_Iic, min_eq_right hy']
  have a2 : Set.Iic a ∩ Set.Iio y = Set.Iio y := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans hy', h⟩⟩
  simp only [a1, a2, integral_Iic_eq_integral_Iio]

section choice
variable {f : ℝ → ℝ} (hf : IsNoiseDensity f)
include hf

lemma cdf_nonneg (x : ℝ) : 0 ≤ noiseCDF f x :=
  setIntegral_nonneg measurableSet_Iic fun y _ => (hf.pos y).le

lemma cdf_le_one (x : ℝ) : noiseCDF f x ≤ 1 := by
  rw [← hf.integral_eq_one]
  exact setIntegral_le_integral hf.integrable (Filter.Eventually.of_forall fun y => (hf.pos y).le)

lemma cdf_pos (x : ℝ) : 0 < noiseCDF f x := by
  unfold noiseCDF
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => (hf.pos y).le) hf.integrable.integrableOn]
  have : Function.support f = Set.univ := by
    ext y; simp [(hf.pos y).ne']
  rw [this, Set.univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma cdf_mono : Monotone (noiseCDF f) := by
  intro x y hxy
  exact setIntegral_mono_set hf.integrable.integrableOn
    (Filter.Eventually.of_forall fun y => (hf.pos y).le) (Set.Iic_subset_Iic.2 hxy).eventuallyLE

lemma cdf_meas (m : ℝ) : Measurable fun x => noiseCDF f (x - m) :=
  (cdf_mono hf).measurable.comp (measurable_id.sub_const m)

lemma shift_int (m : ℝ) : Integrable fun x => f (x - m) := hf.integrable.comp_sub_right m

lemma cdf_shift (m x : ℝ) : (∫ y in Set.Iic x, f (y - m)) = noiseCDF f (x - m) := by
  unfold noiseCDF
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_sub_right_eq_self (fun y => (Set.Iic (x - m)).indicator f y) m]
  congr 1
  funext y
  simp [Set.indicator_apply]

variable {N : ℕ} (μ : Fin N → ℝ)

lemma prod_int (S : Finset (Fin N)) (g : ℝ → ℝ) (hg : Integrable g) :
    Integrable fun x => (∏ j ∈ S, noiseCDF f (x - μ j)) * g x := by
  refine hg.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Finset.measurable_prod _ fun j _ => cdf_meas hf (μ j)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => cdf_nonneg hf _)]
    exact Finset.prod_le_one (fun j _ => cdf_nonneg hf _) fun j _ => cdf_le_one hf _

lemma F_int (g : ℝ → ℝ) (hg : Integrable g) : Integrable fun x => noiseCDF f x * g x := by
  have := cdf_meas hf 0
  simp only [sub_zero] at this
  refine hg.bdd_mul (c := 1) this.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (cdf_nonneg hf _)]
  exact cdf_le_one hf _

lemma choice_int (S : Finset (Fin N)) (i : Fin N) :
    Integrable fun x => (∏ j ∈ S.erase i, noiseCDF f (x - μ j)) * noiseCDF f x * f (x - μ i) := by
  have := prod_int hf μ (S.erase i) _ (F_int hf _ (shift_int hf (μ i)))
  simpa only [mul_assoc] using this

/-- density of the maximum of the utilities in `S ∪ {0}` -/
lemma max_density (S : Finset (Fin N)) : ∀ x,
    (∏ j ∈ S, noiseCDF f (x - μ j)) * noiseCDF f x =
      ∫ y in Set.Iic x, ((∏ j ∈ S, noiseCDF f (y - μ j)) * f y +
        ∑ i ∈ S, (∏ j ∈ S.erase i, noiseCDF f (y - μ j)) * noiseCDF f y * f (y - μ i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro x; simp [noiseCDF]
  | insert a S ha ih =>
    intro x
    have hD : Integrable fun y => ((∏ j ∈ S, noiseCDF f (y - μ j)) * f y +
        ∑ i ∈ S, (∏ j ∈ S.erase i, noiseCDF f (y - μ j)) * noiseCDF f y * f (y - μ i)) :=
      (prod_int hf μ S f hf.integrable).add (integrable_finset_sum _ fun i _ => choice_int hf μ S i)
    rw [Finset.prod_insert ha, mul_assoc, ih x, ← cdf_shift hf, cdf_mul _ _ (shift_int hf (μ a)) hD]
    apply setIntegral_congr_fun measurableSet_Iic
    intro y _
    simp only
    rw [← ih y, cdf_shift hf, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha,
      mul_add, Finset.mul_sum]
    have : ∀ i ∈ S, noiseCDF f (y - μ a) *
        ((∏ j ∈ S.erase i, noiseCDF f (y - μ j)) * noiseCDF f y * f (y - μ i)) =
        (∏ j ∈ (insert a S).erase i, noiseCDF f (y - μ j)) * noiseCDF f y * f (y - μ i) := by
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl this]
    ring

lemma cdf_tendsto (m : ℝ) :
    Filter.Tendsto (fun x => noiseCDF f (x - m)) Filter.atTop (nhds 1) := by
  have h := (aecover_Iic (μ := (volume : Measure ℝ)) (Filter.tendsto_id (α := ℝ)
    (x := Filter.atTop))).integral_tendsto_of_countably_generated hf.integrable
  rw [hf.integral_eq_one] at h
  exact h.comp (Filter.tendsto_atTop_add_const_right _ (-m) Filter.tendsto_id)

lemma sum_choice (S : Finset (Fin N)) :
    noPurchaseProb f μ S + ∑ i ∈ S, choiceProb f μ S i = 1 := by
  have hD : Integrable fun y => ((∏ j ∈ S, noiseCDF f (y - μ j)) * f y +
        ∑ i ∈ S, (∏ j ∈ S.erase i, noiseCDF f (y - μ j)) * noiseCDF f y * f (y - μ i)) :=
      (prod_int hf μ S f hf.integrable).add (integrable_finset_sum _ fun i _ => choice_int hf μ S i)
  have h1 := (aecover_Iic (μ := (volume : Measure ℝ)) (Filter.tendsto_id (α := ℝ)
    (x := Filter.atTop))).integral_tendsto_of_countably_generated hD
  have h2 : Filter.Tendsto (fun x => (∏ j ∈ S, noiseCDF f (x - μ j)) * noiseCDF f x)
      Filter.atTop (nhds 1) := by
    have a := tendsto_finset_prod S fun j _ => cdf_tendsto hf (μ j)
    have b := cdf_tendsto hf 0
    simp only [sub_zero] at b
    simpa using a.mul b
  have h3 := tendsto_nhds_unique (h1.congr fun x => (max_density hf μ S x).symm) h2
  rw [integral_add (prod_int hf μ S f hf.integrable)
    (integrable_finset_sum _ fun i _ => choice_int hf μ S i),
    integral_finset_sum _ fun i _ => choice_int hf μ S i] at h3
  rw [← h3]
  unfold noPurchaseProb
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [choiceProb, if_pos hi]

lemma integral_pos_of_pos {g : ℝ → ℝ} (hg : Integrable g) (h : ∀ x, 0 < g x) : 0 < ∫ x, g x := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) hg]
  have : Function.support g = Set.univ := by
    ext y; simp [(h y).ne']
  rw [this, Real.volume_univ]
  exact ENNReal.zero_lt_top

lemma choice_pos (S : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) : 0 < choiceProb f μ S i := by
  rw [choiceProb, if_pos hi]
  exact integral_pos_of_pos hf (choice_int hf μ S i) fun x =>
    mul_pos (mul_pos (Finset.prod_pos fun j _ => cdf_pos hf _) (cdf_pos hf _)) (hf.pos _)

lemma noPurchase_pos (S : Finset (Fin N)) : 0 < noPurchaseProb f μ S :=
  integral_pos_of_pos hf (prod_int hf μ S f hf.integrable) fun x =>
    mul_pos (Finset.prod_pos fun j _ => cdf_pos hf _) (hf.pos _)

lemma choice_nonneg (S : Finset (Fin N)) (i : Fin N) : 0 ≤ choiceProb f μ S i := by
  by_cases hi : i ∈ S
  · exact (choice_pos hf μ S i hi).le
  · rw [choiceProb, if_neg hi]

lemma outcome_nonneg (S : Finset (Fin N)) (o : Option (Fin N)) : 0 ≤ outcomeProb f μ S o := by
  cases o with
  | none => exact (noPurchase_pos hf μ S).le
  | some i => exact choice_nonneg hf μ S i

lemma sum_choice_univ (S : Finset (Fin N)) (v : Fin N → ℝ) :
    ∑ i, v i * choiceProb f μ S i = ∑ i ∈ S, v i * choiceProb f μ S i := by
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro i _ hi
  rw [choiceProb, if_neg hi, mul_zero]

lemma outcome_sum (S : Finset (Fin N)) : ∑ o, outcomeProb f μ S o = 1 := by
  rw [Fintype.sum_option, ← sum_choice hf μ S]
  have := sum_choice_univ hf μ S (fun _ => 1)
  simp only [one_mul] at this
  simp only [outcomeProb, this]

lemma choice_le_one (S : Finset (Fin N)) (i : Fin N) : choiceProb f μ S i ≤ 1 := by
  rw [← outcome_sum hf μ S]
  exact Finset.single_le_sum (f := outcomeProb f μ S) (fun o _ => outcome_nonneg hf μ S o)
    (Finset.mem_univ (some i))

end choice

/-! ### Sequential products over histories -/

section seq
variable {N : ℕ}

/-- one-step kernel family -/
abbrev Ker (N T : ℕ) := (t : Fin T) → (Fin t.val → Option (Fin N)) → Option (Fin N) → ℝ

noncomputable def pathProd {T : ℕ} (q : Ker N T) (h : History N T) : ℝ :=
  ∏ t : Fin T, q t (histPrefix h t) (h t)

def kerInit {T : ℕ} (q : Ker N (T + 1)) : Ker N T := fun t pre o => q t.castSucc pre o

lemma pathProd_snoc {T : ℕ} (q : Ker N (T + 1)) (h : History N T) (o : Option (Fin N)) :
    pathProd q (Fin.snoc (α := fun _ => Option (Fin N)) h o) =
      pathProd (kerInit q) h * q (Fin.last T) h o := by
  unfold pathProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    have h1 : (Fin.snoc (α := fun _ => Option (Fin N)) h o : History N (T + 1)) t.castSucc = h t :=
      Fin.snoc_castSucc (α := fun _ => Option (Fin N)) o h t
    have h2 : histPrefix (Fin.snoc (α := fun _ => Option (Fin N)) h o : History N (T + 1))
        t.castSucc = histPrefix h t := by
      funext u
      exact Fin.snoc_castSucc (α := fun _ => Option (Fin N)) o h (Fin.castLE t.isLt.le u)
    rw [h1, h2]
    rfl
  · have h1 : (Fin.snoc (α := fun _ => Option (Fin N)) h o : History N (T + 1)) (Fin.last T) = o :=
      Fin.snoc_last (α := fun _ => Option (Fin N)) o h
    have h2 : histPrefix (Fin.snoc (α := fun _ => Option (Fin N)) h o : History N (T + 1))
        (Fin.last T) = h := by
      funext u
      exact Fin.snoc_castSucc (α := fun _ => Option (Fin N)) o h u
    rw [h1, h2]

lemma sum_pathProd {T : ℕ} (q : Ker N (T + 1)) :
    ∑ h, pathProd q h = ∑ h : History N T, pathProd (kerInit q) h * ∑ o, q (Fin.last T) h o := by
  rw [← (Fin.snocEquiv (fun _ : Fin (T + 1) => Option (Fin N))).sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  exact pathProd_snoc q h o

lemma sum_le_one : ∀ {T : ℕ} (q : Ker N T), (∀ t pre o, 0 ≤ q t pre o) →
    (∀ t pre, ∑ o, q t pre o ≤ 1) → ∑ h, pathProd q h ≤ 1
  | 0, q, _, _ => by simp [pathProd]
  | T + 1, q, h0, h1 => by
    rw [sum_pathProd]
    refine le_trans (Finset.sum_le_sum fun h _ => ?_)
      (sum_le_one (kerInit q) (fun t pre o => h0 t.castSucc pre o)
        (fun t pre => h1 t.castSucc pre))
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun t _ => h0 _ _ _) (h1 _ _)

lemma sum_eq_one : ∀ {T : ℕ} (q : Ker N T),
    (∀ t pre, ∑ o, q t pre o = 1) → ∑ h, pathProd q h = 1
  | 0, q, _ => by simp [pathProd]
  | T + 1, q, h1 => by
    rw [sum_pathProd, ← sum_eq_one (kerInit q) (fun t pre => h1 t.castSucc pre)]
    exact Finset.sum_congr rfl fun h _ => by rw [h1, mul_one]

lemma sum_eq_zero : ∀ {T : ℕ} (q : Ker N T) (s : Fin T),
    (∀ pre, ∑ o, q s pre o = 0) → (∀ t, t ≠ s → ∀ pre, ∑ o, q t pre o = 1) →
      ∑ h, pathProd q h = 0
  | 0, _, s, _, _ => s.elim0
  | T + 1, q, s, h0, h1 => by
    rw [sum_pathProd]
    induction s using Fin.lastCases with
    | last => exact Finset.sum_eq_zero fun h _ => by rw [h0, mul_zero]
    | cast s =>
      rw [← sum_eq_zero (kerInit q) s h0
        (fun t ht pre => h1 _ (fun h => ht (Fin.castSucc_injective _ h)) pre)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [h1 _ (Fin.castSucc_lt_last s).ne', mul_one]

end seq

section proc
variable {N T : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ) (π : Policy N T)
include hf

lemma histProb_nonneg (h : History N T) : 0 ≤ histProb f μ π h :=
  Finset.prod_nonneg fun _ _ => outcome_nonneg hf μ _ _

lemma histProb_sum : ∑ h, histProb f μ π h = 1 :=
  sum_eq_one (fun t pre o => outcomeProb f μ (π t pre) o) fun _ _ => outcome_sum hf μ _

lemma prob_mono {E F : History N T → Prop} (h : ∀ x, E x → F x) :
    prob f μ π E ≤ prob f μ π F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hE : E x
  · rw [if_pos hE, if_pos (h x hE)]
  · rw [if_neg hE]
    split_ifs
    exacts [histProb_nonneg hf μ π x, le_rfl]

lemma prob_le_one (E : History N T → Prop) : prob f μ π E ≤ 1 := by
  classical
  rw [← histProb_sum hf μ π]
  unfold prob
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  exacts [le_rfl, histProb_nonneg hf μ π x]

lemma prob_union {ι : Type*} (s : Finset ι) (E : ι → History N T → Prop) :
    prob f μ π (fun h => ∃ i ∈ s, E i h) ≤ ∑ i ∈ s, prob f μ π (E i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have nn : ∀ i ∈ s, 0 ≤ if E i x then histProb f μ π x else 0 := by
    intro i _
    split_ifs
    exacts [histProb_nonneg hf μ π x, le_rfl]
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    refine le_trans ?_ (Finset.single_le_sum nn hi)
    rw [if_pos hE]
  · exact Finset.sum_nonneg nn

/-- Markov's inequality on histories. -/
lemma prob_markov (E : History N T → Prop) (M : History N T → ℝ) (c : ℝ)
    (hM : ∀ x, 0 ≤ M x) (hE : ∀ x, E x → Real.exp c ≤ M x)
    (h1 : ∑ x, histProb f μ π x * M x ≤ 1) : prob f μ π E ≤ Real.exp (-c) := by
  classical
  have : prob f μ π E ≤ Real.exp (-c) * ∑ x, histProb f μ π x * M x := by
    unfold prob
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 := histProb_nonneg hf μ π x
    split_ifs with h
    · calc histProb f μ π x = Real.exp (-c) * (histProb f μ π x * Real.exp c) := by
            rw [mul_left_comm, ← Real.exp_add]; simp
        _ ≤ _ := by gcongr; exact hE x h
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg h0 (hM x))
  exact this.trans (mul_le_of_le_one_right (Real.exp_pos _).le h1)

lemma revenue_eq (w : Fin N → ℝ) (s : Fin T) :
    ∑ h, histProb f μ π h * outcomeProfit w (h s) =
      ∑ h, histProb f μ π h * profit f w μ (offeredAt π h s) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← sum_eq_zero (fun t pre o => outcomeProb f μ (π t pre) o *
    (if t = s then outcomeProfit w o - profit f w μ (π t pre) else 1)) s ?_ ?_]
  · refine Finset.sum_congr rfl fun h _ => ?_
    unfold pathProd
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ s
      (fun t => outcomeProfit w (h t) - profit f w μ (π t (histPrefix h t)))]
    simp only [Finset.mem_univ, if_true]
    rw [← mul_sub]
    rfl
  · intro pre
    simp only [if_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, outcome_sum hf, one_mul]
    rw [Fintype.sum_option]
    simp only [outcomeProfit, mul_zero, zero_add, outcomeProb, profit]
    rw [← sum_choice_univ hf μ _ w, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro t ht pre
    simp only [if_neg ht, mul_one, outcome_sum hf]

/-! ### Concentration -/

lemma one_step (S : Finset (Fin N)) (i : Fin N) (l : ℝ) (hl : |l| ≤ 1) :
    ∑ o, outcomeProb f μ S o *
      Real.exp (l * ((if o = some i then 1 else 0) - choiceProb f μ S i) - l ^ 2) ≤ 1 := by
  set p := choiceProb f μ S i with hp
  have p0 : 0 ≤ p := choice_nonneg hf μ S i
  have p1 : p ≤ 1 := choice_le_one hf μ S i
  have key : ∀ o : Option (Fin N), Real.exp (l * ((if o = some i then 1 else 0) - p)) ≤
      1 + l * ((if o = some i then 1 else 0) - p) + l ^ 2 := by
    intro o
    have hz : |(if o = some i then (1:ℝ) else 0) - p| ≤ 1 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have hy : |l * ((if o = some i then 1 else 0) - p)| ≤ |l| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hy.trans hl))).2
    have h2 := sq_le_sq.2 (hy.trans (le_refl |l|))
    linarith
  have hs : ∑ o, outcomeProb f μ S o * (if o = some i then (1:ℝ) else 0) = p := by
    simp [outcomeProb, hp]
  calc _ = Real.exp (-(l ^ 2)) * ∑ o, outcomeProb f μ S o *
        Real.exp (l * ((if o = some i then 1 else 0) - p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [sub_eq_add_neg _ (l ^ 2), Real.exp_add]; ring
    _ ≤ Real.exp (-(l ^ 2)) * ∑ o, outcomeProb f μ S o *
        (1 + l * ((if o = some i then 1 else 0) - p) + l ^ 2) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ =>
          mul_le_mul_of_nonneg_left (key o) (outcome_nonneg hf μ S o)) (Real.exp_pos _).le
    _ = Real.exp (-(l ^ 2)) * (1 + l ^ 2) := by
        congr 1
        have : ∀ o, outcomeProb f μ S o * (1 + l * ((if o = some i then 1 else 0) - p) + l ^ 2) =
          (1 + l ^ 2 - l * p) * outcomeProb f μ S o +
            l * (outcomeProb f μ S o * (if o = some i then (1:ℝ) else 0)) := fun o => by ring
        simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, outcome_sum hf, hs]
        ring
    _ ≤ Real.exp (-(l ^ 2)) * Real.exp (l ^ 2) := by
        gcongr; linarith [Real.add_one_le_exp (l ^ 2)]
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The exponential supermartingale. -/
lemma exp_super (A : Finset (Fin N)) (i : Fin N) (l : ℝ) (hl : |l| ≤ 1) (t : ℕ) (ht : t < T) :
    ∑ h, histProb f μ π h * Real.exp (l * (∑ u ∈ Finset.range t,
        (purchased (histSeq h) u i - choiceProb f μ A i) *
          (if offeredSeq π h u = A then (1 : ℝ) else 0)) -
        l ^ 2 * (visitCount (offeredSeq π h) A t : ℝ)) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (sum_le_one (fun s pre o => outcomeProb f μ (π s pre) o *
    (if s.val < t ∧ π s pre = A then
      Real.exp (l * ((if o = some i then 1 else 0) - choiceProb f μ A i) - l ^ 2) else 1)) ?_ ?_)
  · refine Finset.sum_congr rfl fun h _ => ?_
    unfold pathProd
    rw [Finset.prod_mul_distrib]
    congr 1
    let g : ℕ → ℝ := fun u => if u < t ∧ offeredSeq π h u = A then
      Real.exp (l * (purchased (histSeq h) u i - choiceProb f μ A i) - l ^ 2) else 1
    have e1 : ∀ s : Fin T, (if s.val < t ∧ π s (histPrefix h s) = A then
        Real.exp (l * ((if h s = some i then 1 else 0) - choiceProb f μ A i) - l ^ 2) else 1)
        = g s.val := by
      intro s
      simp only [g, offeredSeq, s.isLt, dif_pos, offeredAt, purchased, histSeq]
    rw [Finset.prod_congr rfl fun s _ => e1 s, Fin.prod_univ_eq_prod_range g T]
    have e2 : ∏ u ∈ Finset.range T, g u = ∏ u ∈ Finset.range t, g u := by
      symm
      apply Finset.prod_subset (Finset.range_subset_range.2 ht.le)
      intro u _ hu
      simp only [g]
      rw [if_neg]
      exact fun h => hu (Finset.mem_range.2 h.1)
    rw [e2]
    have e3 : (visitCount (offeredSeq π h) A t : ℝ) =
        ∑ u ∈ Finset.range t, if offeredSeq π h u = A then (1:ℝ) else 0 := by
      unfold visitCount
      rw [Finset.card_filter]; push_cast; rfl
    rw [e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun u hu => ?_
    simp only [g]
    by_cases hA : offeredSeq π h u = A
    · rw [if_pos hA, if_pos ⟨Finset.mem_range.1 hu, hA⟩, mul_one, mul_one]
    · rw [if_neg hA, if_neg fun h => hA h.2]; simp
  · intro s pre o
    refine mul_nonneg (outcome_nonneg hf μ _ _) ?_
    by_cases h : s.val < t ∧ π s pre = A
    · rw [if_pos h]; exact (Real.exp_pos _).le
    · rw [if_neg h]; exact zero_le_one
  · intro s pre
    by_cases h : s.val < t ∧ π s pre = A
    · simp only [if_pos h]
      rw [h.2]
      exact one_step hf μ A i l hl
    · simp only [if_neg h, mul_one, outcome_sum hf, le_refl]

/-- Deviation inequality for the purchase frequencies, any policy. -/
lemma freq_dev (A : Finset (Fin N)) (i : Fin N) {ε l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hle : l ≤ ε / 2) (t n : ℕ) (ht : t < T) :
    prob f μ π (fun h =>
          ε * (visitCount (offeredSeq π h) A t : ℝ)
              ≤ |∑ u ∈ Finset.range t,
                  (purchased (histSeq h) u i - choiceProb f μ A i) *
                    (if offeredSeq π h u = A then (1 : ℝ) else 0)| ∧
            n ≤ visitCount (offeredSeq π h) A t)
        ≤ 2 * Real.exp (-(l ^ 2 * n)) := by
  classical
  set X : History N T → ℝ := fun h => ∑ u ∈ Finset.range t,
    (purchased (histSeq h) u i - choiceProb f μ A i) *
      (if offeredSeq π h u = A then (1 : ℝ) else 0) with hX
  set V : History N T → ℕ := fun h => visitCount (offeredSeq π h) A t with hV
  have side : ∀ s : ℝ, |s| = 1 → prob f μ π (fun h => ε * (V h : ℝ) ≤ s * X h ∧ n ≤ V h) ≤
      Real.exp (-(l ^ 2 * n)) := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    refine prob_markov hf μ π _ (fun h => Real.exp ((s * l) * X h - (s * l) ^ 2 * (V h : ℝ))) _
      (fun x => (Real.exp_pos _).le) ?_ ?_
    · rintro x ⟨h1, h2⟩
      apply Real.exp_le_exp.2
      have h2' : (n:ℝ) ≤ V x := by exact_mod_cast h2
      have h3 : l * (ε * (V x : ℝ)) ≤ l * (s * X x) := by gcongr
      have h4 : (2 * l) * (l * (V x : ℝ)) ≤ ε * (l * (V x : ℝ)) := by gcongr; linarith
      have h5 : l ^ 2 * (n:ℝ) ≤ l ^ 2 * V x := by gcongr
      rw [mul_pow, hs2]
      nlinarith
    · refine exp_super hf μ π A i (s * l) ?_ t ht
      rw [abs_mul, hs, one_mul, abs_of_pos hl0]; exact hl1
  have hb : (Finset.univ : Finset Bool).sum (fun b => prob f μ π
      (fun h => ε * (V h : ℝ) ≤ (if b then 1 else -1) * X h ∧ n ≤ V h)) ≤
      2 * Real.exp (-(l ^ 2 * n)) := by
    rw [Fintype.sum_bool, two_mul]
    exact add_le_add (side _ (by simp)) (side _ (by simp))
  refine le_trans (prob_mono hf μ π ?_) ((prob_union hf μ π Finset.univ _).trans hb)
  rintro x ⟨h1, h2⟩
  rcases le_total 0 (X x) with h | h
  · exact ⟨true, Finset.mem_univ _, by rw [abs_of_nonneg h] at h1; simpa using h1, h2⟩
  · exact ⟨false, Finset.mem_univ _, by rw [abs_of_nonpos h] at h1; simpa using h1, h2⟩

end proc

/-! ### Local Lipschitz bound for the inverse -/

section norm
variable {N : ℕ}

lemma normOn_nonneg (A : Finset (Fin N)) (ν : Fin N → ℝ) : 0 ≤ normOn A ν := NNReal.coe_nonneg _

lemma abs_le_normOn {A : Finset (Fin N)} (ν : Fin N → ℝ) {i : Fin N} (hi : i ∈ A) :
    |ν i| ≤ normOn A ν := by
  have := Finset.le_sup (f := fun i => ‖ν i‖₊) hi
  have h2 : ((‖ν i‖₊ : NNReal) : ℝ) ≤ normOn A ν := NNReal.coe_le_coe.2 this
  simpa using h2

lemma normOn_lt {A : Finset (Fin N)} {ν : Fin N → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ A, |ν i| < c) : normOn A ν < c := by
  lift c to NNReal using hc.le
  unfold normOn
  rw [NNReal.coe_lt_coe, Finset.sup_lt_iff (by simpa using hc)]
  intro i hi
  rw [← NNReal.coe_lt_coe]
  simpa using h i hi

lemma normOn_congr {A : Finset (Fin N)} {ν ν' : Fin N → ℝ} (h : ∀ i ∈ A, ν i = ν' i) :
    normOn A ν = normOn A ν' := by
  unfold normOn
  rw [Finset.sup_congr rfl fun i hi => by rw [h i hi]]

lemma normOn_neg_sub (A : Finset (Fin N)) (a b : Fin N → ℝ) :
    normOn A (a - b) = normOn A (b - a) := by
  unfold normOn
  rw [Finset.sup_congr rfl fun i _ => by rw [Pi.sub_apply, ← nnnorm_neg, neg_sub, ← Pi.sub_apply]]

lemma unif (P : ℕ → ℝ → Prop) (mono : ∀ j a b, 0 < b → b ≤ a → P j a → P j b) (M : ℕ)
    (h : ∀ j < M, ∃ a, 0 < a ∧ P j a) : ∃ a, 0 < a ∧ ∀ j < M, P j a := by
  induction M with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ M ih =>
    obtain ⟨a, ha, h1⟩ := ih fun j hj => h j (hj.trans (Nat.lt_succ_self M))
    obtain ⟨b, hb, h2⟩ := h M (Nat.lt_succ_self M)
    refine ⟨min a b, lt_min ha hb, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact mono j a _ (lt_min ha hb) (min_le_left _ _) (h1 j hj)
    · exact mono j b _ (lt_min ha hb) (min_le_right _ _) h2

end norm

section local_bound
variable {N C : ℕ} {f : ℝ → ℝ} (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
  {eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)}

/-- the true choice probabilities on `A` -/
noncomputable abbrev pvec (f : ℝ → ℝ) (μ : Fin N → ℝ) (A : Finset (Fin N)) : Fin N → ℝ :=
  fun i => choiceProb f μ A i

include hf in
lemma pvec_mem (A : Finset (Fin N)) : pvec f μ A ∈ etaDomain A :=
  ⟨fun i hi => choice_pos hf μ A i hi, by
    have := sum_choice hf μ A
    have := noPurchase_pos hf μ A
    simp only [pvec]
    linarith⟩

lemma etaDomain_open (A : Finset (Fin N)) : IsOpen (etaDomain A) := by
  have : etaDomain A = (⋂ i ∈ A, {ρ : Fin N → ℝ | 0 < ρ i}) ∩ {ρ | ∑ i ∈ A, ρ i < 1} := by
    ext ρ; simp [etaDomain]
  rw [this]
  refine IsOpen.inter (isOpen_biInter_finset fun i _ => ?_) ?_
  · exact isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

include hf in
lemma eta_local_one (hid : Identifiability f C eta) (j : ℕ) (hj : j < numTests N C) :
    ∃ a, 0 < a ∧ ∀ q : Fin N → ℝ,
      normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q) < a →
      normOn (testAssortment N C j) (μ - eta (testAssortment N C j) q) ≤
        (1 / a + 1) * normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q) := by
  classical
  set A := testAssortment N C j with hA
  have hp := pvec_mem hf μ A
  obtain ⟨r, hr, L, hL⟩ := hid.locallyLipschitz j hj _ hp
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (etaDomain_open A) _ hp
  have hmu : ∀ i ∈ A, μ i = eta A (pvec f μ A) i :=
    hid.unique j hj _ hp μ fun i _ => rfl
  have hLp : 0 < 1 / (|L| + 1) := by positivity
  refine ⟨min (min r d) (1 / (|L| + 1)), lt_min (lt_min hr hd) hLp, fun q hq => ?_⟩
  set a := min (min r d) (1 / (|L| + 1)) with ha
  have ha0 : 0 < a := lt_min (lt_min hr hd) hLp
  have har : a ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have had : a ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have haL : |L| + 1 ≤ 1 / a := by
    rw [le_div_iff₀ ha0]
    have h1 : a ≤ 1 / (|L| + 1) := min_le_right _ _
    have h2 : 0 < |L| + 1 := by positivity
    calc (|L| + 1) * a ≤ (|L| + 1) * (1 / (|L| + 1)) := by gcongr
      _ = 1 := by field_simp
  have hqd : q ∈ etaDomain A := by
    have hm : (fun i => if i ∈ A then q i else pvec f μ A i) ∈ etaDomain A := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hd]
      intro i
      by_cases hi : i ∈ A
      · have := abs_le_normOn (pvec f μ A - q) hi
        simp only [if_pos hi, Real.dist_eq]
        rw [abs_sub_comm]
        exact lt_of_le_of_lt this (hq.trans_le had)
      · simp only [if_neg hi, dist_self]; exact hd
    refine ⟨fun i hi => ?_, ?_⟩
    · have := hm.1 i hi
      simpa only [if_pos hi] using this
    · have := hm.2
      rwa [Finset.sum_congr rfl fun i hi => if_pos hi] at this
  have h0 : normOn A (pvec f μ A - pvec f μ A) < r :=
    normOn_lt hr fun i _ => by simpa using hr
  have h1 : normOn A (q - pvec f μ A) < r := by
    rw [normOn_neg_sub]; exact hq.trans_le har
  have := hL _ hp q hqd h0 h1
  rw [normOn_congr (A := A) (ν := μ - eta A q) (ν' := eta A (pvec f μ A) - eta A q)
    fun i hi => by rw [Pi.sub_apply, Pi.sub_apply, hmu i hi]]
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (normOn_nonneg _ _))
  linarith [le_abs_self L]

include hf in
lemma eta_local (hid : Identifiability f C eta) :
    ∃ a, 0 < a ∧ ∀ j < numTests N C, ∀ q : Fin N → ℝ,
      normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q) < a →
      normOn (testAssortment N C j) (μ - eta (testAssortment N C j) q) ≤
        (1 / a + 1) * normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q) := by
  refine unif (fun j a => ∀ q : Fin N → ℝ,
      normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q) < a →
      normOn (testAssortment N C j) (μ - eta (testAssortment N C j) q) ≤
        (1 / a + 1) * normOn (testAssortment N C j) (pvec f μ (testAssortment N C j) - q)) ?_ _
    (eta_local_one hf μ hid)
  intro j a b hb hba h q hq
  refine (h q (hq.trans_le hba)).trans (mul_le_mul_of_nonneg_right ?_ (normOn_nonneg _ _))
  have := one_div_le_one_div_of_le hb hba
  linarith

lemma muHat_block (j : ℕ) (S : ℕ → Finset (Fin N)) (h : ℕ → Option (Fin N)) (t : ℕ) :
    normOn (testAssortment N C j) (μ - muHat C eta S h t) =
      normOn (testAssortment N C j)
        (μ - eta (testAssortment N C j) (freqEstimate S h (testAssortment N C j) t)) := by
  apply normOn_congr
  intro i hi
  have hb : blockOf C i = j := by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
    exact Nat.div_eq_of_lt_le h1 h2
  simp only [Pi.sub_apply, muHat, hb]

include hf in
/-- Tail bound for the estimate, any policy. -/
lemma est_tail (hid : Identifiability f C eta) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℕ) (π : Policy N T) (t n : ℕ), t < T → 1 ≤ n →
      ∀ j < numTests N C,
        prob f μ π (fun h =>
            ε < normOn (testAssortment N C j) (μ - muHat C eta (offeredSeq π h) (histSeq h) t) ∧
              n ≤ visitCount (offeredSeq π h) (testAssortment N C j) t)
          ≤ 2 * ((testAssortment N C j).card : ℝ) * Real.exp (-(c * n)) := by
  classical
  obtain ⟨a, ha, hloc⟩ := eta_local hf μ hid
  have hk : 0 < 1 / a + 1 := by positivity
  set e := min a (ε / (1 / a + 1)) with he
  have he0 : 0 < e := lt_min ha (by positivity)
  have hl : 0 < min (e / 2) 1 := lt_min (by linarith) one_pos
  refine ⟨(min (e / 2) 1) ^ 2, by positivity, fun T π t n ht hn j hj => ?_⟩
  set A := testAssortment N C j with hA
  have hsum : ∑ i ∈ A, prob f μ π (fun h =>
          e * (visitCount (offeredSeq π h) A t : ℝ)
              ≤ |∑ u ∈ Finset.range t, (purchased (histSeq h) u i - choiceProb f μ A i) *
                    (if offeredSeq π h u = A then (1 : ℝ) else 0)| ∧
            n ≤ visitCount (offeredSeq π h) A t) ≤
      2 * (A.card : ℝ) * Real.exp (-((min (e / 2) 1) ^ 2 * n)) := by
    refine (Finset.sum_le_sum fun i _ =>
      freq_dev hf μ π A i hl (min_le_right _ _) (min_le_left _ _) t n ht).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply le_of_eq; ring
  refine le_trans (prob_mono hf μ π ?_) ((prob_union hf μ π A _).trans hsum)
  rintro h ⟨h1, h2⟩
  by_contra hcon
  push Not at hcon
  have hV : (0:ℝ) < visitCount (offeredSeq π h) A t := by exact_mod_cast hn.trans h2
  have hlt : normOn A (pvec f μ A - freqEstimate (offeredSeq π h) (histSeq h) A t) < e := by
    refine normOn_lt he0 fun i hi => ?_
    have h3 : |∑ u ∈ Finset.range t, (purchased (histSeq h) u i - choiceProb f μ A i) *
        (if offeredSeq π h u = A then (1 : ℝ) else 0)| < e * visitCount (offeredSeq π h) A t := by
      by_contra h4
      exact absurd h2 (not_le.2 (hcon i hi (not_lt.1 h4)))
    have e3 : (visitCount (offeredSeq π h) A t : ℝ) =
        ∑ u ∈ Finset.range t, if offeredSeq π h u = A then (1:ℝ) else 0 := by
      unfold visitCount
      rw [Finset.card_filter]; push_cast; rfl
    have e4 : ∑ u ∈ Finset.range t, (purchased (histSeq h) u i - choiceProb f μ A i) *
        (if offeredSeq π h u = A then (1 : ℝ) else 0) =
        -((pvec f μ A - freqEstimate (offeredSeq π h) (histSeq h) A t) i *
          visitCount (offeredSeq π h) A t) := by
      simp only [Pi.sub_apply, freqEstimate, if_pos hi, sub_mul, Finset.sum_sub_distrib,
        div_mul_cancel₀ _ hV.ne', ← Finset.mul_sum, ← e3]
      ring
    rw [e4, abs_neg, abs_mul, abs_of_pos hV] at h3
    exact lt_of_mul_lt_mul_right h3 hV.le
  have h5 := hloc j hj _ (hlt.trans_le (min_le_left _ _))
  rw [← hA, ← muHat_block (C := C) (eta := eta) μ j (offeredSeq π h) (histSeq h) t] at h5
  have h6 : (1 / a + 1) * normOn A (pvec f μ A - freqEstimate (offeredSeq π h) (histSeq h) A t)
      ≤ (1 / a + 1) * (ε / (1 / a + 1)) := by
    gcongr
    exact hlt.le.trans (min_le_right _ _)
  rw [mul_div_cancel₀ _ hk.ne'] at h6
  exact absurd h1 (not_lt.2 (h5.trans h6))

end local_bound

/-! ### The algorithm -/

section alg
variable {N C : ℕ} {opt : (Fin N → ℝ) → Finset (Fin N)}
  {eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)}

lemma muHat_congr {S S' : ℕ → Finset (Fin N)} {h h' : ℕ → Option (Fin N)} {t : ℕ}
    (hS : ∀ u < t, S u = S' u) (hh : ∀ u < t, h u = h' u) :
    muHat C eta S h t = muHat C eta S' h' t := by
  have hv : ∀ A, visitCount S A t = visitCount S' A t := by
    intro A
    unfold visitCount
    congr 1
    exact Finset.filter_congr fun u hu => by rw [hS u (Finset.mem_range.1 hu)]
  have hf : ∀ A, freqEstimate S h A t = freqEstimate S' h' A t := by
    intro A
    funext i
    unfold freqEstimate
    rw [hv A, Finset.sum_congr rfl fun u hu => by
      rw [purchased, hS u (Finset.mem_range.1 hu), hh u (Finset.mem_range.1 hu), ← purchased]]
  funext i
  simp only [muHat, hf]

lemma sep_causal (n₀ : ℕ) (t : ℕ) : ∀ (h h' : ℕ → Option (Fin N)), (∀ u < t, h u = h' u) →
    separationAssortment C opt eta n₀ h t = separationAssortment C opt eta n₀ h' t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h h' hh
    rw [separationAssortment, separationAssortment]
    split_ifs
    · rfl
    · congr 1
      refine muHat_congr (fun u hu => ?_) hh
      simp only [dif_pos hu]
      exact ih u hu h h' fun v hv => hh v (hv.trans hu)

lemma offered_eq (κ₁ : ℝ) {T : ℕ} (h : History N T) (t : ℕ) (ht : t < T) :
    offeredSeq (algorithm1 C opt eta κ₁ T) h t =
      separationAssortment C opt eta ⌈κ₁ * Real.log T⌉₊ (histSeq h) t := by
  rw [offeredSeq, dif_pos ht]
  refine sep_causal _ t _ _ fun u hu => ?_
  simp only [dif_pos hu, histSeq, dif_pos (hu.trans ht)]
  rfl

lemma offered_exploit (κ₁ : ℝ) {T : ℕ} (h : History N T) (t : ℕ) (ht : t < T)
    (hle : numTests N C * ⌈κ₁ * Real.log T⌉₊ ≤ t) :
    offeredSeq (algorithm1 C opt eta κ₁ T) h t =
      opt (muHat C eta (offeredSeq (algorithm1 C opt eta κ₁ T) h) (histSeq h) t) := by
  rw [offered_eq κ₁ h t ht, separationAssortment, if_neg (not_lt.2 hle)]
  congr 1
  refine muHat_congr (fun u hu => ?_) fun _ _ => rfl
  simp only [dif_pos hu]
  exact (offered_eq κ₁ h u (hu.trans ht)).symm

lemma visits_ge (κ₁ : ℝ) {T : ℕ} (h : History N T) (t : ℕ) (ht : t < T)
    (hle : numTests N C * ⌈κ₁ * Real.log T⌉₊ ≤ t) (j : ℕ) (hj : j < numTests N C) :
    ⌈κ₁ * Real.log T⌉₊ ≤
      visitCount (offeredSeq (algorithm1 C opt eta κ₁ T) h) (testAssortment N C j) t := by
  classical
  set n₀ := ⌈κ₁ * Real.log T⌉₊ with hn
  unfold visitCount
  conv_lhs => rw [← Finset.card_range n₀]
  refine Finset.card_le_card_of_injOn (fun k => j * n₀ + k) ?_ fun a _ b _ hab => by
    simpa using hab
  intro k hk
  have hk' : k < n₀ := Finset.mem_range.1 hk
  have hlt : j * n₀ + k < numTests N C * n₀ := by
    calc j * n₀ + k < (j + 1) * n₀ := by rw [add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hj
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt.trans_le hle), ?_⟩)
  rw [offered_eq κ₁ h _ ((hlt.trans_le hle).trans ht), separationAssortment, if_pos hlt]
  congr 1
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hk' _

lemma mem_block (hC : 1 ≤ C) (i : Fin N) :
    blockOf C i < numTests N C ∧ i ∈ testAssortment N C (blockOf C i) := by
  refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.div_mul_le_self _ _,
    Nat.lt_div_mul_add hC |>.trans_eq (by rw [blockOf]; ring)⟩⟩
  have h1 : i.val + C ≤ N + C - 1 := by have := i.isLt; omega
  have h2 := Nat.div_le_div_right (c := C) h1
  rw [Nat.add_div_right _ hC] at h2
  exact h2

variable {f : ℝ → ℝ} {w : Fin N → ℝ}

lemma opt_stable (μ : Fin N → ℝ) (hopt : IsOptimalSelection f w C opt)
    (huniq : UniqueOptimum f w C μ (opt μ)) (hid : Identifiability f C eta) :
    ∃ d, 0 < d ∧ ∀ ν : Fin N → ℝ, (∀ i, |μ i - ν i| < d) → opt ν = opt μ := by
  classical
  obtain ⟨K, hK⟩ := hid.lipschitz
  have hcont : ∀ S ∈ assortments N C, Continuous fun ν => profit f w ν S := by
    intro S hS
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp (hK S hS).continuous)
  have hev : ∀ᶠ ν in nhds μ, ∀ S ∈ assortments N C, S ≠ opt μ →
      profit f w ν S < profit f w ν (opt μ) := by
    rw [Filter.eventually_all_finset]
    intro S hS
    by_cases hne : S = opt μ
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · have hlt : profit f w μ S < profit f w μ (opt μ) :=
        lt_of_le_of_ne (hopt.le_opt μ S hS) fun h => hne (huniq S hS h)
      exact ((hcont S hS).continuousAt.eventually_lt (hcont _ (hopt.mem μ)).continuousAt hlt).mono
        fun _ h _ => h
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨d, hd, fun ν hν => ?_⟩
  by_contra hne
  have h1 : dist ν μ < d := (dist_pi_lt_iff hd).2 fun i => by
    rw [Real.dist_eq, abs_sub_comm]; exact hν i
  exact absurd (hopt.le_opt ν _ (hopt.mem μ)) (not_le.2 (hball h1 _ (hopt.mem ν) hne))

lemma step3 (hC : 1 ≤ C) (hCN : C ≤ N) (hf : IsNoiseDensity f) (μ : Fin N → ℝ)
    (hopt : IsOptimalSelection f w C opt)
    (huniq : UniqueOptimum f w C μ (opt μ)) (hid : Identifiability f C eta) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ₁ : ℝ, 0 < κ₁ → ∀ T t : ℕ,
      numTests N C * ⌈κ₁ * Real.log T⌉₊ ≤ t → t < T →
        prob f μ (algorithm1 C opt eta κ₁ T)
            (fun h => offeredSeq (algorithm1 C opt eta κ₁ T) h t ≠ opt μ)
          ≤ ∑ j ∈ Finset.range (numTests N C),
              2 * ((testAssortment N C j).card : ℝ) * (T : ℝ) ^ (-(κ₁ * c)) := by
  obtain ⟨d, hd, hstab⟩ := opt_stable μ hopt huniq hid
  obtain ⟨c, hc, htail⟩ := est_tail hf μ hid (d / 2) (by linarith)
  refine ⟨c, hc, fun κ₁ hκ T t hle ht => ?_⟩
  have hT : (0:ℝ) < T := by exact_mod_cast (Nat.zero_le t).trans_lt ht
  have hrp : ∀ j ∈ Finset.range (numTests N C),
      0 ≤ 2 * ((testAssortment N C j).card : ℝ) * (T : ℝ) ^ (-(κ₁ * c)) :=
    fun j _ => by positivity
  rcases Nat.eq_zero_or_pos ⌈κ₁ * Real.log T⌉₊ with h0 | hpos
  · refine (prob_le_one hf μ _ _).trans ?_
    have hlog : Real.log T = 0 := by
      have h1 : κ₁ * Real.log T ≤ 0 := Nat.ceil_eq_zero.1 h0
      have h2 := Real.log_natCast_nonneg T
      nlinarith
    have hone : (T:ℝ) ^ (-(κ₁ * c)) = 1 := by
      rw [Real.rpow_def_of_pos hT, hlog, zero_mul, Real.exp_zero]
    obtain ⟨hb, hm⟩ := mem_block (N := N) hC ⟨0, by omega⟩
    refine le_trans ?_ (Finset.single_le_sum hrp (Finset.mem_range.2 hb))
    have hcard : (1:ℝ) ≤ (testAssortment N C (blockOf C (⟨0, by omega⟩ : Fin N))).card := by
      exact_mod_cast Finset.card_pos.2 ⟨_, hm⟩
    rw [hone]; linarith
  · have hexp : Real.exp (-(c * (⌈κ₁ * Real.log T⌉₊ : ℕ))) ≤ (T : ℝ) ^ (-(κ₁ * c)) := by
      rw [Real.rpow_def_of_pos hT]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil (κ₁ * Real.log T)) hc.le
      linarith
    refine le_trans (prob_mono hf μ _ ?_) ((prob_union hf μ _ (Finset.range (numTests N C)) _).trans
      (Finset.sum_le_sum fun j hj => (htail T (algorithm1 C opt eta κ₁ T) t _ ht hpos j
        (Finset.mem_range.1 hj)).trans (mul_le_mul_of_nonneg_left hexp (by positivity))))
    intro h hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [offered_exploit κ₁ h t ht hle]
    apply hstab
    intro i
    obtain ⟨hb, hm⟩ := mem_block (N := N) hC i
    have hv := visits_ge (opt := opt) (eta := eta) κ₁ h t ht hle _ hb
    have h1 : normOn (testAssortment N C (blockOf C i))
        (μ - muHat C eta (offeredSeq (algorithm1 C opt eta κ₁ T) h) (histSeq h) t) ≤ d / 2 := by
      by_contra h2
      exact absurd hv (not_le.2 (hcon _ (Finset.mem_range.2 hb) (not_le.1 h2)))
    have h3 := (abs_le_normOn _ hm).trans h1
    rw [Pi.sub_apply] at h3
    linarith

end alg

end DynamicAssortment.Separation

open DynamicAssortment.Separation

theorem solution {N C : ℕ} (hC : 1 ≤ C) (hCN : C ≤ N)
    (f : ℝ → ℝ) (hf : IsNoiseDensity f) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (μ : Fin N → ℝ) (opt : (Fin N → ℝ) → Finset (Fin N))
    (hopt : IsOptimalSelection f w C opt) (huniq : UniqueOptimum f w C μ (opt μ))
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) (hid : Identifiability f C eta) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ₁ : ℝ, 0 < κ₁ → ∀ T t : ℕ,
      numTests N C * ⌈κ₁ * Real.log T⌉₊ ≤ t → t < T →
        prob f μ (algorithm1 C opt eta κ₁ T)
            (fun h => offeredSeq (algorithm1 C opt eta κ₁ T) h t ≠ opt μ)
          ≤ ∑ j ∈ Finset.range (numTests N C),
              2 * ((testAssortment N C j).card : ℝ) * (T : ℝ) ^ (-(κ₁ * c)) := by
  exact step3 hC hCN hf μ hopt huniq hid
