import Mathlib
import Definitions.Def_PersonalizedRM_RevenueGap_Model

open MeasureTheory ProbabilityTheory PersonalizedRM.RevenueGap

namespace PRMAux

/-- the outcome is no-purchase or belongs to the assortment -/
def InS {J : ℕ} (S : Finset (Fin J)) (y : Option (Fin J)) : Prop := ∀ j, y = some j → j ∈ S

lemma utility_add_smul {J d : ℕ} (θ v : Param J d) (t : ℝ) (z : Fin d → ℝ) (p : Fin J → ℝ)
    (j : Fin J) : utility (θ + t • v) z p j = utility θ z p j + t * utility v z p j := by
  simp only [utility, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma utility_sub {J d : ℕ} (θ v : Param J d) (z : Fin d → ℝ) (p : Fin J → ℝ)
    (j : Fin J) : utility (θ - v) z p j = utility θ z p j - utility v z p j := by
  simp only [utility, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma featPrice_abs {d : ℕ} {z : Fin d → ℝ} {x : ℝ} (hz : ∀ k, |z k| ≤ 1) (hx : |x| ≤ 1)
    (k : Fin (d + 1)) : |featPrice z x k| ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa [featPrice] using hx
  · simpa [featPrice] using hz i

lemma abs_utility_le_row {J d : ℕ} (θ : Param J d) {z : Fin d → ℝ} {p : Fin J → ℝ}
    (hz : ∀ k, |z k| ≤ 1) (hp : ∀ j, |p j| ≤ 1) (j : Fin J) :
    |utility θ z p j| ≤ ∑ k, |θ (j, k)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (featPrice_abs hz (hp j) k)

lemma abs_utility_le {J d : ℕ} (θ : Param J d) {z : Fin d → ℝ} {p : Fin J → ℝ}
    (hz : ∀ k, |z k| ≤ 1) (hp : ∀ j, |p j| ≤ 1) (j : Fin J) :
    |utility θ z p j| ≤ l1norm θ := by
  refine (abs_utility_le_row θ hz hp j).trans ?_
  rw [l1norm, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun j => ∑ k, |θ (j, k)|)
    (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

lemma log_choiceProb {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (y : Option (Fin J)) (hy : InS S y) :
    Real.log (choiceProb θ z S p y) =
      y.elim 0 (utility θ z p) - Real.log (1 + ∑ l ∈ S, Real.exp (utility θ z p l)) := by
  have hpos : 0 < 1 + ∑ l ∈ S, Real.exp (utility θ z p l) := by positivity
  cases y with
  | none => simp [choiceProb]
  | some j =>
    have hj := hy j rfl
    simp only [choiceProb, hj, if_true, Option.elim]
    rw [Real.log_div (Real.exp_pos _).ne' hpos.ne', Real.log_exp]

/-- first derivative along a line, per sample -/
lemma hasDerivAt_log {J d : ℕ} (θ v : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (y : Option (Fin J)) (hy : InS S y) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (choiceProb (θ + t • v) z S p y))
      (y.elim 0 (utility v z p) -
        ∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * utility v z p j) t := by
  have h0 : ∀ t : ℝ, Real.log (choiceProb (θ + t • v) z S p y) =
      (y.elim 0 (utility θ z p) + t * y.elim 0 (utility v z p)) -
        Real.log (1 + ∑ l ∈ S, Real.exp (utility θ z p l + t * utility v z p l)) := by
    intro t
    rw [log_choiceProb _ _ _ _ _ hy]
    simp only [utility_add_smul]
    cases y <;> simp [utility_add_smul]
  have hpos : 0 < 1 + ∑ l ∈ S, Real.exp (utility θ z p l + t * utility v z p l) := by positivity
  have h1 : ∀ l ∈ S, HasDerivAt (fun t : ℝ => Real.exp (utility θ z p l + t * utility v z p l))
      (Real.exp (utility θ z p l + t * utility v z p l) * utility v z p l) t := by
    intro l _
    have := (((hasDerivAt_id t).mul_const (utility v z p l)).const_add (utility θ z p l)).exp
    simpa using this
  have h2 := ((HasDerivAt.fun_sum h1).const_add 1).log hpos.ne'
  have h3 := (((hasDerivAt_id t).mul_const (y.elim 0 (utility v z p))).const_add
    (y.elim 0 (utility θ z p))).sub h2
  rw [show (fun t : ℝ => Real.log (choiceProb (θ + t • v) z S p y)) = _ from funext h0]
  refine HasDerivAt.congr_deriv h3 ?_
  rw [Finset.sum_div, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [choiceProb, hj, if_true, utility_add_smul]
  ring

/-- second derivative along a line, per sample -/
lemma hasDerivAt_mean {J d : ℕ} (θ v : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * utility v z p j)
      (∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * utility v z p j ^ 2 -
        (∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * utility v z p j) ^ 2) t := by
  have h1 : ∀ l ∈ S, HasDerivAt (fun t : ℝ => Real.exp (utility θ z p l + t * utility v z p l))
      (Real.exp (utility θ z p l + t * utility v z p l) * utility v z p l) t := by
    intro l _
    have := (((hasDerivAt_id t).mul_const (utility v z p l)).const_add (utility θ z p l)).exp
    simpa using this
  have hpos : 0 < 1 + ∑ l ∈ S, Real.exp (utility θ z p l + t * utility v z p l) := by positivity
  have hD := (HasDerivAt.fun_sum h1).const_add 1
  have hN := HasDerivAt.fun_sum (fun l hl => (h1 l hl).mul_const (utility v z p l))
  have h := hN.div hD hpos.ne'
  have e1 : ∀ (t : ℝ) (g : Fin J → ℝ),
      ∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * g j =
      (∑ j ∈ S, Real.exp (utility θ z p j + t * utility v z p j) * g j) /
        (1 + ∑ l ∈ S, Real.exp (utility θ z p l + t * utility v z p l)) := by
    intro t g
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [choiceProb, hj, if_true, utility_add_smul]
    ring
  rw [show (fun t : ℝ => ∑ j ∈ S, choiceProb (θ + t • v) z S p (some j) * utility v z p j) = _
    from funext fun t => e1 t _]
  refine HasDerivAt.congr_deriv h ?_
  rw [e1 t (fun j => utility v z p j ^ 2), e1 t (utility v z p)]
  have e2 : ∑ i ∈ S, Real.exp (utility θ z p i + t * utility v z p i) * utility v z p i
      * utility v z p i = ∑ i ∈ S, Real.exp (utility θ z p i + t * utility v z p i)
      * utility v z p i ^ 2 := Finset.sum_congr rfl fun j _ => by ring
  rw [e2]
  field_simp

lemma differentiable_utility {J d : ℕ} (z : Fin d → ℝ) (p : Fin J → ℝ) (j : Fin J) :
    Differentiable ℝ (fun θ : Param J d => utility θ z p j) := by
  unfold utility
  fun_prop

lemma differentiable_nll {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Fin d → ℝ)
    (p : Fin n → Fin J → ℝ) (y : Fin n → Option (Fin J)) (hy : ∀ i, InS (S i) (y i)) :
    Differentiable ℝ (negLogLik (d := d) S z p y) := by
  unfold negLogLik
  refine Differentiable.const_mul ?_ _
  refine Differentiable.fun_sum fun i _ => ?_
  simp only [log_choiceProb _ _ _ _ _ (hy i)]
  have hu := fun j => differentiable_utility (d := d) (z i) (p i) j
  refine Differentiable.sub ?_ (Differentiable.log ?_ ?_)
  · cases y i with
    | none => simp
    | some j => exact hu j
  · exact (Differentiable.fun_sum fun l _ => (hu l).exp).const_add 1
  · intro θ
    positivity

lemma hasDerivAt_nll {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Fin d → ℝ)
    (p : Fin n → Fin J → ℝ) (y : Fin n → Option (Fin J)) (hy : ∀ i, InS (S i) (y i))
    (θ v : Param J d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => negLogLik S z p y (θ + t • v))
      (-(1 / (n : ℝ)) * ∑ i, ((y i).elim 0 (utility v (z i) (p i)) -
        ∑ j ∈ S i, choiceProb (θ + t • v) (z i) (S i) (p i) (some j) * utility v (z i) (p i) j))
      t := by
  unfold negLogLik
  exact (HasDerivAt.fun_sum fun i _ => hasDerivAt_log θ v (z i) (S i) (p i) (y i) (hy i) t).const_mul _

lemma fderiv_nll {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Fin d → ℝ)
    (p : Fin n → Fin J → ℝ) (y : Fin n → Option (Fin J)) (hy : ∀ i, InS (S i) (y i))
    (θ v : Param J d) :
    fderiv ℝ (negLogLik S z p y) θ v =
      -(1 / (n : ℝ)) * ∑ i, ((y i).elim 0 (utility v (z i) (p i)) -
        ∑ j ∈ S i, choiceProb θ (z i) (S i) (p i) (some j) * utility v (z i) (p i) j) := by
  have h1 := hasDerivAt_nll S z p y hy θ v 0
  have h2 := ((differentiable_nll S z p y hy θ).hasFDerivAt.hasLineDerivAt v)
  have h3 := h2.unique (by simpa [HasLineDerivAt] using h1)
  simpa using h3

lemma mnlDraw_inS {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J)) (u : ℝ) :
    InS S (mnlDraw q S u) := by
  intro j hj
  unfold mnlDraw at hj
  simp only at hj
  split_ifs at hj with h
  · have := Finset.min'_mem _ h
    rw [Option.some.inj hj] at this
    exact (Finset.mem_filter.1 this).1

end PRMAux

namespace PRMAux

lemma choiceProb_nonneg {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (j : Fin J) : 0 ≤ choiceProb θ z S p (some j) := by
  simp only [choiceProb]
  split_ifs <;> positivity

lemma choiceProb_sum_le {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) : ∑ j ∈ S, choiceProb θ z S p (some j) ≤ 1 := by
  have h : ∑ j ∈ S, choiceProb θ z S p (some j) =
      (∑ j ∈ S, Real.exp (utility θ z p j)) / (1 + ∑ l ∈ S, Real.exp (utility θ z p l)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj => by simp [choiceProb, hj]
  rw [h, div_le_one (by positivity)]
  linarith

/-- cumulative probability strictly before `j` -/
noncomputable def cumlt {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J)) (j : Fin J) : ℝ :=
  ∑ l ∈ S.filter (· < j), q (some l)

lemma cumle_eq {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J)) (j : Fin J) (hj : j ∈ S) :
    ∑ l ∈ S.filter (· ≤ j), q (some l) = cumlt q S j + q (some j) := by
  have : S.filter (· ≤ j) = insert j (S.filter (· < j)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_insert, le_iff_lt_or_eq]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h2
    · rintro (h | h)
      · subst h; exact ⟨hj, Or.inr rfl⟩
      · exact ⟨h.1, Or.inl h.2⟩
  rw [this, Finset.sum_insert (by simp), cumlt, add_comm]

lemma mnlDraw_eq_iff {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J)) (u : ℝ)
    (hq : ∀ l, 0 ≤ q (some l)) (hu : 0 ≤ u) (j : Fin J) :
    mnlDraw q S u = some j ↔ j ∈ S ∧ cumlt q S j ≤ u ∧ u < cumlt q S j + q (some j) := by
  unfold mnlDraw
  simp only
  constructor
  · intro h
    split_ifs at h with hT
    have hmem := Finset.min'_mem _ hT
    have hmin : ∀ k ∈ S.filter (fun j => u < ∑ l ∈ S.filter (· ≤ j), q (some l)),
        (S.filter (fun j => u < ∑ l ∈ S.filter (· ≤ j), q (some l))).min' hT ≤ k :=
      fun k hk => Finset.min'_le _ k hk
    rw [Option.some.inj h] at hmem hmin
    obtain ⟨hjS, hlt⟩ := Finset.mem_filter.1 hmem
    refine ⟨hjS, ?_, by rwa [cumle_eq q S j hjS] at hlt⟩
    by_contra hcon
    push Not at hcon
    have hne : (S.filter (· < j)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [cumlt, he, Finset.sum_empty] at hcon
      linarith
    set k := (S.filter (· < j)).max' hne with hk
    have hkm := Finset.max'_mem _ hne
    rw [← hk] at hkm
    obtain ⟨hkS, hkj⟩ := Finset.mem_filter.1 hkm
    have heq : S.filter (· ≤ k) = S.filter (· < j) := by
      ext l
      simp only [Finset.mem_filter]
      refine ⟨fun h => ⟨h.1, h.2.trans_lt hkj⟩, fun h => ⟨h.1, ?_⟩⟩
      exact Finset.le_max' _ l (Finset.mem_filter.2 h)
    have : j ≤ k := hmin k (Finset.mem_filter.2 ⟨hkS, by rw [heq]; exact hcon⟩)
    exact absurd hkj (not_lt.2 this)
  · rintro ⟨hjS, h1, h2⟩
    have hmem : j ∈ S.filter (fun j => u < ∑ l ∈ S.filter (· ≤ j), q (some l)) :=
      Finset.mem_filter.2 ⟨hjS, by rwa [cumle_eq q S j hjS]⟩
    rw [dif_pos ⟨j, hmem⟩]
    congr 1
    refine le_antisymm (Finset.min'_le _ j hmem) ?_
    refine Finset.le_min' _ _ _ fun k hk => ?_
    by_contra hkj
    push Not at hkj
    obtain ⟨hkS, hk2⟩ := Finset.mem_filter.1 hk
    have : ∑ l ∈ S.filter (· ≤ k), q (some l) ≤ cumlt q S j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hq i
      intro l hl
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hl
      exact Finset.mem_filter.2 ⟨a, b.trans_lt hkj⟩
    linarith

lemma cumlt_nonneg {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J))
    (hq : ∀ l, 0 ≤ q (some l)) (j : Fin J) : 0 ≤ cumlt q S j :=
  Finset.sum_nonneg fun l _ => hq l

lemma cumle_le {J : ℕ} (q : Option (Fin J) → ℝ) (S : Finset (Fin J))
    (hq : ∀ l, 0 ≤ q (some l)) (h1 : ∑ l ∈ S, q (some l) ≤ 1) (j : Fin J) (hj : j ∈ S) :
    cumlt q S j + q (some j) ≤ 1 := by
  rw [← cumle_eq q S j hj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hq i).trans h1

open Classical in
/-- one summand of the score in coordinate `(j,k)` -/
noncomputable def score {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) (z : Fin d → ℝ) (p : Fin J → ℝ) (w : ℝ) : ℝ :=
  if j ∈ S then featPrice z (p j) k *
    ((if cumlt (choiceProb θ z S p) S j ≤ w ∧
        w < cumlt (choiceProb θ z S p) S j + choiceProb θ z S p (some j) then 1 else 0)
      - choiceProb θ z S p (some j)) else 0

lemma utility_single {J d : ℕ} (j : Fin J) (k : Fin (d + 1)) (z : Fin d → ℝ) (p : Fin J → ℝ)
    (l : Fin J) : utility (EuclideanSpace.single (j, k) (1 : ℝ)) z p l =
      if l = j then featPrice z (p j) k else 0 := by
  unfold utility
  by_cases h : l = j
  · subst h
    simp [PiLp.single_apply]
  · simp [h]

lemma score_eq {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) (z : Fin d → ℝ) (p : Fin J → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    (mnlDraw (choiceProb θ z S p) S w).elim 0
        (utility (EuclideanSpace.single (j, k) (1 : ℝ)) z p) -
      ∑ l ∈ S, choiceProb θ z S p (some l) *
        utility (EuclideanSpace.single (j, k) (1 : ℝ)) z p l = score θ S j k z p w := by
  classical
  have hiff := mnlDraw_eq_iff (choiceProb θ z S p) S w (choiceProb_nonneg θ z S p) hw j
  have e1 : (mnlDraw (choiceProb θ z S p) S w).elim 0
        (utility (EuclideanSpace.single (j, k) (1 : ℝ)) z p) =
      if mnlDraw (choiceProb θ z S p) S w = some j then featPrice z (p j) k else 0 := by
    cases mnlDraw (choiceProb θ z S p) S w with
    | none => simp
    | some l => simp [utility_single]
  rw [e1]
  simp only [utility_single, mul_ite, mul_zero, Finset.sum_ite_eq', hiff, score]
  by_cases hj : j ∈ S
  · simp only [hj, true_and, if_true]
    split_ifs <;> ring
  · simp [hj]

lemma measurable_featPrice {d : ℕ} (k : Fin (d + 1)) {α : Type*} [MeasurableSpace α]
    {f : α → Fin d → ℝ} {g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => featPrice (f a) (g a) k) := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simpa [featPrice] using hg
  · simpa [featPrice] using (measurable_pi_iff.1 hf i)

lemma measurable_choiceProb {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    {α : Type*} [MeasurableSpace α]
    {f : α → Fin d → ℝ} {g : α → Fin J → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => choiceProb θ (f a) S (g a) (some j)) := by
  have hu : ∀ l, Measurable (fun a => Real.exp (utility θ (f a) (g a) l)) := by
    intro l
    refine Real.measurable_exp.comp ?_
    unfold utility
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_featPrice k hf ((measurable_pi_apply l).comp hg)).const_mul _
  simp only [choiceProb]
  split_ifs
  · exact (hu j).div (measurable_const.add (Finset.measurable_sum _ fun l _ => hu l))
  · exact measurable_const

lemma measurable_score {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) {α : Type*} [MeasurableSpace α]
    {f : α → Fin d → ℝ} {g : α → Fin J → ℝ} {h : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : Measurable (fun a => score θ S j k (f a) (g a) (h a)) := by
  classical
  unfold score
  split_ifs
  · have hq := measurable_choiceProb θ S j hf hg
    have hc : Measurable (fun a => cumlt (choiceProb θ (f a) S (g a)) S j) := by
      unfold cumlt
      exact Finset.measurable_sum _ fun l _ => measurable_choiceProb θ S l hf hg
    refine (measurable_featPrice k hf ((measurable_pi_apply j).comp hg)).mul (Measurable.sub ?_ hq)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le hc hh).inter (measurableSet_lt hh (hc.add hq))
  · exact measurable_const

lemma abs_score_le {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) (z : Fin d → ℝ) (p : Fin J → ℝ) (w : ℝ) (hz : ∀ k, |z k| ≤ 1)
    (hp : ∀ j, |p j| ≤ 1) : |score θ S j k z p w| ≤ 1 := by
  unfold score
  split_ifs with hj h
  · have h0 := choiceProb_nonneg θ z S p j
    have h1 : choiceProb θ z S p (some j) ≤ 1 :=
      (Finset.single_le_sum (fun l _ => choiceProb_nonneg θ z S p l) hj).trans
        (choiceProb_sum_le θ z S p)
    rw [abs_mul]
    refine mul_le_one₀ (featPrice_abs hz (hp j) k) (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  · have h0 := choiceProb_nonneg θ z S p j
    have h1 : choiceProb θ z S p (some j) ≤ 1 :=
      (Finset.single_le_sum (fun l _ => choiceProb_nonneg θ z S p l) hj).trans
        (choiceProb_sum_le θ z S p)
    rw [abs_mul]
    refine mul_le_one₀ (featPrice_abs hz (hp j) k) (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  · simp

lemma integral_score {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {J d : ℕ} (θ : Param J d) (S : Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) (z : Fin d → ℝ) (p : Fin J → ℝ) (u : Ω → ℝ) (hu : Measurable u)
    (hU : P.map u = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∫ ω, score θ S j k z p (u ω) ∂P = 0 := by
  classical
  unfold score
  split_ifs with hj
  · rw [integral_const_mul]
    set a := cumlt (choiceProb θ z S p) S j
    set q := choiceProb θ z S p (some j)
    have ha : 0 ≤ a := cumlt_nonneg _ S (choiceProb_nonneg θ z S p) j
    have hq : 0 ≤ q := choiceProb_nonneg θ z S p j
    have hb : a + q ≤ 1 := cumle_le _ S (choiceProb_nonneg θ z S p) (choiceProb_sum_le θ z S p) j hj
    have hms : MeasurableSet (u ⁻¹' Set.Ico a (a + q)) := hu measurableSet_Ico
    have e : (fun ω => if a ≤ u ω ∧ u ω < a + q then (1 : ℝ) else 0) =
        (u ⁻¹' Set.Ico a (a + q)).indicator 1 := by
      ext ω
      simp [Set.indicator_apply, Set.mem_Ico]
    have hint : Integrable (fun ω => if a ≤ u ω ∧ u ω < a + q then (1 : ℝ) else 0) P := by
      rw [e]
      exact (integrable_const (1 : ℝ)).indicator hms
    rw [integral_sub hint (integrable_const _), e, integral_indicator_one hms]
    have : P.real (u ⁻¹' Set.Ico a (a + q)) = q := by
      rw [measureReal_def, ← Measure.map_apply hu measurableSet_Ico, hU,
        Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.2 (show Set.Ico a (a + q) ⊆ Set.Icc 0 1 from
          fun x hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩), Real.volume_Ico]
      rw [ENNReal.toReal_ofReal] <;> linarith
    rw [this]
    simp
  · simp

/-- conditioning on an independent variable -/
lemma cond_bound {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → α} {X : Ω → β} (hU : Measurable U)
    (hX : Measurable X) (hind : IndepFun U X P) {A : Set (α × β)} (hA : MeasurableSet A)
    {c : ENNReal} (h : ∀ x, P {ω | (U ω, x) ∈ A} ≤ c) : P {ω | (U ω, X ω) ∈ A} ≤ c := by
  have h1 : P {ω | (U ω, X ω) ∈ A} = P.map (fun ω => (U ω, X ω)) A :=
    (Measure.map_apply (hU.prodMk hX) hA).symm
  have : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hX.aemeasurable).1 hind,
    Measure.prod_apply_symm hA]
  calc ∫⁻ y, (P.map U) ((fun x => (x, y)) ⁻¹' A) ∂(P.map X) ≤ ∫⁻ _, c ∂(P.map X) := by
        refine lintegral_mono fun y => ?_
        rw [Measure.map_apply hU (measurable_prodMk_right hA)]
        exact h y
    _ = c := by simp

/-- Hoeffding, two-sided, for the score at fixed covariates -/
lemma score_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n J d : ℕ} (θ : Param J d) (S : Fin n → Finset (Fin J)) (j : Fin J)
    (k : Fin (d + 1)) (z : Fin n → Fin d → ℝ) (p : Fin n → Fin J → ℝ) (u : Fin n → Ω → ℝ)
    (hu : ∀ i, Measurable (u i)) (hU : ∀ i, P.map (u i) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hind : iIndepFun u P) (hz : ∀ i k, |z i k| ≤ 1) (hp : ∀ i j, |p i j| ≤ 1) (ε : ℝ)
    (hε : 0 ≤ ε) :
    P {ω | ε ≤ |∑ i, score θ (S i) j k (z i) (p i) (u i ω)|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * n))) := by
  have hmeas : ∀ i, Measurable (fun w => score θ (S i) j k (z i) (p i) w) := fun i =>
    measurable_score θ (S i) j k measurable_const measurable_const measurable_id
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => score θ (S i) j k (z i) (p i) (u i ω)) 1 P := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (X := fun ω => score θ (S i) j k (z i) (p i) (u i ω)) (a := -1) (b := 1)
      ((hmeas i).comp (hu i)).aemeasurable
      (Filter.Eventually.of_forall fun ω =>
        abs_le.1 (abs_score_le θ (S i) j k (z i) (p i) _ (hz i) (hp i)))
      (integral_score P θ (S i) j k (z i) (p i) (u i) (hu i) (hU i))
    convert this using 1
    rw [show (1 : ℝ) - -1 = 2 by norm_num]
    ext; simp
  have hind1 : iIndepFun (fun i ω => score θ (S i) j k (z i) (p i) (u i ω)) P :=
    hind.comp _ hmeas
  have hind2 : iIndepFun (fun i ω => -score θ (S i) j k (z i) (p i) (u i ω)) P :=
    hind1.comp (fun _ x => -x) fun _ => measurable_neg
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind1 (s := Finset.univ)
    (fun i _ => hsub i) hε
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2 (s := Finset.univ)
    (fun i _ => (hsub i).neg) hε
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast, Finset.sum_neg_distrib] at h1 h2
  have hsubset : {ω | ε ≤ |∑ i, score θ (S i) j k (z i) (p i) (u i ω)|} ⊆
      {ω | ε ≤ ∑ i, score θ (S i) j k (z i) (p i) (u i ω)} ∪
      {ω | ε ≤ -∑ i, score θ (S i) j k (z i) (p i) (u i ω)} := by
    intro ω hω
    change ε ≤ |_| at hω
    exact le_abs.1 hω
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  refine add_le_add ?_ ?_
  · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _)]
    exact h1
  · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _)]
    exact h2

end PRMAux

namespace PRMAux

theorem lemma1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
    (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
    (θstar : Param J d) (pmin ψ : ℝ) (hn : 0 < n)
    (hA1 : Assumption1 P S z price u y θstar pmin ψ) :
    P {ω | ¬ ∀ j k, |fderiv ℝ (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))
        θstar (EuclideanSpace.single (j, k) 1)| ≤
          Real.sqrt (2 * Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
      ≤ ENNReal.ofReal (1 / n) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have : {ω | ¬ ∀ (j : Fin 0) (k : Fin (d + 1)),
        |fderiv ℝ (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))
        θstar (EuclideanSpace.single (j, k) 1)| ≤
          Real.sqrt (2 * Real.log (2 * (n : ℝ) * (0 : ℕ) * ((d : ℝ) + 1)) / n)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact fun j => j.elim0
    rw [this]
    simp
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set M : ℝ := 2 * (n : ℝ) * J * ((d : ℝ) + 1) with hM
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ n * J := one_le_mul_of_one_le_of_one_le hn1 hJ'
    have h2 : (1 : ℝ) ≤ n * J * (d + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have : M = 2 * (n * J * (d + 1)) := by rw [hM]; ring
    linarith
  set t := Real.sqrt (2 * Real.log M / n) with ht
  have hlog : 0 ≤ Real.log M := Real.log_nonneg hM1
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * Real.log M / n := Real.sq_sqrt (by positivity)
  let U : Ω → Fin n → ℝ := fun ω i => u i ω
  let X : Ω → (Fin n → Fin d → ℝ) × (Fin n → Fin J → ℝ) :=
    fun ω => (fun i => z i ω, fun i => price i ω)
  have hUm : Measurable U := measurable_pi_lambda _ hA1.measurable_u
  have hXm : Measurable X :=
    (measurable_pi_lambda _ hA1.measurable_z).prodMk (measurable_pi_lambda _ hA1.measurable_price)
  let G : Set ((Fin n → Fin d → ℝ) × (Fin n → Fin J → ℝ)) :=
    {x | (∀ i k, |x.1 i k| ≤ 1) ∧ ∀ i j, |x.2 i j| ≤ 1}
  have hG : MeasurableSet G := by
    have : G = (⋂ i, ⋂ k, {x | |x.1 i k| ≤ 1}) ∩ (⋂ i, ⋂ j, {x | |x.2 i j| ≤ 1}) := by
      ext x; simp [G]
    rw [this]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
      exact measurableSet_le (by fun_prop) measurable_const
    · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
      exact measurableSet_le (by fun_prop) measurable_const
  have hXG : ∀ ω, X ω ∈ G := by
    refine fun ω => ⟨fun i k => hA1.z_bdd i ω k, fun i j => ?_⟩
    have h := hA1.price_mem i ω j (Set.mem_univ j)
    have h0 := hA1.pmin_pos
    rw [abs_le]
    exact ⟨by linarith [h.1], h.2⟩
  let A : Fin J → Fin (d + 1) → Set ((Fin n → ℝ) × ((Fin n → Fin d → ℝ) × (Fin n → Fin J → ℝ))) :=
    fun j k => {a | a.2 ∈ G ∧ n * t ≤ |∑ i, score θstar (S i) j k (a.2.1 i) (a.2.2 i) (a.1 i)|}
  have hA : ∀ j k, MeasurableSet (A j k) := by
    intro j k
    refine MeasurableSet.inter (measurable_snd hG) ?_
    have hm : Measurable (fun a : (Fin n → ℝ) × ((Fin n → Fin d → ℝ) × (Fin n → Fin J → ℝ)) =>
        ∑ i, score θstar (S i) j k (a.2.1 i) (a.2.2 i) (a.1 i)) :=
      Finset.measurable_sum _ fun i _ =>
        measurable_score θstar (S i) j k (by fun_prop) (by fun_prop) (by fun_prop)
    exact measurableSet_le measurable_const hm.abs
  have hbd : ∀ j k, P {ω | (U ω, X ω) ∈ A j k} ≤ ENNReal.ofReal (1 / (n * J * (d + 1))) := by
    intro j k
    refine cond_bound P hUm hXm hA1.u_indep_x (hA j k) fun x => ?_
    by_cases hx : x ∈ G
    · have h := score_tail P θstar S j k x.1 x.2 u hA1.measurable_u hA1.u_uniform hA1.u_iIndep
        hx.1 hx.2 (n * t) (by positivity)
      refine (measure_mono fun ω hω => hω.2).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
      have : -(n * t) ^ 2 / (2 * n) = -Real.log M := by
        rw [mul_pow, ht2]
        field_simp
      rw [this, Real.exp_neg, Real.exp_log (by linarith), hM]
      apply le_of_eq
      field_simp
    · have : {ω | (U ω, x) ∈ A j k} = ∅ := by
        ext ω; simp [A, hx]
      rw [this]; simp
  have hae : ∀ᵐ ω ∂P, ∀ i, 0 ≤ u i ω := by
    rw [ae_all_iff]
    intro i
    have h : ∀ᵐ w ∂(P.map (u i)), w ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hA1.u_uniform i]
      exact ae_restrict_mem measurableSet_Icc
    exact (ae_of_ae_map (hA1.measurable_u i).aemeasurable h).mono fun ω hω => hω.1
  have hcover : {ω | ¬ ∀ j k,
      |fderiv ℝ (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))
        θstar (EuclideanSpace.single (j, k) 1)| ≤ t} ≤ᵐ[P]
      (⋃ jk : Fin J × Fin (d + 1), {ω | (U ω, X ω) ∈ A jk.1 jk.2} : Set Ω) := by
    filter_upwards [hae] with ω hω hbad
    change ¬ ∀ j k, _ at hbad
    push Not at hbad
    obtain ⟨j, k, hjk⟩ := hbad
    refine Set.mem_iUnion.2 ⟨(j, k), hXG ω, ?_⟩
    have hy : ∀ i, InS (S i) (y i ω) := fun i => by
      rw [hA1.y_eq i ω]; exact mnlDraw_inS _ _ _
    rw [fderiv_nll _ _ _ _ hy] at hjk
    have e : ∑ i, ((y i ω).elim 0
        (utility (EuclideanSpace.single (j, k) (1 : ℝ)) (z i ω) (price i ω)) -
        ∑ l ∈ S i, choiceProb θstar (z i ω) (S i) (price i ω) (some l) *
          utility (EuclideanSpace.single (j, k) (1 : ℝ)) (z i ω) (price i ω) l) =
        ∑ i, score θstar (S i) j k (z i ω) (price i ω) (u i ω) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA1.y_eq i ω]
      exact score_eq θstar (S i) j k (z i ω) (price i ω) (u i ω) (hω i)
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (n : ℝ)), one_div,
      ← div_eq_inv_mul, lt_div_iff₀ hn'] at hjk
    change n * t ≤ |∑ i, score θstar (S i) j k (z i ω) (price i ω) (u i ω)|
    linarith
  refine (measure_mono_ae hcover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun jk _ => hbd jk.1 jk.2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [nsmul_eq_mul]
  push_cast
  field_simp

end PRMAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
    (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
    (θstar : Param J d) (pmin ψ : ℝ) (hn : 0 < n)
    (hA1 : Assumption1 P S z price u y θstar pmin ψ) :
    P {ω | ¬ ∀ j k, |fderiv ℝ (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))
        θstar (EuclideanSpace.single (j, k) 1)| ≤
          Real.sqrt (2 * Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
      ≤ ENNReal.ofReal (1 / n) :=
  PRMAux.lemma1 P S z price u y θstar pmin ψ hn hA1
