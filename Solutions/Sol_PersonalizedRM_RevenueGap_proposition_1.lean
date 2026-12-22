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

namespace PRMAux

lemma cMin_nonneg (J : ℕ) (R : ℝ) : 0 ≤ cMin J R := by unfold cMin; positivity

lemma cMin_le {J : ℕ} (S : Finset (Fin J)) (a : Fin J → ℝ) (R : ℝ) (ha : ∀ l, |a l| ≤ R)
    (j : Fin J) (hj : j ∈ S) :
    cMin J R ≤ Real.exp (a j) / (1 + ∑ l ∈ S, Real.exp (a l)) ^ 2 := by
  set K := 1 + ∑ l ∈ S.erase j, Real.exp (a l) with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ l ∈ S.erase j, Real.exp (a l) := by positivity
    linarith
  have hD : 1 + ∑ l ∈ S, Real.exp (a l) = Real.exp (a j) + K := by
    rw [← Finset.add_sum_erase _ _ hj]; ring
  have hK' : K ≤ 1 + ((J : ℝ) - 1) * Real.exp R := by
    have h1 : ∑ l ∈ S.erase j, Real.exp (a l) ≤ ∑ l ∈ S.erase j, Real.exp R :=
      Finset.sum_le_sum fun l _ => Real.exp_le_exp.2 ((le_abs_self _).trans (ha l))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((S.erase j).card : ℝ) ≤ (J : ℝ) - 1 := by
      have h3 : (S.erase j).card + 1 ≤ J := by
        rw [Finset.card_erase_add_one hj]
        simpa using Finset.card_le_univ S
      have : ((S.erase j).card : ℝ) + 1 ≤ J := by exact_mod_cast h3
      linarith
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg R)
    linarith
  have hr : 0 < Real.exp (-R) := Real.exp_pos _
  have hs : 0 < Real.exp (a j) := Real.exp_pos _
  have h1 : Real.exp (-R) ≤ Real.exp (a j) := Real.exp_le_exp.2 (by have := (abs_le.1 (ha j)).1; linarith)
  have h2 : Real.exp (-R) * Real.exp (a j) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have := (abs_le.1 (ha j)).2; linarith
  rw [hD, cMin, div_le_div_iff₀ (by have : 0 < 1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R := by linarith
                                    positivity) (by positivity)]
  have h3 : Real.exp (-R) * (Real.exp (a j) + K) ^ 2 ≤ Real.exp (a j) * (Real.exp (-R) + K) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ K ^ 2 - Real.exp (-R) * Real.exp (a j) by nlinarith)]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma var_ge {J d : ℕ} (θ : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (R : ℝ) (hR : ∀ l, |utility θ z p l| ≤ R) (g : Fin J → ℝ) :
    cMin J R * ∑ j ∈ S, g j ^ 2 ≤
      ∑ j ∈ S, choiceProb θ z S p (some j) * g j ^ 2 -
        (∑ j ∈ S, choiceProb θ z S p (some j) * g j) ^ 2 := by
  set D := 1 + ∑ l ∈ S, Real.exp (utility θ z p l) with hD
  have hDpos : 0 < D := by positivity
  have hP : ∀ j ∈ S, choiceProb θ z S p (some j) = Real.exp (utility θ z p j) / D := fun j hj => by
    simp [choiceProb, hj, hD]
  have hsum : ∑ j ∈ S, choiceProb θ z S p (some j) = 1 - 1 / D := by
    rw [Finset.sum_congr rfl hP, ← Finset.sum_div]
    field_simp
    rw [hD]; ring
  have hcs : (∑ j ∈ S, choiceProb θ z S p (some j) * g j) ^ 2 ≤
      (∑ j ∈ S, choiceProb θ z S p (some j)) * ∑ j ∈ S, choiceProb θ z S p (some j) * g j ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S (fun j _ => choiceProb_nonneg θ z S p j)
      (fun j _ => mul_nonneg (choiceProb_nonneg θ z S p j) (sq_nonneg _)) (fun j _ => by ring)
  have h1 : cMin J R * ∑ j ∈ S, g j ^ 2 ≤
      1 / D * ∑ j ∈ S, choiceProb θ z S p (some j) * g j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := cMin_le S (utility θ z p) R hR j hj
    rw [hP j hj, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (this.trans (le_of_eq ?_)) (sq_nonneg _)
    rw [← hD]; field_simp
  rw [hsum] at hcs
  linarith

lemma l1norm_combo {J d : ℕ} {R : ℝ} {x y : Param J d} (hx : l1norm x ≤ R) (hy : l1norm y ≤ R)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : l1norm (a • x + b • y) ≤ R := by
  have : l1norm (a • x + b • y) ≤ a * l1norm x + b * l1norm y := by
    unfold l1norm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun jk _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  linarith

/-- The deterministic good event for the empirical second-moment matrices. -/
def Good {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Fin d → ℝ)
    (p : Fin n → Fin J → ℝ) (ρ : ℝ) (j : Fin J) : Prop :=
  ∀ w : Fin (d + 1) → ℝ, ρ / 2 * (∑ k, w k ^ 2) * ((offered S j).card : ℝ) ≤
      ∑ i ∈ offered S j, (∑ k, w k * featPrice (z i) (p i j) k) ^ 2

lemma strongConvex_of_good {n J d : ℕ} (hn : 0 < n) (S : Fin n → Finset (Fin J))
    (z : Fin n → Fin d → ℝ) (p : Fin n → Fin J → ℝ) (y : Fin n → Option (Fin J))
    (hy : ∀ i, InS (S i) (y i)) (hz : ∀ i k, |z i k| ≤ 1) (hp : ∀ i j, |p i j| ≤ 1)
    (R ν ρ : ℝ) (hρ : 0 < ρ) (hoff : ∀ j, ν * n ≤ ((offered S j).card : ℝ))
    (hgood : ∀ j, Good S z p ρ j) :
    StrongConvexOn {θ : Param J d | l1norm θ ≤ R} (etaSC J R ν ρ) (negLogLik S z p y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun x hx y hy a b ha hb hab => l1norm_combo hx hy ha hb hab, ?_⟩
  intro x hx y' hy' a b ha hb hab
  change l1norm x ≤ R at hx
  change l1norm y' ≤ R at hy'
  set v : Param J d := y' - x with hv
  set f := negLogLik S z p y with hf
  set η := etaSC J R ν ρ with hη
  -- curvature
  let m : Fin n → ℝ → ℝ := fun i t =>
    ∑ j ∈ S i, choiceProb (x + t • v) (z i) (S i) (p i) (some j) * utility v (z i) (p i) j
  let V : Fin n → ℝ → ℝ := fun i t =>
    ∑ j ∈ S i, choiceProb (x + t • v) (z i) (S i) (p i) (some j) * utility v (z i) (p i) j ^ 2 -
        (∑ j ∈ S i, choiceProb (x + t • v) (z i) (S i) (p i) (some j) * utility v (z i) (p i) j) ^ 2
  have hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1, η * ‖v‖ ^ 2 ≤ 1 / n * ∑ i, V i t := by
    intro t ht
    have hball : l1norm (x + t • v) ≤ R := by
      have : x + t • v = (1 - t) • x + t • y' := by rw [hv]; module
      rw [this]
      exact l1norm_combo hx hy' (by linarith [ht.2]) ht.1 (by ring)
    have h1 : cMin J R * ∑ i, ∑ j ∈ S i, utility v (z i) (p i) j ^ 2 ≤ ∑ i, V i t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => var_ge _ _ _ _ R
        (fun l => (abs_utility_le _ (hz i) (hp i) l).trans hball) _
    have h2 : ∑ i, ∑ j ∈ S i, utility v (z i) (p i) j ^ 2 =
        ∑ j, ∑ i ∈ offered S j, utility v (z i) (p i) j ^ 2 := by
      refine Finset.sum_comm' ?_
      simp [offered]
    have h3 : ‖v‖ ^ 2 = ∑ j, ∑ k, v (j, k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    have h4 : ν * n * (ρ / 2) * ‖v‖ ^ 2 ≤ ∑ j, ∑ i ∈ offered S j, utility v (z i) (p i) j ^ 2 := by
      rw [h3, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine le_trans ?_ (hgood j fun k => v (j, k))
      have hs : 0 ≤ ρ / 2 * ∑ k, v (j, k) ^ 2 := by positivity
      calc ν * n * (ρ / 2) * ∑ k, v (j, k) ^ 2 = ρ / 2 * (∑ k, v (j, k) ^ 2) * (ν * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hoff j) hs
    rw [h2] at h1
    have h5 := mul_le_mul_of_nonneg_left h4 (cMin_nonneg J R)
    have h6 : η * ‖v‖ ^ 2 = 1 / n * (cMin J R * (ν * n * (ρ / 2) * ‖v‖ ^ 2)) := by
      rw [hη, etaSC]; field_simp
    rw [h6]
    exact mul_le_mul_of_nonneg_left (h5.trans h1) (by positivity)
  let g : ℝ → ℝ := fun t => f (x + t • v) - η * ‖v‖ ^ 2 / 2 * t ^ 2
  let g' : ℝ → ℝ := fun t => -(1 / (n : ℝ)) * ∑ i, ((y i).elim 0 (utility v (z i) (p i)) - m i t)
    - η * ‖v‖ ^ 2 * t
  let g'' : ℝ → ℝ := fun t => 1 / n * ∑ i, V i t - η * ‖v‖ ^ 2
  have hg1 : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 := hasDerivAt_nll S z p y hy x v t
    have h2 := ((hasDerivAt_id t).pow 2).const_mul (η * ‖v‖ ^ 2 / 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [g', m, id]
    push_cast
    ring
  have hg2 : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_mean x v (z i) (S i) (p i) t).const_sub
        ((y i).elim 0 (utility v (z i) (p i)))).const_mul (-(1 / (n : ℝ)))
    have h2 := (hasDerivAt_id t).const_mul (η * ‖v‖ ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    simp only [g'', V, Finset.sum_neg_distrib]
    ring
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (hg1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hg1 t).hasDerivWithinAt) (fun t _ => (hg2 t).hasDerivWithinAt) ?_
    intro t ht
    have := hcurv t (interior_subset ht)
    simp only [g'']
    linarith
  have key := hconv.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) ha hb hab
  simp only [g, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul] at key
  have e1 : x + b • v = a • x + b • y' := by
    rw [hv]
    have : a = 1 - b := by linarith
    rw [this]; module
  have e2 : x + v = y' := by rw [hv]; abel
  rw [e1, e2] at key
  have e3 : ‖x - y'‖ = ‖v‖ := by rw [hv, norm_sub_rev]
  simp only [smul_eq_mul, e3]
  have ha' : a = 1 - b := by linarith
  subst ha'
  nlinarith [key]

end PRMAux

namespace PRMAux

open Metric in
theorem finset_card_le_of_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (hε : 0 < ε) (t : Finset E) (ht : ∀ x ∈ t, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ε < dist x y) :
    (t.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E := by
  set D := Module.finrank ℝ E
  let μ : Measure E := Measure.addHaar
  have hm0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hmtop : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (↑t : Set E).PairwiseDisjoint (fun x => ball x (ε / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hsep x hx y hy hxy
    rw [mem_ball] at hzx hzy
    have := dist_triangle x z y
    rw [dist_comm z x] at hzx
    linarith
  have hsub : (⋃ x ∈ t, ball x (ε / 2)) ⊆ ball 0 (1 + ε / 2) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hzx
    have := norm_le_norm_add_norm_sub' z x
    have := ht x hx
    have h3 : ‖z - x‖ = ‖x - z‖ := norm_sub_rev z x
    linarith
  have hunion : μ (⋃ x ∈ t, ball x (ε / 2)) =
      (t.card : ENNReal) * (ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1)) := by
    rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
    simp_rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < ε / 2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hbig : μ (ball 0 (1 + ε / 2)) = ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) :=
    Measure.addHaar_ball_of_pos μ _ (by positivity)
  have hle : (t.card : ENNReal) * ENNReal.ofReal ((ε / 2) ^ D) * μ (ball 0 1) ≤
      ENNReal.ofReal ((1 + ε / 2) ^ D) * μ (ball 0 1) := by
    rw [mul_assoc, ← hunion, ← hbig]
    exact measure_mono hsub
  rw [mul_comm _ (μ (ball 0 1)), mul_comm _ (μ (ball 0 1)),
    ENNReal.mul_le_mul_iff_right hm0 hmtop] at hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hpos : (0:ℝ) < (ε / 2) ^ D := by positivity
  rw [← le_div_iff₀ hpos] at hle
  calc (t.card : ℝ) ≤ (1 + ε / 2) ^ D / (ε / 2) ^ D := hle
    _ = ((1 + ε / 2) / (ε / 2)) ^ D := by rw [← div_pow]
    _ = (1 + 2 / ε) ^ D := by
        congr 1
        field_simp
        ring

/-- a quarter-net of the unit sphere with at most `9^D` points -/
lemma exists_net (D : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin D)), (∀ x ∈ N, ‖x‖ = 1) ∧
    (N.card : ℝ) ≤ 9 ^ D ∧ ∀ x : EuclideanSpace ℝ (Fin D), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4 := by
  classical
  let Q : ℕ → Prop := fun m => ∃ N : Finset (EuclideanSpace ℝ (Fin D)), (∀ x ∈ N, ‖x‖ = 1) ∧
    (∀ x ∈ N, ∀ y ∈ N, x ≠ y → 1 / 4 < dist x y) ∧ N.card = m
  have hb : ∀ m, Q m → m ≤ 9 ^ D := by
    rintro m ⟨N, h1, h2, h3⟩
    have := finset_card_le_of_separated (1 / 4) (by norm_num) N (fun x hx => (h1 x hx).le) h2
    rw [finrank_euclideanSpace_fin, h3] at this
    norm_num at this
    exact_mod_cast this
  have h0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨N, h1, h2, h3⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le (9 ^ D)) h0
  have hbN := hb _ ⟨N, h1, h2, h3⟩
  refine ⟨N, h1, by rw [h3]; exact_mod_cast hbN, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxN : x ∉ N := fun h => by have := hcon x h; simp at this; linarith
  have hQ : Q (Nat.findGreatest Q (9 ^ D) + 1) := by
    refine ⟨insert x N, ?_, ?_, by rw [Finset.card_insert_of_notMem hxN, h3]⟩
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hx
      · exact h1 a ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rw [dist_eq_norm]; exact hcon b hb'
      · rw [dist_comm, dist_eq_norm]; exact hcon a ha'
      · exact h2 a ha' b hb' hab
  have := Nat.le_findGreatest (hb _ hQ) hQ
  omega

/-- from a quarter-net to the whole sphere for quadratic forms -/
lemma quad_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : E → ℝ)
    (hQ1 : ∀ (c : ℝ) v, Q (c • v) = c ^ 2 * Q v)
    (hQ2 : ∀ x y, Q x - Q y = 1 / 4 * (Q ((3 : ℝ) • (x - y) + (1 / 3 : ℝ) • (x + y)) -
      Q ((3 : ℝ) • (x - y) - (1 / 3 : ℝ) • (x + y))))
    (B : ℝ) (hB : ∀ x, ‖x‖ = 1 → |Q x| ≤ B) (N : Finset E) (hN1 : ∀ x ∈ N, ‖x‖ = 1)
    (hN : ∀ x, ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4) (τ : ℝ) (hτ : ∀ y ∈ N, |Q y| ≤ τ)
    (v : E) : |Q v| ≤ 5 / 2 * τ * ‖v‖ ^ 2 := by
  have hQ0 : Q 0 = 0 := by simpa using hQ1 0 0
  have hscale : ∀ M, (∀ x, ‖x‖ = 1 → |Q x| ≤ M) → ∀ w, |Q w| ≤ M * ‖w‖ ^ 2 := by
    intro M hM w
    by_cases hw : w = 0
    · simp [hw, hQ0]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have h1 : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hw', one_smul]
    have h2 := hM (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'])
    rw [h1, hQ1, abs_mul, abs_of_nonneg (sq_nonneg _), ← h1, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  by_cases hv : v = 0
  · simp [hv, hQ0]
  have hu : ∃ u : E, ‖u‖ = 1 := ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  have hstep : ∀ M, 0 ≤ M → (∀ x, ‖x‖ = 1 → |Q x| ≤ M) → ∀ x, ‖x‖ = 1 → |Q x| ≤ τ + 3 / 5 * M := by
    intro M hM0 hM x hx
    obtain ⟨y, hy, hxy⟩ := hN x hx
    set a := (3 : ℝ) • (x - y) with ha
    set b := (1 / 3 : ℝ) • (x + y) with hb
    have h1 := hscale M hM (a + b)
    have h2 := hscale M hM (a - b)
    have h3 := parallelogram_law_with_norm ℝ a b
    have ha' : ‖a‖ ≤ 3 / 4 := by
      rw [ha, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hb' : ‖b‖ ≤ 2 / 3 := by
      have := norm_add_le x y
      rw [hx, hN1 y hy] at this
      rw [hb, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have h4 : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 12 / 5 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have h5 := mul_le_mul_of_nonneg_left h4 hM0
    have h6 := hQ2 x y
    have h7 := hτ y hy
    rw [abs_le] at h1 h2 h7 ⊢
    constructor <;> nlinarith
  obtain ⟨u, hu1⟩ := hu
  have hne : (Set.range fun x : {x : E // ‖x‖ = 1} => |Q x|).Nonempty := ⟨_, ⟨u, hu1⟩, rfl⟩
  have hbdd : BddAbove (Set.range fun x : {x : E // ‖x‖ = 1} => |Q x|) :=
    ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x x.2⟩
  set M := sSup (Set.range fun x : {x : E // ‖x‖ = 1} => |Q x|) with hMdef
  have hM : ∀ x, ‖x‖ = 1 → |Q x| ≤ M := fun x hx => le_csSup hbdd ⟨⟨x, hx⟩, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM u hu1)
  have hM2 : M ≤ τ + 3 / 5 * M := by
    refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    exact hstep M hM0 hM x x.2
  refine (hscale M hM v).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith

end PRMAux

namespace PRMAux

/-- mgf of a nonnegative bounded variable with sub-exponential moments -/
lemma mgf_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hYm : Measurable Y) (B : ℝ) (h0 : ∀ ω, 0 ≤ Y ω) (hB : ∀ ω, Y ω ≤ B) (ψ : ℝ)
    (hmom : ∀ k : ℕ, ∫ ω, Y ω ^ k ∂P ≤ (2 * ψ ^ 2 * k) ^ k) (l : ℝ)
    (hl : |l| * (4 * Real.exp 1 * ψ ^ 2) ≤ 1) :
    ∫ ω, Real.exp (l * Y ω) ∂P ≤
      Real.exp (l * ∫ ω, Y ω ∂P + 8 * Real.exp 1 ^ 2 * ψ ^ 4 * l ^ 2) := by
  set r := 2 * Real.exp 1 * ψ ^ 2 * |l| with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hint : ∀ k : ℕ, Integrable (fun ω => Y ω ^ k) P := fun k =>
    Integrable.of_mem_Icc 0 (B ^ k) (hYm.pow_const k).aemeasurable
      (Filter.Eventually.of_forall fun ω => ⟨pow_nonneg (h0 ω) k, pow_le_pow_left₀ (h0 ω) (hB ω) k⟩)
  let F : ℕ → Ω → ℝ := fun k ω => (l * Y ω) ^ k / (k.factorial : ℝ)
  have hF : ∀ k, F k = fun ω => l ^ k / k.factorial * Y ω ^ k := by
    intro k; ext ω; simp only [F, mul_pow]; ring
  have hFi : ∀ k, Integrable (F k) P := fun k => by rw [hF]; exact (hint k).const_mul _
  have hFn : ∀ k, ∫ ω, ‖F k ω‖ ∂P ≤ r ^ k := by
    intro k
    have e : (fun ω => ‖F k ω‖) = fun ω => |l| ^ k / k.factorial * Y ω ^ k := by
      ext ω
      rw [hF, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (pow_nonneg (h0 ω) k),
        abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ _)]
    rw [e, integral_const_mul]
    have h1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
      have := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      rwa [← Real.exp_one_pow k] at this
    calc |l| ^ k / k.factorial * ∫ ω, Y ω ^ k ∂P
        ≤ |l| ^ k / k.factorial * (2 * ψ ^ 2 * k) ^ k :=
          mul_le_mul_of_nonneg_left (hmom k) (by positivity)
      _ = (|l| * (2 * ψ ^ 2)) ^ k * ((k : ℝ) ^ k / k.factorial) := by
          have e1 : (2 * ψ ^ 2 * (k : ℝ)) ^ k = (2 * ψ ^ 2) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
          have e2 : (|l| * (2 * ψ ^ 2)) ^ k = |l| ^ k * (2 * ψ ^ 2) ^ k := mul_pow _ _ _
          rw [e1, e2]; field_simp
      _ ≤ (|l| * (2 * ψ ^ 2)) ^ k * Real.exp 1 ^ k :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ k := by rw [← mul_pow, hr]; ring
  have hgeo : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 (by linarith)
  have hsum : Summable fun k => ∫ ω, ‖F k ω‖ ∂P :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun ω => norm_nonneg _) hFn hgeo
  have hS := hasSum_integral_of_summable_integral_norm hFi hsum
  have hexp : ∀ ω, ∑' k, F k ω = Real.exp (l * Y ω) := fun ω => by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (l * Y ω)).tsum_eq
  simp only [hexp] at hS
  have hle : ∀ k, ∫ ω, F k ω ∂P ≤ r ^ k := fun k =>
    (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hFn k))
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add 2]
  have e0 : ∑ k ∈ Finset.range 2, ∫ ω, F k ω ∂P = 1 + l * ∫ ω, Y ω ∂P := by
    simp [Finset.sum_range_succ, F, integral_const_mul]
  have e1 : ∑' k, ∫ ω, F (k + 2) ω ∂P ≤ ∑' k, r ^ (k + 2) :=
    Summable.tsum_le_tsum (fun k => hle _) ((summable_nat_add_iff 2).2 hS.summable)
      ((summable_nat_add_iff 2).2 hgeo)
  have e2 : ∑' k : ℕ, r ^ (k + 2) ≤ 2 * r ^ 2 := by
    simp only [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have e3 : 2 * r ^ 2 = 8 * Real.exp 1 ^ 2 * ψ ^ 4 * l ^ 2 := by
    rw [hr, mul_pow, sq_abs]; ring
  rw [e0, ← e3]
  have := Real.add_one_le_exp (l * ∫ ω, Y ω ∂P + 2 * r ^ 2)
  linarith

/-- Bernstein-type two-sided tail bound -/
lemma tail {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ι → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (B : ℝ) (h0 : ∀ i ω, 0 ≤ Y i ω)
    (hB : ∀ i ω, Y i ω ≤ B) (hind : iIndepFun Y P) (ψ : ℝ)
    (hmom : ∀ i, ∀ k : ℕ, ∫ ω, Y i ω ^ k ∂P ≤ (2 * ψ ^ 2 * k) ^ k) (l : ℝ) (hl0 : 0 ≤ l)
    (hl : l * (4 * Real.exp 1 * ψ ^ 2) ≤ 1) (s : Finset ι) (t : ℝ) :
    P {ω | t < |∑ i ∈ s, (Y i ω - ∫ ω, Y i ω ∂P)|} ≤ ENNReal.ofReal
      (2 * Real.exp (-l * t + s.card * (8 * Real.exp 1 ^ 2 * ψ ^ 4 * l ^ 2))) := by
  set K := 8 * Real.exp 1 ^ 2 * ψ ^ 4 with hK
  have hone : ∀ c : ℝ, |c| = 1 →
      P {ω | t ≤ ∑ i ∈ s, c * (Y i ω - ∫ ω, Y i ω ∂P)} ≤
        ENNReal.ofReal (Real.exp (-l * t + s.card * (K * l ^ 2))) := by
    intro c hc
    let Z : ι → Ω → ℝ := fun i ω => c * (Y i ω - ∫ ω, Y i ω ∂P)
    have hZm : ∀ i, Measurable (Z i) := fun i => ((hYm i).sub_const _).const_mul c
    have hZi : iIndepFun Z P :=
      hind.comp (fun i x => c * (x - ∫ ω, Y i ω ∂P)) fun i => by fun_prop
    have hmgf : ∀ i, mgf (Z i) P l ≤ Real.exp (K * l ^ 2) := by
      intro i
      have h1 := mgf_bound P (Y i) (hYm i) B (h0 i) (hB i) ψ (hmom i) (l * c)
        (by rw [abs_mul, hc, mul_one, abs_of_nonneg hl0]; exact hl)
      have hc2 : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
      have e : mgf (Z i) P l = Real.exp (-(l * c * ∫ ω, Y i ω ∂P)) *
          ∫ ω, Real.exp (l * c * Y i ω) ∂P := by
        rw [mgf, ← integral_const_mul]
        congr 1; ext ω
        rw [← Real.exp_add]; congr 1; simp only [Z]; ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans (le_of_eq ?_)
      rw [← Real.exp_add, mul_pow, hc2, ← hK]; congr 1; ring
    have hbd : ∀ ω, ‖Real.exp (l * (∑ i ∈ s, Z i) ω)‖ ≤
        Real.exp (l * ∑ i ∈ s, (B + |∫ ω, Y i ω ∂P|)) := by
      intro ω
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, Finset.sum_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hl0
      refine (le_abs_self _).trans ?_
      simp only [Z]
      rw [abs_mul, hc, one_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (h0 i ω)]; exact hB i ω
    have hsm : Measurable (∑ i ∈ s, Z i) := by
      have h := Finset.measurable_sum s fun i _ => hZm i
      have e : (∑ i ∈ s, Z i) = fun ω => ∑ i ∈ s, Z i ω := by ext ω; simp
      rw [e]; exact h
    have hint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Z i) ω)) P :=
      Integrable.of_bound (Real.measurable_exp.comp (hsm.const_mul l)).aestronglyMeasurable _
        (Filter.Eventually.of_forall hbd)
    have h2 := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i ∈ s, Z i) t hl0 hint
    rw [hZi.mgf_sum hZm s] at h2
    have h3 : ∏ i ∈ s, mgf (Z i) P l ≤ Real.exp (s.card * (K * l ^ 2)) := by
      calc ∏ i ∈ s, mgf (Z i) P l ≤ ∏ i ∈ s, Real.exp (K * l ^ 2) :=
            Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => hmgf i
        _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul]
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_nonneg _), Real.exp_add]
    refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)))
    simp [measureReal_def, Z, Finset.sum_apply]
  have h1 := hone 1 (by simp)
  have h2 := hone (-1) (by simp)
  have hsubset : {ω | t < |∑ i ∈ s, (Y i ω - ∫ ω, Y i ω ∂P)|} ⊆
      {ω | t ≤ ∑ i ∈ s, 1 * (Y i ω - ∫ ω, Y i ω ∂P)} ∪
      {ω | t ≤ ∑ i ∈ s, -1 * (Y i ω - ∫ ω, Y i ω ∂P)} := by
    intro ω hω
    change t < |_| at hω
    rcases lt_abs.1 hω with h | h
    · left
      change t ≤ ∑ i ∈ s, 1 * (Y i ω - ∫ ω, Y i ω ∂P)
      rw [← Finset.mul_sum]; linarith
    · right
      change t ≤ ∑ i ∈ s, -1 * (Y i ω - ∫ ω, Y i ω ∂P)
      rw [← Finset.mul_sum]; linarith
  refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add h1 h2

end PRMAux

namespace PRMAux

/-- lower tail of the smallest eigenvalue of an empirical second-moment matrix -/
lemma conc (ψ : ℝ) (hψ : 0 < ψ) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ)
      (X : ι → Ω → Fin D → ℝ) (_ : ∀ i, Measurable (X i)) (_ : ∀ i ω k, |X i ω k| ≤ 1)
      (_ : iIndepFun X P) (_ : ∀ i, IsSubGaussianVec P (X i) ψ) (s : Finset ι) (ρ : ℝ)
      (_ : 0 < ρ)
      (_ : ∀ w : Fin D → ℝ, ρ * (∑ k, w k ^ 2) * (s.card : ℝ) ≤
        ∑ i ∈ s, ∫ ω, (∑ k, w k * X i ω k) ^ 2 ∂P),
      P {ω | ¬ ∀ w : Fin D → ℝ, ρ / 2 * (∑ k, w k ^ 2) * (s.card : ℝ) ≤
        ∑ i ∈ s, (∑ k, w k * X i ω k) ^ 2} ≤
      ENNReal.ofReal (9 ^ D * (2 * Real.exp (-(c * min ρ 1 ^ 2 * s.card)))) := by
  set K := 8 * Real.exp 1 ^ 2 * ψ ^ 4 with hK
  have hKpos : 0 < K := by positivity
  set c0 := min (1 / (10 * K)) (1 / (4 * Real.exp 1 * ψ ^ 2)) with hc0
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  refine ⟨c0 / 10, by positivity, ?_⟩
  intro Ω ι _ P _ D X hXm hXb hind hsub s ρ hρ heig
  set μ := min ρ 1 with hμ
  have hμpos : 0 < μ := lt_min hρ one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hμρ : μ ≤ ρ := min_le_left _ _
  set l := c0 * μ with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l * (4 * Real.exp 1 * ψ ^ 2) ≤ 1 := by
    have h1 : l ≤ 1 / (4 * Real.exp 1 * ψ ^ 2) :=
      (mul_le_of_le_one_right hc0pos.le hμ1).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  have hl2 : K * l ≤ ρ / 10 := by
    have h1 : c0 * (10 * K) ≤ 1 := by
      have : c0 ≤ 1 / (10 * K) := min_le_left _ _
      rwa [le_div_iff₀ (by positivity)] at this
    rw [hl]
    nlinarith
  let Y : EuclideanSpace ℝ (Fin D) → ι → Ω → ℝ := fun v i ω => (∑ k, v k * X i ω k) ^ 2
  have hYm : ∀ v i, Measurable (Y v i) := fun v i => by
    have := hXm i
    simp only [Y]
    fun_prop
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin D), ‖v‖ = 1 → ∀ i ω, |∑ k, v k * X i ω k| ≤ D := by
    intro v hv i ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |v k * X i ω k| ≤ ∑ _k : Fin D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_one₀ ?_ (abs_nonneg _) (hXb i ω k)
          have := PiLp.norm_apply_le v k
          rwa [hv, Real.norm_eq_abs] at this
      _ = D := by simp
  have hYb : ∀ v : EuclideanSpace ℝ (Fin D), ‖v‖ = 1 → ∀ i ω, Y v i ω ≤ (D : ℝ) ^ 2 := by
    intro v hv i ω
    have := hcoord v hv i ω
    simp only [Y]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hYint : ∀ v i, Integrable (Y v i) P := by
    intro v i
    refine Integrable.of_bound (hYm v i).aestronglyMeasurable ((∑ k, |v k|) ^ 2)
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Y]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hXb i ω k)
  have hmom : ∀ v : EuclideanSpace ℝ (Fin D), ‖v‖ = 1 → ∀ i, ∀ k : ℕ,
      ∫ ω, Y v i ω ^ k ∂P ≤ (2 * ψ ^ 2 * k) ^ k := by
    intro v hv i k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hv2 : ∑ k, v k ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hv]; norm_num
    have h := hsub i v hv2 (2 * k) (by linarith)
    have e : ∀ ω, |∑ m, v m * X i ω m| ^ (2 * (k : ℝ)) = Y v i ω ^ k := by
      intro ω
      have : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast, pow_mul, sq_abs]
    simp only [e] at h
    have hI : 0 ≤ ∫ ω, Y v i ω ^ k ∂P := integral_nonneg fun ω => pow_nonneg (sq_nonneg _) k
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hI _) h (2 * k)
    have e2 : ((∫ ω, Y v i ω ^ k ∂P) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) = ∫ ω, Y v i ω ^ k ∂P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
      push_cast
      rw [one_div_mul_cancel (by positivity), Real.rpow_one]
    rw [e2] at h2
    refine h2.trans (le_of_eq ?_)
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1; ring
  let Q : Ω → EuclideanSpace ℝ (Fin D) → ℝ := fun ω v => ∑ i ∈ s, (Y v i ω - ∫ ω, Y v i ω ∂P)
  have hQ1 : ∀ ω (a : ℝ) v, Q ω (a • v) = a ^ 2 * Q ω v := by
    intro ω a v
    have e : ∀ i ω, Y (a • v) i ω = a ^ 2 * Y v i ω := by
      intro i ω
      simp only [Y, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_pow, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Q, e, integral_const_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQ2 : ∀ ω x y, Q ω x - Q ω y = 1 / 4 * (Q ω ((3 : ℝ) • (x - y) + (1 / 3 : ℝ) • (x + y)) -
      Q ω ((3 : ℝ) • (x - y) - (1 / 3 : ℝ) • (x + y))) := by
    intro ω x y
    set a := (3 : ℝ) • (x - y) + (1 / 3 : ℝ) • (x + y) with ha
    set b := (3 : ℝ) • (x - y) - (1 / 3 : ℝ) • (x + y) with hb
    have e : ∀ i ω, Y x i ω - Y y i ω = 1 / 4 * (Y a i ω - Y b i ω) := by
      intro i ω
      have ea : ∑ k, a k * X i ω k = 3 * (∑ k, x k * X i ω k - ∑ k, y k * X i ω k) +
          1 / 3 * (∑ k, x k * X i ω k + ∑ k, y k * X i ω k) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ha, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have eb : ∑ k, b k * X i ω k = 3 * (∑ k, x k * X i ω k - ∑ k, y k * X i ω k) -
          1 / 3 * (∑ k, x k * X i ω k + ∑ k, y k * X i ω k) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hb, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      simp only [Y]
      rw [ea, eb]; ring
    have eI : ∀ i, ∫ ω, Y x i ω ∂P - ∫ ω, Y y i ω ∂P =
        1 / 4 * (∫ ω, Y a i ω ∂P - ∫ ω, Y b i ω ∂P) := by
      intro i
      rw [← integral_sub (hYint x i) (hYint y i), ← integral_sub (hYint a i) (hYint b i),
        ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => e i ω)
    simp only [Q]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linarith [e i ω, eI i]
  obtain ⟨N, hN1, hNc, hN⟩ := exists_net D
  set τ := ρ / 5 * (s.card : ℝ) with hτ
  have hbad : ∀ v ∈ N, P {ω | τ < |Q ω v|} ≤
      ENNReal.ofReal (2 * Real.exp (-(c0 / 10 * μ ^ 2 * s.card))) := by
    intro v hv
    have hv1 := hN1 v hv
    have hYi : iIndepFun (Y v) P :=
      hind.comp (fun _ x => (∑ k, v k * x k) ^ 2) fun _ => by fun_prop
    refine (tail P (Y v) (hYm v) _ (fun i ω => sq_nonneg _) (hYb v hv1) hYi ψ (hmom v hv1) l hl0
      hl1 s τ).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [← hK, hτ]
    have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h1 : s.card * (K * l ^ 2) ≤ s.card * (l * (ρ / 10)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc
      nlinarith
    have h2 : c0 / 10 * μ ^ 2 * s.card ≤ s.card * (l * (ρ / 10)) := by
      rw [show c0 / 10 * μ ^ 2 * (s.card : ℝ) = s.card * (l * (μ / 10)) by rw [hl]; ring]
      refine mul_le_mul_of_nonneg_left ?_ hc
      exact mul_le_mul_of_nonneg_left (by linarith) hl0
    linarith
  have hcover : {ω | ¬ ∀ w : Fin D → ℝ, ρ / 2 * (∑ k, w k ^ 2) * (s.card : ℝ) ≤
        ∑ i ∈ s, (∑ k, w k * X i ω k) ^ 2} ⊆ ⋃ v ∈ N, {ω | τ < |Q ω v|} := by
    intro ω hω
    by_contra hcon
    apply hω
    have hτN : ∀ v ∈ N, |Q ω v| ≤ τ := by
      intro v hv
      by_contra h
      exact hcon (Set.mem_iUnion₂.2 ⟨v, hv, not_le.1 h⟩)
    intro w
    have hq := quad_net (Q ω) (hQ1 ω) (hQ2 ω) (∑ i ∈ s, ((D : ℝ) ^ 2 + (D : ℝ) ^ 2)) (by
      intro x hx
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (sq_nonneg _)]; exact hYb x hx i ω
      · rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
        refine (integral_mono (hYint x i) (integrable_const _) (hYb x hx i)).trans ?_
        simp) N hN1 hN τ hτN (WithLp.toLp 2 w)
    rw [EuclideanSpace.real_norm_sq_eq] at hq
    have h1 := (abs_le.1 hq).1
    simp only [Q, Y, Finset.sum_sub_distrib] at h1
    have h2 := heig w
    rw [hτ] at h1
    nlinarith
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hbad).trans ?_
  rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hNc (by positivity)

end PRMAux

namespace PRMAux

lemma nine_pow_le (D : ℕ) : (9 : ℝ) ^ D ≤ Real.exp (3 * D) := by
  have h : (9 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (9 : ℝ) ≤ 2.7 ^ 3 by norm_num]
  calc (9 : ℝ) ^ D ≤ Real.exp 3 ^ D := pow_le_pow_left₀ (by norm_num) h D
    _ = _ := by rw [← Real.exp_nat_mul, mul_comm]

lemma lemma2 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (pmin ν ρ R : ℝ),
      0 < n → 0 < R →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      4 * Cψ * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n →
      4 * Cψ * ((J : ℝ) * ((d : ℝ) + 1)) / min ρ 1 ^ 2 ≤ ν * n →
      P {ω | ¬ StrongConvexOn {θ : Param J d | l1norm θ ≤ R} (etaSC J R ν ρ)
          (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))}
        ≤ ENNReal.ofReal (2 * J / (ν * n)) := by
  intro ψ hψ
  obtain ⟨c, hc, hconc⟩ := conc ψ hψ
  refine ⟨2 / c, by positivity, ?_⟩
  intro Ω _ P _ n J d S z price u y θstar pmin ν ρ R hn hR hA1 hA2 hth1 hth2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν := hA2.nu_pos
  have hρ := hA2.rho_pos
  set N := ν * n with hN
  have hNpos : 0 < N := by positivity
  set μ := min ρ 1 with hμ
  have hμpos : 0 < μ := lt_min hρ one_pos
  have hprice : ∀ i ω j, |price i ω j| ≤ 1 := fun i ω j => by
    have h := hA1.price_mem i ω j (Set.mem_univ j)
    have h0 := hA1.pmin_pos
    rw [abs_le]
    exact ⟨by linarith [h.1], h.2⟩
  have hsub : {ω | ¬ StrongConvexOn {θ : Param J d | l1norm θ ≤ R} (etaSC J R ν ρ)
          (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))} ⊆
      ⋃ j, {ω | ¬ Good S (fun i => z i ω) (fun i => price i ω) ρ j} := by
    intro ω hω
    by_contra hcon
    apply hω
    refine strongConvex_of_good hn S _ _ _ (fun i => ?_) (fun i k => hA1.z_bdd i ω k)
      (fun i j => hprice i ω j) R ν ρ hρ hA2.offered_ge ?_
    · rw [hA1.y_eq i ω]; exact mnlDraw_inS _ _ _
    · intro j
      by_contra h
      exact hcon (Set.mem_iUnion.2 ⟨j, h⟩)
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    refine (measure_mono hsub).trans ?_
    simp
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  rcases lt_or_ge N 1 with hN1 | hN1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hNpos]; linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hj : ∀ j, P {ω | ¬ Good S (fun i => z i ω) (fun i => price i ω) ρ j} ≤
      ENNReal.ofReal (2 / N) := by
    intro j
    have hm : N ≤ ((offered S j).card : ℝ) := hA2.offered_ge j
    have hmpos : 0 < ((offered S j).card : ℝ) := hNpos.trans_le hm
    have h := hconc P (d + 1) (fun i ω => featPrice (z i ω) (price i ω j))
      (fun i => measurable_pi_iff.2 fun k => measurable_featPrice k (hA1.measurable_z i)
        (measurable_pi_iff.1 (hA1.measurable_price i) j))
      (fun i ω k => featPrice_abs (hA1.z_bdd i ω) (hprice i ω j) k) (hA1.indep_x j)
      (fun i => hA1.subGaussian i j) (offered S j) ρ hρ (by
        intro w
        have := hA2.min_eig j w
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hmpos] at this
        exact this)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : 8 / c * Real.log N ≤ N * μ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hth1
      calc 8 / c * Real.log N = 4 * (2 / c) * Real.log N := by ring
        _ ≤ _ := hth1
        _ = _ := by rw [hN]; ring
    have e2 : 8 / c * ((d : ℝ) + 1) ≤ N * μ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hth2
      refine le_trans ?_ hth2
      have : (d : ℝ) + 1 ≤ J * ((d : ℝ) + 1) := le_mul_of_one_le_left (by positivity) hJ'
      calc 8 / c * ((d : ℝ) + 1) ≤ 8 / c * (J * ((d : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have e3 : 4 * Real.log N + 4 * ((d : ℝ) + 1) ≤ c * μ ^ 2 * (offered S j).card := by
      have h1 : c * (8 / c * Real.log N + 8 / c * ((d : ℝ) + 1)) ≤ c * (2 * (N * μ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h2 : c * (8 / c * Real.log N + 8 / c * ((d : ℝ) + 1)) =
          8 * Real.log N + 8 * ((d : ℝ) + 1) := by field_simp
      have h3 : c * μ ^ 2 * N ≤ c * μ ^ 2 * (offered S j).card :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      linarith
    have e4 := nine_pow_le (d + 1)
    push_cast at e4
    calc (9 : ℝ) ^ (d + 1) * (2 * Real.exp (-(c * μ ^ 2 * (offered S j).card)))
        ≤ Real.exp (3 * ((d : ℝ) + 1)) * (2 * Real.exp (-(c * μ ^ 2 * (offered S j).card))) :=
          mul_le_mul_of_nonneg_right e4 (by positivity)
      _ = 2 * Real.exp (3 * ((d : ℝ) + 1) + -(c * μ ^ 2 * (offered S j).card)) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-Real.log N) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith
      _ = 2 / N := by rw [Real.exp_neg, Real.exp_log hNpos]; ring
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end PRMAux

namespace PRMAux

open Filter Topology in
/-- a constrained minimiser of a strongly convex function is close to any feasible point whose
gradient is small -/
lemma sc_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ}
    {η : ℝ} (hf : StrongConvexOn s η f) {a b : E} (ha : a ∈ s) (hb : b ∈ s)
    (hmin : ∀ x ∈ s, f b ≤ f x) (hd : DifferentiableAt ℝ f a) :
    η * ‖b - a‖ ^ 2 ≤ - fderiv ℝ f a (b - a) := by
  set q := η / 2 * ‖b - a‖ ^ 2 with hq
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hlim : ∀ c : ℝ, Tendsto (fun t : ℝ => c - (1 - t) * q) (𝓝[>] 0) (𝓝 (c - q)) := by
    intro c
    have h : Continuous (fun t : ℝ => c - (1 - t) * q) := by fun_prop
    have h2 := h.tendsto 0
    simp only [sub_zero, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  -- first order condition at the minimiser
  have h1 : 0 ≤ f a - f b - q := by
    refine ge_of_tendsto (hlim (f a - f b)) (hIoo.mono fun t ht => ?_)
    have h := hf.2 hb ha (sub_nonneg.2 ht.2.le) ht.1.le (by ring : (1 - t) + t = 1)
    have h' := hmin _ (hf.1 hb ha (sub_nonneg.2 ht.2.le) ht.1.le (by ring : (1 - t) + t = 1))
    simp only [smul_eq_mul] at h
    have h2 : 0 ≤ t * (f a - f b - (1 - t) * q) := by rw [hq]; nlinarith
    exact nonneg_of_mul_nonneg_right h2 ht.1
  -- gradient inequality at `a`
  have h2 : fderiv ℝ f a (b - a) ≤ f b - f a - q := by
    have hl : HasDerivAt (fun t : ℝ => f (a + t • (b - a))) (fderiv ℝ f a (b - a)) 0 :=
      hd.hasFDerivAt.hasLineDerivAt (b - a)
    refine le_of_tendsto_of_tendsto hl.tendsto_slope_zero_right (hlim (f b - f a))
      (hIoo.mono fun t ht => ?_)
    have h := hf.2 ha hb (sub_nonneg.2 ht.2.le) ht.1.le (by ring : (1 - t) + t = 1)
    have e : (1 - t) • a + t • b = a + t • (b - a) := by module
    rw [e, norm_sub_rev a b] at h
    simp only [smul_eq_mul] at h
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht.1, hq]
    nlinarith
  have : η * ‖b - a‖ ^ 2 = 2 * q := by rw [hq]; ring
  linarith

lemma norm_le_l1norm {J d : ℕ} (v : Param J d) : ‖v‖ ≤ l1norm v := by
  have h0 : 0 ≤ l1norm v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_sq_le_sq ?_ h0
  rw [EuclideanSpace.real_norm_sq_eq, l1norm]
  rw [sq (∑ jk, |v jk|), Finset.sum_mul]
  refine Finset.sum_le_sum fun jk _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun jk => |v jk|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ jk)) (abs_nonneg _)

lemma l1norm_le_norm {J d : ℕ} (v : Param J d) :
    l1norm v ≤ Real.sqrt (J * ((d : ℝ) + 1)) * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, l1norm]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun jk => |v jk|)
  simpa using this

lemma l1norm_sub_le {J d : ℕ} (v w : Param J d) : l1norm (v - w) ≤ l1norm v + l1norm w := by
  unfold l1norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun jk _ => abs_sub _ _

lemma abs_apply_le {J d : ℕ} (L : Param J d →L[ℝ] ℝ) (t : ℝ)
    (h : ∀ j k, |L (EuclideanSpace.single (j, k) 1)| ≤ t) (v : Param J d) :
    |L v| ≤ t * l1norm v := by
  have e : v = ∑ jk, v jk • EuclideanSpace.single jk (1 : ℝ) := by
    ext jk
    simp [Pi.single_apply]
  have e2 : L v = ∑ jk, v jk * L (EuclideanSpace.single jk (1 : ℝ)) := by
    conv_lhs => rw [e]
    simp
  rw [e2, l1norm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun jk _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h jk.1 jk.2) (abs_nonneg _)

lemma rho_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
    (price : Fin n → Ω → Fin J → ℝ) (ν ρ : ℝ) (hn : 0 < n) (hA2 : Assumption2 P S z price ν ρ)
    (hz : ∀ i ω k, |z i ω k| ≤ 1) (hp : ∀ i ω j, |price i ω j| ≤ 1) (j : Fin J) : ρ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < ((offered S j).card : ℝ) :=
    (mul_pos hA2.nu_pos hn').trans_le (hA2.offered_ge j)
  have h := hA2.min_eig j (fun k => if k = 0 then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_pow,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one] at h
  refine h.trans ?_
  rw [one_div, ← div_eq_inv_mul, div_le_one hc]
  calc ∑ i ∈ offered S j, ∫ ω, featPrice (z i ω) (price i ω j) 0 ^ 2 ∂P
      ≤ ∑ i ∈ offered S j, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hb : ∀ ω, ‖featPrice (z i ω) (price i ω j) 0 ^ 2‖ ≤ 1 := fun ω => by
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (featPrice_abs (hz i ω) (hp i ω j) 0)
        have := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hb)
        simp only [probReal_univ, mul_one] at this
        exact (le_abs_self _).trans this
    _ = _ := by simp

lemma theorem1 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ R : ℝ, 0 < R →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (θhat : Ω → Param J d) (pmin ν ρ : ℝ),
      0 < n →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      l1norm θstar ≤ R →
      (∀ ω, IsConstrainedMLE R
        (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω)) (θhat ω)) →
      4 * Cψ * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n →
      P {ω | ¬ ‖θhat ω - θstar‖ ≤
          2 * (1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R) ^ 2 / (Real.exp (-R) * ν * ρ) *
            Real.sqrt (2 * J * ((d : ℝ) + 1) * Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
        ≤ ENNReal.ofReal (1 / n + 2 * J / (ν * n)) := by
  intro ψ hψ
  obtain ⟨C0, hC0, hL2⟩ := lemma2 ψ hψ
  refine ⟨C0 + Real.exp (2 * C0), by positivity, ?_⟩
  intro R hR Ω _ P _ n J d S z price u y θstar θhat pmin ν ρ hn hA1 hA2 hθ hMLE hth
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν := hA2.nu_pos
  have hρ := hA2.rho_pos
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have : ∀ v : Param 0 d, ‖v‖ = 0 := fun v => by
      have h := norm_le_l1norm v
      simp only [l1norm, Finset.univ_eq_empty, Finset.sum_empty] at h
      exact le_antisymm h (norm_nonneg _)
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := P)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    rw [this]
    positivity
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hprice : ∀ i ω j, |price i ω j| ≤ 1 := fun i ω j => by
    have h := hA1.price_mem i ω j (Set.mem_univ j)
    have h0 := hA1.pmin_pos
    rw [abs_le]
    exact ⟨by linarith [h.1], h.2⟩
  have hρ1 : ρ ≤ 1 := rho_le_one P S z price ν ρ hn hA2 hA1.z_bdd hprice ⟨0, hJ⟩
  have hν1 : ν ≤ 1 := by
    have h1 := hA2.offered_ge ⟨0, hJ⟩
    have h2 : ((offered S ⟨0, hJ⟩).card : ℝ) ≤ n := by
      have := Finset.card_le_univ (offered S ⟨0, hJ⟩)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    by_contra h
    push Not at h
    nlinarith
  rw [min_eq_left hρ1] at hth
  set N := ν * n with hN
  have hNpos : 0 < N := by positivity
  set M := 2 * (n : ℝ) * J * ((d : ℝ) + 1) with hM
  set Dn := 1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R with hDn
  have hDn1 : 1 ≤ Dn := by
    have h1 := Real.exp_pos (-R)
    have h2 : 0 ≤ ((J : ℝ) - 1) * Real.exp R := mul_nonneg (by linarith) (Real.exp_nonneg _)
    linarith
  have hJd : (1 : ℝ) ≤ J * ((d : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hJ' (by linarith)
  have hMn : n ≤ M := by
    have : M = n * (2 * (J * ((d : ℝ) + 1))) := by rw [hM]; ring
    rw [this]
    exact le_mul_of_one_le_right hn'.le (by linarith)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (hn1.trans hMn)
  -- trivial regime
  rcases lt_or_ge N (2 * J) with hN2 | hN2
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ 2 * J / N := by rw [le_div_iff₀ hNpos]; linarith
    have h2 : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hlogN : 1 / 2 ≤ Real.log N := by
    have h1 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  by_cases hreg : 4 * C0 * ((J : ℝ) * ((d : ℝ) + 1)) / min ρ 1 ^ 2 ≤ ν * n
  · -- main regime
    have hth0 : 4 * C0 * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n := by
      rw [min_eq_left hρ1, ← hN]
      refine le_trans ?_ hth
      rw [div_le_div_iff_of_pos_right (by positivity)]
      have := Real.exp_pos (2 * C0)
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      linarith
    have h1 := lemma1 P S z price u y θstar pmin ψ hn hA1
    have h2 := hL2 P n J d S z price u y θstar pmin ν ρ R hn hR hA1 hA2 hth0 hreg
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have hgr := not_not.1 hcon.1
    have hsc := not_not.1 hcon.2
    apply hω
    set f := negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω) with hf
    have hy : ∀ i, InS (S i) (y i ω) := fun i => by
      rw [hA1.y_eq i ω]; exact mnlDraw_inS _ _ _
    have hkey := sc_min hsc (a := θstar) (b := θhat ω) hθ (hMLE ω).1 (hMLE ω).2
      (differentiable_nll S _ _ _ hy θstar)
    set v := θhat ω - θstar with hv
    set t := Real.sqrt (2 * Real.log M / n) with ht
    have hgv := abs_apply_le (fderiv ℝ f θstar) t hgr v
    have hl1 := l1norm_le_norm v
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have h3 : etaSC J R ν ρ * ‖v‖ ^ 2 ≤ t * (Real.sqrt (J * ((d : ℝ) + 1)) * ‖v‖) :=
      hkey.trans ((neg_le_abs _).trans (hgv.trans (mul_le_mul_of_nonneg_left hl1 ht0)))
    have hηpos : 0 < etaSC J R ν ρ := by
      unfold etaSC cMin
      rw [← hDn]; positivity
    have h4 : ‖v‖ ≤ 1 / etaSC J R ν ρ * (t * Real.sqrt (J * ((d : ℝ) + 1))) := by
      rcases eq_or_lt_of_le (norm_nonneg v) with h0 | h0
      · rw [← h0]; positivity
      · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hηpos]
        refine le_of_mul_le_mul_right ?_ h0
        linarith
    refine h4.trans (le_of_eq ?_)
    have e1 : 1 / etaSC J R ν ρ = 2 * Dn ^ 2 / (Real.exp (-R) * ν * ρ) := by
      unfold etaSC cMin
      rw [← hDn]; field_simp
    rw [e1, ht, ← Real.sqrt_mul (by positivity)]
    congr 2
    ring
  · -- high-dimensional regime: the bound exceeds the diameter of the ball
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := P)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    push Not at hreg
    rw [min_eq_left hρ1, lt_div_iff₀ (by positivity)] at hreg
    have hnbig : Real.exp (2 * C0) ≤ n := by
      rw [div_le_iff₀ (by positivity)] at hth
      have hE := Real.exp_pos (2 * C0)
      have h1 : 4 * Real.exp (2 * C0) * (1 / 2) ≤ 4 * (C0 + Real.exp (2 * C0)) * Real.log N :=
        mul_le_mul (by linarith) hlogN (by norm_num) (by positivity)
      have h2 : ν * ρ ^ 2 ≤ 1 := mul_le_one₀ hν1 (by positivity) (pow_le_one₀ hρ.le hρ1)
      have h3 : (n : ℝ) * (ν * ρ ^ 2) ≤ n := mul_le_of_le_one_right hn'.le h2
      linarith
    have hlogbig : 2 * C0 ≤ Real.log M := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    have hsq : ν * ρ ≤ Real.sqrt (2 * J * ((d : ℝ) + 1) * Real.log M / n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hn']
      have h1 : 4 * C0 * (J * ((d : ℝ) + 1)) ≤ 2 * J * (d + 1) * Real.log M := by
        have : 2 * (J : ℝ) * (d + 1) * (2 * C0) ≤ 2 * J * (d + 1) * Real.log M :=
          mul_le_mul_of_nonneg_left hlogbig (by positivity)
        linarith
      have h2 : (ν * ρ) ^ 2 * n ≤ ν * n * ρ ^ 2 := by
        have : (ν * ρ) ^ 2 * n = ν * (ν * n * ρ ^ 2) := by ring
        rw [this]
        exact mul_le_of_le_one_left (by positivity) hν1
      linarith
    have hnorm : ‖θhat ω - θstar‖ ≤ 2 * R := by
      have h1 := (norm_le_l1norm (θhat ω - θstar)).trans (l1norm_sub_le _ _)
      have h2 := (hMLE ω).1
      linarith
    have hRe : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    calc ‖θhat ω - θstar‖ ≤ 2 * Real.exp R := by linarith
      _ ≤ 2 * Dn ^ 2 / (Real.exp (-R) * ν * ρ) * (ν * ρ) := by
          have e : 2 * Dn ^ 2 / (Real.exp (-R) * ν * ρ) * (ν * ρ) = 2 * Real.exp R * Dn ^ 2 := by
            rw [Real.exp_neg]; field_simp
          rw [e]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDn1)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end PRMAux

namespace PRMAux

lemma prob_diff {J d : ℕ} (θ θ' : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (δ : ℝ) (h : ∀ j, |utility θ z p j - utility θ' z p j| ≤ δ) (j : Fin J) :
    choiceProb θ z S p (some j) - choiceProb θ' z S p (some j) ≤
      2 * δ * choiceProb θ z S p (some j) := by
  by_cases hj : j ∈ S
  swap
  · simp [choiceProb, hj]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h j)
  have hE : ∀ l, Real.exp (-δ) * Real.exp (utility θ z p l) ≤ Real.exp (utility θ' z p l) ∧
      Real.exp (-δ) * Real.exp (utility θ' z p l) ≤ Real.exp (utility θ z p l) := by
    intro l
    have := abs_le.1 (h l)
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith
  set D := 1 + ∑ l ∈ S, Real.exp (utility θ z p l) with hD
  set D' := 1 + ∑ l ∈ S, Real.exp (utility θ' z p l) with hD'
  have hDpos : 0 < D := by positivity
  have hDpos' : 0 < D' := by positivity
  have hDD : Real.exp (-δ) * D' ≤ D := by
    rw [hD, hD', mul_add, mul_one, Finset.mul_sum]
    exact add_le_add (Real.exp_le_one_iff.2 (by linarith)) (Finset.sum_le_sum fun l _ => (hE l).2)
  simp only [choiceProb, hj, if_true]
  rw [← hD, ← hD']
  have key : Real.exp (-(2 * δ)) * (Real.exp (utility θ z p j) / D) ≤
      Real.exp (utility θ' z p j) / D' := by
    have e : Real.exp (-(2 * δ)) = Real.exp (-δ) * Real.exp (-δ) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, ← mul_div_assoc, div_le_div_iff₀ hDpos hDpos']
    calc Real.exp (-δ) * Real.exp (-δ) * Real.exp (utility θ z p j) * D'
        = (Real.exp (-δ) * Real.exp (utility θ z p j)) * (Real.exp (-δ) * D') := by ring
      _ ≤ Real.exp (utility θ' z p j) * D :=
          mul_le_mul (hE j).1 hDD (by positivity) (Real.exp_nonneg _)
  have h2 := Real.add_one_le_exp (-(2 * δ))
  have h3 : 0 ≤ Real.exp (utility θ z p j) / D := by positivity
  nlinarith

lemma revenue_diff {J d : ℕ} (θ θ' : Param J d) (z : Fin d → ℝ) (S : Finset (Fin J))
    (p : Fin J → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ j, |utility θ z p j - utility θ' z p j| ≤ δ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    revenue θ z S p - revenue θ' z S p ≤ 2 * δ := by
  unfold revenue
  rw [← Finset.sum_sub_distrib]
  calc ∑ j ∈ S, (p j * choiceProb θ z S p (some j) - p j * choiceProb θ' z S p (some j))
      ≤ ∑ j ∈ S, 2 * δ * choiceProb θ z S p (some j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub]
        have h0 : 0 ≤ 2 * δ * choiceProb θ z S p (some j) :=
          mul_nonneg (by linarith) (choiceProb_nonneg θ z S p j)
        exact (mul_le_mul_of_nonneg_left (prob_diff θ θ' z S p δ h j) (hp0 j)).trans
          (mul_le_of_le_one_left h0 (hp1 j))
    _ = 2 * δ * ∑ j ∈ S, choiceProb θ z S p (some j) := by rw [Finset.mul_sum]
    _ ≤ 2 * δ := mul_le_of_le_one_right (by linarith) (choiceProb_sum_le θ z S p)

/-- the deterministic passage from the parameter error to the revenue error -/
lemma rev_bound {J d : ℕ} (θ θ' : Param J d) (R ν ρ L pmin : ℝ) (hR : 0 < R) (hν : 0 < ν)
    (hρ : 0 < ρ) (_hL : 0 ≤ L) (hpm : 0 < pmin)
    (h : ‖θ' - θ‖ ≤ 2 * (1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R) ^ 2 /
      (Real.exp (-R) * ν * ρ) * Real.sqrt (2 * J * ((d : ℝ) + 1) * L))
    (S : Finset (Fin J)) (p : Fin J → ℝ) (hp : p ∈ priceBox J pmin) (z : Fin d → ℝ)
    (hz : ∀ k, |z k| ≤ 1) :
    |revenue θ z S p - revenue θ' z S p| ≤
      64 * Real.exp (3 * R) / (2 * ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) * Real.sqrt L := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [this, revenue]
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp0 : ∀ j, 0 ≤ p j := fun j => hpm.le.trans (hp j (Set.mem_univ j)).1
  have hp1 : ∀ j, p j ≤ 1 := fun j => (hp j (Set.mem_univ j)).2
  have hpa : ∀ j, |p j| ≤ 1 := fun j => by rw [abs_of_nonneg (hp0 j)]; exact hp1 j
  set δ := Real.sqrt (J * ((d : ℝ) + 1)) * ‖θ' - θ‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hu : ∀ j, |utility θ' z p j - utility θ z p j| ≤ δ := fun j => by
    rw [← utility_sub]
    exact (abs_utility_le _ hz hpa j).trans (l1norm_le_norm _)
  have hu' : ∀ j, |utility θ z p j - utility θ' z p j| ≤ δ := fun j => by
    rw [abs_sub_comm]; exact hu j
  have h1 := revenue_diff θ θ' z S p δ hδ0 hu' hp0 hp1
  have h2 := revenue_diff θ' θ z S p δ hδ0 hu hp0 hp1
  have h3 : |revenue θ z S p - revenue θ' z S p| ≤ 2 * δ := by
    rw [abs_le]; constructor <;> linarith
  refine h3.trans ?_
  set Dn := 1 + Real.exp (-R) + ((J : ℝ) - 1) * Real.exp R with hDn
  have hDn0 : 0 ≤ Dn := by
    have := mul_nonneg (sub_nonneg.2 hJ') (Real.exp_nonneg R)
    have := Real.exp_pos (-R)
    linarith
  have hDn2 : Dn ≤ 2 * J * Real.exp R := by
    have e1 : 1 ≤ Real.exp R := Real.one_le_exp hR.le
    have e2 : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.2 (by linarith)
    have e3 : Real.exp R ≤ J * Real.exp R := le_mul_of_one_le_left (Real.exp_nonneg _) hJ'
    rw [hDn]; linarith
  have hDnsq : Dn ^ 2 ≤ 4 * (J : ℝ) ^ 2 * Real.exp R ^ 2 :=
    (pow_le_pow_left₀ hDn0 hDn2 2).trans (le_of_eq (by ring))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs : Real.sqrt (2 * J * ((d : ℝ) + 1) * L) =
      Real.sqrt 2 * Real.sqrt (J * ((d : ℝ) + 1)) * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hss : Real.sqrt (J * ((d : ℝ) + 1)) * Real.sqrt (J * ((d : ℝ) + 1)) = J * ((d : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e3R : Real.exp (3 * R) = Real.exp R ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hJ3 : (J : ℝ) ^ 3 ≤ (J : ℝ) ^ 4 := pow_le_pow_right₀ hJ' (by norm_num)
  calc 2 * δ ≤ 2 * (Real.sqrt (J * ((d : ℝ) + 1)) * (2 * Dn ^ 2 / (Real.exp (-R) * ν * ρ) *
        Real.sqrt (2 * J * ((d : ℝ) + 1) * L))) := by
        rw [hδ]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
          (by norm_num)
    _ = 4 * Real.sqrt 2 * Real.exp R / (ν * ρ) * Dn ^ 2 * (J * ((d : ℝ) + 1)) * Real.sqrt L := by
        rw [hs]
        generalize Real.sqrt (J * ((d : ℝ) + 1)) = w at hss
        rw [← hss, Real.exp_neg]; field_simp; ring
    _ ≤ 4 * 2 * Real.exp R / (ν * ρ) * (4 * (J : ℝ) ^ 2 * Real.exp R ^ 2) * (J * ((d : ℝ) + 1)) *
          Real.sqrt L := by gcongr
    _ = 32 * Real.exp R ^ 3 / (ν * ρ) * (J : ℝ) ^ 3 * ((d : ℝ) + 1) * Real.sqrt L := by ring
    _ ≤ 32 * Real.exp R ^ 3 / (ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) * Real.sqrt L := by gcongr
    _ = _ := by rw [e3R]; field_simp; ring

lemma nonneg_log_term (n J d : ℕ) :
    0 ≤ Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n := by
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  have : 2 * (n : ℝ) * J * ((d : ℝ) + 1) = ((2 * n * J * (d + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  exact Real.log_natCast_nonneg _

lemma proposition1 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (θhat : Ω → Param J d) (pmin ν ρ : ℝ),
      0 < n →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      l1norm θstar ≤ R →
      (∀ ω, IsConstrainedMLE R
        (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω)) (θhat ω)) →
      4 * Cψ * Real.log n / (ν * min ρ 1 ^ 2) ≤ n →
      P {ω | ¬ ∀ Sa : Finset (Fin J), ∀ p ∈ priceBox J pmin, ∀ zz : Fin d → ℝ,
          (∀ k, |zz k| ≤ 1) →
          |revenue θstar zz Sa p - revenue (θhat ω) zz Sa p| ≤
            C / (2 * ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
              Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
        ≤ ENNReal.ofReal (1 / n + 2 * J / (ν * n)) := by
  intro ψ hψ
  obtain ⟨C0, hC0, hT⟩ := theorem1 ψ hψ
  refine ⟨C0, hC0, fun R hR => ⟨64 * Real.exp (3 * R), by positivity, ?_⟩⟩
  intro Ω _ P _ n J d S z price u y θstar θhat pmin ν ρ hn hA1 hA2 hθ hMLE hth
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν := hA2.nu_pos
  have hρ := hA2.rho_pos
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := P)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro Sa p _ zz _
    have : Sa = ∅ := Finset.eq_empty_of_isEmpty Sa
    simp [this, revenue]
  have hν1 : ν ≤ 1 := by
    have h1 := hA2.offered_ge ⟨0, hJ⟩
    have h2 : ((offered S ⟨0, hJ⟩).card : ℝ) ≤ n := by
      have := Finset.card_le_univ (offered S ⟨0, hJ⟩)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    by_contra h
    push Not at h
    nlinarith
  have hth' : 4 * C0 * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n := by
    refine le_trans ?_ hth
    have hμ : 0 < min ρ 1 := lt_min hρ one_pos
    rw [div_le_div_iff_of_pos_right (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (by positivity) (mul_le_of_le_one_left hn'.le hν1)
  refine le_trans (measure_mono ?_) (hT R hR P n J d S z price u y θstar θhat pmin ν ρ hn hA1 hA2
    hθ hMLE hth')
  intro ω hω hgood
  apply hω
  intro Sa p hp zz hzz
  rw [mul_div_assoc (2 * (J : ℝ) * ((d : ℝ) + 1))] at hgood
  exact rev_bound θstar (θhat ω) R ν ρ _ pmin hR hν hρ (nonneg_log_term n J d) hA1.pmin_pos
    hgood Sa p hp zz hzz

lemma theorem2 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (θhat : Ω → Param J d) (pmin ν ρ : ℝ) (𝒮 : Set (Finset (Fin J))),
      0 < n →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      l1norm θstar ≤ R →
      (∀ ω, IsConstrainedMLE R
        (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω)) (θhat ω)) →
      4 * Cψ * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n →
      P {ω | ¬ ∀ zz : Fin d → ℝ, (∀ k, |zz k| ≤ 1) →
          ∀ (Sstar : Finset (Fin J)) (pstar : Fin J → ℝ) (Shat : Finset (Fin J))
            (phat : Fin J → ℝ),
            IsOracleDecision 𝒮 pmin θstar zz Sstar pstar →
            IsOracleDecision 𝒮 pmin (θhat ω) zz Shat phat →
            revenue θstar zz Sstar pstar - revenue θstar zz Shat phat ≤
              C / (ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
                Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
        ≤ ENNReal.ofReal (1 / n + 2 * J / (ν * n)) := by
  intro ψ hψ
  obtain ⟨C0, hC0, hT⟩ := theorem1 ψ hψ
  refine ⟨C0, hC0, fun R hR => ⟨64 * Real.exp (3 * R), by positivity, ?_⟩⟩
  intro Ω _ P _ n J d S z price u y θstar θhat pmin ν ρ 𝒮 hn hA1 hA2 hθ hMLE hth
  have hν := hA2.nu_pos
  have hρ := hA2.rho_pos
  refine le_trans (measure_mono ?_) (hT R hR P n J d S z price u y θstar θhat pmin ν ρ hn hA1 hA2
    hθ hMLE hth)
  intro ω hω hgood
  apply hω
  intro zz hzz Sstar pstar Shat phat hstar hhat
  rw [mul_div_assoc (2 * (J : ℝ) * ((d : ℝ) + 1))] at hgood
  have hb := fun Sa p hp => rev_bound θstar (θhat ω) R ν ρ _ pmin hR hν hρ
    (nonneg_log_term n J d) hA1.pmin_pos hgood Sa p hp zz hzz
  have h1 := (abs_le.1 (hb Sstar pstar hstar.2.1)).2
  have h2 := (abs_le.1 (hb Shat phat hhat.2.1)).1
  have h3 := hhat.2.2 Sstar hstar.1 pstar hstar.2.1
  have e : 64 * Real.exp (3 * R) / (ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
      Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n) =
      2 * (64 * Real.exp (3 * R) / (2 * ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
      Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)) := by
    field_simp
  rw [e]
  linarith

end PRMAux

theorem solution : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (θhat : Ω → Param J d) (pmin ν ρ : ℝ),
      0 < n →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      l1norm θstar ≤ R →
      (∀ ω, IsConstrainedMLE R
        (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω)) (θhat ω)) →
      4 * Cψ * Real.log n / (ν * min ρ 1 ^ 2) ≤ n →
      P {ω | ¬ ∀ Sa : Finset (Fin J), ∀ p ∈ priceBox J pmin, ∀ zz : Fin d → ℝ,
          (∀ k, |zz k| ≤ 1) →
          |revenue θstar zz Sa p - revenue (θhat ω) zz Sa p| ≤
            C / (2 * ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
              Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
        ≤ ENNReal.ofReal (1 / n + 2 * J / (ν * n)) :=
  PRMAux.proposition1
