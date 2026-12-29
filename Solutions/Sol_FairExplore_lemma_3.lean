import Mathlib
import Definitions.Def_FairExplore_KArmed

open MeasureTheory ProbabilityTheory

namespace L3

open FairExplore

section path
variable {γ α : Type*} [DecidableEq α]

theorem hist_arms_succ (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) :
    (hist π ω (t+1)).arms = Fin.snoc (α := fun _ => α) (hist π ω t).arms (arm π ω t) := rfl

theorem hist_groups_succ (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) :
    (hist π ω (t+1)).groups = Fin.snoc (α := fun _ => γ) (hist π ω t).groups (ω.1 t) := rfl

theorem hist_rewards_succ (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) :
    (hist π ω (t+1)).rewards = Fin.snoc (α := fun _ => ℝ) (hist π ω t).rewards
      (ω.2.1 (arm π ω t) ((hist π ω t).count (arm π ω t))) := rfl

theorem count_succ (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) (b : α) :
    (hist π ω (t+1)).count b = (hist π ω t).count b + if arm π ω t = b then 1 else 0 := by
  unfold History.count
  rw [hist_arms_succ, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem rsum_succ (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) (b : α) :
    ∑ i ∈ Finset.univ.filter (fun i => (hist π ω (t+1)).arms i = b), (hist π ω (t+1)).rewards i =
    ∑ i ∈ Finset.univ.filter (fun i => (hist π ω t).arms i = b), (hist π ω t).rewards i +
      if arm π ω t = b then ω.2.1 b ((hist π ω t).count b) else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, hist_arms_succ, hist_rewards_succ,
    Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  split_ifs with h
  · subst h; rfl
  · rfl

theorem rsum_eq (π : Policy γ α) (ω : Outcome γ α) (b : α) : ∀ t : ℕ,
    ∑ i ∈ Finset.univ.filter (fun i => (hist π ω t).arms i = b), (hist π ω t).rewards i =
    ∑ k ∈ Finset.range ((hist π ω t).count b), ω.2.1 b k
  | 0 => by simp [History.count]
  | t+1 => by
    rw [rsum_succ, count_succ, rsum_eq π ω b t]
    split_ifs with h
    · rw [Finset.sum_range_succ]
    · simp

theorem mean_eq (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) (b : α) :
    (hist π ω t).mean b = if (hist π ω t).count b = 0 then 0 else
      (∑ k ∈ Finset.range ((hist π ω t).count b), ω.2.1 b k) / ((hist π ω t).count b : ℝ) := by
  unfold History.mean
  rw [rsum_eq]

theorem count_le (π : Policy γ α) (ω : Outcome γ α) (t : ℕ) (b : α) :
    (hist π ω t).count b ≤ t := by
  unfold History.count
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_mono (π : Policy γ α) (ω : Outcome γ α) (b : α) {s s' : ℕ} (h : s ≤ s') :
    (hist π ω s).count b ≤ (hist π ω s').count b := by
  induction s', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [count_succ]; omega

theorem count_lt (π : Policy γ α) (ω : Outcome γ α) (b : α) {s s' : ℕ} (hs : arm π ω s = b)
    (h : s < s') : (hist π ω s).count b < (hist π ω s').count b := by
  have h1 := count_succ π ω s b
  rw [if_pos hs] at h1
  have h2 := count_mono π ω b (show s + 1 ≤ s' from h)
  omega

theorem card_le (π : Policy γ α) (ω : Outcome γ α) (a : α) (L U : ℝ) (T : ℕ) :
    ((Finset.range T).filter (fun s => arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U)).card ≤
    ((Finset.range T).filter (fun n => n = 0 ∨
      (∑ k ∈ Finset.range n, ω.2.1 a k) / (n : ℝ) ∉ Set.Icc L U)).card := by
  apply Finset.card_le_card_of_injOn (fun s => (hist π ω s).count a)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hs ⊢
    obtain ⟨hsT, -, hm⟩ := hs
    refine ⟨lt_of_le_of_lt (count_le π ω s a) hsT, ?_⟩
    rw [mean_eq] at hm
    by_cases h0 : (hist π ω s).count a = 0
    · exact Or.inl h0
    · right
      rw [if_neg h0] at hm
      exact hm
  · intro s hs s' hs' heq
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hs hs'
    have heq' : (hist π ω s).count a = (hist π ω s').count a := heq
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd heq' (ne_of_lt (count_lt π ω a hs.2.1 h))
    · exact h
    · exact absurd heq'.symm (ne_of_lt (count_lt π ω a hs'.2.1 h))

end path

theorem mset_of_local {Ω β : Type*} [MeasurableSpace Ω] [Countable β] (h : Ω → β)
    (hh : ∀ b, MeasurableSet {ω | h ω = b}) (S : Set Ω) (S' : β → Set Ω)
    (hS' : ∀ b, MeasurableSet (S' b)) (heq : ∀ ω, ω ∈ S ↔ ω ∈ S' (h ω)) : MeasurableSet S := by
  have : S = ⋃ b, {ω | h ω = b} ∩ S' b := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hω; exact ⟨h ω, rfl, (heq ω).1 hω⟩
    · rintro ⟨b, rfl, hb⟩; exact (heq ω).2 hb
  rw [this]
  exact MeasurableSet.iUnion fun b => (hh b).inter (hS' b)

theorem meas_of_local {Ω β : Type*} [MeasurableSpace Ω] [Countable β] (h : Ω → β)
    (hh : ∀ b, MeasurableSet {ω | h ω = b}) (f : Ω → ℝ) (F : β → Ω → ℝ)
    (hF : ∀ b, Measurable (F b)) (heq : ∀ ω, f ω = F (h ω) ω) : Measurable f := by
  intro s hs
  exact mset_of_local h hh _ (fun b => F b ⁻¹' s) (fun b => hF b hs)
    (fun ω => by simp only [Set.mem_preimage, heq])

theorem snoc_eq_iff {β : Type*} {t : ℕ} (f : Fin t → β) (x : β) (g : Fin (t+1) → β) :
    Fin.snoc (α := fun _ => β) f x = g ↔ f = Fin.init g ∧ x = g (Fin.last t) := by
  constructor
  · rintro rfl; simp [Fin.init_snoc, Fin.snoc_last]
  · rintro ⟨rfl, rfl⟩; exact Fin.snoc_init_self g

section meas
variable {γ α : Type*} [Fintype γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
  [Fintype α] [DecidableEq α]

theorem meas_g (t : ℕ) (g : γ) : MeasurableSet {ω : Outcome γ α | ω.1 t = g} := by
  have hm : Measurable (fun ω : Outcome γ α => ω.1 t) := (measurable_pi_apply t).comp measurable_fst
  exact hm (MeasurableSet.of_discrete (s := ({g} : Set γ)))

theorem arm_meas (π : Policy γ α) (hπM : IsMeasurablePolicy π) (t : ℕ)
    (h1 : ∀ p : (Fin t → γ) × (Fin t → α),
      MeasurableSet {ω : Outcome γ α | ((hist π ω t).groups, (hist π ω t).arms) = p})
    (h2 : Measurable (fun ω : Outcome γ α => (hist π ω t).rewards)) (b : α) :
    MeasurableSet {ω : Outcome γ α | arm π ω t = b} := by
  apply mset_of_local (fun ω : Outcome γ α => (((hist π ω t).groups, (hist π ω t).arms), ω.1 t))
    _ _ (fun q => (fun ω : Outcome γ α => ((hist π ω t).rewards, ω.2.2 t)) ⁻¹'
      {x | π t q.1.1 q.1.2 x.1 q.2 x.2 = b})
  · intro q
    exact (h2.prodMk ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))
      (hπM t q.1.1 q.1.2 q.2 b)
  · intro ω; exact Iff.rfl
  · intro q
    have : {ω : Outcome γ α | (((hist π ω t).groups, (hist π ω t).arms), ω.1 t) = q} =
        {ω | ((hist π ω t).groups, (hist π ω t).arms) = q.1} ∩ {ω | ω.1 t = q.2} := by
      ext ω
      obtain ⟨q1, q2⟩ := q
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.mk.injEq]
    rw [this]
    exact (h1 q.1).inter (meas_g t q.2)

theorem meas_hist (π : Policy γ α) (hπM : IsMeasurablePolicy π) : ∀ t : ℕ,
    (∀ p : (Fin t → γ) × (Fin t → α),
      MeasurableSet {ω : Outcome γ α | ((hist π ω t).groups, (hist π ω t).arms) = p}) ∧
    Measurable (fun ω : Outcome γ α => (hist π ω t).rewards)
  | 0 => by
    refine ⟨fun p => ?_, measurable_const⟩
    convert MeasurableSet.univ
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  | t+1 => by
    obtain ⟨h1, h2⟩ := meas_hist π hπM t
    have harm := arm_meas π hπM t h1 h2
    refine ⟨fun p => ?_, ?_⟩
    · obtain ⟨p1, p2⟩ := p
      have : {ω : Outcome γ α | ((hist π ω (t+1)).groups, (hist π ω (t+1)).arms) = (p1, p2)} =
          {ω | ((hist π ω t).groups, (hist π ω t).arms) = (Fin.init p1, Fin.init p2)} ∩
          {ω | ω.1 t = p1 (Fin.last t)} ∩ {ω | arm π ω t = p2 (Fin.last t)} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hist_groups_succ, hist_arms_succ,
          Prod.mk.injEq, snoc_eq_iff]
        tauto
      rw [this]
      exact ((h1 _).inter (meas_g t _)).inter (harm _)
    · show Measurable (fun ω : Outcome γ α => Fin.snoc (α := fun _ => ℝ) (hist π ω t).rewards
        (ω.2.1 (arm π ω t) ((hist π ω t).count (arm π ω t))))
      rw [measurable_pi_iff]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        apply meas_of_local (fun ω : Outcome γ α =>
            (((hist π ω t).groups, (hist π ω t).arms), arm π ω t)) _ _
          (fun q ω => ω.2.1 q.2 ((Finset.univ.filter fun i => q.1.2 i = q.2).card))
        · intro q
          exact (measurable_pi_apply _).comp
            ((measurable_pi_apply q.2).comp (measurable_fst.comp measurable_snd))
        · intro ω; rfl
        · intro q
          have : {ω : Outcome γ α |
              (((hist π ω t).groups, (hist π ω t).arms), arm π ω t) = q} =
              {ω | ((hist π ω t).groups, (hist π ω t).arms) = q.1} ∩ {ω | arm π ω t = q.2} := by
            ext ω
            obtain ⟨q1, q2⟩ := q
            simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.mk.injEq]
          rw [this]
          exact (h1 q.1).inter (harm q.2)
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_iff.mp h2) j

theorem E_meas (π : Policy γ α) (hπM : IsMeasurablePolicy π) (s : ℕ) (a : α) (L U : ℝ) :
    MeasurableSet {ω : Outcome γ α | arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U} := by
  obtain ⟨h1, h2⟩ := meas_hist π hπM s
  have hm : Measurable (fun ω : Outcome γ α => (hist π ω s).mean a) := by
    apply meas_of_local (fun ω : Outcome γ α => ((hist π ω s).groups, (hist π ω s).arms)) h1 _
      (fun p ω => if (Finset.univ.filter fun i => p.2 i = a).card = 0 then 0 else
        (∑ i ∈ Finset.univ.filter (fun i => p.2 i = a), (hist π ω s).rewards i) /
          ((Finset.univ.filter fun i => p.2 i = a).card : ℝ))
    · intro p
      by_cases hc : (Finset.univ.filter fun i => p.2 i = a).card = 0
      · simp only [hc, ↓reduceIte]
        exact measurable_const
      · simp only [hc, ↓reduceIte]
        exact (Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp h2) i).div_const _
    · intro ω; rfl
  show MeasurableSet ({ω : Outcome γ α | arm π ω s = a} ∩
    (fun ω : Outcome γ α => (hist π ω s).mean a) ⁻¹' (Set.Icc L U)ᶜ)
  exact (arm_meas π hπM s h1 h2 a).inter (hm measurableSet_Icc.compl)

end meas


open FairExplore
open scoped NNReal ENNReal

theorem subG_gauss (m : ℝ) : HasSubgaussianMGF (fun x : ℝ => x - m) 1 (gaussianReal m 1) := by
  have hmap : (gaussianReal m 1).map (fun x => x - m) = gaussianReal 0 1 := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [← HasSubgaussianMGF.id_map_iff (by fun_prop), hmap]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · exact integrable_exp_mul_gaussianReal t
  · rw [mgf_id_gaussianReal]
    simp

theorem tail_gen (m : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hs : HasSubgaussianMGF f 1 (gaussianReal m 1)) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi (fun _ : ℕ => gaussianReal m 1)).real
      {x | ε ≤ ∑ k ∈ Finset.range n, f (x k)} ≤ Real.exp (-ε ^ 2 / (2 * n)) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal m 1) (X := fun _ => f)
    (fun _ => hf)
  have := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (c := 1) (n := n) (fun i _ => by
    have hs' : HasSubgaussianMGF f 1
        ((Measure.infinitePi fun _ : ℕ => gaussianReal m 1).map (fun ω : ℕ → ℝ => ω i)) := by
      rw [Measure.infinitePi_map_eval]; exact hs
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable hs') hε
  simpa using this

theorem dev_subset (m L U ε0 : ℝ) (hL : L ≤ m - ε0) (hU : m + ε0 ≤ U) (n : ℕ) (hn : n ≠ 0) :
    {x : ℕ → ℝ | (∑ k ∈ Finset.range n, x k) / n ∉ Set.Icc L U} ⊆
      {x | n * ε0 ≤ ∑ k ∈ Finset.range n, (x k - m)} ∪
      {x | n * ε0 ≤ ∑ k ∈ Finset.range n, -(x k - m)} := by
  intro x hx
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hx
  simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases hx with h | h
  · right
    rw [div_lt_iff₀ hnpos] at h
    nlinarith
  · left
    rw [lt_div_iff₀ hnpos] at h
    nlinarith

theorem dev_bound (m L U ε0 : ℝ) (hε0 : 0 < ε0) (hL : L ≤ m - ε0) (hU : m + ε0 ≤ U) (n : ℕ)
    (hn : n ≠ 0) :
    (Measure.infinitePi (fun _ : ℕ => gaussianReal m 1)).real
      {x : ℕ → ℝ | (∑ k ∈ Finset.range n, x k) / n ∉ Set.Icc L U} ≤
      2 * Real.exp (-(ε0 ^ 2 / 2)) ^ n := by
  set ρ := Measure.infinitePi (fun _ : ℕ => gaussianReal m 1)
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1 := tail_gen m (fun x => x - m) (by fun_prop) (subG_gauss m) n
    (ε := n * ε0) (by positivity)
  have h2 := tail_gen m (fun x => -(x - m)) (by fun_prop) (subG_gauss m).neg n
    (ε := n * ε0) (by positivity)
  have hexp : Real.exp (-(n * ε0) ^ 2 / (2 * n)) = Real.exp (-(ε0 ^ 2 / 2)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hexp] at h1 h2
  calc ρ.real {x : ℕ → ℝ | (∑ k ∈ Finset.range n, x k) / n ∉ Set.Icc L U}
      ≤ ρ.real ({x | n * ε0 ≤ ∑ k ∈ Finset.range n, (x k - m)} ∪
          {x | n * ε0 ≤ ∑ k ∈ Finset.range n, -(x k - m)}) :=
        measureReal_mono (dev_subset m L U ε0 hL hU n hn)
    _ ≤ ρ.real {x | n * ε0 ≤ ∑ k ∈ Finset.range n, (x k - m)} +
          ρ.real {x | n * ε0 ≤ ∑ k ∈ Finset.range n, -(x k - m)} := measureReal_union_le _ _
    _ ≤ _ := by linarith

section prob
variable {γ α : Type*} [Fintype γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
  [Fintype α] [DecidableEq α]

theorem law_prob (S : GroupedStructure γ α) (ν : α → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] : IsProbabilityMeasure (law S ν) := by
  unfold law; infer_instance

theorem law_marg (S : GroupedStructure γ α) (ν : α → Measure ℝ)
    [∀ a, IsProbabilityMeasure (ν a)] (a : α) :
    (law S ν).map (fun ω : Outcome γ α => ω.2.1 a) =
      Measure.infinitePi (fun _ : ℕ => ν a) := by
  have e : (fun ω : Outcome γ α => ω.2.1 a) =
      (fun x : α → ℕ → ℝ => x a) ∘ Prod.fst ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply a) (measurable_fst.comp measurable_snd),
    ← Measure.map_map measurable_fst measurable_snd]
  unfold law
  rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul,
    Measure.infinitePi_map_eval]

end prob

section main
variable {γ α : Type*} [Fintype γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ]
  [Fintype α] [DecidableEq α]

abbrev Eset (π : Policy γ α) (a : α) (L U : ℝ) (s : ℕ) : Set (Outcome γ α) :=
  {ω | arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U}

abbrev Gset (a : α) (L U : ℝ) (n : ℕ) : Set (Outcome γ α) :=
  {ω | n = 0 ∨ (∑ k ∈ Finset.range n, ω.2.1 a k) / (n : ℝ) ∉ Set.Icc L U}

theorem G_meas (a : α) (L U : ℝ) (n : ℕ) : MeasurableSet (Gset (γ := γ) a L U n) := by
  have hY : Measurable (fun ω : Outcome γ α => (∑ k ∈ Finset.range n, ω.2.1 a k) / (n : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).comp
      ((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd))
  show MeasurableSet ({ω : Outcome γ α | n = 0} ∪
    (fun ω : Outcome γ α => (∑ k ∈ Finset.range n, ω.2.1 a k) / (n : ℝ)) ⁻¹' (Set.Icc L U)ᶜ)
  exact (MeasurableSet.const _).union (hY measurableSet_Icc.compl)

theorem main_bound (S : GroupedStructure γ α) (θ : α → ℝ) (π : Policy γ α)
    (hπM : IsMeasurablePolicy π) (a : α) (L U : ℝ) (hL : L < θ a) (hU : θ a < U) (T : ℕ) :
    ∑ s ∈ Finset.range T,
      (law S (gaussLaw θ) {ω | arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U}).toReal ≤
      2 / (1 - Real.exp (-((min (θ a - L) (U - θ a)) ^ 2 / 2))) := by
  haveI : IsProbabilityMeasure (law S (gaussLaw θ)) := law_prob S (gaussLaw θ)
  obtain ⟨ε0, hε0def⟩ : ∃ e : ℝ, e = min (θ a - L) (U - θ a) := ⟨_, rfl⟩
  rw [← hε0def]
  have hε0 : 0 < ε0 := by rw [hε0def]; exact lt_min (by linarith) (by linarith)
  have hL' : L ≤ θ a - ε0 := by
    have := min_le_left (θ a - L) (U - θ a); rw [← hε0def] at this; linarith
  have hU' : θ a + ε0 ≤ U := by
    have := min_le_right (θ a - L) (U - θ a); rw [← hε0def] at this; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-(ε0 ^ 2 / 2)) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have hsq := sq_pos_of_pos hε0
    have h1 : Real.exp (-(ε0 ^ 2 / 2)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at h1
    rw [hr]; exact h1
  have hE : ∀ s, MeasurableSet (Eset π a L U s) := fun s => E_meas π hπM s a L U
  have hG : ∀ n, MeasurableSet (Gset (γ := γ) a L U n) := fun n => G_meas a L U n
  have key : ∑ s ∈ Finset.range T, law S (gaussLaw θ) (Eset π a L U s) ≤
      ∑ n ∈ Finset.range T, law S (gaussLaw θ) (Gset (γ := γ) a L U n) := by
    classical
    rw [Finset.sum_congr rfl (fun s _ => (lintegral_indicator_one (μ := law S (gaussLaw θ))
        (hE s)).symm),
      Finset.sum_congr rfl (fun n _ => (lintegral_indicator_one (μ := law S (gaussLaw θ))
        (hG n)).symm)]
    rw [← lintegral_finset_sum (f := fun s ω => (Eset π a L U s).indicator 1 ω) _
        (fun s _ => measurable_one.indicator (hE s)),
      ← lintegral_finset_sum (f := fun n ω => (Gset (γ := γ) a L U n).indicator 1 ω) _
        (fun n _ => measurable_one.indicator (hG n))]
    apply lintegral_mono
    intro ω
    simp only [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole, Finset.sum_boole]
    exact Nat.cast_le.mpr (by convert card_le π ω a L U T <;> exact Iff.rfl)
  have hfinE : ∀ s ∈ Finset.range T, law S (gaussLaw θ) (Eset π a L U s) ≠ ⊤ :=
    fun s _ => measure_ne_top _ _
  have hfinG : ∀ n ∈ Finset.range T, law S (gaussLaw θ) (Gset (γ := γ) a L U n) ≠ ⊤ :=
    fun n _ => measure_ne_top _ _
  have hreal : ∑ s ∈ Finset.range T, (law S (gaussLaw θ) (Eset π a L U s)).toReal ≤
      ∑ n ∈ Finset.range T, (law S (gaussLaw θ) (Gset (γ := γ) a L U n)).toReal := by
    rw [← ENNReal.toReal_sum hfinE, ← ENNReal.toReal_sum hfinG]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfinG) key
  have hYm : Measurable (fun ω : Outcome γ α => ω.2.1 a) :=
    (measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)
  have hn_bound : ∀ n, (law S (gaussLaw θ) (Gset (γ := γ) a L U n)).toReal ≤ 2 * r ^ n := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h1 : (law S (gaussLaw θ) (Gset (γ := γ) a L U 0)).toReal ≤ 1 := by
        have := prob_le_one (μ := law S (gaussLaw θ)) (s := Gset (γ := γ) a L U 0)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
      simp only [pow_zero, mul_one]
      linarith
    · have hset : Gset (γ := γ) a L U n = (fun ω : Outcome γ α => ω.2.1 a) ⁻¹'
          {x : ℕ → ℝ | (∑ k ∈ Finset.range n, x k) / (n : ℝ) ∉ Set.Icc L U} := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_preimage, hn, false_or]
      have hmeasF : MeasurableSet
          {x : ℕ → ℝ | (∑ k ∈ Finset.range n, x k) / (n : ℝ) ∉ Set.Icc L U} := by
        have : Measurable (fun x : ℕ → ℝ => (∑ k ∈ Finset.range n, x k) / (n : ℝ)) :=
          (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).div_const _
        exact this measurableSet_Icc.compl
      rw [hset, ← Measure.map_apply hYm hmeasF, law_marg, hr]
      exact dev_bound (θ a) L U ε0 hε0 hL' hU' n hn
  show ∑ s ∈ Finset.range T, (law S (gaussLaw θ) (Eset π a L U s)).toReal ≤ 2 / (1 - r)
  calc ∑ s ∈ Finset.range T, (law S (gaussLaw θ) (Eset π a L U s)).toReal
      ≤ ∑ n ∈ Finset.range T, (law S (gaussLaw θ) (Gset (γ := γ) a L U n)).toReal := hreal
    _ ≤ ∑ n ∈ Finset.range T, 2 * r ^ n := Finset.sum_le_sum fun n _ => hn_bound n
    _ = 2 * ∑ n ∈ Finset.range T, r ^ n := by rw [Finset.mul_sum]
    _ ≤ 2 * (1 / (1 - r)) := by
        gcongr
        rw [le_div_iff₀ (sub_pos.mpr hr1)]
        have := geom_sum_mul_neg r T
        nlinarith [pow_nonneg hr0 T]
    _ = 2 / (1 - r) := by ring

end main

end L3

open FairExplore in
theorem solution {γ α : Type*} [Fintype γ] [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [DecidableEq γ]
    [Fintype α] [DecidableEq α]
    (S : GroupedStructure γ α) (θ : α → ℝ) (hθ : InKClass θ)
    (π : Policy γ α) (hπA : IsAdmissible S.A π) (hπM : IsMeasurablePolicy π)
    (g : γ) (a : α) (ha : a ∈ S.A g) (L U : ℝ) (hL : L < θ a) (hU : θ a < U) :
    ∃ C T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T →
      ∑ s ∈ Finset.range T,
          (law S (gaussLaw θ) {ω | arm π ω s = a ∧ (hist π ω s).mean a ∉ Set.Icc L U}).toReal ≤ C :=
  ⟨_, 0, fun T _ => L3.main_bound S θ π hπM a L U hL hU T⟩
