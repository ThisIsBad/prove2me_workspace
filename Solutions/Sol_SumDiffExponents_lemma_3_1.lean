import Mathlib
import Definitions.Def_SumDiffExponents_GraphSums
import Definitions.Def_SumDiffExponents_Entropy
import Definitions.Def_SumDiffExponents_InjectivePair
open MeasureTheory

namespace SumDiffExponents.L31

open SumDiffExponents

section General
variable {Ω : Type*} [MeasurableSpace Ω]

lemma fv_comp {β γ : Type*} {W : Ω → β} (hW : IsFinitelyValued W) (ψ : β → γ) :
    IsFinitelyValued (fun ω => ψ (W ω)) := by
  classical
  refine ⟨(hW.1.image ψ).subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩
    exact ⟨W ω, ⟨ω, rfl⟩, rfl⟩
  · intro t
    have h : (fun ω => ψ (W ω)) ⁻¹' {t} =
        ⋃ w ∈ hW.1.toFinset.filter (fun w => ψ w = t), W ⁻¹' {w} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Set.Finite.mem_toFinset, exists_prop]
      constructor
      · intro h; exact ⟨W ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
      · rintro ⟨w, ⟨_, hw⟩, hω⟩; rw [hω]; exact hw
    rw [h]
    exact Finset.measurableSet_biUnion _ (fun w _ => hW.2 w)

lemma fv_pair {β γ : Type*} {X : Ω → β} {Y : Ω → γ} (hX : IsFinitelyValued X)
    (hY : IsFinitelyValued Y) : IsFinitelyValued (fun ω => (X ω, Y ω)) := by
  refine ⟨(hX.1.prod hY.1).subset ?_, ?_⟩
  · rintro _ ⟨ω, rfl⟩; exact ⟨⟨ω, rfl⟩, ⟨ω, rfl⟩⟩
  · rintro ⟨a, b⟩
    have : (fun ω => (X ω, Y ω)) ⁻¹' {(a, b)} = X ⁻¹' {a} ∩ Y ⁻¹' {b} := by
      ext ω; simp [Prod.ext_iff]
    rw [this]; exact (hX.2 a).inter (hY.2 b)

lemma entropy_eq_sum (μ : Measure Ω) {β : Type*} (X : Ω → β) (T : Finset β)
    (hT : ∀ ω, X ω ∈ T) :
    entropy μ X = ∑ t ∈ T, Real.negMulLog (μ.real (X ⁻¹' {t})) := by
  unfold entropy
  apply finsum_eq_sum_of_support_subset
  intro t ht
  by_contra hn
  have h0 : X ⁻¹' {t} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h; exact hn (Finset.mem_coe.2 (h ▸ hT ω))
  exact (Function.mem_support.1 ht) (by simp [h0])

lemma real_preimage_comp (μ : Measure Ω) [IsFiniteMeasure μ] {β γ : Type*} [DecidableEq γ]
    {W : Ω → β} (hW : IsFinitelyValued W) (ψ : β → γ) (t : γ) :
    μ.real ((fun ω => ψ (W ω)) ⁻¹' {t}) =
      ∑ w ∈ hW.1.toFinset, if ψ w = t then μ.real (W ⁻¹' {w}) else 0 := by
  rw [← Finset.sum_filter]
  have h : (fun ω => ψ (W ω)) ⁻¹' {t} =
      ⋃ w ∈ hW.1.toFinset.filter (fun w => ψ w = t), W ⁻¹' {w} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Set.Finite.mem_toFinset, exists_prop]
    constructor
    · intro h; exact ⟨W ω, ⟨⟨ω, rfl⟩, h⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, hω⟩; rw [hω]; exact hw
  rw [h, measureReal_biUnion_finset]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 (fun ω h1 h2 => hab ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  · intro w _; exact hW.2 w

lemma entropy_bridge (μ : Measure Ω) [IsFiniteMeasure μ] {β γ : Type*} [DecidableEq γ]
    {W : Ω → β} (hW : IsFinitelyValued W) (ψ : β → γ) (U : Finset γ)
    (hU : ∀ w ∈ hW.1.toFinset, ψ w ∈ U) :
    entropy μ (fun ω => ψ (W ω)) =
      ∑ t ∈ U, Real.negMulLog
        (∑ w ∈ hW.1.toFinset, if ψ w = t then μ.real (W ⁻¹' {w}) else 0) := by
  rw [entropy_eq_sum μ _ U (fun ω => hU _ (hW.1.mem_toFinset.2 ⟨ω, rfl⟩))]
  exact Finset.sum_congr rfl (fun t _ => by rw [real_preimage_comp μ hW ψ t])

lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  simp only [Real.negMulLog]
  have h1 : a * Real.log a ≤ a * Real.log (a + b) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha
  have h2 : b * Real.log b ≤ b * Real.log (a + b) := by
    rcases hb.eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) hb
  nlinarith

lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, Real.negMulLog (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h1 : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have h2 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have key := negMulLog_add_le h1 h2
    linarith

lemma entropy_comp_le (μ : Measure Ω) [IsFiniteMeasure μ] {β γ : Type*} [DecidableEq γ]
    {V : Ω → β} (hV : IsFinitelyValued V) (f : β → γ) :
    entropy μ (fun ω => f (V ω)) ≤ entropy μ V := by
  have hmem : ∀ ω, V ω ∈ hV.1.toFinset := fun ω => hV.1.mem_toFinset.2 ⟨ω, rfl⟩
  rw [entropy_bridge μ hV f (hV.1.toFinset.image f) (fun w hw => Finset.mem_image_of_mem f hw),
    entropy_eq_sum μ V hV.1.toFinset hmem]
  calc ∑ t ∈ hV.1.toFinset.image f,
        Real.negMulLog (∑ w ∈ hV.1.toFinset, if f w = t then μ.real (V ⁻¹' {w}) else 0)
      ≤ ∑ t ∈ hV.1.toFinset.image f, ∑ w ∈ hV.1.toFinset.filter (fun w => f w = t),
          Real.negMulLog (μ.real (V ⁻¹' {w})) := by
        apply Finset.sum_le_sum; intro t _
        rw [← Finset.sum_filter]
        exact negMulLog_sum_le _ _ (fun i _ => measureReal_nonneg)
    _ = ∑ w ∈ hV.1.toFinset, Real.negMulLog (μ.real (V ⁻¹' {w})) :=
        Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem f hw) _

lemma sum_real_preimage (μ : Measure Ω) [IsProbabilityMeasure μ] {β : Type*} (X : Ω → β)
    (hX : ∀ s, MeasurableSet (X ⁻¹' {s})) (T : Finset β) (hT : ∀ ω, X ω ∈ T) :
    ∑ t ∈ T, μ.real (X ⁻¹' {t}) = 1 := by
  rw [← measureReal_biUnion_finset]
  · have : (⋃ t ∈ T, X ⁻¹' {t}) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true, exists_prop]
      exact ⟨X ω, hT ω, rfl⟩
    rw [this, probReal_univ]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 (fun ω h1 h2 => hab ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  · intro t _; exact hX t

lemma entropy_le_log_card (μ : Measure Ω) [IsProbabilityMeasure μ] {β : Type*} (X : Ω → β)
    (hX : ∀ s, MeasurableSet (X ⁻¹' {s})) (T : Finset β) (hT : ∀ ω, X ω ∈ T)
    (hne : T.Nonempty) : entropy μ X ≤ Real.log T.card := by
  rw [entropy_eq_sum μ X T hT]
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have h1 : ∑ t ∈ T, (fun _ => ((T.card : ℝ))⁻¹) t = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have J := Real.concaveOn_negMulLog.le_map_sum (t := T) (w := fun _ => ((T.card : ℝ))⁻¹)
    (p := fun t => μ.real (X ⁻¹' {t})) (fun _ _ => by positivity) h1
    (fun _ _ => Set.mem_Ici.2 measureReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum] at J
  rw [sum_real_preimage μ X hX T hT, mul_one] at J
  have h2 : Real.negMulLog ((T.card : ℝ))⁻¹ = ((T.card : ℝ))⁻¹ * Real.log T.card := by
    simp only [Real.negMulLog, Real.log_inv]; ring
  rw [h2] at J
  have hpos : (0 : ℝ) < ((T.card : ℝ))⁻¹ := by positivity
  exact le_of_mul_le_mul_left J hpos

end General
section Mix
variable {G T : Type*} [DecidableEq G]

def upd (k : G × G → G) (d x : G) (w : G × G) : G := if w.2 = d then x else k w

noncomputable def Pd (R : Finset (G × G)) (p : G × G → ℝ) (d : G) : ℝ := ∑ w ∈ R.filter (fun w => w.2 = d), p w

noncomputable def wt (R : Finset (G × G)) (p : G × G → ℝ) (k : G × G → G) (d x : G) : ℝ :=
  (∑ w ∈ (R.filter (fun w => w.2 = d)).filter (fun w => k w = x), p w) / Pd R p d

lemma wt_nonneg (R : Finset (G × G)) (p : G × G → ℝ) (hp : ∀ w ∈ R, 0 ≤ p w)
    (k : G × G → G) (d x : G) : 0 ≤ wt R p k d x := by
  unfold wt Pd
  apply div_nonneg
  · exact Finset.sum_nonneg (fun w hw => hp w (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1)
  · exact Finset.sum_nonneg (fun w hw => hp w (Finset.mem_filter.1 hw).1)

lemma wt_sum (R : Finset (G × G)) (p : G × G → ℝ) (k : G × G → G) (d : G)
    (hPd : 0 < Pd R p d) :
    ∑ x ∈ (R.filter (fun w => w.2 = d)).image k, wt R p k d x = 1 := by
  unfold wt
  rw [← Finset.sum_div,
    Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem k hw)]
  exact div_self hPd.ne'

lemma mix_sum [DecidableEq T] (R : Finset (G × G)) (p : G × G → ℝ)
    (hp : ∀ w ∈ R, 0 ≤ p w) (k : G × G → G) (d : G) (φ : G → G → T) (U : Finset T)
    (hPd : 0 < Pd R p d) :
    ∑ x ∈ (R.filter (fun w => w.2 = d)).image k, wt R p k d x *
          ∑ t ∈ U, Real.negMulLog (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0)
      ≤ ∑ t ∈ U, Real.negMulLog (∑ w ∈ R, if φ (k w) w.2 = t then p w else 0) := by
  have hW1 := wt_sum R p k d hPd
  have hmx : ∀ x t, (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0) =
      (if φ x d = t then Pd R p d else 0) +
        ∑ w ∈ R.filter (fun w => ¬ w.2 = d), (if φ (k w) w.2 = t then p w else 0) := by
    intro x t
    rw [← Finset.sum_filter_add_sum_filter_not R (fun w => w.2 = d)]
    congr 1
    · have : ∀ w ∈ R.filter (fun w => w.2 = d),
          (if φ (upd k d x w) w.2 = t then p w else 0) = if φ x d = t then p w else 0 := by
        intro w hw
        have h2 : w.2 = d := (Finset.mem_filter.1 hw).2
        simp only [upd, h2, ↓reduceIte]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rfl
    · apply Finset.sum_congr rfl
      intro w hw
      have h2 : ¬ w.2 = d := (Finset.mem_filter.1 hw).2
      simp only [upd, if_neg h2]
  have hm : ∀ t, (∑ w ∈ R, if φ (k w) w.2 = t then p w else 0) =
      (∑ w ∈ R.filter (fun w => w.2 = d), if φ (k w) d = t then p w else 0) +
        ∑ w ∈ R.filter (fun w => ¬ w.2 = d), (if φ (k w) w.2 = t then p w else 0) := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not R (fun w => w.2 = d)]
    congr 1
    apply Finset.sum_congr rfl
    intro w hw
    have h2 : w.2 = d := (Finset.mem_filter.1 hw).2
    rw [h2]
  have hmix : ∀ t, ∑ x ∈ (R.filter (fun w => w.2 = d)).image k,
      wt R p k d x * (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0) =
      ∑ w ∈ R, if φ (k w) w.2 = t then p w else 0 := by
    intro t
    simp_rw [hmx, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hW1, one_mul, hm t]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem k hw)]
    apply Finset.sum_congr rfl
    intro x _
    have : ∀ w ∈ (R.filter (fun w => w.2 = d)).filter (fun w => k w = x),
        (if φ (k w) d = t then p w else 0) = if φ x d = t then p w else 0 := by
      intro w hw; rw [(Finset.mem_filter.1 hw).2]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_irrel, Finset.sum_const_zero]
    split_ifs
    · unfold wt; exact div_mul_cancel₀ _ hPd.ne'
    · exact mul_zero _
  have hJ : ∀ t, ∑ x ∈ (R.filter (fun w => w.2 = d)).image k,
      wt R p k d x * Real.negMulLog (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0) ≤
      Real.negMulLog (∑ w ∈ R, if φ (k w) w.2 = t then p w else 0) := by
    intro t
    have J := Real.concaveOn_negMulLog.le_map_sum (t := (R.filter (fun w => w.2 = d)).image k)
      (w := fun x => wt R p k d x)
      (p := fun x => ∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0)
      (fun x _ => wt_nonneg R p hp k d x) hW1
      (fun x _ => Set.mem_Ici.2 (Finset.sum_nonneg (fun w hw => by
        split_ifs
        · exact hp w hw
        · exact le_refl 0)))
    simp only [smul_eq_mul] at J
    rw [hmix t] at J
    exact J
  calc ∑ x ∈ (R.filter (fun w => w.2 = d)).image k, wt R p k d x *
          ∑ t ∈ U, Real.negMulLog (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0)
      = ∑ t ∈ U, ∑ x ∈ (R.filter (fun w => w.2 = d)).image k, wt R p k d x *
          Real.negMulLog (∑ w ∈ R, if φ (upd k d x w) w.2 = t then p w else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun t _ => hJ t)

end Mix
section Iter
variable {Ω : Type*} [MeasurableSpace Ω] {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma mix_entropy (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Ω → G × G} (hW : IsFinitelyValued W) (k : G × G → G) (d : G) (φ : G → G → G)
    (hPd : 0 < Pd hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) d) :
    ∑ x ∈ (hW.1.toFinset.filter (fun w => w.2 = d)).image k,
        wt hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) k d x *
          entropy μ (fun ω => φ (upd k d x (W ω)) (W ω).2)
      ≤ entropy μ (fun ω => φ (k (W ω)) (W ω).2) := by
  rw [entropy_bridge μ hW (fun w => φ (k w) w.2) (hW.1.toFinset.image (fun w => φ (k w) w.2))
    (fun w hw => Finset.mem_image_of_mem _ hw)]
  have : ∀ x ∈ (hW.1.toFinset.filter (fun w => w.2 = d)).image k,
      entropy μ (fun ω => φ (upd k d x (W ω)) (W ω).2) =
        ∑ t ∈ hW.1.toFinset.image (fun w => φ (k w) w.2), Real.negMulLog
          (∑ w ∈ hW.1.toFinset, if φ (upd k d x w) w.2 = t then μ.real (W ⁻¹' {w}) else 0) := by
    intro x hx
    apply entropy_bridge μ hW (fun w => φ (upd k d x w) w.2)
    intro w hw
    by_cases h2 : w.2 = d
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hx
      have hw'2 : w'.2 = d := (Finset.mem_filter.1 hw').2
      simp only [upd, h2, ↓reduceIte]
      exact Finset.mem_image.2 ⟨w', (Finset.mem_filter.1 hw').1, by rw [hw'2]⟩
    · simp only [upd, h2, ↓reduceIte]
      exact Finset.mem_image_of_mem _ hw
  rw [Finset.sum_congr rfl (fun x hx => by rw [this x hx])]
  exact mix_sum hW.1.toFinset _ (fun w _ => measureReal_nonneg) k d φ _ hPd

noncomputable def Phi (μ : Measure Ω) (W : Ω → G × G) (lX lY lS : ℝ) (k : G × G → G) : ℝ :=
  lX * entropy μ (fun ω => k (W ω)) + lY * entropy μ (fun ω => k (W ω) - (W ω).2) +
    lS * entropy μ (fun ω => k (W ω) + (k (W ω) - (W ω).2))

lemma step (μ : Measure Ω) [IsFiniteMeasure μ] {lX lY lS : ℝ}
    (hX : 0 ≤ lX) (hY : 0 ≤ lY) (hS : 0 ≤ lS)
    {W : Ω → G × G} (hW : IsFinitelyValued W) (k : G × G → G) (d : G)
    (hPd : 0 < Pd hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) d) :
    ∃ x, Phi μ W lX lY lS (upd k d x) ≤ Phi μ W lX lY lS k := by
  have h1 := mix_entropy μ hW k d (fun x _ => x) hPd
  have h2 := mix_entropy μ hW k d (fun x e => x - e) hPd
  have h3 := mix_entropy μ hW k d (fun x e => x + (x - e)) hPd
  set X0 := (hW.1.toFinset.filter (fun w => w.2 = d)).image k with hX0
  set c := fun x => wt hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) k d x with hc
  have hc1 : ∑ x ∈ X0, c x = 1 := wt_sum _ _ k d hPd
  have hc0 : ∀ x, 0 ≤ c x := fun x => wt_nonneg _ _ (fun w _ => measureReal_nonneg) k d x
  have expand : ∑ x ∈ X0, c x * Phi μ W lX lY lS (upd k d x) =
      lX * ∑ x ∈ X0, c x * entropy μ (fun ω => upd k d x (W ω)) +
      lY * ∑ x ∈ X0, c x * entropy μ (fun ω => upd k d x (W ω) - (W ω).2) +
      lS * ∑ x ∈ X0, c x * entropy μ (fun ω => upd k d x (W ω) + (upd k d x (W ω) - (W ω).2)) := by
    unfold Phi
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hsum : ∑ x ∈ X0, c x * Phi μ W lX lY lS (upd k d x) ≤ Phi μ W lX lY lS k := by
    rw [expand]
    unfold Phi
    have a1 := mul_le_mul_of_nonneg_left h1 hX
    have a2 := mul_le_mul_of_nonneg_left h2 hY
    have a3 := mul_le_mul_of_nonneg_left h3 hS
    linarith
  by_contra hcon
  push_neg at hcon
  have hpos : ∃ x ∈ X0, 0 < c x := by
    have : ∑ x ∈ X0, (0 : ℝ) < ∑ x ∈ X0, c x := by rw [hc1]; simp
    obtain ⟨x, hx, h⟩ := Finset.exists_lt_of_sum_lt this
    exact ⟨x, hx, h⟩
  have hlt : ∑ x ∈ X0, c x * Phi μ W lX lY lS k < ∑ x ∈ X0, c x * Phi μ W lX lY lS (upd k d x) := by
    apply Finset.sum_lt_sum
    · intro x _
      exact mul_le_mul_of_nonneg_left (hcon x).le (hc0 x)
    · obtain ⟨x, hx, h⟩ := hpos
      exact ⟨x, hx, mul_lt_mul_of_pos_left (hcon x) h⟩
  rw [← Finset.sum_mul, hc1, one_mul] at hlt
  linarith

lemma iterate (μ : Measure Ω) [IsFiniteMeasure μ] {lX lY lS : ℝ}
    (hX : 0 ≤ lX) (hY : 0 ≤ lY) (hS : 0 ≤ lS)
    {W : Ω → G × G} (hW : IsFinitelyValued W) (F : Finset G)
    (hF : ∀ d ∈ F, 0 < Pd hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) d) (k0 : G × G → G) :
    ∃ k, Phi μ W lX lY lS k ≤ Phi μ W lX lY lS k0 ∧
      ∀ w w' : G × G, w.2 ∈ F → w.2 = w'.2 → k w = k w' := by
  induction F using Finset.induction_on with
  | empty => exact ⟨k0, le_refl _, fun w w' h => by simp at h⟩
  | insert d F hd ih =>
    obtain ⟨k1, hk1, hc1⟩ := ih (fun d' hd' => hF d' (Finset.mem_insert_of_mem hd'))
    obtain ⟨x, hx⟩ := step μ hX hY hS hW k1 d (hF d (Finset.mem_insert_self d F))
    refine ⟨upd k1 d x, hx.trans hk1, ?_⟩
    intro w w' hw hww'
    by_cases h : w.2 = d
    · have h' : w'.2 = d := hww'.symm.trans h
      simp only [upd, h, h', ↓reduceIte]
    · have h' : ¬ w'.2 = d := fun h' => h (hww'.trans h')
      simp only [upd, h, h', ↓reduceIte]
      exact hc1 w w' ((Finset.mem_insert.1 hw).resolve_left h) hww'

theorem part_a {lX lY lS : ℝ} (hX0 : 0 ≤ lX) (hY0 : 0 ≤ lY) (hS0 : 0 ≤ lS)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h31 : ∀ (X Y : Ω → G), IsFinitelyValued X → IsFinitelyValued Y → IsInjectivePair μ X Y →
      entropy μ (fun ω => (X ω, Y ω)) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω))
    (X Y : Ω → G) (hX : IsFinitelyValued X) (hY : IsFinitelyValued Y) :
    entropy μ (fun ω => X ω - Y ω) ≤
      lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω) := by
  set W : Ω → G × G := fun ω => (X ω, X ω - Y ω) with hWdef
  have hW : IsFinitelyValued W := fv_comp (fv_pair hX hY) (fun z : G × G => (z.1, z.1 - z.2))
  set F := (hW.1.toFinset.filter (fun w => 0 < μ.real (W ⁻¹' {w}))).image Prod.snd with hF
  have hFpos : ∀ d ∈ F, 0 < Pd hW.1.toFinset (fun w => μ.real (W ⁻¹' {w})) d := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hd
    have hw' := Finset.mem_filter.1 hw
    unfold Pd
    calc (0 : ℝ) < μ.real (W ⁻¹' {w}) := hw'.2
      _ ≤ ∑ w' ∈ hW.1.toFinset.filter (fun w' => w'.2 = w.2), μ.real (W ⁻¹' {w'}) :=
        Finset.single_le_sum (f := fun w' => μ.real (W ⁻¹' {w'}))
          (fun i _ => measureReal_nonneg) (Finset.mem_filter.2 ⟨hw'.1, rfl⟩)
  obtain ⟨k, hk, hcol⟩ := iterate μ hX0 hY0 hS0 hW F hFpos Prod.fst
  have hPhi0 : Phi μ W lX lY lS Prod.fst =
      lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω) := by
    unfold Phi
    have e2 : (fun ω => (W ω).1 - (W ω).2) = Y := by funext ω; simp [hWdef]
    have e3 : (fun ω => (W ω).1 + ((W ω).1 - (W ω).2)) = fun ω => X ω + Y ω := by
      funext ω; simp [hWdef]
    rw [e2, e3]
  have hX' : IsFinitelyValued (fun ω => k (W ω)) := fv_comp hW k
  have hY' : IsFinitelyValued (fun ω => k (W ω) - (W ω).2) := fv_comp hW (fun w => k w - w.2)
  have key : ∀ z, μ ((fun ω => (k (W ω), k (W ω) - (W ω).2)) ⁻¹' {z}) ≠ 0 →
      ∃ w ∈ hW.1.toFinset, 0 < μ.real (W ⁻¹' {w}) ∧ (k w, k w - w.2) = z := by
    intro z hz
    have h1 : μ.real ((fun ω => (k (W ω), k (W ω) - (W ω).2)) ⁻¹' {z}) ≠ 0 := by
      rw [Ne, measureReal_eq_zero_iff]; exact hz
    rw [real_preimage_comp μ hW (fun w : G × G => (k w, k w - w.2)) z] at h1
    obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases hwz : (k w, k w - w.2) = z
    · rw [if_pos hwz] at hne
      exact ⟨w, hw, lt_of_le_of_ne measureReal_nonneg (Ne.symm hne), hwz⟩
    · rw [if_neg hwz] at hne; exact absurd rfl hne
  have hinj : IsInjectivePair μ (fun ω => k (W ω)) (fun ω => k (W ω) - (W ω).2) := by
    intro z hz z' hz' hzz
    obtain ⟨w, hw, hpw, rfl⟩ := key z hz
    obtain ⟨w', hw', hpw', rfl⟩ := key z' hz'
    simp only [sub_sub_cancel] at hzz
    have hmemF : w.2 ∈ F := Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hpw⟩, rfl⟩
    have := hcol w w' hmemF hzz
    rw [this, hzz]
  have hmain := h31 (fun ω => k (W ω)) (fun ω => k (W ω) - (W ω).2) hX' hY' hinj
  have hD : (fun ω => X ω - Y ω) = fun ω => (fun z : G × G => z.1 - z.2)
      ((fun ω => (k (W ω), k (W ω) - (W ω).2)) ω) := by
    funext ω; simp [hWdef]
  have hdp := entropy_comp_le μ (fv_pair hX' hY') (fun z : G × G => z.1 - z.2)
  calc entropy μ (fun ω => X ω - Y ω)
      ≤ entropy μ (fun ω => (k (W ω), k (W ω) - (W ω).2)) := by rw [hD]; exact hdp
    _ ≤ Phi μ W lX lY lS k := hmain
    _ ≤ Phi μ W lX lY lS Prod.fst := hk
    _ = _ := hPhi0

end Iter
universe u v

theorem part_b {G : Type u} [AddCommGroup G] [DecidableEq G] {lX lY lS : ℝ}
    (hX0 : 0 ≤ lX) (hY0 : 0 ≤ lY) (hS0 : 0 ≤ lS)
    (h31 : ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → G),
      IsFinitelyValued X → IsFinitelyValued Y → IsInjectivePair μ X Y →
      entropy μ (fun ω => (X ω, Y ω)) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω))
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ lX * (B.card : ℝ) ^ lY * ((graphSum E).card : ℝ) ^ lS := by
  rcases Nat.eq_zero_or_pos (graphDiff E).card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  have hsec : ∀ d : {d // d ∈ graphDiff E}, ∃ e ∈ E, e.1 - e.2 = d.1 := by
    intro d
    have := d.2
    unfold graphDiff at this
    obtain ⟨e, he, h⟩ := Finset.mem_image.1 this
    exact ⟨e, he, h⟩
  choose σ hσE hσd using hsec
  let eqv : Fin (graphDiff E).card ≃ {d // d ∈ graphDiff E} := (graphDiff E).equivFin.symm
  let Ω := ULift.{v} (Fin (graphDiff E).card)
  have : Nonempty Ω := ⟨⟨⟨0, hpos⟩⟩⟩
  have hmeas : ∀ s : Set Ω, MeasurableSet s := by
    intro s
    have : s = ULift.down ⁻¹' (ULift.up ⁻¹' s) := by ext ω; exact Iff.rfl
    rw [this]; exact measurable_down MeasurableSet.of_discrete
  let μ : Measure Ω := (PMF.uniformOfFintype Ω).toMeasure
  let edge : Ω → G × G := fun ω => σ (eqv ω.down)
  have hedgeE : ∀ ω, edge ω ∈ E := fun ω => hσE _
  have hedged : ∀ ω, (edge ω).1 - (edge ω).2 = (eqv ω.down).1 := fun ω => hσd _
  have hedge_inj : Function.Injective edge := by
    intro ω ω' h
    have h1 : (eqv ω.down).1 = (eqv ω'.down).1 := by rw [← hedged, ← hedged, h]
    exact ULift.ext _ _ (eqv.injective (Subtype.ext h1))
  have hXf : IsFinitelyValued (fun ω => (edge ω).1) := ⟨Set.finite_range _, fun s => hmeas _⟩
  have hYf : IsFinitelyValued (fun ω => (edge ω).2) := ⟨Set.finite_range _, fun s => hmeas _⟩
  have hinj : IsInjectivePair μ (fun ω => (edge ω).1) (fun ω => (edge ω).2) := by
    intro z hz z' hz' hzz
    obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hz
    obtain ⟨ω', hω'⟩ := nonempty_of_measure_ne_zero hz'
    have e1 : edge ω = z := hω
    have e2 : edge ω' = z' := hω'
    subst e1 e2
    have h1 : (eqv ω.down).1 = (eqv ω'.down).1 := by rw [← hedged, ← hedged]; exact hzz
    have : ω = ω' := ULift.ext _ _ (eqv.injective (Subtype.ext h1))
    rw [this]
  have hcard : Fintype.card Ω = (graphDiff E).card := by
    simp [Ω, Fintype.card_ulift, Fintype.card_fin]
  have hH : entropy μ (fun ω => ((edge ω).1, (edge ω).2)) = Real.log (graphDiff E).card := by
    rw [entropy_eq_sum μ _ (Finset.univ.image edge) (fun ω => Finset.mem_image_of_mem edge (Finset.mem_univ ω))]
    rw [Finset.sum_image (fun x _ y _ h => hedge_inj h)]
    have hsing : ∀ ω, (fun ω => ((edge ω).1, (edge ω).2)) ⁻¹' {edge ω} = {ω} := by
      intro ω; ext ω'; simp [hedge_inj.eq_iff]
    have hval : ∀ ω, μ.real {ω} = ((graphDiff E).card : ℝ)⁻¹ := by
      intro ω
      rw [measureReal_def]
      simp only [μ]
      rw [PMF.toMeasure_apply_singleton _ _ (hmeas _), PMF.uniformOfFintype_apply, hcard]
      simp
    simp only [hsing, hval, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hn : (0 : ℝ) < (graphDiff E).card := by exact_mod_cast hpos
    simp only [Real.negMulLog, Real.log_inv]
    field_simp
  have hApos : (0 : ℝ) < A.card := by
    have := (Finset.mem_product.1 (hE (hedgeE ⟨⟨0, hpos⟩⟩))).1
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hBpos : (0 : ℝ) < B.card := by
    have := (Finset.mem_product.1 (hE (hedgeE ⟨⟨0, hpos⟩⟩))).2
    exact_mod_cast Finset.card_pos.2 ⟨_, this⟩
  have hSmem : ∀ ω, (edge ω).1 + (edge ω).2 ∈ graphSum E := by
    intro ω; unfold graphSum; exact Finset.mem_image_of_mem _ (hedgeE ω)
  have hSpos : (0 : ℝ) < (graphSum E).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hSmem ⟨⟨0, hpos⟩⟩⟩
  have hA := entropy_le_log_card μ (fun ω => (edge ω).1) (fun s => hmeas _) A
    (fun ω => (Finset.mem_product.1 (hE (hedgeE ω))).1)
    ⟨_, (Finset.mem_product.1 (hE (hedgeE ⟨⟨0, hpos⟩⟩))).1⟩
  have hB := entropy_le_log_card μ (fun ω => (edge ω).2) (fun s => hmeas _) B
    (fun ω => (Finset.mem_product.1 (hE (hedgeE ω))).2)
    ⟨_, (Finset.mem_product.1 (hE (hedgeE ⟨⟨0, hpos⟩⟩))).2⟩
  have hS := entropy_le_log_card μ (fun ω => (edge ω).1 + (edge ω).2) (fun s => hmeas _)
    (graphSum E) hSmem ⟨_, hSmem ⟨⟨0, hpos⟩⟩⟩
  have key := h31 Ω μ (fun ω => (edge ω).1) (fun ω => (edge ω).2) hXf hYf hinj
  rw [hH] at key
  have hlog : Real.log (graphDiff E).card ≤ Real.log A.card * lX + Real.log B.card * lY +
      Real.log (graphSum E).card * lS := by
    have a1 := mul_le_mul_of_nonneg_left hA hX0
    have a2 := mul_le_mul_of_nonneg_left hB hY0
    have a3 := mul_le_mul_of_nonneg_left hS hS0
    have c1 := mul_comm (Real.log A.card) lX
    have c2 := mul_comm (Real.log B.card) lY
    have c3 := mul_comm (Real.log (graphSum E).card) lS
    linarith
  rw [Real.rpow_def_of_pos hApos, Real.rpow_def_of_pos hBpos, Real.rpow_def_of_pos hSpos,
    ← Real.exp_add, ← Real.exp_add]
  have hn : (0 : ℝ) < (graphDiff E).card := by exact_mod_cast hpos
  calc ((graphDiff E).card : ℝ) = Real.exp (Real.log (graphDiff E).card) := (Real.exp_log hn).symm
    _ ≤ _ := Real.exp_le_exp.2 hlog

end SumDiffExponents.L31

universe u v

open SumDiffExponents in
theorem solution {G : Type u} [AddCommGroup G] [DecidableEq G] {lX lY lS : ℝ}
    (hX : 0 ≤ lX) (hY : 0 ≤ lY) (hS : 0 ≤ lS)
    (h31 : ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → G),
      IsFinitelyValued X → IsFinitelyValued Y → IsInjectivePair μ X Y →
      entropy μ (fun ω => (X ω, Y ω)) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω)) :
    (∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → G),
      IsFinitelyValued X → IsFinitelyValued Y →
      entropy μ (fun ω => X ω - Y ω) ≤
        lX * entropy μ X + lY * entropy μ Y + lS * entropy μ (fun ω => X ω + Y ω)) ∧
    (∀ (A B : Finset G) (E : Finset (G × G)), E ⊆ A ×ˢ B →
      ((graphDiff E).card : ℝ) ≤
        (A.card : ℝ) ^ lX * (B.card : ℝ) ^ lY * ((graphSum E).card : ℝ) ^ lS) := by
  refine ⟨?_, fun A B E hE => SumDiffExponents.L31.part_b hX hY hS h31 A B E hE⟩
  intro Ω _ μ _ X Y hXf hYf
  exact SumDiffExponents.L31.part_a hX hY hS μ (fun X' Y' => h31 Ω μ X' Y') X Y hXf hYf
