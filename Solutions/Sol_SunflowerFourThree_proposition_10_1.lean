import Mathlib
import Definitions.Def_SunflowerFourThree_Families
import Definitions.Def_SunflowerFourThree_Construction

set_option autoImplicit false

open Finset SunflowerFourThree

namespace P2MSol1010

variable {α : Type*} [DecidableEq α]

lemma two_sub_inter {U X Y : Finset α} (hU : U.card = 3)
    (hX : X ⊆ U) (hY : Y ⊆ U) (hXc : X.card = 2) (hYc : Y.card = 2) : (X ∩ Y).Nonempty := by
  rw [← Finset.card_pos]
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 : (X ∪ Y).card ≤ 3 := hU ▸ Finset.card_le_card (Finset.union_subset hX hY)
  omega

lemma core {U a b c : Finset α} (hU : U.card = 3)
    (ha : a ⊆ U) (hb : b ⊆ U) (hc : c ⊆ U)
    (ha2 : a.card = 2) (hb2 : b.card = 2) (hc2 : c.card = 0 ∨ c.card = 2)
    (h1 : a ∩ b = a ∩ c) (h2 : a ∩ c = b ∩ c) : a = b ∧ a = c := by
  have hK := two_sub_inter hU ha hb ha2 hb2
  by_cases hab : a = b
  · subst hab
    refine ⟨rfl, ?_⟩
    have hsub : a ⊆ c := by
      intro x hx
      have : x ∈ a ∩ a := mem_inter.mpr ⟨hx, hx⟩
      rw [h1] at this
      exact (mem_inter.mp this).2
    have hcne : c.card = 2 := by
      rcases hc2 with h | h
      · have := Finset.card_le_card hsub; omega
      · exact h
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · exfalso
    have hle : (a ∩ b).card ≤ 1 := by
      by_contra hcon
      have h3 : (a ∩ b).card = 2 := by
        have := Finset.card_le_card (Finset.inter_subset_left : a ∩ b ⊆ a); omega
      have h4 : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h5 : a ∩ b = b := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hab (h4.symm.trans h5)
    have hu := Finset.card_union_add_card_inter a b
    have hUe : a ∪ b = U := Finset.eq_of_subset_of_card_le (Finset.union_subset ha hb) (by omega)
    have hcK : c = a ∩ b := by
      ext x
      constructor
      · intro hx
        have hxU : x ∈ a ∪ b := hUe ▸ hc hx
        rcases mem_union.mp hxU with hxa | hxb
        · rw [h1]; exact mem_inter.mpr ⟨hxa, hx⟩
        · rw [h1, h2]; exact mem_inter.mpr ⟨hxb, hx⟩
      · intro hx
        rw [h1] at hx
        exact (mem_inter.mp hx).2
    have : c.card ≤ 1 := hcK ▸ hle
    have hcpos : 0 < c.card := by
      rw [hcK]; exact Finset.card_pos.mpr hK
    omega

lemma group_lemma {U a b c : Finset α} (hU : U.card = 3)
    (ha : a ⊆ U) (hb : b ⊆ U) (hc : c ⊆ U)
    (ha2 : a.card = 0 ∨ a.card = 2) (hb2 : b.card = 0 ∨ b.card = 2)
    (hc2 : c.card = 0 ∨ c.card = 2)
    (h1 : a ∩ b = a ∩ c) (h2 : a ∩ c = b ∩ c) :
    (a = b ∧ a = c) ∨ a.card + b.card + c.card = 2 := by
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2
  · rcases hc2 with hc2 | hc2
    · left
      rw [Finset.card_eq_zero] at ha2 hb2 hc2
      exact ⟨ha2.trans hb2.symm, ha2.trans hc2.symm⟩
    · right; omega
  · rcases hc2 with hc2 | hc2
    · right; omega
    · -- b, c nonempty
      have h1' : b ∩ c = b ∩ a := by rw [← h2, ← h1, inter_comm]
      have h2' : b ∩ a = c ∩ a := by rw [inter_comm b a, h1, inter_comm]
      obtain ⟨e1, e2⟩ := core hU hb hc ha hb2 hc2 (Or.inl ha2) h1' h2'
      left; exact ⟨e2.symm, e2.symm.trans e1⟩
  · rcases hc2 with hc2 | hc2
    · right; omega
    · -- a, c nonempty
      have h1' : a ∩ c = a ∩ b := h1.symm
      have h2' : a ∩ b = c ∩ b := by rw [h1, h2, inter_comm]
      obtain ⟨e1, e2⟩ := core hU ha hc hb ha2 hc2 (Or.inl hb2) h1' h2'
      left; exact ⟨e2, e1⟩
  · obtain ⟨e1, e2⟩ := core hU ha hb hc ha2 hb2 hc2 h1 h2
    left; exact ⟨e1, e2⟩

lemma union_inter_left' {U V p q : Finset α} (hUV : Disjoint U V) (hp : p ⊆ U) (hq : q ⊆ V) :
    (p ∪ q) ∩ U = p := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxU⟩
    · exact hx
    · exact absurd (hq hx) (Finset.disjoint_left.mp hUV hxU)
  · intro hx; exact ⟨Or.inl hx, hp hx⟩

lemma union_inter_right' {U V p q : Finset α} (hUV : Disjoint U V) (hp : p ⊆ U) (hq : q ⊆ V) :
    (p ∪ q) ∩ V = q := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxV⟩
    · exact absurd (hp hx) (Finset.disjoint_right.mp hUV hxV)
    · exact hx
  · intro hx; exact ⟨Or.inr hx, hq hx⟩

lemma union_inter_other' {U V W p q : Finset α} (hUW : Disjoint U W) (hVW : Disjoint V W)
    (hp : p ⊆ U) (hq : q ⊆ V) : (p ∪ q) ∩ W = ∅ := by
  ext x
  simp only [mem_inter, mem_union, Finset.notMem_empty, iff_false, not_and]
  rintro (hx | hx) hxW
  · exact Finset.disjoint_left.mp hUW (hp hx) hxW
  · exact Finset.disjoint_left.mp hVW (hq hx) hxW

lemma mem_pp {U V W X : Finset α} (hUV : Disjoint U V) (hUW : Disjoint U W)
    (hVW : Disjoint V W) (hX : X ∈ pairPair U V) :
    (X ∩ U).card = 2 ∧ (X ∩ V).card = 2 ∧ (X ∩ W).card = 0 ∧ X ⊆ U ∪ V ∧ X.card = 4 := by
  unfold pairPair at hX
  obtain ⟨⟨p, q⟩, hpq, hXe⟩ := Finset.mem_image.mp hX
  have hXe' : X = p ∪ q := hXe.symm
  subst hXe'
  rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpq
  obtain ⟨⟨hp, hpc⟩, ⟨hq, hqc⟩⟩ := hpq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [union_inter_left' hUV hp hq]; exact hpc
  · rw [union_inter_right' hUV hp hq]; exact hqc
  · rw [union_inter_other' hUW hVW hp hq]; rfl
  · exact Finset.union_subset_union hp hq
  · rw [Finset.card_union_of_disjoint (Disjoint.mono hp hq hUV)]
    omega

lemma mem_d27 {U₁ U₂ U₃ X : Finset α} (hU : IsThreeGroups U₁ U₂ U₃)
    (hX : X ∈ d27 U₁ U₂ U₃) :
    ((X ∩ U₁).card = 0 ∨ (X ∩ U₁).card = 2) ∧ ((X ∩ U₂).card = 0 ∨ (X ∩ U₂).card = 2) ∧
    ((X ∩ U₃).card = 0 ∨ (X ∩ U₃).card = 2) ∧
    (X ∩ U₁).card + (X ∩ U₂).card + (X ∩ U₃).card = 4 ∧ X ⊆ U₁ ∪ U₂ ∪ U₃ ∧ X.card = 4 := by
  obtain ⟨_, _, _, h12, h13, h23⟩ := hU
  unfold d27 at hX
  rw [mem_union, mem_union] at hX
  rcases hX with (hX | hX) | hX
  · obtain ⟨a, b, c, hs, hc⟩ := mem_pp h12 h13 h23 hX
    refine ⟨Or.inr a, Or.inr b, Or.inl c, by omega, ?_, hc⟩
    intro x hx; have := hs hx; simp only [mem_union] at this ⊢; tauto
  · obtain ⟨a, b, c, hs, hc⟩ := mem_pp h13 h12 h23.symm hX
    refine ⟨Or.inr a, Or.inl c, Or.inr b, by omega, ?_, hc⟩
    intro x hx; have := hs hx; simp only [mem_union] at this ⊢; tauto
  · obtain ⟨a, b, c, hs, hc⟩ := mem_pp h23 h12.symm h13.symm hX
    refine ⟨Or.inl c, Or.inr a, Or.inr b, by omega, ?_, hc⟩
    intro x hx; have := hs hx; simp only [mem_union] at this ⊢; tauto

lemma tr_inter (A B U : Finset α) : (A ∩ U) ∩ (B ∩ U) = (A ∩ B) ∩ U := by
  ext x; simp only [mem_inter]; tauto

lemma decomp {U₁ U₂ U₃ A : Finset α} (h : A ⊆ U₁ ∪ U₂ ∪ U₃) :
    A = (A ∩ U₁) ∪ (A ∩ U₂) ∪ (A ∩ U₃) := by
  ext x
  simp only [mem_union, mem_inter]
  constructor
  · intro hx
    have := h hx
    simp only [mem_union] at this
    tauto
  · tauto

lemma d27_intersecting {U₁ U₂ U₃ : Finset α} (hU : IsThreeGroups U₁ U₂ U₃) :
    IsIntersecting (d27 U₁ U₂ U₃) := by
  intro A hA B hB
  obtain ⟨a1, a2, a3, as, _, _⟩ := mem_d27 hU hA
  obtain ⟨b1, b2, b3, bs, _, _⟩ := mem_d27 hU hB
  obtain ⟨c1, c2, c3, _, _, _⟩ := hU
  have key : ∀ U : Finset α, U.card = 3 → (A ∩ U).card = 2 → (B ∩ U).card = 2 →
      (A ∩ B).Nonempty := by
    intro U hU3 hA2 hB2
    exact (two_sub_inter hU3 inter_subset_right inter_subset_right hA2 hB2).mono
      (fun x hx => by
        simp only [mem_inter] at hx ⊢
        exact ⟨hx.1.1, hx.2.1⟩)
  by_cases g1 : (A ∩ U₁).card = 2 ∧ (B ∩ U₁).card = 2
  · exact key U₁ c1 g1.1 g1.2
  by_cases g2 : (A ∩ U₂).card = 2 ∧ (B ∩ U₂).card = 2
  · exact key U₂ c2 g2.1 g2.2
  have g3 : (A ∩ U₃).card = 2 ∧ (B ∩ U₃).card = 2 := by omega
  exact key U₃ c3 g3.1 g3.2

lemma d27_sf {U₁ U₂ U₃ : Finset α} (hU : IsThreeGroups U₁ U₂ U₃) :
    IsSF 4 (d27 U₁ U₂ U₃) := by
  refine ⟨fun A hA => (mem_d27 hU hA).2.2.2.2.2, ?_⟩
  rintro A hA B hB C hC ⟨hab, _, _, h1, h2⟩
  obtain ⟨a1, a2, a3, as, asub, _⟩ := mem_d27 hU hA
  obtain ⟨b1, b2, b3, bs, bsub, _⟩ := mem_d27 hU hB
  obtain ⟨c1, c2, c3, cs, csub, _⟩ := mem_d27 hU hC
  obtain ⟨u1, u2, u3, _, _, _⟩ := hU
  have tr : ∀ U : Finset α, U.card = 3 →
      ((A ∩ U).card = 0 ∨ (A ∩ U).card = 2) → ((B ∩ U).card = 0 ∨ (B ∩ U).card = 2) →
      ((C ∩ U).card = 0 ∨ (C ∩ U).card = 2) →
      ((A ∩ U = B ∩ U ∧ A ∩ U = C ∩ U) ∨
        (A ∩ U).card + (B ∩ U).card + (C ∩ U).card = 2) := by
    intro U hU3 ha hb hc
    apply group_lemma hU3 inter_subset_right inter_subset_right inter_subset_right ha hb hc
    · rw [tr_inter, tr_inter, h1]
    · rw [tr_inter, tr_inter, h2]
  have t1 := tr U₁ u1 a1 b1 c1
  have t2 := tr U₂ u2 a2 b2 c2
  have t3 := tr U₃ u3 a3 b3 c3
  rcases t1 with ⟨e1, f1⟩ | s1 <;> rcases t2 with ⟨e2, f2⟩ | s2 <;>
    rcases t3 with ⟨e3, f3⟩ | s3
  · apply hab
    rw [decomp asub, decomp bsub, e1, e2, e3]
  all_goals first
    | (have := congrArg Finset.card e1; have := congrArg Finset.card f1) | skip
  all_goals first
    | (have := congrArg Finset.card e2; have := congrArg Finset.card f2) | skip
  all_goals first
    | (have := congrArg Finset.card e3; have := congrArg Finset.card f3) | skip
  all_goals omega

lemma sf_union {r : ℕ} {F G : Finset (Finset α)} (hF : IsSF r F) (hG : IsSF r G)
    (hFi : IsIntersecting F) (hGi : IsIntersecting G)
    (hd : ∀ A ∈ F, ∀ B ∈ G, A ∩ B = ∅) : IsSF r (F ∪ G) := by
  refine ⟨fun A hA => ?_, ?_⟩
  · rcases mem_union.mp hA with h | h
    · exact hF.1 A h
    · exact hG.1 A h
  rintro A hA B hB C hC ⟨hab, hac, hbc, h1, h2⟩
  rw [mem_union] at hA hB hC
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
  · exact hF.2 A hA B hB C hC ⟨hab, hac, hbc, h1, h2⟩
  · have e := hd A hA C hC
    have := hFi A hA B hB
    rw [h1, e] at this; exact Finset.not_nonempty_empty this
  · have e := hd A hA B hB
    have := hFi A hA C hC
    rw [← h1, e] at this; exact Finset.not_nonempty_empty this
  · have e := hd A hA B hB
    have := hGi B hB C hC
    rw [← h2, ← h1, e] at this; exact Finset.not_nonempty_empty this
  · have e := hd B hB A hA
    rw [inter_comm] at e
    have := hFi B hB C hC
    rw [← h2, ← h1, e] at this; exact Finset.not_nonempty_empty this
  · have e := hd B hB A hA
    rw [inter_comm] at e
    have := hGi A hA C hC
    rw [← h1, e] at this; exact Finset.not_nonempty_empty this
  · have e := hd C hC A hA
    rw [inter_comm] at e
    have := hGi A hA B hB
    rw [h1, e] at this; exact Finset.not_nonempty_empty this
  · exact hG.2 A hA B hB C hC ⟨hab, hac, hbc, h1, h2⟩

lemma pp_card {U V : Finset α} (hU : U.card = 3) (hV : V.card = 3) (hUV : Disjoint U V) :
    (pairPair U V).card = 9 := by
  unfold pairPair
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, hU, hV]
  · rfl
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hpq hpq'
  have heq : p ∪ q = p' ∪ q' := heq
  have e1 : p = p' := by
    rw [← union_inter_left' hUV hpq.1.1 hpq.2.1, heq, union_inter_left' hUV hpq'.1.1 hpq'.2.1]
  have e2 : q = q' := by
    rw [← union_inter_right' hUV hpq.1.1 hpq.2.1, heq, union_inter_right' hUV hpq'.1.1 hpq'.2.1]
  rw [e1, e2]

lemma d27_card {U₁ U₂ U₃ : Finset α} (hU : IsThreeGroups U₁ U₂ U₃) :
    (d27 U₁ U₂ U₃).card = 27 := by
  obtain ⟨u1, u2, u3, h12, h13, h23⟩ := hU
  unfold d27
  have d1 : Disjoint (pairPair U₁ U₂) (pairPair U₁ U₃) := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    have := (mem_pp h12 h13 h23 hX).2.2.1
    have := (mem_pp h13 h12 h23.symm hX').2.1
    omega
  have d2 : Disjoint (pairPair U₁ U₂ ∪ pairPair U₁ U₃) (pairPair U₂ U₃) := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    have := (mem_pp h23 h12.symm h13.symm hX').2.2.1
    rcases mem_union.mp hX with hX | hX
    · have := (mem_pp h12 h13 h23 hX).1; omega
    · have := (mem_pp h13 h12 h23.symm hX).1; omega
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, pp_card u1 u2 h12,
    pp_card u1 u3 h13, pp_card u2 u3 h23]

end P2MSol1010

open P2MSol1010 in
theorem solution {α : Type*} [DecidableEq α] (U₁ U₂ U₃ : Finset α)
    (hU : IsThreeGroups U₁ U₂ U₃) :
    (d27 U₁ U₂ U₃).card = 27 ∧ IsIntersecting (d27 U₁ U₂ U₃) ∧ IsSF 4 (d27 U₁ U₂ U₃) ∧
    ∀ V₁ V₂ V₃ : Finset α, IsThreeGroups V₁ V₂ V₃ →
      Disjoint (U₁ ∪ U₂ ∪ U₃) (V₁ ∪ V₂ ∪ V₃) →
      IsSF 4 (d27 U₁ U₂ U₃ ∪ d27 V₁ V₂ V₃) ∧ (d27 U₁ U₂ U₃ ∪ d27 V₁ V₂ V₃).card = 54 := by
  refine ⟨d27_card hU, d27_intersecting hU, d27_sf hU, ?_⟩
  intro V₁ V₂ V₃ hV hdisj
  have hd : ∀ A ∈ d27 U₁ U₂ U₃, ∀ B ∈ d27 V₁ V₂ V₃, A ∩ B = ∅ := by
    intro A hA B hB
    exact Finset.disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono (mem_d27 hU hA).2.2.2.2.1 (mem_d27 hV hB).2.2.2.2.1 hdisj)
  refine ⟨sf_union (d27_sf hU) (d27_sf hV) (d27_intersecting hU) (d27_intersecting hV) hd, ?_⟩
  have hdj : Disjoint (d27 U₁ U₂ U₃) (d27 V₁ V₂ V₃) := by
    rw [Finset.disjoint_left]
    intro X hX hX'
    have e := hd X hX X hX'
    rw [Finset.inter_self] at e
    have := (mem_d27 hU hX).2.2.2.2.2
    rw [e] at this
    simp at this
  rw [Finset.card_union_of_disjoint hdj, d27_card hU, d27_card hV]
