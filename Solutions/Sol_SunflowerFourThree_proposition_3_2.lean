import Mathlib
import Definitions.Def_SunflowerFourThree_Families
import Definitions.Def_SunflowerFourThree_TripleModels

set_option autoImplicit false
open Finset SunflowerFourThree

namespace P2MSol32
variable {α : Type*} [DecidableEq α]

lemma sf_three_x {x u v w a c f : α} (h : [x, u, v, w, a, c, f].Nodup) :
    IsThreeSunflower ({x, u, a} : Finset α) {x, v, c} {x, w, f} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; have : u ∈ ({x, v, c} : Finset α) := e ▸ (by simp); simp at this; grind
  · intro e; have : u ∈ ({x, w, f} : Finset α) := e ▸ (by simp); simp at this; grind
  · intro e; have : v ∈ ({x, w, f} : Finset α) := e ▸ (by simp); simp at this; grind
  · ext y; simp only [mem_inter, mem_insert, mem_singleton]; grind
  · ext y; simp only [mem_inter, mem_insert, mem_singleton]; grind

lemma sf_three_xa {x a u v w : α} (h : [x, a, u, v, w].Nodup) :
    IsThreeSunflower ({x, u, a} : Finset α) {x, v, a} {x, w, a} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; have : u ∈ ({x, v, a} : Finset α) := e ▸ (by simp); simp at this; grind
  · intro e; have : u ∈ ({x, w, a} : Finset α) := e ▸ (by simp); simp at this; grind
  · intro e; have : v ∈ ({x, w, a} : Finset α) := e ▸ (by simp); simp at this; grind
  · ext y; simp only [mem_inter, mem_insert, mem_singleton]; grind
  · ext y; simp only [mem_inter, mem_insert, mem_singleton]; grind


lemma inter_eq_pair {X Y : Finset α} {p q : α} (hXY : X ≠ Y) (hX : X.card = 3) (hY : Y.card = 3)
    (hpq : p ≠ q) (hpX : p ∈ X) (hqX : q ∈ X) (hpY : p ∈ Y) (hqY : q ∈ Y) :
    X ∩ Y = {p, q} := by
  have hsub : ({p, q} : Finset α) ⊆ X ∩ Y := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hpX, hpY⟩
    · exact mem_inter.mpr ⟨hqX, hqY⟩
  have hle : (X ∩ Y).card ≤ 2 := by
    by_contra h
    have h3 : (X ∩ Y).card = 3 := by
      have := card_le_card (inter_subset_left : X ∩ Y ⊆ X); omega
    have e1 : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hXY (e1.symm.trans e2)
  exact (eq_of_subset_of_card_le hsub (by rw [card_pair hpq]; exact hle)).symm

lemma codeg_le_two {L : Finset (Finset α)} (hL : IsSF 3 L) {p q : α} (hpq : p ≠ q) :
    (L.filter fun A => p ∈ A ∧ q ∈ A).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := Finset.two_lt_card.mp h
  simp only [mem_filter] at hA hB hC
  apply hL.2 A hA.1 B hB.1 C hC.1
  have c3 := fun X (hX : X ∈ L) => hL.1 X hX
  refine ⟨hAB, hAC, hBC, ?_, ?_⟩
  · rw [inter_eq_pair hAB (c3 A hA.1) (c3 B hB.1) hpq hA.2.1 hA.2.2 hB.2.1 hB.2.2,
      inter_eq_pair hAC (c3 A hA.1) (c3 C hC.1) hpq hA.2.1 hA.2.2 hC.2.1 hC.2.2]
  · rw [inter_eq_pair hAC (c3 A hA.1) (c3 C hC.1) hpq hA.2.1 hA.2.2 hC.2.1 hC.2.2,
      inter_eq_pair hBC (c3 B hB.1) (c3 C hC.1) hpq hB.2.1 hB.2.2 hC.2.1 hC.2.2]

lemma third {Y : Finset α} {x u : α} (hY : Y.card = 3) (hx : x ∈ Y) (hu : u ∈ Y)
    (hxu : x ≠ u) : ∃ a, a ≠ x ∧ a ≠ u ∧ Y = {x, u, a} := by
  have h1 : ((Y.erase x).erase u).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxu.symm, hu⟩), card_erase_of_mem hx, hY]
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  have haY : a ∈ (Y.erase x).erase u := by rw [ha]; exact mem_singleton_self a
  simp only [mem_erase] at haY
  refine ⟨a, haY.2.1, haY.1, ?_⟩
  ext z
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hz
    by_cases h1' : z = x
    · exact Or.inl h1'
    by_cases h2' : z = u
    · exact Or.inr (Or.inl h2')
    right; right
    have : z ∈ (Y.erase x).erase u := by simp [h1', h2', hz]
    rw [ha] at this
    simpa using this
  · rintro (rfl | rfl | rfl)
    · exact hx
    · exact hu
    · exact haY.2.2

lemma sdr_contra {L : Finset (Finset α)} (hL : IsSF 3 L) {x u v w a1 b1 a2 b2 a3 : α}
    (hxuvw : [x, u, v, w].Nodup)
    (ha1 : ¬a1 = x ∧ ¬a1 = u ∧ ¬a1 = v ∧ ¬a1 = w) (hb1 : ¬b1 = x ∧ ¬b1 = u ∧ ¬b1 = v ∧ ¬b1 = w)
    (ha2 : ¬a2 = x ∧ ¬a2 = u ∧ ¬a2 = v ∧ ¬a2 = w) (hb2 : ¬b2 = x ∧ ¬b2 = u ∧ ¬b2 = v ∧ ¬b2 = w)
    (ha3 : ¬a3 = x ∧ ¬a3 = u ∧ ¬a3 = v ∧ ¬a3 = w)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
    (m1 : ({x, u, a1} : Finset α) ∈ L) (m1' : ({x, u, b1} : Finset α) ∈ L)
    (m2 : ({x, v, a2} : Finset α) ∈ L) (m2' : ({x, v, b2} : Finset α) ∈ L)
    (m3 : ({x, w, a3} : Finset α) ∈ L) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hxuvw
  have key : ∀ a c : α, ({x, u, a} : Finset α) ∈ L → ({x, v, c} : Finset α) ∈ L →
      (¬a = x ∧ ¬a = u ∧ ¬a = v ∧ ¬a = w) → (¬c = x ∧ ¬c = u ∧ ¬c = v ∧ ¬c = w) →
      a = c ∨ a = a3 ∨ c = a3 := by
    intro a c ma mc ha hc
    by_contra hne
    push Not at hne
    exact hL.2 _ ma _ mc _ m3 (sf_three_x (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil]
      grind))
  have k1 := key a1 a2 m1 m2 ha1 ha2
  have k2 := key a1 b2 m1 m2' ha1 hb2
  have k3 := key b1 a2 m1' m2 hb1 ha2
  have k4 := key b1 b2 m1' m2' hb1 hb2
  have hu3 : a1 = a3 ∨ b1 = a3 := by grind
  have hv3 : a2 = a3 ∨ b2 = a3 := by grind
  have mu : ({x, u, a3} : Finset α) ∈ L := by
    rcases hu3 with h | h
    · rw [← h]; exact m1
    · rw [← h]; exact m1'
  have mv : ({x, v, a3} : Finset α) ∈ L := by
    rcases hv3 with h | h
    · rw [← h]; exact m2
    · rw [← h]; exact m2'
  exact hL.2 _ mu _ mv _ m3 (sf_three_xa (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil]
    grind))

lemma get_third {L : Finset (Finset α)} (hL : IsSF 3 L) {x p : α} {Z : Finset α}
    (hxZ : x ∉ Z) (hp : p ∈ Z) (hone : ∀ Y ∈ L, x ∈ Y → (Y ∩ Z).card ≤ 1) {Y : Finset α}
    (hY : Y ∈ (L.filter (fun A => x ∈ A)).filter (fun A => p ∈ A)) :
    ∃ a, a ≠ x ∧ a ≠ p ∧ a ∉ Z ∧ ({x, p, a} : Finset α) ∈ L ∧ Y = {x, p, a} := by
  simp only [mem_filter] at hY
  have hxp : x ≠ p := fun h => hxZ (h ▸ hp)
  obtain ⟨a, hax, hap, he⟩ := third (hL.1 Y hY.1.1) hY.1.2 hY.2 hxp
  refine ⟨a, hax, hap, ?_, he ▸ hY.1.1, he⟩
  intro haZ
  have h1 := hone Y hY.1.1 hY.1.2
  have h2 : 2 ≤ (Y ∩ Z).card := by
    have hsub : ({p, a} : Finset α) ⊆ Y ∩ Z := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact mem_inter.mpr ⟨hY.2, hp⟩
      · rw [h]; exact mem_inter.mpr ⟨by rw [he]; simp, haZ⟩
    have := card_le_card hsub
    rw [card_pair (Ne.symm hap)] at this
    exact this
  omega

lemma indep_core {L : Finset (Finset α)} (hL : IsSF 3 L) {x p q r : α} {Z : Finset α}
    (hxZ : x ∉ Z) (hp : p ∈ Z) (hq : q ∈ Z) (hr : r ∈ Z) (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hone : ∀ Y ∈ L, x ∈ Y → (Y ∩ Z).card ≤ 1)
    (h1 : ((L.filter (fun A => x ∈ A)).filter (fun A => p ∈ A)).card = 2)
    (h2 : ((L.filter (fun A => x ∈ A)).filter (fun A => q ∈ A)).card = 2)
    (h3 : 1 ≤ ((L.filter (fun A => x ∈ A)).filter (fun A => r ∈ A)).card) : False := by
  obtain ⟨Y1, Y1', hne1, e1⟩ := card_eq_two.mp h1
  obtain ⟨Y2, Y2', hne2, e2⟩ := card_eq_two.mp h2
  obtain ⟨Y3, hY3⟩ := card_pos.mp h3
  have m1 : Y1 ∈ (L.filter (fun A => x ∈ A)).filter (fun A => p ∈ A) := by rw [e1]; simp
  have m1' : Y1' ∈ (L.filter (fun A => x ∈ A)).filter (fun A => p ∈ A) := by rw [e1]; simp
  have m2 : Y2 ∈ (L.filter (fun A => x ∈ A)).filter (fun A => q ∈ A) := by rw [e2]; simp
  have m2' : Y2' ∈ (L.filter (fun A => x ∈ A)).filter (fun A => q ∈ A) := by rw [e2]; simp
  obtain ⟨a1, a1x, a1p, a1Z, a1L, a1e⟩ := get_third hL hxZ hp hone m1
  obtain ⟨b1, b1x, b1p, b1Z, b1L, b1e⟩ := get_third hL hxZ hp hone m1'
  obtain ⟨a2, a2x, a2q, a2Z, a2L, a2e⟩ := get_third hL hxZ hq hone m2
  obtain ⟨b2, b2x, b2q, b2Z, b2L, b2e⟩ := get_third hL hxZ hq hone m2'
  obtain ⟨a3, a3x, a3r, a3Z, a3L, -⟩ := get_third hL hxZ hr hone hY3
  have hxp : x ≠ p := fun h => hxZ (h ▸ hp)
  have hxq : x ≠ q := fun h => hxZ (h ▸ hq)
  have hxr : x ≠ r := fun h => hxZ (h ▸ hr)
  have nab1 : a1 ≠ b1 := by intro h; apply hne1; rw [a1e, b1e, h]
  have nab2 : a2 ≠ b2 := by intro h; apply hne2; rw [a2e, b2e, h]
  have ne : ∀ {a t : α}, a ∉ Z → t ∈ Z → ¬a = t := fun ha ht h => ha (h ▸ ht)
  exact sdr_contra hL (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil]
      grind)
    ⟨a1x, a1p, ne a1Z hq, ne a1Z hr⟩ ⟨b1x, b1p, ne b1Z hq, ne b1Z hr⟩
    ⟨a2x, ne a2Z hp, a2q, ne a2Z hr⟩ ⟨b2x, ne b2Z hp, b2q, ne b2Z hr⟩
    ⟨a3x, ne a3Z hp, ne a3Z hq, a3r⟩ nab1 nab2 a1L b1L a2L b2L a3L

lemma indep_contra {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {x : α}
    {Z : Finset α} (hZ : Z ∈ L) (hxZ : x ∉ Z)
    (hone : ∀ Y ∈ L, x ∈ Y → (Y ∩ Z).card ≤ 1) (h5 : 5 ≤ degree L x) : False := by
  obtain ⟨u, v, w, huv, huw, hvw, hZe⟩ := card_eq_three.mp (hL.1 Z hZ)
  have hu : u ∈ Z := by rw [hZe]; simp
  have hv : v ∈ Z := by rw [hZe]; simp
  have hw : w ∈ Z := by rw [hZe]; simp
  have hxu : x ≠ u := fun h => hxZ (h ▸ hu)
  have hxv : x ≠ v := fun h => hxZ (h ▸ hv)
  have hxw : x ≠ w := fun h => hxZ (h ▸ hw)
  have hcov : L.filter (fun A => x ∈ A) ⊆
      ((L.filter (fun A => x ∈ A)).filter (fun A => u ∈ A) ∪
        (L.filter (fun A => x ∈ A)).filter (fun A => v ∈ A)) ∪
        (L.filter (fun A => x ∈ A)).filter (fun A => w ∈ A) := by
    intro Y hY
    obtain ⟨t, ht⟩ := hI Y (mem_filter.mp hY).1 Z hZ
    rw [mem_inter, hZe] at ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_union]
    rcases ht with ⟨htY, h | h | h⟩
    · rw [h] at htY; exact Or.inl (Or.inl (mem_filter.mpr ⟨hY, htY⟩))
    · rw [h] at htY; exact Or.inl (Or.inr (mem_filter.mpr ⟨hY, htY⟩))
    · rw [h] at htY; exact Or.inr (mem_filter.mpr ⟨hY, htY⟩)
  have c1 : ((L.filter (fun A => x ∈ A)).filter (fun A => u ∈ A)).card ≤ 2 := by
    rw [filter_filter]; exact codeg_le_two hL hxu
  have c2 : ((L.filter (fun A => x ∈ A)).filter (fun A => v ∈ A)).card ≤ 2 := by
    rw [filter_filter]; exact codeg_le_two hL hxv
  have c3 : ((L.filter (fun A => x ∈ A)).filter (fun A => w ∈ A)).card ≤ 2 := by
    rw [filter_filter]; exact codeg_le_two hL hxw
  have s1 := card_le_card hcov
  have s2 := card_union_le (((L.filter (fun A => x ∈ A)).filter (fun A => u ∈ A) ∪
        (L.filter (fun A => x ∈ A)).filter (fun A => v ∈ A)))
        ((L.filter (fun A => x ∈ A)).filter (fun A => w ∈ A))
  have s3 := card_union_le ((L.filter (fun A => x ∈ A)).filter (fun A => u ∈ A))
        ((L.filter (fun A => x ∈ A)).filter (fun A => v ∈ A))
  have hd : 5 ≤ (L.filter fun A => x ∈ A).card := h5
  by_cases hcu : ((L.filter (fun A => x ∈ A)).filter (fun A => u ∈ A)).card = 2
  · by_cases hcv : ((L.filter (fun A => x ∈ A)).filter (fun A => v ∈ A)).card = 2
    · exact indep_core hL hxZ hu hv hw huv huw hvw hone hcu hcv (by omega)
    · exact indep_core hL hxZ hu hw hv huw huv (Ne.symm hvw) hone hcu (by omega) (by omega)
  · exact indep_core hL hxZ hv hw hu hvw (Ne.symm huv) (Ne.symm huw) hone (by omega) (by omega)
      (by omega)

lemma star_le_five {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {x : α}
    {Z : Finset α} (hZ : Z ∈ L) (hxZ : x ∉ Z) {Y0 : Finset α} (hY0 : Y0 ∈ L) (hxY0 : x ∈ Y0)
    (h2 : 2 ≤ (Y0 ∩ Z).card) : degree L x ≤ 5 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (Y0 ∩ Z).card)
  rw [mem_inter] at hp hq
  obtain ⟨r, hrp, hrq, hZe⟩ := third (hL.1 Z hZ) hp.2 hq.2 hpq
  have hr : r ∈ Z := by rw [hZe]; simp
  have hxp : x ≠ p := fun h => hxZ (h ▸ hp.2)
  have hxq : x ≠ q := fun h => hxZ (h ▸ hq.2)
  have hxr : x ≠ r := fun h => hxZ (h ▸ hr)
  have hcov : L.filter (fun A => x ∈ A) ⊆ ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
      (L.filter (fun A => x ∈ A ∧ q ∈ A))) ∪ (L.filter (fun A => x ∈ A ∧ r ∈ A)) := by
    intro Y hY
    rw [mem_filter] at hY
    obtain ⟨t, ht⟩ := hI Y hY.1 Z hZ
    rw [mem_inter, hZe] at ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_union, mem_filter]
    rcases ht with ⟨htY, h | h | h⟩
    · rw [h] at htY; exact Or.inl (Or.inl ⟨hY.1, hY.2, htY⟩)
    · rw [h] at htY; exact Or.inl (Or.inr ⟨hY.1, hY.2, htY⟩)
    · rw [h] at htY; exact Or.inr ⟨hY.1, hY.2, htY⟩
  have hint : 1 ≤ ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∩
      (L.filter (fun A => x ∈ A ∧ q ∈ A))).card := by
    apply card_pos.mpr
    exact ⟨Y0, mem_inter.mpr ⟨mem_filter.mpr ⟨hY0, hxY0, hp.1⟩, mem_filter.mpr ⟨hY0, hxY0, hq.1⟩⟩⟩
  have c1 := codeg_le_two hL hxp
  have c2 := codeg_le_two hL hxq
  have c3 := codeg_le_two hL hxr
  have u1 := card_union_add_card_inter (L.filter (fun A => x ∈ A ∧ p ∈ A))
    (L.filter (fun A => x ∈ A ∧ q ∈ A))
  have u2 := card_union_le ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
    (L.filter (fun A => x ∈ A ∧ q ∈ A))) (L.filter (fun A => x ∈ A ∧ r ∈ A))
  have := card_le_card hcov
  unfold degree
  omega

lemma erase_pair {Y : Finset α} {x : α} (hY : Y.card = 3) (hx : x ∈ Y) :
    ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ∈ Y ∧ b ∈ Y ∧ ∀ z ∈ Y, z = x ∨ z = a ∨ z = b := by
  have h2 : (Y.erase x).card = 2 := by rw [card_erase_of_mem hx, hY]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h2
  have ha : a ∈ Y.erase x := by rw [he]; simp
  have hb : b ∈ Y.erase x := by rw [he]; simp
  rw [mem_erase] at ha hb
  refine ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2, fun z hz => ?_⟩
  by_cases hzx : z = x
  · exact Or.inl hzx
  · have : z ∈ Y.erase x := mem_erase.mpr ⟨hzx, hz⟩
    rw [he] at this
    simp only [mem_insert, mem_singleton] at this
    exact Or.inr this

lemma inter_x {Y Y' : Finset α} {x a b : α} (hs : ∀ z ∈ Y, z = x ∨ z = a ∨ z = b)
    (hx' : x ∈ Y') (hx : x ∈ Y) (ha : a ∉ Y') (hb : b ∉ Y') : Y ∩ Y' = {x} := by
  ext z
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hz, hz'⟩
    rcases hs z hz with h | h | h
    · exact h
    · subst h; exact absurd hz' ha
    · subst h; exact absurd hz' hb
  · rintro rfl; exact ⟨hx, hx'⟩

lemma pair_union_le {L : Finset (Finset α)} (hL : IsSF 3 L) {x a b : α}
    (hall : ∀ Y ∈ L, x ∈ Y) (hax : a ≠ x) (hbx : b ≠ x) {Y1 : Finset α} (hY1 : Y1 ∈ L)
    (haY : a ∈ Y1) (hbY : b ∈ Y1) :
    (L.filter (fun A => a ∈ A) ∪ L.filter (fun A => b ∈ A)).card ≤ 3 := by
  have u := card_union_add_card_inter (L.filter (fun A => a ∈ A)) (L.filter (fun A => b ∈ A))
  have i1 : 1 ≤ (L.filter (fun A => a ∈ A) ∩ L.filter (fun A => b ∈ A)).card :=
    card_pos.mpr ⟨Y1, by simp [hY1, haY, hbY]⟩
  have red : ∀ c : α, c ≠ x → (L.filter (fun A => c ∈ A)).card ≤ 2 := by
    intro c hc
    have e : L.filter (fun A => c ∈ A) = L.filter (fun A => x ∈ A ∧ c ∈ A) := by
      apply filter_congr; intro A hA; simp [hall A hA]
    rw [e]; exact codeg_le_two hL (Ne.symm hc)
  have c1 := red a hax
  have c2 := red b hbx
  omega

lemma star_bound {L : Finset (Finset α)} (hL : IsSF 3 L) {x : α} (hall : ∀ Y ∈ L, x ∈ Y) :
    L.card ≤ 6 := by
  by_contra hc
  push Not at hc
  obtain ⟨Y1, hY1⟩ : L.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, b, hab, hax, hbx, haY, hbY, hY1s⟩ := erase_pair (hL.1 Y1 hY1) (hall Y1 hY1)
  have cab := pair_union_le hL hall hax hbx hY1 haY hbY
  obtain ⟨Y2, hY2, hY2n⟩ : ∃ Y2 ∈ L,
      Y2 ∉ (L.filter (fun A => a ∈ A) ∪ L.filter (fun A => b ∈ A)) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show L ⊆ _ from hcon)
    omega
  simp only [mem_union, mem_filter, not_or, not_and] at hY2n
  have haY2 : a ∉ Y2 := hY2n.1 hY2
  have hbY2 : b ∉ Y2 := hY2n.2 hY2
  obtain ⟨c, d, hcd, hcx, hdx, hcY, hdY, hY2s⟩ := erase_pair (hL.1 Y2 hY2) (hall Y2 hY2)
  have ccd := pair_union_le hL hall hcx hdx hY2 hcY hdY
  obtain ⟨Y3, hY3, hY3n⟩ : ∃ Y3 ∈ L,
      Y3 ∉ (L.filter (fun A => a ∈ A) ∪ L.filter (fun A => b ∈ A)) ∪
        (L.filter (fun A => c ∈ A) ∪ L.filter (fun A => d ∈ A)) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show L ⊆ _ from hcon)
    have := card_union_le (L.filter (fun A => a ∈ A) ∪ L.filter (fun A => b ∈ A))
      (L.filter (fun A => c ∈ A) ∪ L.filter (fun A => d ∈ A))
    omega
  simp only [mem_union, mem_filter, not_or, not_and] at hY3n
  have haY3 : a ∉ Y3 := hY3n.1.1 hY3
  have hbY3 : b ∉ Y3 := hY3n.1.2 hY3
  have hcY3 : c ∉ Y3 := hY3n.2.1 hY3
  have hdY3 : d ∉ Y3 := hY3n.2.2 hY3
  have i12 : Y1 ∩ Y2 = {x} := inter_x hY1s (hall Y2 hY2) (hall Y1 hY1) haY2 hbY2
  have i13 : Y1 ∩ Y3 = {x} := inter_x hY1s (hall Y3 hY3) (hall Y1 hY1) haY3 hbY3
  have i23 : Y2 ∩ Y3 = {x} := inter_x hY2s (hall Y3 hY3) (hall Y2 hY2) hcY3 hdY3
  apply hL.2 Y1 hY1 Y2 hY2 Y3 hY3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact haY2 (h ▸ haY)
  · intro h; exact haY3 (h ▸ haY)
  · intro h; exact hcY3 (h ▸ hcY)
  · rw [i12, i13]
  · rw [i13, i23]

lemma inj_bound {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {x : α}
    (h5 : 5 ≤ degree L x) :
    (L.filter fun A => ¬ x ∈ A).card ≤ (L.filter fun A => x ∈ A).card := by
  have hex : ∀ Z ∈ L.filter (fun A => ¬ x ∈ A), ∃ Y ∈ L.filter (fun A => x ∈ A),
      2 ≤ (Y ∩ Z).card := by
    intro Z hZ
    rw [mem_filter] at hZ
    by_contra hcon
    push Not at hcon
    exact indep_contra hL hI hZ.1 hZ.2
      (fun Y hY hxY => by have := hcon Y (mem_filter.mpr ⟨hY, hxY⟩); omega) h5
  choose! f hf hf2 using hex
  apply Finset.card_le_card_of_injOn f
  · intro Z hZ; exact hf Z hZ
  · intro Z hZ Z' hZ' he
    have hZm : Z ∈ L.filter (fun A => ¬ x ∈ A) := hZ
    have hZm' : Z' ∈ L.filter (fun A => ¬ x ∈ A) := hZ'
    have hY := hf Z hZm
    have h2 := hf2 Z hZm
    have h2' := hf2 Z' hZm'
    rw [← he] at h2'
    set Y := f Z with hYdef
    rw [mem_filter] at hY hZm hZm'
    by_contra hne
    have hYe : (Y.erase x).card = 2 := by rw [card_erase_of_mem hY.2, hL.1 Y hY.1]
    have hs1 : Y ∩ Z ⊆ Y.erase x := by
      intro z hz
      rw [mem_inter] at hz
      exact mem_erase.mpr ⟨fun h => hZm.2 (h ▸ hz.2), hz.1⟩
    have hs2 : Y ∩ Z' ⊆ Y.erase x := by
      intro z hz
      rw [mem_inter] at hz
      exact mem_erase.mpr ⟨fun h => hZm'.2 (h ▸ hz.2), hz.1⟩
    have e1 : Y ∩ Z = Y.erase x := eq_of_subset_of_card_le hs1 (by omega)
    have e2 : Y ∩ Z' = Y.erase x := eq_of_subset_of_card_le hs2 (by omega)
    obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.mp hYe
    have hp1 : p ∈ Y ∩ Z := by rw [e1, hpqe]; simp
    have hq1 : q ∈ Y ∩ Z := by rw [e1, hpqe]; simp
    have hp2 : p ∈ Y ∩ Z' := by rw [e2, hpqe]; simp
    have hq2 : q ∈ Y ∩ Z' := by rw [e2, hpqe]; simp
    rw [mem_inter] at hp1 hq1 hp2 hq2
    have hc := codeg_le_two hL hpq
    have : 2 < (L.filter fun A => p ∈ A ∧ q ∈ A).card := by
      apply Finset.two_lt_card.mpr
      refine ⟨Y, mem_filter.mpr ⟨hY.1, hp1.1, hq1.1⟩, Z, mem_filter.mpr ⟨hZm.1, hp1.2, hq1.2⟩,
        Z', mem_filter.mpr ⟨hZm'.1, hp2.2, hq2.2⟩, ?_, ?_, hne⟩
      · intro h; exact hZm.2 (h ▸ hY.2)
      · intro h; exact hZm'.2 (h ▸ hY.2)
    omega

lemma low_degree_bound {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L)
    (hd : ∀ x, degree L x < 5) : L.card ≤ 10 := by
  rcases L.eq_empty_or_nonempty with h | ⟨A, hA⟩
  · simp [h]
  obtain ⟨a, b, c, hab, hac, hbc, hAe⟩ := card_eq_three.mp (hL.1 A hA)
  have hsub : L ⊆ insert A ((((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A) ∪ (L.filter (fun B => c ∈ B)).erase A)) := by
    intro B hB
    by_cases hBA : B = A
    · rw [hBA]; exact mem_insert_self _ _
    obtain ⟨t, ht⟩ := hI B hB A hA
    rw [mem_inter, hAe] at ht
    simp only [mem_insert, mem_singleton] at ht
    apply mem_insert_of_mem
    simp only [mem_union, mem_erase, mem_filter]
    rcases ht with ⟨htB, h | h | h⟩
    · rw [h] at htB; exact Or.inl (Or.inl ⟨hBA, hB, htB⟩)
    · rw [h] at htB; exact Or.inl (Or.inr ⟨hBA, hB, htB⟩)
    · rw [h] at htB; exact Or.inr ⟨hBA, hB, htB⟩
  have haA : A ∈ L.filter (fun B => a ∈ B) := mem_filter.mpr ⟨hA, by rw [hAe]; simp⟩
  have hbA : A ∈ L.filter (fun B => b ∈ B) := mem_filter.mpr ⟨hA, by rw [hAe]; simp⟩
  have hcA : A ∈ L.filter (fun B => c ∈ B) := mem_filter.mpr ⟨hA, by rw [hAe]; simp⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le A ((((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A) ∪ (L.filter (fun B => c ∈ B)).erase A))
  have h3 := card_union_le (((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A)) ((L.filter (fun B => c ∈ B)).erase A)
  have h4 := card_union_le ((L.filter (fun B => a ∈ B)).erase A)
    ((L.filter (fun B => b ∈ B)).erase A)
  have e1 := card_erase_of_mem haA
  have e2 := card_erase_of_mem hbA
  have e3 := card_erase_of_mem hcA
  have da := hd a
  have db := hd b
  have dc := hd c
  simp only [degree] at da db dc
  omega

/-- First conjunct of Proposition 3.2: an intersecting SF3 family has at most ten members. -/
theorem bound10 {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) :
    L.card ≤ 10 := by
  by_cases hx : ∃ x, 5 ≤ degree L x
  · obtain ⟨x, hx5⟩ := hx
    have hsplit := card_filter_add_card_filter_not (s := L) (fun A => x ∈ A)
    by_cases hN : ∃ Z ∈ L, x ∉ Z
    · obtain ⟨Z, hZ, hxZ⟩ := hN
      have hY0 : ∃ Y0 ∈ L, x ∈ Y0 ∧ 2 ≤ (Y0 ∩ Z).card := by
        by_contra hcon
        push Not at hcon
        exact indep_contra hL hI hZ hxZ (fun Y hY hxY => by have := hcon Y hY hxY; omega) hx5
      obtain ⟨Y0, hY0L, hxY0, h2⟩ := hY0
      have hS5 := star_le_five hL hI hZ hxZ hY0L hxY0 h2
      have hinj := inj_bound hL hI hx5
      unfold degree at hS5
      omega
    · push Not at hN
      have := star_bound hL hN
      omega
  · push Not at hx
    exact low_degree_bound hL hI hx

lemma meets {W : Finset α} {x a b : α} (h : (W ∩ {x, a, b}).Nonempty) (hx : x ∉ W) :
    a ∈ W ∨ b ∈ W := by
  obtain ⟨y, hy⟩ := h
  rw [mem_inter] at hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with ⟨hyW, h | h | h⟩
  · exact absurd (h ▸ hyW) hx
  · exact Or.inl (h ▸ hyW)
  · exact Or.inr (h ▸ hyW)

lemma no4 {W : Finset α} {a b c d : α} (hW : W.card = 3) (h : [a, b, c, d].Nodup)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W) : False := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ W := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at h
  have h4 : ({a, b, c, d} : Finset α).card = 4 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; grind),
      card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; grind),
      card_pair (by grind)]
  omega

lemma eq3 {W : Finset α} {a b c : α} (hW : W.card = 3) (h : [a, b, c].Nodup)
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) : W = {a, b, c} := by
  have hsub : ({a, b, c} : Finset α) ⊆ W := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at h
  have h3 : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; grind),
      card_pair (by grind)]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

lemma star5_data {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {x : α}
    (hx5 : 5 ≤ degree L x) (h7 : 7 ≤ L.card) :
    ∃ p q r p' q' r1 r2 : α,
      (x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧
      (p' ≠ x ∧ p' ≠ p ∧ p' ≠ q ∧ p' ≠ r) ∧ (q' ≠ x ∧ q' ≠ q ∧ q' ≠ p ∧ q' ≠ r) ∧
      (r1 ≠ x ∧ r1 ≠ r ∧ r1 ≠ p ∧ r1 ≠ q) ∧ (r2 ≠ x ∧ r2 ≠ r ∧ r2 ≠ p ∧ r2 ≠ q) ∧ r1 ≠ r2 ∧
      ({x, p, q} : Finset α) ∈ L ∧ ({x, p, p'} : Finset α) ∈ L ∧ ({x, q, q'} : Finset α) ∈ L ∧
      ({x, r, r1} : Finset α) ∈ L ∧ ({x, r, r2} : Finset α) ∈ L ∧
      (∀ A ∈ L, x ∈ A → A = {x, p, q} ∨ A = {x, p, p'} ∨ A = {x, q, q'} ∨ A = {x, r, r1} ∨
        A = {x, r, r2}) := by
  have hN : ∃ Z ∈ L, x ∉ Z := by
    by_contra hcon
    push Not at hcon
    have := star_bound hL hcon
    omega
  obtain ⟨Z, hZ, hxZ⟩ := hN
  have hY0 : ∃ Y0 ∈ L, x ∈ Y0 ∧ 2 ≤ (Y0 ∩ Z).card := by
    by_contra hcon
    push Not at hcon
    exact indep_contra hL hI hZ hxZ (fun Y hY hxY => by have := hcon Y hY hxY; omega) hx5
  obtain ⟨Y0, hY0, hxY0, h2⟩ := hY0
  have hd5 : (L.filter fun A => x ∈ A).card = 5 :=
    le_antisymm (star_le_five hL hI hZ hxZ hY0 hxY0 h2) hx5
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (Y0 ∩ Z).card)
  rw [mem_inter] at hp hq
  obtain ⟨r, hrp, hrq, hZe⟩ := third (hL.1 Z hZ) hp.2 hq.2 hpq
  have hr : r ∈ Z := by rw [hZe]; simp
  have hxp : x ≠ p := fun h => hxZ (h ▸ hp.2)
  have hxq : x ≠ q := fun h => hxZ (h ▸ hq.2)
  have hxr : x ≠ r := fun h => hxZ (h ▸ hr)
  obtain ⟨a0, ha0x, ha0p, hY0e⟩ := third (hL.1 Y0 hY0) hxY0 hp.1 hxp
  have ha0q : a0 = q := by
    have := hq.1
    rw [hY0e] at this
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h.symm hxq
    · exact absurd h.symm hpq
    · exact h.symm
  rw [ha0q] at hY0e
  have hcov : L.filter (fun A => x ∈ A) ⊆ ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
      (L.filter (fun A => x ∈ A ∧ q ∈ A))) ∪ (L.filter (fun A => x ∈ A ∧ r ∈ A)) := by
    intro Y hY
    rw [mem_filter] at hY
    obtain ⟨t, ht⟩ := hI Y hY.1 Z hZ
    rw [mem_inter, hZe] at ht
    simp only [mem_insert, mem_singleton] at ht
    simp only [mem_union, mem_filter]
    rcases ht with ⟨htY, h | h | h⟩
    · rw [h] at htY; exact Or.inl (Or.inl ⟨hY.1, hY.2, htY⟩)
    · rw [h] at htY; exact Or.inl (Or.inr ⟨hY.1, hY.2, htY⟩)
    · rw [h] at htY; exact Or.inr ⟨hY.1, hY.2, htY⟩
  have hY0p : Y0 ∈ L.filter (fun A => x ∈ A ∧ p ∈ A) := mem_filter.mpr ⟨hY0, hxY0, hp.1⟩
  have hY0q : Y0 ∈ L.filter (fun A => x ∈ A ∧ q ∈ A) := mem_filter.mpr ⟨hY0, hxY0, hq.1⟩
  have hint : 1 ≤ ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∩
      (L.filter (fun A => x ∈ A ∧ q ∈ A))).card :=
    card_pos.mpr ⟨Y0, mem_inter.mpr ⟨hY0p, hY0q⟩⟩
  have c1 := codeg_le_two hL hxp
  have c2 := codeg_le_two hL hxq
  have c3 := codeg_le_two hL hxr
  have u1 := card_union_add_card_inter (L.filter (fun A => x ∈ A ∧ p ∈ A))
    (L.filter (fun A => x ∈ A ∧ q ∈ A))
  have u2 := card_union_add_card_inter ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
    (L.filter (fun A => x ∈ A ∧ q ∈ A))) (L.filter (fun A => x ∈ A ∧ r ∈ A))
  have s0 := card_le_card hcov
  have eSp : (L.filter (fun A => x ∈ A ∧ p ∈ A)).card = 2 := by omega
  have eSq : (L.filter (fun A => x ∈ A ∧ q ∈ A)).card = 2 := by omega
  have eSr : (L.filter (fun A => x ∈ A ∧ r ∈ A)).card = 2 := by omega
  have eI : ((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∩
      (L.filter (fun A => x ∈ A ∧ q ∈ A))).card = 1 := by omega
  have eI2 : (((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪ (L.filter (fun A => x ∈ A ∧ q ∈ A))) ∩
      (L.filter (fun A => x ∈ A ∧ r ∈ A))).card = 0 := by omega
  rw [card_eq_zero] at eI2
  obtain ⟨K, hK⟩ := card_eq_one.mp eI
  have hKY0 : Y0 = K := by
    have : Y0 ∈ (L.filter (fun A => x ∈ A ∧ p ∈ A)) ∩ (L.filter (fun A => x ∈ A ∧ q ∈ A)) :=
      mem_inter.mpr ⟨hY0p, hY0q⟩
    rw [hK] at this; simpa using this
  have pq_only : ∀ A ∈ L, x ∈ A → p ∈ A → q ∈ A → A = Y0 := by
    intro A hA hxA hpA hqA
    have : A ∈ (L.filter (fun A => x ∈ A ∧ p ∈ A)) ∩ (L.filter (fun A => x ∈ A ∧ q ∈ A)) :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hA, hxA, hpA⟩, mem_filter.mpr ⟨hA, hxA, hqA⟩⟩
    rw [hK, mem_singleton] at this
    rw [this, hKY0]
  have no_r : ∀ A ∈ L, x ∈ A → r ∈ A → p ∉ A ∧ q ∉ A := by
    intro A hA hxA hrA
    constructor
    · intro hpA
      have : A ∈ (((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
          (L.filter (fun A => x ∈ A ∧ q ∈ A))) ∩ (L.filter (fun A => x ∈ A ∧ r ∈ A))) :=
        mem_inter.mpr ⟨mem_union.mpr (Or.inl (mem_filter.mpr ⟨hA, hxA, hpA⟩)),
          mem_filter.mpr ⟨hA, hxA, hrA⟩⟩
      rw [eI2] at this; exact notMem_empty _ this
    · intro hqA
      have : A ∈ (((L.filter (fun A => x ∈ A ∧ p ∈ A)) ∪
          (L.filter (fun A => x ∈ A ∧ q ∈ A))) ∩ (L.filter (fun A => x ∈ A ∧ r ∈ A))) :=
        mem_inter.mpr ⟨mem_union.mpr (Or.inr (mem_filter.mpr ⟨hA, hxA, hqA⟩)),
          mem_filter.mpr ⟨hA, hxA, hrA⟩⟩
      rw [eI2] at this; exact notMem_empty _ this
  obtain ⟨Yp, hYpe⟩ := card_eq_one.mp (by rw [card_erase_of_mem hY0p, eSp] :
    ((L.filter (fun A => x ∈ A ∧ p ∈ A)).erase Y0).card = 1)
  obtain ⟨Yq, hYqe⟩ := card_eq_one.mp (by rw [card_erase_of_mem hY0q, eSq] :
    ((L.filter (fun A => x ∈ A ∧ q ∈ A)).erase Y0).card = 1)
  obtain ⟨Yr1, Yr2, hYr12, hSre⟩ := card_eq_two.mp eSr
  have hYp : Yp ∈ (L.filter (fun A => x ∈ A ∧ p ∈ A)).erase Y0 := by rw [hYpe]; simp
  have hYq : Yq ∈ (L.filter (fun A => x ∈ A ∧ q ∈ A)).erase Y0 := by rw [hYqe]; simp
  have hYr1 : Yr1 ∈ L.filter (fun A => x ∈ A ∧ r ∈ A) := by rw [hSre]; simp
  have hYr2 : Yr2 ∈ L.filter (fun A => x ∈ A ∧ r ∈ A) := by rw [hSre]; simp
  rw [mem_erase, mem_filter] at hYp hYq
  rw [mem_filter] at hYr1 hYr2
  have hqYp : q ∉ Yp := fun h => hYp.1 (pq_only Yp hYp.2.1 hYp.2.2.1 hYp.2.2.2 h)
  have hpYq : p ∉ Yq := fun h => hYq.1 (pq_only Yq hYq.2.1 hYq.2.2.1 h hYq.2.2.2)
  have hrYp : r ∉ Yp := fun h => (no_r Yp hYp.2.1 hYp.2.2.1 h).1 hYp.2.2.2
  have hrYq : r ∉ Yq := fun h => (no_r Yq hYq.2.1 hYq.2.2.1 h).2 hYq.2.2.2
  have n1 := no_r Yr1 hYr1.1 hYr1.2.1 hYr1.2.2
  have n2 := no_r Yr2 hYr2.1 hYr2.2.1 hYr2.2.2
  obtain ⟨p', hp'x, hp'p, hYpe'⟩ := third (hL.1 Yp hYp.2.1) hYp.2.2.1 hYp.2.2.2 hxp
  obtain ⟨q', hq'x, hq'q, hYqe'⟩ := third (hL.1 Yq hYq.2.1) hYq.2.2.1 hYq.2.2.2 hxq
  obtain ⟨r1, hr1x, hr1r, hYr1e⟩ := third (hL.1 Yr1 hYr1.1) hYr1.2.1 hYr1.2.2 hxr
  obtain ⟨r2, hr2x, hr2r, hYr2e⟩ := third (hL.1 Yr2 hYr2.1) hYr2.2.1 hYr2.2.2 hxr
  have inY : ∀ {Y : Finset α} {a b c : α}, Y = {a, b, c} → c ∈ Y := by
    intro Y a b c h; rw [h]; simp
  refine ⟨p, q, r, p', q', r1, r2, ⟨hxp, hxq, hxr, hpq, Ne.symm hrp, Ne.symm hrq⟩,
    ⟨hp'x, hp'p, fun h => hqYp (h ▸ inY hYpe'), fun h => hrYp (h ▸ inY hYpe')⟩,
    ⟨hq'x, hq'q, fun h => hpYq (h ▸ inY hYqe'), fun h => hrYq (h ▸ inY hYqe')⟩,
    ⟨hr1x, hr1r, fun h => n1.1 (h ▸ inY hYr1e), fun h => n1.2 (h ▸ inY hYr1e)⟩,
    ⟨hr2x, hr2r, fun h => n2.1 (h ▸ inY hYr2e), fun h => n2.2 (h ▸ inY hYr2e)⟩,
    fun h => hYr12 (by rw [hYr1e, hYr2e, h]),
    hY0e ▸ hY0, hYpe' ▸ hYp.2.1, hYqe' ▸ hYq.2.1, hYr1e ▸ hYr1.1, hYr2e ▸ hYr2.1, ?_⟩
  intro A hA hxA
  have hAc := hcov (mem_filter.mpr ⟨hA, hxA⟩)
  simp only [mem_union] at hAc
  rcases hAc with (hAp | hAq) | hAr
  · by_cases hA0 : A = Y0
    · left; rw [hA0, hY0e]
    · have : A ∈ (L.filter (fun A => x ∈ A ∧ p ∈ A)).erase Y0 := mem_erase.mpr ⟨hA0, hAp⟩
      rw [hYpe, mem_singleton] at this
      right; left; rw [this, hYpe']
  · by_cases hA0 : A = Y0
    · left; rw [hA0, hY0e]
    · have : A ∈ (L.filter (fun A => x ∈ A ∧ q ∈ A)).erase Y0 := mem_erase.mpr ⟨hA0, hAq⟩
      rw [hYqe, mem_singleton] at this
      right; right; left; rw [this, hYqe']
  · rw [hSre] at hAr
    simp only [mem_insert, mem_singleton] at hAr
    rcases hAr with h | h
    · right; right; right; left; rw [h, hYr1e]
    · right; right; right; right; rw [h, hYr2e]

lemma prop_k3 {P Q T R R1 R2 : Prop} (w1 : P ∨ Q) (w2 : P ∨ T) (w3 : Q ∨ T) (w4 : R ∨ R1)
    (w5 : R ∨ R2) (n3 : ¬(P ∧ Q ∧ R1 ∧ R2))
    (n4 : ¬(P ∧ T ∧ R1 ∧ R2)) (n5 : ¬(Q ∧ T ∧ R1 ∧ R2)) :
    (P ∧ Q ∧ R) ∨ (P ∧ T ∧ R) ∨ (Q ∧ T ∧ R) := by
  have two : (P ∧ Q) ∨ (P ∧ T) ∨ (Q ∧ T) := by
    rcases w1 with hP | hQ
    · rcases w3 with hQ | hT
      · exact Or.inl ⟨hP, hQ⟩
      · exact Or.inr (Or.inl ⟨hP, hT⟩)
    · rcases w2 with hP | hT
      · exact Or.inl ⟨hP, hQ⟩
      · exact Or.inr (Or.inr ⟨hQ, hT⟩)
  have hR : R := by
    rcases w4 with h | h1
    · exact h
    rcases w5 with h | h2
    · exact h
    rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd ⟨a, b, h1, h2⟩ n3
    · exact absurd ⟨a, b, h1, h2⟩ n4
    · exact absurd ⟨a, b, h1, h2⟩ n5
  rcases two with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, b, hR⟩
  · exact Or.inr (Or.inl ⟨a, b, hR⟩)
  · exact Or.inr (Or.inr ⟨a, b, hR⟩)

lemma prop_c5 {P Q Q' R P' : Prop} (w1 : P ∨ Q) (w2 : P ∨ P') (w3 : Q ∨ Q') (w4 : R ∨ P')
    (w5 : R ∨ Q') :
    (P ∧ Q ∧ R) ∨ (P ∧ Q' ∧ R) ∨ (P ∧ Q' ∧ P') ∨ (Q ∧ Q' ∧ P') ∨ (Q ∧ R ∧ P') := by
  by_cases hR : R
  · by_cases hP : P
    · by_cases hQ : Q
      · exact Or.inl ⟨hP, hQ, hR⟩
      · exact Or.inr (Or.inl ⟨hP, w3.resolve_left hQ, hR⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w1.resolve_left hP, hR, w2.resolve_left hP⟩)))
  · have hP' := w4.resolve_left hR
    have hQ' := w5.resolve_left hR
    by_cases hP : P
    · exact Or.inr (Or.inr (Or.inl ⟨hP, hQ', hP'⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w1.resolve_left hP, hQ', hP'⟩)))

lemma classify {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {x : α}
    (hx5 : 5 ≤ degree L x) (h7 : 7 ≤ L.card) :
    (∃ p q q' r p' : α, [x, p, q, q', r, p'].Nodup ∧
      L ⊆ {{x, p, q}, {x, p, p'}, {x, q, q'}, {x, r, q'}, {x, r, p'},
        {p, q, r}, {p, q', r}, {p, q', p'}, {q, q', p'}, {q, r, p'}}) ∨
    (∃ p q t r a b : α, [x, p, q, t, r, a, b].Nodup ∧
      L ⊆ {{x, p, q}, {x, p, t}, {x, q, t}, {x, r, a}, {x, r, b},
        {p, q, r}, {p, t, r}, {q, t, r}}) := by
  obtain ⟨p, q, r, p', q', r1, r2, ⟨hxp, hxq, hxr, hpq, hpr, hqr⟩,
    ⟨hp'x, hp'p, hp'q, hp'r⟩, ⟨hq'x, hq'q, hq'p, hq'r⟩, ⟨hr1x, hr1r, hr1p, hr1q⟩,
    ⟨hr2x, hr2r, hr2p, hr2q⟩, hr12, m0, mp, mq, mr1, mr2, hstar⟩ :=
    star5_data hL hI hx5 h7
  have cov : ∀ W ∈ L, x ∉ W → (p ∈ W ∨ q ∈ W) ∧ (p ∈ W ∨ p' ∈ W) ∧ (q ∈ W ∨ q' ∈ W) ∧
      (r ∈ W ∨ r1 ∈ W) ∧ (r ∈ W ∨ r2 ∈ W) := by
    intro W hW hxW
    exact ⟨meets (hI W hW _ m0) hxW, meets (hI W hW _ mp) hxW, meets (hI W hW _ mq) hxW,
      meets (hI W hW _ mr1) hxW, meets (hI W hW _ mr2) hxW⟩
  by_cases hpq' : p' = q'
  · -- triangle p q p' and path r1 - r - r2
    subst hpq'
    have hr1t : r1 ≠ p' := by
      intro h; subst h
      exact hL.2 _ mp _ mq _ mr1 (sf_three_xa (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        grind))
    have hr2t : r2 ≠ p' := by
      intro h; subst h
      exact hL.2 _ mp _ mq _ mr2 (sf_three_xa (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        grind))
    right
    refine ⟨p, q, p', r, r1, r2, by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil]
      grind, ?_⟩
    intro A hA
    by_cases hxA : x ∈ A
    · rcases hstar A hA hxA with h | h | h | h | h <;> rw [h] <;>
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]
    · obtain ⟨w1, w2, w3, w4, w5⟩ := cov A hA hxA
      have hc := hL.1 A hA
      have n3 : ¬(p ∈ A ∧ q ∈ A ∧ r1 ∈ A ∧ r2 ∈ A) := fun h => no4 hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]; grind) h.1 h.2.1 h.2.2.1 h.2.2.2
      have n4 : ¬(p ∈ A ∧ p' ∈ A ∧ r1 ∈ A ∧ r2 ∈ A) := fun h => no4 hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]; grind) h.1 h.2.1 h.2.2.1 h.2.2.2
      have n5 : ¬(q ∈ A ∧ p' ∈ A ∧ r1 ∈ A ∧ r2 ∈ A) := fun h => no4 hc (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]; grind) h.1 h.2.1 h.2.2.1 h.2.2.2
      have key := prop_k3 w1 w2 w3 w4 w5 n3 n4 n5
      rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rw [eq3 hc (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil]; grind) a b c]
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]
      · rw [eq3 hc (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil]; grind) a b c]
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]
      · rw [eq3 hc (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil]; grind) a b c]
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]
  · -- five-cycle p - q - q' - r - p' - p
    have hr1 : r1 = p' ∨ r1 = q' := by
      by_contra hcon
      push Not at hcon
      exact hL.2 _ mp _ mq _ mr1 (sf_three_x (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        grind))
    have hr2 : r2 = p' ∨ r2 = q' := by
      by_contra hcon
      push Not at hcon
      exact hL.2 _ mp _ mq _ mr2 (sf_three_x (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        grind))
    have hrr : (r1 = p' ∧ r2 = q') ∨ (r1 = q' ∧ r2 = p') := by
      rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hr12
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hr12
    left
    refine ⟨p, q, q', r, p', by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil]
      grind, ?_⟩
    intro A hA
    by_cases hxA : x ∈ A
    · rcases hrr with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2 <;>
      rcases hstar A hA hxA with h | h | h | h | h <;> rw [h] <;>
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]
    · obtain ⟨w1, w2, w3, w4, w5⟩ := cov A hA hxA
      have w45 : (r ∈ A ∨ p' ∈ A) ∧ (r ∈ A ∨ q' ∈ A) := by
        rcases hrr with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst e1 <;> subst e2
        · exact ⟨w4, w5⟩
        · exact ⟨w5, w4⟩
      obtain ⟨w4', w5'⟩ := w45
      have hc := hL.1 A hA
      have key := prop_c5 w1 w2 w3 w4' w5'
      rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      · rw [eq3 hc (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil]; grind) a b c]
        simp only [mem_insert, mem_singleton, true_or, or_true, eq_self_iff_true]

/-! ## Claim A: an intersecting SF3 family with at least eight members has a point of degree ≥ 5 -/

lemma low_deg_k {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L) {k : ℕ}
    (hd : ∀ x, degree L x ≤ k) : L.card ≤ 3 * k + 1 := by
  rcases L.eq_empty_or_nonempty with h | ⟨A, hA⟩
  · simp [h]
  obtain ⟨a, b, c, hab, hac, hbc, hAe⟩ := card_eq_three.mp (hL.1 A hA)
  have hsub : L ⊆ insert A ((((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A) ∪ (L.filter (fun B => c ∈ B)).erase A)) := by
    intro B hB
    by_cases hBA : B = A
    · rw [hBA]; exact mem_insert_self _ _
    obtain ⟨t, ht⟩ := hI B hB A hA
    rw [mem_inter, hAe] at ht
    simp only [mem_insert, mem_singleton] at ht
    apply mem_insert_of_mem
    simp only [mem_union, mem_erase, mem_filter]
    rcases ht with ⟨htB, h | h | h⟩
    · rw [h] at htB; exact Or.inl (Or.inl ⟨hBA, hB, htB⟩)
    · rw [h] at htB; exact Or.inl (Or.inr ⟨hBA, hB, htB⟩)
    · rw [h] at htB; exact Or.inr ⟨hBA, hB, htB⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le A ((((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A) ∪ (L.filter (fun B => c ∈ B)).erase A))
  have h3 := card_union_le (((L.filter (fun B => a ∈ B)).erase A ∪
      (L.filter (fun B => b ∈ B)).erase A)) ((L.filter (fun B => c ∈ B)).erase A)
  have h4 := card_union_le ((L.filter (fun B => a ∈ B)).erase A)
    ((L.filter (fun B => b ∈ B)).erase A)
  have e1 := card_erase_le (s := L.filter (fun B => a ∈ B)) (a := A)
  have e2 := card_erase_le (s := L.filter (fun B => b ∈ B)) (a := A)
  have e3 := card_erase_le (s := L.filter (fun B => c ∈ B)) (a := A)
  have da := hd a
  have db := hd b
  have dc := hd c
  simp only [degree] at da db dc
  omega

lemma deg3_pair {L : Finset (Finset α)} (hL : IsSF 3 L) {x : α} (h3 : 3 ≤ degree L x) :
    ∃ Y ∈ L, ∃ Y' ∈ L, Y ≠ Y' ∧ 2 ≤ (Y ∩ Y').card := by
  unfold degree at h3
  obtain ⟨Y1, h1, Y2, h2, Y3, h3', h12, h13, h23⟩ := two_lt_card.mp (by omega :
    2 < (L.filter (fun A => x ∈ A)).card)
  rw [mem_filter] at h1 h2 h3'
  by_contra hcon
  push Not at hcon
  have key : ∀ {A B : Finset α}, A ∈ L → B ∈ L → A ≠ B → x ∈ A → x ∈ B → A ∩ B = {x} := by
    intro A B hA hB hAB hxA hxB
    have hc := hcon A hA B hB hAB
    have hx : x ∈ A ∩ B := mem_inter.mpr ⟨hxA, hxB⟩
    have hpos := card_pos.mpr ⟨x, hx⟩
    obtain ⟨z, hz⟩ := card_eq_one.mp (by omega : (A ∩ B).card = 1)
    rw [hz] at hx ⊢
    rw [mem_singleton] at hx
    rw [hx]
  exact hL.2 Y1 h1.1 Y2 h2.1 Y3 h3'.1 ⟨h12, h13, h23,
    by rw [key h1.1 h2.1 h12 h1.2 h2.2, key h1.1 h3'.1 h13 h1.2 h3'.2],
    by rw [key h1.1 h3'.1 h13 h1.2 h3'.2, key h2.1 h3'.1 h23 h2.2 h3'.2]⟩

lemma pair_from {L : Finset (Finset α)} (hL : IsSF 3 L) {Y Y' : Finset α} (hY : Y ∈ L)
    (hY' : Y' ∈ L) (hne : Y ≠ Y') (h2 : 2 ≤ (Y ∩ Y').card) :
    ∃ a b c c' : α, [a, b, c, c'].Nodup ∧ ({a, b, c} : Finset α) ∈ L ∧
      ({a, b, c'} : Finset α) ∈ L := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (Y ∩ Y').card)
  rw [mem_inter] at ha hb
  obtain ⟨c, hca, hcb, hYe⟩ := third (hL.1 Y hY) ha.1 hb.1 hab
  obtain ⟨c', hc'a, hc'b, hY'e⟩ := third (hL.1 Y' hY') ha.2 hb.2 hab
  have hcc' : c ≠ c' := by
    intro h
    subst h
    exact hne (hYe.trans hY'e.symm)
  refine ⟨a, b, c, c', ?_, hYe ▸ hY, hY'e ▸ hY'⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil]
  grind

lemma pair_step {L : Finset (Finset α)} (hL3 : ∀ A ∈ L, A.card = 3) (hI : IsIntersecting L)
    (hΔ : ∀ v, degree L v ≤ 4) (h8 : 8 ≤ L.card)
    {a b c c' : α} (hnd : [a, b, c, c'].Nodup) (hP : ({a, b, c} : Finset α) ∈ L)
    (hP' : ({a, b, c'} : Finset α) ∈ L) :
    ∃ y1 y2 : α, [a, b, c, c', y1, y2].Nodup ∧ ({c, c', y1} : Finset α) ∈ L ∧
      ({c, c', y2} : Finset α) ∈ L := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd
  have hsplit := card_filter_add_card_filter_not (s := L) (fun X => a ∈ X ∨ b ∈ X)
  rw [filter_or] at hsplit
  have u := card_union_add_card_inter (L.filter (fun X => a ∈ X)) (L.filter (fun X => b ∈ X))
  have hne : ({a, b, c} : Finset α) ≠ {a, b, c'} := by
    intro h
    have : c ∈ ({a, b, c'} : Finset α) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    grind
  have hint : 2 ≤ (L.filter (fun X => a ∈ X) ∩ L.filter (fun X => b ∈ X)).card := by
    have hsub : ({{a, b, c}, {a, b, c'}} : Finset (Finset α)) ⊆
        L.filter (fun X => a ∈ X) ∩ L.filter (fun X => b ∈ X) := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · simp [hP]
      · simp [hP']
    have := card_le_card hsub
    rw [card_pair hne] at this
    exact this
  have da := hΔ a
  have db := hΔ b
  unfold degree at da db
  obtain ⟨X1, hX1, X2, hX2, hX12⟩ := one_lt_card.mp (by omega :
    1 < (L.filter (fun X => ¬(a ∈ X ∨ b ∈ X))).card)
  rw [mem_filter, not_or] at hX1 hX2
  have get : ∀ X ∈ L, a ∉ X → b ∉ X → c ∈ X ∧ c' ∈ X := by
    intro X hX haX hbX
    exact ⟨(meets (hI X hX _ hP) haX).resolve_left hbX,
      (meets (hI X hX _ hP') haX).resolve_left hbX⟩
  obtain ⟨g1, g1'⟩ := get X1 hX1.1 hX1.2.1 hX1.2.2
  obtain ⟨g2, g2'⟩ := get X2 hX2.1 hX2.2.1 hX2.2.2
  have hcc : c ≠ c' := by grind
  obtain ⟨y1, hy1c, hy1c', hX1e⟩ := third (hL3 X1 hX1.1) g1 g1' hcc
  obtain ⟨y2, hy2c, hy2c', hX2e⟩ := third (hL3 X2 hX2.1) g2 g2' hcc
  have hy1a : y1 ≠ a := fun h => hX1.2.1 (by rw [hX1e, h]; simp)
  have hy1b : y1 ≠ b := fun h => hX1.2.2 (by rw [hX1e, h]; simp)
  have hy2a : y2 ≠ a := fun h => hX2.2.1 (by rw [hX2e, h]; simp)
  have hy2b : y2 ≠ b := fun h => hX2.2.2 (by rw [hX2e, h]; simp)
  have hy12 : y1 ≠ y2 := fun h => hX12 (by rw [hX1e, hX2e, h])
  refine ⟨y1, y2, ?_, hX1e ▸ hX1.1, hX2e ▸ hX2.1⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil]
  grind

lemma five_le {L : Finset (Finset α)} {v : α} {Y1 Y2 Y3 Y4 Y5 : Finset α}
    (h1 : Y1 ∈ L) (h2 : Y2 ∈ L) (h3 : Y3 ∈ L) (h4 : Y4 ∈ L) (h5 : Y5 ∈ L)
    (v1 : v ∈ Y1) (v2 : v ∈ Y2) (v3 : v ∈ Y3) (v4 : v ∈ Y4) (v5 : v ∈ Y5)
    (hnd : [Y1, Y2, Y3, Y4, Y5].Nodup) : 5 ≤ degree L v := by
  have hsub : [Y1, Y2, Y3, Y4, Y5].toFinset ⊆ L.filter (fun A => v ∈ A) := by
    intro Y hY
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hY
    rw [mem_filter]
    rcases hY with rfl | rfl | rfl | rfl | rfl
    · exact ⟨h1, v1⟩
    · exact ⟨h2, v2⟩
    · exact ⟨h3, v3⟩
    · exact ⟨h4, v4⟩
    · exact ⟨h5, v5⟩
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  unfold degree
  simpa using this

lemma ne_of_mem' {X Y : Finset α} {z : α} (h1 : z ∈ X) (h2 : z ∉ Y) : X ≠ Y :=
  fun h => h2 (h ▸ h1)

lemma five_le2 {L : Finset (Finset α)} {v : α} {Y1 Y2 Y3 X1 X2 : Finset α}
    (h1 : Y1 ∈ L) (h2 : Y2 ∈ L) (h3 : Y3 ∈ L) (h4 : X1 ∈ L) (h5 : X2 ∈ L)
    (v1 : v ∈ Y1) (v2 : v ∈ Y2) (v3 : v ∈ Y3) (v4 : v ∈ X1) (v5 : v ∈ X2)
    (n12 : Y1 ≠ Y2) (n13 : Y1 ≠ Y3) (n23 : Y2 ≠ Y3) (m1 : X1 ≠ Y1) (m2 : X1 ≠ Y2)
    (m3 : X1 ≠ Y3) (k1 : X2 ≠ Y1) (k2 : X2 ≠ Y2) (k3 : X2 ≠ Y3) (hX : X1 ≠ X2) :
    5 ≤ degree L v := by
  apply five_le h1 h2 h3 h4 h5 v1 v2 v3 v4 v5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨n12, n13, Ne.symm m1, Ne.symm k1⟩, ⟨n23, Ne.symm m2, Ne.symm k2⟩,
    ⟨Ne.symm m3, Ne.symm k3⟩, hX⟩

lemma pair_cover_contra {a b c c' y1 y2 s t : α}
    (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ c' ∧ a ≠ y1 ∧ a ≠ y2 ∧ b ≠ c ∧ b ≠ c' ∧ b ≠ y1 ∧ b ≠ y2 ∧
      c ≠ c' ∧ c ≠ y1 ∧ c ≠ y2 ∧ c' ≠ y1 ∧ c' ≠ y2 ∧ y1 ≠ y2)
    (f1 : (s = a ∨ s = b ∨ s = c) ∨ t = a ∨ t = b ∨ t = c)
    (f2 : (s = a ∨ s = b ∨ s = c') ∨ t = a ∨ t = b ∨ t = c')
    (f3 : (s = c ∨ s = c' ∨ s = y1) ∨ t = c ∨ t = c' ∨ t = y1)
    (f4 : (s = c ∨ s = c' ∨ s = y2) ∨ t = c ∨ t = c' ∨ t = y2)
    (f5 : (s = y1 ∨ s = y2 ∨ s = a) ∨ t = y1 ∨ t = y2 ∨ t = a)
    (f6 : (s = y1 ∨ s = y2 ∨ s = b) ∨ t = y1 ∨ t = y2 ∨ t = b) : False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hnd
  rcases f1 with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
  rcases f3 with (h | h | h) | (h | h | h) <;> grind

lemma six_contra {L : Finset (Finset α)} (hL3 : ∀ A ∈ L, A.card = 3) (hI : IsIntersecting L)
    (hΔ : ∀ v, degree L v ≤ 4) (h8 : 8 ≤ L.card)
    {a b c c' y1 y2 : α} (hnd : [a, b, c, c', y1, y2].Nodup)
    (hP : ({a, b, c} : Finset α) ∈ L) (hP' : ({a, b, c'} : Finset α) ∈ L)
    (hC1 : ({c, c', y1} : Finset α) ∈ L) (hC2 : ({c, c', y2} : Finset α) ∈ L)
    (hD1 : ({y1, y2, a} : Finset α) ∈ L) (hD2 : ({y1, y2, b} : Finset α) ∈ L) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd
  have hnd' : a ≠ b ∧ a ≠ c ∧ a ≠ c' ∧ a ≠ y1 ∧ a ≠ y2 ∧ b ≠ c ∧ b ≠ c' ∧ b ≠ y1 ∧ b ≠ y2 ∧
      c ≠ c' ∧ c ≠ y1 ∧ c ≠ y2 ∧ c' ≠ y1 ∧ c' ≠ y2 ∧ y1 ≠ y2 := by grind
  have hle := le_card_sdiff ({{a, b, c}, {a, b, c'}, {c, c', y1}, {c, c', y2}, {y1, y2, a},
    {y1, y2, b}} : Finset (Finset α)) L
  have h6 := card_le_six (a := ({a, b, c} : Finset α)) (b := {a, b, c'}) (c := {c, c', y1})
    (d := {c, c', y2}) (e := {y1, y2, a}) (f := {y1, y2, b})
  obtain ⟨X1, hX1, X2, hX2, hX12⟩ := one_lt_card.mp (by omega : 1 < (L \ ({{a, b, c},
    {a, b, c'}, {c, c', y1}, {c, c', y2}, {y1, y2, a}, {y1, y2, b}} : Finset (Finset α))).card)
  rw [mem_sdiff] at hX1 hX2
  simp only [mem_insert, mem_singleton, not_or] at hX1 hX2
  obtain ⟨hX1L, x1P, x1P', x1C1, x1C2, x1D1, x1D2⟩ := hX1
  obtain ⟨hX2L, x2P, x2P', x2C1, x2C2, x2D1, x2D2⟩ := hX2
  have nm : ∀ {z : α} {u v w : α}, z ≠ u → z ≠ v → z ≠ w → z ∉ ({u, v, w} : Finset α) := by
    intro z u v w h1 h2 h3
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h1, h2, h3⟩
  have d12 : ({a, b, c} : Finset α) ≠ {a, b, c'} := ne_of_mem' (z := c) (by simp) (nm (by grind) (by grind) (by grind))
  have d13 : ({a, b, c} : Finset α) ≠ {c, c', y1} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d14 : ({a, b, c} : Finset α) ≠ {c, c', y2} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d15 : ({a, b, c} : Finset α) ≠ {y1, y2, a} := ne_of_mem' (z := b) (by simp) (nm (by grind) (by grind) (by grind))
  have d16 : ({a, b, c} : Finset α) ≠ {y1, y2, b} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d23 : ({a, b, c'} : Finset α) ≠ {c, c', y1} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d24 : ({a, b, c'} : Finset α) ≠ {c, c', y2} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d25 : ({a, b, c'} : Finset α) ≠ {y1, y2, a} := ne_of_mem' (z := b) (by simp) (nm (by grind) (by grind) (by grind))
  have d26 : ({a, b, c'} : Finset α) ≠ {y1, y2, b} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  have d34 : ({c, c', y1} : Finset α) ≠ {c, c', y2} := ne_of_mem' (z := y1) (by simp) (nm (by grind) (by grind) (by grind))
  have d35 : ({c, c', y1} : Finset α) ≠ {y1, y2, a} := ne_of_mem' (z := c) (by simp) (nm (by grind) (by grind) (by grind))
  have d36 : ({c, c', y1} : Finset α) ≠ {y1, y2, b} := ne_of_mem' (z := c) (by simp) (nm (by grind) (by grind) (by grind))
  have d45 : ({c, c', y2} : Finset α) ≠ {y1, y2, a} := ne_of_mem' (z := c) (by simp) (nm (by grind) (by grind) (by grind))
  have d46 : ({c, c', y2} : Finset α) ≠ {y1, y2, b} := ne_of_mem' (z := c) (by simp) (nm (by grind) (by grind) (by grind))
  have d56 : ({y1, y2, a} : Finset α) ≠ {y1, y2, b} := ne_of_mem' (z := a) (by simp) (nm (by grind) (by grind) (by grind))
  obtain ⟨v, hv⟩ := hI X1 hX1L X2 hX2L
  rw [mem_inter] at hv
  have va : v ≠ a := by
    rintro rfl
    have := five_le2 hP hP' hD1 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d12 d15 d25 x1P x1P' x1D1 x2P x2P' x2D1 hX12
    have := hΔ v; omega
  have vb : v ≠ b := by
    rintro rfl
    have := five_le2 hP hP' hD2 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d12 d16 d26 x1P x1P' x1D2 x2P x2P' x2D2 hX12
    have := hΔ v; omega
  have vc : v ≠ c := by
    rintro rfl
    have := five_le2 hP hC1 hC2 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d13 d14 d34 x1P x1C1 x1C2 x2P x2C1 x2C2 hX12
    have := hΔ v; omega
  have vc' : v ≠ c' := by
    rintro rfl
    have := five_le2 hP' hC1 hC2 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d23 d24 d34 x1P' x1C1 x1C2 x2P' x2C1 x2C2 hX12
    have := hΔ v; omega
  have vy1 : v ≠ y1 := by
    rintro rfl
    have := five_le2 hC1 hD1 hD2 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d35 d36 d56 x1C1 x1D1 x1D2 x2C1 x2D1 x2D2 hX12
    have := hΔ v; omega
  have vy2 : v ≠ y2 := by
    rintro rfl
    have := five_le2 hC2 hD1 hD2 hX1L hX2L (by simp) (by simp) (by simp) hv.1 hv.2
      d45 d46 d56 x1C2 x1D1 x1D2 x2C2 x2D1 x2D2 hX12
    have := hΔ v; omega
  obtain ⟨s, t, hst, hsv, htv, hs, ht, hall⟩ := erase_pair (hL3 X1 hX1L) hv.1
  have hit : ∀ S ∈ L, v ∉ S → s ∈ S ∨ t ∈ S := by
    intro S hS hvS
    obtain ⟨z, hz⟩ := hI X1 hX1L S hS
    rw [mem_inter] at hz
    rcases hall z hz.1 with h | h | h
    · exact absurd (h ▸ hz.2) hvS
    · exact Or.inl (h ▸ hz.2)
    · exact Or.inr (h ▸ hz.2)
  have f1 := hit _ hP (nm va vb vc)
  have f2 := hit _ hP' (nm va vb vc')
  have f3 := hit _ hC1 (nm vc vc' vy1)
  have f4 := hit _ hC2 (nm vc vc' vy2)
  have f5 := hit _ hD1 (nm vy1 vy2 va)
  have f6 := hit _ hD2 (nm vy1 vy2 vb)
  simp only [mem_insert, mem_singleton] at f1 f2 f3 f4 f5 f6
  exact pair_cover_contra hnd' f1 f2 f3 f4 f5 f6

theorem claimA {L : Finset (Finset α)} (hL : IsSF 3 L) (hI : IsIntersecting L)
    (h8 : 8 ≤ L.card) : ∃ x, 5 ≤ degree L x := by
  by_contra hcon
  push Not at hcon
  have hΔ : ∀ v, degree L v ≤ 4 := fun v => by have := hcon v; omega
  have h3 : ∃ x, 3 ≤ degree L x := by
    by_contra h
    push Not at h
    have := low_deg_k hL hI (k := 2) (fun v => by have := h v; omega)
    omega
  obtain ⟨x, hx⟩ := h3
  obtain ⟨Y, hY, Y', hY', hne, h2⟩ := deg3_pair hL hx
  obtain ⟨a, b, c, c', hnd, hP, hP'⟩ := pair_from hL hY hY' hne h2
  obtain ⟨y1, y2, hnd2, hC1, hC2⟩ := pair_step hL.1 hI hΔ h8 hnd hP hP'
  have hnd' : [c, c', y1, y2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil] at hnd2 ⊢
    grind
  obtain ⟨z1, z2, hnd3, hD1, hD2⟩ := pair_step hL.1 hI hΔ h8 hnd' hC1 hC2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd2 hnd3
  have hz : ∀ z, z ≠ c → ({y1, y2, z} : Finset α) ∈ L → z = a ∨ z = b := by
    intro z hzc hD
    obtain ⟨w, hw⟩ := hI _ hD _ hP
    rw [mem_inter] at hw
    simp only [mem_insert, mem_singleton] at hw
    obtain ⟨h1 | h1 | h1, h2 | h2 | h2⟩ := hw <;> grind
  have e1 := hz z1 (by grind) hD1
  have e2 := hz z2 (by grind) hD2
  have hnd6 : [a, b, c, c', y1, y2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil]
    grind
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact absurd (e1.trans e2.symm) (by grind)
  · rw [e1] at hD1; rw [e2] at hD2
    exact six_contra hL.1 hI hΔ h8 hnd6 hP hP' hC1 hC2 hD1 hD2
  · rw [e1] at hD1; rw [e2] at hD2
    exact six_contra hL.1 hI hΔ h8 hnd6 hP hP' hC1 hC2 hD2 hD1
  · exact absurd (e1.trans e2.symm) (by grind)

lemma pFam_card : pFamily.card = 10 := by decide

/-- members of the explicit P-family on `x, p, q, q', r, p'` all lie in the relabelled `pFamily`. -/
lemma P_sub {x p q q' r p' : α} (hnd : [x, p, q, q', r, p'].Nodup) :
    ∃ f : Fin 6 ↪ α, ({{x, p, q}, {x, p, p'}, {x, q, q'}, {x, r, q'}, {x, r, p'},
        {p, q, r}, {p, q', r}, {p, q', p'}, {q, q', p'}, {q, r, p'}} : Finset (Finset α)) ⊆
      relabel f pFamily := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd
  let g : Fin 6 → α := ![x, p, q, q', r, p']
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;> grind
  refine ⟨⟨g, hg⟩, ?_⟩
  have e4 : ({x, r, q'} : Finset α) = {x, q', r} := by rw [Finset.pair_comm]
  intro A hA
  simp only [mem_insert, mem_singleton] at hA
  unfold relabel
  rw [mem_image]
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨{0, 1, 2}, by decide, by simp [g]⟩
  · exact ⟨{0, 1, 5}, by decide, by simp [g]⟩
  · exact ⟨{0, 2, 3}, by decide, by simp [g]⟩
  · exact ⟨{0, 3, 4}, by decide, by rw [e4]; simp [g]⟩
  · exact ⟨{0, 4, 5}, by decide, by simp [g]⟩
  · exact ⟨{1, 2, 4}, by decide, by simp [g]⟩
  · exact ⟨{1, 3, 4}, by decide, by simp [g]⟩
  · exact ⟨{1, 3, 5}, by decide, by simp [g]⟩
  · exact ⟨{2, 3, 5}, by decide, by simp [g]⟩
  · exact ⟨{2, 4, 5}, by decide, by simp [g]⟩

lemma relabel_card (f : Fin 6 ↪ α) : (relabel f pFamily).card = 10 := by
  unfold relabel
  rw [card_image_of_injective _ (Finset.map_injective f), pFam_card]

lemma P_cases {L : Finset (Finset α)} (f : Fin 6 ↪ α) (hsub : L ⊆ relabel f pFamily) :
    (L.card = 10 → IsP L) ∧ (L.card = 9 → IsP9 L) ∧ (L.card = 8 → IsP8 L) := by
  have hM := relabel_card f
  have hsd := card_sdiff_of_subset hsub
  have hinj : Function.Injective (fun A : Finset (Fin 6) => A.map f) := Finset.map_injective f
  have key : ∀ A, A ∈ L ↔ A ∈ relabel f pFamily ∧ A ∉ relabel f pFamily \ L := by
    intro A
    constructor
    · intro h; exact ⟨hsub h, fun h' => (mem_sdiff.mp h').2 h⟩
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (mem_sdiff.mpr ⟨h1, h3⟩)
  refine ⟨fun h10 => ⟨f, ?_⟩, fun h9 => ?_, fun h8 => ?_⟩
  · exact eq_of_subset_of_card_le hsub (by omega)
  · obtain ⟨T', hT'⟩ := card_eq_one.mp (by omega : (relabel f pFamily \ L).card = 1)
    have hT'm : T' ∈ relabel f pFamily \ L := by rw [hT']; simp
    have hT'M := (mem_sdiff.mp hT'm).1
    unfold relabel at hT'M
    obtain ⟨T, hT, hTe⟩ := mem_image.mp hT'M
    refine ⟨f, T, hT, ?_⟩
    unfold relabel
    rw [image_erase hinj, hTe]
    ext A
    rw [key A, hT', mem_erase, mem_singleton]
    unfold relabel
    exact and_comm
  · obtain ⟨T', U', hTU, hT'⟩ := card_eq_two.mp (by omega : (relabel f pFamily \ L).card = 2)
    have hT'm : T' ∈ relabel f pFamily \ L := by rw [hT']; simp
    have hU'm : U' ∈ relabel f pFamily \ L := by rw [hT']; simp
    have hT'M := (mem_sdiff.mp hT'm).1
    have hU'M := (mem_sdiff.mp hU'm).1
    unfold relabel at hT'M hU'M
    obtain ⟨T, hT, hTe⟩ := mem_image.mp hT'M
    obtain ⟨U, hU, hUe⟩ := mem_image.mp hU'M
    refine ⟨f, T, hT, U, hU, fun h => hTU (by rw [← hTe, ← hUe, h]), ?_⟩
    unfold relabel
    rw [image_erase hinj, image_erase hinj, hTe, hUe]
    ext A
    rw [key A, hT', mem_erase, mem_erase, mem_insert, mem_singleton]
    unfold relabel
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (Or.inr h), fun h => h2 (Or.inl h), h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, fun h => h.elim h2 h1⟩

lemma Q_case {L : Finset (Finset α)} {x p q t r a b : α}
    (hnd : [x, p, q, t, r, a, b].Nodup)
    (hsub : L ⊆ {{x, p, q}, {x, p, t}, {x, q, t}, {x, r, a}, {x, r, b},
        {p, q, r}, {p, t, r}, {q, t, r}}) :
    L.card ≤ 8 ∧ (L.card = 8 → IsQ8 L) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd
  have hT3 : ({p, q, t} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; grind),
      card_pair (by grind)]
  have pc : ((({p, q, t} : Finset α)).powersetCard 2).card = 3 := by
    rw [card_powersetCard, hT3]; rfl
  have hQ : ({{x, p, q}, {x, p, t}, {x, q, t}, {x, r, a}, {x, r, b},
        {p, q, r}, {p, t, r}, {q, t, r}} : Finset (Finset α)) ⊆ qFamily x r {p, q, t} a b := by
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    unfold qFamily
    simp only [mem_union, mem_image, mem_powersetCard, mem_insert, mem_singleton]
    have s1 : ({p, q} : Finset α) ⊆ {p, q, t} := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with h | h <;> simp only [h, true_or, or_true, eq_self_iff_true]
    have s2 : ({p, t} : Finset α) ⊆ {p, q, t} := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with h | h <;> simp only [h, true_or, or_true, eq_self_iff_true]
    have s3 : ({q, t} : Finset α) ⊆ {p, q, t} := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      rcases hz with h | h <;> simp only [h, true_or, or_true, eq_self_iff_true]
    have k1 : (({p, q} : Finset α)).card = 2 := card_pair (by grind)
    have k2 : (({p, t} : Finset α)).card = 2 := card_pair (by grind)
    have k3 : (({q, t} : Finset α)).card = 2 := card_pair (by grind)
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨{p, q}, ⟨s1, k1⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨{p, t}, ⟨s2, k2⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨{q, t}, ⟨s3, k3⟩, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr ⟨{p, q}, ⟨s1, k1⟩, by
      ext z; simp only [mem_insert, mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true, eq_self_iff_true]⟩)
    · exact Or.inl (Or.inr ⟨{p, t}, ⟨s2, k2⟩, by
      ext z; simp only [mem_insert, mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true, eq_self_iff_true]⟩)
    · exact Or.inl (Or.inr ⟨{q, t}, ⟨s3, k3⟩, by
      ext z; simp only [mem_insert, mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true, eq_self_iff_true]⟩)
  have hQc : (qFamily x r {p, q, t} a b).card ≤ 8 := by
    unfold qFamily
    have h1 := card_union_le ((({p, q, t} : Finset α).powersetCard 2).image (fun S => insert x S) ∪
      (({p, q, t} : Finset α).powersetCard 2).image (fun S => insert r S))
      ({{x, r, a}, {x, r, b}} : Finset (Finset α))
    have h2 := card_union_le ((({p, q, t} : Finset α).powersetCard 2).image (fun S => insert x S))
      ((({p, q, t} : Finset α).powersetCard 2).image (fun S => insert r S))
    have h3 := card_image_le (s := (({p, q, t} : Finset α).powersetCard 2)) (f := fun S => insert x S)
    have h4 := card_image_le (s := (({p, q, t} : Finset α).powersetCard 2)) (f := fun S => insert r S)
    have h5 : ({{x, r, a}, {x, r, b}} : Finset (Finset α)).card ≤ 2 := card_le_two
    omega
  have hLQ := hsub.trans hQ
  have hLc := card_le_card hLQ
  refine ⟨by omega, fun h8 => ?_⟩
  refine ⟨x, r, a, b, {p, q, t}, hT3, ?_, ?_, ?_, ?_, ?_,
    eq_of_subset_of_card_le hLQ (by omega)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil]
    grind
  all_goals (simp only [mem_insert, mem_singleton]; grind)

end P2MSol32

open P2MSol32 in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (hL : IsSF 3 L) (hint : IsIntersecting L) :
    L.card ≤ 10 ∧ (L.card = 10 → IsP L) ∧ (L.card = 9 → IsP9 L) ∧
      (L.card = 8 → IsP8 L ∨ IsQ8 L) := by
  have key : 8 ≤ L.card → (∃ f : Fin 6 ↪ α, L ⊆ relabel f pFamily) ∨ (L.card ≤ 8 ∧
      (L.card = 8 → IsQ8 L)) := by
    intro h8
    obtain ⟨x, hx⟩ := claimA hL hint h8
    rcases classify hL hint hx (by omega) with ⟨p, q, q', r, p', hnd, hsub⟩ |
      ⟨p, q, t, r, a, b, hnd, hsub⟩
    · obtain ⟨f, hf⟩ := P_sub hnd
      exact Or.inl ⟨f, hsub.trans hf⟩
    · exact Or.inr (Q_case hnd hsub)
  refine ⟨bound10 hL hint, fun h10 => ?_, fun h9 => ?_, fun h8 => ?_⟩
  · rcases key (by omega) with ⟨f, hf⟩ | ⟨hc, -⟩
    · exact (P_cases f hf).1 h10
    · omega
  · rcases key (by omega) with ⟨f, hf⟩ | ⟨hc, -⟩
    · exact (P_cases f hf).2.1 h9
    · omega
  · rcases key (by omega) with ⟨f, hf⟩ | ⟨-, hq⟩
    · exact Or.inl ((P_cases f hf).2.2 h8)
    · exact Or.inr (hq h8)
