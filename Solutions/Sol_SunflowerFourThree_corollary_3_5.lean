import Mathlib
import Definitions.Def_SunflowerFourThree_Families
import Definitions.Def_SunflowerFourThree_TripleModels

set_option autoImplicit false
open Finset SunflowerFourThree

namespace P2MSol35
variable {α : Type*} [DecidableEq α]

lemma ne_of_mem' {X Y : Finset α} {z : α} (h1 : z ∈ X) (h2 : z ∉ Y) : X ≠ Y :=
  fun h => h2 (h ▸ h1)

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
        {p, q, r}, {p, q', r}, {p, q', p'}, {q, q', p'}, {q, r, p'}} ∧
      ({x, p, q} : Finset α) ∈ L ∧ ({x, p, p'} : Finset α) ∈ L ∧ ({x, q, q'} : Finset α) ∈ L ∧
      ({x, r, q'} : Finset α) ∈ L ∧ ({x, r, p'} : Finset α) ∈ L) ∨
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
      grind, ?_, m0, mp, mq, ?_, ?_⟩
    rotate_left
    · rcases hrr with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e2]; exact mr2
      · rw [← e1]; exact mr1
    · rcases hrr with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1]; exact mr1
      · rw [← e2]; exact mr2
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

lemma I1 {a b c : α} {X : Finset α} (ha : a ∈ X) (hb : b ∉ X) (hc : c ∉ X) :
    ({a, b, c} : Finset α) ∩ X = {a} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact h
    · exact absurd (h ▸ hz) hb
    · exact absurd (h ▸ hz) hc
  · rintro rfl; exact ⟨Or.inl rfl, ha⟩

lemma I2 {a b c : α} {X : Finset α} (ha : a ∉ X) (hb : b ∈ X) (hc : c ∉ X) :
    ({a, b, c} : Finset α) ∩ X = {b} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact absurd (h ▸ hz) ha
    · exact h
    · exact absurd (h ▸ hz) hc
  · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩

lemma I3 {a b c : α} {X : Finset α} (ha : a ∉ X) (hb : b ∉ X) (hc : c ∈ X) :
    ({a, b, c} : Finset α) ∩ X = {c} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact absurd (h ▸ hz) ha
    · exact absurd (h ▸ hz) hb
    · exact h
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩

lemma I12 {a b c : α} {X : Finset α} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∉ X) :
    ({a, b, c} : Finset α) ∩ X = {a, b} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hz) hc
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, ha⟩
    · exact ⟨Or.inr (Or.inl rfl), hb⟩

lemma I13 {a b c : α} {X : Finset α} (ha : a ∈ X) (hb : b ∉ X) (hc : c ∈ X) :
    ({a, b, c} : Finset α) ∩ X = {a, c} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact Or.inl h
    · exact absurd (h ▸ hz) hb
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, ha⟩
    · exact ⟨Or.inr (Or.inr rfl), hc⟩

lemma I23 {a b c : α} {X : Finset α} (ha : a ∉ X) (hb : b ∈ X) (hc : c ∈ X) :
    ({a, b, c} : Finset α) ∩ X = {b, c} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h | h, hz⟩
    · exact absurd (h ▸ hz) ha
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hb⟩
    · exact ⟨Or.inr (Or.inr rfl), hc⟩

lemma sfk' {L : Finset (Finset α)} (hL : IsSF 3 L) {B X Y K1 K2 K3 : Finset α} (hB : B ∈ L)
    (hX : X ∈ L) (hY : Y ∈ L) (e1 : B ∩ X = K1) (e2 : B ∩ Y = K2) (e3 : X ∩ Y = K3)
    (h12 : K1 = K2) (h23 : K2 = K3) (hK : K1.card < 3) : False := by
  have cB := hL.1 B hB
  have cX := hL.1 X hX
  have cY := hL.1 Y hY
  subst h12 h23
  apply hL.2 B hB X hX Y hY
  refine ⟨?_, ?_, ?_, e1.trans e2.symm, e2.trans e3.symm⟩
  · intro h; rw [h, inter_self] at e1; rw [← e1] at hK; omega
  · intro h; rw [h, inter_self] at e2; rw [← e2] at hK; omega
  · intro h; rw [h, inter_self] at e3; rw [← e3] at hK; omega

/-! ## Lemma 3.4 -/

lemma k1 (z : α) : ({z} : Finset α).card < 3 := by simp

lemma k2 (u : α) {v : α} : ({u, v} : Finset α).card < 3 :=
  lt_of_le_of_lt card_le_two (by norm_num)

omit [DecidableEq α] in
lemma card_le_ten {β : Type*} [DecidableEq β] {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : β} :
    ({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} : Finset β).card ≤ 10 := by
  have : ({a1, a2, a3, a4, a5, a6, a7, a8, a9, a10} : Finset β) =
      [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10].toFinset := by simp
  rw [this]
  exact (List.toFinset_card_le _).trans (by simp)

omit [DecidableEq α] in
lemma card_le_eight {β : Type*} [DecidableEq β] {a1 a2 a3 a4 a5 a6 a7 a8 : β} :
    ({a1, a2, a3, a4, a5, a6, a7, a8} : Finset β).card ≤ 8 := by
  have : ({a1, a2, a3, a4, a5, a6, a7, a8} : Finset β) =
      [a1, a2, a3, a4, a5, a6, a7, a8].toFinset := by simp
  rw [this]
  exact (List.toFinset_card_le _).trans (by simp)

lemma three_missing {D M : Finset (Finset α)} (hM : M.card ≤ 10) (hD : D ⊆ M)
    {U V W : Finset α} (hU : U ∈ M) (hV : V ∈ M) (hW : W ∈ M) (huv : U ≠ V) (huw : U ≠ W)
    (hvw : V ≠ W) (nU : U ∉ D) (nV : V ∉ D) (nW : W ∉ D) : D.card ≤ 7 := by
  have hsub : D ⊆ M \ {U, V, W} := by
    intro X hX
    rw [mem_sdiff]
    refine ⟨hD hX, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => nU (h ▸ hX), fun h => nV (h ▸ hX), fun h => nW (h ▸ hX)⟩
  have h3 : ({U, V, W} : Finset (Finset α)).card = 3 := by
    rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]
  have hs : ({U, V, W} : Finset (Finset α)) ⊆ M := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  have := card_le_card hsub
  rw [card_sdiff_of_subset hs, h3] at this
  omega

lemma P_touch {L D : Finset (Finset α)} (hL : IsSF 3 L) (hDL : D ⊆ L) (hD8 : 8 ≤ D.card)
    {x p q q' r p' a0 β w : α} (hnd : [x, p, q, q', r, p'].Nodup)
    (hsub : D ⊆ {{x, p, q}, {x, p, p'}, {x, q, q'}, {x, r, q'}, {x, r, p'},
        {p, q, r}, {p, q', r}, {p, q', p'}, {q, q', p'}, {q, r, p'}})
    (s0 : ({x, p, q} : Finset α) ∈ D) (s1 : ({x, p, p'} : Finset α) ∈ D)
    (s2 : ({x, q, q'} : Finset α) ∈ D) (s3 : ({x, r, q'} : Finset α) ∈ D)
    (s4 : ({x, r, p'} : Finset α) ∈ D)
    (ha : a0 ≠ x ∧ a0 ≠ p ∧ a0 ≠ q ∧ a0 ≠ q' ∧ a0 ≠ r ∧ a0 ≠ p')
    (hw : w = x ∨ w = p ∨ w = q) (hB : ({w, a0, β} : Finset α) ∈ L) (hβw : β ≠ w)
    (hβa : β ≠ a0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5⟩, ⟨d1_2, d1_3, d1_4, d1_5⟩, ⟨d2_3, d2_4, d2_5⟩, ⟨d3_4, d3_5⟩, d4_5⟩ := hnd
  have d1_0 := Ne.symm d0_1
  have d2_0 := Ne.symm d0_2
  have d3_0 := Ne.symm d0_3
  have d4_0 := Ne.symm d0_4
  have d5_0 := Ne.symm d0_5
  have d2_1 := Ne.symm d1_2
  have d3_1 := Ne.symm d1_3
  have d4_1 := Ne.symm d1_4
  have d5_1 := Ne.symm d1_5
  have d3_2 := Ne.symm d2_3
  have d4_2 := Ne.symm d2_4
  have d5_2 := Ne.symm d2_5
  have d4_3 := Ne.symm d3_4
  have d5_3 := Ne.symm d3_5
  have d5_4 := Ne.symm d4_5
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := ha
  have M10 := card_le_ten (a1 := ({x, p, q} : Finset α)) (a2 := {x, p, p'}) (a3 := {x, q, q'})
    (a4 := {x, r, q'}) (a5 := {x, r, p'}) (a6 := {p, q, r}) (a7 := {p, q', r})
    (a8 := {p, q', p'}) (a9 := {q, q', p'}) (a10 := {q, r, p'})
  rcases hw with hw | hw | hw
  · rw [hw] at hB hβw
    by_cases hb1 : β = p
    · rw [hb1] at hB
      exact sfk' hL hB (hDL s0) (hDL s1) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_5⟩)) rfl rfl (k2 _)
    by_cases hb2 : β = q
    · rw [hb2] at hB
      exact sfk' hL hB (hDL s0) (hDL s2) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp)) rfl rfl (k2 _)
    by_cases hb3 : β = q'
    · rw [hb3] at hB
      exact sfk' hL hB (hDL s0) (hDL s4) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_1, d3_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_4, d3_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩)) rfl rfl (k1 _)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      exact sfk' hL hB (hDL s1) (hDL s2) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_0, d4_1, d4_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_0, d4_2, d4_3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_2, d5_3⟩)) rfl rfl (k1 _)
    by_cases hb5 : β = p'
    · rw [hb5] at hB
      exact sfk' hL hB (hDL s0) (hDL s3) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_1, d5_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_4, d5_3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_3⟩)) rfl rfl (k1 _)
    exact sfk' hL hB (hDL s0) (hDL s3) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb1, hb2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb4, hb3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_3⟩)) rfl rfl (k1 _)
  · rw [hw] at hB hβw
    by_cases hb0 : β = x
    · rw [hb0] at hB
      exact sfk' hL hB (hDL s0) (hDL s1) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_5⟩)) rfl (pair_comm _ _) (k2 _)
    by_cases hb2 : β = q
    · rw [hb2] at hB
      have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp)) rfl rfl (k2 _)
      have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s1) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) rfl rfl (k1 _)
      have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s2) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_4, d0_5⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) rfl rfl (k1 _)
      exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) n5 n6 n9) (by omega)
    by_cases hb3 : β = q'
    · rw [hb3] at hB
      have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s1) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_1, d3_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_1, d3_2, d3_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_2, d5_4⟩)) rfl rfl (k1 _)
      have n8 : ({q, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s3) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha3⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_2, d4_3, d4_5⟩) (by simp)) rfl rfl (k1 _)
      by_cases hk : ({p, q', r} : Finset α) ∈ D
      · have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL hk) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩)) rfl rfl (k2 _)
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) n5 n7 n8) (by omega)
      · have n6 := hk
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) n5 n6 n8) (by omega)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_0, d4_1, d4_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_5⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) rfl rfl (k1 _)
      have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s3) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha3⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_4, d0_5⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) rfl rfl (k1 _)
      by_cases hk : ({p, q, r} : Finset α) ∈ D
      · have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL hk) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩) (by simp)) rfl rfl (k2 _)
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := r) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) n6 n7 n9) (by omega)
      · have n5 := hk
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) n5 n7 n9) (by omega)
    by_cases hb5 : β = p'
    · rw [hb5] at hB
      have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_1, d5_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) rfl rfl (k1 _)
      have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s1) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_5⟩) (by simp) (by simp)) rfl rfl (k2 _)
      have n8 : ({q, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s4) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_2, d4_3, d4_5⟩) (by simp)) rfl rfl (k1 _)
      exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := r) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) n6 n7 n8) (by omega)
    have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s1) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hβw, hb5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb2, hb4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_2, d5_4⟩)) rfl rfl (k1 _)
    have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hβw, hb2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb3, hb4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) rfl rfl (k1 _)
    have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hβw, hb2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb3, hb5⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_5⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) rfl rfl (k1 _)
    exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) (ne_of_mem' (z := r) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩)) n5 n6 n7) (by omega)
  · rw [hw] at hB hβw
    by_cases hb0 : β = x
    · rw [hb0] at hB
      exact sfk' hL hB (hDL s0) (hDL s2) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp)) rfl (pair_comm _ _) (k2 _)
    by_cases hb1 : β = p
    · rw [hb1] at hB
      have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp)) rfl (pair_comm _ _) (k2 _)
      have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s1) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) rfl rfl (k1 _)
      have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s2) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_4, d0_5⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) rfl rfl (k1 _)
      exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) n5 n6 n9) (by omega)
    by_cases hb3 : β = q'
    · rw [hb3] at hB
      have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s3) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha3⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩) (by simp)) rfl rfl (k1 _)
      have n8 : ({q, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s2) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_5⟩) (by simp) (by simp)) rfl rfl (k2 _)
      have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_1, d3_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_4, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩) (by simp)) rfl rfl (k1 _)
      exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := q') (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) n7 n8 n9) (by omega)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      have n6 : ({p, q', r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s4) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) rfl rfl (k1 _)
      have n8 : ({q, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_0, d4_1, d4_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_2, d4_3, d4_5⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩) (by simp)) rfl rfl (k1 _)
      by_cases hk : ({p, q, r} : Finset α) ∈ D
      · have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL hk) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩) (by simp) (by simp)) rfl rfl (k2 _)
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := q') (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) n6 n8 n9) (by omega)
      · have n5 := hk
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) n5 n6 n8) (by omega)
    by_cases hb5 : β = p'
    · rw [hb5] at hB
      have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s2) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_2, d5_3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_2, d5_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_1, d3_2, d3_4⟩)) rfl rfl (k1 _)
      have n7 : ({p, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s4) (hDL h) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d4_1, d4_3, d4_5⟩) (by simp)) rfl rfl (k1 _)
      by_cases hk : ({q, q', p'} : Finset α) ∈ D
      · have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL hk) (hDL h) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩) (by simp)) rfl rfl (k2 _)
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) n5 n7 n9) (by omega)
      · have n8 := hk
        exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := q) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) n5 n7 n8) (by omega)
    have n5 : ({p, q, r} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s2) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hβw, hb3⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb1, hβw, hb4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_1, d3_2, d3_4⟩)) rfl rfl (k1 _)
    have n8 : ({q, q', p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hb1, hβw⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb3, hb5⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩) (by simp)) rfl rfl (k1 _)
    have n9 : ({q, r, p'} : Finset α) ∉ D := fun h => sfk' hL hB (hDL s0) (hDL h) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hb1, hβw⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb4, hb5⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_4, d0_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩) (by simp)) rfl rfl (k1 _)
    exact absurd (three_missing M10 hsub (by simp) (by simp) (by simp) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_5⟩)) (ne_of_mem' (z := p) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_4, d1_5⟩)) (ne_of_mem' (z := q') (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_2, d3_4, d3_5⟩)) n5 n8 n9) (by omega)

lemma Q_touch {L D : Finset (Finset α)} (hL : IsSF 3 L) (hDL : D ⊆ L)
    {x p q t r a b a0 β w : α} (hnd : [x, p, q, t, r, a, b].Nodup)
    (s0 : ({x, p, q} : Finset α) ∈ D) (s1 : ({x, p, t} : Finset α) ∈ D)
    (s2 : ({x, q, t} : Finset α) ∈ D) (s3 : ({x, r, a} : Finset α) ∈ D)
    (s4 : ({x, r, b} : Finset α) ∈ D) (s5 : ({p, q, r} : Finset α) ∈ D)
    (s6 : ({p, t, r} : Finset α) ∈ D) (s7 : ({q, t, r} : Finset α) ∈ D)
    (ha : a0 ≠ x ∧ a0 ≠ p ∧ a0 ≠ q ∧ a0 ≠ t ∧ a0 ≠ r ∧ a0 ≠ a ∧ a0 ≠ b)
    (hw : w = x ∨ w = p ∨ w = q) (hB : ({w, a0, β} : Finset α) ∈ L) (hβw : β ≠ w)
    (hβa : β ≠ a0) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨d0_1, d0_2, d0_3, d0_4, d0_5, d0_6⟩, ⟨d1_2, d1_3, d1_4, d1_5, d1_6⟩, ⟨d2_3, d2_4, d2_5, d2_6⟩, ⟨d3_4, d3_5, d3_6⟩, ⟨d4_5, d4_6⟩, d5_6⟩ := hnd
  have d1_0 := Ne.symm d0_1
  have d2_0 := Ne.symm d0_2
  have d3_0 := Ne.symm d0_3
  have d4_0 := Ne.symm d0_4
  have d5_0 := Ne.symm d0_5
  have d6_0 := Ne.symm d0_6
  have d2_1 := Ne.symm d1_2
  have d3_1 := Ne.symm d1_3
  have d4_1 := Ne.symm d1_4
  have d5_1 := Ne.symm d1_5
  have d6_1 := Ne.symm d1_6
  have d3_2 := Ne.symm d2_3
  have d4_2 := Ne.symm d2_4
  have d5_2 := Ne.symm d2_5
  have d6_2 := Ne.symm d2_6
  have d4_3 := Ne.symm d3_4
  have d5_3 := Ne.symm d3_5
  have d6_3 := Ne.symm d3_6
  have d5_4 := Ne.symm d4_5
  have d6_4 := Ne.symm d4_6
  have d6_5 := Ne.symm d5_6
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  rcases hw with hw | hw | hw
  · rw [hw] at hB hβw
    by_cases hb1 : β = p
    · rw [hb1] at hB
      exact sfk' hL hB (hDL s0) (hDL s1) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha3⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_3⟩)) rfl rfl (k2 _)
    by_cases hb2 : β = q
    · rw [hb2] at hB
      exact sfk' hL hB (hDL s0) (hDL s2) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp)) rfl rfl (k2 _)
    by_cases hb3 : β = t
    · rw [hb3] at hB
      exact sfk' hL hB (hDL s0) (hDL s3) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_1, d3_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d3_0, d3_4, d3_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩)) rfl rfl (k1 _)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      exact sfk' hL hB (hDL s3) (hDL s4) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha6⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_4, d5_6⟩)) rfl rfl (k2 _)
    by_cases hb5 : β = a
    · rw [hb5] at hB
      exact sfk' hL hB (hDL s0) (hDL s4) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_1, d5_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha6⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_4, d5_6⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_6⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_6⟩)) rfl rfl (k1 _)
    by_cases hb6 : β = b
    · rw [hb6] at hB
      exact sfk' hL hB (hDL s0) (hDL s3) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_0, d6_1, d6_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_0, d6_4, d6_5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩)) rfl rfl (k1 _)
    exact sfk' hL hB (hDL s0) (hDL s3) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb1, hb2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb4, hb5⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩)) rfl rfl (k1 _)
  · rw [hw] at hB hβw
    by_cases hb0 : β = x
    · rw [hb0] at hB
      exact sfk' hL hB (hDL s0) (hDL s1) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha3⟩) (by simp)) (I12 (by simp) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_1, d2_3⟩)) rfl (pair_comm _ _) (k2 _)
    by_cases hb2 : β = q
    · rw [hb2] at hB
      exact sfk' hL hB (hDL s0) (hDL s5) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp)) rfl rfl (k2 _)
    by_cases hb3 : β = t
    · rw [hb3] at hB
      exact sfk' hL hB (hDL s1) (hDL s6) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp)) rfl rfl (k2 _)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      exact sfk' hL hB (hDL s3) (hDL s7) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_4, d1_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha4⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_2, d5_3, d5_4⟩)) rfl rfl (k1 _)
    by_cases hb5 : β = a
    · rw [hb5] at hB
      exact sfk' hL hB (hDL s0) (hDL s6) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_1, d5_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) rfl rfl (k1 _)
    by_cases hb6 : β = b
    · rw [hb6] at hB
      exact sfk' hL hB (hDL s0) (hDL s6) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_0, d6_1, d6_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_1, d6_3, d6_4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) rfl rfl (k1 _)
    exact sfk' hL hB (hDL s0) (hDL s6) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hβw, hb2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb3, hb4⟩)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩)) rfl rfl (k1 _)
  · rw [hw] at hB hβw
    by_cases hb0 : β = x
    · rw [hb0] at hB
      exact sfk' hL hB (hDL s0) (hDL s2) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_0, d1_2, d1_3⟩) (by simp)) rfl (pair_comm _ _) (k2 _)
    by_cases hb1 : β = p
    · rw [hb1] at hB
      exact sfk' hL hB (hDL s0) (hDL s5) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha2, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_2, d0_4⟩) (by simp) (by simp)) rfl (pair_comm _ _) (k2 _)
    by_cases hb3 : β = t
    · rw [hb3] at hB
      exact sfk' hL hB (hDL s2) (hDL s7) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha2, ha3⟩) (by simp)) (I13 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha4⟩) (by simp)) (I23 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_4⟩) (by simp) (by simp)) rfl rfl (k2 _)
    by_cases hb4 : β = r
    · rw [hb4] at hB
      exact sfk' hL hB (hDL s3) (hDL s6) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_0, d2_4, d2_5⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha4, ha5⟩) (by simp)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d2_1, d2_3, d2_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha1, ha3, ha4⟩) (by simp)) (I2 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_1, d0_3, d0_4⟩) (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_1, d5_3, d5_4⟩)) rfl rfl (k1 _)
    by_cases hb5 : β = a
    · rw [hb5] at hB
      exact sfk' hL hB (hDL s0) (hDL s7) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_0, d5_1, d5_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d5_2, d5_3, d5_4⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_4⟩) (by simp)) rfl rfl (k1 _)
    by_cases hb6 : β = b
    · rw [hb6] at hB
      exact sfk' hL hB (hDL s0) (hDL s7) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_0, d6_1, d6_2⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d6_2, d6_3, d6_4⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_4⟩) (by simp)) rfl rfl (k1 _)
    exact sfk' hL hB (hDL s0) (hDL s7) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha0, ha1, ha2⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hb0, hb1, hβw⟩)) (I1 (by simp) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ha2, ha3, ha4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hβw, hb3, hb4⟩)) (I3 (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d0_2, d0_3, d0_4⟩) (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d1_2, d1_3, d1_4⟩) (by simp)) rfl rfl (k1 _)

theorem lemma34 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : IsSF 3 L)
    (A : Finset α) (hA : A ∈ L) (h8 : 8 ≤ (disjointPart L A).card) :
    IsIntersecting (closedNbhd L A) ∧ (closedNbhd L A).card ≤ 10 := by
  have hDL : disjointPart L A ⊆ L := filter_subset _ _
  have hNL : closedNbhd L A ⊆ L := filter_subset _ _
  have hDsf : IsSF 3 (disjointPart L A) := ⟨fun X hX => hL.1 X (hDL hX),
    fun X hX Y hY Z hZ => hL.2 X (hDL hX) Y (hDL hY) Z (hDL hZ)⟩
  have hNsf : IsSF 3 (closedNbhd L A) := ⟨fun X hX => hL.1 X (hNL hX),
    fun X hX Y hY Z hZ => hL.2 X (hNL hX) Y (hNL hY) Z (hNL hZ)⟩
  have hA3 := hL.1 A hA
  have hDA : ∀ X ∈ disjointPart L A, X ∩ A = ∅ := fun X hX => (mem_filter.mp hX).2
  have ne_empty : ∀ X ∈ L, X ≠ ∅ := by
    intro X hX h
    have := hL.1 X hX
    rw [h, card_empty] at this
    omega
  have hDI : IsIntersecting (disjointPart L A) := by
    intro X hX Y hY
    by_contra hXY
    rw [not_nonempty_iff_eq_empty] at hXY
    have hXA := hDA X hX
    have hYA := hDA Y hY
    apply hL.2 X (hDL hX) Y (hDL hY) A hA
    refine ⟨?_, ?_, ?_, by rw [hXY, hXA], by rw [hXA, hYA]⟩
    · intro h; rw [h, inter_self] at hXY; exact ne_empty Y (hDL hY) hXY
    · intro h; rw [h, inter_self] at hXA; exact ne_empty A hA hXA
    · intro h; rw [h, inter_self] at hYA; exact ne_empty A hA hYA
  have notA : ∀ X ∈ disjointPart L A, ∀ v ∈ X, ∀ a ∈ A, v ≠ a := by
    intro X hX v hv a ha hva
    have : v ∈ X ∩ A := mem_inter.mpr ⟨hv, hva ▸ ha⟩
    rw [hDA X hX] at this
    exact notMem_empty _ this
  have hNI : IsIntersecting (closedNbhd L A) := by
    intro B hB C hC
    by_contra hBC
    rw [not_nonempty_iff_eq_empty] at hBC
    rw [closedNbhd, mem_filter] at hB hC
    obtain ⟨x, hx⟩ := claimA hDsf hDI h8
    have cover : ∀ X ∈ disjointPart L A, (X ∩ B).Nonempty ∨ (X ∩ C).Nonempty := by
      intro X hX
      by_contra hcon
      simp only [not_or, not_nonempty_iff_eq_empty] at hcon
      obtain ⟨b0, hb0⟩ := hB.2
      apply hL.2 B hB.1 C hC.1 X (hDL hX)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [h, inter_self] at hBC; exact ne_empty C hC.1 hBC
      · intro h; rw [h] at hb0; rw [hDA X hX] at hb0; exact notMem_empty _ hb0
      · intro h; obtain ⟨c0, hc0⟩ := hC.2; rw [h, hDA X hX] at hc0; exact notMem_empty _ hc0
      · rw [hBC, inter_comm, hcon.1]
      · rw [inter_comm B X, hcon.1, inter_comm, hcon.2]
    -- the touching lemma for a member of the neighbourhood
    have touch : ∀ Bx ∈ L, (Bx ∩ A).Nonempty → ∀ X ∈ disjointPart L A,
        (X ∩ Bx).Nonempty → ∃ w ∈ X, ∃ a0 ∈ A, ∃ β, β ≠ w ∧ β ≠ a0 ∧
          ({w, a0, β} : Finset α) ∈ L := by
      intro Bx hBx hBA X hX hXB
      obtain ⟨w, hw⟩ := hXB
      obtain ⟨a0, ha0⟩ := hBA
      rw [mem_inter] at hw ha0
      have hwa : w ≠ a0 := notA X hX w hw.1 a0 ha0.2
      obtain ⟨β, hβw, hβa, hBe⟩ := third (hL.1 Bx hBx) hw.2 ha0.1 hwa
      exact ⟨w, hw.1, a0, ha0.2, β, hβw, hβa, hBe ▸ hBx⟩
    rcases classify hDsf hDI hx (by omega) with
      ⟨p, q, q', r, p', hnd, hsub, s0, s1, s2, s3, s4⟩ | ⟨p, q, t, r, a, b, hnd, hsub⟩
    · have key : ∀ Bx ∈ L, (Bx ∩ A).Nonempty → ({x, p, q} ∩ Bx).Nonempty → False := by
        intro Bx hBx hBA hXB
        obtain ⟨w, hw, a0, ha0, β, hβw, hβa, hB'⟩ := touch Bx hBx hBA _ s0 hXB
        have hwx : w = x ∨ w = p ∨ w = q := by simpa using hw
        have m : ∀ v, ∀ X ∈ disjointPart L A, v ∈ X → a0 ≠ v :=
          fun v X hX hv => (notA X hX v hv a0 ha0).symm
        exact P_touch hL hDL h8 hnd hsub s0 s1 s2 s3 s4
          ⟨m x _ s0 (by simp), m p _ s0 (by simp), m q _ s0 (by simp), m q' _ s2 (by simp),
            m r _ s3 (by simp), m p' _ s1 (by simp)⟩ hwx hB' hβw hβa
      rcases cover _ s0 with h | h
      · exact key B hB.1 hB.2 h
      · exact key C hC.1 hC.2 h
    · have hQ8 := card_le_eight (a1 := ({x, p, q} : Finset α)) (a2 := {x, p, t})
        (a3 := {x, q, t}) (a4 := {x, r, a}) (a5 := {x, r, b}) (a6 := {p, q, r})
        (a7 := {p, t, r}) (a8 := {q, t, r})
      have hDQ := eq_of_subset_of_card_le hsub (by omega)
      have s0 : ({x, p, q} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s1 : ({x, p, t} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s2 : ({x, q, t} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s3 : ({x, r, a} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s4 : ({x, r, b} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s5 : ({p, q, r} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s6 : ({p, t, r} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have s7 : ({q, t, r} : Finset α) ∈ disjointPart L A := by
        rw [hDQ]; simp only [mem_insert, mem_singleton, true_or, or_true]
      have key : ∀ Bx ∈ L, (Bx ∩ A).Nonempty → ({x, p, q} ∩ Bx).Nonempty → False := by
        intro Bx hBx hBA hXB
        obtain ⟨w, hw, a0, ha0, β, hβw, hβa, hB'⟩ := touch Bx hBx hBA _ s0 hXB
        have hwx : w = x ∨ w = p ∨ w = q := by simpa using hw
        have m : ∀ v, ∀ X ∈ disjointPart L A, v ∈ X → a0 ≠ v :=
          fun v X hX hv => (notA X hX v hv a0 ha0).symm
        exact Q_touch hL hDL hnd s0 s1 s2 s3 s4 s5 s6 s7
          ⟨m x _ s0 (by simp), m p _ s0 (by simp), m q _ s0 (by simp), m t _ s1 (by simp),
            m r _ s3 (by simp), m a _ s3 (by simp), m b _ s4 (by simp)⟩ hwx hB' hβw hβa
      rcases cover _ s0 with h | h
      · exact key B hB.1 hB.2 h
      · exact key C hC.1 hC.2 h
  exact ⟨hNI, bound10 hNsf hNI⟩

lemma four_avoid {L : Finset (Finset α)} (hL : IsSF 3 L) {t y z : α}
    (hA : ({t, y, z} : Finset α) ∈ L) {W : Finset (Finset α)}
    (hW : W ⊆ L.filter (fun X => t ∈ X)) (hW4 : 4 ≤ W.card)
    (havoid : ∀ Z ∈ W, y ∉ Z ∧ z ∉ Z) : False := by
  obtain ⟨Z1, hZ1⟩ := card_pos.mp (by omega : 0 < W.card)
  have hZ1' := mem_filter.mp (hW hZ1)
  obtain ⟨a, b, hab, hat, hbt, haZ, hbZ, hall⟩ := erase_pair (hL.1 Z1 hZ1'.1) hZ1'.2
  have hW' : 3 ≤ (W.erase Z1).card := by rw [card_erase_of_mem hZ1]; omega
  have cnt : ∀ c, c ≠ t → c ∈ Z1 → ((W.erase Z1).filter (fun X => c ∈ X)).card ≤ 1 := by
    intro c hct hcZ
    have hsub : (W.erase Z1).filter (fun X => c ∈ X) ⊆
        (L.filter (fun X => t ∈ X ∧ c ∈ X)).erase Z1 := by
      intro X hX
      simp only [mem_filter, mem_erase] at hX ⊢
      obtain ⟨⟨hne, hXW⟩, hcX⟩ := hX
      have := mem_filter.mp (hW hXW)
      exact ⟨hne, this.1, this.2, hcX⟩
    have h1 := card_le_card hsub
    have h2 := codeg_le_two hL (Ne.symm hct)
    rw [card_erase_of_mem (mem_filter.mpr ⟨hZ1'.1, hZ1'.2, hcZ⟩)] at h1
    omega
  have ca := cnt a hat haZ
  have cb := cnt b hbt hbZ
  have hne : ((W.erase Z1).filter (fun X => ¬(a ∈ X ∨ b ∈ X))).Nonempty := by
    have h1 := card_filter_add_card_filter_not (s := W.erase Z1) (fun X => a ∈ X ∨ b ∈ X)
    rw [filter_or] at h1
    have h2 := card_union_le ((W.erase Z1).filter (fun X => a ∈ X))
      ((W.erase Z1).filter (fun X => b ∈ X))
    rw [← card_pos]
    omega
  obtain ⟨Zk, hZk⟩ := hne
  rw [mem_filter, not_or, mem_erase] at hZk
  have hZk' := mem_filter.mp (hW hZk.1.2)
  obtain ⟨hy1, hz1⟩ := havoid Z1 hZ1
  obtain ⟨hyk, hzk⟩ := havoid Zk hZk.1.2
  exact sfk' hL hA hZ1'.1 hZk'.1 (I1 hZ1'.2 hy1 hz1) (I1 hZk'.2 hyk hzk)
    (inter_x hall hZk'.2 hZ1'.2 hZk.2.1 hZk.2.2) rfl rfl (k1 t)

lemma star_split {L : Finset (Finset α)} {t y z : α} :
    (L.filter (fun X => t ∈ X)).card ≤
      ((L.filter (fun X => t ∈ X)).filter (fun X => y ∉ X ∧ z ∉ X)).card +
      (L.filter (fun X => t ∈ X ∧ y ∈ X)).card + (L.filter (fun X => t ∈ X ∧ z ∈ X)).card -
      (L.filter (fun X => t ∈ X ∧ y ∈ X ∧ z ∈ X)).card := by
  set S := L.filter (fun X => t ∈ X)
  have h1 := card_filter_add_card_filter_not (s := S) (fun X => y ∈ X ∨ z ∈ X)
  rw [filter_or] at h1
  have h2 := card_union_add_card_inter (S.filter (fun X => y ∈ X)) (S.filter (fun X => z ∈ X))
  have e1 : S.filter (fun X => y ∈ X) = L.filter (fun X => t ∈ X ∧ y ∈ X) := by
    rw [filter_filter]
  have e2 : S.filter (fun X => z ∈ X) = L.filter (fun X => t ∈ X ∧ z ∈ X) := by
    rw [filter_filter]
  have e3 : S.filter (fun X => y ∈ X) ∩ S.filter (fun X => z ∈ X) =
      L.filter (fun X => t ∈ X ∧ y ∈ X ∧ z ∈ X) := by
    ext X; simp only [mem_inter, mem_filter, S]; tauto
  rw [e3, e1, e2] at h2
  rw [e1, e2] at h1
  simp only [not_or] at h1
  omega

lemma deg_le_six {L : Finset (Finset α)} (hL : IsSF 3 L) (t : α) : degree L t ≤ 6 := by
  by_contra h
  push Not at h
  unfold degree at h
  obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < (L.filter (fun X => t ∈ X)).card)
  have hA' := mem_filter.mp hA
  obtain ⟨y, z, hyz, hyt, hzt, hyA, hzA, -⟩ := erase_pair (hL.1 A hA'.1) hA'.2
  have hAe : A = {t, y, z} := eq3 (hL.1 A hA'.1) (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨Ne.symm hyt, Ne.symm hzt⟩, hyz⟩) hA'.2 hyA hzA
  have hsp := star_split (L := L) (t := t) (y := y) (z := z)
  have c1 := codeg_le_two hL (Ne.symm hyt)
  have c2 := codeg_le_two hL (Ne.symm hzt)
  have c3 : 1 ≤ (L.filter (fun X => t ∈ X ∧ y ∈ X ∧ z ∈ X)).card :=
    card_pos.mpr ⟨A, mem_filter.mpr ⟨hA'.1, hA'.2, hyA, hzA⟩⟩
  exact four_avoid hL (hAe ▸ hA'.1) (filter_subset _ _) (by omega)
    (fun Z hZ => (mem_filter.mp hZ).2)

lemma deg6_partner {L : Finset (Finset α)} (hL : IsSF 3 L) {t y z : α}
    (hA : ({t, y, z} : Finset α) ∈ L) (hyt : y ≠ t) (hzt : z ≠ t) (hyz : y ≠ z)
    (h6 : 6 ≤ degree L t) : ∃ B ∈ L, B ≠ {t, y, z} ∧ t ∈ B ∧ y ∈ B := by
  by_contra hcon
  push Not at hcon
  unfold degree at h6
  have hsp := star_split (L := L) (t := t) (y := y) (z := z)
  have c1 : (L.filter (fun X => t ∈ X ∧ y ∈ X)).card ≤ 1 := by
    rw [card_le_one]
    intro X hX Y hY
    rw [mem_filter] at hX hY
    have e1 : X = {t, y, z} := by
      by_contra h; exact hcon X hX.1 h hX.2.1 hX.2.2
    have e2 : Y = {t, y, z} := by
      by_contra h; exact hcon Y hY.1 h hY.2.1 hY.2.2
    rw [e1, e2]
  have c2 := codeg_le_two hL (Ne.symm hzt)
  have c3 : 1 ≤ (L.filter (fun X => t ∈ X ∧ y ∈ X ∧ z ∈ X)).card :=
    card_pos.mpr ⟨_, mem_filter.mpr ⟨hA, by simp, by simp, by simp⟩⟩
  exact four_avoid hL hA (filter_subset _ _) (by omega) (fun Z hZ => (mem_filter.mp hZ).2)

/-- the weight `e(t)`: ordered pairs `(A, B)` through `t` with `|A ∩ B| = 2`. -/
def ew (L : Finset (Finset α)) (t : α) : ℕ :=
  ∑ A ∈ L.filter (fun X => t ∈ X), (L.filter (fun B => t ∈ B ∧ (A ∩ B).card = 2)).card

lemma e_ge {L : Finset (Finset α)} (hL : IsSF 3 L) (t : α) (h6 : degree L t = 6) :
    12 ≤ ew L t := by
  have hA2 : ∀ A ∈ L.filter (fun X => t ∈ X),
      2 ≤ (L.filter (fun B => t ∈ B ∧ (A ∩ B).card = 2)).card := by
    intro A hA
    have hA' := mem_filter.mp hA
    obtain ⟨y, z, hyz, hyt, hzt, hyA, hzA, -⟩ := erase_pair (hL.1 A hA'.1) hA'.2
    have hAe : A = {t, y, z} := eq3 (hL.1 A hA'.1) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨Ne.symm hyt, Ne.symm hzt⟩, hyz⟩) hA'.2 hyA hzA
    have hAL : ({t, y, z} : Finset α) ∈ L := hAe ▸ hA'.1
    have hAL' : ({t, z, y} : Finset α) ∈ L := by rw [pair_comm]; exact hAL
    obtain ⟨By, hByL, hByne, htBy, hyBy⟩ := deg6_partner hL hAL hyt hzt hyz (by omega)
    obtain ⟨Bz, hBzL, hBzne, htBz, hzBz⟩ := deg6_partner hL hAL' hzt hyt (Ne.symm hyz) (by omega)
    have hBzne' : Bz ≠ A := by rw [hAe, pair_comm]; exact hBzne
    have hByne' : By ≠ A := by rw [hAe]; exact hByne
    have e1 : A ∩ By = {t, y} := inter_eq_pair (Ne.symm hByne') (hL.1 A hA'.1) (hL.1 By hByL)
      (Ne.symm hyt) hA'.2 hyA htBy hyBy
    have e2 : A ∩ Bz = {t, z} := inter_eq_pair (Ne.symm hBzne') (hL.1 A hA'.1) (hL.1 Bz hBzL)
      (Ne.symm hzt) hA'.2 hzA htBz hzBz
    have hne : By ≠ Bz := by
      intro h
      rw [h, e2] at e1
      have : z ∈ ({t, y} : Finset α) := by rw [← e1]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h' | h'
      · exact hzt h'
      · exact hyz h'.symm
    have hsub : ({By, Bz} : Finset (Finset α)) ⊆
        L.filter (fun B => t ∈ B ∧ (A ∩ B).card = 2) := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact mem_filter.mpr ⟨hByL, htBy, by rw [e1]; exact card_pair (Ne.symm hyt)⟩
      · exact mem_filter.mpr ⟨hBzL, htBz, by rw [e2]; exact card_pair (Ne.symm hzt)⟩
    have := card_le_card hsub
    rw [card_pair hne] at this
    exact this
  have := card_nsmul_le_sum _ _ 2 hA2
  unfold degree at h6
  rw [h6, smul_eq_mul] at this
  unfold ew
  omega

theorem count20 {L : Finset (Finset α)} (hL : IsSF 3 L)
    (hN : ∀ A ∈ L, L.card ≤ (closedNbhd L A).card + 7) : L.card ≤ 20 := by
  have hAU : ∀ A ∈ L, A ⊆ support L := fun A hA t ht => mem_biUnion.mpr ⟨A, hA, ht⟩
  -- (1) the intersection sizes summed over ordered pairs
  have key1 : ∀ A ∈ L, ∀ B ∈ L,
      (A ∩ B).card = ∑ t ∈ support L, if t ∈ A ∧ t ∈ B then 1 else 0 := by
    intro A hA B hB
    rw [← card_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hAU A hA h1, h1, h2⟩
    · rintro ⟨-, h⟩; exact h
  have I1 : ∑ A ∈ L, ∑ B ∈ L, (A ∩ B).card = ∑ t ∈ support L, (degree L t) ^ 2 := by
    rw [sum_congr rfl (fun A hA => sum_congr rfl (fun B hB => key1 A hA B hB))]
    rw [sum_congr rfl (fun A _ => sum_comm)]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have h1 : ∀ A : Finset α, (∑ B ∈ L, if t ∈ A ∧ t ∈ B then 1 else 0) =
        if t ∈ A then degree L t else 0 := by
      intro A
      by_cases h : t ∈ A
      · simp only [h, true_and, if_true]; rw [degree, card_filter]
      · simp [h]
    rw [sum_congr rfl (fun A _ => h1 A), sum_ite, sum_const_zero, add_zero, sum_const,
      smul_eq_mul, sq]
    rfl
  -- (2) the weights
  have I2 : ∑ t ∈ support L, ew L t =
      ∑ A ∈ L, ∑ B ∈ L, (if (A ∩ B).card = 2 then 2 else 0) := by
    have h1 : ∀ t, ew L t = ∑ A ∈ L, ∑ B ∈ L,
        (if t ∈ A ∧ t ∈ B ∧ (A ∩ B).card = 2 then 1 else 0) := by
      intro t
      unfold ew
      rw [sum_filter]
      apply sum_congr rfl
      intro A _
      by_cases h : t ∈ A
      · simp only [h, if_true, true_and]; rw [card_filter]
      · simp [h]
    rw [sum_congr rfl (fun t _ => h1 t), sum_comm]
    apply sum_congr rfl
    intro A hA
    rw [sum_comm]
    apply sum_congr rfl
    intro B hB
    by_cases h : (A ∩ B).card = 2
    · simp only [h, and_true, if_true]
      rw [← key1 A hA B hB, h]
    · simp [h]
  -- (3) degrees sum to 3|L|
  have I3 : ∑ t ∈ support L, degree L t = 3 * L.card := by
    have h1 : ∀ t, degree L t = ∑ A ∈ L, if t ∈ A then 1 else 0 := by
      intro t; rw [degree, card_filter]
    rw [sum_congr rfl (fun t _ => h1 t), sum_comm]
    have h2 : ∀ A ∈ L, (∑ t ∈ support L, if t ∈ A then 1 else 0) = 3 := by
      intro A hA
      rw [← card_filter, ← hL.1 A hA]
      congr 1
      ext t
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hAU A hA h, h⟩⟩
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  -- (4) pair identity
  have hpair : ∀ A ∈ L, ∀ B ∈ L, (A ∩ B).card = (if (B ∩ A).Nonempty then 1 else 0) +
      (if (A ∩ B).card = 2 then 1 else 0) + (if A = B then 2 else 0) := by
    intro A hA B hB
    have hA3 := hL.1 A hA
    have hB3 := hL.1 B hB
    have hle : (A ∩ B).card ≤ 3 := hA3 ▸ card_le_card inter_subset_left
    by_cases hAB : A = B
    · subst hAB
      rw [inter_self, hA3]
      have : A.Nonempty := card_pos.mp (by omega)
      simp [this]
    · have h3 : (A ∩ B).card ≠ 3 := by
        intro h
        have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        have h2 : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hAB (h1.symm.trans h2)
      rw [if_neg hAB, inter_comm B A]
      by_cases h0 : (A ∩ B).Nonempty
      · rw [if_pos h0]
        have := card_pos.mpr h0
        by_cases h2 : (A ∩ B).card = 2
        · rw [if_pos h2, h2]
        · rw [if_neg h2]; omega
      · rw [if_neg h0]
        rw [not_nonempty_iff_eq_empty] at h0
        rw [h0, card_empty]
        simp
  -- (5) pointwise inequality
  have hpt : ∀ t, 2 * (degree L t) ^ 2 ≤ 10 * degree L t + ew L t := by
    intro t
    rcases (by have := deg_le_six hL t; omega : degree L t ≤ 5 ∨ degree L t = 6) with h | h
    · have : (degree L t) ^ 2 ≤ 5 * degree L t := by rw [sq]; exact Nat.mul_le_mul_right _ h
      omega
    · have := e_ge hL t h
      rw [h]
      omega
  -- combine
  have hS : ∑ A ∈ L, ∑ B ∈ L, (A ∩ B).card =
      ∑ A ∈ L, ∑ B ∈ L, (if (B ∩ A).Nonempty then 1 else 0) +
      ∑ A ∈ L, ∑ B ∈ L, (if (A ∩ B).card = 2 then 1 else 0) + 2 * L.card := by
    rw [sum_congr rfl (fun A hA => sum_congr rfl (fun B hB => hpair A hA B hB))]
    simp only [sum_add_distrib]
    congr 1
    rw [sum_congr rfl (fun A hA => sum_ite_eq L A (fun _ => 2))]
    simp only [sum_ite_mem, inter_self, sum_const, smul_eq_mul]
    rw [mul_comm]
  have hS2 : ∑ A ∈ L, ∑ B ∈ L, (if (A ∩ B).card = 2 then 2 else 0) =
      2 * ∑ A ∈ L, ∑ B ∈ L, (if (A ∩ B).card = 2 then 1 else 0) := by
    rw [mul_sum]
    apply sum_congr rfl; intro A _
    rw [mul_sum]
    apply sum_congr rfl; intro B _
    split_ifs <;> simp
  have hNsum : ∑ A ∈ L, (closedNbhd L A).card =
      ∑ A ∈ L, ∑ B ∈ L, (if (B ∩ A).Nonempty then 1 else 0) := by
    apply sum_congr rfl; intro A _
    rw [closedNbhd, card_filter]
  have hsum_pt := sum_le_sum (s := support L) (fun t _ => hpt t)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, I3, I2, hS2] at hsum_pt
  have hsq : ∑ t ∈ support L, (degree L t) ^ 2 = _ := I1.symm
  rw [hsq, hS] at hsum_pt
  have hNb := sum_le_sum (s := L) (fun A hA => hN A hA)
  rw [sum_add_distrib, hNsum, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hNb
  nlinarith


lemma split_card (L : Finset (Finset α)) (A : Finset α) :
    L.card = (closedNbhd L A).card + (disjointPart L A).card := by
  have h := card_filter_add_card_filter_not (s := L) (fun B => (B ∩ A).Nonempty)
  have e : L.filter (fun B => ¬(B ∩ A).Nonempty) = disjointPart L A := by
    unfold disjointPart
    apply filter_congr
    intro B _
    exact not_nonempty_iff_eq_empty
  rw [e] at h
  unfold closedNbhd
  omega

lemma dis_inter {L : Finset (Finset α)} (hL : IsSF 3 L) {A : Finset α} (hA : A ∈ L) :
    IsIntersecting (disjointPart L A) := by
  have hDL : disjointPart L A ⊆ L := filter_subset _ _
  have hDA : ∀ X ∈ disjointPart L A, X ∩ A = ∅ := fun X hX => (mem_filter.mp hX).2
  have ne_empty : ∀ X ∈ L, X ≠ ∅ := by
    intro X hX h
    have := hL.1 X hX
    rw [h, card_empty] at this
    omega
  intro X hX Y hY
  by_contra hXY
  rw [not_nonempty_iff_eq_empty] at hXY
  have hXA := hDA X hX
  have hYA := hDA Y hY
  apply hL.2 X (hDL hX) Y (hDL hY) A hA
  refine ⟨?_, ?_, ?_, by rw [hXY, hXA], by rw [hXA, hYA]⟩
  · intro h; rw [h, inter_self] at hXY; exact ne_empty Y (hDL hY) hXY
  · intro h; rw [h, inter_self] at hXA; exact ne_empty A hA hXA
  · intro h; rw [h, inter_self] at hYA; exact ne_empty A hA hYA

theorem sf3_le_20 {L : Finset (Finset α)} (hL : IsSF 3 L) : L.card ≤ 20 := by
  by_cases h : ∃ A ∈ L, 8 ≤ (disjointPart L A).card
  · obtain ⟨A, hA, h8⟩ := h
    have h34 := (lemma34 L hL A hA h8).2
    have hDL : disjointPart L A ⊆ L := filter_subset _ _
    have hDsf : IsSF 3 (disjointPart L A) := ⟨fun X hX => hL.1 X (hDL hX),
      fun X hX Y hY Z hZ => hL.2 X (hDL hX) Y (hDL hY) Z (hDL hZ)⟩
    have hD := bound10 hDsf (dis_inter hL hA)
    have := split_card L A
    omega
  · push Not at h
    apply count20 hL
    intro A hA
    have := h A hA
    have := split_card L A
    omega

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

omit [DecidableEq α] in
lemma sf_image {β γ : Type*} [DecidableEq β] [DecidableEq γ] {r : ℕ} {F : Finset (Finset β)}
    (f : β ↪ γ) (hF : IsSF r F) : IsSF r (F.image (fun A => A.map f)) := by
  refine ⟨?_, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    rw [card_map]; exact hF.1 A hA
  · intro A' hA' B' hB' C' hC' hs
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    apply hF.2 A hA B hB C hC
    refine ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]), ?_, ?_⟩
    · apply map_injective f
      rw [map_inter, map_inter]; exact h4
    · apply map_injective f
      rw [map_inter, map_inter]; exact h5

omit [DecidableEq α] in
lemma int_image {β γ : Type*} [DecidableEq β] [DecidableEq γ] {F : Finset (Finset β)}
    (f : β ↪ γ) (hF : IsIntersecting F) : IsIntersecting (F.image (fun A => A.map f)) := by
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  rw [← map_inter]
  exact (hF A hA B hB).map

lemma pSF : IsSF 3 pFamily := by
  refine ⟨by decide +kernel, ?_⟩
  intro A hA B hB C hC
  revert A
  revert B
  revert C
  unfold IsThreeSunflower
  decide +kernel

lemma pI : IsIntersecting pFamily := by
  unfold IsIntersecting
  decide +kernel

lemma pCard : pFamily.card = 10 := by decide +kernel

lemma twenty_mem : 20 ∈ familySizes 3 := by
  refine ⟨Fin 6 ⊕ Fin 6, inferInstance,
    pFamily.image (fun A => A.map Function.Embedding.inl) ∪
      pFamily.image (fun A => A.map Function.Embedding.inr), ?_, ?_⟩
  · refine sf_union (sf_image _ pSF) (sf_image _ pSF) (int_image _ pI) (int_image _ pI) ?_
    intro A hA B hB
    obtain ⟨A0, -, rfl⟩ := mem_image.mp hA
    obtain ⟨B0, -, rfl⟩ := mem_image.mp hB
    ext z
    simp only [mem_inter, mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
      notMem_empty, iff_false, not_and]
    rintro ⟨a, -, rfl⟩ ⟨b, -, h⟩
    cases h
  · rw [card_union_of_disjoint]
    · rw [card_image_of_injective _ (map_injective _), card_image_of_injective _ (map_injective _),
        pCard]
    · rw [disjoint_left]
      intro A hA hA'
      obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hA
      obtain ⟨B0, hB0, h⟩ := mem_image.mp hA'
      have hne : A0.Nonempty := card_pos.mp (by rw [pSF.1 A0 hA0]; norm_num)
      obtain ⟨a, ha⟩ := hne
      have : Sum.inl a ∈ B0.map Function.Embedding.inr := by
        rw [h]; exact mem_map_of_mem _ ha
      simp at this

lemma inter_insert_erase {A B : Finset α} {x : α} (hA : x ∈ A) (hB : x ∈ B) :
    A ∩ B = insert x (A.erase x ∩ B.erase x) := by
  ext z
  simp only [mem_inter, mem_insert, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : z = x
    · exact Or.inl h
    · exact Or.inr ⟨⟨h, h1⟩, ⟨h, h2⟩⟩
  · rintro (rfl | ⟨⟨_, h1⟩, ⟨_, h2⟩⟩)
    · exact ⟨hA, hB⟩
    · exact ⟨h1, h2⟩

lemma link_sf {F : Finset (Finset α)} (hF : IsSF 4 F) (x : α) :
    IsSF 3 ((F.filter (fun A => x ∈ A)).image (fun A => A.erase x)) := by
  refine ⟨?_, ?_⟩
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    rw [mem_filter] at hA
    rw [card_erase_of_mem hA.2, hF.1 A hA.1]
  · intro A' hA' B' hB' C' hC' hs
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hC'
    rw [mem_filter] at hA hB hC
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    apply hF.2 A hA.1 B hB.1 C hC.1
    refine ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), fun h => h3 (by rw [h]), ?_, ?_⟩
    · rw [inter_insert_erase hA.2 hB.2, inter_insert_erase hA.2 hC.2, h4]
    · rw [inter_insert_erase hA.2 hC.2, inter_insert_erase hB.2 hC.2, h5]

lemma erase_injOn (F : Finset (Finset α)) (x : α) :
    Set.InjOn (fun A : Finset α => A.erase x) (F.filter (fun A => x ∈ A) : Set (Finset α)) := by
  intro A hA B hB h
  simp only [coe_filter, Set.mem_setOf_eq] at hA hB
  have := congrArg (insert x) h
  simp only at this
  rwa [insert_erase hA.2, insert_erase hB.2] at this

end P2MSol35

open P2MSol35 in
theorem solution :
    IsGreatest (familySizes 3) 20 ∧
    ∀ (α : Type*) [DecidableEq α] (F : Finset (Finset α)), IsSF 4 F →
      (∀ x, degree F x ≤ 20) ∧
      (∀ x y, x ≠ y → codegree F x y ≤ 6) ∧
      (∀ x y z, x ≠ y → x ≠ z → y ≠ z → tripleDegree F x y z ≤ 2) := by
  refine ⟨⟨twenty_mem, ?_⟩, ?_⟩
  · rintro n ⟨β, inst, F, hF, rfl⟩
    exact sf3_le_20 hF
  · intro α _ F hF
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have h1 := sf3_le_20 (link_sf hF x)
      rw [card_image_of_injOn (erase_injOn F x)] at h1
      exact h1
    · intro x y hxy
      have h1 := deg_le_six (link_sf hF x) y
      refine le_trans ?_ h1
      unfold codegree degree
      apply card_le_card_of_injOn (fun A => A.erase x)
      · intro A hA
        rw [mem_coe, mem_filter] at hA
        rw [mem_coe, mem_filter]
        exact ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨hA.1, hA.2.1⟩, rfl⟩,
          mem_erase.mpr ⟨Ne.symm hxy, hA.2.2⟩⟩
      · intro A hA B hB h
        simp only [coe_filter, Set.mem_setOf_eq] at hA hB
        have := congrArg (insert x) h
        simp only at this
        rwa [insert_erase hA.2.1, insert_erase hB.2.1] at this
    · intro x y z hxy hxz hyz
      have h1 := codeg_le_two (link_sf hF x) hyz
      refine le_trans ?_ h1
      unfold tripleDegree
      apply card_le_card_of_injOn (fun A => A.erase x)
      · intro A hA
        rw [mem_coe, mem_filter] at hA
        rw [mem_coe, mem_filter]
        exact ⟨mem_image.mpr ⟨A, mem_filter.mpr ⟨hA.1, hA.2.1⟩, rfl⟩,
          mem_erase.mpr ⟨Ne.symm hxy, hA.2.2.1⟩, mem_erase.mpr ⟨Ne.symm hxz, hA.2.2.2⟩⟩
      · intro A hA B hB h
        simp only [coe_filter, Set.mem_setOf_eq] at hA hB
        have := congrArg (insert x) h
        simp only at this
        rwa [insert_erase hA.2.1, insert_erase hB.2.1] at this
