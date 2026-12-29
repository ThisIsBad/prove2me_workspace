import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

open RobertsonSeymour1991.GM10.Minimax SimpleGraph

namespace Gb8P32

lemma kappa_empty_le {E : Type} {κ : Set E → ℤ} (hκ : IsConnectivityFunction κ) (X : Set E) :
    κ ∅ ≤ κ X := by
  have h1 := hκ.2 X Xᶜ
  rw [Set.union_compl_self, Set.inter_compl_self] at h1
  have h2 := hκ.1 X
  have h3 := hκ.1 ∅
  rw [Set.compl_empty] at h3
  linarith

lemma posimod {E : Type} {κ : Set E → ℤ} (hκ : IsConnectivityFunction κ) (A B : Set E) :
    κ (A \ B) + κ (B \ A) ≤ κ A + κ B := by
  have h1 := hκ.2 A Bᶜ
  have h2 : κ (B \ A) = κ (A ∪ Bᶜ) := by rw [hκ.1 (B \ A), Set.compl_sdiff]
  have h3 : A ∩ Bᶜ = A \ B := (Set.sdiff_eq A B).symm
  rw [h2, ← h3]
  rw [← hκ.1 B] at h1
  linarith

lemma dist_fork {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r t w₁ w₂ : Fin n)
    (h1 : T.Adj t w₁) (h2 : T.Adj t w₂) (h12 : w₁ ≠ w₂) :
    T.dist r t < T.dist r w₁ ∨ T.dist r t < T.dist r w₂ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hd1, hd2⟩ := hcon
  have key : ∀ w, T.Adj t w → T.dist r w ≤ T.dist r t →
      ∃ p : T.Walk r w, p.IsPath ∧ t ∉ p.support := by
    intro w hw hd
    obtain ⟨p, hp, hpl⟩ := (hT.connected.preconnected r w).exists_path_of_dist
    refine ⟨p, hp, ?_⟩
    intro ht
    have hsplit := p.take_spec ht
    have h1' : T.dist r t ≤ (p.takeUntil t ht).length := SimpleGraph.dist_le _
    have h2' : 0 < (p.dropUntil t ht).length := by
      rcases Nat.eq_zero_or_pos (p.dropUntil t ht).length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) hw.ne
      · exact h
    have : p.length = (p.takeUntil t ht).length + (p.dropUntil t ht).length := by
      rw [← SimpleGraph.Walk.length_append, hsplit]
    omega
  obtain ⟨p₁, hp₁, ht₁⟩ := key w₁ h1 hd1
  obtain ⟨p₂, hp₂, ht₂⟩ := key w₂ h2 hd2
  have q₁ := hp₁.concat ht₁ h1.symm
  have q₂ := hp₂.concat ht₂ h2.symm
  have heq : (⟨p₁.concat h1.symm, q₁⟩ : T.Path r t) = ⟨p₂.concat h2.symm, q₂⟩ :=
    (hT.isAcyclic.subsingleton_path r t).elim _ _
  have : p₁.concat h1.symm = p₂.concat h2.symm := congrArg Subtype.val heq
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj this
  exact h12 hv

noncomputable def mvα {E : Type} {n : ℕ} (α : Fin n → Fin n → Set E) (t w₁ w₂ : Fin n) :
    Fin n → Fin n → Set E :=
  fun u w => if u = t ∧ w = w₁ then α t w₁ \ α t w₂
    else if u = w₁ ∧ w = t then (α t w₁ \ α t w₂)ᶜ else α u w

lemma mvα_tw {E : Type} {n : ℕ} (α : Fin n → Fin n → Set E) (t w₁ w₂ : Fin n) :
    mvα α t w₁ w₂ t w₁ = α t w₁ \ α t w₂ := by simp [mvα]

lemma mvα_wt {E : Type} {n : ℕ} (α : Fin n → Fin n → Set E) (t w₁ w₂ : Fin n) (h : t ≠ w₁) :
    mvα α t w₁ w₂ w₁ t = (α t w₁ \ α t w₂)ᶜ := by
  simp [mvα, h.symm]

lemma mvα_other {E : Type} {n : ℕ} (α : Fin n → Fin n → Set E) (t w₁ w₂ u w : Fin n)
    (h1 : ¬ (u = t ∧ w = w₁)) (h2 : ¬ (u = w₁ ∧ w = t)) : mvα α t w₁ w₂ u w = α u w := by
  simp only [mvα, if_neg h1, if_neg h2]

lemma ncard_three {n : ℕ} {T : SimpleGraph (Fin n)} (hT : IsTernaryTree T) {t w₁ w₂ : Fin n}
    (h1 : T.Adj t w₁) (h2 : T.Adj t w₂) (h12 : w₁ ≠ w₂) : (T.neighborSet t).ncard = 3 := by
  rcases hT.2 t with h | h
  · exfalso
    have hsub : ({w₁, w₂} : Set (Fin n)) ⊆ T.neighborSet t := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      exacts [h1, h2]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair h12, h] at this
    omega
  · exact h

lemma mem_three {n : ℕ} {T : SimpleGraph (Fin n)} {t a b c y : Fin n}
    (h3 : (T.neighborSet t).ncard = 3)
    (ha : T.Adj t a) (hb : T.Adj t b) (hc : T.Adj t c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hy : T.Adj t y) : y = a ∨ y = b ∨ y = c := by
  have hsub : ({a, b, c} : Set (Fin n)) ⊆ T.neighborSet t := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    exacts [ha, hb, hc]
  have hcard : ({a, b, c} : Set (Fin n)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have heq : ({a, b, c} : Set (Fin n)) = T.neighborSet t :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, h3]) (Set.toFinite _)
  have : y ∈ ({a, b, c} : Set (Fin n)) := by rw [heq]; exact hy
  simpa using this

lemma sub3 {α β : Type} (f : α → Set β) {a b c y : α} (hy : y = a ∨ y = b ∨ y = c) :
    f y ⊆ f a ∪ f b ∪ f c := by
  rcases hy with rfl | rfl | rfl <;> intro x hx <;> simp [hx]

noncomputable def mvL {E : Type} {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (hκ : IsConnectivityFunction κ)
    (L : TreeLabelling κ 𝒜 n) (t w₁ w₂ : Fin n) (h1 : L.T.Adj t w₁) (h2 : L.T.Adj t w₂)
    (h12 : w₁ ≠ w₂)
    (hle : κ (L.α t w₁ \ L.α t w₂) ≤ κ (L.α t w₁)) : TreeLabelling κ 𝒜 n where
  T := L.T
  ternary := L.ternary
  α := mvα L.α t w₁ w₂
  efficient := by
    intro u w huw
    by_cases ha : u = t ∧ w = w₁
    · rw [ha.1, ha.2, mvα_tw]; exact le_trans hle (L.efficient _ _ h1)
    by_cases hb : u = w₁ ∧ w = t
    · rw [hb.1, hb.2, mvα_wt _ _ _ _ h1.ne, ← hκ.1]; exact le_trans hle (L.efficient _ _ h1)
    rw [mvα_other _ _ _ _ _ _ ha hb]; exact L.efficient _ _ huw
  compl := by
    intro u w huw
    by_cases ha : u = t ∧ w = w₁
    · rw [ha.1, ha.2, mvα_tw, mvα_wt _ _ _ _ h1.ne, compl_compl]
    by_cases hb : u = w₁ ∧ w = t
    · rw [hb.1, hb.2, mvα_tw, mvα_wt _ _ _ _ h1.ne]
    rw [mvα_other _ _ _ _ _ _ ha hb,
      mvα_other _ _ _ _ _ _ (fun h => hb ⟨h.2, h.1⟩) (fun h => ha ⟨h.2, h.1⟩)]
    exact L.compl _ _ huw
  leaf := by
    intro u w huw hleaf
    by_cases ha : u = t ∧ w = w₁
    · exfalso
      rw [ha.1, ncard_three L.ternary h1 h2 h12] at hleaf
      omega
    by_cases hb : u = w₁ ∧ w = t
    · rw [hb.1, hb.2, mvα_wt _ _ _ _ h1.ne]
      rw [hb.1] at hleaf
      have hold := L.leaf w₁ t h1.symm hleaf
      rw [L.compl w₁ t h1.symm] at hold
      have hsub : (L.α t w₁)ᶜ ⊆ (L.α t w₁ \ L.α t w₂)ᶜ :=
        Set.compl_subset_compl.mpr Set.sdiff_subset
      rcases hold with h | ⟨X, hX, h⟩
      · left; rw [h] at hsub; exact Set.eq_univ_of_univ_subset hsub
      · right; refine ⟨X, hX, Set.eq_univ_of_univ_subset ?_⟩
        rw [← h]; exact Set.union_subset_union_left _ hsub
    rw [mvα_other _ _ _ _ _ _ ha hb]; exact L.leaf _ _ huw hleaf
  node := by
    intro u a b c ha hb hc hab hac hbc
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ L.α u a ∪ L.α u b ∪ L.α u c := by
      rw [L.node u a b c ha hb hc hab hac hbc]; exact Set.mem_univ x
    have key : ∀ y, (y = a ∨ y = b ∨ y = c) →
        L.α u y ⊆ mvα L.α t w₁ w₂ u a ∪ mvα L.α t w₁ w₂ u b ∪ mvα L.α t w₁ w₂ u c := by
      intro y hy
      by_cases hty : u = t ∧ y = w₁
      · obtain ⟨hu, hyw⟩ := hty
        rw [hu] at ha hb hc ⊢
        rw [hyw] at hy ⊢
        intro z hz
        by_cases hzB : z ∈ L.α t w₂
        · have hw2 := mem_three (ncard_three L.ternary h1 h2 h12) ha hb hc hab hac hbc h2
          apply sub3 (mvα L.α t w₁ w₂ t) hw2
          rw [mvα_other _ _ _ _ _ _ (fun h => h12 h.2.symm) (fun h => h1.ne h.1)]
          exact hzB
        · apply sub3 (mvα L.α t w₁ w₂ t) hy
          rw [mvα_tw]
          exact ⟨hz, hzB⟩
      · have hsub : L.α u y ⊆ mvα L.α t w₁ w₂ u y := by
          by_cases hb' : u = w₁ ∧ y = t
          · rw [hb'.1, hb'.2, mvα_wt _ _ _ _ h1.ne, L.compl w₁ t h1.symm]
            exact Set.compl_subset_compl.mpr Set.sdiff_subset
          · rw [mvα_other _ _ _ _ _ _ hty hb']
        exact hsub.trans (sub3 (mvα L.α t w₁ w₂ u) hy)
    rcases hx with (hx | hx) | hx
    · exact key a (Or.inl rfl) hx
    · exact key b (Or.inr (Or.inl rfl)) hx
    · exact key c (Or.inr (Or.inr rfl)) hx

open Classical in
noncomputable def Φ₁ {E : Type} (κ : Set E → ℤ) {n : ℕ} (T : SimpleGraph (Fin n))
    (α : Fin n → Fin n → Set E) : ℕ :=
  ∑ p : Fin n × Fin n, if T.Adj p.1 p.2 then (κ (α p.1 p.2) - κ ∅).toNat else 0

open Classical in
noncomputable def Φ₂ {E : Type} {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n)
    (α : Fin n → Fin n → Set E) : ℕ :=
  ∑ p : Fin n × Fin n,
    if T.Adj p.1 p.2 ∧ T.dist r p.1 < T.dist r p.2 then (α p.1 p.2).ncard else 0

lemma kappa_mv_le {E : Type} {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (hκ : IsConnectivityFunction κ) (L : TreeLabelling κ 𝒜 n) (t w₁ w₂ : Fin n)
    (h1 : L.T.Adj t w₁) (hle : κ (L.α t w₁ \ L.α t w₂) ≤ κ (L.α t w₁)) (u w : Fin n) :
    κ (mvα L.α t w₁ w₂ u w) ≤ κ (L.α u w) := by
  by_cases ha : u = t ∧ w = w₁
  · rw [ha.1, ha.2, mvα_tw]; exact hle
  by_cases hb : u = w₁ ∧ w = t
  · rw [hb.1, hb.2, mvα_wt _ _ _ _ h1.ne, L.compl w₁ t h1.symm, ← hκ.1, ← hκ.1]; exact hle
  rw [mvα_other _ _ _ _ _ _ ha hb]

lemma Φ₁_le {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (hκ : IsConnectivityFunction κ) (L : TreeLabelling κ 𝒜 n) (t w₁ w₂ : Fin n)
    (h1 : L.T.Adj t w₁) (hle : κ (L.α t w₁ \ L.α t w₂) ≤ κ (L.α t w₁)) :
    Φ₁ κ L.T (mvα L.α t w₁ w₂) ≤ Φ₁ κ L.T L.α := by
  unfold Φ₁
  apply Finset.sum_le_sum
  intro p _
  split_ifs with hp
  · have := kappa_mv_le hκ L t w₁ w₂ h1 hle p.1 p.2
    omega
  · exact le_refl _

lemma Φ₁_lt {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (hκ : IsConnectivityFunction κ) (L : TreeLabelling κ 𝒜 n) (t w₁ w₂ : Fin n)
    (h1 : L.T.Adj t w₁) (hlt : κ (L.α t w₁ \ L.α t w₂) < κ (L.α t w₁)) :
    Φ₁ κ L.T (mvα L.α t w₁ w₂) < Φ₁ κ L.T L.α := by
  unfold Φ₁
  apply Finset.sum_lt_sum
  · intro p _
    split_ifs with hp
    · have := kappa_mv_le hκ L t w₁ w₂ h1 hlt.le p.1 p.2
      omega
    · exact le_refl _
  · refine ⟨(t, w₁), Finset.mem_univ _, ?_⟩
    simp only [if_pos h1]
    rw [mvα_tw]
    have := kappa_empty_le hκ (L.α t w₁ \ L.α t w₂)
    omega

lemma Φ₂_lt {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (L : TreeLabelling κ 𝒜 n) (r t w₁ w₂ : Fin n)
    (h1 : L.T.Adj t w₁) (hd : L.T.dist r t < L.T.dist r w₁)
    (hne : (L.α t w₁ ∩ L.α t w₂).Nonempty) :
    Φ₂ L.T r (mvα L.α t w₁ w₂) < Φ₂ L.T r L.α := by
  unfold Φ₂
  apply Finset.sum_lt_sum
  · intro p _
    split_ifs with hc
    · by_cases ha : p.1 = t ∧ p.2 = w₁
      · rw [ha.1, ha.2, mvα_tw]; exact Set.ncard_le_ncard Set.sdiff_subset
      by_cases hb : p.1 = w₁ ∧ p.2 = t
      · exfalso; rw [hb.1, hb.2] at hc; omega
      rw [mvα_other _ _ _ _ _ _ ha hb]
    · exact le_refl _
  · refine ⟨(t, w₁), Finset.mem_univ _, ?_⟩
    simp only [if_pos (And.intro h1 hd)]
    rw [mvα_tw]
    refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => ?_⟩ (Set.toFinite _)
    obtain ⟨x, hxA, hxB⟩ := hne
    exact (h hxA).2 hxB

end Gb8P32

open Gb8P32 in
theorem solution {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) (n : ℕ) (L : TreeLabelling κ 𝒜 n) :
    ∃ L' : TreeLabelling κ 𝒜 n, L'.T = L.T ∧ L'.IsExact := by
  obtain ⟨r⟩ := L.ternary.1.connected.nonempty
  suffices H : ∀ a b : ℕ, ∀ L' : TreeLabelling κ 𝒜 n, L'.T = L.T → Φ₁ κ L'.T L'.α = a →
      Φ₂ L'.T r L'.α = b → ∃ L'' : TreeLabelling κ 𝒜 n, L''.T = L.T ∧ L''.IsExact from
    H _ _ L rfl rfl rfl
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro L' hT ha hb
  by_cases hex : L'.IsExact
  · exact ⟨L', hT, hex⟩
  · have claim : ∀ t w₁ w₂, L'.T.Adj t w₁ → L'.T.Adj t w₂ → w₁ ≠ w₂ →
        (L'.α t w₁ ∩ L'.α t w₂).Nonempty → L'.T.dist r t < L'.T.dist r w₁ →
        ∃ L'' : TreeLabelling κ 𝒜 n, L''.T = L.T ∧ L''.IsExact := by
      intro t w₁ w₂ h1 h2 h12 hne hd
      have hpm := posimod hκ (L'.α t w₁) (L'.α t w₂)
      by_cases hle : κ (L'.α t w₁ \ L'.α t w₂) ≤ κ (L'.α t w₁)
      · let L₂ := mvL hκ L' t w₁ w₂ h1 h2 h12 hle
        have e1 : Φ₁ κ L₂.T L₂.α ≤ Φ₁ κ L'.T L'.α := Φ₁_le hκ L' t w₁ w₂ h1 hle
        have e2 : Φ₂ L₂.T r L₂.α < Φ₂ L'.T r L'.α := Φ₂_lt L' r t w₁ w₂ h1 hd hne
        rcases lt_or_eq_of_le e1 with e1 | e1
        · exact iha _ (by omega) _ L₂ hT rfl rfl
        · exact ihb _ (by omega) L₂ hT (by omega) rfl
      · have hle' : κ (L'.α t w₂ \ L'.α t w₁) < κ (L'.α t w₂) := by linarith
        let L₂ := mvL hκ L' t w₂ w₁ h2 h1 h12.symm hle'.le
        have e1 : Φ₁ κ L₂.T L₂.α < Φ₁ κ L'.T L'.α := Φ₁_lt hκ L' t w₂ w₁ h2 hle'
        exact iha _ (by omega) _ L₂ hT rfl rfl
    simp only [TreeLabelling.IsExact, not_forall] at hex
    obtain ⟨t, w₁, w₂, h1, h2, h12, hne⟩ := hex
    have hne' : (L'.α t w₁ ∩ L'.α t w₂).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    rcases dist_fork L'.ternary.1 r t w₁ w₂ h1 h2 h12 with hd | hd
    · exact claim t w₁ w₂ h1 h2 h12 hne' hd
    · exact claim t w₂ w₁ h2 h1 h12.symm (by rwa [Set.inter_comm]) hd
