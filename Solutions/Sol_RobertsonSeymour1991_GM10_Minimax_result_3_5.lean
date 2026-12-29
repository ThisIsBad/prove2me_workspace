import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

open RobertsonSeymour1991.GM10.Minimax SimpleGraph

namespace Gb8T

def side {n : ℕ} (T : SimpleGraph (Fin n)) (u w : Fin n) : Set (Fin n) :=
  {x | (T.deleteEdges {s(u, w)}).Reachable u x}

lemma mem_side {n : ℕ} {T : SimpleGraph (Fin n)} {u w x : Fin n} :
    x ∈ side T u w ↔ ∃ p : T.Walk u x, s(u, w) ∉ p.edges :=
  reachable_deleteEdges_iff_exists_walk

lemma self_mem_side {n : ℕ} (T : SimpleGraph (Fin n)) (u w : Fin n) : u ∈ side T u w :=
  mem_side.mpr ⟨Walk.nil, by simp⟩

lemma bridge {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsAcyclic) {a u : Fin n} (h : T.Adj a u)
    (p : T.Walk a u) : s(a, u) ∈ p.edges :=
  isBridge_iff_forall_walk_mem_edges.mp (isAcyclic_iff_forall_adj_isBridge.mp hT h) p

lemma not_mem_side {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsAcyclic) {a u : Fin n}
    (h : T.Adj a u) : u ∉ side T a u := by
  intro hu
  obtain ⟨p, hp⟩ := mem_side.mp hu
  exact hp (bridge hT h p)

lemma side_sub {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsAcyclic) {u w a : Fin n}
    (ha : T.Adj u a) (haw : a ≠ w) : side T a u ⊆ side T u w := by
  intro x hx
  obtain ⟨p, hp⟩ := mem_side.mp hx
  refine mem_side.mpr ⟨Walk.cons ha p, ?_⟩
  rw [Walk.edges_cons, List.mem_cons, not_or]
  constructor
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact haw h.symm
    · exact ha.ne h
  · intro h
    have hu : u ∈ p.support := p.fst_mem_support_of_mem_edges h
    have := bridge hT ha.symm (p.takeUntil u hu)
    exact hp (p.edges_takeUntil_subset_edges hu this)

lemma side_split {n : ℕ} {T : SimpleGraph (Fin n)} {u w v : Fin n} (hv : v ∈ side T u w)
    (hvu : v ≠ u) : ∃ a, T.Adj u a ∧ a ≠ w ∧ v ∈ side T a u := by
  obtain ⟨p, hp⟩ := mem_side.mp hv
  have hp' : s(u, w) ∉ p.bypass.edges := fun h => hp (p.edges_bypass_subset_edges h)
  have hpath := p.bypass_isPath
  generalize p.bypass = q at hp' hpath
  cases q with
  | nil => exact absurd rfl hvu
  | @cons _ a _ h q =>
    rw [Walk.cons_isPath_iff] at hpath
    rw [Walk.edges_cons, List.mem_cons, not_or] at hp'
    refine ⟨a, h, ?_, mem_side.mpr ⟨q, ?_⟩⟩
    · rintro rfl; exact hp'.1 rfl
    · intro he; exact hpath.2 (q.snd_mem_support_of_mem_edges he)

lemma leaf_nbr {n : ℕ} {T : SimpleGraph (Fin n)} {u w y : Fin n}
    (h1 : (T.neighborSet u).ncard = 1) (hw : T.Adj u w) (hy : T.Adj u y) : y = w := by
  obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
  have h1' : w ∈ T.neighborSet u := hw
  have h2' : y ∈ T.neighborSet u := hy
  rw [hz, Set.mem_singleton_iff] at h1' h2'
  rw [h1', h2']

lemma three_nbr {n : ℕ} {T : SimpleGraph (Fin n)} {u w : Fin n}
    (h3 : (T.neighborSet u).ncard = 3) (hw : T.Adj u w) :
    ∃ a b, T.Adj u a ∧ T.Adj u b ∧ w ≠ a ∧ w ≠ b ∧ a ≠ b ∧
      ∀ y, T.Adj u y → y = w ∨ y = a ∨ y = b := by
  obtain ⟨p, q, s, hpq, hps, hqs, hN⟩ := Set.ncard_eq_three.mp h3
  have hmem : ∀ y, T.Adj u y ↔ y = p ∨ y = q ∨ y = s := by
    intro y
    have : y ∈ T.neighborSet u ↔ y ∈ ({p, q, s} : Set (Fin n)) := by rw [hN]
    simpa using this
  have hp := (hmem p).mpr (Or.inl rfl)
  have hq := (hmem q).mpr (Or.inr (Or.inl rfl))
  have hs := (hmem s).mpr (Or.inr (Or.inr rfl))
  rcases (hmem w).mp hw with h | h | h
  · subst h
    exact ⟨q, s, hq, hs, hpq, hps, hqs, fun y hy => (hmem y).mp hy⟩
  · subst h
    refine ⟨p, s, hp, hs, hpq.symm, hqs, hps, fun y hy => ?_⟩
    rcases (hmem y).mp hy with h | h | h <;> simp [h]
  · subst h
    refine ⟨p, q, hp, hq, hps.symm, hqs.symm, hpq, fun y hy => ?_⟩
    rcases (hmem y).mp hy with h | h | h <;> simp [h]

end Gb8T
namespace Gb8P33
open Gb8T

lemma main {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} {n : ℕ}
    (L : TreeLabelling κ 𝒜 n) (hL : L.IsExact) :
    ∀ m : ℕ, ∀ u w : Fin n, (side L.T u w).ncard = m → L.T.Adj u w →
      (∀ v y, (L.T.neighborSet v).ncard = 1 → L.T.Adj v y → v ∈ side L.T u w →
        (L.α v y)ᶜ ⊆ (L.α u w)ᶜ) ∧
      (∀ x ∈ (L.α u w)ᶜ, ∃ v y, (L.T.neighborSet v).ncard = 1 ∧ L.T.Adj v y ∧
        v ∈ side L.T u w ∧ x ∈ (L.α v y)ᶜ) ∧
      (∀ v₁ y₁ v₂ y₂, (L.T.neighborSet v₁).ncard = 1 → L.T.Adj v₁ y₁ → v₁ ∈ side L.T u w →
        (L.T.neighborSet v₂).ncard = 1 → L.T.Adj v₂ y₂ → v₂ ∈ side L.T u w → v₁ ≠ v₂ →
        Disjoint (L.α v₁ y₁)ᶜ (L.α v₂ y₂)ᶜ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u w hm huw
  have hT := L.ternary
  rcases hT.2 u with hu1 | hu3
  · have hside : ∀ v, v ∈ side L.T u w → v = u := by
      intro v hv
      by_contra hvu
      obtain ⟨a, ha, haw, _⟩ := side_split hv hvu
      exact haw (leaf_nbr hu1 huw ha)
    refine ⟨?_, ?_, ?_⟩
    · intro v y _ hy hv
      have hvu := hside v hv
      have hyw : y = w := leaf_nbr hu1 huw (by rw [← hvu]; exact hy)
      intro x hx
      rw [hvu, hyw] at hx
      exact hx
    · intro x hx
      exact ⟨u, w, hu1, huw, self_mem_side _ _ _, hx⟩
    · intro v₁ y₁ v₂ y₂ _ _ h1 _ _ h2 hne
      exact absurd ((hside v₁ h1).trans (hside v₂ h2).symm) hne
  · obtain ⟨a, b, ha, hb, hwa, hwb, hab, hall⟩ := three_nbr hu3 huw
    have hlt : ∀ c, L.T.Adj u c → c ≠ w → (side L.T c u).ncard < m := by
      intro c hc hcw
      rw [← hm]
      refine Set.ncard_lt_ncard ⟨side_sub hT.1.isAcyclic hc hcw, fun h => ?_⟩ (Set.toFinite _)
      exact not_mem_side hT.1.isAcyclic hc.symm (h (self_mem_side _ _ _))
    obtain ⟨Ia1, Ia2, Ia3⟩ := ih _ (hlt a ha hwa.symm) a u rfl ha.symm
    obtain ⟨Ib1, Ib2, Ib3⟩ := ih _ (hlt b hb hwb.symm) b u rfl hb.symm
    have dwa : L.α u w ∩ L.α u a = ∅ := hL u w a huw ha hwa
    have dwb : L.α u w ∩ L.α u b = ∅ := hL u w b huw hb hwb
    have dab : L.α u a ∩ L.α u b = ∅ := hL u a b ha hb hab
    have hcov : L.α u w ∪ L.α u a ∪ L.α u b = Set.univ := L.node u w a b huw ha hb hwa hwb hab
    have ca : (L.α a u)ᶜ = L.α u a := by rw [L.compl a u ha.symm, compl_compl]
    have cb : (L.α b u)ᶜ = L.α u b := by rw [L.compl b u hb.symm, compl_compl]
    have hsplit : ∀ v, (L.T.neighborSet v).ncard = 1 → v ∈ side L.T u w →
        v ∈ side L.T a u ∨ v ∈ side L.T b u := by
      intro v hv1 hv
      have hvu : v ≠ u := by
        intro h; rw [h, hu3] at hv1; omega
      obtain ⟨c, hc, hcw, hvc⟩ := side_split hv hvu
      rcases hall c hc with h | h | h
      · exact absurd h hcw
      · left; rw [← h]; exact hvc
      · right; rw [← h]; exact hvc
    have suba : (L.α a u)ᶜ ⊆ (L.α u w)ᶜ := by
      rw [ca]
      intro x hx hx'
      have : x ∈ L.α u w ∩ L.α u a := ⟨hx', hx⟩
      rw [dwa] at this; exact this
    have subb : (L.α b u)ᶜ ⊆ (L.α u w)ᶜ := by
      rw [cb]
      intro x hx hx'
      have : x ∈ L.α u w ∩ L.α u b := ⟨hx', hx⟩
      rw [dwb] at this; exact this
    refine ⟨?_, ?_, ?_⟩
    · intro v y hv1 hy hv
      rcases hsplit v hv1 hv with h | h
      · exact (Ia1 v y hv1 hy h).trans suba
      · exact (Ib1 v y hv1 hy h).trans subb
    · intro x hx
      have : x ∈ L.α u w ∪ L.α u a ∪ L.α u b := by rw [hcov]; trivial
      rcases this with (h | h) | h
      · exact absurd h hx
      · obtain ⟨v, y, h1, h2, h3, h4⟩ := Ia2 x (by rw [ca]; exact h)
        exact ⟨v, y, h1, h2, side_sub hT.1.isAcyclic ha hwa.symm h3, h4⟩
      · obtain ⟨v, y, h1, h2, h3, h4⟩ := Ib2 x (by rw [cb]; exact h)
        exact ⟨v, y, h1, h2, side_sub hT.1.isAcyclic hb hwb.symm h3, h4⟩
    · intro v₁ y₁ v₂ y₂ h11 h12 h13 h21 h22 h23 hne
      have dab' : Disjoint (L.α u a) (L.α u b) := Set.disjoint_iff_inter_eq_empty.mpr dab
      rcases hsplit v₁ h11 h13 with g1 | g1 <;> rcases hsplit v₂ h21 h23 with g2 | g2
      · exact Ia3 v₁ y₁ v₂ y₂ h11 h12 g1 h21 h22 g2 hne
      · have s1 := Ia1 v₁ y₁ h11 h12 g1
        have s2 := Ib1 v₂ y₂ h21 h22 g2
        rw [ca] at s1; rw [cb] at s2
        exact Disjoint.mono s1 s2 dab'
      · have s1 := Ib1 v₁ y₁ h11 h12 g1
        have s2 := Ia1 v₂ y₂ h21 h22 g2
        rw [cb] at s1; rw [ca] at s2
        exact Disjoint.mono s1 s2 dab'.symm
      · exact Ib3 v₁ y₁ v₂ y₂ h11 h12 g1 h21 h22 g2 hne

end Gb8P33

namespace Gb8T

lemma side_disj {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsAcyclic) {u w x : Fin n}
    (h : T.Adj u w) (hx1 : x ∈ side T u w) (hx2 : x ∈ side T w u) : False := by
  obtain ⟨p, hp⟩ := mem_side.mp hx1
  obtain ⟨p', hp'⟩ := mem_side.mp hx2
  have := bridge hT h (p.append p'.reverse)
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at this
  rcases this with h1 | h1
  · exact hp h1
  · exact hp' (by rw [Sym2.eq_swap]; exact h1)

lemma side_cover {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) {u w : Fin n}
    (h : T.Adj u w) (x : Fin n) : x ∈ side T u w ∨ x ∈ side T w u := by
  obtain ⟨p⟩ := hT.connected.preconnected w x
  by_cases hp : s(w, u) ∈ p.bypass.edges
  · left
    have hpath := p.bypass_isPath
    generalize p.bypass = q at hp hpath
    cases q with
    | nil => simp at hp
    | @cons _ c _ hc q =>
      rw [Walk.cons_isPath_iff] at hpath
      rw [Walk.edges_cons, List.mem_cons] at hp
      rcases hp with hp | hp
      · have hcu : c = u := by
          rw [Sym2.eq_iff] at hp
          rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2.symm
          · exact absurd h2 h.ne
        rw [← hcu]
        exact mem_side.mpr ⟨q, fun he => hpath.2 (q.snd_mem_support_of_mem_edges he)⟩
      · exact absurd (q.fst_mem_support_of_mem_edges hp) hpath.2
  · right
    exact mem_side.mpr ⟨p.bypass, hp⟩

lemma leaf_side {n : ℕ} {T : SimpleGraph (Fin n)} {u w x : Fin n}
    (hu1 : (T.neighborSet u).ncard = 1) (huw : T.Adj u w) (hx : x ∈ side T u w) : x = u := by
  by_contra hxu
  obtain ⟨a, ha, haw, _⟩ := side_split hx hxu
  exact haw (leaf_nbr hu1 huw ha)

lemma side_swap {n : ℕ} {T : SimpleGraph (Fin n)} {u w x : Fin n} :
    (T.deleteEdges {s(u, w)}).Reachable w x ↔ x ∈ side T w u := by
  unfold side; rw [Sym2.eq_swap]; rfl

end Gb8T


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
theorem Gb8P32_exact_of {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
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

namespace Gb8C2
open Gb8T

lemma three_cover {n : ℕ} {T : SimpleGraph (Fin n)} {u w₁ w₂ w₃ y : Fin n}
    (h3 : (T.neighborSet u).ncard = 3) (h1 : T.Adj u w₁) (h2 : T.Adj u w₂) (h3' : T.Adj u w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (hy : T.Adj u y) :
    y = w₁ ∨ y = w₂ ∨ y = w₃ := by
  by_contra hc
  push_neg at hc
  have hsub : ({y, w₁, w₂, w₃} : Set (Fin n)) ⊆ T.neighborSet u := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hy
    · exact h1
    · exact h2
    · exact h3'
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h23] at this
  · omega
  · simp [h12, h13]
  · simp [hc.1, hc.2.1, hc.2.2]

lemma not_leaf_of_two {n : ℕ} {T : SimpleGraph (Fin n)} {u w₁ w₂ : Fin n}
    (h1 : T.Adj u w₁) (h2 : T.Adj u w₂) (h12 : w₁ ≠ w₂) : (T.neighborSet u).ncard ≠ 1 := by
  intro h
  exact h12 (leaf_nbr h h1 h2).symm

lemma k2_nbr (v : Fin 2) : ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard = 1 := by
  rw [SimpleGraph.neighborSet_top]
  fin_cases v
  · have : ({0}ᶜ : Set (Fin 2)) = {1} := by ext x; fin_cases x <;> simp
    simp only [Fin.zero_eta, Fin.isValue]
    rw [this, Set.ncard_singleton]
  · have : ({1}ᶜ : Set (Fin 2)) = {0} := by ext x; fin_cases x <;> simp
    simp only [Fin.mk_one, Fin.isValue]
    rw [this, Set.ncard_singleton]

lemma k2_ternary : IsTernaryTree (⊤ : SimpleGraph (Fin 2)) := by
  classical
  refine ⟨?_, fun v => Or.inl (k2_nbr v)⟩
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨SimpleGraph.connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

/-! ### attaching two leaves -/

def ιc {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.castSucc
def xc (n : ℕ) : Fin (n+2) := (Fin.last n).castSucc
def yc (n : ℕ) : Fin (n+2) := Fin.last (n+1)

lemma ιc_val {n : ℕ} (i : Fin n) : (ιc i).val = i.val := rfl
lemma xc_val (n : ℕ) : (xc n).val = n := rfl
lemma yc_val (n : ℕ) : (yc n).val = n + 1 := rfl

lemma ιc_inj {n : ℕ} : Function.Injective (@ιc n) := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; rwa [ιc_val, ιc_val] at this

lemma ιc_ne_x {n : ℕ} (i : Fin n) : ιc i ≠ xc n := by
  intro h; have := congrArg Fin.val h; rw [ιc_val, xc_val] at this; omega

lemma ιc_ne_y {n : ℕ} (i : Fin n) : ιc i ≠ yc n := by
  intro h; have := congrArg Fin.val h; rw [ιc_val, yc_val] at this; omega

lemma x_ne_y (n : ℕ) : xc n ≠ yc n := by
  intro h; have := congrArg Fin.val h; rw [xc_val, yc_val] at this; omega

lemma fin_cases3 {n : ℕ} (a : Fin (n+2)) : (∃ i, ιc i = a) ∨ a = xc n ∨ a = yc n := by
  by_cases h : a.val < n
  · left; exact ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · right
    by_cases h' : a.val = n
    · left; exact Fin.ext (by rw [xc_val]; exact h')
    · right; exact Fin.ext (by rw [yc_val]; omega)

def attach {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ : Fin n) : SimpleGraph (Fin (n+2)) where
  Adj a b := (∃ i j, T.Adj i j ∧ ιc i = a ∧ ιc j = b) ∨ (a = ιc ℓ ∧ (b = xc n ∨ b = yc n)) ∨
    (b = ιc ℓ ∧ (a = xc n ∨ a = yc n))
  symm := ⟨fun a b h => by
    rcases h with ⟨i, j, h, rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨j, i, h.symm, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨i, j, h, hi, hj⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · rw [← hj] at hi; rw [ιc_inj hi] at h; exact h.ne rfl
    · rw [h1] at h2; exact ιc_ne_x ℓ h2
    · rw [h1] at h2; exact ιc_ne_y ℓ h2
    · rw [h1] at h2; exact ιc_ne_x ℓ h2
    · rw [h1] at h2; exact ιc_ne_y ℓ h2⟩

lemma attach_ιι {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ : Fin n) (i j : Fin n) :
    (attach T ℓ).Adj (ιc i) (ιc j) ↔ T.Adj i j := by
  constructor
  · rintro (⟨i', j', h, hi, hj⟩ | ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩)
    · rw [← ιc_inj hi, ← ιc_inj hj]; exact h
    · exact absurd h2 (ιc_ne_x j)
    · exact absurd h2 (ιc_ne_y j)
    · exact absurd h2 (ιc_ne_x i)
    · exact absurd h2 (ιc_ne_y i)
  · intro h; exact Or.inl ⟨i, j, h, rfl, rfl⟩

lemma nbr_x {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ : Fin n) :
    (attach T ℓ).neighborSet (xc n) = {ιc ℓ} := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, j, h, hi, hj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd hi (ιc_ne_x i)
    · exact absurd h1.symm (ιc_ne_x ℓ)
    · exact h1
  · intro h; exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)

lemma nbr_y {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ : Fin n) :
    (attach T ℓ).neighborSet (yc n) = {ιc ℓ} := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  constructor
  · rintro (⟨i, j, h, hi, hj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd hi (ιc_ne_y i)
    · exact absurd h1.symm (ιc_ne_y ℓ)
    · exact h1
  · intro h; exact Or.inr (Or.inr ⟨h, Or.inr rfl⟩)

lemma nbr_ι {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ i : Fin n) (hi : i ≠ ℓ) :
    (attach T ℓ).neighborSet (ιc i) = ιc '' (T.neighborSet i) := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  constructor
  · rintro (⟨i', j, h, hi', hj⟩ | ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
    · exact ⟨j, by rw [← ιc_inj hi']; exact h, hj⟩
    · exact absurd (ιc_inj h1) hi
    · exact absurd h2 (ιc_ne_x i)
    · exact absurd h2 (ιc_ne_y i)
  · rintro ⟨j, hj, rfl⟩; exact Or.inl ⟨i, j, hj, rfl, rfl⟩

lemma nbr_ℓ {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ : Fin n) :
    (attach T ℓ).neighborSet (ιc ℓ) = insert (xc n) (insert (yc n) (ιc '' (T.neighborSet ℓ))) := by
  ext b
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_insert_iff]
  constructor
  · rintro (⟨i', j, h, hi', hj⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact Or.inr (Or.inr ⟨j, by rw [← ιc_inj hi']; exact h, hj⟩)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact absurd h2 (ιc_ne_x ℓ)
    · exact absurd h2 (ιc_ne_y ℓ)
  · rintro (h | h | ⟨j, hj, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr h⟩)
    · exact Or.inl ⟨ℓ, j, hj, rfl, rfl⟩

lemma ncard_ι {n : ℕ} (T : SimpleGraph (Fin n)) (ℓ i : Fin n) :
    ((attach T ℓ).neighborSet (ιc i)).ncard =
      (T.neighborSet i).ncard + if i = ℓ then 2 else 0 := by
  by_cases hi : i = ℓ
  · rw [if_pos hi, hi, nbr_ℓ, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_image_of_injective _ ιc_inj]
    · rintro ⟨j, _, hj⟩; exact ιc_ne_y j hj
    · rintro (h | ⟨j, _, hj⟩)
      · exact x_ne_y n h
      · exact ιc_ne_x j hj
  · rw [if_neg hi, nbr_ι T ℓ i hi, Set.ncard_image_of_injective _ ιc_inj]; rfl

lemma attach_ternary {n : ℕ} (T : SimpleGraph (Fin n)) (hT : IsTernaryTree T) (ℓ : Fin n)
    (hℓ : (T.neighborSet ℓ).ncard = 1) : IsTernaryTree (attach T ℓ) := by
  classical
  have hdeg : ∀ a, ((attach T ℓ).neighborSet a).ncard = 1 ∨
      ((attach T ℓ).neighborSet a).ncard = 3 := by
    intro a
    rcases fin_cases3 a with ⟨i, rfl⟩ | rfl | rfl
    · rw [ncard_ι]
      by_cases hi : i = ℓ
      · rw [if_pos hi, hi, hℓ]; right; rfl
      · rw [if_neg hi, Nat.add_zero]; exact hT.2 i
    · rw [nbr_x, Set.ncard_singleton]; left; rfl
    · rw [nbr_y, Set.ncard_singleton]; left; rfl
  refine ⟨?_, hdeg⟩
  let hom : T →g attach T ℓ := ⟨ιc, fun h => Or.inl ⟨_, _, h, rfl, rfl⟩⟩
  have hconn : (attach T ℓ).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨ιc ℓ, fun a => ?_⟩
    rcases fin_cases3 a with ⟨i, rfl⟩ | rfl | rfl
    · exact (hT.1.connected.preconnected ℓ i).map hom
    · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    · exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
  have hcard : Nat.card (attach T ℓ).edgeSet + 1 = Nat.card (Fin (n+2)) := by
    have deg_eq : ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (x : W),
        G.degree x = (G.neighborSet x).ncard := by
      intro W _ G _ x
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    have h1 : ∑ a : Fin (n+2), (attach T ℓ).degree a =
        ∑ i : Fin n, (attach T ℓ).degree (ιc i) + (attach T ℓ).degree (xc n) +
          (attach T ℓ).degree (yc n) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    have h2 : ∑ i : Fin n, (attach T ℓ).degree (ιc i) = ∑ i : Fin n, T.degree i + 2 := by
      rw [show ∑ i : Fin n, (attach T ℓ).degree (ιc i) =
          ∑ i : Fin n, (T.degree i + if i = ℓ then 2 else 0) from
        Finset.sum_congr rfl (fun i _ => by rw [deg_eq, deg_eq, ncard_ι])]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ℓ (fun _ => 2), if_pos (Finset.mem_univ _)]
    have h3 := (attach T ℓ).sum_degrees_eq_twice_card_edges
    have h4 := T.sum_degrees_eq_twice_card_edges
    have h5 := hT.1.card_edgeFinset
    have h6 : (attach T ℓ).degree (xc n) = 1 := by rw [deg_eq, nbr_x, Set.ncard_singleton]
    have h7 : (attach T ℓ).degree (yc n) = 1 := by rw [deg_eq, nbr_y, Set.ncard_singleton]
    rw [Fintype.card_fin] at h5
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

end Gb8C2

namespace Gb8P34
open Gb8T Gb8C2

lemma transfer {E : Type} {κ : Set E → ℤ} {𝒜 : Set (Set E)} {W : Type} [Fintype W] {N : ℕ}
    (e : Fin N ≃ W) (T : SimpleGraph W) (htree : T.IsTree)
    (hdeg : ∀ w, (T.neighborSet w).ncard = 1 ∨ (T.neighborSet w).ncard = 3)
    (α : W → W → Set E)
    (heff : ∀ u w, T.Adj u w → κ (α u w) ≤ 0)
    (hcompl : ∀ u w, T.Adj u w → α u w = (α w u)ᶜ)
    (hleaf : ∀ u w, T.Adj u w → (T.neighborSet u).ncard = 1 →
      α u w = Set.univ ∨ ∃ X ∈ 𝒜, α u w ∪ X = Set.univ)
    (hnode : ∀ u w₁ w₂ w₃, T.Adj u w₁ → T.Adj u w₂ → T.Adj u w₃ → w₁ ≠ w₂ → w₁ ≠ w₃ →
      w₂ ≠ w₃ → α u w₁ ∪ α u w₂ ∪ α u w₃ = Set.univ) :
    Nonempty (TreeLabelling κ 𝒜 N) := by
  have hN : ∀ i, ((T.comap e).neighborSet i).ncard = (T.neighborSet (e i)).ncard := by
    intro i
    have : (T.comap e).neighborSet i = e ⁻¹' (T.neighborSet (e i)) := by
      ext j; simp [SimpleGraph.comap_adj]
    rw [this, Set.ncard_preimage_of_injective_subset_range e.injective
      (by intro x _; exact ⟨e.symm x, by simp⟩)]
  exact ⟨⟨T.comap e, ⟨(SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap e T)).mpr htree,
    fun i => by rw [hN]; exact hdeg _⟩,
    fun i j => α (e i) (e j), fun i j h => heff _ _ h, fun i j h => hcompl _ _ h,
    fun i j h h1 => hleaf _ _ h (by rw [← hN]; exact h1),
    fun i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23 => hnode _ _ _ _ h1 h2 h3 (e.injective.ne h12)
      (e.injective.ne h13) (e.injective.ne h23)⟩⟩

open Classical in
noncomputable def sh {E : Type} {n : ℕ} (T : SimpleGraph (Fin n)) (α : Fin n → Fin n → Set E)
    (v : Fin n) (P : Set E) (u x : Fin n) : Set E :=
  if v ∈ side T x u then α u x ∪ P else α u x ∩ Pᶜ

lemma sh_sub {E : Type} {n : ℕ} (T : SimpleGraph (Fin n)) (α : Fin n → Fin n → Set E)
    (v : Fin n) (P : Set E) (u x : Fin n) : α u x ∩ Pᶜ ⊆ sh T α v P u x := by
  unfold sh; split_ifs
  · exact fun f hf => Or.inl hf.1
  · exact subset_rfl

lemma sh_sup {E : Type} {n : ℕ} (T : SimpleGraph (Fin n)) (α : Fin n → Fin n → Set E)
    (v : Fin n) (P : Set E) (u x : Fin n) (h : v ∈ side T x u) : P ⊆ sh T α v P u x := by
  unfold sh; rw [if_pos h]; exact Set.subset_union_right

lemma shift {E : Type} [Finite E] {κ : Set E → ℤ} (hκ : IsConnectivityFunction κ)
    {𝒜 : Set (Set E)} {P : Set E} {n : ℕ}
    (L : TreeLabelling κ (insert P 𝒜) n) (hL : L.IsExact) {v w : Fin n} (hvw : L.T.Adj v w)
    (hv : (L.T.neighborSet v).ncard = 1) (hZP : (L.α v w)ᶜ ⊆ P)
    (H : ∀ W, (L.α v w)ᶜ ⊆ W → W ⊆ P → κ P ≤ κ W) :
    (∀ u x, L.T.Adj u x → sh L.T L.α v P u x = (sh L.T L.α v P x u)ᶜ) ∧
    (∀ u x, L.T.Adj u x → κ (sh L.T L.α v P u x) ≤ 0) ∧
    (∀ u x, u ≠ v → L.T.Adj u x → (L.T.neighborSet u).ncard = 1 →
      sh L.T L.α v P u x = Set.univ ∨ ∃ A ∈ 𝒜, sh L.T L.α v P u x ∪ A = Set.univ) ∧
    (∀ u x₁ x₂ x₃, u ≠ v → L.T.Adj u x₁ → L.T.Adj u x₂ → L.T.Adj u x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ →
      x₂ ≠ x₃ → sh L.T L.α v P u x₁ ∪ sh L.T L.α v P u x₂ ∪ sh L.T L.α v P u x₃ = Set.univ) ∧
    sh L.T L.α v P w v = P := by
  have hT := L.ternary.1
  have hac := hT.isAcyclic
  have hM := fun u w (huw : L.T.Adj u w) => Gb8P33.main L hL _ u w rfl huw
  have core : ∀ a b, L.T.Adj a b → v ∈ side L.T a b → κ (L.α a b ∩ Pᶜ) ≤ 0 := by
    intro a b hab hvs
    have hZ := (hM a b hab).1 v w hv hvw hvs
    have h1 := hκ.2 (L.α a b) Pᶜ
    have h2 : κ (L.α a b ∪ Pᶜ) = κ ((L.α a b)ᶜ ∩ P) := by
      rw [hκ.1 (L.α a b ∪ Pᶜ), Set.compl_union, compl_compl]
    have h3 : κ P ≤ κ ((L.α a b)ᶜ ∩ P) :=
      H _ (Set.subset_inter hZ hZP) Set.inter_subset_right
    have h4 := hκ.1 P
    have h5 := L.efficient a b hab
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u x hux
    unfold sh
    by_cases h : v ∈ side L.T x u
    · have h' : v ∉ side L.T u x := fun h' => side_disj hac hux h' h
      rw [if_pos h, if_neg h', Set.compl_inter, compl_compl, ← L.compl u x hux]
    · have h' : v ∈ side L.T u x := by
        rcases side_cover hT hux v with h'' | h''
        · exact h''
        · exact absurd h'' h
      rw [if_neg h, if_pos h', Set.compl_union, ← L.compl u x hux]
  · intro u x hux
    unfold sh
    by_cases h : v ∈ side L.T x u
    · rw [if_pos h, hκ.1, Set.compl_union, ← L.compl x u hux.symm]
      exact core x u hux.symm h
    · have h' : v ∈ side L.T u x := by
        rcases side_cover hT hux v with h'' | h''
        · exact h''
        · exact absurd h'' h
      rw [if_neg h]
      exact core u x hux h'
  · intro u x huv hux hu
    have h : v ∈ side L.T x u := by
      rcases side_cover hT hux v with h'' | h''
      · exact absurd (leaf_side hu hux h'') (Ne.symm huv)
      · exact h''
    unfold sh
    rw [if_pos h]
    rcases L.leaf u x hux hu with h1 | ⟨A, hA, h1⟩
    · left; rw [h1, Set.univ_union]
    · rcases hA with rfl | hA
      · left; exact h1
      · right
        refine ⟨A, hA, ?_⟩
        rw [Set.eq_univ_iff_forall] at h1 ⊢
        intro f
        rcases h1 f with h2 | h2
        · exact Or.inl (Or.inl h2)
        · exact Or.inr h2
  · intro u x₁ x₂ x₃ huv h1 h2 h3 h12 h13 h23
    have hu3 : (L.T.neighborSet u).ncard = 3 := by
      rcases L.ternary.2 u with h | h
      · exact absurd h (not_leaf_of_two h1 h2 h12)
      · exact h
    have hvside : v ∈ side L.T x₁ u ∨ v ∈ side L.T x₂ u ∨ v ∈ side L.T x₃ u := by
      rcases side_cover hT h1 v with h | h
      · obtain ⟨a, ha, haw, hva⟩ := side_split h (Ne.symm huv)
        rcases three_cover hu3 h1 h2 h3 h12 h13 h23 ha with rfl | rfl | rfl
        · exact absurd rfl haw
        · exact Or.inr (Or.inl hva)
        · exact Or.inr (Or.inr hva)
      · exact Or.inl h
    rw [Set.eq_univ_iff_forall]
    intro f
    by_cases hf : f ∈ P
    · rcases hvside with h | h | h
      · exact Or.inl (Or.inl (sh_sup _ _ _ _ _ _ h hf))
      · exact Or.inl (Or.inr (sh_sup _ _ _ _ _ _ h hf))
      · exact Or.inr (sh_sup _ _ _ _ _ _ h hf)
    · have hn := L.node u x₁ x₂ x₃ h1 h2 h3 h12 h13 h23
      have : f ∈ L.α u x₁ ∪ L.α u x₂ ∪ L.α u x₃ := by rw [hn]; trivial
      rcases this with (h | h) | h
      · exact Or.inl (Or.inl (sh_sub _ _ _ _ _ _ ⟨h, hf⟩))
      · exact Or.inl (Or.inr (sh_sub _ _ _ _ _ _ ⟨h, hf⟩))
      · exact Or.inr (sh_sub _ _ _ _ _ _ ⟨h, hf⟩)
  · unfold sh
    rw [if_pos (self_mem_side _ _ _), L.compl w v hvw.symm]
    exact Set.union_eq_right.mpr hZP

end Gb8P34

namespace Gb8P34
open Gb8T Gb8C2

section glue
variable {n₁ n₂ : ℕ}

def gl (T₁ : SimpleGraph (Fin (n₁+1))) (T₂ : SimpleGraph (Fin (n₂+1)))
    (v₁ w₁ : Fin (n₁+1)) (v₂ w₂ : Fin (n₂+1)) : SimpleGraph (Fin n₁ ⊕ Fin n₂) where
  Adj a b := match a, b with
    | .inl i, .inl i' => T₁.Adj (v₁.succAbove i) (v₁.succAbove i')
    | .inr j, .inr j' => T₂.Adj (v₂.succAbove j) (v₂.succAbove j')
    | .inl i, .inr j => v₁.succAbove i = w₁ ∧ v₂.succAbove j = w₂
    | .inr j, .inl i => v₁.succAbove i = w₁ ∧ v₂.succAbove j = w₂
  symm := ⟨fun a b h => by
    rcases a with i | j <;> rcases b with i' | j'
    · exact SimpleGraph.Adj.symm (show T₁.Adj _ _ from h)
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (show T₂.Adj _ _ from h)⟩
  loopless := ⟨fun a h => by
    rcases a with i | j
    · exact (show T₁.Adj _ _ from h).ne rfl
    · exact (show T₂.Adj _ _ from h).ne rfl⟩

def hat₁ (v₁ : Fin (n₁+1)) : Fin n₁ ⊕ Fin n₂ → Fin (n₁+1) :=
  Sum.elim (fun i => v₁.succAbove i) (fun _ => v₁)
def hat₂ (v₂ : Fin (n₂+1)) : Fin n₁ ⊕ Fin n₂ → Fin (n₂+1) :=
  Sum.elim (fun _ => v₂) (fun j => v₂.succAbove j)

variable (T₁ : SimpleGraph (Fin (n₁+1))) (T₂ : SimpleGraph (Fin (n₂+1)))
    (v₁ w₁ : Fin (n₁+1)) (v₂ w₂ : Fin (n₂+1))

lemma K1a (h1 : T₁.Adj v₁ w₁) (i : Fin n₁) (b : Fin n₁ ⊕ Fin n₂)
    (h : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inl i) b) : T₁.Adj (v₁.succAbove i) (hat₁ v₁ b) := by
  rcases b with i' | j
  · exact h
  · have h' : v₁.succAbove i = w₁ ∧ v₂.succAbove j = w₂ := h
    show T₁.Adj _ v₁
    rw [h'.1]; exact h1.symm

lemma K1b (h2 : T₂.Adj v₂ w₂) (j : Fin n₂) (b : Fin n₁ ⊕ Fin n₂)
    (h : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inr j) b) : T₂.Adj (v₂.succAbove j) (hat₂ v₂ b) := by
  rcases b with i | j'
  · have h' : v₁.succAbove i = w₁ ∧ v₂.succAbove j = w₂ := h
    show T₂.Adj _ v₂
    rw [h'.2]; exact h2.symm
  · exact h

lemma K2a (i : Fin n₁) (b b' : Fin n₁ ⊕ Fin n₂)
    (h : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inl i) b) (h' : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inl i) b')
    (he : hat₁ (n₂ := n₂) v₁ b = hat₁ v₁ b') : b = b' := by
  rcases b with i₁ | j₁ <;> rcases b' with i₂ | j₂
  · exact congrArg _ (Fin.succAbove_right_injective he)
  · exact absurd he (Fin.succAbove_ne v₁ i₁)
  · exact absurd he.symm (Fin.succAbove_ne v₁ i₂)
  · have a : v₁.succAbove i = w₁ ∧ v₂.succAbove j₁ = w₂ := h
    have b : v₁.succAbove i = w₁ ∧ v₂.succAbove j₂ = w₂ := h'
    exact congrArg _ (Fin.succAbove_right_injective (a.2.trans b.2.symm))

lemma K2b (j : Fin n₂) (b b' : Fin n₁ ⊕ Fin n₂)
    (h : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inr j) b) (h' : (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inr j) b')
    (he : hat₂ (n₁ := n₁) v₂ b = hat₂ v₂ b') : b = b' := by
  rcases b with i₁ | j₁ <;> rcases b' with i₂ | j₂
  · have a : v₁.succAbove i₁ = w₁ ∧ v₂.succAbove j = w₂ := h
    have b : v₁.succAbove i₂ = w₁ ∧ v₂.succAbove j = w₂ := h'
    exact congrArg _ (Fin.succAbove_right_injective (a.1.trans b.1.symm))
  · exact absurd he (Fin.succAbove_ne v₂ j₂).symm
  · exact absurd he (Fin.succAbove_ne v₂ j₁)
  · exact congrArg _ (Fin.succAbove_right_injective he)

lemma K3a (h1 : T₁.Adj v₁ w₁) (hv1 : (T₁.neighborSet v₁).ncard = 1) (h2 : T₂.Adj v₂ w₂)
    (i : Fin n₁) (x : Fin (n₁+1)) (hx : T₁.Adj (v₁.succAbove i) x) :
    ∃ b, (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inl i) b ∧ hat₁ v₁ b = x := by
  by_cases hxv : x = v₁
  · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq h2.ne.symm
    refine ⟨.inr j₀, ?_, hxv.symm⟩
    have : v₁.succAbove i = w₁ := by
      rw [hxv] at hx; exact leaf_nbr hv1 h1 hx.symm
    exact ⟨this, hj₀⟩
  · obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hxv
    refine ⟨.inl i', ?_, hi'⟩
    show T₁.Adj _ _
    rw [hi']; exact hx

lemma K3b (h1 : T₁.Adj v₁ w₁) (h2 : T₂.Adj v₂ w₂) (hv2 : (T₂.neighborSet v₂).ncard = 1)
    (j : Fin n₂) (x : Fin (n₂+1)) (hx : T₂.Adj (v₂.succAbove j) x) :
    ∃ b, (gl T₁ T₂ v₁ w₁ v₂ w₂).Adj (.inr j) b ∧ hat₂ v₂ b = x := by
  by_cases hxv : x = v₂
  · obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq h1.ne.symm
    refine ⟨.inl i₀, ?_, hxv.symm⟩
    have : v₂.succAbove j = w₂ := by
      rw [hxv] at hx; exact leaf_nbr hv2 h2 hx.symm
    exact ⟨hi₀, this⟩
  · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hxv
    refine ⟨.inr j', ?_, hj'⟩
    show T₂.Adj _ _
    rw [hj']; exact hx

lemma K4a (h1 : T₁.Adj v₁ w₁) (hv1 : (T₁.neighborSet v₁).ncard = 1) (h2 : T₂.Adj v₂ w₂)
    (i : Fin n₁) : ((gl T₁ T₂ v₁ w₁ v₂ w₂).neighborSet (.inl i)).ncard =
      (T₁.neighborSet (v₁.succAbove i)).ncard := by
  have himg : (hat₁ v₁) '' ((gl T₁ T₂ v₁ w₁ v₂ w₂).neighborSet (.inl i)) =
      T₁.neighborSet (v₁.succAbove i) := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩; exact K1a T₁ T₂ v₁ w₁ v₂ w₂ h1 i b hb
    · intro hx; obtain ⟨b, hb, hbx⟩ := K3a T₁ T₂ v₁ w₁ v₂ w₂ h1 hv1 h2 i x hx; exact ⟨b, hb, hbx⟩
  rw [← himg, Set.ncard_image_of_injOn]
  intro b hb b' hb' h
  exact K2a T₁ T₂ v₁ w₁ v₂ w₂ i b b' hb hb' h

lemma K4b (h1 : T₁.Adj v₁ w₁) (h2 : T₂.Adj v₂ w₂) (hv2 : (T₂.neighborSet v₂).ncard = 1)
    (j : Fin n₂) : ((gl T₁ T₂ v₁ w₁ v₂ w₂).neighborSet (.inr j)).ncard =
      (T₂.neighborSet (v₂.succAbove j)).ncard := by
  have himg : (hat₂ v₂) '' ((gl T₁ T₂ v₁ w₁ v₂ w₂).neighborSet (.inr j)) =
      T₂.neighborSet (v₂.succAbove j) := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩; exact K1b T₁ T₂ v₁ w₁ v₂ w₂ h2 j b hb
    · intro hx; obtain ⟨b, hb, hbx⟩ := K3b T₁ T₂ v₁ w₁ v₂ w₂ h1 h2 hv2 j x hx; exact ⟨b, hb, hbx⟩
  rw [← himg, Set.ncard_image_of_injOn]
  intro b hb b' hb' h
  exact K2b T₁ T₂ v₁ w₁ v₂ w₂ j b b' hb hb' h

lemma deg_eq_ncard' {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) :
    G.degree x = (G.neighborSet x).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

lemma gl_tree (hT1 : T₁.IsTree) (hT2 : T₂.IsTree) (h1 : T₁.Adj v₁ w₁)
    (hv1 : (T₁.neighborSet v₁).ncard = 1) (h2 : T₂.Adj v₂ w₂)
    (hv2 : (T₂.neighborSet v₂).ncard = 1) : (gl T₁ T₂ v₁ w₁ v₂ w₂).IsTree := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq h1.ne.symm
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq h2.ne.symm
  let G := gl T₁ T₂ v₁ w₁ v₂ w₂
  -- retractions
  let r₁ : Fin (n₁+1) → Fin n₁ ⊕ Fin n₂ := fun x =>
    if h : ∃ i, v₁.succAbove i = x then .inl h.choose else .inl i₀
  let r₂ : Fin (n₂+1) → Fin n₁ ⊕ Fin n₂ := fun x =>
    if h : ∃ j, v₂.succAbove j = x then .inr h.choose else .inr j₀
  have r₁ι : ∀ i, r₁ (v₁.succAbove i) = .inl i := by
    intro i; simp only [r₁]
    rw [dif_pos ⟨i, rfl⟩]
    congr 1
    exact Fin.succAbove_right_injective (Classical.choose_spec (⟨i, rfl⟩ : ∃ i', v₁.succAbove i' = v₁.succAbove i))
  have r₂ι : ∀ j, r₂ (v₂.succAbove j) = .inr j := by
    intro j; simp only [r₂]
    rw [dif_pos ⟨j, rfl⟩]
    congr 1
    exact Fin.succAbove_right_injective (Classical.choose_spec (⟨j, rfl⟩ : ∃ j', v₂.succAbove j' = v₂.succAbove j))
  have r₁v : r₁ v₁ = .inl i₀ := by
    simp only [r₁]; rw [dif_neg]; rintro ⟨i, hi⟩; exact Fin.succAbove_ne v₁ i hi
  have r₂v : r₂ v₂ = .inr j₀ := by
    simp only [r₂]; rw [dif_neg]; rintro ⟨j, hj⟩; exact Fin.succAbove_ne v₂ j hj
  have K6a : ∀ x x', T₁.Adj x x' → r₁ x = r₁ x' ∨ G.Adj (r₁ x) (r₁ x') := by
    intro x x' hxx'
    by_cases hx : x = v₁
    · left; rw [hx] at hxx'; rw [hx, leaf_nbr hv1 h1 hxx', r₁v, ← hi₀, r₁ι]
    by_cases hx' : x' = v₁
    · left; rw [hx'] at hxx'; rw [hx', leaf_nbr hv1 h1 hxx'.symm, r₁v, ← hi₀, r₁ι]
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hx'
    right; rw [r₁ι, r₁ι]; exact hxx'
  have K6b : ∀ x x', T₂.Adj x x' → r₂ x = r₂ x' ∨ G.Adj (r₂ x) (r₂ x') := by
    intro x x' hxx'
    by_cases hx : x = v₂
    · left; rw [hx] at hxx'; rw [hx, leaf_nbr hv2 h2 hxx', r₂v, ← hj₀, r₂ι]
    by_cases hx' : x' = v₂
    · left; rw [hx'] at hxx'; rw [hx', leaf_nbr hv2 h2 hxx'.symm, r₂v, ← hj₀, r₂ι]
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hx'
    right; rw [r₂ι, r₂ι]; exact hxx'
  have hw1 : ∀ x z (p : T₁.Walk x z), G.Reachable (r₁ x) (r₁ z) := by
    intro x z p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih =>
      rcases K6a _ _ h with h' | h'
      · rw [h']; exact ih
      · exact h'.reachable.trans ih
  have hw2 : ∀ x z (p : T₂.Walk x z), G.Reachable (r₂ x) (r₂ z) := by
    intro x z p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih =>
      rcases K6b _ _ h with h' | h'
      · rw [h']; exact ih
      · exact h'.reachable.trans ih
  have hbr : G.Adj (.inl i₀) (.inr j₀) := ⟨hi₀, hj₀⟩
  have hconn : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨.inl i₀, fun a => ?_⟩
    rcases a with i | j
    · obtain ⟨p⟩ := hT1.connected.preconnected (v₁.succAbove i₀) (v₁.succAbove i)
      have := hw1 _ _ p; rwa [r₁ι, r₁ι] at this
    · obtain ⟨p⟩ := hT2.connected.preconnected (v₂.succAbove j₀) (v₂.succAbove j)
      have := hw2 _ _ p; rw [r₂ι, r₂ι] at this
      exact hbr.reachable.trans this
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (Fin n₁ ⊕ Fin n₂) := by
    have e1 : ∑ a : Fin n₁ ⊕ Fin n₂, G.degree a =
        ∑ i : Fin n₁, T₁.degree (v₁.succAbove i) + ∑ j : Fin n₂, T₂.degree (v₂.succAbove j) := by
      rw [Fintype.sum_sum_type]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        rw [deg_eq_ncard', deg_eq_ncard', K4a T₁ T₂ v₁ w₁ v₂ w₂ h1 hv1 h2]
      · apply Finset.sum_congr rfl; intro j _
        rw [deg_eq_ncard', deg_eq_ncard', K4b T₁ T₂ v₁ w₁ v₂ w₂ h1 h2 hv2]
    have e2 : ∑ x : Fin (n₁+1), T₁.degree x = T₁.degree v₁ + ∑ i : Fin n₁, T₁.degree (v₁.succAbove i) :=
      Fin.sum_univ_succAbove _ v₁
    have e3 : ∑ x : Fin (n₂+1), T₂.degree x = T₂.degree v₂ + ∑ j : Fin n₂, T₂.degree (v₂.succAbove j) :=
      Fin.sum_univ_succAbove _ v₂
    have e4 := G.sum_degrees_eq_twice_card_edges
    have e5 := T₁.sum_degrees_eq_twice_card_edges
    have e6 := T₂.sum_degrees_eq_twice_card_edges
    have e7 := hT1.card_edgeFinset
    have e8 := hT2.card_edgeFinset
    have e9 : T₁.degree v₁ = 1 := by rw [deg_eq_ncard']; exact hv1
    have e10 : T₂.degree v₂ = 1 := by rw [deg_eq_ncard']; exact hv2
    rw [Fintype.card_fin] at e7 e8
    have hn1 : 1 ≤ n₁ := by
      have := h1.ne
      by_contra hc
      have : n₁ = 0 := by omega
      subst this
      have := v₁.isLt; have := w₁.isLt
      exact h1.ne (Fin.ext (by omega))
    have hn2 : 1 ≤ n₂ := by
      by_contra hc
      have : n₂ = 0 := by omega
      subst this
      have := v₂.isLt; have := w₂.isLt
      exact h2.ne (Fin.ext (by omega))
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

end glue

end Gb8P34

namespace Gb8P34
open Gb8T Gb8C2

lemma glue {E : Type} [Finite E] {κ : Set E → ℤ} (hκ : IsConnectivityFunction κ)
    {𝒜 : Set (Set E)} {X : Set E} {n₁ n₂ : ℕ}
    (L₁ : TreeLabelling κ (insert X 𝒜) (n₁+1)) (hL₁ : L₁.IsExact) {v₁ w₁ : Fin (n₁+1)}
    (h1 : L₁.T.Adj v₁ w₁) (hv1 : (L₁.T.neighborSet v₁).ncard = 1) (hZ₁ : (L₁.α v₁ w₁)ᶜ ⊆ X)
    (H₁ : ∀ W, (L₁.α v₁ w₁)ᶜ ⊆ W → W ⊆ X → κ X ≤ κ W)
    (L₂ : TreeLabelling κ (insert Xᶜ 𝒜) (n₂+1)) (hL₂ : L₂.IsExact) {v₂ w₂ : Fin (n₂+1)}
    (h2 : L₂.T.Adj v₂ w₂) (hv2 : (L₂.T.neighborSet v₂).ncard = 1) (hZ₂ : (L₂.α v₂ w₂)ᶜ ⊆ Xᶜ)
    (H₂ : ∀ W, (L₂.α v₂ w₂)ᶜ ⊆ W → W ⊆ Xᶜ → κ Xᶜ ≤ κ W) :
    Nonempty (TreeLabelling κ 𝒜 (n₁ + n₂)) := by
  obtain ⟨S1a, S2a, S3a, S4a, S5a⟩ := shift hκ L₁ hL₁ h1 hv1 hZ₁ H₁
  obtain ⟨S1b, S2b, S3b, S4b, S5b⟩ := shift hκ L₂ hL₂ h2 hv2 hZ₂ H₂
  have htree := gl_tree L₁.T L₂.T v₁ w₁ v₂ w₂ L₁.ternary.1 L₂.ternary.1 h1 hv1 h2 hv2
  refine transfer finSumFinEquiv.symm (gl L₁.T L₂.T v₁ w₁ v₂ w₂) htree ?_
    (fun a b => Sum.elim (fun i => sh L₁.T L₁.α v₁ X (v₁.succAbove i) (hat₁ v₁ b))
      (fun j => sh L₂.T L₂.α v₂ Xᶜ (v₂.succAbove j) (hat₂ v₂ b)) a) ?_ ?_ ?_ ?_
  · rintro (i | j)
    · rw [K4a _ _ _ _ _ _ h1 hv1 h2]; exact L₁.ternary.2 _
    · rw [K4b _ _ _ _ _ _ h1 h2 hv2]; exact L₂.ternary.2 _
  · rintro (i | j) b hab
    · exact S2a _ _ (K1a _ _ _ _ _ _ h1 i b hab)
    · exact S2b _ _ (K1b _ _ _ _ _ _ h2 j b hab)
  · rintro (i | j) (i' | j') hab
    · exact S1a _ _ hab
    · have hh : v₁.succAbove i = w₁ ∧ v₂.succAbove j' = w₂ := hab
      show sh L₁.T L₁.α v₁ X (v₁.succAbove i) v₁ = (sh L₂.T L₂.α v₂ Xᶜ (v₂.succAbove j') v₂)ᶜ
      rw [hh.1, hh.2, S5a, S5b, compl_compl]
    · have hh : v₁.succAbove i' = w₁ ∧ v₂.succAbove j = w₂ := hab
      show sh L₂.T L₂.α v₂ Xᶜ (v₂.succAbove j) v₂ = (sh L₁.T L₁.α v₁ X (v₁.succAbove i') v₁)ᶜ
      rw [hh.1, hh.2, S5a, S5b]
    · exact S1b _ _ hab
  · rintro (i | j) b hab hleaf
    · rw [K4a _ _ _ _ _ _ h1 hv1 h2] at hleaf
      exact S3a _ _ (Fin.succAbove_ne v₁ i) (K1a _ _ _ _ _ _ h1 i b hab) hleaf
    · rw [K4b _ _ _ _ _ _ h1 h2 hv2] at hleaf
      exact S3b _ _ (Fin.succAbove_ne v₂ j) (K1b _ _ _ _ _ _ h2 j b hab) hleaf
  · rintro (i | j) b₁ b₂ b₃ hb1 hb2 hb3 h12 h13 h23
    · exact S4a _ _ _ _ (Fin.succAbove_ne v₁ i) (K1a _ _ _ _ _ _ h1 i _ hb1)
        (K1a _ _ _ _ _ _ h1 i _ hb2) (K1a _ _ _ _ _ _ h1 i _ hb3)
        (fun h => h12 (K2a _ _ _ _ _ _ i _ _ hb1 hb2 h))
        (fun h => h13 (K2a _ _ _ _ _ _ i _ _ hb1 hb3 h))
        (fun h => h23 (K2a _ _ _ _ _ _ i _ _ hb2 hb3 h))
    · exact S4b _ _ _ _ (Fin.succAbove_ne v₂ j) (K1b _ _ _ _ _ _ h2 j _ hb1)
        (K1b _ _ _ _ _ _ h2 j _ hb2) (K1b _ _ _ _ _ _ h2 j _ hb3)
        (fun h => h12 (K2b _ _ _ _ _ _ j _ _ hb1 hb2 h))
        (fun h => h13 (K2b _ _ _ _ _ _ j _ _ hb1 hb3 h))
        (fun h => h23 (K2b _ _ _ _ _ _ j _ _ hb2 hb3 h))

def starT : SimpleGraph (Fin 4) := attach (⊤ : SimpleGraph (Fin 2)) 0
def cc : Fin 4 := ιc (0 : Fin 2)

lemma star_edge (a b : Fin 4) (h : starT.Adj a b) : a = cc ∨ b = cc := by
  rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · have hij' : i ≠ j := hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij'
    · left; rfl
    · right; rfl
    · exact absurd rfl hij'
  · left; exact h1
  · right; exact h1

lemma star_c3 : (starT.neighborSet cc).ncard = 3 := by
  show ((attach (⊤ : SimpleGraph (Fin 2)) 0).neighborSet (ιc 0)).ncard = 3
  rw [ncard_ι, if_pos rfl, k2_nbr]

lemma star {E : Type} {κ : Set E → ℤ} {𝒜 : Set (Set E)} (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0)
    (hκ1 : ∀ X, κ X = κ Xᶜ)
    {X Y Z : Set E} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜) (hZ : Z ∈ 𝒜) (h : X ∪ Y ∪ Z = Set.univ) :
    Nonempty (TreeLabelling κ 𝒜 4) := by
  classical
  let f : Fin 4 → Set E := fun b => if b = xc 2 then Y else if b = yc 2 then Z else X
  have hf : ∀ b, f b ∈ 𝒜 := by
    intro b; simp only [f]; split_ifs
    · exact hY
    · exact hZ
    · exact hX
  have hter : IsTernaryTree starT := attach_ternary ⊤ k2_ternary 0 (k2_nbr 0)
  refine ⟨⟨starT, hter, fun a b => if a = cc then f b else (f a)ᶜ, ?_, ?_, ?_, ?_⟩⟩
  · intro a b _
    show κ (if a = cc then f b else (f a)ᶜ) ≤ 0
    split_ifs
    · exact h𝒜 _ (hf b)
    · rw [← hκ1]; exact h𝒜 _ (hf a)
  · intro a b hab
    show (if a = cc then f b else (f a)ᶜ) = (if b = cc then f a else (f b)ᶜ)ᶜ
    rcases star_edge a b hab with ha | hb
    · have hb : b ≠ cc := by intro hb; rw [ha, hb] at hab; exact hab.ne rfl
      rw [if_pos ha, if_neg hb, compl_compl]
    · have ha : a ≠ cc := by intro ha; rw [ha, hb] at hab; exact hab.ne rfl
      rw [if_neg ha, if_pos hb]
  · intro a b _ ha1
    show (if a = cc then f b else (f a)ᶜ) = Set.univ ∨
      ∃ A ∈ 𝒜, (if a = cc then f b else (f a)ᶜ) ∪ A = Set.univ
    have ha : a ≠ cc := by
      intro ha; rw [ha, star_c3] at ha1; omega
    rw [if_neg ha]
    exact Or.inr ⟨f a, hf a, Set.compl_union_self _⟩
  · intro u w₁ w₂ w₃ h1 h2 h3 h12 h13 h23
    have hu : u = cc := by
      by_contra hu
      have e1 := (star_edge u w₁ h1).resolve_left hu
      have e2 := (star_edge u w₂ h2).resolve_left hu
      exact h12 (e1.trans e2.symm)
    show (if u = cc then f w₁ else (f u)ᶜ) ∪ (if u = cc then f w₂ else (f u)ᶜ) ∪
      (if u = cc then f w₃ else (f u)ᶜ) = Set.univ
    rw [if_pos hu, if_pos hu, if_pos hu]
    rw [hu] at h1 h2 h3
    have hnx : starT.Adj cc (xc 2) := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hny : starT.Adj cc (yc 2) := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    have hn1 : starT.Adj cc (ιc 1) :=
      Or.inl ⟨0, 1, (by simp : (⊤ : SimpleGraph (Fin 2)).Adj 0 1), rfl, rfl⟩
    have c1 := three_cover star_c3 h1 h2 h3 h12 h13 h23 hn1
    have cx := three_cover star_c3 h1 h2 h3 h12 h13 h23 hnx
    have cy := three_cover star_c3 h1 h2 h3 h12 h13 h23 hny
    have fX : f (ιc 1) = X := by simp only [f]; rw [if_neg (ιc_ne_x (1 : Fin 2)), if_neg (ιc_ne_y (1 : Fin 2))]
    have fY : f (xc 2) = Y := by simp only [f]; exact if_pos trivial
    have fZ : f (yc 2) = Z := by simp only [f]; rw [if_neg (x_ne_y 2).symm]; exact if_pos trivial
    have key : ∀ b, (b = w₁ ∨ b = w₂ ∨ b = w₃) → f b ⊆ f w₁ ∪ f w₂ ∪ f w₃ := by
      rintro b (rfl | rfl | rfl)
      · exact fun e he => Or.inl (Or.inl he)
      · exact fun e he => Or.inl (Or.inr he)
      · exact fun e he => Or.inr he
    rw [Set.eq_univ_iff_forall]
    intro e
    have he : e ∈ X ∪ Y ∪ Z := by rw [h]; trivial
    rcases he with (he | he) | he
    · rw [← fX] at he; exact key _ c1 he
    · rw [← fY] at he; exact key _ cx he
    · rw [← fZ] at he; exact key _ cy he

theorem tl_of_no_bias {E : Type} [Finite E] {κ : Set E → ℤ} (hκ : IsConnectivityFunction κ) :
    ∀ N : ℕ, ∀ 𝒜 : Set (Set E), (∀ X ∈ 𝒜, κ X ≤ 0) → {W : Set E | κ W ≤ 0 ∧ W ∉ 𝒜}.ncard = N →
      (¬ ∃ ℬ : Set (Set E), IsBias κ ℬ ∧ 𝒜 ⊆ ℬ) → ∃ n, Nonempty (TreeLabelling κ 𝒜 n) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro 𝒜 h𝒜 hN hnb
  classical
  by_cases hc : ∃ X ∈ 𝒜, ∃ Y ∈ 𝒜, ∃ Z ∈ 𝒜, X ∪ Y ∪ Z = Set.univ
  · obtain ⟨X, hX, Y, hY, Z, hZ, h⟩ := hc
    exact ⟨4, star h𝒜 hκ.1 hX hY hZ h⟩
  by_cases hb : ∀ X : Set E, κ X ≤ 0 → X ∈ 𝒜 ∨ Xᶜ ∈ 𝒜
  · exfalso; apply hnb
    refine ⟨𝒜, ⟨h𝒜, hb, ?_⟩, subset_rfl⟩
    intro X hX Y hY Z hZ h; exact hc ⟨X, hX, Y, hY, Z, hZ, h⟩
  push_neg at hb
  have hU : {X : Set E | κ X ≤ 0 ∧ X ∉ 𝒜 ∧ Xᶜ ∉ 𝒜}.Nonempty := by
    obtain ⟨X, h1, h2, h3⟩ := hb; exact ⟨X, h1, h2, h3⟩
  obtain ⟨X, ⟨hX0, hXA, hXcA⟩, hXmin⟩ :=
    Set.exists_min_image {X : Set E | κ X ≤ 0 ∧ X ∉ 𝒜 ∧ Xᶜ ∉ 𝒜} κ (Set.toFinite _) hU
  have hsmall : ∀ Y : Set E, κ Y ≤ 0 → Y ∉ 𝒜 →
      {W : Set E | κ W ≤ 0 ∧ W ∉ insert Y 𝒜}.ncard < N := by
    intro Y hY hYA
    rw [← hN]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun W hW => ⟨hW.1, fun h => hW.2 (Set.mem_insert_of_mem _ h)⟩, fun hsub => ?_⟩
    have := hsub ⟨hY, hYA⟩
    exact this.2 (Set.mem_insert _ _)
  have hκc : κ Xᶜ ≤ 0 := by rw [← hκ.1]; exact hX0
  have hnb1 : ¬ ∃ ℬ : Set (Set E), IsBias κ ℬ ∧ insert X 𝒜 ⊆ ℬ :=
    fun ⟨ℬ, hB, hs⟩ => hnb ⟨ℬ, hB, (Set.subset_insert _ _).trans hs⟩
  have hnb2 : ¬ ∃ ℬ : Set (Set E), IsBias κ ℬ ∧ insert Xᶜ 𝒜 ⊆ ℬ :=
    fun ⟨ℬ, hB, hs⟩ => hnb ⟨ℬ, hB, (Set.subset_insert _ _).trans hs⟩
  have h𝒜1 : ∀ W ∈ insert X 𝒜, κ W ≤ 0 := by
    rintro W (rfl | hW)
    · exact hX0
    · exact h𝒜 W hW
  have h𝒜2 : ∀ W ∈ insert Xᶜ 𝒜, κ W ≤ 0 := by
    rintro W (rfl | hW)
    · exact hκc
    · exact h𝒜 W hW
  obtain ⟨n₁', ⟨L₁₀⟩⟩ := ih _ (hsmall X hX0 hXA) (insert X 𝒜) h𝒜1 rfl hnb1
  obtain ⟨n₂', ⟨L₂₀⟩⟩ := ih _ (hsmall Xᶜ hκc hXcA) (insert Xᶜ 𝒜) h𝒜2 rfl hnb2
  obtain ⟨L₁, -, hL₁⟩ := Gb8P32_exact_of κ hκ _ h𝒜1 n₁' L₁₀
  obtain ⟨L₂, -, hL₂⟩ := Gb8P32_exact_of κ hκ _ h𝒜2 n₂' L₂₀
  by_cases hg1 : ∀ v w, L₁.T.Adj v w → (L₁.T.neighborSet v).ncard = 1 →
      L₁.α v w = Set.univ ∨ ∃ A ∈ 𝒜, L₁.α v w ∪ A = Set.univ
  · exact ⟨n₁', ⟨⟨L₁.T, L₁.ternary, L₁.α, L₁.efficient, L₁.compl, hg1, L₁.node⟩⟩⟩
  by_cases hg2 : ∀ v w, L₂.T.Adj v w → (L₂.T.neighborSet v).ncard = 1 →
      L₂.α v w = Set.univ ∨ ∃ A ∈ 𝒜, L₂.α v w ∪ A = Set.univ
  · exact ⟨n₂', ⟨⟨L₂.T, L₂.ternary, L₂.α, L₂.efficient, L₂.compl, hg2, L₂.node⟩⟩⟩
  push_neg at hg1 hg2
  obtain ⟨v₁, w₁, h1, hv1, hne1, hA1⟩ := hg1
  obtain ⟨v₂, w₂, h2, hv2, hne2, hA2⟩ := hg2
  have hZ₁ : (L₁.α v₁ w₁)ᶜ ⊆ X := by
    rcases L₁.leaf v₁ w₁ h1 hv1 with h | ⟨A, hA, h⟩
    · exact absurd h hne1
    · rcases hA with hAX | hA
      · intro f hf
        have : f ∈ L₁.α v₁ w₁ ∪ A := by rw [h]; trivial
        rcases this with h' | h'
        · exact absurd h' hf
        · rw [← hAX]; exact h'
      · exact absurd h (hA1 A hA)
  have hZ₂ : (L₂.α v₂ w₂)ᶜ ⊆ Xᶜ := by
    rcases L₂.leaf v₂ w₂ h2 hv2 with h | ⟨A, hA, h⟩
    · exact absurd h hne2
    · rcases hA with hAX | hA
      · intro f hf
        have : f ∈ L₂.α v₂ w₂ ∪ A := by rw [h]; trivial
        rcases this with h' | h'
        · exact absurd h' hf
        · rw [← hAX]; exact h'
      · exact absurd h (hA2 A hA)
  have key : ∀ W, (L₁.α v₁ w₁)ᶜ ⊆ W → W ⊆ L₂.α v₂ w₂ → κ X ≤ κ W := by
    intro W hW1 hW2
    by_contra hlt
    push_neg at hlt
    have hW0 : κ W ≤ 0 := by linarith
    by_cases hWA : W ∈ 𝒜
    · apply hA1 W hWA
      rw [Set.eq_univ_iff_forall]; intro f
      by_cases hf : f ∈ L₁.α v₁ w₁
      · exact Or.inl hf
      · exact Or.inr (hW1 hf)
    by_cases hWcA : Wᶜ ∈ 𝒜
    · apply hA2 Wᶜ hWcA
      rw [Set.eq_univ_iff_forall]; intro f
      by_cases hf : f ∈ W
      · exact Or.inl (hW2 hf)
      · exact Or.inr hf
    exact absurd (hXmin W ⟨hW0, hWA, hWcA⟩) (not_le.mpr hlt)
  have H₁ : ∀ W, (L₁.α v₁ w₁)ᶜ ⊆ W → W ⊆ X → κ X ≤ κ W := by
    intro W h1' h2'
    apply key W h1'
    intro f hf
    by_contra hf'
    exact (hZ₂ hf') (h2' hf)
  have H₂ : ∀ W, (L₂.α v₂ w₂)ᶜ ⊆ W → W ⊆ Xᶜ → κ Xᶜ ≤ κ W := by
    intro W h1' h2'
    rw [← hκ.1 X, hκ.1 W]
    apply key Wᶜ
    · intro f hf hfW; exact (h2' hfW) (hZ₁ hf)
    · intro f hf; by_contra hf'; exact hf (h1' hf')
  obtain ⟨n₁, rfl⟩ : ∃ m, n₁' = m + 1 := ⟨n₁' - 1, by have := v₁.isLt; omega⟩
  obtain ⟨n₂, rfl⟩ : ∃ m, n₂' = m + 1 := ⟨n₂' - 1, by have := v₂.isLt; omega⟩
  exact ⟨n₁ + n₂, glue hκ L₁ hL₁ h1 hv1 hZ₁ H₁ L₂ hL₂ h2 hv2 hZ₂ H₂⟩

lemma no_tl_of_bias {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 ℬ : Set (Set E)}
    (hB : IsBias κ ℬ) (hsub : 𝒜 ⊆ ℬ) {n : ℕ} (L : TreeLabelling κ 𝒜 n) : False := by
  classical
  have hone : ∀ u w, L.T.Adj u w → (L.α u w ∈ ℬ ↔ L.α w u ∉ ℬ) := by
    intro u w huw
    constructor
    · intro h1 h2
      apply hB.2.2 _ h1 _ h2 _ h2
      rw [L.compl u w huw, Set.compl_union_self, Set.univ_union]
    · intro h2
      rcases hB.2.1 (L.α u w) (L.efficient u w huw) with h | h
      · exact h
      · rw [← L.compl w u huw.symm] at h; exact absurd h h2
  have hout : ∀ u, ∃ w, L.T.Adj u w ∧ L.α u w ∉ ℬ := by
    intro u
    rcases L.ternary.2 u with h1 | h3
    · obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (L.T.neighborSet u).ncard ≠ 0)
      refine ⟨w, hw, fun hin => ?_⟩
      rcases L.leaf u w hw h1 with h | ⟨A, hA, h⟩
      · exact hB.2.2 _ hin _ hin _ hin (by rw [h, Set.union_self, Set.union_self])
      · exact hB.2.2 _ hin _ (hsub hA) _ (hsub hA) (by rw [Set.union_assoc, Set.union_self]; exact h)
    · obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Set.ncard_eq_three.mp h3
      have ha : L.T.Adj u a := by
        have : a ∈ L.T.neighborSet u := by rw [he]; simp
        exact this
      have hb : L.T.Adj u b := by
        have : b ∈ L.T.neighborSet u := by rw [he]; simp
        exact this
      have hc : L.T.Adj u c := by
        have : c ∈ L.T.neighborSet u := by rw [he]; simp
        exact this
      by_contra hcon
      push_neg at hcon
      exact hB.2.2 _ (hcon a ha) _ (hcon b hb) _ (hcon c hc) (L.node u a b c ha hb hc hab hac hbc)
  choose f hf using hout
  have hinj : Function.Injective (fun u => (⟨s(u, f u), (hf u).1⟩ : L.T.edgeSet)) := by
    intro u u' h
    have h' : s(u, f u) = s(u', f u') := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have a1 := (hf u).2
      have a2 := (hf u').2
      have hadj : L.T.Adj u u' := by rw [← h2]; exact (hf u).1
      rw [h2] at a1
      rw [← h1] at a2
      exact a1 ((hone u u' hadj).mpr a2)
  have hle := Fintype.card_le_of_injective _ hinj
  have hc := L.ternary.1.card_edgeFinset
  rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card] at hle
  rw [Fintype.card_fin] at hc
  omega

end Gb8P34

open Gb8P34 in
theorem solution {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) :
    List.TFAE [¬ ∃ ℬ : Set (Set E), IsBias κ ℬ ∧ 𝒜 ⊆ ℬ,
      ∃ n : ℕ, Nonempty (TreeLabelling κ 𝒜 n),
      ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact] := by
  tfae_have 1 → 2 := fun h => tl_of_no_bias hκ _ 𝒜 h𝒜 rfl h
  tfae_have 2 → 3 := by
    rintro ⟨n, ⟨L⟩⟩
    obtain ⟨L', -, hL'⟩ := Gb8P32_exact_of κ hκ 𝒜 h𝒜 n L
    exact ⟨n, L', hL'⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, L, -⟩ ⟨ℬ, hB, hs⟩
    exact no_tl_of_bias hB hs L
  tfae_finish
