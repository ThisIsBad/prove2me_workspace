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

open Gb8P33 Gb8T in
theorem solution {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) (n : ℕ) (L : TreeLabelling κ 𝒜 n) (hL : L.IsExact)
    (u w : Fin n) (huw : L.T.Adj u w) :
    (∀ v₁ y₁ v₂ y₂ : Fin n,
      (L.T.neighborSet v₁).ncard = 1 → L.T.Adj v₁ y₁ → (L.T.deleteEdges {s(u, w)}).Reachable u v₁ →
      (L.T.neighborSet v₂).ncard = 1 → L.T.Adj v₂ y₂ → (L.T.deleteEdges {s(u, w)}).Reachable u v₂ →
      v₁ ≠ v₂ → Disjoint (L.α v₁ y₁)ᶜ (L.α v₂ y₂)ᶜ) ∧
    {x : E | ∃ v y : Fin n, (L.T.neighborSet v).ncard = 1 ∧ L.T.Adj v y ∧
        (L.T.deleteEdges {s(u, w)}).Reachable u v ∧ x ∈ (L.α v y)ᶜ} = (L.α u w)ᶜ := by
  obtain ⟨Hi, Hii, Hiii⟩ := main L hL _ u w rfl huw
  refine ⟨fun v₁ y₁ v₂ y₂ h1 h2 h3 h4 h5 h6 h7 => Hiii v₁ y₁ v₂ y₂ h1 h2 h3 h4 h5 h6 h7, ?_⟩
  ext x
  constructor
  · rintro ⟨v, y, h1, h2, h3, hx⟩
    exact Hi v y h1 h2 h3 hx
  · intro hx
    exact Hii x hx
