import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Kappa0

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
namespace Gb8P36
open Gb8T

def ιf {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (i : Fin m) : Fin (m+2) :=
  v.succAbove (q.succAbove i)

lemma ιf_inj {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) : Function.Injective (ιf v q) :=
  fun _ _ h => Fin.succAbove_right_injective (Fin.succAbove_right_injective h)

lemma ιf_ne_v {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (i : Fin m) : ιf v q i ≠ v :=
  Fin.succAbove_ne v _

lemma ιf_ne_y {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) {y : Fin (m+2)} (hq : v.succAbove q = y)
    (i : Fin m) : ιf v q i ≠ y := by
  intro h
  rw [← hq] at h
  exact Fin.succAbove_ne q i (Fin.succAbove_right_injective h)

lemma ιf_surj {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) {y : Fin (m+2)} (hq : v.succAbove q = y)
    (x : Fin (m+2)) (hxv : x ≠ v) (hxy : x ≠ y) : ∃ i, ιf v q i = x := by
  obtain ⟨q', hq'⟩ := Fin.exists_succAbove_eq hxv
  have hq'q : q' ≠ q := by
    intro h; rw [h] at hq'; exact hxy (hq'.symm.trans hq)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hq'q
  exact ⟨i, by simp only [ιf, hi, hq']⟩

noncomputable def rf {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (a' : Fin m) (x : Fin (m+2)) :
    Fin m :=
  if h : ∃ i, ιf v q i = x then h.choose else a'

lemma rf_ι {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (a' : Fin m) (i : Fin m) :
    rf v q a' (ιf v q i) = i := by
  unfold rf
  split_ifs with h
  · exact ιf_inj v q h.choose_spec
  · exact absurd ⟨i, rfl⟩ h

lemma rf_other {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (a' : Fin m) (x : Fin (m+2))
    (hx : ∀ i, ιf v q i ≠ x) : rf v q a' x = a' := by
  unfold rf
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hx i hi

def newG {m : ℕ} (T : SimpleGraph (Fin (m+2))) (v : Fin (m+2)) (q : Fin (m+1)) (a' b' : Fin m)
    (hab : a' ≠ b') : SimpleGraph (Fin m) where
  Adj i j := T.Adj (ιf v q i) (ιf v q j) ∨ (i = a' ∧ j = b') ∨ (i = b' ∧ j = a')
  symm := ⟨fun i j h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun i h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.ne rfl
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)⟩

def ψf {m : ℕ} (v : Fin (m+2)) (q : Fin (m+1)) (a' b' : Fin m) (y : Fin (m+2)) (i j : Fin m) :
    Fin (m+2) :=
  if (i = a' ∧ j = b') ∨ (i = b' ∧ j = a') then y else ιf v q j

lemma deg_eq_ncard {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) :
    G.degree x = (G.neighborSet x).ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

lemma surgery {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} {m : ℕ}
    (L : TreeLabelling κ 𝒜 (m+2)) (hL : L.IsExact) (v y a b : Fin (m+2))
    (hvy : L.T.Adj v y) (hv1 : (L.T.neighborSet v).ncard = 1) (hαv : L.α v y = Set.univ)
    (hy3 : (L.T.neighborSet y).ncard = 3)
    (hya : L.T.Adj y a) (hyb : L.T.Adj y b) (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hall : ∀ z, L.T.Adj y z → z = v ∨ z = a ∨ z = b) :
    ∃ L' : TreeLabelling κ 𝒜 m, L'.IsExact := by
  classical
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (hvy.ne.symm)
  have hacyc := L.ternary.1.isAcyclic
  obtain ⟨a', ha'⟩ := ιf_surj v q hq a hva.symm hya.ne.symm
  obtain ⟨b', hb'⟩ := ιf_surj v q hq b hvb.symm hyb.ne.symm
  have hab' : a' ≠ b' := by
    intro h; rw [h] at ha'; exact hab (ha'.symm.trans hb')
  have hnab : ¬ L.T.Adj a b := by
    intro h
    have h1 : s(a, y) ≠ s(a, b) := by
      intro he; rw [Sym2.eq_iff] at he
      rcases he with ⟨_, he⟩ | ⟨he, _⟩
      · exact hyb.ne he
      · exact hab he
    have h2 : s(a, y) ≠ s(b, y) := by
      intro he; rw [Sym2.eq_iff] at he
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact hab he
      · exact hya.ne he.symm
    have hw := bridge hacyc hya.symm (Walk.cons h (Walk.cons hyb.symm Walk.nil))
    rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_cons] at hw
    rcases hw with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · cases hw
  -- K1
  have K1 : ∀ i j, (newG L.T v q a' b' hab').Adj i j →
      L.T.Adj (ιf v q i) (ψf v q a' b' y i j) := by
    intro i j hij
    unfold ψf
    by_cases hc : (i = a' ∧ j = b') ∨ (i = b' ∧ j = a')
    · rw [if_pos hc]
      rcases hc with ⟨hi, _⟩ | ⟨hi, _⟩
      · rw [hi, ha']; exact hya.symm
      · rw [hi, hb']; exact hyb.symm
    · rw [if_neg hc]
      rcases hij with hij | hij | hij
      · exact hij
      · exact absurd (Or.inl hij) hc
      · exact absurd (Or.inr hij) hc
  -- K2
  have K2 : ∀ i j₁ j₂, (newG L.T v q a' b' hab').Adj i j₁ → (newG L.T v q a' b' hab').Adj i j₂ →
      ψf v q a' b' y i j₁ = ψf v q a' b' y i j₂ → j₁ = j₂ := by
    intro i j₁ j₂ _ _ h
    unfold ψf at h
    by_cases h1 : (i = a' ∧ j₁ = b') ∨ (i = b' ∧ j₁ = a')
    · rw [if_pos h1] at h
      by_cases h2 : (i = a' ∧ j₂ = b') ∨ (i = b' ∧ j₂ = a')
      · rcases h1 with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;> rcases h2 with ⟨hi2, hj2⟩ | ⟨hi2, hj2⟩
        · rw [hj1, hj2]
        · exact absurd (hi1.symm.trans hi2) hab'
        · exact absurd (hi2.symm.trans hi1) hab'
        · rw [hj1, hj2]
      · rw [if_neg h2] at h; exact absurd h.symm (ιf_ne_y v q hq j₂)
    · rw [if_neg h1] at h
      by_cases h2 : (i = a' ∧ j₂ = b') ∨ (i = b' ∧ j₂ = a')
      · rw [if_pos h2] at h; exact absurd h (ιf_ne_y v q hq j₁)
      · rw [if_neg h2] at h; exact ιf_inj v q h
  -- K3
  have K3 : ∀ i x, L.T.Adj (ιf v q i) x →
      ∃ j, (newG L.T v q a' b' hab').Adj i j ∧ ψf v q a' b' y i j = x := by
    intro i x hx
    by_cases hxy : x = y
    · have hiy : L.T.Adj y (ιf v q i) := by have := hx.symm; rw [hxy] at this; exact this
      rcases hall _ hiy with h | h | h
      · exact absurd h (ιf_ne_v v q i)
      · have hi : i = a' := ιf_inj v q (h.trans ha'.symm)
        refine ⟨b', Or.inr (Or.inl ⟨hi, rfl⟩), ?_⟩
        unfold ψf; rw [if_pos (Or.inl ⟨hi, rfl⟩), hxy]
      · have hi : i = b' := ιf_inj v q (h.trans hb'.symm)
        refine ⟨a', Or.inr (Or.inr ⟨hi, rfl⟩), ?_⟩
        unfold ψf; rw [if_pos (Or.inr ⟨hi, rfl⟩), hxy]
    · by_cases hxv : x = v
      · exfalso
        have h' : L.T.Adj v (ιf v q i) := by have := hx.symm; rw [hxv] at this; exact this
        exact ιf_ne_y v q hq i (leaf_nbr hv1 hvy h')
      · obtain ⟨j, hj⟩ := ιf_surj v q hq x hxv hxy
        rw [← hj] at hx
        refine ⟨j, Or.inl hx, ?_⟩
        unfold ψf
        rw [if_neg, hj]
        rintro (⟨hi, hj'⟩ | ⟨hi, hj'⟩)
        · rw [hi, hj', ha', hb'] at hx; exact hnab hx
        · rw [hi, hj', ha', hb'] at hx; exact hnab hx.symm
  -- K4
  have K4 : ∀ i, ((newG L.T v q a' b' hab').neighborSet i).ncard =
      (L.T.neighborSet (ιf v q i)).ncard := by
    intro i
    have himg : (ψf v q a' b' y i) '' ((newG L.T v q a' b' hab').neighborSet i) =
        L.T.neighborSet (ιf v q i) := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩; exact K1 i j hj
      · intro hx; obtain ⟨j, hj, hjx⟩ := K3 i x hx; exact ⟨j, hj, hjx⟩
    rw [← himg, Set.ncard_image_of_injOn]
    intro j₁ hj₁ j₂ hj₂ h
    exact K2 i j₁ j₂ hj₁ hj₂ h
  -- key identity
  have hαy : L.α y v = ∅ := by rw [L.compl y v hvy.symm, hαv, Set.compl_univ]
  have hcov := L.node y v a b hvy.symm hya hyb hva hvb hab
  have hdis := hL y a b hya hyb hab
  have hab_c : L.α y a = (L.α y b)ᶜ := by
    rw [hαy, Set.empty_union] at hcov
    ext x
    constructor
    · intro hx hx'
      have : x ∈ L.α y a ∩ L.α y b := ⟨hx, hx'⟩
      rw [hdis] at this; exact this
    · intro hx
      have : x ∈ L.α y a ∪ L.α y b := by rw [hcov]; trivial
      rcases this with h | h
      · exact h
      · exact absurd h hx
  have hkey : L.α a y = (L.α b y)ᶜ := by
    rw [L.compl a y hya.symm, L.compl b y hyb.symm, hab_c]
  -- K5
  have K5 : ∀ i j, (newG L.T v q a' b' hab').Adj i j →
      L.α (ιf v q i) (ψf v q a' b' y i j) = (L.α (ιf v q j) (ψf v q a' b' y j i))ᶜ := by
    intro i j hij
    unfold ψf
    by_cases hc : (i = a' ∧ j = b') ∨ (i = b' ∧ j = a')
    · have hc' : (j = a' ∧ i = b') ∨ (j = b' ∧ i = a') := by tauto
      rw [if_pos hc, if_pos hc']
      rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj, ha', hb']; exact hkey
      · rw [hi, hj, ha', hb', hkey, compl_compl]
    · have hc' : ¬ ((j = a' ∧ i = b') ∨ (j = b' ∧ i = a')) := by tauto
      rw [if_neg hc, if_neg hc']
      have : L.T.Adj (ιf v q i) (ιf v q j) := by
        rcases hij with h | h | h
        · exact h
        · exact absurd (Or.inl h) hc
        · exact absurd (Or.inr h) hc
      exact L.compl _ _ this
  -- retraction
  have r_a : rf v q a' a = a' := by rw [← ha', rf_ι]
  have r_b : rf v q a' b = b' := by rw [← hb', rf_ι]
  have r_v : rf v q a' v = a' := rf_other v q a' v (fun i => ιf_ne_v v q i)
  have r_y : rf v q a' y = a' := rf_other v q a' y (fun i => ιf_ne_y v q hq i)
  have K6 : ∀ x x', L.T.Adj x x' → rf v q a' x = rf v q a' x' ∨
      (newG L.T v q a' b' hab').Adj (rf v q a' x) (rf v q a' x') := by
    have hy_case : ∀ x', L.T.Adj y x' → rf v q a' y = rf v q a' x' ∨
        (newG L.T v q a' b' hab').Adj (rf v q a' y) (rf v q a' x') := by
      intro x' hx'
      rcases hall x' hx' with h | h | h
      · left; rw [h, r_y, r_v]
      · left; rw [h, r_y, r_a]
      · right; rw [h, r_y, r_b]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hv_case : ∀ x', L.T.Adj v x' → rf v q a' v = rf v q a' x' := by
      intro x' hx'; rw [leaf_nbr hv1 hvy hx', r_v, r_y]
    intro x x' hxx'
    by_cases hxy : x = y
    · rw [hxy] at hxx' ⊢; exact hy_case x' hxx'
    by_cases hxv : x = v
    · rw [hxv] at hxx' ⊢; left; exact hv_case x' hxx'
    by_cases hxy' : x' = y
    · rw [hxy'] at hxx' ⊢
      rcases hy_case x hxx'.symm with h | h
      · left; exact h.symm
      · right; exact h.symm
    by_cases hxv' : x' = v
    · rw [hxv'] at hxx' ⊢; left; exact (hv_case x hxx'.symm).symm
    obtain ⟨i, hi⟩ := ιf_surj v q hq x hxv hxy
    obtain ⟨j, hj⟩ := ιf_surj v q hq x' hxv' hxy'
    rw [← hi, ← hj] at hxx' ⊢
    right; rw [rf_ι, rf_ι]; exact Or.inl hxx'
  have hwalk : ∀ x z (p : L.T.Walk x z),
      (newG L.T v q a' b' hab').Reachable (rf v q a' x) (rf v q a' z) := by
    intro x z p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih =>
      rcases K6 _ _ h with h' | h'
      · rw [h']; exact ih
      · exact h'.reachable.trans ih
  have hconn : (newG L.T v q a' b' hab').Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨a', fun j => ?_⟩
    obtain ⟨p⟩ := L.ternary.1.connected.preconnected (ιf v q a') (ιf v q j)
    have := hwalk _ _ p
    rwa [rf_ι, rf_ι] at this
  have hcard : Nat.card (newG L.T v q a' b' hab').edgeSet + 1 = Nat.card (Fin m) := by
    have h1 : ∑ i : Fin m, (newG L.T v q a' b' hab').degree i =
        ∑ i : Fin m, L.T.degree (ιf v q i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [deg_eq_ncard, deg_eq_ncard, K4]
    have h2 : ∑ x : Fin (m+2), L.T.degree x =
        L.T.degree v + (L.T.degree y + ∑ i : Fin m, L.T.degree (ιf v q i)) := by
      rw [Fin.sum_univ_succAbove _ v, Fin.sum_univ_succAbove _ q, hq]
      rfl
    have h3 := (newG L.T v q a' b' hab').sum_degrees_eq_twice_card_edges
    have h4 := L.T.sum_degrees_eq_twice_card_edges
    have h5 := L.ternary.1.card_edgeFinset
    have h6 : L.T.degree v = 1 := by rw [deg_eq_ncard]; exact hv1
    have h7 : L.T.degree y = 3 := by rw [deg_eq_ncard]; exact hy3
    rw [Fintype.card_fin] at h5
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  have htree : (newG L.T v q a' b' hab').IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have hdeg : ∀ i, ((newG L.T v q a' b' hab').neighborSet i).ncard = 1 ∨
      ((newG L.T v q a' b' hab').neighborSet i).ncard = 3 := by
    intro i; rw [K4]; exact L.ternary.2 _
  have heff : ∀ i j, (newG L.T v q a' b' hab').Adj i j →
      κ (L.α (ιf v q i) (ψf v q a' b' y i j)) ≤ 0 := by
    intro i j hij; exact L.efficient _ _ (K1 i j hij)
  have hleaf : ∀ i j, (newG L.T v q a' b' hab').Adj i j →
      ((newG L.T v q a' b' hab').neighborSet i).ncard = 1 →
      L.α (ιf v q i) (ψf v q a' b' y i j) = Set.univ ∨
        ∃ X ∈ 𝒜, L.α (ιf v q i) (ψf v q a' b' y i j) ∪ X = Set.univ := by
    intro i j hij hi1; rw [K4] at hi1; exact L.leaf _ _ (K1 i j hij) hi1
  have hnode : ∀ i j₁ j₂ j₃, (newG L.T v q a' b' hab').Adj i j₁ →
      (newG L.T v q a' b' hab').Adj i j₂ → (newG L.T v q a' b' hab').Adj i j₃ →
      j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      L.α (ιf v q i) (ψf v q a' b' y i j₁) ∪ L.α (ιf v q i) (ψf v q a' b' y i j₂) ∪
        L.α (ιf v q i) (ψf v q a' b' y i j₃) = Set.univ := by
    intro i j₁ j₂ j₃ h1 h2 h3 h12 h13 h23
    exact L.node _ _ _ _ (K1 i j₁ h1) (K1 i j₂ h2) (K1 i j₃ h3)
      (fun h => h12 (K2 i _ _ h1 h2 h)) (fun h => h13 (K2 i _ _ h1 h3 h))
      (fun h => h23 (K2 i _ _ h2 h3 h))
  have hexact : ∀ i j₁ j₂, (newG L.T v q a' b' hab').Adj i j₁ →
      (newG L.T v q a' b' hab').Adj i j₂ → j₁ ≠ j₂ →
      L.α (ιf v q i) (ψf v q a' b' y i j₁) ∩ L.α (ιf v q i) (ψf v q a' b' y i j₂) = ∅ := by
    intro i j₁ j₂ h1 h2 h12
    exact hL _ _ _ (K1 i j₁ h1) (K1 i j₂ h2) (fun h => h12 (K2 i _ _ h1 h2 h))
  exact ⟨⟨newG L.T v q a' b' hab', ⟨htree, hdeg⟩,
    fun i j => L.α (ιf v q i) (ψf v q a' b' y i j), heff, K5, hleaf, hnode⟩, hexact⟩

end Gb8P36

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

namespace Gb8P36
open Gb8T

lemma remove_bad {E : Type} [Finite E] {κ : Set E → ℤ} {𝒜 : Set (Set E)} :
    ∀ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact →
      (Set.univ : Set E) = ∅ ∨ Set.univ ∈ 𝒜 ∨
        ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact ∧
          ∀ v w : Fin n, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 → L.α v w ≠ Set.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL
  by_cases hgood : ∀ v w : Fin n, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 →
      L.α v w ≠ Set.univ
  · exact Or.inr (Or.inr ⟨n, L, hL, hgood⟩)
  push_neg at hgood
  obtain ⟨v, y, hvy, hv1, hαv⟩ := hgood
  rcases L.ternary.2 y with hy1 | hy3
  · have hyv := L.leaf y v hvy.symm hy1
    rw [L.compl y v hvy.symm, hαv, Set.compl_univ] at hyv
    rcases hyv with h | ⟨X, hX, h⟩
    · exact Or.inl h.symm
    · rw [Set.empty_union] at h
      exact Or.inr (Or.inl (h ▸ hX))
  · obtain ⟨a, b, ha, hb, hva, hvb, hab, hall⟩ := three_nbr hy3 hvy.symm
    have h2n : 2 ≤ n := by
      have h1 := v.isLt
      have h2 := y.isLt
      have : (v : ℕ) ≠ y := fun h => hvy.ne (Fin.ext h)
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨L', hL'⟩ := surgery L hL v y a b hvy hv1 hαv hy3 ha hb hva hvb hab hall
    exact ih m (by omega) L' hL'

end Gb8P36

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

lemma k0_univ {V E : Type} [Finite V] (G : Hypergraph V E) : G.kappa0 Set.univ = 0 := by
  unfold Hypergraph.kappa0
  have : {v : V | (∃ e ∈ (Set.univ : Set E), G.inc e v) ∧ ∃ e ∉ (Set.univ : Set E), G.inc e v} = ∅ := by
    ext v; simp
  rw [this, Set.ncard_empty]; rfl

lemma k0_empty {V E : Type} [Finite V] (G : Hypergraph V E) : G.kappa0 ∅ = 0 := by
  unfold Hypergraph.kappa0
  have : {v : V | (∃ e ∈ (∅ : Set E), G.inc e v) ∧ ∃ e ∉ (∅ : Set E), G.inc e v} = ∅ := by
    ext v; simp
  rw [this, Set.ncard_empty]; rfl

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

lemma exists_tree : ∀ m : ℕ, ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (g : Fin (m+2) → Fin n),
    IsTernaryTree T ∧ Function.Injective g ∧ (∀ i, (T.neighborSet (g i)).ncard = 1) ∧
    (∀ t, (T.neighborSet t).ncard = 1 → ∃ i, g i = t) := by
  intro m
  induction m with
  | zero => exact ⟨2, ⊤, id, k2_ternary, Function.injective_id, fun i => k2_nbr i,
      fun t _ => ⟨t, rfl⟩⟩
  | succ m ih =>
    obtain ⟨n, T, g, hT, hg, hgl, hgo⟩ := ih
    classical
    let ℓ := g 0
    let g' : Fin (m+1+2) → Fin (n+2) := fun i =>
      if h : i.val < m + 2 then (if i.val = 0 then xc n else ιc (g ⟨i.val, h⟩)) else yc n
    have hℓ : (T.neighborSet ℓ).ncard = 1 := hgl 0
    have hg0 : ∀ (j : Fin (m+2)), j.val ≠ 0 → g j ≠ ℓ := by
      intro j hj h
      exact hj (congrArg Fin.val (hg h))
    refine ⟨n+2, attach T ℓ, g', attach_ternary T hT ℓ hℓ, ?_, ?_, ?_⟩
    · intro i i' h
      simp only [g'] at h
      apply Fin.ext
      by_cases h1 : i.val < m + 2 <;> by_cases h3 : i'.val < m + 2
      · rw [dif_pos h1, dif_pos h3] at h
        by_cases h2 : i.val = 0 <;> by_cases h4 : i'.val = 0
        · omega
        · rw [if_pos h2, if_neg h4] at h; exact absurd h.symm (ιc_ne_x _)
        · rw [if_neg h2, if_pos h4] at h; exact absurd h (ιc_ne_x _)
        · rw [if_neg h2, if_neg h4] at h
          have := congrArg Fin.val (hg (ιc_inj h)); simpa using this
      · rw [dif_pos h1, dif_neg h3] at h
        by_cases h2 : i.val = 0
        · rw [if_pos h2] at h; exact absurd h (x_ne_y n)
        · rw [if_neg h2] at h; exact absurd h (ιc_ne_y _)
      · rw [dif_neg h1, dif_pos h3] at h
        by_cases h4 : i'.val = 0
        · rw [if_pos h4] at h; exact absurd h.symm (x_ne_y n)
        · rw [if_neg h4] at h; exact absurd h.symm (ιc_ne_y _)
      · omega
    · intro i
      simp only [g']
      split_ifs with h1 h2
      · rw [nbr_x, Set.ncard_singleton]
      · rw [ncard_ι, if_neg (hg0 _ h2), Nat.add_zero]; exact hgl _
      · rw [nbr_y, Set.ncard_singleton]
    · intro t ht
      rcases fin_cases3 t with ⟨i, rfl⟩ | rfl | rfl
      · rw [ncard_ι] at ht
        by_cases hi : i = ℓ
        · rw [if_pos hi] at ht; omega
        · rw [if_neg hi, Nat.add_zero] at ht
          obtain ⟨j, rfl⟩ := hgo i ht
          have hj0 : j.val ≠ 0 := by
            intro h0; apply hi; show g j = g 0; congr 1; exact Fin.ext h0
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          simp only [g']
          rw [dif_pos j.isLt, if_neg hj0]
      · refine ⟨0, ?_⟩
        simp only [g']
        have h0 : ((0 : Fin (m+1+2)) : ℕ) = 0 := rfl
        rw [dif_pos (by rw [h0]; omega), if_pos h0]
      · refine ⟨⟨m+2, by omega⟩, ?_⟩
        simp only [g']
        rw [dif_neg (by simp)]

lemma exists_bd {V E : Type} [Finite E] (G : Hypergraph V E) (h : 2 ≤ Nat.card E) :
    ∃ n, Nonempty (BranchDecomposition G n) := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card E = m + 2 := ⟨Nat.card E - 2, by omega⟩
  let e := Finite.equivFinOfCardEq hm
  obtain ⟨n, T, g, hT, hg, hgl, hgo⟩ := exists_tree m
  have honto : ∀ t, (T.neighborSet t).ncard = 1 → ∃ f, g (e f) = t := by
    intro t ht
    obtain ⟨i, hi⟩ := hgo t ht
    exact ⟨e.symm i, by simp [hi]⟩
  exact ⟨n, ⟨⟨T, hT, fun f => g (e f), hg.comp e.injective, fun f => hgl _, honto⟩⟩⟩

end Gb8C2
namespace Gb8C2
open Gb8T

noncomputable abbrev κk {V E : Type} (G : Hypergraph V E) (k : ℕ) : Set E → ℤ := fun X => G.kappa0 X - (k : ℤ)
abbrev 𝒜s (E : Type) : Set (Set E) := Set.range (fun e : E => ({e} : Set E))

lemma edgeOrder_le_width {V E : Type} {G : Hypergraph V E} {n : ℕ} (D : BranchDecomposition G n)
    {u w : Fin n} (h : D.T.Adj u w) : D.edgeOrder u w ≤ D.width := by
  apply le_csSup
  · apply Set.Finite.bddAbove
    apply (Set.finite_range (fun p : Fin n × Fin n => D.edgeOrder p.1 p.2)).subset
    rintro _ ⟨a, b, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  · exact ⟨u, w, h, rfl⟩

lemma kappa_eq {V E : Type} [Finite V] (G : Hypergraph V E) (X : Set E) (P Q : E → Prop)
    (hP : ∀ f, f ∈ X ↔ Q f) (hQ : ∀ f, f ∉ X ↔ P f) :
    G.kappa0 X = ({v : V | ∃ f₁ f₂ : E, G.inc f₁ v ∧ G.inc f₂ v ∧ P f₁ ∧ Q f₂}.ncard : ℤ) := by
  unfold Hypergraph.kappa0
  congr 2
  ext v
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩
    exact ⟨e₂, e₁, hi₂, hi₁, (hQ e₂).mp he₂, (hP e₁).mp he₁⟩
  · rintro ⟨f₁, f₂, hi₁, hi₂, hp, hq⟩
    exact ⟨⟨f₂, (hP f₂).mpr hq, hi₂⟩, ⟨f₁, (hQ f₁).mpr hp, hi₁⟩⟩

lemma bd_to_tl {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (k : ℕ) {n : ℕ}
    (D : BranchDecomposition G n) (hD : D.width ≤ k) :
    ∃ L : TreeLabelling (κk G k) (𝒜s E) n, L.IsExact := by
  classical
  have hT := D.ternary.1
  have hac := hT.isAcyclic
  let α : Fin n → Fin n → Set E := fun u w => {f | D.τ f ∈ side D.T w u}
  have hcompl : ∀ u w, D.T.Adj u w → α u w = (α w u)ᶜ := by
    intro u w huw
    ext f
    simp only [α, Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · intro h1 h2; exact side_disj hac huw h2 h1
    · intro h; rcases side_cover hT huw (D.τ f) with h' | h'
      · exact absurd h' h
      · exact h'
  have heff : ∀ u w, D.T.Adj u w → κk G k (α u w) ≤ 0 := by
    intro u w huw
    have hk := (edgeOrder_le_width D huw).trans hD
    have := kappa_eq G (α u w) (fun f => (D.T.deleteEdges {s(u, w)}).Reachable u (D.τ f))
      (fun f => (D.T.deleteEdges {s(u, w)}).Reachable w (D.τ f))
      (fun f => by simp only [α, Set.mem_setOf_eq]; exact side_swap.symm)
      (fun f => by
        rw [hcompl u w huw]
        simp only [Set.mem_compl_iff, not_not, α, Set.mem_setOf_eq]
        rfl)
    simp only [κk]
    rw [this]
    unfold BranchDecomposition.edgeOrder at hk
    omega
  have hleaf : ∀ u w, D.T.Adj u w → (D.T.neighborSet u).ncard = 1 →
      α u w = Set.univ ∨ ∃ X ∈ 𝒜s E, α u w ∪ X = Set.univ := by
    intro u w huw hu
    obtain ⟨e, he⟩ := D.τ_onto_leaves u hu
    refine Or.inr ⟨{e}, ⟨e, rfl⟩, ?_⟩
    ext f
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases side_cover hT huw (D.τ f) with h | h
    · right; exact D.τ_injective ((leaf_side hu huw h).trans he.symm)
    · left; exact h
  have hnode : ∀ u w₁ w₂ w₃, D.T.Adj u w₁ → D.T.Adj u w₂ → D.T.Adj u w₃ →
      w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → α u w₁ ∪ α u w₂ ∪ α u w₃ = Set.univ := by
    intro u w₁ w₂ w₃ h1 h2 h3 h12 h13 h23
    have hu3 : (D.T.neighborSet u).ncard = 3 := by
      rcases D.ternary.2 u with h | h
      · exact absurd h (not_leaf_of_two h1 h2 h12)
      · exact h
    ext f
    simp only [Set.mem_union, Set.mem_univ, iff_true, α, Set.mem_setOf_eq]
    rcases side_cover hT h1 (D.τ f) with h | h
    · by_cases hfu : D.τ f = u
      · exfalso
        have := D.τ_leaf f
        rw [hfu] at this
        exact not_leaf_of_two h1 h2 h12 this
      · obtain ⟨a, ha, haw, hfa⟩ := side_split h hfu
        rcases three_cover hu3 h1 h2 h3 h12 h13 h23 ha with rfl | rfl | rfl
        · exact absurd rfl haw
        · exact Or.inl (Or.inr hfa)
        · exact Or.inr hfa
    · exact Or.inl (Or.inl h)
  have hexact : ∀ u w₁ w₂, D.T.Adj u w₁ → D.T.Adj u w₂ → w₁ ≠ w₂ → α u w₁ ∩ α u w₂ = ∅ := by
    intro u w₁ w₂ h1 h2 h12
    ext f
    simp only [Set.mem_inter_iff, α, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hf1 hf2
    have := side_sub hac h2 (Ne.symm h12) hf2
    exact side_disj hac h1 this hf1
  exact ⟨⟨D.T, D.ternary, α, heff, hcompl, hleaf, hnode⟩, hexact⟩

lemma tl_to_bd {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (k : ℕ) {n : ℕ}
    (L : TreeLabelling (κk G k) (𝒜s E) n) (hL : L.IsExact)
    (hgood : ∀ v w, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 → L.α v w ≠ Set.univ) :
    ∃ D : BranchDecomposition G n, D.width ≤ k := by
  classical
  have hT := L.ternary.1
  have hac := hT.isAcyclic
  have hM := fun u w (huw : L.T.Adj u w) => Gb8P33.main L hL _ u w rfl huw
  -- leaf sets are singletons
  have hsing : ∀ v y, L.T.Adj v y → (L.T.neighborSet v).ncard = 1 → ∃ e, (L.α v y)ᶜ = {e} := by
    intro v y hvy hv
    rcases L.leaf v y hvy hv with h | ⟨X, ⟨e, rfl⟩, h⟩
    · exact absurd h (hgood v y hvy hv)
    · refine ⟨e, (Set.Nonempty.subset_singleton_iff ?_).mp ?_⟩
      · rw [Set.nonempty_compl]; exact hgood v y hvy hv
      · intro x hx
        have : x ∈ L.α v y ∪ {e} := by rw [h]; trivial
        rcases this with h' | h'
        · exact absurd h' hx
        · exact h'
  -- an edge
  obtain ⟨u₀, w₀, h₀⟩ : ∃ u w, L.T.Adj u w := by
    obtain ⟨u⟩ := hT.connected.nonempty
    have : (L.T.neighborSet u).ncard ≠ 0 := by rcases L.ternary.2 u with h | h <;> omega
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero this
    exact ⟨u, w, hw⟩
  have hcw : ∀ u w, L.T.Adj u w → (L.α w u)ᶜ = L.α u w := by
    intro u w huw; exact (L.compl u w huw).symm
  -- global cover
  have hcov : ∀ f, ∃ v y, (L.T.neighborSet v).ncard = 1 ∧ L.T.Adj v y ∧ f ∈ (L.α v y)ᶜ := by
    intro f
    by_cases hf : f ∈ L.α u₀ w₀
    · rw [← hcw u₀ w₀ h₀] at hf
      obtain ⟨v, y, h1, h2, _, h4⟩ := (hM w₀ u₀ h₀.symm).2.1 f hf
      exact ⟨v, y, h1, h2, h4⟩
    · obtain ⟨v, y, h1, h2, _, h4⟩ := (hM u₀ w₀ h₀).2.1 f hf
      exact ⟨v, y, h1, h2, h4⟩
  -- global disjointness
  have hdisj : ∀ v₁ y₁ v₂ y₂, (L.T.neighborSet v₁).ncard = 1 → L.T.Adj v₁ y₁ →
      (L.T.neighborSet v₂).ncard = 1 → L.T.Adj v₂ y₂ → v₁ ≠ v₂ →
      Disjoint (L.α v₁ y₁)ᶜ (L.α v₂ y₂)ᶜ := by
    intro v₁ y₁ v₂ y₂ h1 h1' h2 h2' h12
    rcases side_cover hT h₀ v₁ with s1 | s1 <;> rcases side_cover hT h₀ v₂ with s2 | s2
    · exact (hM u₀ w₀ h₀).2.2 v₁ y₁ v₂ y₂ h1 h1' s1 h2 h2' s2 h12
    · have a1 := (hM u₀ w₀ h₀).1 v₁ y₁ h1 h1' s1
      have a2 := (hM w₀ u₀ h₀.symm).1 v₂ y₂ h2 h2' s2
      rw [hcw u₀ w₀ h₀] at a2
      exact Set.disjoint_of_subset a1 a2 disjoint_compl_left
    · have a1 := (hM w₀ u₀ h₀.symm).1 v₁ y₁ h1 h1' s1
      have a2 := (hM u₀ w₀ h₀).1 v₂ y₂ h2 h2' s2
      rw [hcw u₀ w₀ h₀] at a1
      exact Set.disjoint_of_subset a1 a2 disjoint_compl_right
    · exact (hM w₀ u₀ h₀.symm).2.2 v₁ y₁ v₂ y₂ h1 h1' s1 h2 h2' s2 h12
  let τ : E → Fin n := fun f => (hcov f).choose
  let yy : E → Fin n := fun f => (hcov f).choose_spec.choose
  have hτ : ∀ f, (L.T.neighborSet (τ f)).ncard = 1 ∧ L.T.Adj (τ f) (yy f) ∧
      f ∈ (L.α (τ f) (yy f))ᶜ := fun f => (hcov f).choose_spec.choose_spec
  have hkey : ∀ v y f, (L.T.neighborSet v).ncard = 1 → L.T.Adj v y →
      (f ∈ (L.α v y)ᶜ ↔ τ f = v) := by
    intro v y f hv hvy
    constructor
    · intro hf
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ _ v y (hτ f).1 (hτ f).2.1 hv hvy hne) (hτ f).2.2 hf
    · intro h
      have h1 := (hτ f).2.1
      have h2 := (hτ f).2.2
      rw [h] at h1 h2
      rw [leaf_nbr hv hvy h1] at h2
      exact h2
  have hinj : Function.Injective τ := by
    intro f f' h
    obtain ⟨e, he⟩ := hsing _ _ (hτ f).2.1 (hτ f).1
    have h1 := (hτ f).2.2
    have h2 : f' ∈ (L.α (τ f) (yy f))ᶜ := (hkey _ _ f' (hτ f).1 (hτ f).2.1).mpr h.symm
    rw [he] at h1 h2
    exact h1.trans h2.symm
  have honto : ∀ t, (L.T.neighborSet t).ncard = 1 → ∃ f, τ f = t := by
    intro t ht
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (L.T.neighborSet t).ncard ≠ 0)
    obtain ⟨e, he⟩ := hsing t y hy ht
    refine ⟨e, (hkey t y e ht hy).mp ?_⟩
    rw [he]; rfl
  have hside : ∀ u w f, L.T.Adj u w → (τ f ∈ side L.T u w ↔ f ∈ (L.α u w)ᶜ) := by
    intro u w f huw
    constructor
    · intro h; exact (hM u w huw).1 _ _ (hτ f).1 (hτ f).2.1 h (hτ f).2.2
    · intro h
      rcases side_cover hT huw (τ f) with h' | h'
      · exact h'
      · have := (hM w u huw.symm).1 _ _ (hτ f).1 (hτ f).2.1 h' (hτ f).2.2
        rw [hcw u w huw] at this
        exact absurd this h
  let D : BranchDecomposition G n := ⟨L.T, L.ternary, τ, hinj, fun f => (hτ f).1, honto⟩
  refine ⟨D, csSup_le' ?_⟩
  rintro _ ⟨u, w, huw, rfl⟩
  have heff := L.efficient u w huw
  have := kappa_eq G (L.α u w) (fun f => (L.T.deleteEdges {s(u, w)}).Reachable u (τ f))
      (fun f => (L.T.deleteEdges {s(u, w)}).Reachable w (τ f))
      (fun f => by
        rw [side_swap, hside w u f huw.symm, hcw u w huw])
      (fun f => by
        show f ∉ L.α u w ↔ τ f ∈ side L.T u w
        rw [hside u w f huw]; rfl)
  simp only [κk] at heff
  rw [this] at heff
  show Set.ncard {v | ∃ f₁ f₂, G.inc f₁ v ∧ G.inc f₂ v ∧
    (L.T.deleteEdges {s(u, w)}).Reachable u (τ f₁) ∧
    (L.T.deleteEdges {s(u, w)}).Reachable w (τ f₂)} ≤ k
  omega

end Gb8C2

open Gb8C2 Gb8T in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) (k : ℕ) (hk : G.maxEdgeSize ≤ k) :
    (∃ (n : ℕ) (L : TreeLabelling (fun X : Set E => G.kappa0 X - (k : ℤ)) (Set.range (fun e : E => ({e} : Set E))) n), L.IsExact) ↔
      branchWidth G ≤ k := by
  classical
  have hE : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : Set.range G.size = ∅ := Set.range_eq_empty _
    rw [Hypergraph.maxEdgeSize, h0, csSup_empty] at hγ
    exact absurd hγ (lt_irrefl _)
  obtain ⟨e₀⟩ := hE
  constructor
  · rintro ⟨n, L, hL⟩
    unfold branchWidth
    split_ifs with h1
    · exact Nat.zero_le _
    · push_neg at h1
      rcases Gb8P36.remove_bad n L hL with h | ⟨e, he⟩ | ⟨n', L', hL', hgood⟩
      · exfalso
        have : e₀ ∈ (Set.univ : Set E) := trivial
        rw [h] at this; exact this
      · exfalso
        have := Set.ncard_univ E
        rw [← he, Set.ncard_singleton] at this
        omega
      · obtain ⟨D, hD⟩ := tl_to_bd G k L' hL' hgood
        exact (Nat.sInf_le (show D.width ∈ {k | ∃ (n : ℕ) (D : BranchDecomposition G n), D.width = k}
          from ⟨n', D, rfl⟩)).trans hD
  · intro hbw
    by_cases h1 : Nat.card E ≤ 1
    · have hsub : Subsingleton E := Finite.card_le_one_iff_subsingleton.mp h1
      let α : Fin 2 → Fin 2 → Set E := fun u _ => if u = 0 then Set.univ else ∅
      have heff : ∀ u w, (⊤ : SimpleGraph (Fin 2)).Adj u w → κk G k (α u w) ≤ 0 := by
        intro u w _
        simp only [κk, α]
        split_ifs
        · rw [k0_univ]; omega
        · rw [k0_empty]; omega
      have hcompl : ∀ u w, (⊤ : SimpleGraph (Fin 2)).Adj u w → α u w = (α w u)ᶜ := by
        intro u w huw
        have hne : u ≠ w := huw
        simp only [α]
        fin_cases u <;> fin_cases w <;> simp_all
      have hleaf : ∀ u w, (⊤ : SimpleGraph (Fin 2)).Adj u w →
          ((⊤ : SimpleGraph (Fin 2)).neighborSet u).ncard = 1 →
          α u w = Set.univ ∨ ∃ X ∈ 𝒜s E, α u w ∪ X = Set.univ := by
        intro u w _ _
        simp only [α]
        split_ifs
        · left; rfl
        · right
          refine ⟨{e₀}, ⟨e₀, rfl⟩, ?_⟩
          ext f
          simp only [Set.empty_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
          exact Subsingleton.elim _ _
      have hnode : ∀ u w₁ w₂ w₃ : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u w₁ →
          (⊤ : SimpleGraph (Fin 2)).Adj u w₂ → (⊤ : SimpleGraph (Fin 2)).Adj u w₃ →
          w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ → α u w₁ ∪ α u w₂ ∪ α u w₃ = Set.univ := by
        intro u w₁ w₂ w₃ _ _ _ h12 h13 h23
        exfalso
        have := w₁.isLt; have := w₂.isLt; have := w₃.isLt
        rw [Ne, Fin.ext_iff] at h12 h13 h23
        omega
      have hexact : ∀ u w₁ w₂ : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u w₁ →
          (⊤ : SimpleGraph (Fin 2)).Adj u w₂ → w₁ ≠ w₂ → α u w₁ ∩ α u w₂ = ∅ := by
        intro u w₁ w₂ h1 h2 h12
        exfalso
        have h1' : u ≠ w₁ := h1
        have h2' : u ≠ w₂ := h2
        have := u.isLt; have := w₁.isLt; have := w₂.isLt
        rw [Ne, Fin.ext_iff] at h12 h1' h2'
        omega
      exact ⟨2, ⟨⊤, k2_ternary, α, heff, hcompl, hleaf, hnode⟩, hexact⟩
    · push_neg at h1
      obtain ⟨n, ⟨D⟩⟩ := exists_bd G h1
      have hne : {k | ∃ (n : ℕ) (D : BranchDecomposition G n), D.width = k}.Nonempty :=
        ⟨_, n, D, rfl⟩
      obtain ⟨n', D', hD'⟩ := Nat.sInf_mem hne
      unfold branchWidth at hbw
      rw [if_neg (by omega)] at hbw
      obtain ⟨L, hL⟩ := bd_to_tl G k D' (by rw [hD']; exact hbw)
      exact ⟨n', L, hL⟩
