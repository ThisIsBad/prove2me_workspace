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

open Gb8P36 Gb8T in
theorem solution {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) :
    (∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact) →
      (Set.univ : Set E) = ∅ ∨ Set.univ ∈ 𝒜 ∨
        ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact ∧
          ∀ v w : Fin n, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 → L.α v w ≠ Set.univ := by
  suffices H : ∀ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact →
      (Set.univ : Set E) = ∅ ∨ Set.univ ∈ 𝒜 ∨
        ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact ∧
          ∀ v w : Fin n, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 → L.α v w ≠ Set.univ by
    rintro ⟨n, L, hL⟩
    exact H n L hL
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
