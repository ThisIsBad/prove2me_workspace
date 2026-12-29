import Mathlib
import Definitions.Def_GenTuranHard_Supplement_contractEdge
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_Conjecture

set_option autoImplicit false

open PendantContraction
open GenTuranHard.Supplement (contractEdge)

namespace CPHelp

open SimpleGraph

lemma modkey (n x y : ℕ) (hx : x < n) (hy : y < n) (hn : 2 ≤ n) :
    ((n - y) + x) % n = 1 ↔ (x = y + 1 ∨ (x = 0 ∧ y + 1 = n)) := by
  rcases le_or_gt y x with h | h
  · have e : (n - y) + x = (x - y) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show x - y < n by omega)]
    constructor <;> intro <;> omega
  · rw [Nat.mod_eq_of_lt (show n - y + x < n by omega)]
    omega

lemma cyc_adj0 (n : ℕ) (hn : 2 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔
      (b.val = a.val + 1 ∨ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) ∨
        (b.val = 0 ∧ a.val + 1 = n)) := by
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub, modkey n _ _ a.isLt b.isLt hn,
    modkey n _ _ b.isLt a.isLt hn]
  constructor <;> intro <;> omega

lemma cyc_adj {t : ℕ+} (a b : Fin (8 * (t : ℕ))) :
    (cycleGraph (8 * (t : ℕ))).Adj a b ↔
      (b.val = a.val + 1 ∨ a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = 8 * (t : ℕ)) ∨
        (b.val = 0 ∧ a.val + 1 = 8 * (t : ℕ))) :=
  cyc_adj0 _ (by have := t.pos; omega) a b

lemma attach_val (t : ℕ+) (k : Fin 2) :
    (attachVertex t k).val = if k = 0 then 0 else 2 * (t : ℕ) := by
  unfold attachVertex
  split_ifs <;> rfl

lemma attach_inj (t : ℕ+) {k l : Fin 2} (h : attachVertex t k = attachVertex t l) : k = l := by
  have h1 := congrArg Fin.val h
  rw [attach_val, attach_val] at h1
  have := t.pos
  fin_cases k <;> fin_cases l <;> simp_all

/-! ### Degrees in terms of `ncard` -/

lemma deg_eq_ncard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-! ### Neighbour classification in `H t` -/

def clsH (t : ℕ+) : HVertex t → HVertex t → Fin 3
  | Sum.inl a, Sum.inl b =>
      if b.val = a.val + 1 ∨ (b.val = 0 ∧ a.val + 1 = 8 * (t : ℕ)) then 0 else 1
  | Sum.inl _, Sum.inr _ => 2
  | Sum.inr (_, i), Sum.inr (_, j) => if j.val < i.val then 0 else 1
  | Sum.inr _, Sum.inl _ => 2

lemma H_ncard_le (t : ℕ+) (x : HVertex t) : ((H t).neighborSet x).ncard ≤ 3 := by
  have h3 : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  rw [← h3]
  apply Set.ncard_le_ncard_of_injOn (clsH t x) (fun _ _ => Set.mem_univ _)
  have tp := t.pos
  rintro y1 hy1 y2 hy2 heq
  simp only [mem_neighborSet] at hy1 hy2
  rcases x with a | ⟨k, i⟩ <;> rcases y1 with b1 | ⟨k1, i1⟩ <;> rcases y2 with b2 | ⟨k2, i2⟩
  · -- inl inl inl
    change (cycleGraph _).Adj a b1 at hy1
    change (cycleGraph _).Adj a b2 at hy2
    rw [cyc_adj] at hy1 hy2
    simp only [clsH] at heq
    have hb : b1.val = b2.val := by
      split_ifs at heq <;> first | omega | exact absurd heq (by decide)
    rw [Fin.ext_iff.mpr hb]
  · simp only [clsH] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [clsH] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · change a = attachVertex t k1 ∧ i1.val = 0 at hy1
    change a = attachVertex t k2 ∧ i2.val = 0 at hy2
    have hk : k1 = k2 := attach_inj t (hy1.1.symm.trans hy2.1)
    have hi : i1 = i2 := Fin.ext (hy1.2.trans hy2.2.symm)
    rw [hk, hi]
  · change b1 = attachVertex t k ∧ i.val = 0 at hy1
    change b2 = attachVertex t k ∧ i.val = 0 at hy2
    rw [hy1.1, hy2.1]
  · simp only [clsH] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · simp only [clsH] at heq; split_ifs at heq <;> exact absurd heq (by decide)
  · change k = k1 ∧ (i.val + 1 = i1.val ∨ i1.val + 1 = i.val) at hy1
    change k = k2 ∧ (i.val + 1 = i2.val ∨ i2.val + 1 = i.val) at hy2
    simp only [clsH] at heq
    have hb : i1.val = i2.val := by
      split_ifs at heq <;> first | omega | exact absurd heq (by decide)
    rw [← hy1.1, ← hy2.1, Fin.ext_iff.mpr hb]

def v0 (t : ℕ+) : Fin (8 * (t : ℕ)) := ⟨0, by have := t.pos; omega⟩

lemma H_ncard_ge (t : ℕ+) : 3 ≤ ((H t).neighborSet (Sum.inl (v0 t))).ncard := by
  have tp := t.pos
  let f : Fin 3 → HVertex t := ![Sum.inl ⟨1, by omega⟩, Sum.inl ⟨8 * (t : ℕ) - 1, by omega⟩,
    Sum.inr (0, ⟨0, tp⟩)]
  have h3 : (Set.univ : Set (Fin 3)).ncard = 3 := by simp
  rw [← h3]
  apply Set.ncard_le_ncard_of_injOn f
  · intro j _
    simp only [mem_neighborSet]
    fin_cases j
    · change (cycleGraph _).Adj _ _
      rw [cyc_adj]; simp [v0]
    · change (cycleGraph _).Adj _ _
      rw [cyc_adj]; simp [v0]; omega
    · change v0 t = attachVertex t 0 ∧ (0 : ℕ) = 0
      refine ⟨?_, rfl⟩
      apply Fin.ext
      rw [attach_val]; simp [v0]
  · intro j1 _ j2 _ h
    fin_cases j1 <;> fin_cases j2 <;> simp [f] at h ⊢ <;> omega

lemma H_maxDegree (t : ℕ+) [DecidableRel (H t).Adj] : (H t).maxDegree = 3 := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro x
    rw [deg_eq_ncard]
    exact H_ncard_le t x
  · calc 3 ≤ ((H t).neighborSet (Sum.inl (v0 t))).ncard := H_ncard_ge t
      _ = (H t).degree (Sum.inl (v0 t)) := (deg_eq_ncard _ _).symm
      _ ≤ _ := degree_le_maxDegree _ _


/-! ### Edges of `H t` -/

def cnext (t : ℕ+) (i : Fin (8 * (t : ℕ))) : Fin (8 * (t : ℕ)) :=
  ⟨if i.val + 1 = 8 * (t : ℕ) then 0 else i.val + 1, by
    have := i.isLt; have := t.pos; split_ifs <;> omega⟩

lemma cnext_val (t : ℕ+) (i : Fin (8 * (t : ℕ))) :
    (cnext t i).val = if i.val + 1 = 8 * (t : ℕ) then 0 else i.val + 1 := rfl

def pprev (t : ℕ+) (j : Fin (t : ℕ)) : Fin (t : ℕ) := ⟨j.val - 1, by have := j.isLt; omega⟩

lemma pprev_val (t : ℕ+) (j : Fin (t : ℕ)) : (pprev t j).val = j.val - 1 := rfl

def edgeH (t : ℕ+) : HVertex t → Sym2 (HVertex t)
  | Sum.inl i => s(Sum.inl i, Sum.inl (cnext t i))
  | Sum.inr (k, j) => if j.val = 0 then s(Sum.inl (attachVertex t k), Sum.inr (k, j))
      else s(Sum.inr (k, pprev t j), Sum.inr (k, j))

lemma edgeH_adj (t : ℕ+) (x : HVertex t) : edgeH t x ∈ (H t).edgeSet := by
  rcases x with i | ⟨k, j⟩
  · show s(Sum.inl i, Sum.inl (cnext t i)) ∈ (H t).edgeSet
    rw [SimpleGraph.mem_edgeSet]
    change (cycleGraph _).Adj _ _
    rw [cyc_adj, cnext_val]
    have := i.isLt
    split_ifs <;> omega
  · show (if j.val = 0 then s(Sum.inl (attachVertex t k), Sum.inr (k, j))
      else s(Sum.inr (k, pprev t j), Sum.inr (k, j))) ∈ (H t).edgeSet
    split_ifs with hj
    · rw [SimpleGraph.mem_edgeSet]
      exact ⟨rfl, hj⟩
    · rw [SimpleGraph.mem_edgeSet]
      refine ⟨rfl, Or.inl ?_⟩
      rw [pprev_val]
      omega

lemma edgeH_inj (t : ℕ+) : Function.Injective (edgeH t) := by
  have tp := t.pos
  rintro (i | ⟨k, j⟩) (i' | ⟨k', j'⟩) h
  · simp only [edgeH] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have a1 := congrArg Fin.val (Sum.inl_injective h1)
      have a2 := congrArg Fin.val (Sum.inl_injective h2)
      rw [cnext_val] at a1 a2
      have := i.isLt; have := i'.isLt
      split_ifs at a1 a2 <;> omega
  · simp only [edgeH] at h
    split_ifs at h <;> simp at h
  · simp only [edgeH] at h
    split_ifs at h <;> simp at h
  · simp only [edgeH] at h
    split_ifs at h with hj hj' hj'
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h2, _⟩
      · exact h2
      · exact absurd h2 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 Sum.inl_ne_inr
    · rcases Sym2.eq_iff.mp h with ⟨h2, _⟩ | ⟨_, h2⟩ <;> exact absurd h2 Sum.inr_ne_inl
    · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exfalso
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
        have a1 := congrArg Fin.val h1.2
        have a2 := congrArg Fin.val h2.2
        rw [pprev_val] at a1 a2
        omega

lemma edgeH_surj (t : ℕ+) (e : Sym2 (HVertex t)) (he : e ∈ (H t).edgeSet) :
    ∃ x, edgeH t x = e := by
  induction e using Sym2.ind with
  | _ x y =>
  rw [SimpleGraph.mem_edgeSet] at he
  rcases x with a | ⟨k, i⟩ <;> rcases y with b | ⟨l, j⟩
  · change (cycleGraph _).Adj a b at he
    rw [cyc_adj] at he
    by_cases hb : b = cnext t a
    · exact ⟨Sum.inl a, by rw [hb]; rfl⟩
    · have hb' : b.val ≠ (cnext t a).val := fun h => hb (Fin.ext h)
      have ha : a = cnext t b := by
        rw [cnext_val] at hb'
        apply Fin.ext
        rw [cnext_val]
        have := a.isLt; have := b.isLt
        split_ifs at hb' ⊢ <;> omega
      subst ha
      exact ⟨Sum.inl b, Sym2.eq_swap⟩
  · change a = attachVertex t l ∧ j.val = 0 at he
    obtain ⟨rfl, hj⟩ := he
    refine ⟨Sum.inr (l, j), ?_⟩
    show (if j.val = 0 then s(Sum.inl (attachVertex t l), Sum.inr (l, j))
      else s(Sum.inr (l, pprev t j), Sum.inr (l, j))) = _
    rw [if_pos hj]
  · change b = attachVertex t k ∧ i.val = 0 at he
    obtain ⟨rfl, hi⟩ := he
    refine ⟨Sum.inr (k, i), ?_⟩
    show (if i.val = 0 then s(Sum.inl (attachVertex t k), Sum.inr (k, i))
      else s(Sum.inr (k, pprev t i), Sum.inr (k, i))) = _
    rw [if_pos hi]
    exact Sym2.eq_swap
  · change k = l ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) at he
    obtain ⟨rfl, h | h⟩ := he
    · refine ⟨Sum.inr (k, j), ?_⟩
      have hj : j.val ≠ 0 := by omega
      have hp : pprev t j = i := Fin.ext (by rw [pprev_val]; omega)
      show (if j.val = 0 then s(Sum.inl (attachVertex t k), Sum.inr (k, j))
        else s(Sum.inr (k, pprev t j), Sum.inr (k, j))) = _
      rw [if_neg hj, hp]
    · refine ⟨Sum.inr (k, i), ?_⟩
      have hi : i.val ≠ 0 := by omega
      have hp : pprev t i = j := Fin.ext (by rw [pprev_val]; omega)
      show (if i.val = 0 then s(Sum.inl (attachVertex t k), Sum.inr (k, i))
        else s(Sum.inr (k, pprev t i), Sum.inr (k, i))) = _
      rw [if_neg hi, hp]
      exact Sym2.eq_swap

lemma H_card (t : ℕ+) : Nat.card (HVertex t) = 10 * (t : ℕ) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

lemma H_edge_ncard (t : ℕ+) : (H t).edgeSet.ncard = 10 * (t : ℕ) := by
  have : (H t).edgeSet = Set.range (edgeH t) := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx⟩ := edgeH_surj t e he
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact edgeH_adj t x
  rw [this, Set.ncard_range_of_injective (edgeH_inj t), H_card]

/-! ### Connectivity -/

def cycHom (t : ℕ+) : cycleGraph (8 * (t : ℕ)) →g H t where
  toFun := Sum.inl
  map_rel' h := h

lemma H_connected (t : ℕ+) : (H t).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl (v0 t), ?_⟩
  have hcyc : ∀ a, (H t).Reachable (Sum.inl (v0 t)) (Sum.inl a) :=
    fun a => (cycleGraph_preconnected (v0 t) a).map (cycHom t)
  rintro (a | ⟨k, ⟨j, hj⟩⟩)
  · exact hcyc a
  · induction j with
    | zero =>
      exact (hcyc (attachVertex t k)).trans (SimpleGraph.Adj.reachable
        (show (H t).Adj (Sum.inl (attachVertex t k)) (Sum.inr (k, ⟨0, hj⟩)) from ⟨rfl, rfl⟩))
    | succ j ih =>
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable
        (show (H t).Adj (Sum.inr (k, ⟨j, by omega⟩)) (Sum.inr (k, ⟨j + 1, hj⟩)) from
          ⟨rfl, Or.inl rfl⟩))

/-! ### `addLeaf` -/

section addLeafSec
variable {V : Type*}

def someHom (G : SimpleGraph V) (v : V) : G →g addLeaf G v where
  toFun := some
  map_rel' h := h

lemma addLeaf_connected (G : SimpleGraph V) (v : V) (hG : G.Connected) :
    (addLeaf G v).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨some v, ?_⟩
  rintro (_ | a)
  · exact SimpleGraph.Adj.reachable (show (addLeaf G v).Adj (some v) none from rfl)
  · exact (hG.preconnected v a).map (someHom G v)

lemma none_not_mem_image (E : Set (Sym2 V)) (z : Sym2 (Option V)) (hz : none ∈ z) :
    z ∉ Sym2.map some '' E := by
  rintro ⟨e, _, rfl⟩
  obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hz
  exact Option.some_ne_none a ha

lemma addLeaf_edgeSet (G : SimpleGraph V) (v : V) :
    (addLeaf G v).edgeSet = insert s(some v, none) (Sym2.map some '' G.edgeSet) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
  rw [SimpleGraph.mem_edgeSet, Set.mem_insert_iff]
  rcases x with _ | a <;> rcases y with _ | b
  · constructor
    · intro h; exact (show False from h).elim
    · rintro (h | h)
      · simp at h
      · exact absurd h (none_not_mem_image _ _ (Sym2.mem_mk_left _ _))
  · constructor
    · intro h
      left
      have h' : b = v := h
      rw [h']
      exact Sym2.eq_swap
    · rintro (h | h)
      · simp at h
        exact h
      · exact absurd h (none_not_mem_image _ _ (Sym2.mem_mk_left _ _))
  · constructor
    · intro h
      left
      have h' : a = v := h
      rw [h']
    · rintro (h | h)
      · simp at h
        exact h
      · exact absurd h (none_not_mem_image _ _ (Sym2.mem_mk_right _ _))
  · constructor
    · intro h
      right
      exact ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr h, rfl⟩
    · rintro (h | ⟨e, he, hmap⟩)
      · simp at h
      · have : e = s(a, b) := Sym2.map.injective (Option.some_injective _) hmap
        subst this
        exact (SimpleGraph.mem_edgeSet G).mp he

lemma addLeaf_edge_ncard [Finite V] (G : SimpleGraph V) (v : V) :
    (addLeaf G v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [addLeaf_edgeSet, Set.ncard_insert_of_notMem (none_not_mem_image _ _ (Sym2.mem_mk_right _ _)),
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective _))]

lemma addLeaf_nbr_some (G : SimpleGraph V) (v x : V) :
    (addLeaf G v).neighborSet (some x) ⊆ insert none (some '' G.neighborSet x) := by
  rintro (_ | y) hy
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩

lemma addLeaf_nbr_some_ne (G : SimpleGraph V) (v x : V) (hx : x ≠ v) :
    (addLeaf G v).neighborSet (some x) ⊆ some '' G.neighborSet x := by
  rintro (_ | y) hy
  · exact absurd hy hx
  · exact ⟨y, hy, rfl⟩

lemma addLeaf_nbr_some_ge (G : SimpleGraph V) (v x : V) :
    some '' G.neighborSet x ⊆ (addLeaf G v).neighborSet (some x) := by
  rintro _ ⟨y, hy, rfl⟩
  exact hy

lemma addLeaf_nbr_none (G : SimpleGraph V) (v : V) :
    (addLeaf G v).neighborSet none = {some v} := by
  ext y
  rcases y with _ | y
  · constructor
    · intro h; exact (show False from h).elim
    · intro h; exact absurd (Set.mem_singleton_iff.mp h) (Option.some_ne_none v).symm
  · constructor
    · intro h
      have h' : y = v := h
      rw [h']; rfl
    · intro h
      have h' : y = v := Option.some_injective _ (Set.mem_singleton_iff.mp h)
      exact h'

end addLeafSec

/-! ### Degrees of `G t` -/

lemma v_ne_attach (t : ℕ+) (k : Fin 2) : cycleVertexT t ≠ attachVertex t k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [attach_val] at h1
  have tp := t.pos
  change (t : ℕ) = _ at h1
  split_ifs at h1 <;> omega

lemma H_ncard_v (t : ℕ+) : ((H t).neighborSet (vH t)).ncard ≤ 2 := by
  have h2 : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
  rw [← h2]
  apply Set.ncard_le_ncard_of_injOn (fun y : HVertex t => match y with
      | Sum.inl b => if b.val = (t : ℕ) + 1 then (0 : Fin 2) else 1
      | Sum.inr _ => 0) (fun _ _ => Set.mem_univ _)
  have tp := t.pos
  rintro y1 hy1 y2 hy2 heq
  simp only [mem_neighborSet] at hy1 hy2
  rcases y1 with b1 | ⟨k1, i1⟩
  · rcases y2 with b2 | ⟨k2, i2⟩
    · change (cycleGraph _).Adj (cycleVertexT t) b1 at hy1
      change (cycleGraph _).Adj (cycleVertexT t) b2 at hy2
      rw [cyc_adj] at hy1 hy2
      simp only at heq
      have hv : (cycleVertexT t).val = t := rfl
      rw [hv] at hy1 hy2
      have hb : b1.val = b2.val := by
        split_ifs at heq <;> first | omega | exact absurd heq (by decide)
      rw [Fin.ext_iff.mpr hb]
    · exfalso
      change cycleVertexT t = attachVertex t k2 ∧ i2.val = 0 at hy2
      exact v_ne_attach t k2 hy2.1
  · exfalso
    change cycleVertexT t = attachVertex t k1 ∧ i1.val = 0 at hy1
    exact v_ne_attach t k1 hy1.1

lemma G_maxDegree (t : ℕ+) [DecidableRel (G t).Adj] : (G t).maxDegree = 3 := by
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    intro y
    rw [deg_eq_ncard]
    rcases y with _ | x
    · show ((addLeaf (H t) (vH t)).neighborSet none).ncard ≤ 3
      rw [addLeaf_nbr_none]
      simp
    · by_cases hx : x = vH t
      · subst hx
        calc ((G t).neighborSet (some (vH t))).ncard
            ≤ (insert none (some '' (H t).neighborSet (vH t))).ncard :=
              Set.ncard_le_ncard (addLeaf_nbr_some _ _ _)
          _ ≤ (some '' (H t).neighborSet (vH t)).ncard + 1 := Set.ncard_insert_le _ _
          _ = ((H t).neighborSet (vH t)).ncard + 1 := by
              rw [Set.ncard_image_of_injective _ (Option.some_injective _)]
          _ ≤ 3 := by have := H_ncard_v t; omega
      · calc ((G t).neighborSet (some x)).ncard ≤ (some '' (H t).neighborSet x).ncard :=
              Set.ncard_le_ncard (addLeaf_nbr_some_ne _ _ _ hx)
          _ = ((H t).neighborSet x).ncard := Set.ncard_image_of_injective _ (Option.some_injective _)
          _ ≤ 3 := H_ncard_le t x
  · calc 3 ≤ ((H t).neighborSet (Sum.inl (v0 t))).ncard := H_ncard_ge t
      _ = (some '' (H t).neighborSet (Sum.inl (v0 t))).ncard :=
          (Set.ncard_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ ((G t).neighborSet (some (Sum.inl (v0 t)))).ncard :=
          Set.ncard_le_ncard (addLeaf_nbr_some_ge _ _ _)
      _ = (G t).degree (some (Sum.inl (v0 t))) := (deg_eq_ncard _ _).symm
      _ ≤ _ := degree_le_maxDegree _ _

/-! ### The contraction -/

def isoCE (t : ℕ+) : contractEdge (G t) (vG t) (wG t) ≃g H t where
  toFun a := match a with
    | ⟨some x, _⟩ => x
    | ⟨none, h⟩ => absurd rfl h
  invFun x := ⟨some x, Option.some_ne_none x⟩
  left_inv a := by
    rcases a with ⟨_ | x, h⟩
    · exact absurd rfl h
    · rfl
  right_inv x := rfl
  map_rel_iff' := by
    rintro ⟨_ | x, hx⟩ ⟨_ | y, hy⟩
    · exact absurd rfl hx
    · exact absurd rfl hx
    · exact absurd rfl hy
    · show (H t).Adj x y ↔ (⟨some x, hx⟩ : {w // w ≠ wG t}) ≠ ⟨some y, hy⟩ ∧
        ((G t).Adj (some x) (some y) ∨ (some x = vG t ∧ (G t).Adj (wG t) (some y)) ∨
          (some y = vG t ∧ (G t).Adj (wG t) (some x)))
      constructor
      · intro h
        refine ⟨?_, Or.inl h⟩
        intro he
        have : some x = some y := congrArg Subtype.val he
        exact h.ne (Option.some_injective _ this)
      · rintro ⟨hne, h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact h
        · exfalso
          apply hne
          have e1 : x = vH t := Option.some_injective _ h1
          have e2 : y = vH t := h2
          apply Subtype.ext
          show some x = some y
          rw [e1, e2]
        · exfalso
          apply hne
          have e1 : y = vH t := Option.some_injective _ h1
          have e2 : x = vH t := h2
          apply Subtype.ext
          show some x = some y
          rw [e1, e2]

end CPHelp

open CPHelp in
theorem solution (t : ℕ+) [DecidableRel (H t).Adj] [DecidableRel (G t).Adj] :
    IsUnicyclic (H t) ∧ IsUnicyclic (G t) ∧
    (H t).maxDegree = 3 ∧ (G t).maxDegree = 3 ∧
    Nat.card (GVertex t) = 10 * (t : ℕ) + 1 ∧
    (G t).neighborSet (wG t) = {vG t} ∧
    ∃ φ : contractEdge (G t) (vG t) (wG t) ≃g H t,
      ∀ x : HVertex t, φ ⟨some x, Option.some_ne_none x⟩ = x := by
  refine ⟨⟨H_connected t, by rw [H_edge_ncard, H_card]⟩,
    ⟨addLeaf_connected _ _ (H_connected t), ?_⟩, H_maxDegree t, G_maxDegree t, ?_, ?_,
    ⟨isoCE t, fun x => rfl⟩⟩
  · show (addLeaf (H t) (vH t)).edgeSet.ncard = Nat.card (Option (HVertex t))
    rw [addLeaf_edge_ncard, H_edge_ncard, Finite.card_option, H_card]
  · show Nat.card (Option (HVertex t)) = _
    rw [Finite.card_option, H_card]
  · exact addLeaf_nbr_none (H t) (vH t)
