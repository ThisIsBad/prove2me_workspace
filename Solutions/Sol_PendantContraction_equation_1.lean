import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

open PendantContraction

namespace E1Help

open SimpleGraph

lemma natCard_coe_edgeSet {W : Type*} {K : SimpleGraph W} (T : K.Subgraph) :
    Nat.card T.coe.edgeSet = T.edgeSet.ncard := by
  rw [← Subgraph.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), Nat.card_coe_set_eq]

lemma isSubtree_iff_card {W : Type*} [Finite W] {K : SimpleGraph W} (T : K.Subgraph) :
    IsSubtree T ↔ T.Connected ∧ T.edgeSet.ncard + 1 = T.verts.ncard := by
  unfold IsSubtree
  rw [isTree_iff_connected_and_card, natCard_coe_edgeSet, Nat.card_coe_set_eq,
    Subgraph.connected_iff']

lemma singleton_tree {W : Type*} [Finite W] (K : SimpleGraph W) (x : W) :
    IsSubtree (K.singletonSubgraph x) := by
  rw [isSubtree_iff_card]
  refine ⟨Subgraph.singletonSubgraph_connected, ?_⟩
  rw [SimpleGraph.edgeSet_singletonSubgraph, SimpleGraph.singletonSubgraph_verts]
  simp

section gen

variable {V : Type*} (G : SimpleGraph V) (v : V)

def ι : G →g addLeaf G v where
  toFun := some
  map_rel' h := h

lemma none_not_mem_image (E : Set (Sym2 V)) (z : Sym2 (Option V)) (hz : none ∈ z) :
    z ∉ Sym2.map some '' E := by
  rintro ⟨e, _, rfl⟩
  obtain ⟨a, _, ha⟩ := Sym2.mem_map.mp hz
  exact Option.some_ne_none a ha

lemma map_tree (S : G.Subgraph) : IsSubtree (S.map (ι G v)) ↔ IsSubtree S :=
  (Iso.isTree_iff (Copy.isoSubgraphMap ((ι G v).toCopy (Option.some_injective _)) S)).symm

lemma none_not_mem_map (S : G.Subgraph) : none ∉ (S.map (ι G v)).verts := by
  rintro ⟨x, _, hx⟩
  exact Option.some_ne_none x hx

lemma comap_map (S : G.Subgraph) : (S.map (ι G v)).comap (ι G v) = S := by
  refine Subgraph.ext ?_ ?_
  · ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := Option.some_injective _ hxy
      rw [← this]; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  · funext a b
    apply propext
    constructor
    · rintro ⟨_, a', b', h, ha, hb⟩
      have e1 : a' = a := Option.some_injective _ ha
      have e2 : b' = b := Option.some_injective _ hb
      rw [← e1, ← e2]; exact h
    · intro h
      exact ⟨S.adj_sub h, a, b, h, rfl, rfl⟩

lemma comap_ext (S : G.Subgraph) (hv : v ∈ S.verts) (hvw : (addLeaf G v).Adj (some v) none) :
    (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).comap (ι G v) = S := by
  refine Subgraph.ext ?_ ?_
  · ext x
    constructor
    · rintro (⟨y, hy, hxy⟩ | hx)
      · have : y = x := Option.some_injective _ hxy
        rw [← this]; exact hy
      · rcases hx with hx | hx
        · have : x = v := Option.some_injective _ hx
          rw [this]; exact hv
        · exact absurd hx (Option.some_ne_none x)
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
  · funext a b
    apply propext
    constructor
    · rintro ⟨_, ⟨a', b', h, ha, hb⟩ | h⟩
      · have e1 : a' = a := Option.some_injective _ ha
        have e2 : b' = b := Option.some_injective _ hb
        rw [← e1, ← e2]; exact h
      · exfalso
        have h' : s(some v, none) = s(some a, some b) := h
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Option.some_ne_none _ h2.symm
    · intro h
      exact ⟨S.adj_sub h, Or.inl ⟨a, b, h, rfl, rfl⟩⟩

lemma ext_tree [Finite V] (S : G.Subgraph) (hS : IsSubtree S) (hv : v ∈ S.verts)
    (hvw : (addLeaf G v).Adj (some v) none) :
    IsSubtree (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw) := by
  have hm := (isSubtree_iff_card _).mp ((map_tree G v S).mpr hS)
  rw [isSubtree_iff_card]
  refine ⟨Subgraph.connected_sup hm.1.preconnected (Subgraph.subgraphOfAdj_connected hvw).preconnected
    ⟨some v, ⟨v, hv, rfl⟩, Or.inl rfl⟩, ?_⟩
  have hE : (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).edgeSet =
      insert s(some v, none) (S.map (ι G v)).edgeSet := by
    rw [Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj, Set.union_singleton]
  have hV : (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts =
      insert none (S.map (ι G v)).verts := by
    rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · rw [h]; exact Or.inr ⟨v, hv, rfl⟩
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have hEn : s(some v, none) ∉ (S.map (ι G v)).edgeSet := by
    rw [Subgraph.edgeSet_map]
    exact none_not_mem_image _ _ (Sym2.mem_mk_right _ _)
  rw [hE, hV, Set.ncard_insert_of_notMem hEn, Set.ncard_insert_of_notMem (none_not_mem_map G v S),
    ← hm.2]

lemma comap_tree [Finite V] (T : (addLeaf G v).Subgraph) (hT : IsSubtree T)
    (hne : (T.comap (ι G v)).verts.Nonempty) : IsSubtree (T.comap (ι G v)) := by
  have hpre : (T.coe.induce {x | x.1 ≠ none}).Preconnected := by
    apply hT.connected.preconnected.induce_of_degree_eq_one
    intro x hx
    simp only [Set.mem_ofPred_eq, not_not] at hx
    intro y1 hy1 y2 hy2
    have a1 : (addLeaf G v).Adj x.1 y1.1 := T.adj_sub hy1
    have a2 : (addLeaf G v).Adj x.1 y2.1 := T.adj_sub hy2
    rw [hx] at a1 a2
    apply Subtype.ext
    rcases y1 with ⟨_ | z1, _⟩
    · exact (show False from a1).elim
    rcases y2 with ⟨_ | z2, _⟩
    · exact (show False from a2).elim
    have e1 : z1 = v := a1
    have e2 : z2 = v := a2
    show some z1 = some z2
    rw [e1, e2]
  let f : T.coe.induce {x | x.1 ≠ none} →g (T.comap (ι G v)).coe :=
    { toFun := fun p => match p with
        | ⟨⟨some x, hx⟩, _⟩ => ⟨x, hx⟩
        | ⟨⟨none, _⟩, h⟩ => absurd rfl h
      map_rel' := by
        rintro ⟨⟨_ | x, hx⟩, hx'⟩ ⟨⟨_ | y, hy⟩, hy'⟩ h
        · exact absurd rfl hx'
        · exact absurd rfl hx'
        · exact absurd rfl hy'
        · have h' : T.Adj (some x) (some y) := h
          exact ⟨T.adj_sub h', h'⟩ }
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    exact ⟨⟨⟨some x, hx⟩, Option.some_ne_none x⟩, rfl⟩
  have hconn : (T.comap (ι G v)).coe.Connected := by
    rw [connected_iff]
    exact ⟨hpre.map f hsurj, hne.to_subtype⟩
  let g : (T.comap (ι G v)).coe →g T.coe :=
    { toFun := fun p => ⟨some p.1, p.2⟩
      map_rel' := fun h => h.2 }
  have hginj : Function.Injective g := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have : some a = some b := congrArg Subtype.val h
    exact Subtype.ext (Option.some_injective _ this)
  exact ⟨hconn, hT.isAcyclic.comap g hginj⟩

lemma decomp1 (T : (addLeaf G v).Subgraph) (hn : none ∉ T.verts) :
    T = (T.comap (ι G v)).map (ι G v) := by
  refine Subgraph.ext ?_ ?_
  · ext x
    rcases x with _ | x
    · constructor
      · intro h; exact absurd h hn
      · rintro ⟨y, _, hy⟩; exact absurd hy (Option.some_ne_none y)
    · constructor
      · intro h; exact ⟨x, h, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have : y = x := Option.some_injective _ hxy
        rw [← this]; exact hy
  · funext a b
    apply propext
    constructor
    · intro h
      rcases a with _ | a
      · exact absurd (T.edge_vert h) hn
      rcases b with _ | b
      · exact absurd (T.edge_vert h.symm) hn
      exact ⟨a, b, ⟨T.adj_sub h, h⟩, rfl, rfl⟩
    · rintro ⟨a', b', ⟨_, h⟩, rfl, rfl⟩
      exact h

lemma decomp2 (T : (addLeaf G v).Subgraph) (hn : none ∈ T.verts) (hs : ∀ x, some x ∉ T.verts) :
    T = (addLeaf G v).singletonSubgraph none := by
  refine Subgraph.ext ?_ ?_
  · ext x
    rcases x with _ | x
    · simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff, iff_true]
      exact hn
    · simp only [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      exact hs x
  · funext a b
    apply propext
    simp only [SimpleGraph.singletonSubgraph_adj, Pi.bot_apply, Prop.bot_eq_false, iff_false]
    intro h
    have ha := T.edge_vert h
    have hb := T.edge_vert h.symm
    rcases a with _ | a
    · rcases b with _ | b
      · exact (show False from T.adj_sub h).elim
      · exact hs b hb
    · exact hs a ha

lemma leaf_adj [Finite V] (T : (addLeaf G v).Subgraph) (hT : IsSubtree T) (hn : none ∈ T.verts)
    (x : V) (hx : some x ∈ T.verts) : T.Adj (some v) none := by
  obtain ⟨p⟩ := hT.connected.preconnected ⟨none, hn⟩ ⟨some x, hx⟩
  cases p with
  | @cons _ w _ hadj q =>
    have h1 : T.Adj none w.1 := hadj
    have h2 : (addLeaf G v).Adj none w.1 := T.adj_sub h1
    rcases w with ⟨_ | y, hy⟩
    · exact (show False from h2).elim
    · have e : y = v := h2
      have h1' : T.Adj none (some y) := h1
      rw [e] at h1'
      exact h1'.symm

lemma decomp3 (T : (addLeaf G v).Subgraph) (hn : none ∈ T.verts)
    (hvw : (addLeaf G v).Adj (some v) none) (hadj : T.Adj (some v) none) :
    T = (T.comap (ι G v)).map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw := by
  have hsv : some v ∈ T.verts := T.edge_vert hadj
  refine Subgraph.ext ?_ ?_
  · ext x
    rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]
    rcases x with _ | x
    · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hn⟩
    · constructor
      · intro h; exact Or.inl ⟨x, h, rfl⟩
      · rintro (⟨y, hy, hxy⟩ | h | h)
        · have : y = x := Option.some_injective _ hxy
          rw [← this]; exact hy
        · rw [h]; exact hsv
        · exact absurd h (Option.some_ne_none x)
  · funext a b
    apply propext
    rw [Subgraph.sup_adj, SimpleGraph.subgraphOfAdj_adj]
    rcases a with _ | a <;> rcases b with _ | b
    · constructor
      · intro h; exact (show False from T.adj_sub h).elim
      · rintro (⟨a', b', _, ha, _⟩ | h)
        · exact absurd ha (Option.some_ne_none a')
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (Option.some_ne_none v)
    · constructor
      · intro h
        have e : b = v := T.adj_sub h
        rw [e]
        exact Or.inr Sym2.eq_swap
      · rintro (⟨a', b', _, ha, _⟩ | h)
        · exact absurd ha (Option.some_ne_none a')
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd h1 (Option.some_ne_none v)
          · rw [← h2]; exact hadj.symm
    · constructor
      · intro h
        have e : a = v := T.adj_sub h
        rw [e]
        exact Or.inr rfl
      · rintro (⟨a', b', _, _, hb⟩ | h)
        · exact absurd hb (Option.some_ne_none b')
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [← h1]; exact hadj
          · exact absurd h1 (Option.some_ne_none v)
    · constructor
      · intro h
        exact Or.inl ⟨a, b, ⟨T.adj_sub h, h⟩, rfl, rfl⟩
      · rintro (⟨a', b', ⟨_, h⟩, ha, hb⟩ | h)
        · rw [← ha, ← hb]; exact h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd h2.symm (Option.some_ne_none _)

end gen

section main

variable {V : Type*} [Finite V] (G : SimpleGraph V) (v : V)
  (hvw : (addLeaf G v).Adj (some v) none)

lemma set_eq : {T : (addLeaf G v).Subgraph | IsSubtree T} =
    (fun S : G.Subgraph => S.map (ι G v)) '' {S | IsSubtree S} ∪
      {(addLeaf G v).singletonSubgraph none} ∪
      (fun S : G.Subgraph => S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw) ''
        {S | IsSubtree S ∧ v ∈ S.verts} := by
  ext T
  constructor
  · intro hT
    change IsSubtree T at hT
    by_cases hn : none ∈ T.verts
    · by_cases hs : ∃ x, some x ∈ T.verts
      · obtain ⟨x, hx⟩ := hs
        have hadj := leaf_adj G v T hT hn x hx
        right
        exact ⟨T.comap (ι G v), ⟨comap_tree G v T hT ⟨x, hx⟩, T.edge_vert hadj⟩,
          (decomp3 G v T hn hvw hadj).symm⟩
      · push Not at hs
        left; right
        exact decomp2 G v T hn hs
    · left; left
      obtain ⟨⟨y, hy⟩⟩ := hT.connected.nonempty
      rcases y with _ | x
      · exact absurd hy hn
      · exact ⟨T.comap (ι G v), comap_tree G v T hT ⟨x, hy⟩, (decomp1 G v T hn).symm⟩
  · rintro ((⟨S, hS, rfl⟩ | hT) | ⟨S, ⟨hS, hv⟩, rfl⟩)
    · exact (map_tree G v S).mpr hS
    · rw [Set.mem_singleton_iff] at hT
      rw [hT]
      exact singleton_tree _ _
    · exact ext_tree G v S hS hv hvw

lemma ext_verts_ncard (S : G.Subgraph) (hv : v ∈ S.verts) :
    (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts.ncard = S.verts.ncard + 1 := by
  have hV : (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts =
      insert none (S.map (ι G v)).verts := by
    rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · rw [h]; exact Or.inr ⟨v, hv, rfl⟩
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  rw [hV, Set.ncard_insert_of_notMem (none_not_mem_map G v S), Subgraph.map_verts,
    Set.ncard_image_of_injective _ (show Function.Injective (ι G v) from Option.some_injective _)]

include hvw in
lemma counts : numSubtrees (addLeaf G v) = numSubtrees G + numSubtreesContaining G {v} + 1 ∧
    totalOrder (addLeaf G v) =
      totalOrder G + totalOrderContaining G {v} + numSubtreesContaining G {v} + 1 := by
  have hA3 : {S : G.Subgraph | IsSubtree S ∧ {v} ⊆ S.verts} = {S | IsSubtree S ∧ v ∈ S.verts} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.singleton_subset_iff]
  have inj1 : Function.Injective (fun S : G.Subgraph => S.map (ι G v)) := by
    intro S S' h
    have h' : S.map (ι G v) = S'.map (ι G v) := h
    rw [← comap_map G v S, ← comap_map G v S', h']
  have inj3 : Set.InjOn (fun S : G.Subgraph => S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw)
      {S | IsSubtree S ∧ v ∈ S.verts} := by
    intro S hS S' hS' h
    have h' : S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw =
        S'.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw := h
    rw [← comap_ext G v S hS.2 hvw, ← comap_ext G v S' hS'.2 hvw, h']
  have d12 : Disjoint ((fun S : G.Subgraph => S.map (ι G v)) '' {S | IsSubtree S})
      {(addLeaf G v).singletonSubgraph none} := by
    rw [Set.disjoint_left]
    rintro T ⟨S, _, rfl⟩ hT
    rw [Set.mem_singleton_iff] at hT
    apply none_not_mem_map G v S
    have : none ∈ ((addLeaf G v).singletonSubgraph none).verts := Set.mem_singleton _
    rw [← hT] at this
    exact this
  have d3 : Disjoint ((fun S : G.Subgraph => S.map (ι G v)) '' {S | IsSubtree S} ∪
      {(addLeaf G v).singletonSubgraph none})
      ((fun S : G.Subgraph => S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw) ''
        {S | IsSubtree S ∧ v ∈ S.verts}) := by
    rw [Set.disjoint_left]
    rintro T (⟨S, _, rfl⟩ | hT) ⟨S', ⟨_, hv'⟩, hT'⟩
    · apply none_not_mem_map G v S
      have : none ∈ (S'.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts :=
        Or.inr (Or.inr rfl)
      have hT'' : S'.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw = S.map (ι G v) := hT'
      rw [hT''] at this
      exact this
    · rw [Set.mem_singleton_iff] at hT
      have : some v ∈ (S'.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts :=
        Or.inr (Or.inl rfl)
      have hT'' : S'.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw = T := hT'
      rw [hT'', hT] at this
      exact Option.some_ne_none v this
  constructor
  · unfold numSubtrees numSubtreesContaining
    rw [set_eq G v hvw, Set.ncard_union_eq d3, Set.ncard_union_eq d12,
      Set.ncard_image_of_injective _ inj1, Set.ncard_singleton, inj3.ncard_image, hA3]
    ring
  · unfold totalOrder totalOrderContaining numSubtreesContaining
    rw [set_eq G v hvw, finsum_mem_union d3 (Set.toFinite _) (Set.toFinite _),
      finsum_mem_union d12 (Set.toFinite _) (Set.toFinite _), finsum_mem_image inj1.injOn,
      finsum_mem_singleton, finsum_mem_image inj3, hA3]
    have e1 : ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S}, (S.map (ι G v)).verts.ncard =
        ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S}, S.verts.ncard := by
      apply finsum_mem_congr rfl
      intro S _
      rw [Subgraph.map_verts,
        Set.ncard_image_of_injective _ (show Function.Injective (ι G v) from Option.some_injective _)]
    have e3 : ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S ∧ v ∈ S.verts},
        (S.map (ι G v) ⊔ (addLeaf G v).subgraphOfAdj hvw).verts.ncard =
        ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S ∧ v ∈ S.verts}, S.verts.ncard +
          {S : G.Subgraph | IsSubtree S ∧ v ∈ S.verts}.ncard := by
      rw [← finsum_one, ← finsum_mem_add_distrib (Set.toFinite _)]
      apply finsum_mem_congr rfl
      intro S hS
      exact ext_verts_ncard G v hvw S hS.2
    have e2 : ((addLeaf G v).singletonSubgraph none).verts.ncard = 1 := by
      rw [SimpleGraph.singletonSubgraph_verts, Set.ncard_singleton]
    rw [e1, e3, e2]
    ring

end main

end E1Help

open E1Help in
theorem solution (t : ℕ+) (hvw : (G t).Adj (vG t) (wG t)) :
    {T : (G t).Subgraph | IsSubtree T} =
      (fun T : (H t).Subgraph => T.map (inclusion t)) '' {T | IsSubtree T} ∪
      {(G t).singletonSubgraph (wG t)} ∪
      (fun T : (H t).Subgraph => T.map (inclusion t) ⊔ (G t).subgraphOfAdj hvw) ''
        {T | IsSubtree T ∧ vH t ∈ T.verts} ∧
    numSubtrees (G t) = numSubtrees (H t) + numSubtreesContaining (H t) {vH t} + 1 ∧
    totalOrder (G t) =
      totalOrder (H t) + totalOrderContaining (H t) {vH t} + numSubtreesContaining (H t) {vH t} + 1 :=
  ⟨set_eq (H t) (vH t) hvw, (counts (H t) (vH t) hvw).1, (counts (H t) (vH t) hvw).2⟩
