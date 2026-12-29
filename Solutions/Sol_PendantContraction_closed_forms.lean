import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction
import Definitions.Def_PendantContraction_CyclePaths

set_option autoImplicit false

open PendantContraction

namespace LeafHelp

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

section leaf

variable {V : Type*} {G : SimpleGraph V}

/-- Subtrees of `G` inside the subgraph `K` containing `X`. -/
def famK (K : G.Subgraph) (X : Set V) : Set G.Subgraph := {T | IsSubtree T ∧ T ≤ K ∧ X ⊆ T.verts}

noncomputable def NK (K : G.Subgraph) (X : Set V) : ℕ := (famK K X).ncard

noncomputable def RK (K : G.Subgraph) (X : Set V) : ℕ := ∑ᶠ T ∈ famK K X, T.verts.ncard

lemma delete_leaf_tree (T : G.Subgraph) (hT : IsSubtree T) (w : V)
    (hsub : ∀ y z, T.Adj w y → T.Adj w z → y = z) (hne : ∃ x ∈ T.verts, x ≠ w) :
    IsSubtree (T.deleteVerts {w}) := by
  have hpre : (T.coe.induce {x | x.1 ≠ w}).Preconnected := by
    apply hT.connected.preconnected.induce_of_degree_eq_one
    intro x hx
    have hx' : x.1 = w := by
      by_contra h
      exact hx h
    intro y1 hy1 y2 hy2
    apply Subtype.ext
    have a1 : T.Adj x.1 y1.1 := hy1
    have a2 : T.Adj x.1 y2.1 := hy2
    rw [hx'] at a1 a2
    exact hsub _ _ a1 a2
  let f : T.coe.induce {x | x.1 ≠ w} →g (T.deleteVerts {w}).coe :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      map_rel' := fun {p q} h => ⟨⟨p.1.2, p.2⟩, ⟨q.1.2, q.2⟩, h⟩ }
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx1, hx2⟩
    exact ⟨⟨⟨x, hx1⟩, hx2⟩, rfl⟩
  obtain ⟨x, hx, hxw⟩ := hne
  have hconn : (T.deleteVerts {w}).coe.Connected := by
    rw [connected_iff]
    exact ⟨hpre.map f hsurj, ⟨⟨x, hx, hxw⟩⟩⟩
  exact ⟨hconn, hT.isAcyclic.comap (Subgraph.inclusion Subgraph.deleteVerts_le)
    (Subgraph.inclusion.injective _)⟩

lemma ext_verts (T : G.Subgraph) (u w : V) (huw : G.Adj u w) (hu : u ∈ T.verts) :
    (T ⊔ G.subgraphOfAdj huw).verts = insert w T.verts := by
  rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inr h
    · rw [h]; exact Or.inr hu
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

lemma ext_tree' [Finite V] (T : G.Subgraph) (hT : IsSubtree T) (u w : V) (huw : G.Adj u w)
    (hu : u ∈ T.verts) (hw : w ∉ T.verts) : IsSubtree (T ⊔ G.subgraphOfAdj huw) := by
  have hm := (isSubtree_iff_card _).mp hT
  rw [isSubtree_iff_card]
  refine ⟨Subgraph.connected_sup hm.1.preconnected
    (Subgraph.subgraphOfAdj_connected huw).preconnected ⟨u, hu, Or.inl rfl⟩, ?_⟩
  have hE : (T ⊔ G.subgraphOfAdj huw).edgeSet = insert s(u, w) T.edgeSet := by
    rw [Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj, Set.union_singleton]
  have hEn : s(u, w) ∉ T.edgeSet := fun h => hw (T.edge_vert (T.mem_edgeSet.mp h).symm)
  rw [hE, ext_verts T u w huw hu, Set.ncard_insert_of_notMem hEn, Set.ncard_insert_of_notMem hw,
    ← hm.2]

lemma leaf_adj' (T : G.Subgraph) (hT : IsSubtree T) (u w : V) (hw : w ∈ T.verts)
    (hleaf : ∀ y, T.Adj w y → y = u) (x : V) (hx : x ∈ T.verts) (hxw : x ≠ w) : T.Adj w u := by
  have hne : (⟨w, hw⟩ : T.verts) ≠ ⟨x, hx⟩ := fun h => hxw (congrArg Subtype.val h).symm
  obtain ⟨p⟩ := hT.connected.preconnected ⟨w, hw⟩ ⟨x, hx⟩
  have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
  have h1 : T.Adj w p.snd.1 := hadj
  have h2 := hleaf _ h1
  rw [h2] at h1
  exact h1

lemma decomp' (T : G.Subgraph) (u w : V) (huw : G.Adj u w) (hadj : T.Adj u w)
    (hleaf : ∀ y, T.Adj w y → y = u) :
    T = T.deleteVerts {w} ⊔ G.subgraphOfAdj huw := by
  have hu : u ∈ T.verts := T.edge_vert hadj
  have hw : w ∈ T.verts := T.edge_vert hadj.symm
  refine Subgraph.ext ?_ ?_
  · ext x
    rw [Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts, Subgraph.deleteVerts_verts]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxw : x = w
      · exact Or.inr (Or.inr hxw)
      · exact Or.inl ⟨hx, hxw⟩
    · rintro (⟨hx, _⟩ | h | h)
      · exact hx
      · rw [h]; exact hu
      · rw [h]; exact hw
  · funext a b
    apply propext
    rw [Subgraph.sup_adj, SimpleGraph.subgraphOfAdj_adj, Subgraph.deleteVerts_adj]
    constructor
    · intro h
      by_cases ha : a = w
      · rw [ha] at h
        have hb := hleaf b h
        rw [ha, hb]
        exact Or.inr Sym2.eq_swap
      · by_cases hb : b = w
        · rw [hb] at h
          have ha' := hleaf a h.symm
          rw [hb, ha']
          exact Or.inr rfl
        · exact Or.inl ⟨T.edge_vert h, ha, T.edge_vert h.symm, hb, h⟩
    · rintro (⟨_, _, _, _, h⟩ | h)
      · exact h
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hadj
        · rw [← h1, ← h2]; exact hadj.symm

lemma single_eq (T : G.Subgraph) (w : V) (hw : w ∈ T.verts) (hs : ∀ x ∈ T.verts, x = w) :
    T = G.singletonSubgraph w := by
  refine Subgraph.ext ?_ ?_
  · ext x
    rw [SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff]
    constructor
    · exact hs x
    · intro h; rw [h]; exact hw
  · funext a b
    apply propext
    rw [SimpleGraph.singletonSubgraph_adj]
    constructor
    · intro h
      have ha := hs a (T.edge_vert h)
      have hb := hs b (T.edge_vert h.symm)
      have := T.adj_sub h
      rw [ha, hb] at this
      exact (G.loopless.irrefl w this).elim
    · intro h; exact h.elim

lemma le_delete (T K : G.Subgraph) (hle : T ≤ K) (w : V) (hw : w ∉ T.verts) :
    T ≤ K.deleteVerts {w} := by
  constructor
  · intro x hx
    exact ⟨hle.1 hx, fun h => hw (by rw [← h]; exact hx)⟩
  · intro a b h
    refine ⟨⟨hle.1 (T.edge_vert h), fun e => hw ?_⟩, ⟨hle.1 (T.edge_vert h.symm), fun e => hw ?_⟩,
      hle.2 h⟩
    · have e' : a = w := e
      rw [← e']; exact T.edge_vert h
    · have e' : b = w := e
      rw [← e']; exact T.edge_vert h.symm

lemma del_ext (T : G.Subgraph) (u w : V) (huw : G.Adj u w) (hu : u ∈ T.verts) (hw : w ∉ T.verts) :
    (T ⊔ G.subgraphOfAdj huw).deleteVerts {w} = T := by
  refine Subgraph.ext ?_ ?_
  · rw [Subgraph.deleteVerts_verts, ext_verts T u w huw hu]
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · intro h
      exact ⟨Or.inr h, fun e => hw (by rw [← e]; exact h)⟩
  · funext a b
    apply propext
    rw [Subgraph.deleteVerts_adj, Subgraph.sup_adj, SimpleGraph.subgraphOfAdj_adj]
    constructor
    · rintro ⟨_, ha, _, hb, h | h⟩
      · exact h
      · exfalso
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hb h2.symm
        · exact ha h2.symm
    · intro h
      have ha := T.edge_vert h
      have hb := T.edge_vert h.symm
      refine ⟨Or.inl ha, fun e => hw ?_, Or.inl hb, fun e => hw ?_, Or.inl h⟩
      · have e' : a = w := e
        rw [← e']; exact ha
      · have e' : b = w := e
        rw [← e']; exact hb

variable (K : G.Subgraph) (u w : V) (hKuw : K.Adj u w) (hleaf : ∀ y, K.Adj w y → y = u)

include hKuw hleaf in
lemma fam_eq [Finite V] (X : Set V) (hX : w ∉ X) :
    famK K X = famK (K.deleteVerts {w}) X ∪ ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}) ∪
      (· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) '' famK (K.deleteVerts {w}) (insert u X) := by
  have hwK : w ∈ K.verts := K.edge_vert hKuw.symm
  have huw : u ≠ w := (K.adj_sub hKuw).ne
  ext T
  constructor
  · rintro ⟨hT, hle, hXT⟩
    by_cases hw : w ∈ T.verts
    · by_cases hs : ∃ x ∈ T.verts, x ≠ w
      · have hleafT : ∀ y, T.Adj w y → y = u := fun y h => hleaf y (hle.2 h)
        obtain ⟨x, hx, hxw⟩ := hs
        have hadj := leaf_adj' T hT u w hw hleafT x hx hxw
        right
        refine ⟨T.deleteVerts {w}, ⟨delete_leaf_tree T hT w ?_ ⟨x, hx, hxw⟩,
          Subgraph.deleteVerts_mono hle, ?_⟩, (decomp' T u w _ hadj.symm hleafT).symm⟩
        · intro y z hy hz
          rw [hleafT y hy, hleafT z hz]
        · intro y hy
          rcases hy with hy | hy
          · rw [hy]
            exact ⟨T.edge_vert hadj.symm, huw⟩
          · exact ⟨hXT hy, fun e => hX (by rw [← e]; exact hy)⟩
      · push Not at hs
        left; right
        exact ⟨single_eq T w hw hs, hXT⟩
    · left; left
      exact ⟨hT, le_delete T K hle w hw, hXT⟩
  · rintro ((⟨hT, hle, hXT⟩ | ⟨hT, hXT⟩) | ⟨T', ⟨hT', hle', hX'⟩, rfl⟩)
    · exact ⟨hT, le_trans hle Subgraph.deleteVerts_le, hXT⟩
    · rw [Set.mem_singleton_iff] at hT
      rw [hT]
      refine ⟨singleton_tree _ _, (SimpleGraph.singletonSubgraph_le_iff _ _).mpr hwK, ?_⟩
      rw [← hT]; exact hXT
    · have hu' : u ∈ T'.verts := hX' (Set.mem_insert _ _)
      have hw' : w ∉ T'.verts := fun h => (hle'.1 h).2 rfl
      refine ⟨ext_tree' T' hT' u w _ hu' hw', sup_le (le_trans hle' Subgraph.deleteVerts_le)
        (SimpleGraph.subgraphOfAdj_le_of_adj K hKuw), ?_⟩
      intro x hx
      exact Or.inl (hX' (Set.mem_insert_of_mem _ hx))

include hKuw hleaf in
lemma fam_eq_w [Finite V] (X : Set V) (hX : w ∉ X) :
    famK K (insert w X) = ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}) ∪
      (· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) '' famK (K.deleteVerts {w}) (insert u X) := by
  have hwK : w ∈ K.verts := K.edge_vert hKuw.symm
  have huw : u ≠ w := (K.adj_sub hKuw).ne
  ext T
  constructor
  · rintro ⟨hT, hle, hXT⟩
    have hw : w ∈ T.verts := hXT (Set.mem_insert _ _)
    by_cases hs : ∃ x ∈ T.verts, x ≠ w
    · have hleafT : ∀ y, T.Adj w y → y = u := fun y h => hleaf y (hle.2 h)
      obtain ⟨x, hx, hxw⟩ := hs
      have hadj := leaf_adj' T hT u w hw hleafT x hx hxw
      right
      refine ⟨T.deleteVerts {w}, ⟨delete_leaf_tree T hT w ?_ ⟨x, hx, hxw⟩,
        Subgraph.deleteVerts_mono hle, ?_⟩, (decomp' T u w _ hadj.symm hleafT).symm⟩
      · intro y z hy hz
        rw [hleafT y hy, hleafT z hz]
      · intro y hy
        rcases hy with hy | hy
        · rw [hy]
          exact ⟨T.edge_vert hadj.symm, huw⟩
        · exact ⟨hXT (Set.mem_insert_of_mem _ hy), fun e => hX (by rw [← e]; exact hy)⟩
    · push Not at hs
      left
      exact ⟨single_eq T w hw hs, fun y hy => hXT (Set.mem_insert_of_mem _ hy)⟩
  · rintro (⟨hT, hXT⟩ | ⟨T', ⟨hT', hle', hX'⟩, rfl⟩)
    · rw [Set.mem_singleton_iff] at hT
      rw [hT]
      refine ⟨singleton_tree _ _, (SimpleGraph.singletonSubgraph_le_iff _ _).mpr hwK, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact Set.mem_singleton _
      · rw [← hT]; exact hXT hy
    · have hu' : u ∈ T'.verts := hX' (Set.mem_insert _ _)
      have hw' : w ∉ T'.verts := fun h => (hle'.1 h).2 rfl
      refine ⟨ext_tree' T' hT' u w _ hu' hw', sup_le (le_trans hle' Subgraph.deleteVerts_le)
        (SimpleGraph.subgraphOfAdj_le_of_adj K hKuw), ?_⟩
      intro x hx
      rw [ext_verts T' u w _ hu']
      rcases hx with hx | hx
      · rw [hx]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hX' (Set.mem_insert_of_mem _ hx))

end leaf

section count

variable {V : Type*} [Finite V] {G : SimpleGraph V}

lemma F2_count (w : V) (X : Set V) (hX : w ∉ X) :
    ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}).ncard = (if X = ∅ then 1 else 0) ∧
    ∑ᶠ T ∈ ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}), T.verts.ncard =
      (if X = ∅ then 1 else 0) := by
  by_cases hX0 : X = ∅
  · have : ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}) = {G.singletonSubgraph w} := by
      ext T
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, hX0,
        Set.empty_subset, and_true]
    rw [this, if_pos hX0, Set.ncard_singleton, finsum_mem_singleton,
      SimpleGraph.singletonSubgraph_verts, Set.ncard_singleton]
    exact ⟨rfl, rfl⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hX0
    have : ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}) = ∅ := by
      ext T
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hXT
      have := hXT hx
      rw [hT, SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at this
      exact hX (this ▸ hx)
    rw [this, if_neg hX0, Set.ncard_empty, finsum_mem_empty]
    exact ⟨rfl, rfl⟩

variable (K : G.Subgraph) (u w : V) (hKuw : K.Adj u w) (hleaf : ∀ y, K.Adj w y → y = u)

include hKuw hleaf in
lemma counts_leaf (X : Set V) (hX : w ∉ X) :
    NK K X = NK (K.deleteVerts {w}) X + (if X = ∅ then 1 else 0) +
      NK (K.deleteVerts {w}) (insert u X) ∧
    NK K (insert w X) = (if X = ∅ then 1 else 0) + NK (K.deleteVerts {w}) (insert u X) ∧
    RK K X = RK (K.deleteVerts {w}) X + (if X = ∅ then 1 else 0) +
      (RK (K.deleteVerts {w}) (insert u X) + NK (K.deleteVerts {w}) (insert u X)) ∧
    RK K (insert w X) = (if X = ∅ then 1 else 0) +
      (RK (K.deleteVerts {w}) (insert u X) + NK (K.deleteVerts {w}) (insert u X)) := by
  have huw : u ≠ w := (K.adj_sub hKuw).ne
  have hA3 : ∀ T ∈ famK (K.deleteVerts {w}) (insert u X), u ∈ T.verts ∧ w ∉ T.verts :=
    fun T hT => ⟨hT.2.2 (Set.mem_insert _ _), fun h => (hT.2.1.1 h).2 rfl⟩
  have inj : Set.InjOn (· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) (famK (K.deleteVerts {w}) (insert u X)) := by
    intro T1 h1 T2 h2 h
    have h' : T1 ⊔ G.subgraphOfAdj (K.adj_sub hKuw) = T2 ⊔ G.subgraphOfAdj (K.adj_sub hKuw) := h
    rw [← del_ext T1 u w (K.adj_sub hKuw) (hA3 T1 h1).1 (hA3 T1 h1).2,
      ← del_ext T2 u w (K.adj_sub hKuw) (hA3 T2 h2).1 (hA3 T2 h2).2, h']
  have hwA1 : ∀ T ∈ famK (K.deleteVerts {w}) X, w ∉ T.verts :=
    fun T hT h => (hT.2.1.1 h).2 rfl
  have d12 : Disjoint (famK (K.deleteVerts {w}) X) ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}) := by
    rw [Set.disjoint_left]
    rintro T hT ⟨hT2, _⟩
    rw [Set.mem_singleton_iff] at hT2
    apply hwA1 T hT
    rw [hT2]; exact Set.mem_singleton _
  have d23 : Disjoint ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts})
      ((· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) '' famK (K.deleteVerts {w}) (insert u X)) := by
    rw [Set.disjoint_left]
    rintro T ⟨hT2, _⟩ ⟨T', hT', hT'e⟩
    rw [Set.mem_singleton_iff] at hT2
    have : u ∈ (T' ⊔ G.subgraphOfAdj (K.adj_sub hKuw)).verts := Or.inl (hA3 T' hT').1
    have hT'e' : T' ⊔ G.subgraphOfAdj (K.adj_sub hKuw) = T := hT'e
    rw [hT'e', hT2, SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff] at this
    exact huw this
  have d3 : Disjoint (famK (K.deleteVerts {w}) X ∪ ({G.singletonSubgraph w} ∩ {T | X ⊆ T.verts}))
      ((· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) '' famK (K.deleteVerts {w}) (insert u X)) := by
    rw [Set.disjoint_union_left]
    refine ⟨?_, d23⟩
    rw [Set.disjoint_left]
    rintro T hT ⟨T', hT', hT'e⟩
    have : w ∈ (T' ⊔ G.subgraphOfAdj (K.adj_sub hKuw)).verts := Or.inr (Or.inr rfl)
    have hT'e' : T' ⊔ G.subgraphOfAdj (K.adj_sub hKuw) = T := hT'e
    rw [hT'e'] at this
    exact hwA1 T hT this
  have hverts : ∀ T ∈ famK (K.deleteVerts {w}) (insert u X),
      (T ⊔ G.subgraphOfAdj (K.adj_sub hKuw)).verts.ncard = T.verts.ncard + 1 := by
    intro T hT
    rw [ext_verts T u w (K.adj_sub hKuw) (hA3 T hT).1, Set.ncard_insert_of_notMem (hA3 T hT).2]
  have hsum3 : ∑ᶠ T ∈ (· ⊔ G.subgraphOfAdj (K.adj_sub hKuw)) '' famK (K.deleteVerts {w}) (insert u X), T.verts.ncard =
      RK (K.deleteVerts {w}) (insert u X) + NK (K.deleteVerts {w}) (insert u X) := by
    rw [finsum_mem_image inj]
    unfold RK NK
    rw [← finsum_one, ← finsum_mem_add_distrib (Set.toFinite _)]
    exact finsum_mem_congr rfl hverts
  obtain ⟨c1, c2⟩ := F2_count (G := G) w X hX
  have E1 := fam_eq K u w hKuw hleaf X hX
  have E2 := fam_eq_w K u w hKuw hleaf X hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NK
    rw [E1, Set.ncard_union_eq d3, Set.ncard_union_eq d12, inj.ncard_image, c1]
  · unfold NK
    rw [E2, Set.ncard_union_eq d23, inj.ncard_image, c1]
  · unfold RK
    rw [E1, finsum_mem_union d3 (Set.toFinite _) (Set.toFinite _),
      finsum_mem_union d12 (Set.toFinite _) (Set.toFinite _), c2]
    unfold RK at hsum3
    rw [hsum3]
  · unfold RK
    rw [E2, finsum_mem_union d23 (Set.toFinite _) (Set.toFinite _), c2]
    unfold RK at hsum3
    rw [hsum3]

end count

section path

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- The induced subgraph on `W`. -/
abbrev Kt (W : Set V) : G.Subgraph := (⊤ : G.Subgraph).induce W

lemma induce_delete (W : Set V) (q : V) :
    (Kt G W).deleteVerts {q} = Kt G (W \ {q}) := by
  refine Subgraph.ext rfl ?_
  funext a b
  apply propext
  constructor
  · rintro ⟨ha, hb, _, _, h⟩
    exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, ha.1, hb.1, h⟩

def eV (p : ℕ → V) (α : V) (a : ℕ) : V := if a = 0 then α else p (a - 1)

variable (W : ℕ → Set V) (p : ℕ → V) (α : V) (n : ℕ)
  (hstep : ∀ a < n, W (a + 1) = insert (p a) (W a))
  (hfresh : ∀ a < n, p a ∉ W a) (hα : α ∈ W 0)
  (hadj : ∀ a < n, G.Adj (eV p α a) (p a))
  (hleaf : ∀ a < n, ∀ y ∈ W (a + 1), G.Adj (p a) y → y = eV p α a)

include hstep in
lemma W_mono : ∀ a ≤ n, W 0 ⊆ W a := by
  intro a
  induction a with
  | zero => intro _; exact le_refl _
  | succ a ih =>
    intro ha
    rw [hstep a (by omega)]
    exact (ih (by omega)).trans (Set.subset_insert _ _)

include hstep hα in
lemma eV_mem : ∀ a ≤ n, eV p α a ∈ W a := by
  intro a ha
  rcases a with _ | a
  · exact hα
  · show (if a + 1 = 0 then α else p (a + 1 - 1)) ∈ W (a + 1)
    rw [if_neg (by omega), Nat.add_sub_cancel, hstep a (by omega)]
    exact Set.mem_insert _ _

include hstep hfresh hα hadj hleaf in
theorem path_rec (X : Set V) (hX : X ⊆ W 0) : ∀ a ≤ n,
    NK (Kt G (W a)) X = NK (Kt G (W 0)) X + a * NK (Kt G (W 0)) (insert α X) +
      (if X = ∅ then (a + 1).choose 2 else 0) ∧
    NK (Kt G (W a)) (insert (eV p α a) X) = NK (Kt G (W 0)) (insert α X) +
      (if X = ∅ then a else 0) ∧
    RK (Kt G (W a)) X = RK (Kt G (W 0)) X + a * RK (Kt G (W 0)) (insert α X) +
      (a + 1).choose 2 * NK (Kt G (W 0)) (insert α X) +
      (if X = ∅ then (a + 2).choose 3 else 0) ∧
    RK (Kt G (W a)) (insert (eV p α a) X) = RK (Kt G (W 0)) (insert α X) +
      a * NK (Kt G (W 0)) (insert α X) + (if X = ∅ then (a + 1).choose 2 else 0) := by
  intro a
  induction a with
  | zero =>
    intro _
    have e0 : eV p α 0 = α := if_pos rfl
    rw [e0]
    split_ifs <;> simp
  | succ a ih =>
    intro ha
    obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
    have han : a < n := by omega
    have hK : (Kt G (W (a + 1))).Adj (eV p α a) (p a) :=
      ⟨by rw [hstep a han]; exact Set.mem_insert_of_mem _ (eV_mem W p α n hstep hα a (by omega)),
        by rw [hstep a han]; exact Set.mem_insert _ _, hadj a han⟩
    have hL : ∀ y, (Kt G (W (a + 1))).Adj (p a) y → y = eV p α a :=
      fun y hy => hleaf a han y hy.2.1 hy.2.2
    have hpX : p a ∉ X := fun h => hfresh a han (W_mono W p n hstep a (by omega) (hX h))
    have hdel : (Kt G (W (a + 1))).deleteVerts {p a} = Kt G (W a) := by
      rw [induce_delete, hstep a han, Set.insert_diff_self_of_notMem (hfresh a han)]
    obtain ⟨c1, c2, c3, c4⟩ := counts_leaf (Kt G (W (a + 1))) (eV p α a) (p a) hK hL X hpX
    rw [hdel] at c1 c2 c3 c4
    have e1 : eV p α (a + 1) = p a := by
      show (if a + 1 = 0 then α else p (a + 1 - 1)) = p a
      rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [e1, c1, c2, c3, c4, i1, i2, i3, i4]
    have hc2 : (a + 1 + 1).choose 2 = (a + 1).choose 2 + (a + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hc3 : (a + 1 + 2).choose 3 = (a + 2).choose 3 + (a + 1 + 1).choose 2 := by
      rw [show a + 1 + 2 = (a + 2) + 1 by ring, Nat.choose_succ_succ]; ring
    split_ifs
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc2]; ring
      · ring
      · rw [hc3, hc2]; ring
      · rw [hc2]; ring
    · refine ⟨?_, ?_, ?_, ?_⟩
      · ring
      · ring
      · rw [hc2]; ring
      · ring

end path

section transfer

variable {α β : Type*} [Finite α] [Finite β] {A : SimpleGraph α} {B : SimpleGraph β} (f : A ↪g B)

lemma map_tree_iff (S : A.Subgraph) : IsSubtree (S.map f.toHom) ↔ IsSubtree S :=
  (Iso.isTree_iff (Copy.isoSubgraphMap f.toCopy S)).symm

lemma emb_inj : Function.Injective f.toHom := f.injective

lemma comap_map_emb (S : A.Subgraph) : (S.map f.toHom).comap f.toHom = S := by
  refine Subgraph.ext ?_ ?_
  · ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← emb_inj f hxy]; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  · funext a b
    apply propext
    constructor
    · rintro ⟨_, a', b', h, ha, hb⟩
      rw [← emb_inj f ha, ← emb_inj f hb]; exact h
    · intro h; exact ⟨S.adj_sub h, a, b, h, rfl, rfl⟩

lemma map_emb_injective : Function.Injective (Subgraph.map f.toHom) := by
  intro S S' h
  rw [← comap_map_emb f S, ← comap_map_emb f S', h]

lemma transfer_fam (X : Set α) :
    famK (Kt B (Set.range f)) (f '' X) =
      (Subgraph.map f.toHom) '' {S | IsSubtree S ∧ X ⊆ S.verts} := by
  ext T
  constructor
  · rintro ⟨hT, hle, hX⟩
    have hv : T.verts ⊆ Set.range f := hle.1
    have hT_eq : T = (T.comap f.toHom).map f.toHom := by
      refine Subgraph.ext ?_ ?_
      · ext y
        constructor
        · intro hy
          obtain ⟨x, rfl⟩ := hv hy
          exact ⟨x, hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      · funext a b
        apply propext
        constructor
        · intro h
          obtain ⟨x, rfl⟩ := hv (T.edge_vert h)
          obtain ⟨y, rfl⟩ := hv (T.edge_vert h.symm)
          exact ⟨x, y, ⟨f.map_rel_iff.mp (T.adj_sub h), h⟩, rfl, rfl⟩
        · rintro ⟨x, y, ⟨_, h⟩, rfl, rfl⟩
          exact h
    refine ⟨T.comap f.toHom, ⟨?_, ?_⟩, hT_eq.symm⟩
    · rw [← map_tree_iff f, ← hT_eq]; exact hT
    · intro x hx
      exact hX ⟨x, hx, rfl⟩
  · rintro ⟨S, ⟨hS, hX⟩, rfl⟩
    refine ⟨(map_tree_iff f S).mpr hS, ⟨?_, ?_⟩, Set.image_mono hX⟩
    · rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ _ ⟨x, y, h, rfl, rfl⟩
      exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩, f.map_rel_iff.mpr (S.adj_sub h)⟩

lemma transfer_N (X : Set α) :
    NK (Kt B (Set.range f)) (f '' X) = numSubtreesContaining A X := by
  unfold NK numSubtreesContaining
  rw [transfer_fam, Set.ncard_image_of_injective _ (map_emb_injective f)]

lemma transfer_R (X : Set α) :
    RK (Kt B (Set.range f)) (f '' X) = totalOrderContaining A X := by
  unfold RK totalOrderContaining
  rw [transfer_fam, finsum_mem_image (map_emb_injective f).injOn]
  apply finsum_mem_congr rfl
  intro S _
  rw [Subgraph.map_verts, Set.ncard_image_of_injective _ (emb_inj f)]

lemma famK_univ {V : Type*} (G : SimpleGraph V) (X : Set V) :
    famK (Kt G Set.univ) X = {T | IsSubtree T ∧ X ⊆ T.verts} := by
  ext T
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨fun _ _ => trivial,
    fun _ _ h' => ⟨trivial, trivial, T.adj_sub h'⟩⟩, h.2⟩⟩

lemma univ_N {V : Type*} (G : SimpleGraph V) (X : Set V) :
    NK (Kt G Set.univ) X = numSubtreesContaining G X := by
  unfold NK numSubtreesContaining
  rw [famK_univ]

lemma univ_R {V : Type*} (G : SimpleGraph V) (X : Set V) :
    RK (Kt G Set.univ) X = totalOrderContaining G X := by
  unfold RK totalOrderContaining
  rw [famK_univ]

end transfer

end LeafHelp

namespace EQ2Help

open SimpleGraph LeafHelp

lemma pow_sum {α : Type*} [DecidableEq α] (t : ℕ) (s : Finset α) :
    (t + 1) ^ s.card = ∑ X ∈ s.powerset, t ^ X.card ∧
    ∑ X ∈ s.powerset, X.card * t ^ X.card = s.card * t * (t + 1) ^ (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.sum_powerset_insert ha,
      Finset.card_insert_of_notMem ha]
    have hc : ∀ X ∈ s.powerset, (insert a X).card = X.card + 1 := fun X hX =>
      Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hX h))
    have e1 : ∑ X ∈ s.powerset, t ^ (insert a X).card = t * ∑ X ∈ s.powerset, t ^ X.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun X hX => by rw [hc X hX, pow_succ, mul_comm])
    have e2 : ∑ X ∈ s.powerset, (insert a X).card * t ^ (insert a X).card =
        t * ∑ X ∈ s.powerset, X.card * t ^ X.card + t * ∑ X ∈ s.powerset, t ^ X.card := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun X hX => by rw [hc X hX]; ring)
    obtain ⟨i1, i2⟩ := ih
    rw [e1, e2, ← i1, i2]
    constructor
    · ring
    · rcases Nat.eq_zero_or_pos s.card with h | h
      · rw [h]; simp
      · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by omega⟩
        rw [hm]
        simp only [Nat.add_sub_cancel]
        ring

variable (t : ℕ+)

def memW (k : Fin 2) (a : ℕ) : HVertex t → Prop
  | Sum.inl _ => True
  | Sum.inr (l, i) => l.val < k.val ∨ (l = k ∧ i.val < a)

def W (k : Fin 2) (a : ℕ) : Set (HVertex t) := {x | memW t k a x}

def pk (k : Fin 2) (a : ℕ) : HVertex t := Sum.inr (k, ⟨a % t, Nat.mod_lt _ t.pos⟩)

def αk (k : Fin 2) : HVertex t := Sum.inl (attachVertex t k)

lemma hstep (k : Fin 2) : ∀ a < (t : ℕ), W t k (a + 1) = insert (pk t k a) (W t k a) := by
  intro a ha
  ext x
  rcases x with b | ⟨l, i⟩
  · simp [W, memW, pk]
  · simp only [W, memW, pk, Set.mem_insert_iff, Set.mem_setOf_eq, Sum.inr.injEq, Prod.mk.injEq,
      Fin.ext_iff, Nat.mod_eq_of_lt ha]
    constructor <;> intro h <;> omega

lemma hfresh (k : Fin 2) : ∀ a < (t : ℕ), pk t k a ∉ W t k a := by
  intro a ha h
  have h' : k.val < k.val ∨ (k = k ∧ a % t < a) := h
  rw [Nat.mod_eq_of_lt ha] at h'
  omega

lemma hα (k : Fin 2) : αk t k ∈ W t k 0 := trivial

lemma eV_zero (k : Fin 2) : eV (pk t k) (αk t k) 0 = αk t k := if_pos rfl

lemma eV_succ (k : Fin 2) (a : ℕ) : eV (pk t k) (αk t k) (a + 1) = pk t k a := by
  show (if a + 1 = 0 then _ else _) = _
  rw [if_neg (by omega), Nat.add_sub_cancel]

lemma hadj (k : Fin 2) : ∀ a < (t : ℕ), (H t).Adj (eV (pk t k) (αk t k) a) (pk t k a) := by
  intro a ha
  rcases a with _ | a
  · rw [eV_zero]
    show attachVertex t k = attachVertex t k ∧ 0 % (t : ℕ) = 0
    exact ⟨rfl, Nat.zero_mod _⟩
  · rw [eV_succ]
    show k = k ∧ (a % t + 1 = (a + 1) % t ∨ (a + 1) % t + 1 = a % t)
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a < (t : ℕ))]
    exact ⟨rfl, Or.inl rfl⟩

lemma hleaf (k : Fin 2) : ∀ a < (t : ℕ), ∀ y ∈ W t k (a + 1),
    (H t).Adj (pk t k a) y → y = eV (pk t k) (αk t k) a := by
  intro a ha y hy hadj
  rcases y with b | ⟨l, j⟩
  · have h : b = attachVertex t k ∧ a % (t : ℕ) = 0 := hadj
    rw [Nat.mod_eq_of_lt ha] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [eV_zero]
    rfl
  · have h : k = l ∧ (a % (t : ℕ) + 1 = j.val ∨ j.val + 1 = a % (t : ℕ)) := hadj
    have hy' : l.val < k.val ∨ (l = k ∧ j.val < a + 1) := hy
    rw [Nat.mod_eq_of_lt ha] at h
    obtain ⟨rfl, h⟩ := h
    have hj : j.val + 1 = a := by omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨j.val, hj.symm⟩
    rw [eV_succ]
    simp only [pk, Sum.inr.injEq, Prod.mk.injEq, true_and, Fin.ext_iff]
    rw [Nat.mod_eq_of_lt (by omega : a' < (t : ℕ))]
    omega


def emb : SimpleGraph.cycleGraph (8 * (t : ℕ)) ↪g H t where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

lemma W00 : W t 0 0 = Set.range (emb t) := by
  ext x
  rcases x with b | ⟨l, i⟩
  · exact ⟨fun _ => ⟨b, rfl⟩, fun _ => trivial⟩
  · constructor
    · intro h
      have h' : l.val < (0 : Fin 2).val ∨ (l = 0 ∧ i.val < 0) := h
      simp at h'
    · rintro ⟨c, hc⟩
      exact absurd hc Sum.inl_ne_inr

lemma W10 : W t 1 0 = W t 0 t := by
  ext x
  rcases x with b | ⟨l, i⟩
  · exact Iff.rfl
  · show (l.val < (1 : Fin 2).val ∨ (l = 1 ∧ i.val < 0)) ↔
      (l.val < (0 : Fin 2).val ∨ (l = 0 ∧ i.val < t))
    have := i.isLt
    have hl := l.isLt
    simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero]
    constructor <;> intro h <;> omega

lemma W1t : W t 1 t = Set.univ := by
  ext x
  rcases x with b | ⟨l, i⟩
  · exact ⟨fun _ => trivial, fun _ => trivial⟩
  · refine ⟨fun _ => trivial, fun _ => ?_⟩
    show l.val < (1 : Fin 2).val ∨ (l = 1 ∧ i.val < t)
    have := i.isLt
    have hl := l.isLt
    simp only [Fin.ext_iff, Fin.val_one, Fin.val_zero]
    omega

lemma inl_sub (k : Fin 2) (Z : Set (Fin (8 * (t : ℕ)))) : Sum.inl '' Z ⊆ W t k 0 := by
  rintro _ ⟨c, _, rfl⟩
  trivial

lemma Q_eq (Z : Finset (Fin (8 * (t : ℕ)))) :
    NK (Kt (H t) (W t 0 0)) (Sum.inl '' (Z : Set _)) = Q t Z := by
  rw [W00]
  exact transfer_N (emb t) (Z : Set _)

lemma S_eq (Z : Finset (Fin (8 * (t : ℕ)))) :
    RK (Kt (H t) (W t 0 0)) (Sum.inl '' (Z : Set _)) = S t Z := by
  rw [W00]
  exact transfer_R (emb t) (Z : Set _)

lemma ins (k : Fin 2) (Z : Finset (Fin (8 * (t : ℕ)))) :
    insert (αk t k) (Sum.inl '' (Z : Set (Fin (8 * (t : ℕ))))) =
      (Sum.inl '' ((insert (attachVertex t k) Z : Finset _) : Set _) : Set (HVertex t)) := by
  rw [Finset.coe_insert, Set.image_insert_eq]
  rfl

theorem main (Z : Finset (Fin (8 * (t : ℕ)))) :
    NK (Kt (H t) Set.univ) (Sum.inl '' (Z : Set _)) =
      Q t Z + t * Q t (insert (attachVertex t 0) Z) + t * Q t (insert (attachVertex t 1) Z) +
        t * t * Q t (insert (attachVertex t 0) (insert (attachVertex t 1) Z)) +
        (if (Sum.inl '' (Z : Set _) : Set (HVertex t)) = ∅ then 1 else 0) *
          (2 * ((t : ℕ) + 1).choose 2) ∧
    RK (Kt (H t) Set.univ) (Sum.inl '' (Z : Set _)) =
      S t Z + t * S t (insert (attachVertex t 0) Z) +
        ((t : ℕ) + 1).choose 2 * Q t (insert (attachVertex t 0) Z) +
        t * S t (insert (attachVertex t 1) Z) +
        ((t : ℕ) + 1).choose 2 * Q t (insert (attachVertex t 1) Z) +
        t * t * S t (insert (attachVertex t 0) (insert (attachVertex t 1) Z)) +
        2 * t * ((t : ℕ) + 1).choose 2 *
          Q t (insert (attachVertex t 0) (insert (attachVertex t 1) Z)) +
        (if (Sum.inl '' (Z : Set _) : Set (HVertex t)) = ∅ then 1 else 0) *
          (2 * ((t : ℕ) + 2).choose 3) := by
  have q0 := Q_eq t Z
  have q1 := Q_eq t (insert (attachVertex t 0) Z)
  have q2 := Q_eq t (insert (attachVertex t 1) Z)
  have q3 := Q_eq t (insert (attachVertex t 0) (insert (attachVertex t 1) Z))
  have t0 := S_eq t Z
  have t1 := S_eq t (insert (attachVertex t 0) Z)
  have t2 := S_eq t (insert (attachVertex t 1) Z)
  have t3 := S_eq t (insert (attachVertex t 0) (insert (attachVertex t 1) Z))
  rw [← ins] at q1 q2 t1 t2
  rw [← ins, ← ins] at q3 t3
  set X : Set (HVertex t) := Sum.inl '' (Z : Set _) with hXdef
  have s1 := path_rec (H t) (W t 1) (pk t 1) (αk t 1) t (hstep t 1) (hfresh t 1) (hα t 1)
    (hadj t 1) (hleaf t 1) X (inl_sub t 1 _) t le_rfl
  rw [W10, W1t] at s1
  have s0 := path_rec (H t) (W t 0) (pk t 0) (αk t 0) t (hstep t 0) (hfresh t 0) (hα t 0)
    (hadj t 0) (hleaf t 0) X (inl_sub t 0 _) t le_rfl
  have s0' := path_rec (H t) (W t 0) (pk t 0) (αk t 0) t (hstep t 0) (hfresh t 0) (hα t 0)
    (hadj t 0) (hleaf t 0) (insert (αk t 1) X) (by rw [hXdef, ins]; exact inl_sub t 0 _) t le_rfl
  obtain ⟨n1, -, r1, -⟩ := s1
  obtain ⟨n0, -, r0, -⟩ := s0
  obtain ⟨n0', -, r0', -⟩ := s0'
  have hne : insert (αk t 1) X ≠ ∅ := (Set.insert_nonempty _ _).ne_empty
  rw [if_neg hne] at n0' r0'
  rw [n1, r1, n0, r0, n0', r0', q0, q1, q2, q3, t0, t1, t2, t3]
  split_ifs <;> exact ⟨by ring, by ring⟩

lemma attach_ne : attachVertex t 0 ≠ attachVertex t 1 := by
  intro h
  have h' := congrArg Fin.val h
  simp [attachVertex] at h'

lemma sumU {M : Type*} [AddCommMonoid M] (F : Finset (Fin (8 * (t : ℕ))) → M) :
    ∑ X ∈ (U t).powerset, F X = F ∅ + F {attachVertex t 1} +
      (F {attachVertex t 0} + F {attachVertex t 0, attachVertex t 1}) := by
  have hne : attachVertex t 0 ∉ (insert (attachVertex t 1) (∅ : Finset (Fin (8 * (t : ℕ))))) := by
    rw [Finset.insert_empty, Finset.mem_singleton]; exact attach_ne t
  show ∑ X ∈ (insert (attachVertex t 0) (insert (attachVertex t 1)
    (∅ : Finset (Fin (8 * (t : ℕ)))))).powerset, F X = _
  rw [Finset.sum_powerset_insert hne,
    Finset.sum_powerset_insert (Finset.notMem_empty (attachVertex t 1)),
    Finset.sum_powerset_insert (Finset.notMem_empty (attachVertex t 1))]
  simp only [Finset.powerset_empty, Finset.sum_singleton]
  rfl

lemma numSub_eq {V : Type*} (G : SimpleGraph V) : numSubtrees G = NK (Kt G Set.univ) ∅ := by
  rw [univ_N]
  unfold numSubtrees numSubtreesContaining
  simp

lemma totSub_eq {V : Type*} (G : SimpleGraph V) : totalOrder G = RK (Kt G Set.univ) ∅ := by
  rw [univ_R]
  unfold totalOrder totalOrderContaining
  simp

lemma hC : ((t : ℕ) + 1).choose 2 * 2 = ((t : ℕ) + 1) * t := by
  have := Nat.add_one_mul_choose_eq (t : ℕ) 1
  rw [Nat.choose_one_right] at this
  rw [this]

lemma hC3 : ((t : ℕ) + 2).choose 3 * 3 = ((t : ℕ) + 2) * ((t : ℕ) + 1).choose 2 := by
  have := Nat.add_one_mul_choose_eq ((t : ℕ) + 1) 2
  rw [this]

lemma eCq : ((((t : ℕ) + 1).choose 2 : ℕ) : ℚ) = ((t : ℚ) + 1) * t / 2 := by
  have h : ((((t : ℕ) + 1).choose 2 : ℕ) : ℚ) * 2 = ((t : ℚ) + 1) * t := by
    exact_mod_cast hC t
  linarith

lemma eC3q : ((((t : ℕ) + 2).choose 3 : ℕ) : ℚ) = ((t : ℚ) + 2) * ((t : ℚ) + 1) * t / 6 := by
  have h : ((((t : ℕ) + 2).choose 3 : ℕ) : ℚ) * 3 = ((t : ℚ) + 2) * (((t : ℕ) + 1).choose 2 : ℕ) := by
    exact_mod_cast hC3 t
  rw [eCq] at h
  linarith

end EQ2Help

namespace CycHelp

open SimpleGraph

lemma pathGraph_isTree (m : ℕ) : (pathGraph (m + 1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected m, ?_⟩
  let e : Fin m → (pathGraph (m + 1)).edgeSet := fun k =>
    ⟨s(k.castSucc, k.succ), by rw [mem_edgeSet, pathGraph_adj]; left; simp⟩
  have he : Function.Bijective e := by
    constructor
    · intro k k' h
      have h' := congrArg Subtype.val h
      simp only [e, Sym2.eq_iff] at h'
      rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ h1
      · have a := congrArg Fin.val h1
        have b := congrArg Fin.val h2
        simp at a b
        omega
    · rintro ⟨e', he'⟩
      induction e' using Sym2.ind with
      | h u v =>
        rw [mem_edgeSet, pathGraph_adj] at he'
        rcases he' with h | h
        · refine ⟨⟨u.val, by omega⟩, Subtype.ext ?_⟩
          show s(_, _) = s(u, v)
          rw [Sym2.eq_iff]
          left
          exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
        · refine ⟨⟨v.val, by omega⟩, Subtype.ext ?_⟩
          show s(_, _) = s(u, v)
          rw [Sym2.eq_iff]
          right
          exact ⟨Fin.ext rfl, Fin.ext (by simp; omega)⟩
  rw [← Nat.card_eq_of_bijective e he]
  simp

lemma sub_tree_eq {V : Type*} [Finite V] {G : SimpleGraph V} (T1 T2 : G.Subgraph)
    (h1 : IsSubtree T1) (h2 : IsSubtree T2) (hle : T1 ≤ T2) (hv : T2.verts ⊆ T1.verts) :
    T1 = T2 := by
  have hV : T1.verts = T2.verts := le_antisymm hle.1 hv
  have c1 := ((LeafHelp.isSubtree_iff_card T1).mp h1).2
  have c2 := ((LeafHelp.isSubtree_iff_card T2).mp h2).2
  have hE : T1.edgeSet = T2.edgeSet :=
    Set.eq_of_subset_of_ncard_le (Subgraph.edgeSet_mono hle) (by rw [hV] at c1; omega)
      (Set.toFinite _)
  refine Subgraph.ext hV ?_
  funext a b
  apply propext
  rw [← Subgraph.mem_edgeSet, ← Subgraph.mem_edgeSet, hE]

section arc

open Fin.CommRing Fin.NatCast

variable {n : ℕ} [NeZero n]

lemma one_val (hn2 : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma val_sub_one_iff (hn2 : 2 ≤ n) (a b : Fin n) : (b - a).val = 1 ↔ b = a + 1 := by
  constructor
  · intro h
    have : b - a = 1 := Fin.ext (by rw [h, one_val hn2])
    rw [← this]; ring
  · rintro rfl
    rw [add_sub_cancel_left, one_val hn2]

lemma cyc_adj_iff (hn2 : 2 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
  rw [cycleGraph_adj', val_sub_one_iff hn2 b a, val_sub_one_iff hn2 a b, or_comm]

lemma natCast_val (k : ℕ) (hk : k < n) : ((k : Fin n)).val = k := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]

lemma natCast_inj (k k' : ℕ) (hk : k < n) (hk' : k' < n) (h : (k : Fin n) = (k' : Fin n)) :
    k = k' := by
  have := congrArg Fin.val h
  rwa [natCast_val k hk, natCast_val k' hk'] at this

def arcHom (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) : pathGraph L →g cycleGraph n where
  toFun k := s + ((k : ℕ) : Fin n)
  map_rel' := by
    intro a b h
    rw [pathGraph_adj] at h
    rw [cyc_adj_iff hn2]
    show s + ((b : ℕ) : Fin n) = s + ((a : ℕ) : Fin n) + 1 ∨
      s + ((a : ℕ) : Fin n) = s + ((b : ℕ) : Fin n) + 1
    rcases h with h | h
    · left; rw [← h, Nat.cast_succ]; ring
    · right; rw [← h, Nat.cast_succ]; ring

lemma arcHom_apply (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (k : Fin L) :
    arcHom hn2 s L k = s + ((k : ℕ) : Fin n) := rfl

lemma arcHom_inj (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (hL : L ≤ n) :
    Function.Injective (arcHom hn2 s L) := by
  intro a b h
  rw [arcHom_apply, arcHom_apply] at h
  have := add_left_cancel h
  exact Fin.ext (natCast_inj _ _ (by omega) (by omega) this)

def arc (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) : (cycleGraph n).Subgraph :=
  (⊤ : (pathGraph L).Subgraph).map (arcHom hn2 s L)

lemma arc_verts (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) :
    (arc hn2 s L).verts = Set.range (arcHom hn2 s L) := by
  simp [arc]

lemma mem_arc (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (hL : L ≤ n) (y : Fin n) :
    y ∈ (arc hn2 s L).verts ↔ (y - s).val < L := by
  rw [arc_verts]
  constructor
  · rintro ⟨k, rfl⟩
    rw [arcHom_apply, add_sub_cancel_left, natCast_val _ (by omega)]
    exact k.isLt
  · intro h
    refine ⟨⟨(y - s).val, h⟩, ?_⟩
    rw [arcHom_apply]
    show s + (((y - s).val : ℕ) : Fin n) = y
    rw [Fin.cast_val_eq_self]; ring

lemma arc_adj (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (a b : Fin n) :
    (arc hn2 s L).Adj a b ↔ ∃ k : ℕ, k + 1 < L ∧
      ((a = s + (k : Fin n) ∧ b = s + (k : Fin n) + 1) ∨
        (b = s + (k : Fin n) ∧ a = s + (k : Fin n) + 1)) := by
  rw [arc, Subgraph.map_adj]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    rw [Subgraph.top_adj, pathGraph_adj] at huv
    rw [arcHom_apply, arcHom_apply]
    rcases huv with h | h
    · exact ⟨u.val, by omega, Or.inl ⟨rfl, by rw [← h, Nat.cast_succ]; ring⟩⟩
    · exact ⟨v.val, by omega, Or.inr ⟨rfl, by rw [← h, Nat.cast_succ]; ring⟩⟩
  · rintro ⟨k, hk, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · refine ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, ?_, rfl, ?_⟩
      · rw [Subgraph.top_adj, pathGraph_adj]; left; rfl
      · rw [arcHom_apply]; push_cast; ring
    · refine ⟨⟨k + 1, hk⟩, ⟨k, by omega⟩, ?_, ?_, rfl⟩
      · rw [Subgraph.top_adj, pathGraph_adj]; right; rfl
      · rw [arcHom_apply]; push_cast; ring

lemma arc_tree (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (hL1 : 1 ≤ L) (hL : L ≤ n) :
    IsSubtree (arc hn2 s L) := by
  unfold IsSubtree
  have iso := Copy.isoSubgraphMap ((arcHom hn2 s L).toCopy (arcHom_inj hn2 s L hL))
    (⊤ : (pathGraph L).Subgraph)
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  exact (iso.isTree_iff).mp ((Subgraph.topIso).isTree_iff.mpr (pathGraph_isTree m))

lemma arc_ncard (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (hL : L ≤ n) :
    (arc hn2 s L).verts.ncard = L := by
  rw [arc_verts, Set.ncard_range_of_injective (arcHom_inj hn2 s L hL)]
  simp

lemma arc_not_adj (hn3 : 3 ≤ n) (s : Fin n) (L : ℕ) (hL : L ≤ n) :
    ¬ (arc (by omega) s L).Adj (s - 1) s := by
  rw [arc_adj]
  rintro ⟨k, hk, (⟨_, h2⟩ | ⟨h1, h2⟩)⟩
  · have e : ((k + 1 : ℕ) : Fin n) = 0 := by push_cast; linear_combination -h2
    have := congrArg Fin.val e
    rw [natCast_val _ (by omega), Fin.val_zero] at this
    omega
  · have ek : ((k : ℕ) : Fin n) = 0 := by linear_combination -h1
    have hk0 : k = 0 := by
      have := congrArg Fin.val ek
      rwa [natCast_val _ (by omega), Fin.val_zero] at this
    subst hk0
    have e2 : ((2 : ℕ) : Fin n) = 0 := by push_cast at h2 ⊢; linear_combination -h2
    have := congrArg Fin.val e2
    rw [natCast_val _ (by omega), Fin.val_zero] at this
    omega

lemma arc_inj (hn3 : 3 ≤ n) (s s' : Fin n) (L L' : ℕ) (hL : L ≤ n) (hL' : L' ≤ n)
    (h1 : 1 ≤ L) (h : arc (by omega) s L = arc (by omega) s' L') : s = s' ∧ L = L' := by
  have eL : L = L' := by
    have := congrArg (fun T => T.verts.ncard) h
    rwa [arc_ncard _ _ _ hL, arc_ncard _ _ _ hL'] at this
  subst eL
  refine ⟨?_, rfl⟩
  by_contra hne
  have hs : s ∈ (arc (by omega) s' L).verts := by
    rw [← h, mem_arc _ _ _ hL, sub_self, Fin.val_zero]; omega
  rw [mem_arc _ _ _ hL] at hs
  have hk0 : (s - s').val ≠ 0 := by
    intro h0
    apply hne
    have : s - s' = 0 := Fin.ext (by rw [h0, Fin.val_zero])
    rw [← sub_eq_zero]; exact this
  have es : s = s' + (((s - s').val : ℕ) : Fin n) := by rw [Fin.cast_val_eq_self]; ring
  have hadj : (arc (by omega) s' L).Adj (s - 1) s := by
    rw [arc_adj]
    refine ⟨(s - s').val - 1, by omega, Or.inl ⟨?_, ?_⟩⟩
    · conv_lhs => rw [es]
      rw [Nat.cast_sub (by omega : 1 ≤ (s - s').val)]; push_cast; ring
    · conv_lhs => rw [es]
      rw [Nat.cast_sub (by omega : 1 ≤ (s - s').val)]; push_cast; ring
  rw [← h] at hadj
  exact arc_not_adj hn3 s L hL hadj

lemma boundary (hn2 : 2 ≤ n) (s : Fin n) (L : ℕ) (hL1 : 1 ≤ L) (hLn : L < n) (a c : Fin n)
    (hG : (cycleGraph n).Adj a c) (ha : (a - s).val < L) (hc : ¬ (c - s).val < L) :
    (a = s + ((L - 1 : ℕ) : Fin n) ∧ c = a + 1) ∨ (a = s ∧ c = a - 1) := by
  rw [cyc_adj_iff hn2] at hG
  have recon : a = s + (((a - s).val : ℕ) : Fin n) := by rw [Fin.cast_val_eq_self]; ring
  rcases hG with h | h
  · left
    have e : c - s = (a - s) + 1 := by rw [h]; ring
    have hv : (c - s).val = (a - s).val + 1 := by
      rw [e, Fin.val_add, one_val hn2, Nat.mod_eq_of_lt (by omega)]
    have hα : (a - s).val = L - 1 := by omega
    exact ⟨by rw [recon, hα], h⟩
  · right
    have e : a - s = (c - s) + 1 := by rw [h]; ring
    have hcv := (c - s).isLt
    have hcn : (c - s).val = n - 1 := by
      by_contra hne
      have hv : (a - s).val = (c - s).val + 1 := by
        rw [e, Fin.val_add, one_val hn2, Nat.mod_eq_of_lt (by omega)]
      omega
    have hα : (a - s).val = 0 := by
      rw [e, Fin.val_add, one_val hn2, hcn, Nat.sub_add_cancel (by omega), Nat.mod_self]
    refine ⟨by rw [recon, hα]; simp, by rw [h]; ring⟩

theorem arc_char (hn3 : 3 ≤ n) (T : (cycleGraph n).Subgraph) (hT : IsSubtree T) (x : Fin n)
    (hx : x ∈ T.verts) :
    ∃ i j : ℕ, i + j + 1 ≤ n ∧ T = arc (by omega) (x - (i : Fin n)) (i + j + 1) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let P : ℕ → Prop := fun j => ∀ l < j, T.Adj (x + (l : Fin n)) (x + ((l + 1 : ℕ) : Fin n))
  let P' : ℕ → Prop := fun i => ∀ l < i, T.Adj (x - (l : Fin n)) (x - ((l + 1 : ℕ) : Fin n))
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P (n - 1) := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.findGreatest_spec (P := P) (Nat.zero_le _)
    (fun l hl => absurd hl (Nat.not_lt_zero _))
  have hjle : j ≤ n - 1 := hj ▸ Nat.findGreatest_le _
  have hjmax : ∀ k, j < k → k ≤ n - 1 → ¬ P k := fun k h1 h2 =>
    Nat.findGreatest_is_greatest (hj ▸ h1) h2
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest P' (n - 1 - j) := ⟨_, rfl⟩
  have hPi : P' i := hi ▸ Nat.findGreatest_spec (P := P') (Nat.zero_le _)
    (fun l hl => absurd hl (Nat.not_lt_zero _))
  have hile : i ≤ n - 1 - j := hi ▸ Nat.findGreatest_le _
  have himax : ∀ k, i < k → k ≤ n - 1 - j → ¬ P' k := fun k h1 h2 =>
    Nat.findGreatest_is_greatest (hi ▸ h1) h2
  have hL : i + j + 1 ≤ n := by omega
  refine ⟨i, j, hL, ?_⟩
  have fwd : ∀ m ≤ j, x + (m : Fin n) ∈ T.verts := by
    intro m hm
    rcases m with _ | m
    · simpa using hx
    · exact T.edge_vert (hPj m (by omega)).symm
  have bwd : ∀ m ≤ i, x - (m : Fin n) ∈ T.verts := by
    intro m hm
    rcases m with _ | m
    · simpa using hx
    · exact T.edge_vert (hPi m (by omega)).symm
  have hle : arc hn2 (x - (i : Fin n)) (i + j + 1) ≤ T := by
    constructor
    · intro y hy
      rw [arc_verts] at hy
      obtain ⟨⟨k, hk⟩, rfl⟩ := hy
      rw [arcHom_apply]
      show x - (i : Fin n) + (k : Fin n) ∈ T.verts
      rcases le_total k i with h | h
      · obtain ⟨m, rfl⟩ : ∃ m, i = k + m := ⟨i - k, by omega⟩
        have e : x - ((k + m : ℕ) : Fin n) + (k : Fin n) = x - (m : Fin n) := by push_cast; ring
        rw [e]; exact bwd m (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
        have e : x - (i : Fin n) + ((i + m : ℕ) : Fin n) = x + (m : Fin n) := by push_cast; ring
        rw [e]; exact fwd m (by omega)
    · intro a b hab
      rw [arc_adj] at hab
      obtain ⟨k, hk, hab⟩ := hab
      have key : T.Adj (x - (i : Fin n) + (k : Fin n)) (x - (i : Fin n) + (k : Fin n) + 1) := by
        rcases lt_or_ge k i with h | h
        · obtain ⟨m, hm⟩ : ∃ m, i = k + 1 + m := ⟨i - k - 1, by omega⟩
          have e1 : x - (i : Fin n) + (k : Fin n) = x - ((m + 1 : ℕ) : Fin n) := by
            rw [hm]; push_cast; ring
          have e2 : x - (i : Fin n) + (k : Fin n) + 1 = x - (m : Fin n) := by
            rw [hm]; push_cast; ring
          rw [e2, e1]; exact (hPi m (by omega)).symm
        · obtain ⟨m, hm⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
          have e1 : x - (i : Fin n) + (k : Fin n) = x + (m : Fin n) := by
            rw [hm]; push_cast; ring
          have e2 : x - (i : Fin n) + (k : Fin n) + 1 = x + ((m + 1 : ℕ) : Fin n) := by
            rw [hm]; push_cast; ring
          rw [e2, e1]; exact hPj m (by omega)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact key.symm
  have hsub : T.verts ⊆ (arc hn2 (x - (i : Fin n)) (i + j + 1)).verts := by
    intro z hz
    by_contra hzA
    have hLn : i + j + 1 < n := by
      by_contra h
      apply hzA
      rw [mem_arc _ _ _ hL]
      have := (z - (x - (i : Fin n))).isLt
      omega
    obtain ⟨p⟩ := hT.connected.preconnected ⟨x, hx⟩ ⟨z, hz⟩
    have hxA : x ∈ (arc hn2 (x - (i : Fin n)) (i + j + 1)).verts := by
      rw [mem_arc _ _ _ hL, show x - (x - (i : Fin n)) = (i : Fin n) by ring,
        natCast_val _ (by omega)]
      omega
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart
      {v : T.verts | v.1 ∈ (arc hn2 (x - (i : Fin n)) (i + j + 1)).verts} hxA hzA
    have hadjT : T.Adj d.fst.1 d.snd.1 := d.adj
    have ha : (d.fst.1 - (x - (i : Fin n))).val < i + j + 1 := (mem_arc _ _ _ hL _).mp hd1
    have hc : ¬ (d.snd.1 - (x - (i : Fin n))).val < i + j + 1 :=
      fun h => hd2 ((mem_arc _ _ _ hL _).mpr h)
    rcases boundary hn2 _ _ (by omega) hLn _ _ (T.adj_sub hadjT) ha hc with ⟨ea, ec⟩ | ⟨ea, ec⟩
    · have ea' : d.fst.1 = x + (j : Fin n) := by
        rw [ea, show i + j + 1 - 1 = i + j by omega]; push_cast; ring
      have ec' : d.snd.1 = x + ((j + 1 : ℕ) : Fin n) := by rw [ec, ea']; push_cast; ring
      apply hjmax (j + 1) (by omega) (by omega)
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact hPj l hl
      · rw [hl, ← ea', ← ec']; exact hadjT
    · have ec' : d.snd.1 = x - ((i + 1 : ℕ) : Fin n) := by rw [ec, ea]; push_cast; ring
      apply himax (i + 1) (by omega) (by omega)
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
      · exact hPi l hl
      · rw [hl, ← ea, ← ec']; exact hadjT
  exact (sub_tree_eq _ _ (arc_tree hn2 _ _ (by omega) hL) hT hle hsub).symm

end arc

section count

open Fin.CommRing Fin.NatCast

/-- Pairs `(i, j)` with `i + j + 1 ≤ n`. -/
def D (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 + 1 ≤ n)

lemma mem_D (n : ℕ) (p : ℕ × ℕ) : p ∈ D n ↔ p.1 + p.2 + 1 ≤ n := by
  simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

def R (a b : ℕ) : Finset (ℕ × ℕ) := Finset.range a ×ˢ Finset.range b

lemma mem_R (a b : ℕ) (p : ℕ × ℕ) : p ∈ R a b ↔ p.1 < a ∧ p.2 < b := by
  simp [R]

lemma R_card (a b : ℕ) : (R a b).card = a * b := by simp [R]

lemma inner_sum (c b : ℕ) : 2 * ∑ j ∈ Finset.range b, (c + j + 1) = b * (2 * c + b + 1) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma R_sum (a b : ℕ) : 2 * ∑ p ∈ R a b, (p.1 + p.2 + 1) = a * b * (a + b) := by
  unfold R
  rw [Finset.sum_product]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, inner_sum]
    ring

lemma D_zero : D 0 = ∅ := by
  ext p; simp [mem_D]

lemma D_succ (n : ℕ) : D (n + 1) = D n ∪ Finset.HasAntidiagonal.antidiagonal n := by
  ext p
  rw [Finset.mem_union, mem_D, mem_D, Finset.HasAntidiagonal.mem_antidiagonal]
  omega

lemma D_disj (n : ℕ) : Disjoint (D n) (Finset.HasAntidiagonal.antidiagonal n) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  rw [mem_D] at h1
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at h2
  omega

lemma D_card_sum (n : ℕ) : 2 * (D n).card = n * (n + 1) ∧
    6 * ∑ p ∈ D n, (p.1 + p.2 + 1) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih =>
    have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (p.1 + p.2 + 1) = (n + 1) * (n + 1) := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp]),
        Finset.sum_const, Finset.Nat.card_antidiagonal, smul_eq_mul]
    rw [D_succ, Finset.card_union_of_disjoint (D_disj n), Finset.sum_union (D_disj n),
      Finset.Nat.card_antidiagonal, hs]
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [mul_add, h1]; ring
    · rw [mul_add, h2]; ring

variable {n : ℕ} [NeZero n]

lemma mem_arc_iff (hn2 : 2 ≤ n) (x y : Fin n) (i j : ℕ) (hL : i + j + 1 ≤ n) :
    y ∈ (arc hn2 (x - (i : Fin n)) (i + j + 1)).verts ↔
      ((y - x).val ≤ j ∨ n ≤ (y - x).val + i) := by
  rw [mem_arc _ _ _ hL]
  have e : y - (x - (i : Fin n)) = (y - x) + (i : Fin n) := by ring
  rw [e, Fin.val_add, natCast_val i (by omega)]
  have hδ := (y - x).isLt
  by_cases h : (y - x).val + i < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem count_x (hn3 : 3 ≤ n) (X : Set (Fin n)) (x : Fin n) (hx : x ∈ X)
    (q : ℕ × ℕ → Prop) [DecidablePred q]
    (hq : ∀ p ∈ D n,
      (X ⊆ (arc (by omega) (x - (p.1 : Fin n)) (p.1 + p.2 + 1)).verts ↔ q p)) :
    numSubtreesContaining (cycleGraph n) X = ((D n).filter q).card ∧
    totalOrderContaining (cycleGraph n) X = ∑ p ∈ (D n).filter q, (p.1 + p.2 + 1) := by
  have hn2 : 2 ≤ n := by omega
  let f : ℕ × ℕ → (cycleGraph n).Subgraph := fun p => arc hn2 (x - (p.1 : Fin n)) (p.1 + p.2 + 1)
  have hfam : {T : (cycleGraph n).Subgraph | IsSubtree T ∧ X ⊆ T.verts} =
      f '' ↑((D n).filter q) := by
    ext T
    constructor
    · rintro ⟨hT, hXT⟩
      obtain ⟨i, j, hij, rfl⟩ := arc_char hn3 T hT x (hXT hx)
      have hD : (i, j) ∈ D n := (mem_D n _).mpr hij
      exact ⟨(i, j), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hD, (hq _ hD).mp hXT⟩), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hD, hqp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hp' := (mem_D n p).mp hD
      exact ⟨arc_tree hn2 _ _ (by omega) hp', (hq p hD).mpr hqp⟩
  have hinj : Set.InjOn f ↑((D n).filter q) := by
    intro p hp p' hp' h
    have h1 := (mem_D n p).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    have h2 := (mem_D n p').mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
    obtain ⟨e1, e2⟩ := arc_inj hn3 _ _ _ _ h1 h2 (by omega) h
    have e3 : (p.1 : Fin n) = (p'.1 : Fin n) := sub_right_injective e1
    have e4 := natCast_inj _ _ (by omega) (by omega) e3
    exact Prod.ext e4 (by omega)
  constructor
  · unfold numSubtreesContaining
    rw [hfam, hinj.ncard_image, Set.ncard_coe_finset]
  · unfold totalOrderContaining
    rw [hfam, finsum_mem_image hinj, ← finsum_mem_coe_finset]
    apply finsum_mem_congr rfl
    intro p hp
    exact arc_ncard hn2 _ _ ((mem_D n p).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1)

theorem count_all (hn3 : 3 ≤ n) :
    numSubtreesContaining (cycleGraph n) ∅ = n * n ∧
    totalOrderContaining (cycleGraph n) ∅ = n * ∑ l ∈ Finset.range n, (l + 1) := by
  have hn2 : 2 ≤ n := by omega
  let f : Fin n × ℕ → (cycleGraph n).Subgraph := fun p => arc hn2 p.1 (p.2 + 1)
  have hfam : {T : (cycleGraph n).Subgraph | IsSubtree T ∧ ∅ ⊆ T.verts} =
      f '' ((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := by
    ext T
    constructor
    · rintro ⟨hT, -⟩
      obtain ⟨⟨x, hx⟩⟩ := hT.connected.nonempty
      obtain ⟨i, j, hij, rfl⟩ := arc_char hn3 T hT x hx
      refine ⟨(x - (i : Fin n), i + j), ?_, rfl⟩
      simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
        Set.mem_univ, Set.mem_Iio, true_and]
      omega
    · rintro ⟨p, hp, rfl⟩
      simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
        Set.mem_univ, Set.mem_Iio, true_and] at hp
      exact ⟨arc_tree hn2 _ _ (by omega) (by omega), Set.empty_subset _⟩
  have hinj : Set.InjOn f ((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := by
    intro p hp p' hp' h
    simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
      Set.mem_univ, Set.mem_Iio, true_and] at hp hp'
    obtain ⟨e1, e2⟩ := arc_inj hn3 _ _ _ _ (by omega) (by omega) (by omega) h
    exact Prod.ext e1 (by omega)
  constructor
  · unfold numSubtreesContaining
    rw [hfam, hinj.ncard_image, Set.ncard_coe_finset]
    simp
  · unfold totalOrderContaining
    rw [hfam, finsum_mem_image hinj]
    have : ∑ᶠ p ∈ ((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)), (f p).verts.ncard =
        ∑ᶠ p ∈ ((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)), (p.2 + 1) := by
      apply finsum_mem_congr rfl
      intro p hp
      simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod,
        Set.mem_univ, Set.mem_Iio, true_and] at hp
      exact arc_ncard hn2 _ _ (by omega)
    rw [this, finsum_mem_coe_finset, Finset.sum_product]
    simp

theorem count_one (hn3 : 3 ≤ n) (x : Fin n) :
    numSubtreesContaining (cycleGraph n) {x} = (D n).card ∧
    totalOrderContaining (cycleGraph n) {x} = ∑ p ∈ D n, (p.1 + p.2 + 1) := by
  have h := count_x hn3 {x} x rfl (fun _ => True) (by
    intro p hp
    rw [Set.singleton_subset_iff, mem_arc_iff _ _ _ _ _ ((mem_D n p).mp hp), sub_self,
      Fin.val_zero]
    simp)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial)] at h
  exact h

theorem count_two (hn3 : 3 ≤ n) (x y : Fin n) (δ a : ℕ) (hδ : (y - x).val = δ) (h1 : 1 ≤ δ)
    (ha : a + δ = n) :
    numSubtreesContaining (cycleGraph n) {x, y} + a * δ = (D n).card ∧
    2 * totalOrderContaining (cycleGraph n) {x, y} + a * δ * (a + δ) =
      2 * ∑ p ∈ D n, (p.1 + p.2 + 1) := by
  obtain ⟨c1, c2⟩ := count_x hn3 {x, y} x (Set.mem_insert _ _)
    (fun p => δ ≤ p.2 ∨ n ≤ δ + p.1) (by
      intro p hp
      have hp' := (mem_D n p).mp hp
      rw [Set.insert_subset_iff, Set.singleton_subset_iff, mem_arc_iff _ _ _ _ _ hp',
        mem_arc_iff _ _ _ _ _ hp', sub_self, Fin.val_zero, hδ]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨Or.inl (Nat.zero_le _), by omega⟩)
  have hcomp : (D n).filter (fun p => ¬ (δ ≤ p.2 ∨ n ≤ δ + p.1)) = R a δ := by
    ext p
    rw [Finset.mem_filter, mem_D, mem_R]
    omega
  have k1 := Finset.card_filter_add_card_filter_not (s := D n) (fun p => δ ≤ p.2 ∨ n ≤ δ + p.1)
  have k2 := Finset.sum_filter_add_sum_filter_not (D n) (fun p => δ ≤ p.2 ∨ n ≤ δ + p.1)
    (fun p => p.1 + p.2 + 1)
  rw [hcomp, R_card] at k1
  rw [hcomp] at k2
  have k3 := R_sum a δ
  constructor
  · rw [c1, ← k1]
  · rw [c2, ← k2]
    linarith [k3]

theorem count_three (hn3 : 3 ≤ n) (x y z : Fin n) (δ1 δ2 a1 a2 : ℕ) (hδ1 : (y - x).val = δ1)
    (hδ2 : (z - x).val = δ2) (h1 : 1 ≤ δ1) (h12 : δ1 ≤ δ2) (ha1 : a1 + δ1 = n)
    (ha2 : a2 + δ2 = n) :
    numSubtreesContaining (cycleGraph n) {x, y, z} + a1 * δ1 + a2 * δ2 = (D n).card + a2 * δ1 ∧
    2 * totalOrderContaining (cycleGraph n) {x, y, z} + a1 * δ1 * (a1 + δ1) +
      a2 * δ2 * (a2 + δ2) = 2 * ∑ p ∈ D n, (p.1 + p.2 + 1) + a2 * δ1 * (a2 + δ1) := by
  obtain ⟨c1, c2⟩ := count_x hn3 {x, y, z} x (Set.mem_insert _ _)
    (fun p => (δ1 ≤ p.2 ∨ n ≤ δ1 + p.1) ∧ (δ2 ≤ p.2 ∨ n ≤ δ2 + p.1)) (by
      intro p hp
      have hp' := (mem_D n p).mp hp
      rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
        mem_arc_iff _ _ _ _ _ hp', mem_arc_iff _ _ _ _ _ hp', mem_arc_iff _ _ _ _ _ hp',
        sub_self, Fin.val_zero, hδ1, hδ2]
      constructor
      · rintro ⟨-, ha, hb⟩; exact ⟨by omega, by omega⟩
      · intro h; exact ⟨Or.inl (Nat.zero_le _), by omega, by omega⟩)
  have hcomp : (D n).filter (fun p => ¬ ((δ1 ≤ p.2 ∨ n ≤ δ1 + p.1) ∧ (δ2 ≤ p.2 ∨ n ≤ δ2 + p.1))) =
      R a1 δ1 ∪ R a2 δ2 := by
    ext p
    rw [Finset.mem_filter, mem_D, Finset.mem_union, mem_R, mem_R]
    omega
  have hint : R a1 δ1 ∩ R a2 δ2 = R a2 δ1 := by
    ext p
    rw [Finset.mem_inter, mem_R, mem_R, mem_R]
    omega
  have k1 := Finset.card_filter_add_card_filter_not (s := D n)
    (fun p => (δ1 ≤ p.2 ∨ n ≤ δ1 + p.1) ∧ (δ2 ≤ p.2 ∨ n ≤ δ2 + p.1))
  have k2 := Finset.sum_filter_add_sum_filter_not (D n)
    (fun p => (δ1 ≤ p.2 ∨ n ≤ δ1 + p.1) ∧ (δ2 ≤ p.2 ∨ n ≤ δ2 + p.1)) (fun p => p.1 + p.2 + 1)
  rw [hcomp] at k1 k2
  have u1 := Finset.card_union_add_card_inter (R a1 δ1) (R a2 δ2)
  have u2 := Finset.sum_union_inter (s₁ := R a1 δ1) (s₂ := R a2 δ2) (f := fun p => p.1 + p.2 + 1)
  rw [hint, R_card, R_card, R_card] at u1
  rw [hint] at u2
  have r1 := R_sum a1 δ1
  have r2 := R_sum a2 δ2
  have r3 := R_sum a2 δ1
  constructor
  · rw [c1]; linarith
  · rw [c2]
    linarith

end count

end CycHelp


namespace CFHelp

open SimpleGraph LeafHelp

lemma vsub (t : ℕ+) (a b : Fin (8 * (t : ℕ))) (k : ℕ) (h : a.val = b.val + k)
    (hk : k < 8 * (t : ℕ)) : (a - b).val = k := by
  rw [Fin.val_sub, h, show 8 * (t : ℕ) - b.val + (b.val + k) = k + 8 * (t : ℕ) by
    have := b.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma val_a0 (t : ℕ+) : (attachVertex t 0).val = 0 := rfl
lemma val_a1 (t : ℕ+) : (attachVertex t 1).val = 2 * (t : ℕ) := rfl
lemma val_cT (t : ℕ+) : (cycleVertexT t).val = (t : ℕ) := rfl

theorem values (t : ℕ+) :
    ((Q t ∅ : ℕ) : ℚ) = 64 * (t : ℚ) ^ 2 ∧
    ((S t ∅ : ℕ) : ℚ) = 32 * (t : ℚ) ^ 2 * (8 * t + 1) ∧
    (∀ x, ((Q t {x} : ℕ) : ℚ) = 32 * (t : ℚ) ^ 2 + 4 * t) ∧
    (∀ x, ((S t {x} : ℕ) : ℚ) = (512 * (t : ℚ) ^ 3 + 96 * t ^ 2 + 4 * t) / 3) ∧
    ((Q t {attachVertex t 0, attachVertex t 1} : ℕ) : ℚ) = 20 * (t : ℚ) ^ 2 + 4 * t ∧
    ((S t {attachVertex t 0, attachVertex t 1} : ℕ) : ℚ) =
      (512 * (t : ℚ) ^ 3 + 96 * t ^ 2 + 4 * t) / 3 - 48 * t ^ 3 ∧
    ((Q t {attachVertex t 0, cycleVertexT t} : ℕ) : ℚ) = 25 * (t : ℚ) ^ 2 + 4 * t ∧
    ((S t {attachVertex t 0, cycleVertexT t} : ℕ) : ℚ) =
      (512 * (t : ℚ) ^ 3 + 96 * t ^ 2 + 4 * t) / 3 - 28 * t ^ 3 ∧
    ((Q t {attachVertex t 1, cycleVertexT t} : ℕ) : ℚ) = 25 * (t : ℚ) ^ 2 + 4 * t ∧
    ((S t {attachVertex t 1, cycleVertexT t} : ℕ) : ℚ) =
      (512 * (t : ℚ) ^ 3 + 96 * t ^ 2 + 4 * t) / 3 - 28 * t ^ 3 ∧
    ((Q t {attachVertex t 0, attachVertex t 1, cycleVertexT t} : ℕ) : ℚ) =
      19 * (t : ℚ) ^ 2 + 4 * t ∧
    ((S t {attachVertex t 0, attachVertex t 1, cycleVertexT t} : ℕ) : ℚ) =
      (512 * (t : ℚ) ^ 3 + 96 * t ^ 2 + 4 * t) / 3 - 55 * t ^ 3 := by
  haveI : NeZero (8 * (t : ℕ)) := ⟨by have := t.pos; omega⟩
  have tp := t.pos
  have hn3 : 3 ≤ 8 * (t : ℕ) := by omega
  obtain ⟨hDc, hDs⟩ := CycHelp.D_card_sum (8 * (t : ℕ))
  have hDc' : 2 * (((CycHelp.D (8 * (t : ℕ))).card : ℕ) : ℚ) = 8 * (t : ℚ) * (8 * t + 1) := by
    exact_mod_cast hDc
  have hDs' : 6 * ((∑ p ∈ CycHelp.D (8 * (t : ℕ)), (p.1 + p.2 + 1) : ℕ) : ℚ) =
      8 * (t : ℚ) * (8 * t + 1) * (2 * (8 * t) + 1) := by
    exact_mod_cast hDs
  obtain ⟨qE, sE⟩ := CycHelp.count_all hn3 (n := 8 * (t : ℕ))
  have hL := CycHelp.inner_sum 0 (8 * (t : ℕ))
  simp only [zero_add, mul_zero] at hL
  have hL' : 2 * ((∑ j ∈ Finset.range (8 * (t : ℕ)), (j + 1) : ℕ) : ℚ) = 8 * (t : ℚ) * (8 * t + 1) := by
    exact_mod_cast hL
  have d02 : (attachVertex t 1 - attachVertex t 0).val = 2 * (t : ℕ) :=
    vsub t _ _ _ (by rw [val_a0, val_a1]; ring) (by omega)
  have d0c : (cycleVertexT t - attachVertex t 0).val = (t : ℕ) :=
    vsub t _ _ _ (by rw [val_a0, val_cT]; ring) (by omega)
  have dc1 : (attachVertex t 1 - cycleVertexT t).val = (t : ℕ) :=
    vsub t _ _ _ (by rw [val_a1, val_cT]; ring) (by omega)
  unfold Q S
  simp only [Finset.coe_empty, Finset.coe_singleton, Finset.coe_insert]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qE]; push_cast; ring
  · rw [sE]; push_cast at hL' ⊢; linear_combination (4 * (t : ℚ)) * hL'
  · intro x
    rw [(CycHelp.count_one hn3 x).1]
    linear_combination hDc' / 2
  · intro x
    rw [(CycHelp.count_one hn3 x).2]
    linear_combination hDs' / 6
  · have h := (CycHelp.count_two hn3 _ _ (2 * (t : ℕ)) (6 * (t : ℕ)) d02 (by omega) (by omega)).1
    have h' : ((numSubtreesContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, attachVertex t 1} : ℕ) : ℚ) + 6 * (t : ℚ) * (2 * t) =
        (((CycHelp.D (8 * (t : ℕ))).card : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' + hDc' / 2
  · have h := (CycHelp.count_two hn3 _ _ (2 * (t : ℕ)) (6 * (t : ℕ)) d02 (by omega) (by omega)).2
    have h' : 2 * ((totalOrderContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, attachVertex t 1} : ℕ) : ℚ) + 6 * (t : ℚ) * (2 * t) * (6 * t + 2 * t) =
        2 * ((∑ p ∈ CycHelp.D (8 * (t : ℕ)), (p.1 + p.2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' / 2 + hDs' / 6
  · have h := (CycHelp.count_two hn3 _ _ (t : ℕ) (7 * (t : ℕ)) d0c (by omega) (by omega)).1
    have h' : ((numSubtreesContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, cycleVertexT t} : ℕ) : ℚ) + 7 * (t : ℚ) * t =
        (((CycHelp.D (8 * (t : ℕ))).card : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' + hDc' / 2
  · have h := (CycHelp.count_two hn3 _ _ (t : ℕ) (7 * (t : ℕ)) d0c (by omega) (by omega)).2
    have h' : 2 * ((totalOrderContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, cycleVertexT t} : ℕ) : ℚ) + 7 * (t : ℚ) * t * (7 * t + t) =
        2 * ((∑ p ∈ CycHelp.D (8 * (t : ℕ)), (p.1 + p.2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' / 2 + hDs' / 6
  · rw [Set.pair_comm]
    have h := (CycHelp.count_two hn3 _ _ (t : ℕ) (7 * (t : ℕ)) dc1 (by omega) (by omega)).1
    have h' : ((numSubtreesContaining (cycleGraph (8 * (t : ℕ)))
        {cycleVertexT t, attachVertex t 1} : ℕ) : ℚ) + 7 * (t : ℚ) * t =
        (((CycHelp.D (8 * (t : ℕ))).card : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' + hDc' / 2
  · rw [Set.pair_comm]
    have h := (CycHelp.count_two hn3 _ _ (t : ℕ) (7 * (t : ℕ)) dc1 (by omega) (by omega)).2
    have h' : 2 * ((totalOrderContaining (cycleGraph (8 * (t : ℕ)))
        {cycleVertexT t, attachVertex t 1} : ℕ) : ℚ) + 7 * (t : ℚ) * t * (7 * t + t) =
        2 * ((∑ p ∈ CycHelp.D (8 * (t : ℕ)), (p.1 + p.2 + 1) : ℕ) : ℚ) := by exact_mod_cast h
    linear_combination h' / 2 + hDs' / 6
  · rw [Set.pair_comm (attachVertex t 1)]
    have h := (CycHelp.count_three hn3 _ _ _ (t : ℕ) (2 * (t : ℕ)) (7 * (t : ℕ)) (6 * (t : ℕ))
      d0c d02 (by omega) (by omega) (by omega) (by omega)).1
    have h' : ((numSubtreesContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, cycleVertexT t, attachVertex t 1} : ℕ) : ℚ) + 7 * (t : ℚ) * t +
        6 * t * (2 * t) = (((CycHelp.D (8 * (t : ℕ))).card : ℕ) : ℚ) + 6 * t * t := by
      exact_mod_cast h
    linear_combination h' + hDc' / 2
  · rw [Set.pair_comm (attachVertex t 1)]
    have h := (CycHelp.count_three hn3 _ _ _ (t : ℕ) (2 * (t : ℕ)) (7 * (t : ℕ)) (6 * (t : ℕ))
      d0c d02 (by omega) (by omega) (by omega) (by omega)).2
    have h' : 2 * ((totalOrderContaining (cycleGraph (8 * (t : ℕ)))
        {attachVertex t 0, cycleVertexT t, attachVertex t 1} : ℕ) : ℚ) +
        7 * (t : ℚ) * t * (7 * t + t) + 6 * t * (2 * t) * (6 * t + 2 * t) =
        2 * ((∑ p ∈ CycHelp.D (8 * (t : ℕ)), (p.1 + p.2 + 1) : ℕ) : ℚ) +
          6 * t * t * (6 * t + t) := by
      exact_mod_cast h
    linear_combination h' / 2 + hDs' / 6

end CFHelp

theorem solution (t : ℕ+) :
    numSubtrees (H t) =
      Q t ∅ + 2 * (t : ℕ) * Q t {attachVertex t 0} + (t : ℕ) ^ 2 * Q t (U t) +
        (t : ℕ) * ((t : ℕ) + 1) ∧
    numSubtrees (H t) = 20 * (t : ℕ) ^ 4 + 68 * (t : ℕ) ^ 3 + 73 * (t : ℕ) ^ 2 + (t : ℕ) ∧
    3 * totalOrder (H t) =
      428 * (t : ℕ) ^ 5 + 1288 * (t : ℕ) ^ 4 + 1085 * (t : ℕ) ^ 3 + 119 * (t : ℕ) ^ 2 + 2 * (t : ℕ) ∧
    numSubtreesContaining (H t) {vH t} =
      19 * (t : ℕ) ^ 4 + 54 * (t : ℕ) ^ 3 + 40 * (t : ℕ) ^ 2 + 4 * (t : ℕ) ∧
    3 * totalOrderContaining (H t) {vH t} =
      404 * (t : ℕ) ^ 5 + 1096 * (t : ℕ) ^ 4 + 807 * (t : ℕ) ^ 3 + 116 * (t : ℕ) ^ 2 + 4 * (t : ℕ) := by
  obtain ⟨vQ0, vS0, vQ1, vS1, vQ01, vS01, vQ0c, vS0c, vQ1c, vS1c, vQ01c, vS01c⟩ := CFHelp.values t
  haveI : NeZero (8 * (t : ℕ)) := ⟨by have := t.pos; omega⟩
  have hn3 : 3 ≤ 8 * (t : ℕ) := by have := t.pos; omega
  have m0 := EQ2Help.main t ∅
  rw [Finset.coe_empty, Set.image_empty, if_pos rfl] at m0
  simp only [Finset.insert_empty] at m0
  have m1 := EQ2Help.main t {cycleVertexT t}
  rw [Finset.coe_singleton, Set.image_singleton, if_neg (Set.singleton_ne_empty _)] at m1
  have eC := EQ2Help.eCq t
  have eC3 := EQ2Help.eC3q t
  have hQ1 : ∀ x, Q t {x} = (CycHelp.D (8 * (t : ℕ))).card := fun x => by
    unfold Q; rw [Finset.coe_singleton]; exact (CycHelp.count_one hn3 x).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hU : Q t (U t) = Q t {attachVertex t 0, attachVertex t 1} := rfl
    rw [EQ2Help.numSub_eq, m0.1, hQ1, hQ1, hU]
    have hC := EQ2Help.hC t
    ring_nf
    ring_nf at hC
    linarith
  · have : ((numSubtrees (H t) : ℕ) : ℚ) =
        20 * (t : ℚ) ^ 4 + 68 * (t : ℚ) ^ 3 + 73 * (t : ℚ) ^ 2 + (t : ℚ) := by
      rw [EQ2Help.numSub_eq, m0.1]
      push_cast
      rw [vQ0, vQ1, vQ1, vQ01, eC]
      ring
    exact_mod_cast this
  · have : (3 * (totalOrder (H t) : ℕ) : ℚ) =
        428 * (t : ℚ) ^ 5 + 1288 * (t : ℚ) ^ 4 + 1085 * (t : ℚ) ^ 3 + 119 * (t : ℚ) ^ 2 +
          2 * (t : ℚ) := by
      rw [EQ2Help.totSub_eq, m0.2]
      push_cast
      rw [vQ1, vQ1, vQ01, vS0, vS1, vS1, vS01, eC, eC3]
      ring
    exact_mod_cast this
  · have : ((numSubtreesContaining (H t) {vH t} : ℕ) : ℚ) =
        19 * (t : ℚ) ^ 4 + 54 * (t : ℚ) ^ 3 + 40 * (t : ℚ) ^ 2 + 4 * (t : ℚ) := by
      rw [← LeafHelp.univ_N]
      show ((LeafHelp.NK _ {Sum.inl (cycleVertexT t)} : ℕ) : ℚ) = _
      rw [m1.1]
      push_cast
      rw [vQ1, vQ0c, vQ1c, vQ01c, eC]
      ring
    exact_mod_cast this
  · have : (3 * (totalOrderContaining (H t) {vH t} : ℕ) : ℚ) =
        404 * (t : ℚ) ^ 5 + 1096 * (t : ℚ) ^ 4 + 807 * (t : ℚ) ^ 3 + 116 * (t : ℚ) ^ 2 +
          4 * (t : ℚ) := by
      rw [← LeafHelp.univ_R]
      show (3 * (LeafHelp.RK _ {Sum.inl (cycleVertexT t)} : ℕ) : ℚ) = _
      rw [m1.2]
      push_cast
      rw [vQ0c, vQ1c, vQ01c, vS1, vS0c, vS1c, vS01c, eC]
      ring
    exact_mod_cast this
