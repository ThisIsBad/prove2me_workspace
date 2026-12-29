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

open scoped Classical in
theorem solution (t : ℕ+) :
    (∀ P : (SimpleGraph.cycleGraph (8 * (t : ℕ))).Subgraph, IsSubtree P →
      ((t : ℕ) + 1) ^ ((U t).filter (· ∈ P.verts)).card =
        ∑ X ∈ ((U t).filter (· ∈ P.verts)).powerset, (t : ℕ) ^ X.card ∧
      ∑ X ∈ ((U t).filter (· ∈ P.verts)).powerset, X.card * (t : ℕ) ^ X.card =
        ((U t).filter (· ∈ P.verts)).card * (t : ℕ) *
          ((t : ℕ) + 1) ^ (((U t).filter (· ∈ P.verts)).card - 1)) ∧
    numSubtrees (H t) = ∑ X ∈ (U t).powerset, (t : ℕ) ^ X.card * Q t X + (t : ℕ) * ((t : ℕ) + 1) ∧
    (totalOrder (H t) : ℚ) =
      ∑ X ∈ (U t).powerset, (t : ℚ) ^ X.card *
        ((S t X : ℚ) + 1 / 2 * ((t : ℚ) + 1) * (X.card : ℚ) * (Q t X : ℚ)) +
      1 / 3 * (t : ℚ) * ((t : ℚ) + 1) * ((t : ℚ) + 2) ∧
    numSubtreesContaining (H t) {vH t} =
      ∑ X ∈ (U t).powerset, (t : ℕ) ^ X.card * Q t (X ∪ {cycleVertexT t}) ∧
    (totalOrderContaining (H t) {vH t} : ℚ) =
      ∑ X ∈ (U t).powerset, (t : ℚ) ^ X.card *
        ((S t (X ∪ {cycleVertexT t}) : ℚ) +
          1 / 2 * ((t : ℚ) + 1) * (X.card : ℚ) * (Q t (X ∪ {cycleVertexT t}) : ℚ)) := by
  have hne := EQ2Help.attach_ne t
  have m0 := EQ2Help.main t ∅
  rw [Finset.coe_empty, Set.image_empty, if_pos rfl] at m0
  have m1 := EQ2Help.main t {cycleVertexT t}
  rw [Finset.coe_singleton, Set.image_singleton, if_neg (Set.singleton_ne_empty _)] at m1
  have u1 : (∅ ∪ {cycleVertexT t} : Finset _) = {cycleVertexT t} := by simp
  have u2 : ({attachVertex t 1} ∪ {cycleVertexT t} : Finset _) =
      insert (attachVertex t 1) {cycleVertexT t} := by ext; simp
  have u3 : ({attachVertex t 0} ∪ {cycleVertexT t} : Finset _) =
      insert (attachVertex t 0) {cycleVertexT t} := by ext; simp
  have u4 : ({attachVertex t 0, attachVertex t 1} ∪ {cycleVertexT t} : Finset _) =
      insert (attachVertex t 0) (insert (attachVertex t 1) {cycleVertexT t}) := by
    ext; simp
  have eC := EQ2Help.eCq t
  have eC3 := EQ2Help.eC3q t
  refine ⟨fun P _ => EQ2Help.pow_sum (t : ℕ) _, ?_, ?_, ?_, ?_⟩
  · rw [EQ2Help.numSub_eq, m0.1, EQ2Help.sumU, Finset.card_empty, Finset.card_singleton,
      Finset.card_singleton, Finset.card_pair hne]
    simp only [Finset.insert_empty]
    linarith [EQ2Help.hC t]
  · rw [EQ2Help.totSub_eq, m0.2, EQ2Help.sumU, Finset.card_empty, Finset.card_singleton,
      Finset.card_singleton, Finset.card_pair hne]
    simp only [Finset.insert_empty]
    push_cast
    rw [eC, eC3]
    ring
  · rw [← LeafHelp.univ_N]
    show LeafHelp.NK _ {Sum.inl (cycleVertexT t)} = _
    rw [m1.1, EQ2Help.sumU, Finset.card_empty, Finset.card_singleton,
      Finset.card_singleton, Finset.card_pair hne, u1, u2, u3, u4]
    ring
  · rw [← LeafHelp.univ_R]
    show (LeafHelp.RK _ {Sum.inl (cycleVertexT t)} : ℚ) = _
    rw [m1.2, EQ2Help.sumU, Finset.card_empty, Finset.card_singleton,
      Finset.card_singleton, Finset.card_pair hne, u1, u2, u3, u4]
    push_cast
    rw [eC]
    ring
