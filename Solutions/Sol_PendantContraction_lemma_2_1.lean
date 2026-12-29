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

namespace L21Help

open SimpleGraph CycHelp
open Fin.CommRing Fin.NatCast

lemma path_tree {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) : IsSubtree p.toSubgraph := by
  classical
  rw [LeafHelp.isSubtree_iff_card]
  refine ⟨p.toSubgraph_connected, ?_⟩
  rw [Walk.edgeSet_toSubgraph, Walk.verts_toSubgraph]
  have h1 : p.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e; simp [Walk.edgeSet]
  have h2 : {w | w ∈ p.support} = (p.support.toFinset : Set V) := by
    ext w; simp
  rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_edges, Walk.length_support]

variable {n : ℕ} [NeZero n]

lemma cast_n : ((n : ℕ) : Fin n) = 0 :=
  Fin.ext (by rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero])

lemma arc_one (hn2 : 2 ≤ n) (s : Fin n) :
    arc hn2 s 1 = (cycleGraph n).singletonSubgraph s := by
  refine Subgraph.ext ?_ ?_
  · ext y
    rw [mem_arc hn2 s 1 (by omega), SimpleGraph.singletonSubgraph_verts, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : y - s = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      exact sub_eq_zero.mp h0
    · rintro rfl
      rw [sub_self, Fin.val_zero]; omega
  · funext a b
    apply propext
    rw [arc_adj]
    constructor
    · rintro ⟨k, hk, _⟩; omega
    · intro h; simp at h

lemma arc_succ (hn2 : 2 ≤ n) (s : Fin n) (k : ℕ) (hk : k + 2 ≤ n)
    (h : (cycleGraph n).Adj (s + (k : Fin n)) (s + ((k + 1 : ℕ) : Fin n))) :
    arc hn2 s (k + 2) = arc hn2 s (k + 1) ⊔ (cycleGraph n).subgraphOfAdj h := by
  refine Subgraph.ext ?_ ?_
  · ext y
    rw [Subgraph.verts_sup, Set.mem_union, mem_arc hn2 s _ (by omega), mem_arc hn2 s _ (by omega),
      subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_cases hlt : (y - s).val < k + 1
      · left; exact hlt
      · right; right
        have h1 : (y - s).val = k + 1 := by omega
        have h2 : y - s = ((k + 1 : ℕ) : Fin n) :=
          Fin.ext (by rw [h1, natCast_val _ (by omega)])
        rw [← h2]; ring
    · rintro (hy | rfl | rfl)
      · omega
      · rw [add_sub_cancel_left, natCast_val _ (by omega)]; omega
      · rw [add_sub_cancel_left, natCast_val _ (by omega)]; omega
  · funext a b
    apply propext
    rw [Subgraph.sup_adj, arc_adj, arc_adj, subgraphOfAdj_adj]
    constructor
    · rintro ⟨j, hj, hab⟩
      by_cases hjk : j + 1 < k + 1
      · left; exact ⟨j, hjk, hab⟩
      · right
        obtain rfl : j = k := by omega
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [Sym2.eq_iff]; left; exact ⟨rfl, by push_cast; ring⟩
        · rw [Sym2.eq_iff]; right; exact ⟨rfl, by push_cast; ring⟩
    · rintro (⟨j, hj, hab⟩ | hab)
      · exact ⟨j, by omega, hab⟩
      · refine ⟨k, by omega, ?_⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1.symm, by rw [← h2]; push_cast; ring⟩
        · right; exact ⟨h1.symm, by rw [← h2]; push_cast; ring⟩

lemma arc_path (hn2 : 2 ≤ n) (s : Fin n) : ∀ k : ℕ, k + 1 ≤ n → ∀ e : Fin n,
    e = s + (k : Fin n) →
    ∃ p : (cycleGraph n).Walk s e, p.IsPath ∧ p.toSubgraph = arc hn2 s (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _ e he
    have h0 : e = s := by rw [he, Nat.cast_zero, add_zero]
    subst h0
    exact ⟨Walk.nil, Walk.IsPath.nil, by rw [arc_one]; rfl⟩
  | succ k ih =>
    intro hk e he
    obtain ⟨p, hp, hps⟩ := ih (by omega) _ rfl
    have hadj : (cycleGraph n).Adj (s + (k : Fin n)) (s + ((k + 1 : ℕ) : Fin n)) := by
      rw [cyc_adj_iff hn2]; left; push_cast; ring
    subst he
    refine ⟨p.concat hadj, hp.concat ?_ hadj, ?_⟩
    · intro hmem
      have hv : s + ((k + 1 : ℕ) : Fin n) ∈ (arc hn2 s (k + 1)).verts := by
        rw [← hps]; exact (Walk.mem_verts_toSubgraph p).mpr hmem
      rw [mem_arc hn2 s _ (by omega), add_sub_cancel_left, natCast_val _ (by omega)] at hv
      omega
    · rw [Walk.concat_eq_append, Walk.toSubgraph_append, hps,
        Walk.toSubgraph_cons_nil_eq_subgraphOfAdj, arc_succ hn2 s k (by omega) hadj]

theorem subtree_iff_path (hn3 : 3 ≤ n) (T : (cycleGraph n).Subgraph) :
    IsSubtree T ↔ IsPathSubgraph T := by
  constructor
  · intro hT
    obtain ⟨⟨x, hx⟩⟩ := hT.connected.nonempty
    obtain ⟨i, j, hij, rfl⟩ := arc_char hn3 T hT x hx
    obtain ⟨p, hp, hps⟩ := arc_path (by omega) (x - (i : Fin n)) (i + j) (by omega) _ rfl
    exact ⟨_, _, p, hp, hps.symm⟩
  · rintro ⟨u, v, p, hp, rfl⟩
    exact path_tree p hp

theorem spanning (hn3 : 3 ≤ n) :
    {T : (cycleGraph n).Subgraph | IsPathSubgraph T ∧ T.verts = Set.univ}.ncard = n := by
  have hn2 : 2 ≤ n := by omega
  have hset : {T : (cycleGraph n).Subgraph | IsPathSubgraph T ∧ T.verts = Set.univ} =
      (fun s => arc hn2 s n) '' Set.univ := by
    ext T
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and]
    rw [← subtree_iff_path hn3]
    constructor
    · rintro ⟨hT, hv⟩
      have hx : (0 : Fin n) ∈ T.verts := by rw [hv]; trivial
      obtain ⟨i, j, hij, rfl⟩ := arc_char hn3 T hT 0 hx
      have hc := arc_ncard hn2 ((0 : Fin n) - (i : Fin n)) (i + j + 1) hij
      rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
      exact ⟨(0 : Fin n) - (i : Fin n), congrArg (arc hn2 _) hc⟩
    · rintro ⟨s, rfl⟩
      refine ⟨arc_tree hn2 s n (by omega) le_rfl, ?_⟩
      ext y
      simp only [Set.mem_univ, iff_true]
      rw [mem_arc hn2 s n le_rfl]
      exact (y - s).isLt
  rw [hset, Set.ncard_image_of_injective _ ?_, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  intro s s' h
  exact (arc_inj hn3 s s' n n le_rfl le_rfl (by omega) h).1

theorem count_gen (hn3 : 3 ≤ n) (X : Set (Fin n)) (q : Fin n × ℕ → Prop) [DecidablePred q]
    (hq : ∀ p : Fin n × ℕ, p.2 < n → (X ⊆ (arc (by omega) p.1 (p.2 + 1)).verts ↔ q p)) :
    numSubtreesContaining (cycleGraph n) X =
      ((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)).filter q).card ∧
    totalOrderContaining (cycleGraph n) X =
      ∑ p ∈ (Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)).filter q, (p.2 + 1) := by
  have hn2 : 2 ≤ n := by omega
  have hF : ∀ p : Fin n × ℕ,
      p ∈ (Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)).filter q ↔ p.2 < n ∧ q p := by
    intro p; simp
  let f : Fin n × ℕ → (cycleGraph n).Subgraph := fun p => arc hn2 p.1 (p.2 + 1)
  have hfam : {T : (cycleGraph n).Subgraph | IsSubtree T ∧ X ⊆ T.verts} =
      f '' ((((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)).filter q) :
        Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := by
    ext T
    constructor
    · rintro ⟨hT, hXT⟩
      obtain ⟨⟨x, hx⟩⟩ := hT.connected.nonempty
      obtain ⟨i, j, hij, rfl⟩ := arc_char hn3 T hT x hx
      have h2 : (x - (i : Fin n), i + j).2 < n := by show i + j < n; omega
      exact ⟨(x - (i : Fin n), i + j),
        Finset.mem_coe.mpr ((hF _).mpr ⟨h2, (hq _ h2).mp hXT⟩), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp1, hp2⟩ := (hF p).mp (Finset.mem_coe.mp hp)
      exact ⟨arc_tree hn2 _ _ (by omega) (by omega), (hq p hp1).mpr hp2⟩
  have hinj : Set.InjOn f ((((Finset.univ ×ˢ Finset.range n : Finset (Fin n × ℕ)).filter q) :
        Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := by
    intro p hp p' hp' h
    have h1 := ((hF p).mp (Finset.mem_coe.mp hp)).1
    have h2 := ((hF p').mp (Finset.mem_coe.mp hp')).1
    obtain ⟨e1, e2⟩ := arc_inj hn3 _ _ _ _ (by omega) (by omega) (by omega) h
    exact Prod.ext e1 (by omega)
  constructor
  · unfold numSubtreesContaining
    rw [hfam, hinj.ncard_image, Set.ncard_coe_finset]
  · unfold totalOrderContaining
    rw [hfam, finsum_mem_image hinj, ← finsum_mem_coe_finset]
    apply finsum_mem_congr rfl
    intro p hp
    exact arc_ncard hn2 _ _ (by have := ((hF p).mp (Finset.mem_coe.mp hp)).1; omega)

section gen

variable (M : Finset (Fin n))

lemma arcLength_eq (a : Fin n) :
    arcLength M a = sInf {d : ℕ | 1 ≤ d ∧ a + (d : Fin n) ∈ M} := by
  unfold arcLength
  congr 1
  ext d
  simp only [Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b, hb, hbv⟩
    have : a + (d : Fin n) = b :=
      Fin.ext (by rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]; exact hbv.symm)
    rw [this]; exact hb
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

lemma d_spec (a : Fin n) (ha : a ∈ M) :
    1 ≤ arcLength M a ∧ arcLength M a ≤ n ∧ a + ((arcLength M a : ℕ) : Fin n) ∈ M ∧
      ∀ d, 1 ≤ d → d < arcLength M a → a + (d : Fin n) ∉ M := by
  rw [arcLength_eq]
  have hn : (n : ℕ) ∈ {d : ℕ | 1 ≤ d ∧ a + (d : Fin n) ∈ M} :=
    ⟨Nat.pos_of_neZero n, by rw [cast_n, add_zero]; exact ha⟩
  have hmem := Nat.sInf_mem ⟨n, hn⟩
  refine ⟨hmem.1, Nat.sInf_le hn, hmem.2, ?_⟩
  intro d hd1 hd hdM
  exact Nat.notMem_of_lt_sInf hd ⟨hd1, hdM⟩

variable {M}

lemma pred_ex (hM : M.Nonempty) (s : Fin n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ s - (k : Fin n) ∈ M := by
  obtain ⟨b, hb⟩ := hM
  by_cases h : (s - b).val = 0
  · refine ⟨n, Nat.pos_of_neZero n, le_rfl, ?_⟩
    have h0 : s - b = 0 := Fin.ext (by rw [h, Fin.val_zero])
    rw [cast_n, sub_zero, sub_eq_zero.mp h0]; exact hb
  · refine ⟨(s - b).val, by omega, (s - b).isLt.le, ?_⟩
    rw [Fin.cast_val_eq_self, sub_sub_cancel]; exact hb

lemma pred_ex' (hM : M.Nonempty) (s : Fin n) : ∃ k : ℕ, 1 ≤ k ∧ s - (k : Fin n) ∈ M := by
  obtain ⟨k, h1, -, h3⟩ := pred_ex hM s
  exact ⟨k, h1, h3⟩

/-- The distance from `s` back to the nearest vertex of `M` (at least `1`). -/
def kk (hM : M.Nonempty) (s : Fin n) : ℕ := Nat.find (pred_ex' hM s)

lemma kk_spec (hM : M.Nonempty) (s : Fin n) :
    1 ≤ kk hM s ∧ s - ((kk hM s : ℕ) : Fin n) ∈ M := Nat.find_spec (pred_ex' hM s)

lemma kk_min (hM : M.Nonempty) (s : Fin n) (j : ℕ) (hj1 : 1 ≤ j) (hj : s - (j : Fin n) ∈ M) :
    kk hM s ≤ j := Nat.find_min' (pred_ex' hM s) ⟨hj1, hj⟩

lemma kk_le (hM : M.Nonempty) (s : Fin n) : kk hM s ≤ n := by
  obtain ⟨k, h1, h2, h3⟩ := pred_ex hM s
  exact (kk_min hM s k h1 h3).trans h2

lemma kk_le_d (hM : M.Nonempty) (s : Fin n) :
    kk hM s ≤ arcLength M (s - ((kk hM s : ℕ) : Fin n)) := by
  obtain ⟨hk1, hkM⟩ := kk_spec hM s
  obtain ⟨hd1, -, hdM, -⟩ := d_spec M _ hkM
  by_contra hlt
  have hlt : arcLength M (s - ((kk hM s : ℕ) : Fin n)) < kk hM s := not_le.mp hlt
  set k := kk hM s with hk
  set d := arcLength M (s - (k : Fin n)) with hd
  have e : s - (k : Fin n) + (d : Fin n) = s - ((k - d : ℕ) : Fin n) := by
    rw [Nat.cast_sub hlt.le]; ring
  rw [e] at hdM
  have := kk_min hM s (k - d) (by omega) hdM
  omega

lemma kk_eq (hM : M.Nonempty) (a : Fin n) (ha : a ∈ M) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ arcLength M a) : kk hM (a + (k : Fin n)) = k := by
  obtain ⟨-, -, -, hmin⟩ := d_spec M a ha
  apply le_antisymm
  · exact kk_min hM _ k hk1 (by rw [add_sub_cancel_right]; exact ha)
  · by_contra hlt
    have hlt : kk hM (a + (k : Fin n)) < k := not_le.mp hlt
    obtain ⟨hj1, hjM⟩ := kk_spec hM (a + (k : Fin n))
    set j := kk hM (a + (k : Fin n)) with hj
    have e : a + (k : Fin n) - (j : Fin n) = a + ((k - j : ℕ) : Fin n) := by
      rw [Nat.cast_sub hlt.le]; ring
    rw [e] at hjM
    exact hmin (k - j) (by omega) (by omega) hjM

theorem sum_bij {β : Type*} [AddCommMonoid β] (hM : M.Nonempty) (g : ℕ → β) :
    ∑ s : Fin n, g (kk hM s) = ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), g k := by
  refine Eq.trans ?_ (Finset.sum_sigma M (fun a => Finset.Icc 1 (arcLength M a))
    (fun x => g x.2))
  refine Finset.sum_nbij' (fun s => (⟨s - ((kk hM s : ℕ) : Fin n), kk hM s⟩ : Σ _ : Fin n, ℕ))
    (fun x => x.1 + ((x.2 : ℕ) : Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro s _
    rw [Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨(kk_spec hM s).2, (kk_spec hM s).1, kk_le_d hM s⟩
  · intro x _
    exact Finset.mem_univ _
  · intro s _
    exact sub_add_cancel _ _
  · rintro ⟨a, k⟩ hx
    rw [Finset.mem_sigma, Finset.mem_Icc] at hx
    have hb := kk_eq hM a hx.1 k hx.2.1 hx.2.2
    simp only
    rw [hb, add_sub_cancel_right]
  · intro s _
    rfl

lemma cond (hn2 : 2 ≤ n) (hM : M.Nonempty) (s : Fin n) (l : ℕ) (hl : l < n) :
    ((M : Set (Fin n)) ⊆ (arc hn2 s (l + 1)).verts) ↔ n - kk hM s ≤ l := by
  have hk1 := (kk_spec hM s).1
  have hkn := kk_le hM s
  constructor
  · intro h
    have hb := h (Finset.mem_coe.mpr (kk_spec hM s).2)
    rw [mem_arc hn2 s _ (by omega)] at hb
    have e : s - ((kk hM s : ℕ) : Fin n) - s = -((kk hM s : ℕ) : Fin n) := by ring
    rw [e, Fin.val_neg', Fin.val_natCast] at hb
    by_cases hkn' : kk hM s = n
    · omega
    · rw [Nat.mod_eq_of_lt (by omega : kk hM s < n), Nat.mod_eq_of_lt (by omega)] at hb
      omega
  · intro h b hb
    rw [mem_arc hn2 s _ (by omega)]
    by_cases hsb : (s - b).val = 0
    · have h0 : s - b = 0 := Fin.ext (by rw [hsb, Fin.val_zero])
      have h1 : b - s = 0 := by rw [← neg_sub, h0, neg_zero]
      rw [h1, Fin.val_zero]; omega
    · have hk := kk_min hM s (s - b).val (by omega)
        (by rw [Fin.cast_val_eq_self, sub_sub_cancel]; exact hb)
      have e : b - s = -(s - b) := (neg_sub s b).symm
      have hlt := (s - b).isLt
      rw [e, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
      omega

lemma inner {β : Type*} [AddCommMonoid β] (k : ℕ) (hk : k ≤ n) (h : ℕ → β) :
    ∑ l ∈ Finset.range n, (if n - k ≤ l then h l else 0) =
      ∑ i ∈ Finset.range k, h (n - k + i) := by
  have hr : Finset.range n = Finset.range ((n - k) + k) := by congr 1; omega
  rw [hr, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun l hl => if_neg (by rw [Finset.mem_range] at hl; omega)), zero_add]
  exact Finset.sum_congr rfl (fun i _ => if_pos (by omega))

lemma sum_Icc_id (d : ℕ) : ∑ k ∈ Finset.Icc 1 d, k = d + d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

lemma sum_Icc_choose (d : ℕ) : ∑ k ∈ Finset.Icc 1 d, k.choose 2 = (d + 1).choose 3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ (d + 1) 2]
    ring

lemma sum_Icc_one (d : ℕ) : ∑ k ∈ Finset.Icc 1 d, (1 : ℕ) = d := by
  simp

lemma inner_q (k : ℕ) (hk : k ≤ n) :
    ((∑ i ∈ Finset.range k, (n - k + i + 1) : ℕ) : ℚ) = (n : ℚ) * k - (k.choose 2 : ℚ) := by
  have h2 := inner_sum (n - k) k
  have h2q : (2 : ℚ) * ((∑ i ∈ Finset.range k, (n - k + i + 1) : ℕ) : ℚ) =
      (k : ℚ) * (2 * ((n - k : ℕ) : ℚ) + k + 1) := by exact_mod_cast h2
  rw [Nat.cast_sub hk] at h2q
  rw [Nat.cast_choose_two]
  linarith

theorem count_M (hn3 : 3 ≤ n) (hM : M.Nonempty) :
    numSubtreesContaining (cycleGraph n) (M : Set (Fin n)) =
      n + ∑ a ∈ M, (arcLength M a).choose 2 ∧
    (totalOrderContaining (cycleGraph n) (M : Set (Fin n)) : ℚ) =
      (n : ℚ) * (numSubtreesContaining (cycleGraph n) (M : Set (Fin n)) : ℚ) -
        ∑ a ∈ M, ((arcLength M a + 1).choose 3 : ℚ) := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hN, hR⟩ := count_gen hn3 (M : Set (Fin n)) (fun p => n - kk hM p.1 ≤ p.2)
    (fun p hp => cond hn2 hM p.1 p.2 hp)
  -- N as a sum over s
  have hN' : numSubtreesContaining (cycleGraph n) (M : Set (Fin n)) = ∑ s : Fin n, kk hM s := by
    rw [hN, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [inner (kk hM s) (kk_le hM s) (fun _ => 1)]
    simp
  have hR' : totalOrderContaining (cycleGraph n) (M : Set (Fin n)) =
      ∑ s : Fin n, ∑ i ∈ Finset.range (kk hM s), (n - kk hM s + i + 1) := by
    rw [hR, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    exact inner (kk hM s) (kk_le hM s) (fun l => l + 1)
  have hsumd : ∑ a ∈ M, arcLength M a = n := by
    have hr : ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), (1 : ℕ) = ∑ a ∈ M, arcLength M a := by
      apply Finset.sum_congr rfl; intro a _; simp
    calc ∑ a ∈ M, arcLength M a = ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), (1 : ℕ) := hr.symm
      _ = ∑ _s : Fin n, (1 : ℕ) := (sum_bij hM (fun _ => (1 : ℕ))).symm
      _ = n := by simp
  have hNsum : numSubtreesContaining (cycleGraph n) (M : Set (Fin n)) =
      ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), k := by
    rw [hN']; exact sum_bij hM (fun k => k)
  refine ⟨?_, ?_⟩
  · rw [hNsum]
    simp_rw [sum_Icc_id]
    rw [Finset.sum_add_distrib, hsumd]
  · have hRq : (totalOrderContaining (cycleGraph n) (M : Set (Fin n)) : ℚ) =
        ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), ((n : ℚ) * k - (k.choose 2 : ℚ)) := by
      rw [hR', Nat.cast_sum]
      have := sum_bij hM (fun k => (((∑ i ∈ Finset.range k, (n - k + i + 1) : ℕ)) : ℚ))
      rw [this]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact inner_q k (hk.2.trans (d_spec M a ha).2.1)
    have hNq : (numSubtreesContaining (cycleGraph n) (M : Set (Fin n)) : ℚ) =
        ∑ a ∈ M, ∑ k ∈ Finset.Icc 1 (arcLength M a), (k : ℚ) := by
      rw [hNsum]; push_cast; rfl
    have hC : ∀ a ∈ M, ((arcLength M a + 1).choose 3 : ℚ) =
        ∑ k ∈ Finset.Icc 1 (arcLength M a), (k.choose 2 : ℚ) := by
      intro a _
      rw [← sum_Icc_choose]; push_cast; rfl
    rw [hRq, hNq, Finset.sum_congr rfl hC, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

end gen

end L21Help

open SimpleGraph in
theorem solution (m : ℕ) (hm : 3 ≤ m) :
    (∀ T : (SimpleGraph.cycleGraph m).Subgraph, IsSubtree T ↔ IsPathSubgraph T) ∧
    {T : (SimpleGraph.cycleGraph m).Subgraph | IsPathSubgraph T ∧ T.verts = Set.univ}.ncard = m ∧
    (∀ M : Finset (Fin m), M.Nonempty →
      numSubtreesContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) =
        m + ∑ a ∈ M, (arcLength M a).choose 2 ∧
      (totalOrderContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) : ℚ) =
        (m : ℚ) * (numSubtreesContaining (SimpleGraph.cycleGraph m) (M : Set (Fin m)) : ℚ) -
          ∑ a ∈ M, ((arcLength M a + 1).choose 3 : ℚ)) ∧
    numSubtreesContaining (SimpleGraph.cycleGraph m) (∅ : Set (Fin m)) = m ^ 2 ∧
    (totalOrderContaining (SimpleGraph.cycleGraph m) (∅ : Set (Fin m)) : ℚ) =
      (m : ℚ) ^ 2 * ((m : ℚ) + 1) / 2 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h0N, h0R⟩ := CycHelp.count_all (n := m) hm
  refine ⟨L21Help.subtree_iff_path hm, L21Help.spanning hm,
    fun M hM => L21Help.count_M hm hM, by rw [h0N]; ring, ?_⟩
  have hg := CycHelp.inner_sum 0 m
  have hgq : (2 : ℚ) * ((∑ l ∈ Finset.range m, (l + 1) : ℕ) : ℚ) = (m : ℚ) * (m + 1) := by
    have : (2 : ℕ) * ∑ l ∈ Finset.range m, (l + 1) = m * (m + 1) := by
      simpa using hg
    exact_mod_cast this
  rw [h0R]
  push_cast at hgq ⊢
  linear_combination (m : ℚ) / 2 * hgq
