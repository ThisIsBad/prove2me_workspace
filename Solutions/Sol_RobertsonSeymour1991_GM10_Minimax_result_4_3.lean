import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Kappa0

open RobertsonSeymour1991.GM10.Minimax

namespace Gb8C1

variable {V E : Type}

def Vs (G : Hypergraph V E) (X : Set E) : Set V := {v | ∃ e ∈ X, G.inc e v}
def Iso (G : Hypergraph V E) : Set V := {v | ∀ e, ¬ G.inc e v}
def K0 (G : Hypergraph V E) (X : Set E) : Set V :=
  {v | (∃ e ∈ X, G.inc e v) ∧ ∃ e ∉ X, G.inc e v}

lemma kappa0_eq (G : Hypergraph V E) (X : Set E) : G.kappa0 X = ((K0 G X).ncard : ℤ) := rfl

lemma K0_compl (G : Hypergraph V E) (X : Set E) : K0 G Xᶜ = K0 G X := by
  ext v
  simp only [K0, Set.mem_setOf_eq, Set.mem_compl_iff, not_not]
  tauto

def Aplus (G : Hypergraph V E) (X : Set E) : G.Sub :=
  ⟨Vs G X ∪ Iso G, X, fun e he _ hv => Or.inl ⟨e, he, hv⟩⟩
def Bminus (G : Hypergraph V E) (X : Set E) : G.Sub :=
  ⟨Vs G Xᶜ, Xᶜ, fun e he _ hv => ⟨e, he, hv⟩⟩

lemma union_top {G : Hypergraph V E} (A B C : G.Sub)
    (hv : ∀ v, v ∈ A.verts ∨ v ∈ B.verts ∨ v ∈ C.verts)
    (he : ∀ e, e ∈ A.edges ∨ e ∈ B.edges ∨ e ∈ C.edges) :
    (A.union B).union C = Hypergraph.Sub.top G := by
  apply Hypergraph.Sub.ext
  · ext v
    simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, Set.mem_union, Set.mem_univ, iff_true]
    rcases hv v with h | h | h <;> tauto
  · ext e
    simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, Set.mem_union, Set.mem_univ, iff_true]
    rcases he e with h | h | h <;> tauto

lemma sep_canon (G : Hypergraph V E) (X : Set E) :
    Hypergraph.IsSeparation (Aplus G X) (Bminus G X) := by
  constructor
  · apply Hypergraph.Sub.ext
    · ext v
      simp only [Hypergraph.Sub.union, Hypergraph.Sub.top, Aplus, Bminus, Set.mem_union,
        Set.mem_univ, iff_true]
      by_cases h : ∃ e, G.inc e v
      · obtain ⟨e, he⟩ := h
        by_cases hX : e ∈ X
        · exact Or.inl (Or.inl ⟨e, hX, he⟩)
        · exact Or.inr ⟨e, hX, he⟩
      · push_neg at h
        exact Or.inl (Or.inr h)
    · show X ∪ Xᶜ = Set.univ
      exact Set.union_compl_self X
  · show X ∩ Xᶜ = ∅
    exact Set.inter_compl_self X

lemma inter_canon (G : Hypergraph V E) (X : Set E) :
    (Aplus G X).verts ∩ (Bminus G X).verts = K0 G X := by
  ext v
  simp only [Aplus, Bminus, Vs, Iso, K0, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq,
    Set.mem_compl_iff]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨h, h'⟩
    · obtain ⟨e, _, he⟩ := h'
      exact absurd he (h e)
  · rintro ⟨h, h'⟩
    exact ⟨Or.inl h, h'⟩

lemma order_canon (G : Hypergraph V E) (X : Set E) :
    (Hypergraph.order (Aplus G X) (Bminus G X) : ℤ) = G.kappa0 X := by
  unfold Hypergraph.order
  rw [inter_canon]
  rfl

lemma union_comm' {G : Hypergraph V E} (A B : G.Sub) : A.union B = B.union A :=
  Hypergraph.Sub.ext (Set.union_comm _ _) (Set.union_comm _ _)

lemma sep_symm {G : Hypergraph V E} {A B : G.Sub} (hs : Hypergraph.IsSeparation A B) :
    Hypergraph.IsSeparation B A := by
  refine ⟨?_, ?_⟩
  · rw [union_comm']; exact hs.1
  · show B.edges ∩ A.edges = ∅
    rw [Set.inter_comm]; exact hs.2

lemma order_symm {G : Hypergraph V E} (A B : G.Sub) :
    Hypergraph.order A B = Hypergraph.order B A := by
  unfold Hypergraph.order; rw [Set.inter_comm]

lemma sep_edges {G : Hypergraph V E} {A B : G.Sub} (hs : Hypergraph.IsSeparation A B) :
    B.edges = A.edgesᶜ := by
  have hU : A.edges ∪ B.edges = Set.univ := congrArg Hypergraph.Sub.edges hs.1
  have hI : A.edges ∩ B.edges = ∅ := hs.2
  ext e
  constructor
  · intro hb ha
    have : e ∈ A.edges ∩ B.edges := ⟨ha, hb⟩
    rw [hI] at this; exact this
  · intro ha
    have : e ∈ A.edges ∪ B.edges := by rw [hU]; trivial
    rcases this with h | h
    · exact absurd h ha
    · exact h

lemma kappa_le_order [Finite V] {G : Hypergraph V E} {A B : G.Sub}
    (hs : Hypergraph.IsSeparation A B) : G.kappa0 A.edges ≤ (Hypergraph.order A B : ℤ) := by
  rw [kappa0_eq]
  have hsub : K0 G A.edges ⊆ A.verts ∩ B.verts := by
    rintro v ⟨⟨e, he, hv⟩, ⟨e', he', hv'⟩⟩
    refine ⟨A.ends_subset e he hv, ?_⟩
    have : e' ∈ B.edges := by rw [sep_edges hs]; exact he'
    exact B.ends_subset e' this hv'
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  unfold Hypergraph.order
  exact_mod_cast this

lemma orient {G : Hypergraph V E} {θ : ℕ} {𝒯 : Set (G.Sub × G.Sub)} (h : G.IsTangle θ 𝒯)
    {A B : G.Sub} (hs : Hypergraph.IsSeparation A B) (ho : Hypergraph.order A B < θ)
    (hA : A.verts = Set.univ) : (B, A) ∈ 𝒯 := by
  rcases h.2.2.1 A B hs ho with h1 | h1
  · exact absurd hA (h.2.2.2.2 _ h1)
  · exact h1

def Sv (G : Hypergraph V E) (v : V) : G.Sub := ⟨{v}, ∅, fun _ he => False.elim he⟩

lemma single_mem {G : Hypergraph V E} {k : ℕ} {𝒯 : Set (G.Sub × G.Sub)}
    (h : G.IsTangle (k + 1) 𝒯) (hk : 1 ≤ k) (v : V) :
    (Sv G v, Hypergraph.Sub.top G) ∈ 𝒯 := by
  apply orient h (A := Hypergraph.Sub.top G) (B := Sv G v)
  · constructor
    · apply Hypergraph.Sub.ext
      · show Set.univ ∪ {v} = Set.univ; exact Set.univ_union _
      · show Set.univ ∪ ∅ = Set.univ; exact Set.union_empty _
    · show Set.univ ∩ ∅ = ∅; exact Set.inter_empty _
  · show (Set.univ ∩ {v}).ncard < k + 1
    rw [Set.univ_inter, Set.ncard_singleton]; omega
  · rfl

def Jsub (G : Hypergraph V E) (S : Set V) : G.Sub := ⟨S ∩ Iso G, ∅, fun _ he => False.elim he⟩
def coJsub (G : Hypergraph V E) (S : Set V) : G.Sub :=
  ⟨(S ∩ Iso G)ᶜ, Set.univ, fun e _ _ hv hS => hS.2 e hv⟩

lemma jsep (G : Hypergraph V E) (S : Set V) :
    Hypergraph.IsSeparation (Jsub G S) (coJsub G S) ∧
      Hypergraph.order (Jsub G S) (coJsub G S) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Hypergraph.Sub.ext
    · show (S ∩ Iso G) ∪ (S ∩ Iso G)ᶜ = Set.univ; exact Set.union_compl_self _
    · show ∅ ∪ Set.univ = Set.univ; exact Set.empty_union _
  · show ∅ ∩ Set.univ = ∅; exact Set.empty_inter _
  · show ((S ∩ Iso G) ∩ (S ∩ Iso G)ᶜ).ncard = 0
    rw [Set.inter_compl_self, Set.ncard_empty]

lemma iso_mem {G : Hypergraph V E} {k : ℕ} {𝒯 : Set (G.Sub × G.Sub)}
    (h : G.IsTangle (k + 1) 𝒯) (hk : 1 ≤ k) :
    ∀ J : Finset V, (Jsub G ↑J, coJsub G ↑J) ∈ 𝒯 := by
  classical
  intro J
  induction J using Finset.induction_on with
  | empty =>
    apply orient h (sep_symm (jsep G _).1) (by rw [order_symm, (jsep G _).2]; omega)
    show ((↑(∅ : Finset V) : Set V) ∩ Iso G)ᶜ = Set.univ
    simp
  | insert v J hv ih =>
    rcases h.2.2.1 _ _ (jsep G ↑(insert v J)).1 (by rw [(jsep G _).2]; omega) with h1 | h1
    · exact h1
    · exfalso
      apply h.2.2.2.1 _ h1 _ ih _ (single_mem h hk v)
      apply union_top
      · intro x
        by_cases hx : x ∈ (↑(insert v J) : Set V) ∩ Iso G
        · right
          obtain ⟨hx1, hx2⟩ := hx
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx1
          rcases hx1 with hx1 | hx1
          · right; rw [hx1]; exact Set.mem_singleton _
          · left; exact ⟨hx1, hx2⟩
        · left; exact hx
      · intro e; left; exact Set.mem_univ e

lemma ke_mem {G : Hypergraph V E} {k : ℕ} {𝒯 : Set (G.Sub × G.Sub)}
    (h : G.IsTangle (k + 1) 𝒯) (e : E) (hs : G.size e ≤ k) :
    (G.edgeSub e, G.deleteEdges {e}) ∈ 𝒯 := by
  apply orient h (A := G.deleteEdges {e}) (B := G.edgeSub e)
  · constructor
    · apply Hypergraph.Sub.ext
      · show Set.univ ∪ G.ends e = Set.univ; exact Set.univ_union _
      · show ({e} : Set E)ᶜ ∪ {e} = Set.univ; exact Set.compl_union_self _
    · show ({e} : Set E)ᶜ ∩ {e} = ∅; exact Set.compl_inter_self _
  · show (Set.univ ∩ G.ends e).ncard < k + 1
    rw [Set.univ_inter]; unfold Hypergraph.size at hs; omega
  · rfl

lemma L5 [Finite V] (G : Hypergraph V E) (k : ℕ)
    (ℬ : Set (Set E)) (hB : IsBias (fun X => G.kappa0 X - (k : ℤ)) ℬ)
    (hS : Set.range (fun e : E => ({e} : Set E)) ⊆ ℬ) :
    ∀ Y : Finset E, (Vs G ↑Y).ncard ≤ k → (↑Y : Set E)ᶜ ∉ ℬ := by
  classical
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro _ h
    simp only [Finset.coe_empty, Set.compl_empty] at h
    exact hB.2.2 _ h _ h _ h (by simp)
  | insert e Y he ih =>
    intro hc h
    have hsub : Vs G ↑Y ⊆ Vs G ↑(insert e Y) := by
      rintro v ⟨e', he', hv⟩
      exact ⟨e', by simp [he'], hv⟩
    have hY : (Vs G ↑Y).ncard ≤ k := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hc
    have hK : G.kappa0 ↑Y - (k : ℤ) ≤ 0 := by
      have : (K0 G ↑Y).ncard ≤ (Vs G ↑Y).ncard :=
        Set.ncard_le_ncard (fun v hv => hv.1) (Set.toFinite _)
      rw [kappa0_eq]; omega
    rcases hB.2.1 _ hK with h1 | h1
    · apply hB.2.2 _ h _ h1 _ (hS ⟨e, rfl⟩)
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff,
        Finset.mem_coe, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      tauto
    · exact ih hY h1

lemma bias_to_tangle [Finite V] [Finite E] (G : Hypergraph V E) (k : ℕ)
    (ℬ : Set (Set E)) (hB : IsBias (fun X => G.kappa0 X - (k : ℤ)) ℬ)
    (hS : Set.range (fun e : E => ({e} : Set E)) ⊆ ℬ) :
    ∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle (k + 1) 𝒯 := by
  refine ⟨{p | Hypergraph.IsSeparation p.1 p.2 ∧ Hypergraph.order p.1 p.2 < k + 1 ∧
    p.1.edges ∈ ℬ}, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro p hp; exact ⟨hp.1, hp.2.1⟩
  · intro A B hs ho
    have hk : G.kappa0 A.edges - (k : ℤ) ≤ 0 := by
      have := kappa_le_order hs; omega
    rcases hB.2.1 _ hk with h1 | h1
    · exact Or.inl ⟨hs, ho, h1⟩
    · right
      refine ⟨sep_symm hs, by rw [order_symm]; exact ho, ?_⟩
      show B.edges ∈ ℬ
      rw [sep_edges hs]; exact h1
  · intro p₁ h₁ p₂ h₂ p₃ h₃ hU
    have := congrArg Hypergraph.Sub.edges hU
    exact hB.2.2 _ h₁.2.2 _ h₂.2.2 _ h₃.2.2 this
  · intro p hp hv
    have hsub : Vs G p.2.edges ⊆ p.2.verts := fun v ⟨e, he, hv'⟩ => p.2.ends_subset e he hv'
    have hcard : (p.2.verts).ncard ≤ k := by
      have := hp.2.1
      unfold Hypergraph.order at this
      rw [hv, Set.univ_inter] at this
      omega
    have hfin := Set.toFinite p.2.edges
    have key := L5 G k ℬ hB hS hfin.toFinset
      (by rw [hfin.coe_toFinset]; exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcard)
    apply key
    rw [hfin.coe_toFinset, sep_edges hp.1, compl_compl]
    exact hp.2.2

lemma tangle_to_bias [Finite V] [Finite E] (G : Hypergraph V E) (k : ℕ) (hk1 : 1 ≤ k)
    (hγ : G.maxEdgeSize ≤ k) (𝒯 : Set (G.Sub × G.Sub)) (h : G.IsTangle (k + 1) 𝒯) :
    ∃ ℬ : Set (Set E), IsBias (fun X => G.kappa0 X - (k : ℤ)) ℬ ∧
      Set.range (fun e : E => ({e} : Set E)) ⊆ ℬ := by
  let ℬ : Set (Set E) := {X | G.kappa0 X - (k : ℤ) ≤ 0 ∧ (Aplus G X, Bminus G X) ∈ 𝒯}
  have hI : (Jsub G Set.univ, coJsub G Set.univ) ∈ 𝒯 := by
    have hfin := Set.toFinite (Set.univ : Set V)
    have := iso_mem h hk1 hfin.toFinset
    rwa [hfin.coe_toFinset] at this
  have hord : ∀ Y : Set E, G.kappa0 Y - (k : ℤ) ≤ 0 →
      Hypergraph.order (Aplus G Y) (Bminus G Y) < k + 1 := by
    intro Y hY; have := order_canon G Y; omega
  have hii : ∀ X : Set E, G.kappa0 X - (k : ℤ) ≤ 0 → X ∈ ℬ ∨ Xᶜ ∈ ℬ := by
    intro X hX
    rcases h.2.2.1 _ _ (sep_canon G X) (hord X hX) with h1 | h1
    · exact Or.inl ⟨hX, h1⟩
    · right
      have hXc : G.kappa0 Xᶜ - (k : ℤ) ≤ 0 := by
        rw [kappa0_eq, K0_compl, ← kappa0_eq]; exact hX
      refine ⟨hXc, ?_⟩
      rcases h.2.2.1 _ _ (sep_canon G Xᶜ) (hord Xᶜ hXc) with h2 | h2
      · exact h2
      · exfalso
        apply h.2.2.2.1 _ h1 _ h2 _ hI
        apply union_top
        · intro v
          by_cases hv : ∃ e, G.inc e v
          · obtain ⟨e, he⟩ := hv
            by_cases hX : e ∈ X
            · exact Or.inr (Or.inl ⟨e, fun h' => h' hX, he⟩)
            · exact Or.inl ⟨e, hX, he⟩
          · push_neg at hv
            exact Or.inr (Or.inr ⟨Set.mem_univ v, hv⟩)
        · intro e
          by_cases hX : e ∈ X
          · exact Or.inr (Or.inl (fun h' => h' hX))
          · exact Or.inl hX
  refine ⟨ℬ, ⟨fun X hX => hX.1, hii, ?_⟩, ?_⟩
  · intro X hX Y hY Z hZ hU
    apply h.2.2.2.1 _ hX.2 _ hY.2 _ hZ.2
    apply union_top
    · intro v
      by_cases hv : ∃ e, G.inc e v
      · obtain ⟨e, he⟩ := hv
        have : e ∈ X ∪ Y ∪ Z := by rw [hU]; trivial
        rcases this with (h1 | h1) | h1
        · exact Or.inl (Or.inl ⟨e, h1, he⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨e, h1, he⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨e, h1, he⟩))
      · push_neg at hv
        exact Or.inl (Or.inr hv)
    · intro e
      have : e ∈ X ∪ Y ∪ Z := by rw [hU]; trivial
      rcases this with (h1 | h1) | h1
      exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr h1)]
  · rintro _ ⟨e, rfl⟩
    have hse : G.size e ≤ k := by
      have : G.size e ≤ G.maxEdgeSize := le_csSup (Set.finite_range _).bddAbove ⟨e, rfl⟩
      omega
    have hke : G.kappa0 {e} - (k : ℤ) ≤ 0 := by
      have h1 : (K0 G {e}).ncard ≤ (G.ends e).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro v ⟨⟨e', he', hv⟩, _⟩
        rw [Set.mem_singleton_iff.mp he'] at hv
        exact hv
      unfold Hypergraph.size at hse
      rw [kappa0_eq]; omega
    rcases hii {e} hke with h1 | h1
    · exact h1
    · exfalso
      have hKe := ke_mem h e hse
      apply h.2.2.2.1 _ h1.2 _ hKe _ hKe
      apply union_top
      · intro v
        by_cases hv : ∃ e', G.inc e' v
        · obtain ⟨e', he'⟩ := hv
          by_cases hee : e' = e
          · rw [hee] at he'
            exact Or.inr (Or.inl he')
          · exact Or.inl (Or.inl ⟨e', hee, he'⟩)
        · push_neg at hv
          exact Or.inl (Or.inr hv)
      · intro e'
        by_cases hee : e' = e
        · exact Or.inr (Or.inl hee)
        · exact Or.inl hee

end Gb8C1

open SimpleGraph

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
theorem Gb8C2_claim2 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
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

namespace Gb8C3
open Gb8C1

lemma K0_submod {V E : Type} [Finite V] (G : Hypergraph V E) (X Y : Set E) :
    (K0 G (X ∪ Y)).ncard + (K0 G (X ∩ Y)).ncard ≤ (K0 G X).ncard + (K0 G Y).ncard := by
  have h1 : K0 G (X ∪ Y) ∪ K0 G (X ∩ Y) ⊆ K0 G X ∪ K0 G Y := by
    rintro v (⟨⟨e, he, hev⟩, ⟨e', he', hev'⟩⟩ | ⟨⟨e, he, hev⟩, ⟨e', he', hev'⟩⟩)
    · rcases he with he | he
      · left; exact ⟨⟨e, he, hev⟩, ⟨e', fun h => he' (Or.inl h), hev'⟩⟩
      · right; exact ⟨⟨e, he, hev⟩, ⟨e', fun h => he' (Or.inr h), hev'⟩⟩
    · by_cases hx : e' ∈ X
      · right; exact ⟨⟨e, he.2, hev⟩, ⟨e', fun h => he' ⟨hx, h⟩, hev'⟩⟩
      · left; exact ⟨⟨e, he.1, hev⟩, ⟨e', hx, hev'⟩⟩
  have h2 : K0 G (X ∪ Y) ∩ K0 G (X ∩ Y) ⊆ K0 G X ∩ K0 G Y := by
    rintro v ⟨⟨_, ⟨e', he', hev'⟩⟩, ⟨⟨e, he, hev⟩, _⟩⟩
    exact ⟨⟨⟨e, he.1, hev⟩, ⟨e', fun h => he' (Or.inl h), hev'⟩⟩,
      ⟨⟨e, he.2, hev⟩, ⟨e', fun h => he' (Or.inr h), hev'⟩⟩⟩
  have a1 := Set.ncard_union_add_ncard_inter (K0 G (X ∪ Y)) (K0 G (X ∩ Y))
  have a2 := Set.ncard_union_add_ncard_inter (K0 G X) (K0 G Y)
  have a3 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have a4 := Set.ncard_le_ncard h2 (Set.toFinite _)
  omega

lemma isConn {V E : Type} [Finite V] (G : Hypergraph V E) (k : ℕ) :
    IsConnectivityFunction (fun X : Set E => G.kappa0 X - (k : ℤ)) := by
  refine ⟨fun X => ?_, fun X Y => ?_⟩
  · show G.kappa0 X - k = G.kappa0 Xᶜ - k
    rw [kappa0_eq, kappa0_eq, K0_compl]
  · show G.kappa0 (X ∪ Y) - k + (G.kappa0 (X ∩ Y) - k) ≤ G.kappa0 X - k + (G.kappa0 Y - k)
    rw [kappa0_eq, kappa0_eq, kappa0_eq, kappa0_eq]
    have := K0_submod G X Y
    omega

lemma single_eff {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (k : ℕ)
    (hk : G.maxEdgeSize ≤ k) :
    ∀ X ∈ Set.range (fun e : E => ({e} : Set E)), (fun X : Set E => G.kappa0 X - (k : ℤ)) X ≤ 0 := by
  rintro _ ⟨e, rfl⟩
  have hse : G.size e ≤ G.maxEdgeSize := le_csSup (Set.finite_range _).bddAbove ⟨e, rfl⟩
  have hsub : K0 G {e} ⊆ G.ends e := by
    rintro v ⟨⟨e', he', hv⟩, _⟩
    rw [Set.mem_singleton_iff] at he'
    subst he'; exact hv
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  show G.kappa0 {e} - (k : ℤ) ≤ 0
  rw [kappa0_eq]
  unfold Hypergraph.size at hse
  omega

end Gb8C3

open Gb8C1 Gb8C2 Gb8C3 Gb8P34 in
theorem Gb8C3_claim3 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) :
    ∀ k : ℕ, G.maxEdgeSize ≤ k →
      ((∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle (k + 1) 𝒯) ↔ k < branchWidth G) := by
  intro k hk
  have hc2 := Gb8C2_claim2 G hγ k hk
  have hκ := isConn G k
  have h𝒜 := single_eff G k hk
  constructor
  · rintro ⟨𝒯, h⟩
    obtain ⟨ℬ, hB, hS⟩ := tangle_to_bias G k (by omega) hk 𝒯 h
    by_contra hle
    push_neg at hle
    obtain ⟨n, L, _⟩ := hc2.mpr hle
    exact no_tl_of_bias hB hS L
  · intro hlt
    by_contra hno
    have hnb : ¬ ∃ ℬ : Set (Set E), IsBias (fun X : Set E => G.kappa0 X - (k : ℤ)) ℬ ∧
        Set.range (fun e : E => ({e} : Set E)) ⊆ ℬ :=
      fun ⟨ℬ, hB, hS⟩ => hno (bias_to_tangle G k ℬ hB hS)
    obtain ⟨n, ⟨L⟩⟩ := tl_of_no_bias hκ _ _ h𝒜 rfl hnb
    obtain ⟨L', -, hL'⟩ := Gb8P32_exact_of _ hκ _ h𝒜 n L
    have := hc2.mp ⟨n, L', hL'⟩
    omega

namespace Gb8T43
open Gb8C1

lemma max_edge {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) : ∃ e, G.size e = G.maxEdgeSize := by
  have hne : (Set.range G.size).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [Hypergraph.maxEdgeSize, h, csSup_empty] at hγ
    exact absurd hγ (lt_irrefl _)
  obtain ⟨e, he⟩ := Nat.sSup_mem hne (Set.finite_range _).bddAbove
  exact ⟨e, he⟩

lemma tangle_gamma {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) : ∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle G.maxEdgeSize 𝒯 := by
  obtain ⟨e, he⟩ := max_edge G hγ
  refine ⟨{p | Hypergraph.IsSeparation p.1 p.2 ∧ Hypergraph.order p.1 p.2 < G.maxEdgeSize ∧
    e ∈ p.2.edges}, hγ, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · intro A B hs ho
    have heE : e ∈ (A.union B).edges := by rw [hs.1]; trivial
    rcases heE with h | h
    · right; exact ⟨sep_symm hs, by rw [order_symm]; exact ho, h⟩
    · left; exact ⟨hs, ho, h⟩
  · rintro p₁ ⟨hs1, _, he1⟩ p₂ ⟨hs2, _, he2⟩ p₃ ⟨hs3, _, he3⟩ hU
    have hm : e ∈ ((p₁.1.union p₂.1).union p₃.1).edges := by rw [hU]; trivial
    rcases hm with (h | h) | h
    · have : e ∈ p₁.1.edges ∩ p₁.2.edges := ⟨h, he1⟩
      rw [hs1.2] at this; exact this
    · have : e ∈ p₂.1.edges ∩ p₂.2.edges := ⟨h, he2⟩
      rw [hs2.2] at this; exact this
    · have : e ∈ p₃.1.edges ∩ p₃.2.edges := ⟨h, he3⟩
      rw [hs3.2] at this; exact this
  · rintro p ⟨hs, ho, he'⟩ hA
    have hsub : G.ends e ⊆ p.1.verts ∩ p.2.verts :=
      fun v hv => ⟨by rw [hA]; trivial, p.2.ends_subset e he' hv⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    unfold Hypergraph.order at ho
    unfold Hypergraph.size at he
    omega

lemma no_tangle_empty {V E : Type} [IsEmpty V] (G : Hypergraph V E) (θ : ℕ)
    (𝒯 : Set (G.Sub × G.Sub)) : ¬ G.IsTangle θ 𝒯 := by
  rintro ⟨h1, _, h3, _, h5⟩
  let B : G.Sub := ⟨∅, ∅, fun e he => ((Set.mem_empty_iff_false e).mp he).elim⟩
  have hs : Hypergraph.IsSeparation (Hypergraph.Sub.top G) B := by
    refine ⟨?_, ?_⟩
    · apply Hypergraph.Sub.ext
      · exact Set.union_empty _
      · exact Set.union_empty _
    · exact Set.inter_empty _
  have ho : Hypergraph.order (Hypergraph.Sub.top G) B < θ := by
    unfold Hypergraph.order
    rw [Set.eq_empty_of_isEmpty ((Hypergraph.Sub.top G).verts ∩ B.verts), Set.ncard_empty]
    omega
  have hu : ∀ s : Set V, s = Set.univ := fun s => Set.eq_univ_of_forall (fun v => isEmptyElim v)
  rcases h3 _ _ hs ho with h | h
  · exact h5 _ h (hu _)
  · exact h5 _ h (hu _)

lemma bw_empty {V E : Type} [Finite V] [IsEmpty V] (G : Hypergraph V E) : branchWidth G = 0 := by
  unfold branchWidth
  split_ifs
  · rfl
  · apply Nat.eq_zero_of_le_zero
    by_cases hS : {k | ∃ (n : ℕ) (D : BranchDecomposition G n), D.width = k}.Nonempty
    · obtain ⟨k, n, D, rfl⟩ := hS
      refine (Nat.sInf_le (show D.width ∈ {k | ∃ (n : ℕ) (D : BranchDecomposition G n), D.width = k}
        from ⟨n, D, rfl⟩)).trans ?_
      apply csSup_le'
      rintro _ ⟨u, w, _, rfl⟩
      unfold BranchDecomposition.edgeOrder
      have h0 : ∀ s : Set V, s.ncard = 0 := fun s => by
        rw [Set.eq_empty_of_isEmpty s, Set.ncard_empty]
      rw [h0]
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      rw [hS, Nat.sInf_empty]

end Gb8T43

open Gb8T43 in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (h : ¬ (G.maxEdgeSize = 0 ∧ Nonempty V)) :
    max (branchWidth G) G.maxEdgeSize = G.tangleNumber := by
  classical
  by_cases hγ : G.maxEdgeSize = 0
  · have hV : IsEmpty V := not_nonempty_iff.mp (fun hn => h ⟨hγ, hn⟩)
    rw [hγ, bw_empty G, Hypergraph.tangleNumber]
    have hS : {θ | ∃ 𝒯, G.IsTangle θ 𝒯} = ∅ := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨𝒯, h𝒯⟩
      exact no_tangle_empty G θ 𝒯 h𝒯
    rw [hS, csSup_empty]
    rfl
  · have hγ' : 0 < G.maxEdgeSize := Nat.pos_of_ne_zero hγ
    have hc3 := Gb8C3_claim3 G hγ'
    have hub : ∀ θ, (∃ 𝒯, G.IsTangle θ 𝒯) → θ ≤ max (branchWidth G) G.maxEdgeSize := by
      rintro θ ⟨𝒯, h𝒯⟩
      by_contra hlt
      push_neg at hlt
      obtain ⟨k, rfl⟩ : ∃ k, θ = k + 1 := ⟨θ - 1, by omega⟩
      have := (hc3 k (by omega)).mp ⟨𝒯, h𝒯⟩
      omega
    have hatt : ∃ 𝒯, G.IsTangle (max (branchWidth G) G.maxEdgeSize) 𝒯 := by
      by_cases hle : branchWidth G ≤ G.maxEdgeSize
      · rw [max_eq_right hle]; exact tangle_gamma G hγ'
      · push_neg at hle
        rw [max_eq_left hle.le]
        obtain ⟨k, hk⟩ : ∃ k, branchWidth G = k + 1 := ⟨branchWidth G - 1, by omega⟩
        rw [hk]
        exact (hc3 k (by omega)).mpr (by omega)
    unfold Hypergraph.tangleNumber
    apply le_antisymm
    · exact le_csSup ⟨_, fun θ hθ => hub θ hθ⟩ hatt
    · exact csSup_le ⟨_, hatt⟩ (fun θ hθ => hub θ hθ)
