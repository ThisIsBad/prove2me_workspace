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

open Gb8C1 in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) (k : ℕ) (hk : G.maxEdgeSize ≤ k) :
    (∃ ℬ : Set (Set E), IsBias (fun X : Set E => G.kappa0 X - (k : ℤ)) ℬ ∧ (Set.range (fun e : E => ({e} : Set E))) ⊆ ℬ) ↔
      ∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle (k + 1) 𝒯 := by
  constructor
  · rintro ⟨ℬ, hB, hS⟩
    exact bias_to_tangle G k ℬ hB hS
  · rintro ⟨𝒯, h⟩
    exact tangle_to_bias G k (by omega) hk 𝒯 h
