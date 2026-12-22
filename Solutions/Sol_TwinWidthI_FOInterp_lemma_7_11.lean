import Mathlib
import Definitions.Def_TwinWidthI_FOInterp_Setting
import Definitions.Def_TwinWidthI_FOInterp_MorphismTree

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Me6

open TwinWidthI.FOInterp TwinWidthI.BoolWidth Finset

section Iso
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two tuples have the same atomic type in `(G, P)`. -/
def AT (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (s s' : List V) : Prop :=
  s'.length = s.length ∧ ∀ a b : ℕ, ∀ x y x' y' : V,
    s[a]? = some x → s[b]? = some y → s'[a]? = some x' → s'[b]? = some y' →
      ((x = y ↔ x' = y') ∧ (G.Adj x y ↔ G.Adj x' y') ∧ P.part x = P.part x')

variable {G : SimpleGraph V} {P : Finpartition (univ : Finset V)}

theorem AT.rfl' (s : List V) : AT G P s s := by
  refine ⟨rfl, ?_⟩
  intro a b x y x' y' h1 h2 h3 h4
  rw [h1] at h3; rw [h2] at h4
  cases h3; cases h4
  exact ⟨Iff.rfl, Iff.rfl, rfl⟩

/-- A morphism from the subtree of `T` below `s` to the subtree below `s'`. -/
def Hm (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (T : Set (List V))
    (s s' : List V) (g : List V → List V) : Prop :=
  ∀ t, s ++ t ∈ T → s' ++ g t ∈ T ∧ (g t).length = t.length ∧
    (∀ k, g (t.take k) = (g t).take k) ∧ AT G P (s ++ t) (s' ++ g t)

/-- Isomorphism of the subtrees of `T` below `s` and `s'`. -/
def TI (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (T : Set (List V))
    (s s' : List V) (g g' : List V → List V) : Prop :=
  Hm G P T s s' g ∧ Hm G P T s' s g' ∧ (∀ t, s ++ t ∈ T → g' (g t) = t) ∧
    ∀ t, s' ++ t ∈ T → g (g' t) = t

theorem pre_take {x t : List V} {k : ℕ} (h : x <+: t.take k) : x <+: t :=
  h.trans (List.take_prefix k t)

theorem not_both {s : List V} {v v' : V} (hne : v ≠ v') {t : List V}
    (h : (s ++ [v]) <+: t) : ¬ (s ++ [v']) <+: t := by
  intro h'
  obtain ⟨r, rfl⟩ := h
  have := List.prefix_of_prefix_length_le h' (List.prefix_append (s ++ [v]) r) (by simp)
  have := this.eq_of_length (by simp)
  simp at this
  exact hne this.symm

theorem equiv_of_TI {T : Set (List V)} {s : List V} {v v' : V}
    (h1 : s ++ [v] ∈ T) (h2 : s ++ [v'] ∈ T) (hne : v ≠ v')
    {g g' : List V → List V} (hg : TI G P T (s ++ [v]) (s ++ [v']) g g') :
    EquivSiblings G P T s v v' := by
  classical
  obtain ⟨hm, hm', hi, hi'⟩ := hg
  let f : List V → List V := fun t =>
    if (s ++ [v]) <+: t then (s ++ [v']) ++ g (t.drop (s.length + 1))
    else if (s ++ [v']) <+: t then (s ++ [v]) ++ g' (t.drop (s.length + 1)) else t
  have fx : ∀ r, f ((s ++ [v]) ++ r) = (s ++ [v']) ++ g r := by
    intro r
    have : (s ++ [v] ++ r).drop (s.length + 1) = r := by
      rw [List.drop_append_of_le_length (by simp)]; simp
    simp only [f, if_pos (List.prefix_append (s ++ [v]) r), this]
  have fx' : ∀ r, f ((s ++ [v']) ++ r) = (s ++ [v]) ++ g' r := by
    intro r
    have : (s ++ [v'] ++ r).drop (s.length + 1) = r := by
      rw [List.drop_append_of_le_length (by simp)]; simp
    simp only [f, if_neg (not_both hne.symm (List.prefix_append (s ++ [v']) r)),
      if_pos (List.prefix_append (s ++ [v']) r), this]
  have fo : ∀ t, ¬ (s ++ [v]) <+: t → ¬ (s ++ [v']) <+: t → f t = t := by
    intro t a b
    simp only [f, if_neg a, if_neg b]
  have g0 : g [] = [] := by
    have := (hm [] (by simpa using h1)).2.1
    simpa using this
  have g0' : g' [] = [] := by
    have := (hm' [] (by simpa using h2)).2.1
    simpa using this
  have shortf : ∀ k ≤ s.length, ∀ t, (s ++ [v]) <+: t ∨ (s ++ [v']) <+: t →
      t.take k = s.take k ∧ f (t.take k) = s.take k := by
    intro k hk t ht
    have e : t.take k = s.take k := by
      rcases ht with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [List.append_assoc, List.take_append_of_le_length hk]
      · rw [List.append_assoc, List.take_append_of_le_length hk]
    refine ⟨e, ?_⟩
    rw [e]
    apply fo
    · intro h; have := h.length_le; (try simp at this) <;> omega
    · intro h; have := h.length_le; (try simp at this) <;> omega
  have key : ∀ t ∈ T, f t ∈ T ∧ f (f t) = t ∧ (∀ k, f (t.take k) = (f t).take k) ∧
      AT G P t (f t) := by
    intro t ht
    by_cases a : (s ++ [v]) <+: t
    · have a0 := a
      obtain ⟨r, rfl⟩ := a
      obtain ⟨q1, q2, q3, q4⟩ := hm r ht
      refine ⟨by rw [fx]; exact q1, by rw [fx, fx', hi r ht], ?_, by rw [fx]; exact q4⟩
      intro k
      by_cases hk : k ≤ s.length
      · rw [(shortf k hk _ (Or.inl a0)).2, fx, List.append_assoc,
          List.take_append_of_le_length hk]
      · obtain ⟨j, rfl⟩ : ∃ j, k = (s ++ [v]).length + j := ⟨k - (s.length + 1), by simp; omega⟩
        rw [List.take_length_add_append, fx, fx, q3]
        have : (s ++ [v]).length = (s ++ [v']).length := by simp
        rw [this, List.take_length_add_append]
    · by_cases b : (s ++ [v']) <+: t
      · have a0 := b
        obtain ⟨r, rfl⟩ := b
        obtain ⟨q1, q2, q3, q4⟩ := hm' r ht
        refine ⟨by rw [fx']; exact q1, by rw [fx', fx, hi' r ht], ?_, by rw [fx']; exact q4⟩
        intro k
        by_cases hk : k ≤ s.length
        · rw [(shortf k hk _ (Or.inr a0)).2, fx', List.append_assoc,
            List.take_append_of_le_length hk]
        · obtain ⟨j, rfl⟩ : ∃ j, k = (s ++ [v']).length + j :=
            ⟨k - (s.length + 1), by simp; omega⟩
          rw [List.take_length_add_append, fx', fx', q3]
          have : (s ++ [v']).length = (s ++ [v]).length := by simp
          rw [this, List.take_length_add_append]
      · rw [fo t a b]
        refine ⟨ht, fo t a b, ?_, AT.rfl' t⟩
        intro k
        exact fo _ (fun h => a (pre_take h)) (fun h => b (pre_take h))
  refine ⟨h1, h2, hne, f, ⟨⟨fun t ht => (key t ht).1, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht t' ht' e
    rw [← (key t ht).2.1, ← (key t' ht').2.1]; exact congrArg f e
  · intro t ht
    exact ⟨f t, (key t ht).1, (key t ht).2.1⟩
  · intro t ht
    exact ⟨(key t ht).2.2.2.1, (key t ht).2.2.1⟩
  · intro t ht
    exact (key t ht).2.2.2.2
  · have := fx []
    simpa [g0] using this
  · have := fx' []
    simpa [g0'] using this

end Iso

section Typ
variable {V : Type*} {C : Type*}

abbrev Atp (K : ℕ) (C : Type*) := Fin K → Fin K → Prop × Prop × Option C

def atp (G : SimpleGraph V) (c : V → C) (K : ℕ) (s : List V) : Atp K C :=
  fun a b => (s[a.1]? = s[b.1]?, ∃ x y, s[a.1]? = some x ∧ s[b.1]? = some y ∧ G.Adj x y,
    (s[a.1]?).map c)

def Ty (K : ℕ) (C : Type*) : ℕ → Type _
  | 0 => Atp K C
  | h + 1 => Atp K C × Set (Ty K C h)

instance finTy (K : ℕ) (C : Type*) [Finite C] : ∀ h, Finite (Ty K C h)
  | 0 => by unfold Ty Atp; infer_instance
  | h + 1 => by
      have := finTy K C h
      unfold Ty Atp
      infer_instance

def typ (G : SimpleGraph V) (c : V → C) (K : ℕ) (T : Set (List V)) : (h : ℕ) → List V → Ty K C h
  | 0, s => atp G c K s
  | h + 1, s => (atp G c K s, {x | ∃ v, s ++ [v] ∈ T ∧ typ G c K T h (s ++ [v]) = x})

variable {G : SimpleGraph V} {c : V → C} {K : ℕ}

theorem typ_succ_iff {T T' : Set (List V)} {h : ℕ} {s s' : List V} :
    typ G c K T (h + 1) s = typ G c K T' (h + 1) s' ↔
      atp G c K s = atp G c K s' ∧
      (∀ v, s ++ [v] ∈ T → ∃ v', s' ++ [v'] ∈ T' ∧
        typ G c K T h (s ++ [v]) = typ G c K T' h (s' ++ [v'])) ∧
      (∀ v', s' ++ [v'] ∈ T' → ∃ v, s ++ [v] ∈ T ∧
        typ G c K T h (s ++ [v]) = typ G c K T' h (s' ++ [v'])) := by
  refine (Prod.ext_iff (α := Atp K C) (β := Set (Ty K C h))).trans ?_
  refine and_congr Iff.rfl ?_
  simp only [typ]
  rw [Set.ext_iff]
  constructor
  · intro H
    constructor
    · intro v hv
      obtain ⟨v', h1, h2⟩ := (H _).1 ⟨v, hv, rfl⟩
      exact ⟨v', h1, h2.symm⟩
    · intro v hv
      obtain ⟨v', h1, h2⟩ := (H _).2 ⟨v, hv, rfl⟩
      exact ⟨v', h1, h2⟩
  · rintro ⟨H1, H2⟩ x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨v', h1, h2⟩ := H1 v hv
      exact ⟨v', h1, h2.symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨v', h1, h2⟩ := H2 v hv
      exact ⟨v', h1, h2⟩

theorem atp_of_typ {T T' : Set (List V)} {h : ℕ} {s s' : List V}
    (H : typ G c K T h s = typ G c K T' h s') : atp G c K s = atp G c K s' := by
  cases h with
  | zero => exact H
  | succ h => exact (typ_succ_iff.1 H).1

theorem atp_eq_iff {s s' : List V} (hs : s.length ≤ K) (hs' : s'.length ≤ K) :
    atp G c K s = atp G c K s' ↔ s'.length = s.length ∧ ∀ a b : ℕ, ∀ x y x' y' : V,
    s[a]? = some x → s[b]? = some y → s'[a]? = some x' → s'[b]? = some y' →
      ((x = y ↔ x' = y') ∧ (G.Adj x y ↔ G.Adj x' y') ∧ c x = c x') := by
  constructor
  · intro H
    have H' : ∀ a b : Fin K, _ := fun a b => congrFun (congrFun H a) b
    simp only [atp, Prod.mk.injEq] at H'
    constructor
    · rcases lt_trichotomy s.length s'.length with h | h | h
      · have := (H' ⟨s.length, by omega⟩ ⟨s.length, by omega⟩).2.2
        simp [List.getElem?_eq_getElem h] at this
      · exact h.symm
      · have := (H' ⟨s'.length, by omega⟩ ⟨s'.length, by omega⟩).2.2
        simp [List.getElem?_eq_getElem h] at this
    · intro a b x y x' y' h1 h2 h3 h4
      have ha : a < s.length := (List.getElem?_eq_some_iff.1 h1).1
      have hb : b < s.length := (List.getElem?_eq_some_iff.1 h2).1
      have := H' ⟨a, by omega⟩ ⟨b, by omega⟩
      simpa [h1, h2, h3, h4] using this
  · rintro ⟨hl, H⟩
    funext a b
    simp only [atp, Prod.mk.injEq]
    by_cases ha : a.1 < s.length <;> by_cases hb : b.1 < s.length
    · have ha' : a.1 < s'.length := by omega
      have hb' : b.1 < s'.length := by omega
      have := H a b _ _ _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
        (List.getElem?_eq_getElem ha') (List.getElem?_eq_getElem hb')
      simpa [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
        List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb'] using this
    · have ha' : a.1 < s'.length := by omega
      have hb' : ¬ b.1 < s'.length := by omega
      have := H a a _ _ _ _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem ha)
        (List.getElem?_eq_getElem ha') (List.getElem?_eq_getElem ha')
      simp [List.getElem?_eq_getElem ha, List.getElem?_eq_none (not_lt.1 hb),
        List.getElem?_eq_getElem ha', List.getElem?_eq_none (not_lt.1 hb'), this.2.2]
    · have ha' : ¬ a.1 < s'.length := by omega
      have hb' : b.1 < s'.length := by omega
      simp [List.getElem?_eq_none (not_lt.1 ha), List.getElem?_eq_getElem hb,
        List.getElem?_eq_none (not_lt.1 ha'), List.getElem?_eq_getElem hb']
    · have ha' : ¬ a.1 < s'.length := by omega
      have hb' : ¬ b.1 < s'.length := by omega
      simp [List.getElem?_eq_none (not_lt.1 ha), List.getElem?_eq_none (not_lt.1 hb),
        List.getElem?_eq_none (not_lt.1 ha'), List.getElem?_eq_none (not_lt.1 hb')]

end Typ

section Red
variable {V : Type*} [Fintype V] [DecidableEq V] {C : Type*}
variable {G : SimpleGraph V} {P : Finpartition (univ : Finset V)} {c : V → C} {K : ℕ}

theorem atp_iff_AT (hc : ∀ x y, c x = c y ↔ P.part x = P.part y) {s s' : List V}
    (hs : s.length ≤ K) (hs' : s'.length ≤ K) :
    atp G c K s = atp G c K s' ↔ AT G P s s' := by
  rw [atp_eq_iff hs hs']
  simp only [hc, AT]

theorem typ_auto (hc : ∀ x y, c x = c y ↔ P.part x = P.part y) {T : Set (List V)}
    (hT : IsTupleTree T) (hK : ∀ s ∈ T, s.length ≤ K) {f : List V → List V}
    (hf : IsAuto G P T f) : ∀ h, ∀ s ∈ T, typ G c K T h s = typ G c K T h (f s) := by
  obtain ⟨hb, hl, ha⟩ := hf
  have at0 : ∀ s ∈ T, atp G c K s = atp G c K (f s) := fun s hs =>
    (atp_iff_AT hc (hK s hs) (hK _ (hb.1 hs))).2 ⟨(hl s hs).1, ha s hs⟩
  have ch : ∀ s v, s ++ [v] ∈ T → ∃ w, f (s ++ [v]) = f s ++ [w] := by
    intro s v hv
    have h1 := (hl _ hv).1
    have h2 := (hl _ hv).2 s.length
    simp only [List.take_left', List.length_append, List.length_cons, List.length_nil] at h1 h2
    have h3 : s.length < (f (s ++ [v])).length := by omega
    refine ⟨(f (s ++ [v]))[s.length], ?_⟩
    rw [h2]
    conv_lhs => rw [← List.take_append_drop s.length (f (s ++ [v]))]
    congr 1
    rw [List.drop_eq_getElem_cons h3, List.drop_eq_nil_of_le (by omega)]
  intro h
  induction h with
  | zero => exact at0
  | succ h ih =>
    intro s hs
    rw [typ_succ_iff]
    refine ⟨at0 s hs, ?_, ?_⟩
    · intro v hv
      obtain ⟨w, hw⟩ := ch s v hv
      exact ⟨w, hw ▸ hb.1 hv, hw ▸ ih _ hv⟩
    · intro w hw
      obtain ⟨t, ht, e⟩ := hb.2.2 hw
      have h1 := (hl t ht).1
      have h2 := (hl t ht).2 s.length
      have hlen : (f s).length = s.length := (hl s hs).1
      rw [e] at h1 h2
      rw [← hlen, List.take_left', hlen] at h2
      swap; · rfl
      have h3 : t.take s.length = s := hb.2.1 (hT.2 t ht _ (List.take_prefix _ _)) hs h2
      have h4 : t.length = s.length + 1 := by simp at h1; omega
      have h5 : t = s ++ [t[s.length]] := by
        conv_lhs => rw [← List.take_append_drop s.length t, h3]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      refine ⟨t[s.length], h5 ▸ ht, ?_⟩
      rw [← h5, ← e]
      exact ih t ht

theorem tree_step {T T' : Set (List V)} (hT : IsTupleTree T) (h : ReductionStep G P T T') :
    IsTupleTree T' ∧ T' ⊆ T := by
  obtain ⟨s, v, v', _, rfl⟩ := h
  refine ⟨⟨⟨hT.1, ?_⟩, ?_⟩, fun t ht => ht.1⟩
  · intro h; have := h.length_le; simp at this
  · intro t ht r hr
    exact ⟨hT.2 t ht.1 r hr, fun h => ht.2 (h.trans hr)⟩

theorem typ_step (hc : ∀ x y, c x = c y ↔ P.part x = P.part y) {T T' : Set (List V)}
    (hT : IsTupleTree T) (hK : ∀ s ∈ T, s.length ≤ K) (h : ReductionStep G P T T') :
    ∀ h, ∀ s ∈ T', typ G c K T h s = typ G c K T' h s := by
  obtain ⟨s, v, v', ⟨h1, h2, hne, f, hf, hf1, hf2⟩, rfl⟩ := h
  intro h
  induction h with
  | zero => intro s hs; rfl
  | succ h ih =>
    intro t ht
    rw [typ_succ_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro w hw
      by_cases hp : (s ++ [v']) <+: t ++ [w]
      · have e : s ++ [v'] = t ++ [w] := by
          rcases List.prefix_concat_iff.1 hp with h | h
          · exact h
          · exact absurd h ht.2
        obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
        cases e2
        refine ⟨v, ⟨h1, ?_⟩, ?_⟩
        · exact not_both hne (List.prefix_refl _)
        · rw [typ_auto hc hT hK hf h _ h2, hf2]
          exact ih _ ⟨h1, not_both hne (List.prefix_refl _)⟩
      · exact ⟨w, ⟨hw, hp⟩, ih _ ⟨hw, hp⟩⟩
    · intro w hw
      exact ⟨w, hw.1, ih _ hw⟩

theorem typ_red (hc : ∀ x y, c x = c y ↔ P.part x = P.part y) {T T' : Set (List V)}
    (hT : IsTupleTree T) (hK : ∀ s ∈ T, s.length ≤ K) (h : IsReduction G P T T') :
    IsTupleTree T' ∧ T' ⊆ T ∧ ∀ h, ∀ s ∈ T', typ G c K T h s = typ G c K T' h s := by
  induction h with
  | refl => exact ⟨hT, subset_rfl, fun _ _ _ => rfl⟩
  | tail _ h ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have := tree_step i1 h
    refine ⟨this.1, this.2.trans i2, fun n s hs => ?_⟩
    rw [i3 n s (this.2 hs)]
    exact typ_step hc i1 (fun s hs => hK s (i2 hs)) h n s hs

theorem MT_tree (k : ℕ) : IsTupleTree (MT V k) :=
  ⟨by simp [MT], fun s hs t ht => le_trans ht.length_le hs⟩

theorem iso_of_typ (hc : ∀ x y, c x = c y ↔ P.part x = P.part y) {T : Set (List V)}
    (hT : IsTupleTree T) {k m : ℕ} (hk : ∀ s ∈ T, s.length ≤ k) (hK : k ≤ K)
    (N : ∀ s v v', m ≤ s.length → ¬ EquivSiblings G P T s v v') :
    ∀ h s s', s ∈ T → s' ∈ T → m ≤ s.length → k ≤ h + s.length →
      typ G c K T h s = typ G c K T h s' → ∃ g g', TI G P T s s' g g' := by
  have hm : ∀ s s', s ∈ T → s' ∈ T → atp G c K s = atp G c K s' → AT G P s s' :=
    fun s s' h h' e => (atp_iff_AT hc ((hk s h).trans hK) ((hk s' h').trans hK)).1 e
  intro h
  induction h with
  | zero =>
    intro s s' hs hs' hm' hks e
    have e1 := hm s s' hs hs' e
    have e2 := hm s' s hs' hs e.symm
    have hl := e1.1
    have z : ∀ s, s.length = k → ∀ t, s ++ t ∈ T → t = [] := by
      intro s hs t ht
      have := hk _ ht
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have l1 : s.length = k := le_antisymm (hk s hs) (by omega)
    have l2 : s'.length = k := by omega
    refine ⟨id, id, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro t ht
      have := z s l1 t ht; subst this
      simpa using ⟨hs', e1⟩
    · intro t ht
      have := z s' l2 t ht; subst this
      simpa using ⟨hs, e2⟩
  | succ h ih =>
    intro s s' hs hs' hm' hks e
    have e0 := atp_of_typ e
    have e1 := hm s s' hs hs' e0
    have e2 := hm s' s hs' hs e0.symm
    have hl := e1.1
    obtain ⟨_, F, B⟩ := typ_succ_iff.1 e
    have uniq : ∀ s : List V, m ≤ s.length → k ≤ h + 1 + s.length → ∀ v v', s ++ [v] ∈ T →
        s ++ [v'] ∈ T → typ G c K T h (s ++ [v]) = typ G c K T h (s ++ [v']) → v = v' := by
      intro s hs hk v v' hv hv' e
      by_contra hne
      obtain ⟨g, g', hg⟩ := ih _ _ hv hv' (by simp; omega) (by simp; omega) e
      exact N s v v' hs (equiv_of_TI hv hv' hne hg)
    have F' : ∀ v, ∃ v', s ++ [v] ∈ T → s' ++ [v'] ∈ T ∧
        typ G c K T h (s ++ [v]) = typ G c K T h (s' ++ [v']) := by
      intro v
      by_cases hv : s ++ [v] ∈ T
      · obtain ⟨v', h⟩ := F v hv; exact ⟨v', fun _ => h⟩
      · exact ⟨v, fun h => absurd h hv⟩
    have B' : ∀ v', ∃ v, s' ++ [v'] ∈ T → s ++ [v] ∈ T ∧
        typ G c K T h (s ++ [v]) = typ G c K T h (s' ++ [v']) := by
      intro v
      by_cases hv : s' ++ [v] ∈ T
      · obtain ⟨v', h⟩ := B v hv; exact ⟨v', fun _ => h⟩
      · exact ⟨v, fun h => absurd h hv⟩
    choose σ hσ using F'
    choose τ hτ using B'
    have στ : ∀ v', s' ++ [v'] ∈ T → σ (τ v') = v' := by
      intro v' hv'
      have a := hτ v' hv'
      have b := hσ _ a.1
      exact uniq s' (by omega) (by omega) _ _ b.1 hv' (b.2.symm.trans a.2)
    have τσ : ∀ v, s ++ [v] ∈ T → τ (σ v) = v := by
      intro v hv
      have a := hσ v hv
      have b := hτ _ a.1
      exact uniq s (by omega) (by omega) _ _ b.1 hv (b.2.trans a.2.symm)
    have I : ∀ v, ∃ gg : (List V → List V) × (List V → List V), s ++ [v] ∈ T →
        TI G P T (s ++ [v]) (s' ++ [σ v]) gg.1 gg.2 := by
      intro v
      by_cases hv : s ++ [v] ∈ T
      · obtain ⟨g, g', hg⟩ := ih _ _ hv (hσ v hv).1 (by simp; omega) (by simp; omega) (hσ v hv).2
        exact ⟨(g, g'), fun _ => hg⟩
      · exact ⟨(id, id), fun h => absurd h hv⟩
    choose gg hgg using I
    let g : List V → List V := fun t => match t with
      | [] => []
      | v :: t => σ v :: (gg v).1 t
    let g' : List V → List V := fun t => match t with
      | [] => []
      | v :: t => τ v :: (gg (τ v)).2 t
    have cs : ∀ (s : List V) v t, s ++ v :: t ∈ T → s ++ [v] ∈ T ∧ (s ++ [v]) ++ t ∈ T := by
      intro s v t ht
      rw [List.append_cons] at ht
      exact ⟨hT.2 _ ht _ (List.prefix_append _ _), ht⟩
    refine ⟨g, g', ?_, ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | nil => simpa [g] using ⟨hs', e1⟩
      | cons v t =>
        obtain ⟨a, b⟩ := cs s v t ht
        obtain ⟨q1, q2, q3, q4⟩ := (hgg v a).1 t b
        refine ⟨?_, by simp [g, q2], ?_, ?_⟩
        · simp only [g]; rw [List.append_cons]; exact q1
        · intro k
          cases k with
          | zero => simp [g]
          | succ k => simp [g, q3]
        · simp only [g]; rw [List.append_cons, List.append_cons s']; exact q4
    · intro t ht
      cases t with
      | nil => simpa [g'] using ⟨hs, e2⟩
      | cons v t =>
        obtain ⟨a, b⟩ := cs s' v t ht
        have H := (hgg (τ v) (hτ v a).1).2.1
        rw [στ v a] at H
        obtain ⟨q1, q2, q3, q4⟩ := H t b
        refine ⟨?_, by simp [g', q2], ?_, ?_⟩
        · simp only [g']; rw [List.append_cons]; exact q1
        · intro k
          cases k with
          | zero => simp [g']
          | succ k => simp [g', q3]
        · simp only [g']; rw [List.append_cons, List.append_cons s]; exact q4
    · intro t ht
      cases t with
      | nil => rfl
      | cons v t =>
        obtain ⟨a, b⟩ := cs s v t ht
        simp only [g, g', τσ v a]
        rw [(hgg v a).2.2.1 t b]
    · intro t ht
      cases t with
      | nil => rfl
      | cons v t =>
        obtain ⟨a, b⟩ := cs s' v t ht
        simp only [g, g', στ v a]
        have H := (hgg (τ v) (hτ v a).1).2.2.2
        rw [στ v a] at H
        rw [H t b]

end Red

end Me6

namespace Me6

open TwinWidthI.FOInterp TwinWidthI.BoolWidth Finset

section Rix

theorem lo_spec {E : ℕ → ℕ → Prop} {k : ℕ} (h : ∃ i, i < k ∧ E i k) :
    sInf {i | i < k ∧ E i k} < k ∧ E (sInf {i | i < k ∧ E i k}) k := Nat.sInf_mem h

open Classical in
/-- Follow smallest smaller neighbours down to a root. -/
noncomputable def rix (E : ℕ → ℕ → Prop) (k : ℕ) : ℕ :=
  if h : ∃ i, i < k ∧ E i k then rix E (sInf {i | i < k ∧ E i k}) else k
termination_by k
decreasing_by exact (lo_spec h).1

variable {E E' : ℕ → ℕ → Prop}

theorem rix_none {k : ℕ} (h : ¬ ∃ i, i < k ∧ E i k) : rix E k = k := by
  rw [rix.eq_1, dif_neg h]

theorem rix_some {k : ℕ} (h : ∃ i, i < k ∧ E i k) :
    rix E k = rix E (sInf {i | i < k ∧ E i k}) := by
  rw [rix.eq_1, dif_pos h]

theorem rix_or (E : ℕ → ℕ → Prop) (k : ℕ) :
    ((¬ ∃ i, i < k ∧ E i k) ∧ rix E k = k) ∨ ∃ i, i < k ∧ E i k ∧ rix E k = rix E i := by
  by_cases h : ∃ i, i < k ∧ E i k
  · exact Or.inr ⟨_, (lo_spec h).1, (lo_spec h).2, rix_some h⟩
  · exact Or.inl ⟨h, rix_none h⟩

theorem rix_congr : ∀ k : ℕ, (∀ i j, i < j → j ≤ k → (E i j ↔ E' i j)) → rix E k = rix E' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H
    have e : {i | i < k ∧ E i k} = {i | i < k ∧ E' i k} := by
      ext i; exact and_congr_right fun hi => H i k hi le_rfl
    by_cases h : ∃ i, i < k ∧ E i k
    · have h' : ∃ i, i < k ∧ E' i k := by
        obtain ⟨i, a, b⟩ := h; exact ⟨i, a, (H i k a le_rfl).1 b⟩
      have := (lo_spec h).1
      rw [rix_some h, rix_some h', ← e]
      exact ih _ this (fun i j hi hj => H i j hi (hj.trans this.le))
    · have h' : ¬ ∃ i, i < k ∧ E' i k := by
        rintro ⟨i, a, b⟩; exact h ⟨i, a, (H i k a le_rfl).2 b⟩
      rw [rix_none h, rix_none h']

theorem rix_le : ∀ k, rix E k ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases rix_or E k with ⟨_, h⟩ | ⟨i, h1, _, h3⟩
    · exact h.le
    · rw [h3]; exact (ih i h1).trans h1.le

theorem rix_idem : ∀ k, rix E (rix E k) = rix E k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases rix_or E k with ⟨_, h⟩ | ⟨i, h1, _, h3⟩
    · rw [h, h]
    · rw [h3]; exact ih i h1

theorem rix_edge {n : ℕ} (tr : ∀ i j k, i < j → j < k → k < n → E i k → E j k → E i j) :
    ∀ k < n, ∀ i < k, E i k → rix E i = rix E k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk i hi he
    rcases rix_or E k with ⟨h, _⟩ | ⟨j, h1, h2, h3⟩
    · exact absurd ⟨i, hi, he⟩ h
    · rw [h3]
      rcases lt_trichotomy i j with h | h | h
      · exact ih j h1 (h1.trans hk) i h (tr i j k h h1 hk he h2)
      · rw [h]
      · exact (ih i hi (hi.trans hk) j h (tr j i k h hi hk h2 he)).symm

end Rix

section Sg
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (ℓ : ℕ)

def Ed (S : List V) (i j : ℕ) : Prop :=
  ∃ X Y, (S[i]?).map P.part = some X ∧ (S[j]?).map P.part = some Y ∧
    (redGraph G P).edist X Y ≤ ((3 ^ (ℓ - (j + 1)) : ℕ) : ℕ∞)

noncomputable def RS (S : List V) (k : ℕ) : Finset V :=
  ((S[rix (Ed G P ℓ S) k]?).map P.part).getD ∅

variable {G P ℓ}

theorem Ed_tr {S : List V} (hS : S.length ≤ ℓ) (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (hk : k < S.length) (h1 : Ed G P ℓ S i k) (h2 : Ed G P ℓ S j k) : Ed G P ℓ S i j := by
  obtain ⟨X, Z, a1, a2, a3⟩ := h1
  obtain ⟨Y, Z', b1, b2, b3⟩ := h2
  rw [a2] at b2; cases b2
  refine ⟨X, Y, a1, b1, ?_⟩
  refine (SimpleGraph.edist_triangle (v := Z)).trans ?_
  rw [SimpleGraph.edist_comm (u := Z)]
  refine (add_le_add a3 b3).trans ?_
  have : 3 ^ (ℓ - (k + 1)) + 3 ^ (ℓ - (k + 1)) ≤ 3 ^ (ℓ - (j + 1)) := by
    have e : 3 ^ (ℓ - (k + 1) + 1) ≤ 3 ^ (ℓ - (j + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at e
    have : 0 ≤ 3 ^ (ℓ - (k + 1)) := Nat.zero_le _
    omega
  exact_mod_cast this

theorem Ed_congr {S S' : List V} {k : ℕ}
    (H : ∀ i ≤ k, (S[i]?).map P.part = (S'[i]?).map P.part) (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    Ed G P ℓ S i j ↔ Ed G P ℓ S' i j := by
  unfold Ed
  rw [H i hi, H j hj]

theorem rix_lem {S S' : List V} {k : ℕ}
    (H : ∀ i ≤ k, (S[i]?).map P.part = (S'[i]?).map P.part) :
    rix (Ed G P ℓ S) k = rix (Ed G P ℓ S') k := by
  apply rix_congr
  intro i j hi hj
  exact Ed_congr H i j (hi.le.trans hj) hj

theorem RS_congr {S S' : List V} {k : ℕ}
    (H : ∀ i ≤ k, (S[i]?).map P.part = (S'[i]?).map P.part) : RS G P ℓ S k = RS G P ℓ S' k := by
  unfold RS
  rw [← rix_lem H, H _ (rix_le k)]

theorem RS_append {S R : List V} {k : ℕ} (hk : k < S.length) :
    RS G P ℓ (S ++ R) k = RS G P ℓ S k :=
  RS_congr fun i hi => by rw [List.getElem?_append_left (by omega)]

theorem RS_parts {S S' : List V} (h : S.map P.part = S'.map P.part) (k : ℕ) :
    RS G P ℓ S k = RS G P ℓ S' k :=
  RS_congr fun i _ => by rw [← List.getElem?_map, ← List.getElem?_map, h]

theorem RS_mem {S : List V} {k : ℕ} (hk : k < S.length) : RS G P ℓ S k ∈ P.parts := by
  have : rix (Ed G P ℓ S) k < S.length := (rix_le k).trans_lt hk
  simp only [RS, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]
  exact P.part_mem.2 (mem_univ _)

theorem Ed_of_eq {S : List V} {i j : ℕ} {x y : V} (h1 : S[i]? = some x) (h2 : S[j]? = some y)
    (h : P.part x = P.part y) : Ed G P ℓ S i j :=
  ⟨P.part x, P.part y, by simp [h1], by simp [h2], by rw [h]; simp⟩

theorem RS_inj {S : List V} (hS : S.length ≤ ℓ) {j k : ℕ} (hj : j < S.length) (hk : k < S.length) :
    RS G P ℓ S j = RS G P ℓ S k ↔ rix (Ed G P ℓ S) j = rix (Ed G P ℓ S) k := by
  constructor
  · intro h
    have h1 : rix (Ed G P ℓ S) j < S.length := (rix_le j).trans_lt hj
    have h2 : rix (Ed G P ℓ S) k < S.length := (rix_le k).trans_lt hk
    simp only [RS, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
      Option.getD_some] at h
    rcases lt_trichotomy (rix (Ed G P ℓ S) j) (rix (Ed G P ℓ S) k) with c | c | c
    · have := rix_edge (Ed_tr (G := G) (P := P) hS) _ h2 _ c
        (Ed_of_eq (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2) h)
      rwa [rix_idem, rix_idem] at this
    · exact c
    · have := rix_edge (Ed_tr (G := G) (P := P) hS) _ h1 _ c
        (Ed_of_eq (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1) h.symm)
      rw [rix_idem, rix_idem] at this
      exact this.symm
  · intro h; unfold RS; rw [h]

theorem sg_adj {S : List V} {j k : Fin S.length} (h : j < k) :
    (seqGraph G P ℓ S).Adj j k ↔ Ed G P ℓ S j k := by
  simp only [seqGraph, SimpleGraph.fromRel_adj, Ed]
  constructor
  · rintro ⟨_, h' | h'⟩
    · exact ⟨_, _, by simp, by simp, h'.2⟩
    · exact absurd h'.1 (not_lt.2 h.le)
  · rintro ⟨X, Y, h1, h2, h3⟩
    simp at h1 h2
    subst h1; subst h2
    exact ⟨h.ne, Or.inl ⟨h, h3⟩⟩

theorem sg_reach {S : List V} (hS : S.length ≤ ℓ) (j k : Fin S.length) :
    (seqGraph G P ℓ S).Reachable j k ↔ rix (Ed G P ℓ S) j = rix (Ed G P ℓ S) k := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b c ha _ ih =>
      refine Eq.trans ?_ ih
      rcases lt_or_gt_of_ne ha.ne with h | h
      · exact rix_edge (Ed_tr hS) _ b.2 _ h ((sg_adj h).1 ha)
      · exact (rix_edge (Ed_tr hS) _ a.2 _ h ((sg_adj h).1 ha.symm)).symm
  · have key : ∀ k : ℕ, ∀ hk : k < S.length, (seqGraph G P ℓ S).Reachable ⟨k, hk⟩
        ⟨rix (Ed G P ℓ S) k, (rix_le k).trans_lt hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases rix_or (Ed G P ℓ S) k with ⟨_, h⟩ | ⟨i, h1, h2, h3⟩
        · simp only [h]; rfl
        · have a : (seqGraph G P ℓ S).Adj ⟨i, h1.trans hk⟩ ⟨k, hk⟩ :=
            (sg_adj (by exact h1)).2 h2
          simp only [h3]
          exact a.symm.reachable.trans (ih i h1 _)
    intro h
    have a := key j j.2
    have b := key k k.2
    simp only [h] at a
    exact a.trans b.symm

theorem lroot_eq {S : List V} (hS : S.length ≤ ℓ) (k : Fin S.length) :
    localRoot G P ℓ S k = RS G P ℓ S k := by
  classical
  have h2 : rix (Ed G P ℓ S) k < S.length := (rix_le _).trans_lt k.2
  have : lrootIdx G P ℓ S k = ⟨rix (Ed G P ℓ S) k, h2⟩ := by
    unfold lrootIdx
    apply le_antisymm
    · apply min'_le
      simp only [mem_filter, mem_univ, true_and]
      rw [sg_reach hS]; exact rix_idem _
    · apply le_min'
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [sg_reach hS] at hj
      rw [Fin.le_def]
      simp only [← hj]
      exact rix_le _
  unfold localRoot RS
  simp only [this, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some]
  rfl

/-- Indices with local root `X`. -/
noncomputable def Ix (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (ℓ : ℕ)
    (S : List V) (X : Finset V) : List ℕ :=
  (List.range S.length).filter fun k => decide (RS G P ℓ S k = X)

/-- The subtuple of entries with local root `X`. -/
noncomputable def sub (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (ℓ : ℕ)
    (S : List V) (X : Finset V) : List V :=
  (Ix G P ℓ S X).filterMap fun k => S[k]?

theorem mem_Ix {S : List V} {X : Finset V} {k : ℕ} :
    k ∈ Ix G P ℓ S X ↔ k < S.length ∧ RS G P ℓ S k = X := by
  simp [Ix]

theorem fm_get {S : List V} : ∀ (I : List ℕ), (∀ i ∈ I, i < S.length) → ∀ j : ℕ,
    (I.filterMap fun k => S[k]?)[j]? = (I[j]?).bind fun k => S[k]?
  | [], _, j => by simp
  | i :: I, h, j => by
    have hi := h i (by simp)
    have e : (List.filterMap (fun k => S[k]?) (i :: I)) = S[i] :: I.filterMap fun k => S[k]? := by
      rw [List.filterMap_cons]; simp [List.getElem?_eq_getElem hi]
    rw [e]
    cases j with
    | zero => simp [List.getElem?_eq_getElem hi]
    | succ j =>
      simp only [List.getElem?_cons_succ]
      exact fm_get I (fun i hi => h i (List.mem_cons_of_mem _ hi)) j

theorem sub_get {S : List V} (X : Finset V) (j : ℕ) :
    (sub G P ℓ S X)[j]? = ((Ix G P ℓ S X)[j]?).bind fun k => S[k]? :=
  fm_get _ (fun _ hi => (mem_Ix.1 hi).1) j

theorem comp_eq {S : List V} (hS : S.length ≤ ℓ) (k : Fin S.length) :
    compSubtuple G P ℓ S k = sub G P ℓ S (RS G P ℓ S k) := by
  classical
  unfold compSubtuple sub Ix
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.filterMap_map]
  have : ((fun k => S[k]?) ∘ fun (j : Fin S.length) => (j : ℕ)) = some ∘ fun j : Fin S.length => S[j] := by
    funext j; simp
  rw [this, List.filterMap_eq_map]
  congr 1
  apply List.filter_congr
  intro j _
  simp only [Function.comp, decide_eq_decide]
  rw [sg_reach hS, RS_inj hS j.2 k.2]

theorem Ix_snoc {S : List V} {v : V} {X : Finset V} : Ix G P ℓ (S ++ [v]) X =
    Ix G P ℓ S X ++ if RS G P ℓ (S ++ [v]) S.length = X then [S.length] else [] := by
  unfold Ix
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [RS_append (List.mem_range.1 hi)]
  · by_cases h : RS G P ℓ (S ++ [v]) S.length = X <;> simp [h]

theorem sub_snoc {S : List V} {v : V} {X : Finset V} : sub G P ℓ (S ++ [v]) X =
    sub G P ℓ S X ++ if RS G P ℓ (S ++ [v]) S.length = X then [v] else [] := by
  unfold sub
  rw [Ix_snoc, List.filterMap_append]
  congr 1
  · apply List.filterMap_congr
    intro i hi
    rw [List.getElem?_append_left (mem_Ix.1 hi).1]
  · by_cases h : RS G P ℓ (S ++ [v]) S.length = X <;> simp [h]

theorem sub_pos {S : List V} {v : V} {X : Finset V} (h : RS G P ℓ (S ++ [v]) S.length = X) :
    sub G P ℓ (S ++ [v]) X = sub G P ℓ S X ++ [v] := by rw [sub_snoc, if_pos h]

theorem sub_neg {S : List V} {v : V} {X : Finset V} (h : RS G P ℓ (S ++ [v]) S.length ≠ X) :
    sub G P ℓ (S ++ [v]) X = sub G P ℓ S X := by rw [sub_snoc, if_neg h, List.append_nil]

theorem sub_nil (X : Finset V) : sub G P ℓ [] X = [] := by simp [sub, Ix]

theorem sub_len {S : List V} {X : Finset V} : (sub G P ℓ S X).length ≤ S.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  refine (List.length_filter_le _ _).trans ?_
  simp

theorem sub_mono {S R : List V} {X : Finset V} (h : S <+: R) :
    sub G P ℓ S X <+: sub G P ℓ R X := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t v ih =>
    rw [← List.append_assoc, sub_snoc]
    exact ih.trans (List.prefix_append _ _)

theorem sub_empty {S : List V} {X : Finset V} (h : ∀ k < S.length, RS G P ℓ S k ≠ X) :
    sub G P ℓ S X = [] := by
  have : Ix G P ℓ S X = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro k hk
    exact h k (mem_Ix.1 hk).1 (mem_Ix.1 hk).2
  rw [sub, this]; rfl

theorem conn_iff {S : List V} (hS : S.length ≤ ℓ) {X : Finset V} (hX : X ∈ P.parts) :
    IsConnectedTuple G P ℓ S X ↔ S ≠ [] ∧ ∀ k < S.length, RS G P ℓ S k = X := by
  have r0 : rix (Ed G P ℓ S) 0 = 0 := Nat.le_zero.1 (rix_le 0)
  have R0 : ∀ h : 0 < S.length, RS G P ℓ S 0 = P.part S[0] := by
    intro h; simp [RS, r0, List.getElem?_eq_getElem h]
  constructor
  · rintro ⟨hc, h0, hm⟩
    refine ⟨List.ne_nil_of_length_pos h0, fun k hk => ?_⟩
    have := (sg_reach hS ⟨k, hk⟩ ⟨0, h0⟩).1 (hc.preconnected _ _)
    rw [(RS_inj hS hk h0).2 this, R0 h0]
    exact P.part_eq_of_mem hX hm
  · rintro ⟨hne, h⟩
    have h0 := List.length_pos_of_ne_nil hne
    haveI : Nonempty (Fin S.length) := ⟨⟨0, h0⟩⟩
    refine ⟨⟨fun j k => (sg_reach hS j k).2 ?_⟩, h0, ?_⟩
    · exact (RS_inj hS j.2 k.2).1 ((h j j.2).trans (h k k.2).symm)
    · have := h 0 h0
      rw [R0 h0] at this
      rw [← this]; exact P.mem_part (mem_univ _)

theorem sub_root (X : Finset V) : ∀ S : List V, S.length ≤ ℓ →
    ∀ k < (sub G P ℓ S X).length, RS G P ℓ (sub G P ℓ S X) k = X := by
  intro S
  induction S using List.reverseRecOn with
  | nil => intro _ k hk; simp [sub_nil] at hk
  | append_singleton S v ih =>
    intro hS k hk
    have hS' : S.length + 1 ≤ ℓ := by simpa using hS
    have ih := ih (by omega)
    by_cases h : RS G P ℓ (S ++ [v]) S.length = X
    swap
    · rw [sub_neg h] at hk ⊢; exact ih k hk
    rw [sub_pos h] at hk ⊢
    have hk' : k < (sub G P ℓ S X).length + 1 := by simpa using hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk1 | rfl
    · rw [RS_append hk1]; exact ih k hk1
    set Z := sub G P ℓ S X with hZ
    have hZl : Z.length ≤ S.length := sub_len
    rcases rix_or (Ed G P ℓ (S ++ [v])) S.length with ⟨n1, n2⟩ | ⟨i, i1, i2, i3⟩
    · have pv : P.part v = X := by
        rw [← h]; simp [RS, n2]
      have hZn : Z = [] := by
        apply sub_empty
        intro j hj hjX
        apply n1
        have hr : rix (Ed G P ℓ S) j < S.length := (rix_le j).trans_lt hj
        refine ⟨rix (Ed G P ℓ S) j, hr, ?_⟩
        refine Ed_of_eq (x := S[rix (Ed G P ℓ S) j]) (y := v) ?_ (by simp) ?_
        · rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
        · rw [pv, ← hjX]; simp [RS, List.getElem?_eq_getElem hr]
      rw [hZn]
      have r0 : rix (Ed G P ℓ ([] ++ [v])) 0 = 0 := Nat.le_zero.1 (rix_le 0)
      simp only [RS, List.length_nil, r0]
      simpa using pv
    · have hiX : RS G P ℓ S i = X := by
        rw [← RS_append (R := [v]) i1, ← h]
        exact (RS_inj hS (by simp; omega) (by simp)).2 i3.symm
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 (mem_Ix.2 ⟨i1, hiX⟩)
      have hbS := sub_get (G := G) (P := P) (ℓ := ℓ) (S := S) X b
      rw [hb, Option.bind_some, List.getElem?_eq_getElem i1, ← hZ] at hbS
      have hbl : b < Z.length := (List.getElem?_eq_some_iff.1 hbS).1
      obtain ⟨X1, Y1, e1, e2, e3⟩ := i2
      have hE : Ed G P ℓ (Z ++ [v]) b Z.length := by
        refine ⟨X1, Y1, ?_, ?_, e3.trans ?_⟩
        · rw [List.getElem?_append_left hbl, hbS]
          rwa [List.getElem?_append_left i1, List.getElem?_eq_getElem i1] at e1
        · simpa using e2
        · have : 3 ^ (ℓ - (S.length + 1)) ≤ 3 ^ (ℓ - (Z.length + 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
      have hl : (Z ++ [v]).length ≤ ℓ := by simp; omega
      have := rix_edge (Ed_tr hl) Z.length (by simp) b hbl hE
      rw [← (RS_inj hl (by simp; omega) (by simp)).2 this, RS_append hbl]
      exact ih b hbl

theorem sub_conn {S : List V} (hS : S.length ≤ ℓ) {X : Finset V} (hX : X ∈ P.parts) :
    sub G P ℓ S X ∈ MTX G P ℓ X := by
  have hl : (sub G P ℓ S X).length ≤ ℓ := sub_len.trans hS
  refine ⟨hl, ?_⟩
  by_cases h : sub G P ℓ S X = []
  · exact Or.inl h
  · exact Or.inr ((conn_iff hl hX).2 ⟨h, sub_root X S hS⟩)

theorem conn_prefix {S R : List V} (hS : S.length ≤ ℓ) {X : Finset V} (hX : X ∈ P.parts)
    (h : IsConnectedTuple G P ℓ S X) (hR : R <+: S) (hne : R ≠ []) :
    IsConnectedTuple G P ℓ R X := by
  obtain ⟨t, rfl⟩ := hR
  have hl : R.length ≤ ℓ := by simp at hS; omega
  rw [conn_iff hl hX]
  refine ⟨hne, fun k hk => ?_⟩
  rw [← RS_append (R := t) hk]
  exact ((conn_iff hS hX).1 h).2 k (by simp; omega)

theorem restrict_tree {T : Set (List V)} (hT : IsTupleTree T) (hTl : T ⊆ MT V ℓ) {X : Finset V}
    (hX : X ∈ P.parts) : IsTupleTree (restrictTo G P ℓ T X) := by
  refine ⟨⟨hT.1, Or.inl rfl⟩, ?_⟩
  rintro s ⟨hs, hs'⟩ t ht
  refine ⟨hT.2 s hs t ht, ?_⟩
  by_cases h : t = []
  · exact Or.inl h
  · right
    rcases hs' with rfl | hs'
    · exact absurd (List.prefix_nil.1 ht) h
    · exact conn_prefix (hTl hs) hX hs' ht h

theorem MTX_tree {X : Finset V} (hX : X ∈ P.parts) : IsTreeIn G P ℓ X (MTX G P ℓ X) :=
  ⟨restrict_tree (MT_tree ℓ) subset_rfl hX, subset_rfl⟩

theorem auto_parts {T : Set (List V)} {f : List V → List V} (hf : IsAuto G P T f) {s : List V}
    (hs : s ∈ T) : (f s).map P.part = s.map P.part := by
  have hl := (hf.2.1 s hs).1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hi : i < s.length
  · have hi' : i < (f s).length := by omega
    have := (hf.2.2 s hs i i _ _ _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi')).2.2
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi']
    simp [this]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem conn_parts {S S' : List V} (hS : S.length ≤ ℓ) (h : S.map P.part = S'.map P.part)
    {X : Finset V} (hX : X ∈ P.parts) (hc : IsConnectedTuple G P ℓ S X) :
    IsConnectedTuple G P ℓ S' X := by
  have hl : S.length = S'.length := by simpa using congrArg List.length h
  rw [conn_iff hS hX] at hc
  rw [conn_iff (hl ▸ hS) hX]
  refine ⟨?_, fun k hk => ?_⟩
  · intro h; apply hc.1; apply List.eq_nil_of_length_eq_zero; rw [hl, h]; rfl
  · rw [← RS_parts h]; exact hc.2 k (by omega)

theorem T7_11 (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (T Tr : Set (List V))
    (hT : IsTupleTree T) (hTℓ : T ⊆ MT V ℓ) (X : Finset V) (hX : X ∈ P.parts)
    (hTr : IsReduction G P T Tr) :
    IsReduction G P (restrictTo G P ℓ T X) (restrictTo G P ℓ Tr X) := by
  suffices h : IsTupleTree Tr ∧ Tr ⊆ T ∧
      IsReduction G P (restrictTo G P ℓ T X) (restrictTo G P ℓ Tr X) from h.2.2
  induction hTr with
  | refl => exact ⟨hT, subset_rfl, Relation.ReflTransGen.refl⟩
  | @tail T1 T2 _ hst ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have ht := tree_step i1 hst
    refine ⟨ht.1, ht.2.trans i2, ?_⟩
    obtain ⟨s, v, v', ⟨h1, h2, hne, f, hf, hf1, hf2⟩, rfl⟩ := hst
    have hl : ∀ t ∈ T1, t.length ≤ ℓ := fun t ht => hTℓ (i2 ht)
    by_cases hx : s ++ [v'] ∈ restrictTo G P ℓ T1 X
    · refine i3.tail ⟨s, v, v', ⟨?_, hx, hne, f, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, hf1, hf2⟩, ?_⟩
      · refine ⟨h1, Or.inr ?_⟩
        rcases hx.2 with h | h
        · simp at h
        · refine conn_parts (hl _ h2) ?_ hX h
          rw [← auto_parts hf h2, hf2]
      · rintro t ⟨a, b⟩
        refine ⟨hf.1.1 a, ?_⟩
        rcases b with rfl | b
        · left; exact List.eq_nil_of_length_eq_zero (hf.2.1 _ a).1
        · right; exact conn_parts (hl _ a) (auto_parts hf a).symm hX b
      · intro a ha b hb e; exact hf.1.2.1 ha.1 hb.1 e
      · rintro t ⟨a, b⟩
        obtain ⟨u, hu, rfl⟩ := hf.1.2.2 a
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        rcases b with b | b
        · left; apply List.eq_nil_of_length_eq_zero; rw [← (hf.2.1 _ hu).1, b]; rfl
        · right; exact conn_parts (hl _ a) (auto_parts hf hu) hX b
      · intro t ht; exact hf.2.1 t ht.1
      · intro t ht; exact hf.2.2 t ht.1
      · ext t
        simp only [restrictTo, Set.mem_setOf_eq]
        tauto
    · convert i3 using 1
      ext t
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      · intro ht
        refine ⟨⟨ht.1, fun hp => hx ?_⟩, ht.2⟩
        exact (restrict_tree i1 (i2.trans hTℓ) hX).2 t ht _ hp

end Sg

end Me6

open TwinWidthI.FOInterp
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) (T Tr : Set (List V))
    (hT : IsTupleTree T) (hTℓ : T ⊆ MT V ℓ) (X : Finset V) (hX : X ∈ P.parts)
    (hTr : IsReduction G P T Tr) :
    IsReduction G P (restrictTo G P ℓ T X) (restrictTo G P ℓ Tr X) := by
  exact Me6.T7_11 P ℓ T Tr hT hTℓ X hX hTr
