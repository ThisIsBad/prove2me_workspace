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

section EF
variable {V : Type*} {C C' : Type*}

/-- `R`, a set of pairs, is a partial isomorphism preserving the colour `c`. -/
def PI (G : SimpleGraph V) (c : V → C) (R : Set (V × V)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ G.Adj p.2 q.2) ∧ c p.1 = c p.2

/-- Duplicator wins the `h`-round game from `R`, moves restricted to `D`. -/
def EF (G : SimpleGraph V) (c : V → C) (D : Set V) : ℕ → Set (V × V) → Prop
  | 0, R => PI G c R
  | h + 1, R => PI G c R ∧ (∀ w ∈ D, ∃ w' ∈ D, EF G c D h (insert (w, w') R)) ∧
      (∀ w' ∈ D, ∃ w ∈ D, EF G c D h (insert (w, w') R))

variable {G : SimpleGraph V} {c : V → C} {c' : V → C'} {D : Set V}

theorem EF.pi {h : ℕ} {R : Set (V × V)} (H : EF G c D h R) : PI G c R := by
  cases h with
  | zero => exact H
  | succ h => exact H.1

theorem PI.mono {R R' : Set (V × V)} (H : PI G c R) (hR : R' ⊆ R) : PI G c R' :=
  fun p hp q hq => H p (hR hp) q (hR hq)

theorem EF.mono : ∀ {h : ℕ} {R R' : Set (V × V)}, EF G c D h R → R' ⊆ R → EF G c D h R'
  | 0, _, _, H, hR => PI.mono H hR
  | h + 1, _, _, H, hR => by
    refine ⟨H.1.mono hR, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨w', h1, h2⟩ := H.2.1 w hw
      exact ⟨w', h1, h2.mono (Set.insert_subset_insert hR)⟩
    · obtain ⟨w', h1, h2⟩ := H.2.2 w hw
      exact ⟨w', h1, h2.mono (Set.insert_subset_insert hR)⟩

theorem EF.pred : ∀ {h : ℕ} {R : Set (V × V)}, EF G c D (h + 1) R → EF G c D h R
  | 0, _, H => H.1
  | h + 1, _, H => by
    refine ⟨H.1, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨w', h1, h2⟩ := H.2.1 w hw
      exact ⟨w', h1, h2.pred⟩
    · obtain ⟨w', h1, h2⟩ := H.2.2 w hw
      exact ⟨w', h1, h2.pred⟩

theorem EF.le {h h' : ℕ} {R : Set (V × V)} (H : EF G c D h R) (hh : h' ≤ h) : EF G c D h' R := by
  induction hh with
  | refl => exact H
  | step _ ih => exact ih H.pred

/-- Change of colours. -/
theorem EF.color (hc : ∀ x y, c x = c y → c' x = c' y) :
    ∀ {h : ℕ} {R : Set (V × V)}, EF G c D h R → EF G c' D h R := by
  have pc : ∀ {R : Set (V × V)}, PI G c R → PI G c' R := fun H p hp q hq =>
    ⟨(H p hp q hq).1, (H p hp q hq).2.1, hc _ _ (H p hp q hq).2.2⟩
  intro h
  induction h with
  | zero => exact fun H => pc H
  | succ h ih =>
    intro R H
    refine ⟨pc H.1, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨w', h1, h2⟩ := H.2.1 w hw
      exact ⟨w', h1, ih h2⟩
    · obtain ⟨w', h1, h2⟩ := H.2.2 w hw
      exact ⟨w', h1, ih h2⟩

theorem EF.colorD (hc : ∀ x ∈ D, ∀ y ∈ D, c x = c y → c' x = c' y) :
    ∀ {h : ℕ} {R : Set (V × V)}, (∀ p ∈ R, p.1 ∈ D ∧ p.2 ∈ D) → EF G c D h R → EF G c' D h R := by
  have pc : ∀ {R : Set (V × V)}, (∀ p ∈ R, p.1 ∈ D ∧ p.2 ∈ D) → PI G c R → PI G c' R :=
    fun hR H p hp q hq =>
    ⟨(H p hp q hq).1, (H p hp q hq).2.1, hc _ (hR p hp).1 _ (hR p hp).2 (H p hp q hq).2.2⟩
  intro h
  induction h with
  | zero => exact fun hR H => pc hR H
  | succ h ih =>
    intro R hR H
    refine ⟨pc hR H.1, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨w', h1, h2⟩ := H.2.1 w hw
      refine ⟨w', h1, ih ?_ h2⟩
      rintro p (rfl | hp)
      · exact ⟨hw, h1⟩
      · exact hR p hp
    · obtain ⟨w', h1, h2⟩ := H.2.2 w hw
      refine ⟨w', h1, ih ?_ h2⟩
      rintro p (rfl | hp)
      · exact ⟨h1, hw⟩
      · exact hR p hp

/-- Restricting the game to a union of colour classes. -/
theorem EF.restrict (hD : ∀ x y, c x = c y → x ∈ D → y ∈ D) :
    ∀ {h : ℕ} {R : Set (V × V)}, EF G c Set.univ h R → EF G c D h R := by
  intro h
  induction h with
  | zero => exact fun H => H
  | succ h ih =>
    intro R H
    refine ⟨H.1, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨w', _, h2⟩ := H.2.1 w trivial
      have := (h2.pi _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)).2.2
      exact ⟨w', hD _ _ this hw, ih h2⟩
    · obtain ⟨w', _, h2⟩ := H.2.2 w trivial
      have := (h2.pi _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)).2.2
      exact ⟨w', hD _ _ this.symm hw, ih h2⟩

/-- Pairs of corresponding entries. -/
def prs (s s' : List V) : Set (V × V) := {p | p ∈ s.zip s'}

theorem prs_snoc {s s' : List V} (h : s.length = s'.length) (w w' : V) :
    prs (s ++ [w]) (s' ++ [w']) = insert (w, w') (prs s s') := by
  ext p
  simp only [prs, List.zip_append h, Set.mem_setOf_eq, List.mem_append, Set.mem_insert_iff]
  simp [or_comm]

theorem mem_prs {s s' : List V} {p : V × V} :
    p ∈ prs s s' ↔ ∃ i : ℕ, s[i]? = some p.1 ∧ s'[i]? = some p.2 := by
  simp only [prs, Set.mem_setOf_eq, List.mem_iff_getElem?, List.getElem?_zip_eq_some]

/-- Tuples with entries in `D`. -/
def TD (D : Set V) : Set (List V) := {s | ∀ x ∈ s, x ∈ D}

theorem atp_iff_PI {K : ℕ} {s s' : List V} (hs : s.length ≤ K) (h : s.length = s'.length) :
    atp G c K s = atp G c K s' ↔ PI G c (prs s s') := by
  rw [atp_eq_iff hs (h ▸ hs)]
  constructor
  · rintro ⟨_, H⟩ p hp q hq
    obtain ⟨a, a1, a2⟩ := mem_prs.1 hp
    obtain ⟨b, b1, b2⟩ := mem_prs.1 hq
    exact H a b _ _ _ _ a1 b1 a2 b2
  · intro H
    refine ⟨h.symm, ?_⟩
    intro a b x y x' y' h1 h2 h3 h4
    exact H (x, x') (mem_prs.2 ⟨a, h1, h3⟩) (y, y') (mem_prs.2 ⟨b, h2, h4⟩)

theorem typ_iff_EF {K : ℕ} : ∀ {h : ℕ} {s s' : List V}, s.length + h ≤ K →
    s.length = s'.length → s ∈ TD D → s' ∈ TD D →
    (typ G c K (TD D) h s = typ G c K (TD D) h s' ↔ EF G c D h (prs s s')) := by
  have ext : ∀ {s : List V}, s ∈ TD D → ∀ w, s ++ [w] ∈ TD D ↔ w ∈ D := by
    intro s hs w
    constructor
    · intro h; exact h w (by simp)
    · intro h x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton.1 hx]; exact h
  intro h
  induction h with
  | zero => intro s s' hs hl _ _; exact atp_iff_PI (by omega) hl
  | succ h ih =>
    intro s s' hs hl h1 h2
    rw [typ_succ_iff, atp_iff_PI (by omega) hl]
    simp only [EF, ext h1, ext h2]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · refine forall_congr' fun w => forall_congr' fun hw => exists_congr fun w' => ?_
      refine and_congr_right fun hw' => ?_
      rw [ih (by simp; omega) (by simp [hl]) ((ext h1 w).2 hw) ((ext h2 w').2 hw'), prs_snoc hl]
    · refine forall_congr' fun w' => forall_congr' fun hw' => exists_congr fun w => ?_
      refine and_congr_right fun hw => ?_
      rw [ih (by simp; omega) (by simp [hl]) ((ext h1 w).2 hw) ((ext h2 w').2 hw'), prs_snoc hl]

theorem TD_univ : TD (Set.univ : Set V) = Set.univ := by
  ext s; simp [TD]

theorem typ_univ_iff_EF {K : ℕ} {h : ℕ} {s s' : List V} (hs : s.length + h ≤ K)
    (hl : s.length = s'.length) :
    typ G c K Set.univ h s = typ G c K Set.univ h s' ↔ EF G c Set.univ h (prs s s') := by
  have := typ_iff_EF (G := G) (c := c) (D := Set.univ) hs hl (by simp [TD]) (by simp [TD])
  rwa [TD_univ] at this

theorem typ_MT {K k : ℕ} : ∀ {h : ℕ} {s : List V}, s.length + h ≤ k →
    typ G c K (MT V k) h s = typ G c K Set.univ h s := by
  intro h
  induction h with
  | zero => intro s _; rfl
  | succ h ih =>
    intro s hs
    have : ∀ v, s ++ [v] ∈ MT V k := fun v => by simp [MT]; omega
    rw [typ_succ_iff]
    exact ⟨rfl, fun v _ => ⟨v, trivial, ih (by simp; omega)⟩,
      fun v _ => ⟨v, this v, ih (by simp; omega)⟩⟩

theorem prs_single (x y : V) : prs [x] [y] = {(x, y)} := by
  ext p; simp [prs]

open FirstOrder FirstOrder.Language in
theorem fo_iff {α : Type*} {n : ℕ} (φ : Language.graph.BoundedFormula α n) :
    letI := G.structure
    ∀ h, qdepth φ ≤ h → ∀ (R : Set (V × V)) (v v' : α → V) (xs xs' : Fin n → V),
      EF G c Set.univ h R → (∀ a, (v a, v' a) ∈ R) → (∀ i, (xs i, xs' i) ∈ R) →
      (φ.Realize v xs ↔ φ.Realize v' xs') := by
  letI := G.structure
  have tm : ∀ {n : ℕ} (t : Language.graph.Term (α ⊕ Fin n)) (R : Set (V × V)) (v v' : α → V)
      (xs xs' : Fin n → V), (∀ a, (v a, v' a) ∈ R) → (∀ i, (xs i, xs' i) ∈ R) →
      (t.realize (Sum.elim v xs), t.realize (Sum.elim v' xs')) ∈ R := by
    intro n t R v v' xs xs' h1 h2
    cases t with
    | var a => cases a with
      | inl a => exact h1 a
      | inr a => exact h2 a
    | func f _ => exact isEmptyElim f
  induction φ with
  | falsum => intro h _ R v v' xs xs' _ _ _; exact Iff.rfl
  | equal t1 t2 =>
    intro h _ R v v' xs xs' H h1 h2
    simp only [BoundedFormula.Realize]
    exact (H.pi _ (tm t1 R v v' xs xs' h1 h2) _ (tm t2 R v v' xs xs' h1 h2)).1
  | rel r ts =>
    intro h _ R v v' xs xs' H h1 h2
    cases r
    have := (H.pi _ (tm (ts 0) R v v' xs xs' h1 h2) _ (tm (ts 1) R v v' xs xs' h1 h2)).2.1
    exact this
  | imp a b iha ihb =>
    intro h hh R v v' xs xs' H h1 h2
    simp only [qdepth] at hh
    simp only [BoundedFormula.Realize]
    rw [iha h (by omega) R v v' xs xs' H h1 h2, ihb h (by omega) R v v' xs xs' H h1 h2]
  | all a ih =>
    intro h hh R v v' xs xs' H h1 h2
    simp only [qdepth] at hh
    obtain ⟨h, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    have e : ∀ w w', (∀ i, (Fin.snoc (α := fun _ => V) xs w i, Fin.snoc (α := fun _ => V) xs' w' i) ∈ insert (w, w') R) := by
      intro w w' i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]; exact Or.inr (h2 i)
    simp only [BoundedFormula.Realize]
    constructor
    · intro A w'
      obtain ⟨w, _, hw⟩ := H.2.2 w' trivial
      exact (ih h (by omega) _ v v' _ _ hw (fun a => Or.inr (h1 a)) (e w w')).1 (A w)
    · intro A w
      obtain ⟨w', _, hw⟩ := H.2.1 w trivial
      exact (ih h (by omega) _ v v' _ _ hw (fun a => Or.inr (h1 a)) (e w w')).2 (A w')

open FirstOrder FirstOrder.Language in
theorem fo2 (φ : Language.graph.Formula (Fin 2)) {h : ℕ} (hφ : qdepth φ ≤ h)
    {R : Set (V × V)} (H : EF G c Set.univ h R) {x y x' y' : V} (h1 : (x, x') ∈ R)
    (h2 : (y, y') ∈ R) :
    letI := G.structure
    φ.Realize ![x, y] ↔ φ.Realize ![x', y'] := by
  letI := G.structure
  refine fo_iff φ h hφ R _ _ _ _ H ?_ (fun i => i.elim0)
  intro a
  fin_cases a
  · exact h1
  · exact h2

end EF

section Loc
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {P : Finpartition (univ : Finset V)}

theorem part_eq_of_mem {X : Finset V} (hX : X ∈ P.parts) {x : V} (hx : x ∈ X) : P.part x = X :=
  P.part_eq_of_mem hX hx

theorem far_adj {x y x' y' : V} (h : 1 < (redGraph G P).edist (P.part x) (P.part y))
    (hx : P.part x' = P.part x) (hy : P.part y' = P.part y) :
    P.part x ≠ P.part y ∧ (G.Adj x y ↔ G.Adj x' y') := by
  have ne : P.part x ≠ P.part y := by
    intro e; rw [e] at h; simp at h
  refine ⟨ne, ?_⟩
  have na : ¬ (redGraph G P).Adj (P.part x) (P.part y) := by
    intro ha
    rw [SimpleGraph.edist_eq_one_iff_adj.2 ha] at h
    exact lt_irrefl _ h
  have hom : Homogeneous G (P.part x) (P.part y) := by
    by_contra hh
    exact na ⟨P.part_mem.2 (mem_univ _), P.part_mem.2 (mem_univ _), ne, hh⟩
  have mx := P.mem_part (mem_univ x)
  have my := P.mem_part (mem_univ y)
  have mx' : x' ∈ P.part x := hx ▸ P.mem_part (mem_univ x')
  have my' : y' ∈ P.part y := hy ▸ P.mem_part (mem_univ y')
  rcases hom with h | h
  · exact iff_of_true (h _ mx _ my) (h _ mx' _ my')
  · exact iff_of_false (h _ mx _ my) (h _ mx' _ my')

theorem loc (X : Finset V) (R : ℕ) : ∀ (h r : ℕ) (A B : Set (V × V)), r + 2 ^ h ≤ R →
    EF G P.part {w | (redGraph G P).edist X (P.part w) ≤ (R : ℕ∞)} h A →
    (∀ p ∈ A, (redGraph G P).edist X (P.part p.1) ≤ (r : ℕ∞)) → (∀ p ∈ B, p.1 = p.2) →
    (∀ p ∈ A, ∀ q ∈ B, ((2 ^ h : ℕ) : ℕ∞) < (redGraph G P).edist (P.part p.1) (P.part q.1)) →
    EF G P.part Set.univ h (A ∪ B) := by
  have hpi : ∀ (h : ℕ) (A B : Set (V × V)), PI G P.part A → (∀ p ∈ B, p.1 = p.2) →
      (∀ p ∈ A, ∀ q ∈ B, ((2 ^ h : ℕ) : ℕ∞) < (redGraph G P).edist (P.part p.1) (P.part q.1)) →
      PI G P.part (A ∪ B) := by
    intro h A B hA hB hAB
    have key : ∀ p ∈ A, ∀ q ∈ B, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ G.Adj p.2 q.2) := by
      intro p hp q hq
      have h1 : 1 < (redGraph G P).edist (P.part p.1) (P.part q.1) := by
        refine lt_of_le_of_lt ?_ (hAB p hp q hq)
        exact_mod_cast Nat.one_le_two_pow
      have cp := (hA p hp p hp).2.2
      have cq := hB q hq
      obtain ⟨a, b⟩ := far_adj h1 (x' := p.2) (y' := q.2) cp.symm (by rw [cq])
      refine ⟨iff_of_false (fun e => a (by rw [e])) (fun e => a ?_), b⟩
      rw [cp, e, cq]
    rintro p (hp | hp) q (hq | hq)
    · exact hA p hp q hq
    · exact ⟨(key p hp q hq).1, (key p hp q hq).2, (hA p hp p hp).2.2⟩
    · refine ⟨?_, ?_, by rw [hB p hp]⟩
      · rw [eq_comm, (key q hq p hp).1, eq_comm]
      · rw [G.adj_comm, (key q hq p hp).2, G.adj_comm]
    · rw [hB p hp, hB q hq]; exact ⟨Iff.rfl, Iff.rfl, rfl⟩
  intro h
  induction h with
  | zero => intro r A B _ hA _ hB hAB; exact hpi 0 A B hA hB hAB
  | succ h ih =>
    intro r A B hr hA hAr hB hAB
    have p2 : (2 : ℕ) ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
    have pos : 1 ≤ (2 : ℕ) ^ h := Nat.one_le_two_pow
    have A2 : ∀ p ∈ A, P.part p.1 = P.part p.2 := fun p hp => (hA.1 p hp p hp).2.2
    have near : ∀ w w', EF G P.part {w | (redGraph G P).edist X (P.part w) ≤ (R : ℕ∞)} h
        (insert (w, w') A) →
        (∃ p ∈ A, (redGraph G P).edist (P.part p.1) (P.part w) ≤ ((2 ^ h : ℕ) : ℕ∞)) →
        EF G P.part Set.univ h (insert (w, w') (A ∪ B)) := by
      rintro w w' H ⟨p, hp, hpw⟩
      rw [← Set.insert_union]
      refine ih (r + 2 ^ h) _ B (by omega) H ?_ hB ?_
      · rintro q (rfl | hq)
        · refine (SimpleGraph.edist_triangle (v := P.part p.1)).trans ?_
          push_cast
          exact add_le_add (hAr p hp) (by exact_mod_cast hpw)
        · refine (hAr q hq).trans ?_
          exact_mod_cast Nat.le_add_right _ _
      · rintro q (rfl | hq) b hb
        · by_contra hcon
          rw [not_lt] at hcon
          have h1 := hAB p hp b hb
          have h2 := (SimpleGraph.edist_triangle (G := redGraph G P) (u := P.part p.1)
            (v := P.part w) (w := P.part b.1)).trans (add_le_add hpw hcon)
          have h3 := lt_of_lt_of_le h1 h2
          rw [p2, Nat.cast_add] at h3
          exact lt_irrefl _ h3
        · refine lt_of_le_of_lt ?_ (hAB q hq b hb)
          exact_mod_cast (by omega : 2 ^ h ≤ 2 ^ (h + 1))
    have far : ∀ w, (¬ ∃ p ∈ A, (redGraph G P).edist (P.part p.1) (P.part w) ≤ ((2 ^ h : ℕ) : ℕ∞)) →
        EF G P.part Set.univ h (insert (w, w) (A ∪ B)) := by
      intro w hw
      rw [← Set.union_insert]
      refine ih r A _ (by omega) hA.pred hAr ?_ ?_
      · rintro q (rfl | hq)
        · rfl
        · exact hB q hq
      · rintro q hq b (rfl | hb)
        · by_contra hcon
          exact hw ⟨q, hq, not_lt.1 hcon⟩
        · refine lt_of_le_of_lt ?_ (hAB q hq b hb)
          exact_mod_cast (by omega : 2 ^ h ≤ 2 ^ (h + 1))
    have inD : ∀ w, (∃ p ∈ A, (redGraph G P).edist (P.part p.1) (P.part w) ≤ ((2 ^ h : ℕ) : ℕ∞)) →
        (redGraph G P).edist X (P.part w) ≤ (R : ℕ∞) := by
      rintro w ⟨p, hp, hpw⟩
      refine (SimpleGraph.edist_triangle (v := P.part p.1)).trans
        ((add_le_add (hAr p hp) hpw).trans ?_)
      exact_mod_cast (by omega : r + 2 ^ h ≤ R)
    refine ⟨hpi (h + 1) A B hA.1 hB hAB, fun w _ => ?_, fun w' _ => ?_⟩
    · by_cases hw : ∃ p ∈ A, (redGraph G P).edist (P.part p.1) (P.part w) ≤ ((2 ^ h : ℕ) : ℕ∞)
      · obtain ⟨w', _, h2⟩ := hA.2.1 w (inD w hw)
        exact ⟨w', trivial, near w w' h2 hw⟩
      · exact ⟨w, trivial, far w hw⟩
    · by_cases hw : ∃ p ∈ A, (redGraph G P).edist (P.part p.1) (P.part w') ≤ ((2 ^ h : ℕ) : ℕ∞)
      · obtain ⟨w, _, h2⟩ := hA.2.2 w' (inD w' hw)
        refine ⟨w, trivial, near w w' h2 ?_⟩
        have e : P.part w = P.part w' :=
          (h2.pi _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)).2.2
        rw [e]; exact hw
      · exact ⟨w', trivial, far w' hw⟩

/-- Far-away vertices do not distinguish vertices of the same type. -/
theorem EF_far {h : ℕ} {u v v' : V} (H : EF G P.part Set.univ h {(v, v')})
    (hd : ((2 ^ h : ℕ) : ℕ∞) < (redGraph G P).edist (P.part v) (P.part u)) :
    EF G P.part Set.univ h {(v, v'), (u, u)} := by
  have := loc (G := G) (P := P) (P.part v) (2 ^ h) h 0 {(v, v')} {(u, u)} (by simp)
    (EF.restrict (fun x y e hx => by simpa [← e] using hx) H) (by simp) (by simp)
    (by simpa using hd)
  exact this

theorem ball_card (d : ℕ) (hP : IsDPartition G P d) (X : Finset V) (hX : X ∈ P.parts) :
    ∀ r : ℕ, #{Y ∈ P.parts | (redGraph G P).edist X Y ≤ (r : ℕ∞)} ≤ (d + 1) ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    have : ({Y ∈ P.parts | (redGraph G P).edist X Y ≤ ((0 : ℕ) : ℕ∞)} : Finset _) ⊆ {X} := by
      intro Y hY
      simp only [mem_filter, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hY
      simp [hY.2]
    simpa using card_le_card this
  | succ r ih =>
    let N : Finset V → Finset (Finset V) := fun Z =>
      insert Z {Y ∈ P.parts | Y ≠ Z ∧ ¬ Homogeneous G Z Y}
    have sub : ({Y ∈ P.parts | (redGraph G P).edist X Y ≤ ((r + 1 : ℕ) : ℕ∞)} : Finset _) ⊆
        ({Y ∈ P.parts | (redGraph G P).edist X Y ≤ (r : ℕ∞)} : Finset _).biUnion N := by
      intro Y hY
      rw [mem_filter] at hY
      obtain ⟨hY, hd⟩ := hY
      have hr : (redGraph G P).Reachable X Y := by
        rw [← SimpleGraph.edist_ne_top_iff_reachable]
        exact ne_top_of_le_ne_top (ENat.coe_ne_top _) hd
      obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_edist
      have hwl : w.length ≤ r + 1 := by rw [← hw] at hd; exact_mod_cast hd
      rw [mem_biUnion]
      by_cases hn : w.Nil
      · have := hn.eq; subst this
        exact ⟨X, by simp [hX], by simp [N]⟩
      · have adj := w.adj_penultimate hn
        refine ⟨w.penultimate, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨adj.1, (SimpleGraph.edist_le (w.dropLast)).trans ?_⟩
          have : w.dropLast.length ≤ r := by
            have := w.length_dropLast_add_one hn
            omega
          exact_mod_cast this
        · simp only [N, mem_insert, mem_filter]
          exact Or.inr ⟨hY, adj.2.2.1.symm, adj.2.2.2⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (d + 1) ?_).trans ?_)
    · intro Z hZ
      refine (card_insert_le _ _).trans ?_
      have := hP Z (mem_filter.1 hZ).1
      convert Nat.add_le_add_right this 1
    · rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

end Loc

theorem count (d k : ℕ) : ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)), IsDPartition G P d → ∀ X ∈ P.parts,
      ∃ τ : V → Fin B, ∀ x ∈ X, ∀ y ∈ X, τ x = τ y → EF G P.part Set.univ k {(x, y)} := by
  classical
  let R := 2 ^ k
  let M := (d + 1) ^ R
  let Θ := Ty (k + 1) (Option (Fin M)) k
  haveI : Finite Θ := finTy _ _ _
  refine ⟨Nat.card Θ, ?_⟩
  intro V _ _ G P hP X hX
  let ball : Finset (Finset V) := {Y ∈ P.parts | (redGraph G P).edist X Y ≤ (R : ℕ∞)}
  have hb : #ball ≤ M := ball_card d hP X hX R
  obtain ⟨e⟩ : Nonempty (ball ↪ Fin M) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hb
  let lab : V → Option (Fin M) := fun x =>
    if h : P.part x ∈ ball then some (e ⟨_, h⟩) else none
  let D : Set V := {w | (redGraph G P).edist X (P.part w) ≤ (R : ℕ∞)}
  have hD : ∀ x ∈ D, P.part x ∈ ball := fun x hx => by
    simp only [ball, mem_filter]
    exact ⟨P.part_mem.2 (mem_univ _), hx⟩
  have hlab : ∀ x ∈ D, ∀ y ∈ D, lab x = lab y → P.part x = P.part y := by
    intro x hx y hy h
    simp only [lab, dif_pos (hD x hx), dif_pos (hD y hy), Option.some.injEq] at h
    simpa using e.injective h
  refine ⟨fun x => Finite.equivFin Θ (typ G lab (k + 1) (TD D) k [x]), ?_⟩
  intro x hx y hy hxy
  have h1 : (typ G lab (k + 1) (TD D) k [x]) = (typ G lab (k + 1) (TD D) k [y]) :=
    (Finite.equivFin Θ).injective hxy
  have zD : ∀ z ∈ X, z ∈ D := by
    intro z hz
    simp only [D, Set.mem_setOf_eq, part_eq_of_mem hX hz]
    simp
  have sD : ∀ z ∈ X, [z] ∈ TD D := by
    intro z hz a ha
    rw [List.mem_singleton.1 ha]; exact zD z hz
  replace h1 := (typ_iff_EF (s := [x]) (s' := [y]) (by simp; omega) rfl (sD x hx) (sD y hy)).1 h1
  rw [prs_single] at h1
  have h2 := h1.colorD hlab (by simpa using ⟨zD x hx, zD y hy⟩)
  have h3 := loc X R k 0 {(x, y)} ∅ (by simp [R]) h2
    (by simp [part_eq_of_mem hX hx]) (by simp) (by simp)
  simpa using h3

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

namespace Me6

open TwinWidthI.FOInterp TwinWidthI.BoolWidth Finset

section Sh
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {P : Finpartition (univ : Finset V)} {ℓ : ℕ}

theorem snoc_of_take {t : List V} {n : ℕ} (h : t.length = n + 1) :
    ∃ w, t = t.take n ++ [w] := by
  refine ⟨t[n], ?_⟩
  conv_lhs => rw [← List.take_append_drop n t]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

theorem auto_ch {T : Set (List V)} {f : List V → List V} (hf : IsAuto G P T f) {s : List V}
    {v : V} (hv : s ++ [v] ∈ T) : ∃ w, f (s ++ [v]) = f s ++ [w] := by
  have h1 := (hf.2.1 _ hv).1
  have h2 := (hf.2.1 _ hv).2 s.length
  simp only [List.take_left', List.length_append, List.length_singleton] at h1 h2
  obtain ⟨w, hw⟩ := snoc_of_take h1
  exact ⟨w, by rw [h2]; exact hw⟩

theorem auto_ch_inv {T : Set (List V)} (hT : IsTupleTree T) {f : List V → List V}
    (hf : IsAuto G P T f) {s : List V} (hs : s ∈ T) {w : V} (hw : f s ++ [w] ∈ T) :
    ∃ v, s ++ [v] ∈ T ∧ f (s ++ [v]) = f s ++ [w] := by
  obtain ⟨t, ht, e⟩ := hf.1.2.2 hw
  have h1 := (hf.2.1 t ht).1
  have h2 := (hf.2.1 t ht).2 s.length
  have hlen : (f s).length = s.length := (hf.2.1 s hs).1
  rw [e] at h1 h2
  rw [← hlen, List.take_left', hlen] at h2
  swap; · rfl
  have h3 : t.take s.length = s := hf.1.2.1 (hT.2 t ht _ (List.take_prefix _ _)) hs h2
  have h4 : t.length = s.length + 1 := by
    simp only [List.length_append, List.length_singleton] at h1; omega
  obtain ⟨v, hv⟩ := snoc_of_take h4
  rw [h3] at hv
  exact ⟨v, hv ▸ ht, hv ▸ e⟩

/-- Isomorphisms of subtrees from a bijective simulation. -/
theorem TI_of_rel {T : Set (List V)} (hT : IsTupleTree T) {k : ℕ} (hk : ∀ s ∈ T, s.length ≤ k)
    (𝓡 : List V → List V → Prop)
    (h0 : ∀ s s', 𝓡 s s' → s ∈ T ∧ s' ∈ T ∧ AT G P s s' ∧ AT G P s' s)
    (F : ∀ s s' v, 𝓡 s s' → s ++ [v] ∈ T → ∃ v', 𝓡 (s ++ [v]) (s' ++ [v']))
    (B : ∀ s s' v', 𝓡 s s' → s' ++ [v'] ∈ T → ∃ v, 𝓡 (s ++ [v]) (s' ++ [v']))
    (u1 : ∀ s s' v v' v'', 𝓡 s s' → 𝓡 (s ++ [v]) (s' ++ [v']) → 𝓡 (s ++ [v]) (s' ++ [v'']) → v' = v'')
    (u2 : ∀ s s' v v' v'', 𝓡 s s' → 𝓡 (s ++ [v']) (s' ++ [v]) → 𝓡 (s ++ [v'']) (s' ++ [v]) → v' = v'') :
    ∀ h s s', k ≤ h + s.length → 𝓡 s s' → ∃ g g', TI G P T s s' g g' := by
  intro h
  induction h with
  | zero =>
    intro s s' hks e
    obtain ⟨hs, hs', e1, e2⟩ := h0 s s' e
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
    intro s s' hks e
    obtain ⟨hs, hs', e1, e2⟩ := h0 s s' e
    have F' : ∀ v, ∃ v', s ++ [v] ∈ T → 𝓡 (s ++ [v]) (s' ++ [v']) := by
      intro v
      by_cases hv : s ++ [v] ∈ T
      · obtain ⟨v', h⟩ := F s s' v e hv; exact ⟨v', fun _ => h⟩
      · exact ⟨v, fun h => absurd h hv⟩
    have B' : ∀ v', ∃ v, s' ++ [v'] ∈ T → 𝓡 (s ++ [v]) (s' ++ [v']) := by
      intro v
      by_cases hv : s' ++ [v] ∈ T
      · obtain ⟨v', h⟩ := B s s' v e hv; exact ⟨v', fun _ => h⟩
      · exact ⟨v, fun h => absurd h hv⟩
    choose σ hσ using F'
    choose τ hτ using B'
    have στ : ∀ v', s' ++ [v'] ∈ T → σ (τ v') = v' := by
      intro v' hv'
      have a := hτ v' hv'
      exact u1 s s' _ _ _ e (hσ _ (h0 _ _ a).1) a
    have τσ : ∀ v, s ++ [v] ∈ T → τ (σ v) = v := by
      intro v hv
      have a := hσ v hv
      exact u2 s s' _ _ _ e (hτ _ (h0 _ _ a).2.1) a
    have I : ∀ v, ∃ gg : (List V → List V) × (List V → List V), s ++ [v] ∈ T →
        TI G P T (s ++ [v]) (s' ++ [σ v]) gg.1 gg.2 := by
      intro v
      by_cases hv : s ++ [v] ∈ T
      · obtain ⟨g, g', hg⟩ := ih _ _ (by simp; omega) (hσ v hv)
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
        have H := (hgg (τ v) (h0 _ _ (hτ v a)).1).2.1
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
        have H := (hgg (τ v) (h0 _ _ (hτ v a)).1).2.2.2
        rw [στ v a] at H
        rw [H t b]

theorem Sh_iff {F : Finset V → Set (List V)} (hF : ∀ X ∈ P.parts, [] ∈ F X) {S : List V} :
    S ∈ prunedShuffle G P ℓ F ↔ S.length ≤ ℓ ∧ ∀ X ∈ P.parts, sub G P ℓ S X ∈ F X := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun X hX => ?_⟩
    by_cases h : ∃ k < S.length, RS G P ℓ S k = X
    · obtain ⟨k, hk, rfl⟩ := h
      have := h2 ⟨k, hk⟩
      rwa [comp_eq h1, lroot_eq h1] at this
    · push Not at h
      rw [sub_empty h]; exact hF X hX
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k => ?_⟩
    rw [comp_eq h1, lroot_eq h1]
    exact h2 _ (RS_mem k.2)

theorem Sh_tree {F : Finset V → Set (List V)} (hF : ∀ X ∈ P.parts, IsTupleTree (F X)) :
    IsTupleTree (prunedShuffle G P ℓ F) := by
  have hn : ∀ X ∈ P.parts, [] ∈ F X := fun X hX => (hF X hX).1
  constructor
  · rw [Sh_iff hn]
    exact ⟨by simp, fun X hX => by rw [sub_nil]; exact hn X hX⟩
  · intro s hs t ht
    rw [Sh_iff hn] at hs ⊢
    exact ⟨ht.length_le.trans hs.1, fun X hX => (hF X hX).2 _ (hs.2 X hX) _ (sub_mono ht)⟩

theorem AT.symm' {s s' : List V} (h : AT G P s s') : AT G P s' s :=
  ⟨h.1.symm, fun a b x y x' y' h1 h2 h3 h4 => by
    obtain ⟨p, q, r⟩ := h.2 a b _ _ _ _ h3 h4 h1 h2
    exact ⟨p.symm, q.symm, r.symm⟩⟩

theorem far_root {S : List V} (hS : S.length ≤ ℓ) {a b : ℕ} {x y : V} (ha : S[a]? = some x)
    (hb : S[b]? = some y) (h : RS G P ℓ S a ≠ RS G P ℓ S b) :
    1 < (redGraph G P).edist (P.part x) (P.part y) := by
  have key : ∀ {a b : ℕ} {x y : V}, S[a]? = some x → S[b]? = some y →
      RS G P ℓ S a ≠ RS G P ℓ S b → a < b →
      1 < (redGraph G P).edist (P.part x) (P.part y) := by
    intro a b x y ha hb h hab
    have hbl : b < S.length := (List.getElem?_eq_some_iff.1 hb).1
    by_contra hcon
    rw [not_lt] at hcon
    apply h
    rw [RS_inj hS (hab.trans hbl) hbl]
    refine rix_edge (Ed_tr hS) _ hbl _ hab ⟨_, _, by rw [ha]; rfl, by rw [hb]; rfl, hcon.trans ?_⟩
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  rcases lt_trichotomy a b with c | c | c
  · exact key ha hb h c
  · exact absurd (by rw [c]) h
  · rw [SimpleGraph.edist_comm]; exact key hb ha h.symm c

theorem AT_of_sub {S S' : List V} (hS : S.length ≤ ℓ) (hm : S.map P.part = S'.map P.part)
    (h : ∀ X ∈ P.parts, AT G P (sub G P ℓ S X) (sub G P ℓ S' X)) : AT G P S S' := by
  have hl : S'.length = S.length := by simpa using (congrArg List.length hm).symm
  have pt : ∀ {a : ℕ} {x x' : V}, S[a]? = some x → S'[a]? = some x' → P.part x = P.part x' := by
    intro a x x' h1 h2
    have := congrArg (fun l : List (Finset V) => l[a]?) hm
    simpa [h1, h2] using this
  refine ⟨hl, ?_⟩
  intro a b x y x' y' h1 h2 h3 h4
  have ha : a < S.length := (List.getElem?_eq_some_iff.1 h1).1
  have hb : b < S.length := (List.getElem?_eq_some_iff.1 h2).1
  by_cases hr : RS G P ℓ S a = RS G P ℓ S b
  · have eI : Ix G P ℓ S' (RS G P ℓ S b) = Ix G P ℓ S (RS G P ℓ S b) := by
      unfold Ix
      rw [hl]
      apply List.filter_congr
      intro i _
      rw [RS_parts hm i]
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (mem_Ix.2 ⟨ha, hr⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (mem_Ix.2 ⟨hb, rfl⟩ : b ∈ Ix G P ℓ S (RS G P ℓ S b))
    refine (h (RS G P ℓ S b) (RS_mem hb)).2 i j x y x' y' ?_ ?_ ?_ ?_
    · rw [sub_get, hi]; exact h1
    · rw [sub_get, hj]; exact h2
    · rw [sub_get, eI, hi]; exact h3
    · rw [sub_get, eI, hj]; exact h4
  · obtain ⟨n1, n2⟩ := far_adj (far_root hS h1 h2 hr) (pt h1 h3).symm (pt h2 h4).symm
    refine ⟨iff_of_false (fun e => n1 (by rw [e])) (fun e => n1 ?_), n2, pt h1 h3⟩
    rw [pt h1 h3, pt h2 h4, e]

/-- The graph of the automorphism of the pruned shuffle induced by `f`. -/
def Rf (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (ℓ : ℕ)
    (F : Finset V → Set (List V)) (X₁ : Finset V) (f : List V → List V) (S S' : List V) : Prop :=
  S ∈ prunedShuffle G P ℓ F ∧ S' ∈ prunedShuffle G P ℓ F ∧ S.map P.part = S'.map P.part ∧
    sub G P ℓ S' X₁ = f (sub G P ℓ S X₁) ∧
    ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ S' X = sub G P ℓ S X

theorem snoc_root {S S' : List V} {w w' : V} (hm : S.map P.part = S'.map P.part)
    (hw : P.part w = P.part w') :
    (S ++ [w]).map P.part = (S' ++ [w']).map P.part ∧
    RS G P ℓ (S' ++ [w']) S'.length = RS G P ℓ (S ++ [w]) S.length := by
  have hl : S'.length = S.length := by simpa using (congrArg List.length hm).symm
  have h : (S ++ [w]).map P.part = (S' ++ [w']).map P.part := by simp [hm, hw]
  exact ⟨h, by rw [hl, RS_parts h]⟩

variable {F : Finset V → Set (List V)} {X₁ : Finset V} {f : List V → List V}

theorem part_last {s t : List V} {a b : V} (h : (s ++ [a]).map P.part = (t ++ [b]).map P.part) :
    P.part a = P.part b := by
  rw [List.map_append, List.map_append] at h
  have := List.append_inj' h rfl
  simpa using this.2

theorem last_inj {s : List V} {a b : V} (h : s ++ [a] = s ++ [b]) : a = b := by
  simpa using h

theorem Rf_AT (hn : ∀ X ∈ P.parts, [] ∈ F X) (hX : X₁ ∈ P.parts) (hf : IsAuto G P (F X₁) f)
    {S S' : List V} (h : Rf G P ℓ F X₁ f S S') : AT G P S S' := by
  obtain ⟨h1, _, h3, h4, h5⟩ := h
  rw [Sh_iff hn] at h1
  refine AT_of_sub h1.1 h3 fun X hXP => ?_
  by_cases e : X = X₁
  · subst e
    rw [h4]
    exact ⟨(hf.2.1 _ (h1.2 X hXP)).1, hf.2.2 _ (h1.2 X hXP)⟩
  · rw [h5 X hXP e]; exact AT.rfl' _

theorem Rf_fwd (hn : ∀ X ∈ P.parts, [] ∈ F X) (hX : X₁ ∈ P.parts) (hf : IsAuto G P (F X₁) f)
    {S S' : List V} (h : Rf G P ℓ F X₁ f S S') {w : V}
    (hw : S ++ [w] ∈ prunedShuffle G P ℓ F) : ∃ w', Rf G P ℓ F X₁ f (S ++ [w]) (S' ++ [w']) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hl : S'.length = S.length := by simpa using (congrArg List.length h3).symm
  have hw0 := hw
  rw [Sh_iff hn] at hw h2
  have hlen : ∀ w' : V, (S' ++ [w']).length ≤ ℓ := by
    intro w'; have := hw.1; simp at this ⊢; omega
  by_cases hr : RS G P ℓ (S ++ [w]) S.length = X₁
  · have hm := hw.2 X₁ hX
    rw [sub_pos hr] at hm
    obtain ⟨w', hw'⟩ := auto_ch hf hm
    have hp : P.part w = P.part w' := by
      have := auto_parts hf hm
      rw [hw'] at this
      exact (part_last this).symm
    obtain ⟨m1, m2⟩ := snoc_root (G := G) (ℓ := ℓ) h3 hp
    have e1 : sub G P ℓ (S' ++ [w']) X₁ = f (sub G P ℓ (S ++ [w]) X₁) := by
      rw [sub_pos (m2.trans hr), sub_pos hr, hw', h4]
    have e2 : ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ (S' ++ [w']) X = sub G P ℓ (S ++ [w]) X := by
      intro X hXP hne
      rw [sub_neg (fun h => hne (h.symm.trans (m2.trans hr))),
        sub_neg (fun h => hne (h.symm.trans hr)), h5 X hXP hne]
    refine ⟨w', hw0, ?_, m1, e1, e2⟩
    rw [Sh_iff hn]
    refine ⟨hlen w', fun X hXP => ?_⟩
    by_cases e : X = X₁
    · rw [e, e1]; exact hf.1.1 (hw.2 X₁ hX)
    · rw [e2 X hXP e]; exact hw.2 X hXP
  · obtain ⟨m1, m2⟩ := snoc_root (G := G) (ℓ := ℓ) h3 (rfl : P.part w = P.part w)
    have e1 : sub G P ℓ (S' ++ [w]) X₁ = f (sub G P ℓ (S ++ [w]) X₁) := by
      rw [sub_neg (by rw [m2]; exact hr), sub_neg hr, h4]
    have e2 : ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ (S' ++ [w]) X = sub G P ℓ (S ++ [w]) X := by
      intro X hXP hne
      rw [sub_snoc, sub_snoc, m2, h5 X hXP hne]
    refine ⟨w, hw0, ?_, m1, e1, e2⟩
    rw [Sh_iff hn]
    refine ⟨hlen w, fun X hXP => ?_⟩
    by_cases e : X = X₁
    · rw [e, e1]; exact hf.1.1 (hw.2 X₁ hX)
    · rw [e2 X hXP e]; exact hw.2 X hXP

theorem Rf_bwd (hn : ∀ X ∈ P.parts, [] ∈ F X) (hX : X₁ ∈ P.parts) (hT : IsTupleTree (F X₁))
    (hf : IsAuto G P (F X₁) f)
    {S S' : List V} (h : Rf G P ℓ F X₁ f S S') {w' : V}
    (hw : S' ++ [w'] ∈ prunedShuffle G P ℓ F) : ∃ w, Rf G P ℓ F X₁ f (S ++ [w]) (S' ++ [w']) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hl : S'.length = S.length := by simpa using (congrArg List.length h3).symm
  have hw0 := hw
  rw [Sh_iff hn] at hw h1
  have hlen : ∀ w : V, (S ++ [w]).length ≤ ℓ := by
    intro w'; have := hw.1; simp at this ⊢; omega
  by_cases hr : RS G P ℓ (S' ++ [w']) S'.length = X₁
  · have hm := hw.2 X₁ hX
    rw [sub_pos hr, h4] at hm
    obtain ⟨w, hwT, hw'⟩ := auto_ch_inv hT hf (h1.2 X₁ hX) hm
    have hp : P.part w = P.part w' := by
      have := auto_parts hf hwT
      rw [hw'] at this
      exact (part_last this).symm
    obtain ⟨m1, m2⟩ := snoc_root (G := G) (ℓ := ℓ) h3 hp
    have hr' := m2.symm.trans hr
    have e1 : sub G P ℓ (S' ++ [w']) X₁ = f (sub G P ℓ (S ++ [w]) X₁) := by
      rw [sub_pos hr, sub_pos hr', hw', h4]
    have e2 : ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ (S' ++ [w']) X = sub G P ℓ (S ++ [w]) X := by
      intro X hXP hne
      rw [sub_neg (fun h => hne (h.symm.trans hr)),
        sub_neg (fun h => hne (h.symm.trans hr')), h5 X hXP hne]
    refine ⟨w, ?_, hw0, m1, e1, e2⟩
    rw [Sh_iff hn]
    refine ⟨hlen w, fun X hXP => ?_⟩
    by_cases e : X = X₁
    · rw [e, sub_pos hr']; exact hwT
    · rw [← e2 X hXP e]; exact hw.2 X hXP
  · obtain ⟨m1, m2⟩ := snoc_root (G := G) (ℓ := ℓ) h3 (rfl : P.part w' = P.part w')
    have hr' : RS G P ℓ (S ++ [w']) S.length ≠ X₁ := by rw [← m2]; exact hr
    have e1 : sub G P ℓ (S' ++ [w']) X₁ = f (sub G P ℓ (S ++ [w']) X₁) := by
      rw [sub_neg hr, sub_neg hr', h4]
    have e2 : ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ (S' ++ [w']) X = sub G P ℓ (S ++ [w']) X := by
      intro X hXP hne
      rw [sub_snoc, sub_snoc, m2, h5 X hXP hne]
    refine ⟨w', ?_, hw0, m1, e1, e2⟩
    rw [Sh_iff hn]
    refine ⟨hlen w', fun X hXP => ?_⟩
    by_cases e : X = X₁
    · rw [e, sub_neg hr']; exact h1.2 X₁ hX
    · rw [← e2 X hXP e]; exact hw.2 X hXP

theorem Rf_u1 {S S' : List V} {w w1 w2 : V} (hl : S'.length < ℓ ∨ True)
    (h1 : Rf G P ℓ F X₁ f (S ++ [w]) (S' ++ [w1])) (h2 : Rf G P ℓ F X₁ f (S ++ [w]) (S' ++ [w2])) :
    w1 = w2 := by
  obtain ⟨_, _, a3, a4, a5⟩ := h1
  obtain ⟨_, _, b3, b4, b5⟩ := h2
  have hr : RS G P ℓ (S' ++ [w1]) S'.length = RS G P ℓ (S' ++ [w2]) S'.length :=
    RS_parts (a3.symm.trans b3) _
  have hX : RS G P ℓ (S' ++ [w1]) S'.length ∈ P.parts := RS_mem (by simp)
  have e : sub G P ℓ (S' ++ [w1]) (RS G P ℓ (S' ++ [w1]) S'.length) =
      sub G P ℓ (S' ++ [w2]) (RS G P ℓ (S' ++ [w1]) S'.length) := by
    by_cases c : RS G P ℓ (S' ++ [w1]) S'.length = X₁
    · rw [c, a4, b4]
    · rw [a5 _ hX c, b5 _ hX c]
  rw [sub_pos rfl, sub_pos hr.symm] at e
  exact last_inj e

theorem Rf_u2 (hn : ∀ X ∈ P.parts, [] ∈ F X) (hX1 : X₁ ∈ P.parts) (hf : IsAuto G P (F X₁) f)
    {S S' : List V} {w w1 w2 : V}
    (h1 : Rf G P ℓ F X₁ f (S ++ [w1]) (S' ++ [w])) (h2 : Rf G P ℓ F X₁ f (S ++ [w2]) (S' ++ [w])) :
    w1 = w2 := by
  obtain ⟨a1, _, a3, a4, a5⟩ := h1
  obtain ⟨b1, _, b3, b4, b5⟩ := h2
  rw [Sh_iff hn] at a1 b1
  have hr : RS G P ℓ (S ++ [w1]) S.length = RS G P ℓ (S ++ [w2]) S.length :=
    RS_parts (a3.trans b3.symm) _
  have hX : RS G P ℓ (S ++ [w1]) S.length ∈ P.parts := RS_mem (by simp)
  have e : sub G P ℓ (S ++ [w1]) (RS G P ℓ (S ++ [w1]) S.length) =
      sub G P ℓ (S ++ [w2]) (RS G P ℓ (S ++ [w1]) S.length) := by
    by_cases c : RS G P ℓ (S ++ [w1]) S.length = X₁
    · rw [c]; exact hf.1.2.1 (a1.2 X₁ hX1) (b1.2 X₁ hX1) (a4.symm.trans b4)
    · rw [← a5 _ hX c, ← b5 _ hX c]
  rw [sub_pos rfl, sub_pos hr.symm] at e
  exact last_inj e

theorem find_pre {s : List V} {v' : V} : ∀ S : List V, (s ++ [v']) <+: sub G P ℓ S X₁ →
    ∃ p, (p ++ [v']) <+: S ∧ RS G P ℓ (p ++ [v']) p.length = X₁ ∧ sub G P ℓ p X₁ = s := by
  intro S
  induction S using List.reverseRecOn with
  | nil => intro h; rw [sub_nil] at h; have := h.length_le; simp at this
  | append_singleton S w ih =>
    intro h
    by_cases hr : RS G P ℓ (S ++ [w]) S.length = X₁
    · rw [sub_pos hr, List.prefix_concat_iff] at h
      rcases h with h | h
      · obtain ⟨e1, e2⟩ := List.append_inj' h rfl
        cases e2
        exact ⟨S, List.prefix_refl _, hr, e1.symm⟩
      · obtain ⟨p, p1, p2⟩ := ih h
        exact ⟨p, p1.trans (List.prefix_append _ _), p2⟩
    · rw [sub_neg hr] at h
      obtain ⟨p, p1, p2⟩ := ih h
      exact ⟨p, p1.trans (List.prefix_append _ _), p2⟩

theorem shuffle_step (hF : ∀ X ∈ P.parts, IsTupleTree (F X)) (hX : X₁ ∈ P.parts)
    {T' : Set (List V)} (hst : ReductionStep G P (F X₁) T') :
    IsReduction G P (prunedShuffle G P ℓ F) (prunedShuffle G P ℓ (Function.update F X₁ T')) := by
  classical
  have hst0 := tree_step (hF X₁ hX) hst
  obtain ⟨s, v, v', ⟨h1, h2, hne, f, hf, hf1, hf2⟩, rfl⟩ := hst
  have hn : ∀ X ∈ P.parts, [] ∈ F X := fun X hX => (hF X hX).1
  have hT := hF X₁ hX
  have hShT : IsTupleTree (prunedShuffle G P ℓ F) := Sh_tree hF
  have fs : f s = s := by
    have := (hf.2.1 _ h1).2 s.length
    rw [hf1] at this
    simpa using this
  have pv : P.part v = P.part v' := by
    have := auto_parts hf h1
    rw [hf1] at this
    exact (part_last this).symm
  let Ps : Set (List V) := {p | p ++ [v'] ∈ prunedShuffle G P ℓ F ∧
    RS G P ℓ (p ++ [v']) p.length = X₁ ∧ sub G P ℓ p X₁ = s}
  let cur : Finset (List V) → Set (List V) := fun D =>
    {S ∈ prunedShuffle G P ℓ F | ∀ p ∈ D, ¬ (p ++ [v']) <+: S}
  have hPs : ∀ p ∈ Ps, sub G P ℓ (p ++ [v']) X₁ = s ++ [v'] := by
    rintro p ⟨_, p2, p3⟩; rw [sub_pos p2, p3]
  have curT : ∀ D, IsTupleTree (cur D) := by
    intro D
    refine ⟨⟨hShT.1, ?_⟩, ?_⟩
    · intro p _ h; have := h.length_le; simp at this
    · intro t ht r hr
      exact ⟨hShT.2 t ht.1 r hr, fun p hp h => ht.2 p hp (h.trans hr)⟩
  have claim : ∀ D : Finset (List V), (∀ p ∈ D, p ∈ Ps) →
      IsReduction G P (prunedShuffle G P ℓ F) (cur D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      have : cur ∅ = prunedShuffle G P ℓ F := by ext S; simp [cur]
      rw [this]; exact Relation.ReflTransGen.refl
    | insert p D hpD ih =>
      intro hD
      have ih := ih fun q hq => hD q (mem_insert_of_mem hq)
      have hp := hD p (mem_insert_self _ _)
      obtain ⟨p1, p2, p3⟩ := hp
      have hpS := hPs p ⟨p1, p2, p3⟩
      obtain ⟨m1, m2⟩ := snoc_root (G := G) (ℓ := ℓ) (rfl : p.map P.part = p.map P.part) pv
      have hpv : sub G P ℓ (p ++ [v]) X₁ = s ++ [v] := by
        rw [sub_pos (m2.symm.trans p2), p3]
      have p1' := (Sh_iff hn).1 p1
      have e2 : ∀ X ∈ P.parts, X ≠ X₁ → sub G P ℓ (p ++ [v']) X = sub G P ℓ (p ++ [v]) X := by
        intro X _ _
        rw [sub_neg (fun h => ‹X ≠ X₁› (h.symm.trans p2)),
          sub_neg (fun h => ‹X ≠ X₁› (h.symm.trans (m2.symm.trans p2)))]
      have hpvS : p ++ [v] ∈ prunedShuffle G P ℓ F := by
        rw [Sh_iff hn]
        refine ⟨by simpa using p1'.1, fun X hXP => ?_⟩
        by_cases e : X = X₁
        · rw [e, hpv]; exact h1
        · rw [← e2 X hXP e]; exact p1'.2 X hXP
      have base : Rf G P ℓ F X₁ f (p ++ [v]) (p ++ [v']) :=
        ⟨hpvS, p1, m1, by rw [hpS, hpv, hf1], e2⟩
      have c1 : ∀ S, (p ++ [v]) <+: S → S ∈ prunedShuffle G P ℓ F → S ∈ cur D := by
        intro S hS hSS
        refine ⟨hSS, fun q hq h => ?_⟩
        have a := sub_mono (G := G) (P := P) (ℓ := ℓ) (X := X₁) hS
        have b := sub_mono (G := G) (P := P) (ℓ := ℓ) (X := X₁) h
        rw [hpv] at a
        rw [hPs q (hD q (mem_insert_of_mem hq))] at b
        exact not_both hne a b
      have c2 : ∀ S, (p ++ [v']) <+: S → S ∈ prunedShuffle G P ℓ F → S ∈ cur D := by
        intro S hS hSS
        refine ⟨hSS, fun q hq h => ?_⟩
        have hqP := hD q (mem_insert_of_mem hq)
        have contra : ∀ a b : List V, sub G P ℓ a X₁ = s ++ [v'] → sub G P ℓ b X₁ = s →
            ¬ a <+: b := by
          intro a b ha hb hab
          have := (sub_mono (G := G) (P := P) (ℓ := ℓ) (X := X₁) hab).length_le
          rw [ha, hb] at this
          simp at this
        rcases List.prefix_or_prefix_of_prefix hS h with c | c
        · rcases List.prefix_concat_iff.1 c with c | c
          · have := (List.append_inj' c rfl).1
            exact hpD (this ▸ hq)
          · exact contra _ _ hpS hqP.2.2 c
        · rcases List.prefix_concat_iff.1 c with c | c
          · have := (List.append_inj' c rfl).1
            exact hpD (this ▸ hq)
          · exact contra _ _ (hPs q hqP) p3 c
      refine ih.tail ⟨p, v, v', ?_, ?_⟩
      · have H := TI_of_rel (G := G) (P := P) (curT D) (k := ℓ) (fun S hS => hS.1.1)
          (fun S S' => (p ++ [v]) <+: S ∧ (p ++ [v']) <+: S' ∧ Rf G P ℓ F X₁ f S S')
          (fun S S' h => ⟨c1 S h.1 h.2.2.1, c2 S' h.2.1 h.2.2.2.1, Rf_AT hn hX hf h.2.2,
            (Rf_AT hn hX hf h.2.2).symm'⟩)
          (fun S S' w h hw => by
            obtain ⟨w', hw'⟩ := Rf_fwd hn hX hf h.2.2 hw.1
            exact ⟨w', h.1.trans (List.prefix_append _ _), h.2.1.trans (List.prefix_append _ _), hw'⟩)
          (fun S S' w h hw => by
            obtain ⟨w', hw'⟩ := Rf_bwd hn hX hT hf h.2.2 hw.1
            exact ⟨w', h.1.trans (List.prefix_append _ _), h.2.1.trans (List.prefix_append _ _), hw'⟩)
          (fun S S' w w1 w2 _ a b => Rf_u1 (Or.inr trivial) a.2.2 b.2.2)
          (fun S S' w w1 w2 _ a b => Rf_u2 hn hX hf a.2.2 b.2.2)
          ℓ (p ++ [v]) (p ++ [v']) (by omega)
          ⟨List.prefix_refl _, List.prefix_refl _, base⟩
        obtain ⟨g, g', hg⟩ := H
        exact equiv_of_TI (c1 _ (List.prefix_refl _) hpvS) (c2 _ (List.prefix_refl _) p1) hne hg
      · ext S
        simp only [cur, Set.mem_setOf_eq, mem_insert, forall_eq_or_imp]
        tauto
  have hfin : Ps.Finite := by
    refine (List.finite_length_le V ℓ).subset ?_
    rintro p ⟨p1, _⟩
    have := p1.1
    simp at this
    simp only [Set.mem_setOf_eq]; omega
  have := claim hfin.toFinset (fun p hp => hfin.mem_toFinset.1 hp)
  convert this using 1
  have hn' : ∀ X ∈ P.parts, [] ∈ Function.update F X₁ {t ∈ F X₁ | ¬ (s ++ [v']) <+: t} X := by
    intro X hXP
    by_cases e : X = X₁
    · subst e; rw [Function.update_self]; exact hst0.1.1
    · rw [Function.update_of_ne e]; exact hn X hXP
  ext S
  simp only [cur, Set.mem_setOf_eq, Set.Finite.mem_toFinset]
  rw [Sh_iff hn', Sh_iff hn]
  constructor
  · rintro ⟨a, b⟩
    have bX := b X₁ hX
    rw [Function.update_self] at bX
    refine ⟨⟨a, fun X hXP => ?_⟩, fun p hp hpS => ?_⟩
    · by_cases e : X = X₁
      · rw [e]; exact bX.1
      · have := b X hXP
        rwa [Function.update_of_ne e] at this
    · apply bX.2
      rw [← hPs p hp]
      exact sub_mono hpS
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨a, fun X hXP => ?_⟩
    by_cases e : X = X₁
    · subst e
      rw [Function.update_self]
      refine ⟨b X hX, fun h => ?_⟩
      obtain ⟨p, q1, q2, q3⟩ := find_pre S h
      exact c p ⟨hShT.2 S ((Sh_iff hn).2 ⟨a, b⟩) _ q1, q2, q3⟩ q1
    · rw [Function.update_of_ne e]; exact b X hXP

theorem T7_12 (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (F : Finset V → Set (List V))
    (hF : ∀ X ∈ P.parts, IsTreeIn G P ℓ X (F X)) (X₁ : Finset V) (hX₁ : X₁ ∈ P.parts)
    (T₁r : Set (List V)) (hr : IsReduction G P (F X₁) T₁r) :
    IsReduction G P (prunedShuffle G P ℓ F)
      (prunedShuffle G P ℓ (Function.update F X₁ T₁r)) := by
  suffices h : IsTupleTree T₁r ∧ IsReduction G P (prunedShuffle G P ℓ F)
      (prunedShuffle G P ℓ (Function.update F X₁ T₁r)) from h.2
  induction hr with
  | refl => exact ⟨(hF X₁ hX₁).1, by rw [Function.update_eq_self]; exact Relation.ReflTransGen.refl⟩
  | @tail T1 T2 _ hst ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨(tree_step i1 hst).1, i2.trans ?_⟩
    have := shuffle_step (ℓ := ℓ) (F := Function.update F X₁ T1) (X₁ := X₁) (T' := T2) (P := P)
      (G := G) (by
        intro X hX
        by_cases e : X = X₁
        · subst e; rw [Function.update_self]; exact i1
        · rw [Function.update_of_ne e]; exact (hF X hX).1) hX₁ (by rwa [Function.update_self])
    rwa [Function.update_idem] at this

theorem T7_14 (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (F : Finset V → Set (List V))
    (hF : ∀ X ∈ P.parts, IsReduct G P (MTX G P ℓ X) (F X)) :
    IsReduction G P (MT V ℓ) (prunedShuffle G P ℓ F) := by
  classical
  let FD : Finset (Finset V) → Finset V → Set (List V) := fun D X =>
    if X ∈ D then F X else MTX G P ℓ X
  have hred : ∀ X ∈ P.parts, IsTreeIn G P ℓ X (F X) := by
    intro X hX
    have a := MTX_tree (G := G) (ℓ := ℓ) hX
    have := typ_red (K := ℓ) (c := P.part) (fun _ _ => Iff.rfl) a.1 (fun s hs => hs.1) (hF X hX).1
    exact ⟨this.1, this.2.1⟩
  have hFD : ∀ D, ∀ X ∈ P.parts, IsTreeIn G P ℓ X (FD D X) := by
    intro D X hX
    simp only [FD]
    split_ifs
    · exact hred X hX
    · exact MTX_tree hX
  have claim : ∀ D : Finset (Finset V), D ⊆ P.parts →
      IsReduction G P (MT V ℓ) (prunedShuffle G P ℓ (FD D)) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _
      have : prunedShuffle G P ℓ (FD ∅) = MT V ℓ := by
        ext S
        rw [Sh_iff (fun X hX => (hFD ∅ X hX).1.1)]
        constructor
        · exact fun h => h.1
        · intro h
          exact ⟨h, fun X hX => by simpa [FD] using sub_conn h hX⟩
      rw [this]; exact Relation.ReflTransGen.refl
    | insert X D hXD ih =>
      intro hD
      have hX := hD (mem_insert_self _ _)
      refine (ih fun q hq => hD (mem_insert_of_mem hq)).trans ?_
      have := T7_12 (G := G) P ℓ (FD D) (hFD D) X hX (F X) (by simpa [FD, hXD] using (hF X hX).1)
      have e : FD (insert X D) = Function.update (FD D) X (F X) := by
        funext Y
        by_cases e : Y = X
        · subst e; simp [FD]
        · rw [Function.update_of_ne e]; simp [FD, e]
      rw [e]; exact this
  have := claim P.parts subset_rfl
  convert this using 1
  ext S
  rw [Sh_iff (fun X hX => (hred X hX).1.1), Sh_iff (fun X hX => (hFD P.parts X hX).1.1)]
  refine and_congr_right fun _ => forall_congr' fun X => forall_congr' fun hX => ?_
  simp [FD, hX]

end Sh

end Me6

open TwinWidthI.FOInterp
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Finpartition (univ : Finset V)) (ℓ : ℕ) (hℓ : 0 < ℓ) (F : Finset V → Set (List V))
    (hF : ∀ X ∈ P.parts, IsTreeIn G P ℓ X (F X)) (X₁ : Finset V) (hX₁ : X₁ ∈ P.parts)
    (T₁r : Set (List V)) (hr : IsReduction G P (F X₁) T₁r) :
    IsReduction G P (prunedShuffle G P ℓ F)
      (prunedShuffle G P ℓ (Function.update F X₁ T₁r)) := by
  exact Me6.T7_12 P ℓ F hF X₁ hX₁ T₁r hr
