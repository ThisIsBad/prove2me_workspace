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

section Ind
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {P : Finpartition (univ : Finset V)}

theorem MT_len {k : ℕ} : ∀ s ∈ MT V k, s.length ≤ k := fun _ hs => hs

/-- Equivalent siblings of a reduction of `MT_k` are game-equivalent. -/
theorem EF_of_equiv {k h : ℕ} {T : Set (List V)} (hT : IsReduction G P (MT V k) T)
    {s : List V} {v v' : V} (h1 : EquivSiblings G P T s v v') (hk : s.length + 1 + h ≤ k) :
    EF G P.part Set.univ h (prs (s ++ [v]) (s ++ [v'])) := by
  obtain ⟨t1, t2, t3⟩ := typ_red (K := k) (c := P.part) (fun _ _ => Iff.rfl) (MT_tree k) MT_len hT
  obtain ⟨a1, a2, _, f, hf, hf1, _⟩ := h1
  have e1 := typ_auto (K := k) (c := P.part) (fun _ _ => Iff.rfl) t1 (fun s hs => t2 hs) hf h _ a1
  rw [hf1, ← t3 h _ a1, ← t3 h _ a2, typ_MT (by simpa using hk), typ_MT (by simpa using hk)] at e1
  exact (typ_univ_iff_EF (by simpa using hk) (by simp)).1 e1

theorem T8_4 (k : ℕ) (T : Set (List V))
    (hT : IsReduction G P (MT V (k + 2)) T) (u v v' : V) (h : EquivSiblings G P T [u] v v')
    (φ : FirstOrder.Language.graph.Formula (Fin 2)) (hφ : IsPrenexOfDepth φ k) :
    letI := G.structure
    φ.Realize ![u, v] ↔ φ.Realize ![u, v'] := by
  have := EF_of_equiv (h := k) hT h (by simp; omega)
  refine fo2 φ hφ.2.le this ?_ ?_
  · exact mem_prs.2 ⟨0, by simp⟩
  · exact mem_prs.2 ⟨1, by simp⟩

theorem T7_3 (k : ℕ) :
    ∃ H : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Set (List V)),
      IsReduct G ⊤ (MT V k) T → T.ncard ≤ H := by
  let Θ := Ty k Unit k
  haveI : Finite Θ := finTy _ _ _
  refine ⟨Nat.card ((Fin k → Θ) × Fin (k + 1)), ?_⟩
  intro V _ _ G T hT
  have hc : ∀ x y : V, (fun _ => () : V → Unit) x = (fun _ => () : V → Unit) y ↔
      (⊤ : Finpartition (univ : Finset V)).part x = (⊤ : Finpartition (univ : Finset V)).part y := by
    intro x y
    refine iff_of_true rfl ?_
    have hs := Finpartition.parts_top_subset (univ : Finset V)
    have hx := mem_singleton.1 (hs ((⊤ : Finpartition (univ : Finset V)).part_mem.2 (mem_univ x)))
    have hy := mem_singleton.1 (hs ((⊤ : Finpartition (univ : Finset V)).part_mem.2 (mem_univ y)))
    rw [hx, hy]
  obtain ⟨t1, t2, -⟩ := typ_red (K := k) hc (MT_tree k) MT_len hT.1
  let F : T → (Fin k → Θ) × Fin (k + 1) := fun s =>
    (fun i => typ G (fun _ => ()) k T k (s.1.take (i.1 + 1)), ⟨s.1.length, Nat.lt_succ_of_le (t2 s.2)⟩)
  have hF : Function.Injective F := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    simp only [F, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hsk : s.length ≤ k := t2 hs
    have key : ∀ j ≤ s.length, s.take j = t.take j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have ih := ih (by omega)
        have e := congrFun h1 ⟨j, by omega⟩
        simp only at e
        have ms : s.take (j + 1) ∈ T := t1.2 s hs _ (List.take_prefix _ _)
        have mt : t.take (j + 1) ∈ T := t1.2 t ht _ (List.take_prefix _ _)
        have es : s.take (j + 1) = s.take j ++ [s[j]] := by
          rw [List.take_append_getElem]
        have et : t.take (j + 1) = s.take j ++ [t[j]] := by
          rw [ih, List.take_append_getElem]
        rw [es] at ms e ⊢
        rw [et] at mt e ⊢
        by_contra hne
        have hne' : s[j] ≠ t[j] := fun h => hne (by rw [h])
        obtain ⟨g, g', hg⟩ := iso_of_typ hc t1 (m := 0) (fun s hs => t2 hs) le_rfl
          (fun s v v' _ => hT.2 s v v') k _ _ ms mt (Nat.zero_le _) (by omega) e
        exact hT.2 _ _ _ (equiv_of_TI ms mt hne' hg)
    have := key s.length le_rfl
    rw [List.take_length, h2, List.take_length] at this
    exact Subtype.ext this
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_coe_set_eq] at this

/-- There is a reduction of `MT_k` that keeps all depth-one nodes and is reduced below them. -/
theorem exists_red (k : ℕ) (hk : 0 < k) :
    ∃ T, IsReduction G P (MT V k) T ∧ (∀ v, [v] ∈ T) ∧
      ∀ s v v', 1 ≤ s.length → ¬ EquivSiblings G P T s v v' := by
  let Q : Set (Set (List V)) := {T | IsReduction G P (MT V k) T ∧ ∀ v, [v] ∈ T}
  have hQ : Q.Nonempty := ⟨MT V k, Relation.ReflTransGen.refl, fun v => by simp [MT]; omega⟩
  obtain ⟨T, ⟨h1, h2⟩, hmin⟩ := (measure (fun T : Set (List V) => T.ncard)).wf.has_min Q hQ
  refine ⟨T, h1, h2, ?_⟩
  intro s v v' hs he
  have fin : T.Finite := by
    have := (typ_red (K := k) (c := P.part) (fun _ _ => Iff.rfl) (MT_tree k) MT_len h1).2.1
    exact (List.finite_length_le V k).subset this
  refine hmin {t ∈ T | ¬ (s ++ [v']) <+: t} ⟨h1.tail ⟨s, v, v', he, rfl⟩, fun w => ⟨h2 w, ?_⟩⟩ ?_
  · intro h; have := h.length_le; simp only [List.length_append, List.length_singleton] at this; omega
  · refine Set.ncard_lt_ncard ?_ fin
    refine ⟨fun t ht => ht.1, fun h => ?_⟩
    exact (h he.2.1).2 (List.prefix_refl _)

theorem EF_of_reach {j : ℕ} {u u' : V} (h : (Eind G P (j + 1)).Reachable u u') :
    EF G P.part Set.univ j {(u, u')} := by
  have : typ G P.part (j + 1) Set.univ j [u] = typ G P.part (j + 1) Set.univ j [u'] := by
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | @cons a b c ha _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨T, hT, he⟩ := ha
      have := EF_of_equiv (h := j) hT he (by simp; omega)
      exact (typ_univ_iff_EF (s := [a]) (s' := [b]) (by simp; omega) rfl).2 this
  rw [← prs_single]
  exact (typ_univ_iff_EF (s := [u]) (s' := [u']) (by simp; omega) rfl).1 this

theorem reach_of_EF {j : ℕ} {u u' : V} (h : EF G P.part Set.univ j {(u, u')}) :
    (Eind G P (j + 1)).Reachable u u' := by
  by_cases hne : u = u'
  · rw [hne]
  rw [← prs_single] at h
  have h := (typ_univ_iff_EF (K := j + 1) (s := [u]) (s' := [u']) (by simp; omega) rfl).2 h
  obtain ⟨T, hT, h1, h2⟩ := exists_red (G := G) (P := P) (j + 1) (by omega)
  obtain ⟨t1, t2, t3⟩ := typ_red (K := j + 1) (c := P.part) (fun _ _ => Iff.rfl)
    (MT_tree (j + 1)) MT_len hT
  rw [← typ_MT (k := j + 1) (s := [u]) (by simp; omega),
    ← typ_MT (k := j + 1) (s := [u']) (by simp; omega),
    t3 _ _ (h1 u), t3 _ _ (h1 u')] at h
  obtain ⟨g, g', hg⟩ := iso_of_typ (fun _ _ => Iff.rfl) t1 (m := 1) (fun s hs => t2 hs) le_rfl
    h2 j _ _ (h1 u) (h1 u') (by simp) (by simp) h
  exact SimpleGraph.Adj.reachable ⟨T, hT, equiv_of_TI (s := []) (h1 u) (h1 u') hne hg⟩

theorem T8_6 (d k : ℕ)
    (φ : FirstOrder.Language.graph.Formula (Fin 2)) (hφ : IsPrenexOfDepth φ k)
    (hP : TwinWidthI.BoolWidth.IsDPartition G P d)
    (X Y : Finset V) (hX : X ∈ P.parts) (hY : Y ∈ P.parts)
    (hXY : ((3 ^ (k + 2) : ℕ) : ℕ∞) ≤ (redGraph G P).edist X Y)
    (u v v' : V) (hu : u ∈ X) (hv : v ∈ Y) (hv' : v' ∈ Y)
    (hvv' : (Eind G P (k + 2)).Reachable v v') :
    letI := G.structure
    φ.Realize ![u, v] ↔ φ.Realize ![u, v'] := by
  have h1 := (EF_of_reach (j := k + 1) hvv').pred
  have h2 := EF_far (u := u) h1 (by
    rw [part_eq_of_mem hY hv, part_eq_of_mem hX hu, SimpleGraph.edist_comm]
    refine lt_of_lt_of_le ?_ hXY
    have : 2 ^ k < 3 ^ (k + 2) := calc
      2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ < 3 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this)
  exact fo2 φ hφ.2.le h2 (by simp) (by simp)

end Ind

theorem T8_5 (d k : ℕ) :
    ∃ B : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), TwinWidthI.BoolWidth.IsDPartition G P d → ∀ X ∈ P.parts,
        ((Eind G P (k + 2)).connectedComponentMk '' (X : Set V)).ncard ≤ B := by
  obtain ⟨B, hB⟩ := count d (k + 1)
  refine ⟨B, ?_⟩
  intro V _ _ G P hP X hX
  obtain ⟨τ, hτ⟩ := hB V G P hP X hX
  obtain ⟨x0, hx0⟩ := P.nonempty_of_mem_parts hX
  haveI : Nonempty V := ⟨x0⟩
  have := Set.ncard_le_ncard_of_injOn (s := (Eind G P (k + 2)).connectedComponentMk '' (X : Set V))
    (t := (Set.univ : Set (Fin B)))
    (fun c => τ (Function.invFunOn (Eind G P (k + 2)).connectedComponentMk (X : Set V) c))
    (fun _ _ => trivial) (by
      intro a ha b hb e
      have ha' := Function.invFunOn_mem ha
      have hb' := Function.invFunOn_mem hb
      rw [← Function.invFunOn_eq ha, ← Function.invFunOn_eq hb]
      exact SimpleGraph.ConnectedComponent.sound (reach_of_EF (hτ _ ha' _ hb' e)))
    Set.finite_univ
  simpa [Set.ncard_univ] using this

end Me6

namespace Me6

open TwinWidthI.FOInterp TwinWidthI.BoolWidth Finset

theorem seq_of_rtg {α : Type*} {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ (N : ℕ) (p : ℕ → α), p 0 = a ∧ p N = b ∧ ∀ i < N, r (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨N, p, h0, hN, hp⟩ := ih
    refine ⟨N + 1, fun i => if i ≤ N then p i else c, by simp [h0], by simp, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simp only [if_pos h.le, if_pos (Nat.succ_le_of_lt h)]; exact hp i h
    · simp only [le_refl, if_true, if_neg (Nat.not_succ_le_self i), hN]; exact hbc

section FP
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem le_of_part {P Q : Finpartition (univ : Finset W)}
    (h : ∀ x y, P.part x = P.part y → Q.part x = Q.part y) : P ≤ Q := by
  intro X hX
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
  refine ⟨Q.part x, Q.part_mem.2 (mem_univ _), ?_⟩
  intro y hy
  rw [h x y ((P.part_eq_of_mem hX hx).trans (P.part_eq_of_mem hX hy).symm)]
  exact Q.mem_part (mem_univ y)

theorem part_of_le {P Q : Finpartition (univ : Finset W)} (h : P ≤ Q) {x y : W}
    (e : P.part x = P.part y) : Q.part x = Q.part y := by
  obtain ⟨Z, hZ, hs⟩ := h (P.part_mem.2 (mem_univ x))
  have h1 := hs (P.mem_part (mem_univ x))
  have h2 : y ∈ Z := hs (e ▸ P.mem_part (mem_univ y))
  rw [Q.part_eq_of_mem hZ h1, Q.part_eq_of_mem hZ h2]

/-- One can go from a partition to a coarser one by merging pairs of parts. -/
theorem chain (H : SimpleGraph W) (D : ℕ) (Q : Finpartition (univ : Finset W)) :
    ∀ (n : ℕ) (P : Finpartition (univ : Finset W)), #P.parts = n → P ≤ Q →
      (∀ R, P ≤ R → R ≤ Q → IsDPartition H R D) →
      Relation.ReflTransGen (fun R R' => IsMergeStep R R' ∧ IsDPartition H R' D) P Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hPQ hg
  by_cases hsub : Q ≤ P
  · rw [le_antisymm hPQ hsub]
  have : ∃ x y, Q.part x = Q.part y ∧ P.part x ≠ P.part y := by
    by_contra hcon
    push Not at hcon
    exact hsub (le_of_part hcon)
  obtain ⟨x, y, hQ, hne⟩ := this
  have mX := P.part_mem.2 (mem_univ x)
  have mY := P.part_mem.2 (mem_univ y)
  have mem : ∀ {Z z}, Z ∈ P.parts → (z ∈ Z ↔ P.part z = Z) := by
    intro Z z hZ
    exact ⟨P.part_eq_of_mem hZ, fun h => h ▸ P.mem_part (mem_univ z)⟩
  let P' : Finpartition (univ : Finset W) := Finpartition.ofExistsUnique
    (insert (P.part x ∪ P.part y) ((P.parts.erase (P.part x)).erase (P.part y)))
    (fun _ _ => subset_univ _) (by
      intro z _
      by_cases hz : P.part z = P.part x ∨ P.part z = P.part y
      · refine ⟨P.part x ∪ P.part y, ⟨mem_insert_self _ _, ?_⟩, ?_⟩
        · rw [mem_union, mem mX, mem mY]; exact hz
        · rintro Z ⟨hZ, hzZ⟩
          rcases mem_insert.1 hZ with h | h
          · exact h
          · simp only [mem_erase] at h
            rw [mem h.2.2] at hzZ
            rcases hz with hz | hz
            · exact absurd (hzZ.symm.trans hz) h.2.1
            · exact absurd (hzZ.symm.trans hz) h.1
      · rw [not_or] at hz
        refine ⟨P.part z, ⟨?_, P.mem_part (mem_univ z)⟩, ?_⟩
        · simp only [mem_insert, mem_erase]
          exact Or.inr ⟨hz.2, hz.1, P.part_mem.2 (mem_univ z)⟩
        · rintro Z ⟨hZ, hzZ⟩
          rcases mem_insert.1 hZ with h | h
          · rw [h, mem_union, mem mX, mem mY] at hzZ
            exact absurd hzZ (not_or.2 hz)
          · simp only [mem_erase] at h
            exact ((mem h.2.2).1 hzZ).symm)
    (by
      intro h
      rcases mem_insert.1 h with h | h
      · have : x ∈ P.part x ∪ P.part y := mem_union_left _ (P.mem_part (mem_univ x))
        rw [← h] at this; simp at this
      · simp only [mem_erase] at h
        exact P.bot_notMem h.2.2)
  have hstep : IsMergeStep P P' := ⟨_, mX, _, mY, hne, rfl⟩
  have hP' : P'.parts = insert (P.part x ∪ P.part y) ((P.parts.erase (P.part x)).erase (P.part y)) :=
    rfl
  have h1 : P ≤ P' := by
    intro Z hZ
    by_cases a : Z = P.part x
    · exact ⟨_, hP' ▸ mem_insert_self _ _, a ▸ subset_union_left⟩
    · by_cases b : Z = P.part y
      · exact ⟨_, hP' ▸ mem_insert_self _ _, b ▸ subset_union_right⟩
      · exact ⟨Z, by rw [hP']; simp [a, b, hZ], le_rfl⟩
  have h2 : P' ≤ Q := by
    intro Z hZ
    rw [hP', mem_insert] at hZ
    rcases hZ with rfl | hZ
    · refine ⟨Q.part x, Q.part_mem.2 (mem_univ x), ?_⟩
      intro z hz
      rw [mem_union, mem mX, mem mY] at hz
      have : Q.part z = Q.part x := by
        rcases hz with hz | hz
        · exact part_of_le hPQ hz
        · exact (part_of_le hPQ hz).trans hQ.symm
      rw [← this]; exact Q.mem_part (mem_univ z)
    · simp only [mem_erase] at hZ
      exact hPQ hZ.2.2
  have hcard : #P'.parts < n := by
    have e1 : #((P.parts.erase (P.part x)).erase (P.part y)) = #P.parts - 1 - 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mY⟩), card_erase_of_mem mX]
    have e2 : 2 ≤ #P.parts := by
      have : ({P.part x, P.part y} : Finset _) ⊆ P.parts := by
        intro Z hZ
        simp only [mem_insert, mem_singleton] at hZ
        rcases hZ with rfl | rfl <;> assumption
      have := card_le_card this
      rwa [card_pair hne] at this
    rw [hP']
    refine (card_insert_le _ _).trans_lt ?_
    omega
  exact Relation.ReflTransGen.head ⟨hstep, hg P' h1 h2⟩
    (ih _ hcard P' rfl h2 (fun R hR => hg R (h1.trans hR)))

open Classical in
/-- The partition into fibres of `q`. -/
noncomputable def fib {α : Type*} (q : W → α) : Finpartition (univ : Finset W) :=
  Finpartition.ofSetoid (Setoid.ker q)

theorem fib_part {α : Type*} (q : W → α) (x y : W) : (fib q).part x = (fib q).part y ↔ q x = q y := by
  classical
  rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ x) (mem_univ y)]
  unfold fib
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact (eq_comm : q y = q x ↔ q x = q y)

end FP

section Goal
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Refinement of (the trace of) `P` by types. -/
noncomputable def Qp (G : SimpleGraph V) (ι : W → V) (k : ℕ) (P : Finpartition (univ : Finset V)) :
    Finpartition (univ : Finset W) :=
  fib (fun x => typ G P.part (k + 1) Set.univ k [ι x])

variable {G : SimpleGraph V} {ι : W → V} {k d B : ℕ}

theorem Qp_iff {P : Finpartition (univ : Finset V)} {x y : W} :
    (Qp G ι k P).part x = (Qp G ι k P).part y ↔ EF G P.part Set.univ k {(ι x, ι y)} := by
  rw [Qp, fib_part, ← prs_single]
  exact typ_univ_iff_EF (s := [ι x]) (s' := [ι y]) (by simp; omega) rfl

theorem merge_mem {P P' : Finpartition (univ : Finset V)} (h : IsMergeStep P P') :
    P ≤ P' ∧ ∃ X Y, ∀ U ∈ P.parts, U ≠ X → U ≠ Y → U ∈ P'.parts := by
  obtain ⟨X, hX, Y, hY, hne, e⟩ := h
  refine ⟨?_, X, Y, ?_⟩
  · intro Z hZ
    by_cases a : Z = X
    · exact ⟨X ∪ Y, e ▸ mem_insert_self _ _, a ▸ subset_union_left⟩
    · by_cases b : Z = Y
      · exact ⟨X ∪ Y, e ▸ mem_insert_self _ _, b ▸ subset_union_right⟩
      · exact ⟨Z, by rw [e]; simp [a, b, hZ], le_rfl⟩
  · intro U hU h1 h2
    rw [e]; simp [h1, h2, hU]

open FirstOrder FirstOrder.Language in
theorem good_mid (φ : Language.graph.Formula (Fin 2)) (hφ : qdepth φ ≤ k)
    (hι : Function.Injective ι) (H : SimpleGraph W)
    (hH : ∀ x y, H.Adj x y ↔ (interp φ G).Adj (ι x) (ι y))
    (hB : ∀ (P : Finpartition (univ : Finset V)), IsDPartition G P d → ∀ X ∈ P.parts,
      ∃ τ : V → Fin B, ∀ x ∈ X, ∀ y ∈ X, τ x = τ y → EF G P.part Set.univ k {(x, y)})
    {P P' : Finpartition (univ : Finset V)} (hm : IsMergeStep P P') (hP : IsDPartition G P d)
    (hP' : IsDPartition G P' d) (R : Finpartition (univ : Finset W)) (h1 : Qp G ι k P ≤ R)
    (h2 : R ≤ Qp G ι k P') : IsDPartition H R (((d + 1) ^ (2 ^ k) + 2) * B) := by
  classical
  letI := G.structure
  intro A hA
  obtain ⟨a, ha⟩ := R.nonempty_of_mem_parts hA
  obtain ⟨hle, X, Y, hXY⟩ := merge_mem hm
  have hτ : ∀ X : Finset V, ∃ τ : V → Fin B, X ∈ P.parts → ∀ x ∈ X, ∀ y ∈ X, τ x = τ y →
      EF G P.part Set.univ k {(x, y)} := by
    intro X
    by_cases hX : X ∈ P.parts
    · obtain ⟨τ, h⟩ := hB P hP X hX; exact ⟨τ, fun _ => h⟩
    · obtain ⟨τ, _⟩ := hB P hP _ (P.part_mem.2 (mem_univ (ι a))); exact ⟨τ, fun h => absurd h hX⟩
  choose τ hτ using hτ
  let ball : Finset (Finset V) :=
    {Y ∈ P'.parts | (redGraph G P').edist (P'.part (ι a)) Y ≤ ((2 ^ k : ℕ) : ℕ∞)}
  have hball : #ball ≤ (d + 1) ^ (2 ^ k) := ball_card d hP' _ (P'.part_mem.2 (mem_univ _)) _
  let S : Finset (Finset V) := ball ∪ {X, Y}
  have hS : #S ≤ (d + 1) ^ (2 ^ k) + 2 :=
    (card_union_le _ _).trans (add_le_add hball card_le_two)
  have hrep : ∀ B : Finset W, ∃ b, B ∈ R.parts → b ∈ B := by
    intro B
    by_cases hB : B ∈ R.parts
    · obtain ⟨b, hb⟩ := R.nonempty_of_mem_parts hB; exact ⟨b, fun _ => hb⟩
    · exact ⟨a, fun h => absurd h hB⟩
  choose rep hrep using hrep
  have eqEF : ∀ C ∈ R.parts, ∀ x ∈ C, ∀ y ∈ C, EF G P'.part Set.univ k {(ι x, ι y)} := by
    intro C hC x hx y hy
    refine Qp_iff.1 (part_of_le h2 ?_)
    rw [R.part_eq_of_mem hC hx, R.part_eq_of_mem hC hy]
  have hin : ∀ C ∈ R.parts, C ≠ A → ¬ Homogeneous H A C → P'.part (ι (rep C)) ∈ ball := by
    intro C hC hCA hhom
    by_contra hcon
    simp only [ball, mem_filter, not_and, not_le] at hcon
    have hcon := hcon (P'.part_mem.2 (mem_univ _))
    apply hhom
    have pe : ∀ D ∈ R.parts, ∀ x ∈ D, ∀ y ∈ D, P'.part (ι x) = P'.part (ι y) := by
      intro D hD x hx y hy
      exact ((eqEF D hD x hx y hy).pi _ (Set.mem_singleton _) _ (Set.mem_singleton _)).2.2
    have adj : ∀ x ∈ A, ∀ x' ∈ A, ∀ y ∈ C, ∀ y' ∈ C, H.Adj x y → H.Adj x' y' := by
      intro x hx x' hx' y hy y' hy' h
      have dxy : ((2 ^ k : ℕ) : ℕ∞) < (redGraph G P').edist (P'.part (ι x)) (P'.part (ι y)) := by
        rw [pe A hA x hx a ha, pe C hC y hy _ (hrep C hC)]; exact hcon
      have dyx : ((2 ^ k : ℕ) : ℕ∞) < (redGraph G P').edist (P'.part (ι y)) (P'.part (ι x')) := by
        rw [pe A hA x' hx' x hx, SimpleGraph.edist_comm]; exact dxy
      have e1 := EF_far (u := ι y) (eqEF A hA x hx x' hx') dxy
      have e2 := EF_far (u := ι x') (eqEF C hC y hy y' hy') dyx
      rw [hH] at h ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro e
        have := hι e
        subst this
        exact hCA ((R.part_eq_of_mem hC hy').symm.trans (R.part_eq_of_mem hA hx'))
      · have := h.2.1
        rw [fo2 φ hφ e1 (x := ι x) (y := ι y) (x' := ι x') (y' := ι y) (by simp) (by simp),
          fo2 φ hφ e2 (x := ι x') (y := ι y) (x' := ι x') (y' := ι y') (by simp) (by simp)] at this
        exact this
      · have := h.2.2
        rw [fo2 φ hφ e1 (x := ι y) (y := ι x) (x' := ι y) (y' := ι x') (by simp) (by simp),
          fo2 φ hφ e2 (x := ι y) (y := ι x') (x' := ι y') (y' := ι x') (by simp) (by simp)] at this
        exact this
    by_cases hh : ∃ x ∈ A, ∃ y ∈ C, H.Adj x y
    · obtain ⟨x, hx, y, hy, h⟩ := hh
      exact Or.inl fun x' hx' y' hy' => adj x hx x' hx' y hy y' hy' h
    · push Not at hh
      exact Or.inr hh
  let f : Finset W → Finset V × Fin B := fun C =>
    (P.part (ι (rep C)), τ (P.part (ι (rep C))) (ι (rep C)))
  have hcard : #(S ×ˢ (univ : Finset (Fin B))) ≤ ((d + 1) ^ (2 ^ k) + 2) * B := by
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hS
  refine le_trans ?_ hcard
  refine card_le_card_of_injOn f ?_ ?_
  · intro C hC
    simp only [coe_filter, Set.mem_setOf_eq] at hC
    simp only [f, coe_product, Set.mem_prod, coe_univ, Set.mem_univ, and_true, mem_coe]
    have hb := hin C hC.1 hC.2.1 hC.2.2
    by_cases c1 : P.part (ι (rep C)) = X
    · simp [S, c1]
    by_cases c2 : P.part (ι (rep C)) = Y
    · simp [S, c2]
    have := hXY _ (P.part_mem.2 (mem_univ _)) c1 c2
    rw [P'.part_eq_of_mem this (P.mem_part (mem_univ _))] at hb
    exact mem_union_left _ hb
  · intro C hC C' hC' e
    simp only [coe_filter, Set.mem_setOf_eq] at hC hC'
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [← e1] at e2
    have := hτ _ (P.part_mem.2 (mem_univ _)) _ (P.mem_part (mem_univ _)) _
      (e1 ▸ P.mem_part (mem_univ _)) e2
    have := part_of_le h1 (Qp_iff.2 this)
    rwa [R.part_eq_of_mem hC.1 (hrep C hC.1), R.part_eq_of_mem hC'.1 (hrep C' hC'.1)] at this

theorem good_end (H : SimpleGraph W)
    (hB : ∀ (P : Finpartition (univ : Finset V)), IsDPartition G P d → ∀ X ∈ P.parts,
      ∃ τ : V → Fin B, ∀ x ∈ X, ∀ y ∈ X, τ x = τ y → EF G P.part Set.univ k {(x, y)})
    {P : Finpartition (univ : Finset V)} (hP : IsDPartition G P d) (h1 : #P.parts ≤ 1)
    (R : Finpartition (univ : Finset W)) (h : Qp G ι k P ≤ R) : IsDPartition H R B := by
  classical
  intro A hA
  obtain ⟨a, ha⟩ := R.nonempty_of_mem_parts hA
  obtain ⟨τ, hτ⟩ := hB P hP _ (P.part_mem.2 (mem_univ (ι a)))
  have all : ∀ v, v ∈ P.part (ι a) := by
    intro v
    rw [card_le_one.1 h1 _ (P.part_mem.2 (mem_univ (ι a))) _ (P.part_mem.2 (mem_univ v))]
    exact P.mem_part (mem_univ v)
  have hrep : ∀ B : Finset W, ∃ b, B ∈ R.parts → b ∈ B := by
    intro B
    by_cases hB : B ∈ R.parts
    · obtain ⟨b, hb⟩ := R.nonempty_of_mem_parts hB; exact ⟨b, fun _ => hb⟩
    · exact ⟨a, fun h => absurd h hB⟩
  choose rep hrep using hrep
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin B))) (fun C => τ (ι (rep C)))
    (fun _ _ => by simp) ?_).trans (by simp)
  intro C hC C' hC' e
  simp only [coe_filter, Set.mem_setOf_eq] at hC hC'
  have := part_of_le h (Qp_iff.2 (hτ _ (all _) _ (all _) e))
  rwa [R.part_eq_of_mem hC.1 (hrep C hC.1), R.part_eq_of_mem hC'.1 (hrep C' hC'.1)] at this

open FirstOrder FirstOrder.Language in
theorem goal_core (φ : Language.graph.Formula (Fin 2)) (hφ : qdepth φ ≤ k)
    (hι : Function.Injective ι) (H : SimpleGraph W)
    (hH : ∀ x y, H.Adj x y ↔ (interp φ G).Adj (ι x) (ι y))
    (hB : ∀ (P : Finpartition (univ : Finset V)), IsDPartition G P d → ∀ X ∈ P.parts,
      ∃ τ : V → Fin B, ∀ x ∈ X, ∀ y ∈ X, τ x = τ y → EF G P.part Set.univ k {(x, y)})
    (hG : TwinWidthLE G d) : TwinWidthLE H (((d + 1) ^ (2 ^ k) + 2) * B) := by
  classical
  obtain ⟨N, P, h0, hN, hm, hd⟩ := hG
  let D := ((d + 1) ^ (2 ^ k) + 2) * B
  have hbot : Qp G ι k (P 0) = ⊥ := by
    refine le_bot_iff.1 (le_of_part ?_)
    intro x y h
    have := ((Qp_iff.1 h).pi _ (Set.mem_singleton _) _ (Set.mem_singleton _)).2.2
    simp only at this
    have e : ι x ∈ (P 0).part (ι y) := this ▸ (P 0).mem_part (mem_univ _)
    have e2 := (P 0).part_mem.2 (mem_univ (ι y))
    have e3 := (P 0).mem_part (mem_univ (ι y))
    rw [h0] at e e2 e3
    obtain ⟨z, _, hz⟩ := Finpartition.mem_bot_iff.1 e2
    rw [← hz, mem_singleton] at e e3
    rw [hι (e.trans e3.symm)]
  have hreach : ∀ i : Fin (N + 1), Relation.ReflTransGen
      (fun R R' => IsMergeStep R R' ∧ IsDPartition H R' D) ⊥ (Qp G ι k (P i)) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [hbot]
    | succ i ih =>
      refine ih.trans (chain H D _ _ _ rfl ?_ ?_)
      · refine le_of_part fun x y h => ?_
        rw [Qp_iff] at h ⊢
        exact h.color (fun x y e => part_of_le (merge_mem (hm i)).1 e)
      · exact good_mid φ hφ hι H hH hB (hm i) (hd _) (hd _)
  have hBD : B ≤ D := Nat.le_mul_of_pos_left _ (by positivity)
  have hall := (hreach (Fin.last N)).trans (chain H D ⊤ _ _ rfl le_top
    (fun R hR _ A hA => (good_end H hB (hd _) hN R hR A hA).trans hBD))
  obtain ⟨M, p, p0, pM, hp⟩ := seq_of_rtg hall
  refine ⟨M, fun i => p i, by simpa using p0, ?_, ?_, ?_⟩
  · simp only [Fin.val_last, pM]
    exact (card_le_card (Finpartition.parts_top_subset _)).trans (by simp)
  · intro i
    exact (hp i i.2).1
  · intro i
    by_cases hi : i.1 = 0
    · simp only [hi, p0]
      intro A hA
      obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 hA
      rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]
        intro C hC
        obtain ⟨c, _, rfl⟩ := Finpartition.mem_bot_iff.1 hC
        rintro ⟨_, h⟩
        apply h
        by_cases hac : H.Adj a c
        · exact Or.inl (by simpa using hac)
        · exact Or.inr (by simpa using hac)
    · obtain ⟨j, hj⟩ : ∃ j, i.1 = j + 1 := ⟨i.1 - 1, by omega⟩
      simp only [hj]
      exact (hp j (by have := i.2; omega)).2

end Goal

open FirstOrder FirstOrder.Language in
theorem T8_3 (φ : Language.graph.Formula (Fin 2)) (d : ℕ) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), TwinWidthI.BoolWidth.TwinWidthLE G d →
      ∀ S : Finset V, TwinWidthI.BoolWidth.TwinWidthLE ((interp φ G).induce (S : Set V)) D := by
  obtain ⟨B, hB⟩ := count d (qdepth φ)
  refine ⟨((d + 1) ^ (2 ^ (qdepth φ)) + 2) * B, ?_⟩
  intro V _ _ G hG S
  exact goal_core (ι := fun x : ((S : Set V) : Type) => x.1) φ le_rfl Subtype.val_injective _
    (fun x y => Iff.rfl) (hB V G) hG

end Me6

open TwinWidthI.FOInterp
open Finset FirstOrder FirstOrder.Language

theorem solution (φ : Language.graph.Formula (Fin 2)) (hφ : φ.IsPrenex) (d : ℕ) :
    ∃ D : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), TwinWidthI.BoolWidth.TwinWidthLE G d →
      ∀ S : Finset V, TwinWidthI.BoolWidth.TwinWidthLE ((interp φ G).induce (S : Set V)) D := by
  exact Me6.T8_3 φ d
