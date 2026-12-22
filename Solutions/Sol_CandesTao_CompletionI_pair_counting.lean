import Definitions.Def_CandesTao_CompletionI_AdmissiblePair
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators

open CandesTao.CompletionI

noncomputable section PairCount
open Classical

variable {j k : ℕ}

/-- the canonical predecessor -/
def pr (x : PathIndex j k) : PathIndex j k :=
  if x.2.2.val = 0 then
    (if x.2.1.val = 0 then (⟨x.1.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩, 1, 0)
      else (x.1, 0, 0))
  else x.prev

lemma new_value_unique {α : Type*} (f g : α → ℕ) (x : α) (S : Set α)
    (hfg : ∀ y ∈ S, f y = g y)
    (hf : IsInitialSegment (f '' S ∪ {f x})) (hg : IsInitialSegment (g '' S ∪ {g x}))
    (hfn : ∀ y ∈ S, f y ≠ f x) (hgn : ∀ y ∈ S, g y ≠ g x) : f x = g x := by
  have himg : f '' S = g '' S := Set.image_congr hfg
  obtain ⟨m, hm⟩ := hf
  obtain ⟨m', hm'⟩ := hg
  rw [← himg] at hm'
  have hfx : f x ∉ f '' S := by rintro ⟨y, hy, h⟩; exact hfn y hy h
  have hgx : g x ∉ f '' S := by rw [himg]; rintro ⟨y, hy, h⟩; exact hgn y hy h
  have hfin : (f '' S).Finite :=
    (Set.finite_Icc 1 m).subset (by rw [← hm]; exact Set.subset_union_left)
  have h1 : (f '' S ∪ {f x}).ncard = (f '' S).ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hfx hfin]
  have h2 : (f '' S ∪ {g x}).ncard = (f '' S).ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hgx hfin]
  have hc : ∀ a : ℕ, (Set.Icc 1 a).ncard = a := by
    intro a; rw [← Finset.coe_Icc, Set.ncard_coe_finset]; simp
  rw [hm, hc] at h1
  rw [hm', hc] at h2
  have hmm : m = m' := by omega
  have : f x ∈ f '' S ∪ {g x} := by
    rw [hm', ← hmm, ← hm]; right; rfl
  rcases this with h | h
  · exact absurd h hfx
  · exact h

lemma pos_injective : Function.Injective (PathIndex.pos (j := j) (k := k)) := by
  rintro ⟨i, u, l⟩ ⟨i', u', l'⟩ h
  simp only [PathIndex.pos] at h
  have hl := l.isLt; have hl' := l'.isLt
  have hk : 0 < k + 1 := Nat.succ_pos k
  have h1 : l.val = l'.val := by
    have := congrArg (· % (k+1)) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] using this
  have h2 : i.val * 2 + u.val = i'.val * 2 + u'.val := by
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel h)
  have := u.isLt; have := u'.isLt
  ext <;> simp <;> omega

lemma pr_trichotomy (s t : PathIndex j k → ℕ) (h : IsAdmissible j k s t) (x : PathIndex j k)
    (hx : x ∉ recycledNonRookMoves s t)
    (hA : ¬ ((pr x).pos < x.pos ∧ s (pr x) = s x))
    (hB : ¬ ((pr x).pos < x.pos ∧ t (pr x) = t x)) :
    ∀ y : PathIndex j k, y.pos < x.pos → s y ≠ s x ∧ t y ≠ t x := by
  obtain ⟨i, u, l⟩ := x
  by_cases hl : l.val = 0
  · have hl0 : l = 0 := Fin.ext hl
    subst hl0
    by_cases hu : u.val = 0
    · have hu0 : u = 0 := Fin.ext hu
      subst hu0
      by_cases hi : i.val = 0
      · intro y hy
        simp [PathIndex.pos, hi] at hy
      · exfalso
        apply hA
        have hpr : pr ((i, 0, 0) : PathIndex j k)
            = (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, 1, 0) := by
          simp [pr]
        rw [hpr]
        refine ⟨?_, ?_⟩
        · simp only [PathIndex.pos]
          simp only [Fin.val_zero, Fin.val_one, add_zero]
          apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
          omega
        · rw [(h.1 _).1]
          congr 2
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := i.isLt; omega⟩
          rw [finRotate_of_lt (by have := i.isLt; omega)]
          apply Fin.ext; simp; omega
    · have hu0 : u = 1 := Fin.ext (by have := u.isLt; simp; omega)
      subst hu0
      exfalso
      apply hB
      have hpr : pr ((i, 1, 0) : PathIndex j k) = (i, 0, 0) := by simp [pr]
      rw [hpr]
      refine ⟨?_, ((h.1 i).2).symm⟩
      simp only [PathIndex.pos, Fin.val_zero, Fin.val_one, add_zero]
      apply Nat.mul_lt_mul_of_pos_right _ (Nat.succ_pos k)
      omega
  · have hpr : pr ((i, u, l) : PathIndex j k) = PathIndex.prev (i, u, l) := by
      simp [pr, hl]
    rw [hpr] at hA hB
    have hpos : (PathIndex.prev ((i, u, l) : PathIndex j k)).pos
        < PathIndex.pos ((i, u, l) : PathIndex j k) := by
      simp only [PathIndex.pos, PathIndex.prev]; omega
    intro y hy
    by_contra hcon
    apply hx
    simp only [recycledNonRookMoves, nonRookMoves, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨Nat.pos_of_ne_zero hl, fun h' => hA ⟨hpos, h'⟩, fun h' => hB ⟨hpos, h'⟩⟩,
      y, hy, ?_⟩
    by_contra h2
    push Not at h2
    exact hcon h2

lemma prefix_eq (s : PathIndex j k → ℕ) (x : PathIndex j k) :
    {v | ∃ y : PathIndex j k, y.pos ≤ x.pos ∧ s y = v}
      = s '' {y | y.pos < x.pos} ∪ {s x} := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy.lt_or_eq with h | h
    · left; exact ⟨y, h, rfl⟩
    · right; rw [pos_injective h]; rfl
  · rintro (⟨y, hy, rfl⟩ | h)
    · exact ⟨y, le_of_lt hy, rfl⟩
    · exact ⟨x, le_rfl, h.symm⟩

def enumT (q : ℕ) (T : Finset (PathIndex j k)) (hT : T.card = q) : Fin q ≃ T :=
  (T.equivFinOfCardEq hT).symm

abbrev Code (j k q N : ℕ) :=
  Finset (PathIndex j k) × (PathIndex j k → Bool × Bool) × (PathIndex j k → Fin N) ×
    (Fin q → Fin N)

lemma count_le (j k q N : ℕ) :
    Nat.card {st : (PathIndex j k → Fin N) × (PathIndex j k → Fin N) //
    IsStronglyAdmissible j k (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ)) ∧
      (recycledNonRookMoves (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ))).card = q}
    ≤ Nat.card (Code j k q N) := by
  let F : {st : (PathIndex j k → Fin N) × (PathIndex j k → Fin N) //
    IsStronglyAdmissible j k (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ)) ∧
      (recycledNonRookMoves (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ))).card = q} →
      Code j k q N := fun st =>
    (recycledNonRookMoves (fun x => (st.1.1 x : ℕ)) (fun x => (st.1.2 x : ℕ)),
     fun x => (decide ((pr x).pos < x.pos ∧ (st.1.1 (pr x) : ℕ) = st.1.1 x),
               decide ((pr x).pos < x.pos ∧ (st.1.2 (pr x) : ℕ) = st.1.2 x)),
     fun x => if ((pr x).pos < x.pos ∧ (st.1.1 (pr x) : ℕ) = st.1.1 x) then st.1.2 x
        else st.1.1 x,
     fun a => st.1.2 (enumT q _ st.2.2 a))
  apply Nat.card_le_card_of_injective F
  rintro ⟨⟨s, t⟩, ⟨⟨hadm, hr⟩, hq⟩⟩ ⟨⟨s', t'⟩, ⟨⟨hadm', hr'⟩, hq'⟩⟩ hF
  have hT := congrArg (fun c => c.1) hF
  have hAB := congrArg (fun c => c.2.1) hF
  have ha := congrArg (fun c => c.2.2.1) hF
  have hb := congrArg (fun c => c.2.2.2) hF
  clear hF
  simp only [F] at hT hAB ha hb
  have hA : ∀ x, ((pr x).pos < x.pos ∧ (s (pr x) : ℕ) = s x) ↔
      ((pr x).pos < x.pos ∧ (s' (pr x) : ℕ) = s' x) := by
    intro x; have := congrArg Prod.fst (congrFun hAB x); exact decide_eq_decide.1 this
  have hB : ∀ x, ((pr x).pos < x.pos ∧ (t (pr x) : ℕ) = t x) ↔
      ((pr x).pos < x.pos ∧ (t' (pr x) : ℕ) = t' x) := by
    intro x; have := congrArg Prod.snd (congrFun hAB x); exact decide_eq_decide.1 this
  have hbT : ∀ x ∈ recycledNonRookMoves (fun x => (s x : ℕ)) (fun x => (t x : ℕ)),
      t x = t' x := by
    intro x hx
    have key : ∀ (T T' : Finset (PathIndex j k)) (h : T.card = q) (h' : T'.card = q),
        T = T' → ∀ a, ((enumT q T h a : T) : PathIndex j k) = enumT q T' h' a := by
      intro T T' h h' e; subst e; intro a; rfl
    have h1 := congrFun hb ((enumT q _ hq).symm ⟨x, hx⟩)
    simp only at h1
    rw [← key _ _ hq hq' hT] at h1
    simpa using h1
  have main : ∀ n, ∀ x : PathIndex j k, x.pos = n → s x = s' x ∧ t x = t' x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx
    have ih' : ∀ y : PathIndex j k, y.pos < x.pos → s y = s' y ∧ t y = t' y :=
      fun y hy => ih y.pos (hx ▸ hy) y rfl
    have hax := congrFun ha x
    by_cases h1 : ((pr x).pos < x.pos ∧ (s (pr x) : ℕ) = s x)
    · have h1' := (hA x).1 h1
      rw [if_pos h1, if_pos h1'] at hax
      refine ⟨?_, hax⟩
      apply Fin.ext
      rw [← h1.2, ← h1'.2, (ih' _ h1.1).1]
    · have h1' := fun h => h1 ((hA x).2 h)
      rw [if_neg h1, if_neg h1'] at hax
      by_cases h2 : ((pr x).pos < x.pos ∧ (t (pr x) : ℕ) = t x)
      · have h2' := (hB x).1 h2
        refine ⟨hax, ?_⟩
        apply Fin.ext
        rw [← h2.2, ← h2'.2, (ih' _ h2.1).2]
      · have h2' := fun h => h2 ((hB x).2 h)
        refine ⟨hax, ?_⟩
        by_cases hxT : x ∈ recycledNonRookMoves (fun x => (s x : ℕ)) (fun x => (t x : ℕ))
        · exact hbT x hxT
        · have hn := pr_trichotomy _ _ hadm x hxT h1 h2
          have hn' := pr_trichotomy _ _ hadm' x (hT ▸ hxT) h1' h2'
          apply Fin.ext
          refine new_value_unique (fun x => (t x : ℕ)) (fun x => (t' x : ℕ)) x
            {y | y.pos < x.pos} ?_ ?_ ?_ (fun y hy => (hn y hy).2) (fun y hy => (hn' y hy).2)
          · intro y hy; exact congrArg Fin.val (ih' y hy).2
          · rw [← prefix_eq]; exact (hadm.2 x).2
          · rw [← prefix_eq]; exact (hadm'.2 x).2
  apply Subtype.ext
  apply Prod.ext
  · funext x; exact (main _ x rfl).1
  · funext x; exact (main _ x rfl).2

lemma card_code (j k q N : ℕ) :
    Nat.card (Code j k q N) = 8 ^ (2 * j * (k+1)) * N ^ (2 * j * (k+1) + q) := by
  have hP : Fintype.card (PathIndex j k) = 2 * j * (k+1) := by
    simp [PathIndex]; ring
  rw [Nat.card_eq_fintype_card]
  simp only [Code, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, hP]
  rw [pow_add, show (8:ℕ) = 2 * (2 * 2) by norm_num, mul_pow 2 (2*2)]
  ring

end PairCount

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ j k q : ℕ,
        (strongPairCount j k q : ℝ) ≤
          (C * ((j : ℝ) * ((k : ℝ) + 1))) ^ (2 * j * (k + 1) + q) := by
  refine ⟨24, by norm_num, ?_⟩
  intro j k q
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      have := count_le 0 k 0 (2 * 0 * (k+1) + 1)
      rw [card_code] at this
      have h2 : strongPairCount 0 k 0 ≤ 1 := by
        unfold strongPairCount; simpa using this
      simpa using h2
    · have h0 : strongPairCount 0 k q = 0 := by
        unfold strongPairCount
        have : IsEmpty {st : (PathIndex 0 k → Fin (2 * 0 * (k + 1) + 1)) ×
            (PathIndex 0 k → Fin (2 * 0 * (k + 1) + 1)) //
          IsStronglyAdmissible 0 k (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ)) ∧
          (recycledNonRookMoves (fun x => (st.1 x : ℕ)) (fun x => (st.2 x : ℕ))).card = q} := by
          constructor
          rintro ⟨st, -, h⟩
          rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)] at h
          omega
        exact Nat.card_of_isEmpty
      rw [h0]
      simp
  · have h1 := count_le j k q (2 * j * (k+1) + 1)
    rw [card_code] at h1
    have h2 : (strongPairCount j k q : ℝ) ≤
        8 ^ (2 * j * (k+1)) * ((2 * j * (k+1) + 1 : ℕ) : ℝ) ^ (2 * j * (k+1) + q) := by
      unfold strongPairCount; exact_mod_cast h1
    refine h2.trans ?_
    have hM : (1:ℝ) ≤ (j:ℝ) * ((k:ℝ) + 1) := by
      have : 1 ≤ j * (k+1) := Nat.mul_pos hj (Nat.succ_pos k)
      exact_mod_cast this
    have h3 : (8:ℝ) ^ (2 * j * (k+1)) ≤ 8 ^ (2 * j * (k+1) + q) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    have h4 : ((2 * j * (k+1) + 1 : ℕ) : ℝ) ≤ 3 * ((j:ℝ) * ((k:ℝ) + 1)) := by
      push_cast; nlinarith
    calc (8:ℝ) ^ (2 * j * (k+1)) * ((2 * j * (k+1) + 1 : ℕ) : ℝ) ^ (2 * j * (k+1) + q)
        ≤ 8 ^ (2 * j * (k+1) + q) * (3 * ((j:ℝ) * ((k:ℝ) + 1))) ^ (2 * j * (k+1) + q) := by
          gcongr
      _ = _ := by rw [← mul_pow]; congr 1; ring
