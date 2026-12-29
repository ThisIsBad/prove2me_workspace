import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback

set_option autoImplicit false

open ChvatalSankoff

namespace CS24Aux

open TernarySync.Alphabet

lemma lcs_bdd {α : Type*} (x y : List α) :
    BddAbove {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
  ⟨x.length, by rintro k ⟨z, hz, -, rfl⟩; exact hz.length_le⟩

lemma le_lcs {α : Type*} {x y z : List α} (hx : z.Sublist x) (hy : z.Sublist y) :
    z.length ≤ lcs x y :=
  le_csSup (lcs_bdd x y) ⟨z, hx, hy, rfl⟩

lemma lcs_spec {α : Type*} (x y : List α) :
    ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = lcs x y := by
  have hne : Set.Nonempty {k : ℕ | ∃ z : List α, z.Sublist x ∧ z.Sublist y ∧ z.length = k} :=
    ⟨0, [], List.nil_sublist _, List.nil_sublist _, rfl⟩
  exact Nat.sSup_mem hne (lcs_bdd x y)

lemma lcs_le_left {α : Type*} (x y : List α) : lcs x y ≤ x.length := by
  obtain ⟨z, hz, -, h⟩ := lcs_spec x y
  rw [← h]; exact hz.length_le

lemma lcs_le_right {α : Type*} (x y : List α) : lcs x y ≤ y.length := by
  obtain ⟨z, -, hz, h⟩ := lcs_spec x y
  rw [← h]; exact hz.length_le

lemma lcs_cons_cons {α : Type*} (U V : List α) (c : α) :
    lcs (c :: U) (c :: V) = 1 + lcs U V := by
  apply le_antisymm
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec (c :: U) (c :: V)
    have t1 := h1.tail
    have t2 := h2.tail
    simp only [List.tail_cons] at t1 t2
    have := le_lcs t1 t2
    rw [List.length_tail] at this
    omega
  · obtain ⟨z, h1, h2, hz⟩ := lcs_spec U V
    have := le_lcs (h1.cons₂ c) (h2.cons₂ c)
    simp only [List.length_cons] at this
    omega

lemma lcs_replicate (h : ℕ) (X Y : List Bool) :
    lcs (List.replicate h false ++ X) (List.replicate h false ++ Y) = h + lcs X Y := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, lcs_cons_cons, ih]
    ring

end CS24Aux

open CS24Aux in
theorem solution :
    (∀ (U V : List Bool) (c : Bool),
      TernarySync.Alphabet.lcs (c :: U) (c :: V) = 1 + TernarySync.Alphabet.lcs U V) ∧
    (∀ (h n : ℕ) (A B : List Bool), A.length = n → B.length = n →
      (∀ i j : ℕ, i ≤ n → j ≤ n →
        lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) (h + i) (h + j) =
          h + lcsTable A B i j) ∧
      (∀ r s : ℕ, r ≤ h + n → s ≤ h + n → min r s ≤ h →
        lcsTable (List.replicate h false ++ A) (List.replicate h false ++ B) r s = min r s)) := by
  refine ⟨fun U V c => lcs_cons_cons U V c, ?_⟩
  intro h n A B hA hB
  refine ⟨?_, ?_⟩
  · intro i j _ _
    unfold lcsTable
    have e1 : (List.replicate h false ++ A).take (h + i) = List.replicate h false ++ A.take i := by
      have := List.take_length_add_append (l₁ := List.replicate h false) (l₂ := A) i
      simpa using this
    have e2 : (List.replicate h false ++ B).take (h + j) = List.replicate h false ++ B.take j := by
      have := List.take_length_add_append (l₁ := List.replicate h false) (l₂ := B) j
      simpa using this
    rw [e1, e2, lcs_replicate]
  · intro r s hr hs hmin
    unfold lcsTable
    apply le_antisymm
    · apply le_min
      · have := lcs_le_left ((List.replicate h false ++ A).take r)
          ((List.replicate h false ++ B).take s)
        simp only [List.length_take, List.length_append, List.length_replicate] at this
        omega
      · have := lcs_le_right ((List.replicate h false ++ A).take r)
          ((List.replicate h false ++ B).take s)
        simp only [List.length_take, List.length_append, List.length_replicate] at this
        omega
    · have sub : ∀ (t : ℕ) (C : List Bool), min r s ≤ t → min r s ≤ h →
          (List.replicate (min r s) false).Sublist ((List.replicate h false ++ C).take t) := by
        intro t C ht hh
        rw [List.take_append, List.take_replicate]
        refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
        rw [List.replicate_sublist_replicate]
        omega
      have := le_lcs (sub r A (min_le_left _ _) hmin) (sub s B (min_le_right _ _) hmin)
      simpa using this
