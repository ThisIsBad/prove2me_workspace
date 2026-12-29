import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family

set_option autoImplicit false


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

def rk {m : ℕ} : Fin 3 → Ground m → ℕ := ![rank₁, rank₂, rank₃]

lemma order_le_iff (m : ℕ) (i : Fin 3) (x z : Ground m) :
    (order m i).le x z ↔ rk i x ≤ rk i z := by
  fin_cases i <;> exact Iff.rfl

lemma isInitialSegment_iff {m : ℕ} (i : Fin 3) (I : Set (Ground m)) :
    IsInitialSegment (order m i) I ↔ ∀ x ∈ I, ∀ z, rk i z ≤ rk i x → z ∈ I := by
  simp only [IsInitialSegment, order_le_iff]

lemma mem_L_iff {m : ℕ} (X : Set (Ground m)) :
    X ∈ L m ↔ ∀ x, x ∉ X → ∃ i : Fin 3, ∀ z ∈ X, rk i z < rk i x := by
  simp only [L, segmentIntersections, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I, hI, rfl⟩ x hx
    simp only [Set.mem_iInter, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun z hz => ?_⟩
    rw [Set.mem_iInter] at hz
    by_contra h
    exact hi ((isInitialSegment_iff i _).1 (hI i) z (hz i) x (not_lt.1 h))
  · intro h
    refine ⟨fun i => {z | ∃ w ∈ X, rk i z ≤ rk i w}, fun i => ?_, ?_⟩
    · rw [isInitialSegment_iff]
      rintro x ⟨w, hw, hxw⟩ z hzx
      exact ⟨w, hw, hzx.trans hxw⟩
    · ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx i; exact ⟨x, hx, le_rfl⟩
      · intro hx
        by_contra hnx
        obtain ⟨i, hi⟩ := h x hnx
        obtain ⟨w, hw, hxw⟩ := hx i
        exact absurd (hi w hw) (not_lt.2 hxw)

lemma isClosed_iff {m : ℕ} (X : Set (Ground m)) : (closure m).IsClosed X ↔ X ∈ L m := Iff.rfl

lemma mem_closure_iff {m : ℕ} (S : Set (Ground m)) (x : Ground m) :
    x ∈ closure m S ↔ ∀ i : Fin 3, ∃ z ∈ S, rk i x ≤ rk i z := by
  constructor
  · intro hx
    have hD : (closure m).IsClosed {x | ∀ i : Fin 3, ∃ z ∈ S, rk i x ≤ rk i z} := by
      rw [isClosed_iff, mem_L_iff]
      intro w hw
      simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_le] at hw
      obtain ⟨i, hi⟩ := hw
      refine ⟨i, fun z hz => ?_⟩
      obtain ⟨t, ht, hzt⟩ := hz i
      exact lt_of_le_of_lt hzt (hi t ht)
    have hS : S ⊆ {x | ∀ i : Fin 3, ∃ z ∈ S, rk i x ≤ rk i z} := by
      intro z hz i; exact ⟨z, hz, le_rfl⟩
    exact ClosureOperator.closure_min hS hD hx
  · intro hx
    by_contra hnx
    obtain ⟨i, hi⟩ := (mem_L_iff _).1 ((closure m).isClosed_closure S) x hnx
    obtain ⟨z, hz, hxz⟩ := hx i
    exact absurd (hi z ((closure m).le_closure S hz)) (not_lt.2 hxz)

lemma exists_fin3 {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h) <;> exact ⟨_, h⟩

lemma mem_L_iff3 {m : ℕ} (X : Set (Ground m)) :
    X ∈ L m ↔ ∀ x, x ∉ X → (∀ z ∈ X, rank₁ z < rank₁ x) ∨ (∀ z ∈ X, rank₂ z < rank₂ x) ∨
      (∀ z ∈ X, rank₃ z < rank₃ x) := by
  rw [mem_L_iff]
  simp only [exists_fin3]
  rfl

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma mem_L_iff_ex {m : ℕ} (X : Set (Ground m)) :
    X ∈ L m ↔
      (d ∉ X → a ∉ X ∨ (f ∉ X ∧ ∀ k, y k ∉ X)) ∧
      (u ∉ X → (v ∉ X ∧ d ∉ X ∧ f ∉ X ∧ ∀ k, y k ∉ X) ∨ (a ∉ X ∧ d ∉ X) ∨
        (a ∉ X ∧ v ∉ X ∧ f ∉ X)) ∧
      (v ∉ X → (d ∉ X ∧ f ∉ X ∧ ∀ k, y k ∉ X) ∨ (a ∉ X ∧ u ∉ X ∧ d ∉ X ∧ ∀ k, y k ∉ X) ∨
        (a ∉ X ∧ f ∉ X)) ∧
      (∀ k : Fin m, y k ∉ X → (f ∉ X ∧ ∀ j : Fin m, y j ∈ X → j.val < k.val) ∨
        (a ∉ X ∧ u ∉ X ∧ d ∉ X ∧ ∀ j : Fin m, y j ∈ X → j.val < k.val) ∨
        (a ∉ X ∧ u ∉ X ∧ v ∉ X ∧ f ∉ X ∧ ∀ j : Fin m, y j ∈ X → k.val < j.val)) := by
  rw [mem_L_iff3]
  constructor
  · intro h
    refine ⟨fun hd => ?_, fun hu => ?_, fun hv => ?_, fun k hk => ?_⟩
    · rcases h d hd with hi | hi | hi
      · exact Or.inr ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => absurd (hi _ hw) (by have := j.isLt; simp [rank₁, rank₂, rank₃] <;> omega))⟩
      · exact Or.inl ((fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)))
      · exact Or.inr ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => absurd (hi _ hw) (by have := j.isLt; simp [rank₁, rank₂, rank₃] <;> omega))⟩
    · rcases h u hu with hi | hi | hi
      · exact Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => absurd (hi _ hw) (by have := j.isLt; simp [rank₁, rank₂, rank₃] <;> omega))⟩
      · exact Or.inr (Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega))⟩)
      · exact Or.inr (Or.inr ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega))⟩)
    · rcases h v hv with hi | hi | hi
      · exact Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => absurd (hi _ hw) (by have := j.isLt; simp [rank₁, rank₂, rank₃] <;> omega))⟩
      · exact Or.inr (Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => absurd (hi _ hw) (by have := j.isLt; simp [rank₁, rank₂, rank₃] <;> omega))⟩)
      · exact Or.inr (Or.inr ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega))⟩)
    · have hk' := k.isLt
      rcases h (y k) hk with hi | hi | hi
      · exact Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => by have h1 := hi _ hw; have := j.isLt; simp [rank₁, rank₂, rank₃] at h1 <;> omega)⟩
      · exact Or.inr (Or.inl ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => by have h1 := hi _ hw; have := j.isLt; simp [rank₁, rank₂, rank₃] at h1 <;> omega)⟩)
      · exact Or.inr (Or.inr ⟨(fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun hw => absurd (hi _ hw) (by simp [rank₁, rank₂, rank₃] <;> omega)), (fun j hw => by have h1 := hi _ hw; have := j.isLt; simp [rank₁, rank₂, rank₃] at h1 <;> omega)⟩)
  · rintro ⟨hd, hu, hv, hy⟩ x hx
    rcases x with _|_|_|_|_|k
    · right; left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
    · rcases hu hx with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
      · right; left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
      · right; right; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
    · rcases hv hx with ⟨h1, h2, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
      · right; left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
      · right; right; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
    · rcases hd hx with h1 | ⟨h1, h2⟩
      · right; left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
      · left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
    · left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _))
    · have hk' := k.isLt
      rcases hy k hx with ⟨h1, H⟩ | ⟨h1, h2, h3, H⟩ | ⟨h1, h2, h3, h4, H⟩
      · left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _) | (have hh2 := H _ hz; simp only [Fin.val_mk] at hh2; omega))
      · right; left; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _) | (have hh2 := H _ hz; simp only [Fin.val_mk] at hh2; omega))
      · right; right; (intro z hz; rcases z with _|_|_|_|_|⟨j, hj⟩ <;> simp only [rank₁, rank₂, rank₃] <;> first | omega | exact absurd hz ‹_› | exact absurd hz (‹∀ k : Fin _, y k ∉ _› _) | (have hh2 := H _ hz; simp only [Fin.val_mk] at hh2; omega))

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma cover_lemma {m : ℕ} (P : (closure m).Closeds) (W : Set (Ground m)) (hW : W ∈ L m)
    (hPW : P.1 ⊂ W) (hmin : ∀ Z : (closure m).Closeds, P < Z → W ⊆ Z.1) :
    (∀ Z, P ⋖ Z ↔ Z.1 = W) ∧ InfIrred P := by
  refine ⟨fun Z => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · have h1 := hmin Z h.1
    by_contra hne
    have h2 : W ⊂ Z.1 := Set.ssubset_iff_subset_ne.2 ⟨h1, fun h' => hne h'.symm⟩
    exact h.2 (show P < ⟨W, hW⟩ from hPW) (show (⟨W, hW⟩ : (closure m).Closeds) < Z from h2)
  · refine ⟨show P.1 ⊂ Z.1 by rw [h]; exact hPW, fun c hPc hcZ => ?_⟩
    have h1 := hmin c hPc
    have hcZ' : c.1 ⊂ Z.1 := hcZ
    rw [h] at hcZ'
    exact absurd (h1.trans_ssubset hcZ') (ssubset_irrefl _)
  · intro hmax
    have h1 : (⟨W, hW⟩ : (closure m).Closeds) ≤ P := hmax (show P ≤ ⟨W, hW⟩ from hPW.subset)
    exact (ssubset_iff_subset_not_subset.1 hPW).2 h1
  · intro b c hbc
    by_contra hcon
    push_neg at hcon
    have hPb : P ≤ b := hbc ▸ inf_le_left
    have hPc : P ≤ c := hbc ▸ inf_le_right
    have h1 := hmin b (lt_of_le_of_ne hPb (Ne.symm hcon.1))
    have h2 := hmin c (lt_of_le_of_ne hPc (Ne.symm hcon.2))
    have h3 : W ⊆ (b ⊓ c).1 := Set.subset_inter h1 h2
    rw [hbc] at h3
    exact (ssubset_iff_subset_not_subset.1 hPW).2 h3

lemma not_le_of_mem {m : ℕ} (P Q : (closure m).Closeds) (x : Ground m) (hx : x ∈ P.1)
    (hx' : x ∉ Q.1) : ¬ P ≤ Q := fun h => hx' (h hx)

end Fa1

open Fa1 in
theorem solution (m : ℕ) (hm : 1 ≤ m) :
    ∃ P Q R : (closure m).Closeds,
      P.1 = {a, u, v} ∧ Q.1 = {f, v} ∪ Y m ∧ R.1 = {d} ∪ Y m ∧
      (¬ P ≤ Q ∧ ¬ Q ≤ P ∧ ¬ P ≤ R ∧ ¬ R ≤ P ∧ ¬ Q ≤ R ∧ ¬ R ≤ Q) ∧
      (P.1 ∪ {d} ∈ L m ∧ (∀ Z, P ⋖ Z ↔ Z.1 = P.1 ∪ {d}) ∧ ∀ Z, P < Z → P.1 ∪ {d} ⊆ Z.1) ∧
      (Q.1 ∪ {u} ∈ L m ∧ (∀ Z, Q ⋖ Z ↔ Z.1 = Q.1 ∪ {u}) ∧ ∀ Z, Q < Z → Q.1 ∪ {u} ⊆ Z.1) ∧
      (R.1 ∪ {u} ∈ L m ∧ (∀ Z, R ⋖ Z ↔ Z.1 = R.1 ∪ {u}) ∧ ∀ Z, R < Z → R.1 ∪ {u} ⊆ Z.1) ∧
      InfIrred P ∧ InfIrred Q ∧ InfIrred R := by
  have hP : ({a, u, v} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp
  have hQ : ({f, v} ∪ Y m : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp [Y]
  have hR : ({d} ∪ Y m : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp [Y]
  have hP' : ({a, u, v} ∪ {d} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp
  have hQ' : ({f, v} ∪ Y m ∪ {u} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp [Y]
  have hR' : ({d} ∪ Y m ∪ {u} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp [Y]
  -- strictly larger closed sets contain the indicated point
  have kP : ∀ Z : (closure m).Closeds, ({a, u, v} : Set (Ground m)) ⊂ Z.1 → d ∈ Z.1 := by
    intro Z hZ
    by_contra hd
    have hc := ((mem_L_iff_ex Z.1).1 Z.2).1 hd
    have ha : a ∈ Z.1 := hZ.subset (by simp)
    rcases hc with hc | ⟨hf, hy⟩
    · exact hc ha
    · apply (ssubset_iff_subset_not_subset.1 hZ).2
      intro x hx
      rcases x with _|_|_|_|_|k
      · simp
      · simp
      · simp
      · exact absurd hx hd
      · exact absurd hx hf
      · exact absurd hx (hy _)
  have kQ : ∀ Z : (closure m).Closeds, ({f, v} ∪ Y m : Set (Ground m)) ⊂ Z.1 → u ∈ Z.1 := by
    intro Z hZ
    by_contra hu
    have hc := ((mem_L_iff_ex Z.1).1 Z.2).2.1 hu
    have hf : f ∈ Z.1 := hZ.subset (by simp)
    rcases hc with ⟨-, -, hc, -⟩ | ⟨ha, hd⟩ | ⟨-, -, hc⟩
    · exact hc hf
    · apply (ssubset_iff_subset_not_subset.1 hZ).2
      intro x hx
      rcases x with _|_|_|_|_|k
      · exact absurd hx ha
      · exact absurd hx hu
      · simp
      · exact absurd hx hd
      · simp
      · simp [Y]
    · exact hc hf
  have kR : ∀ Z : (closure m).Closeds, ({d} ∪ Y m : Set (Ground m)) ⊂ Z.1 → u ∈ Z.1 := by
    intro Z hZ
    by_contra hu
    have hc := ((mem_L_iff_ex Z.1).1 Z.2).2.1 hu
    have hd : d ∈ Z.1 := hZ.subset (by simp)
    rcases hc with ⟨-, hc, -, -⟩ | ⟨-, hc⟩ | ⟨ha, hv, hf⟩
    · exact hc hd
    · exact hc hd
    · apply (ssubset_iff_subset_not_subset.1 hZ).2
      intro x hx
      rcases x with _|_|_|_|_|k
      · exact absurd hx ha
      · exact absurd hx hu
      · exact absurd hx hv
      · simp
      · exact absurd hx hf
      · simp [Y]
  have cP := cover_lemma ⟨_, hP⟩ _ hP'
    (ssubset_iff_subset_not_subset.2 ⟨Set.subset_union_left, fun h => by
      have := h (Set.mem_union_right _ rfl); simp at this⟩)
    (fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kP Z hZ)))
  have cQ := cover_lemma ⟨_, hQ⟩ _ hQ'
    (ssubset_iff_subset_not_subset.2 ⟨Set.subset_union_left, fun h => by
      have := h (Set.mem_union_right _ rfl); simp [Y] at this⟩)
    (fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kQ Z hZ)))
  have cR := cover_lemma ⟨_, hR⟩ _ hR'
    (ssubset_iff_subset_not_subset.2 ⟨Set.subset_union_left, fun h => by
      have := h (Set.mem_union_right _ rfl); simp [Y] at this⟩)
    (fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kR Z hZ)))
  refine ⟨⟨_, hP⟩, ⟨_, hQ⟩, ⟨_, hR⟩, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hP', cP.1, fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kP Z hZ))⟩,
    ⟨hQ', cQ.1, fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kQ Z hZ))⟩,
    ⟨hR', cR.1, fun Z hZ => Set.union_subset hZ.le (Set.singleton_subset_iff.2 (kR Z hZ))⟩,
    cP.2, cQ.2, cR.2⟩
  · exact not_le_of_mem _ _ a (by simp) (by simp [Y])
  · exact not_le_of_mem _ _ f (by simp) (by simp)
  · exact not_le_of_mem _ _ a (by simp) (by simp [Y])
  · exact not_le_of_mem _ _ d (by simp) (by simp)
  · exact not_le_of_mem _ _ f (by simp) (by simp [Y])
  · exact not_le_of_mem _ _ d (by simp) (by simp [Y])

