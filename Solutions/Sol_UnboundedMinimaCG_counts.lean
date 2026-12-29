import Mathlib
import Definitions.Def_UnboundedMinimaCG_ConvexGeometry
import Definitions.Def_UnboundedMinimaCG_ConvexDimension
import Definitions.Def_UnboundedMinimaCG_Family
import Definitions.Def_UnboundedMinimaCG_YIntervals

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

@[simp] lemma a_nmem_Yinit {m j : ℕ} : (a : Ground m) ∉ Yinit m j := by simp [Yinit]
@[simp] lemma u_nmem_Yinit {m j : ℕ} : (u : Ground m) ∉ Yinit m j := by simp [Yinit]
@[simp] lemma v_nmem_Yinit {m j : ℕ} : (v : Ground m) ∉ Yinit m j := by simp [Yinit]
@[simp] lemma d_nmem_Yinit {m j : ℕ} : (d : Ground m) ∉ Yinit m j := by simp [Yinit]
@[simp] lemma f_nmem_Yinit {m j : ℕ} : (f : Ground m) ∉ Yinit m j := by simp [Yinit]
@[simp] lemma y_mem_Yinit {m j : ℕ} (k : Fin m) : y k ∈ Yinit m j ↔ k.val < j := by simp [Yinit]

@[simp] lemma a_nmem_Yint {m : ℕ} {i j : Fin m} : (a : Ground m) ∉ Yint i j := by simp [Yint]
@[simp] lemma u_nmem_Yint {m : ℕ} {i j : Fin m} : (u : Ground m) ∉ Yint i j := by simp [Yint]
@[simp] lemma v_nmem_Yint {m : ℕ} {i j : Fin m} : (v : Ground m) ∉ Yint i j := by simp [Yint]
@[simp] lemma d_nmem_Yint {m : ℕ} {i j : Fin m} : (d : Ground m) ∉ Yint i j := by simp [Yint]
@[simp] lemma f_nmem_Yint {m : ℕ} {i j : Fin m} : (f : Ground m) ∉ Yint i j := by simp [Yint]
@[simp] lemma y_mem_Yint {m : ℕ} {i j : Fin m} (k : Fin m) : y k ∈ Yint i j ↔ i ≤ k ∧ k ≤ j := by
  simp [Yint]

@[simp] lemma a_nmem_Y {m : ℕ} : (a : Ground m) ∉ Y m := by simp [Y]
@[simp] lemma u_nmem_Y {m : ℕ} : (u : Ground m) ∉ Y m := by simp [Y]
@[simp] lemma v_nmem_Y {m : ℕ} : (v : Ground m) ∉ Y m := by simp [Y]
@[simp] lemma d_nmem_Y {m : ℕ} : (d : Ground m) ∉ Y m := by simp [Y]
@[simp] lemma f_nmem_Y {m : ℕ} : (f : Ground m) ∉ Y m := by simp [Y]
@[simp] lemma y_mem_Y {m : ℕ} (k : Fin m) : y k ∈ Y m := ⟨k, rfl⟩

lemma exists_init {m : ℕ} (S : Fin m → Prop) (h : ∀ k, ¬ S k → ∀ j, S j → j.val < k.val) :
    ∃ j ≤ m, ∀ k : Fin m, S k ↔ k.val < j := by
  classical
  by_cases hall : ∀ k, S k
  · exact ⟨m, le_rfl, fun k => ⟨fun _ => k.isLt, fun _ => hall k⟩⟩
  · push_neg at hall
    have hex : ∃ n, ∃ hn : n < m, ¬ S ⟨n, hn⟩ := by
      obtain ⟨k, hk⟩ := hall
      exact ⟨k.val, k.isLt, hk⟩
    obtain ⟨hn, hS⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hn.le, fun k => ⟨fun hk => h _ hS k hk, fun hk => ?_⟩⟩
    have := Nat.find_min hex hk
    push_neg at this
    exact this k.isLt

lemma exists_int {m : ℕ} (S : Fin m → Prop)
    (h : ∀ k, ¬ S k → (∀ j, S j → j.val < k.val) ∨ (∀ j, S j → k.val < j.val))
    (hne : ∃ k, S k) :
    ∃ i j : Fin m, i ≤ j ∧ ∀ k, S k ↔ i ≤ k ∧ k ≤ j := by
  classical
  set T := Finset.univ.filter (fun k => S k) with hTdef
  have hT : T.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, by simp [hTdef, hk]⟩
  have hmin : S (T.min' hT) := by
    have := T.min'_mem hT
    simpa [hTdef] using this
  have hmax : S (T.max' hT) := by
    have := T.max'_mem hT
    simpa [hTdef] using this
  refine ⟨T.min' hT, T.max' hT, T.min'_le _ (T.max'_mem hT), fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hkT : k ∈ T := by simp [hTdef, hk]
    exact ⟨T.min'_le k hkT, T.le_max' k hkT⟩
  · by_contra hS
    rcases h k hS with h1 | h1
    · have := h1 _ hmax
      have := Fin.le_def.1 hk.2
      omega
    · have := h1 _ hmin
      have := Fin.le_def.1 hk.1
      omega

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma cl1 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∉ X ∧ a ∉ X ∧ f ∉ X ↔
      X = ∅ ∨ (∃ i j : Fin m, i ≤ j ∧ X = Yint i j) ∨
        ∃ j ≤ m, X = {u} ∪ Yinit m j ∨ X = {v} ∪ Yinit m j ∨ X = {u, v} ∪ Yinit m j) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, -, -, hyc⟩ := (mem_L_iff_ex X).1 hL
    by_cases huv : u ∈ X ∨ v ∈ X
    · have hS : ∀ k, y k ∉ X → ∀ j : Fin m, y j ∈ X → j.val < k.val := by
        intro k hk
        rcases hyc k hk with ⟨-, H⟩ | ⟨-, -, -, H⟩ | ⟨-, hu, hv, -, -⟩
        · exact H
        · exact H
        · exact (huv.elim hu hv).elim
      obtain ⟨j, hj, hjS⟩ := exists_init (fun k => y k ∈ X) hS
      right; right
      refine ⟨j, hj, ?_⟩
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · right; right; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]
      · left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]
      · right; left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]
      · exact (huv.elim hu hv).elim
    · rw [not_or] at huv
      by_cases hne : ∃ k, y k ∈ X
      · have hS : ∀ k, y k ∉ X → (∀ j : Fin m, y j ∈ X → j.val < k.val) ∨
            (∀ j : Fin m, y j ∈ X → k.val < j.val) := by
          intro k hk
          rcases hyc k hk with ⟨-, H⟩ | ⟨-, -, -, H⟩ | ⟨-, -, -, -, H⟩
          · exact Or.inl H
          · exact Or.inl H
          · exact Or.inr H
        obtain ⟨i, j, hij, hijS⟩ := exists_int (fun k => y k ∈ X) hS hne
        right; left
        refine ⟨i, j, hij, ?_⟩
        ext x; rcases x with _|_|_|_|_|k <;> simp [ha, huv.1, huv.2, hd, hf, hijS]
      · simp only [not_exists] at hne
        left
        ext x; rcases x with _|_|_|_|_|k <;> simp [ha, huv.1, huv.2, hd, hf, hne]
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩)
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]; simp
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun _ => Or.inl (by simp), fun _ => Or.inr (Or.inr ⟨by simp, by simp, by simp⟩),
        fun _ => Or.inr (Or.inr ⟨by simp, by simp⟩), fun k hk => ?_⟩
      have hk' : ¬ (i ≤ k ∧ k ≤ j) := by simpa using hk
      by_cases hik : i ≤ k
      · have hjk : j < k := by
          by_contra h; exact hk' ⟨hik, not_lt.1 h⟩
        exact Or.inl ⟨by simp, fun j' hj' => by
          have hj'' : i ≤ j' ∧ j' ≤ j := by simpa using hj'
          have := Fin.le_def.1 hj''.2; have := Fin.lt_def.1 hjk; omega⟩
      · have hki : k < i := not_le.1 hik
        exact Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp, fun j' hj' => by
          have hj'' : i ≤ j' ∧ j' ≤ j := by simpa using hj'
          have := Fin.le_def.1 hj''.1; have := Fin.lt_def.1 hki; omega⟩)
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun _ => Or.inl (by simp), fun h => absurd (by simp) h,
        fun _ => Or.inr (Or.inr ⟨by simp, by simp⟩), fun k hk => ?_⟩
      exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun _ => Or.inl (by simp), fun _ => Or.inr (Or.inl ⟨by simp, by simp⟩),
        fun h => absurd (by simp) h, fun k hk => ?_⟩
      exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun _ => Or.inl (by simp), fun h => absurd (by simp) h,
        fun h => absurd (by simp) h, fun k hk => ?_⟩
      exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩

lemma cl2 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∉ X ∧ a ∈ X ∧ f ∉ X ↔ X = {a} ∨ X = {a, u} ∨ X = {a, u, v}) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨hdc, huc, -, -⟩ := (mem_L_iff_ex X).1 hL
    have hy : ∀ k, y k ∉ X := by
      rcases hdc hd with h | ⟨-, h⟩
      · exact absurd ha h
      · exact h
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · right; right; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
      · right; left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
    · have hv : v ∉ X := by
        rcases huc hu with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd ha h
        · exact absurd ha h
      left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
  · rintro (rfl | rfl | rfl) <;> refine ⟨?_, by simp, by simp, by simp⟩ <;>
      rw [mem_L_iff_ex] <;> simp

lemma cl3 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∉ X ∧ a ∉ X ∧ f ∈ X ↔
      X = {f} ∨ (∃ j ≤ m, X = {f, v} ∪ Yinit m j) ∨ X = {f, u, v} ∪ Y m) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, -, hvc, hyc⟩ := (mem_L_iff_ex X).1 hL
    have hS : ∀ k, y k ∉ X → u ∉ X ∧ ∀ j : Fin m, y j ∈ X → j.val < k.val := by
      intro k hk
      rcases hyc k hk with ⟨h, -⟩ | ⟨-, hu, -, H⟩ | ⟨-, -, -, h, -⟩
      · exact absurd hf h
      · exact ⟨hu, H⟩
      · exact absurd hf h
    by_cases hu : u ∈ X
    · have hy : ∀ k, y k ∈ X := fun k => by_contra (fun hk => (hS k hk).1 hu)
      have hv : v ∈ X := by
        by_contra hv
        rcases hvc hv with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
        · exact h hf
        · exact h hu
        · exact h hf
      right; right; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
    · obtain ⟨j, hj, hjS⟩ := exists_init (fun k => y k ∈ X) (fun k hk => (hS k hk).2)
      by_cases hv : v ∈ X
      · right; left
        exact ⟨j, hj, by ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]⟩
      · have hy : ∀ k, y k ∉ X := by
          rcases hvc hv with ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h⟩
          · exact absurd hf h
          · exact h
          · exact absurd hf h
        left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
  · rintro (rfl | ⟨j, hj, rfl⟩ | rfl)
    · refine ⟨?_, by simp, by simp, by simp⟩; rw [mem_L_iff_ex]; simp
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun _ => Or.inl (by simp), fun _ => Or.inr (Or.inl ⟨by simp, by simp⟩),
        fun h => absurd (by simp) h, fun k hk => ?_⟩
      exact Or.inr (Or.inl ⟨by simp, by simp, by simp, fun j' hj' => by simp at hk hj'; omega⟩)
    · refine ⟨?_, by simp, by simp, by simp⟩; rw [mem_L_iff_ex]; simp

lemma cl4 {m : ℕ} (X : Set (Ground m)) : ¬ (X ∈ L m ∧ d ∉ X ∧ a ∈ X ∧ f ∈ X) := by
  rintro ⟨hL, hd, ha, hf⟩
  rcases ((mem_L_iff_ex X).1 hL).1 hd with h | ⟨h, -⟩
  · exact h ha
  · exact h hf

lemma cl5 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∈ X ∧ a ∉ X ∧ f ∉ X ↔
      X = {d} ∨ (∃ i j : Fin m, i ≤ j ∧ X = {d} ∪ Yint i j) ∨
        ∃ j ≤ m, X = {d, u} ∪ Yinit m j ∨ X = {d, u, v} ∪ Yinit m j) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, huc, -, hyc⟩ := (mem_L_iff_ex X).1 hL
    by_cases hu : u ∈ X
    · have hS : ∀ k, y k ∉ X → ∀ j : Fin m, y j ∈ X → j.val < k.val := by
        intro k hk
        rcases hyc k hk with ⟨-, H⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩
        · exact H
        · exact absurd hd h
        · exact absurd hu h
      obtain ⟨j, hj, hjS⟩ := exists_init (fun k => y k ∈ X) hS
      right; right; refine ⟨j, hj, ?_⟩
      by_cases hv : v ∈ X
      · right; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]
      · left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]
    · have hv : v ∉ X := by
        rcases huc hu with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
        · exact absurd hd h
        · exact absurd hd h
        · exact h
      by_cases hne : ∃ k, y k ∈ X
      · have hS : ∀ k, y k ∉ X → (∀ j : Fin m, y j ∈ X → j.val < k.val) ∨
            (∀ j : Fin m, y j ∈ X → k.val < j.val) := by
          intro k hk
          rcases hyc k hk with ⟨-, H⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, -, H⟩
          · exact Or.inl H
          · exact absurd hd h
          · exact Or.inr H
        obtain ⟨i, j, hij, hijS⟩ := exists_int (fun k => y k ∈ X) hS hne
        right; left; refine ⟨i, j, hij, ?_⟩
        ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hijS]
      · simp only [not_exists] at hne
        left; ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hne]
  · rintro (rfl | ⟨i, j, hij, rfl⟩ | ⟨j, hj, rfl | rfl⟩)
    · refine ⟨?_, by simp, by simp, by simp⟩; rw [mem_L_iff_ex]; simp
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun h => absurd (by simp) h, fun _ => Or.inr (Or.inr ⟨by simp, by simp, by simp⟩),
        fun _ => Or.inr (Or.inr ⟨by simp, by simp⟩), fun k hk => ?_⟩
      have hk' : ¬ (i ≤ k ∧ k ≤ j) := by simpa using hk
      by_cases hik : i ≤ k
      · have hjk : j < k := by
          by_contra h; exact hk' ⟨hik, not_lt.1 h⟩
        exact Or.inl ⟨by simp, fun j' hj' => by
          have hj'' : i ≤ j' ∧ j' ≤ j := by simpa using hj'
          have := Fin.le_def.1 hj''.2; have := Fin.lt_def.1 hjk; omega⟩
      · have hki : k < i := not_le.1 hik
        exact Or.inr (Or.inr ⟨by simp, by simp, by simp, by simp, fun j' hj' => by
          have hj'' : i ≤ j' ∧ j' ≤ j := by simpa using hj'
          have := Fin.le_def.1 hj''.1; have := Fin.lt_def.1 hki; omega⟩)
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun h => absurd (by simp) h, fun h => absurd (by simp) h,
        fun _ => Or.inr (Or.inr ⟨by simp, by simp⟩), fun k hk => ?_⟩
      exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩
    · refine ⟨?_, by simp, by simp, by simp⟩
      rw [mem_L_iff_ex]
      refine ⟨fun h => absurd (by simp) h, fun h => absurd (by simp) h,
        fun h => absurd (by simp) h, fun k hk => ?_⟩
      exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩

lemma cl6 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∈ X ∧ a ∈ X ∧ f ∉ X ↔ ∃ j ≤ m, X = {a, d, u, v} ∪ Yinit m j) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, huc, hvc, hyc⟩ := (mem_L_iff_ex X).1 hL
    have hu : u ∈ X := by
      by_contra hu
      rcases huc hu with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h hd
      · exact h ha
      · exact h ha
    have hv : v ∈ X := by
      by_contra hv
      rcases hvc hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h hd
      · exact h ha
      · exact h ha
    have hS : ∀ k, y k ∉ X → ∀ j : Fin m, y j ∈ X → j.val < k.val := by
      intro k hk
      rcases hyc k hk with ⟨-, H⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact H
      · exact absurd ha h
      · exact absurd ha h
    obtain ⟨j, hj, hjS⟩ := exists_init (fun k => y k ∈ X) hS
    exact ⟨j, hj, by ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hjS]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, by simp, by simp, by simp⟩
    rw [mem_L_iff_ex]
    refine ⟨fun h => absurd (by simp) h, fun h => absurd (by simp) h,
      fun h => absurd (by simp) h, fun k hk => ?_⟩
    exact Or.inl ⟨by simp, fun j' hj' => by simp at hk hj'; omega⟩

lemma cl7 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∈ X ∧ a ∉ X ∧ f ∈ X ↔ X = Set.univ \ {a}) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, huc, hvc, hyc⟩ := (mem_L_iff_ex X).1 hL
    have hu : u ∈ X := by
      by_contra hu
      rcases huc hu with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
      · exact h hd
      · exact h hd
      · exact h hf
    have hv : v ∈ X := by
      by_contra hv
      rcases hvc hv with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h⟩
      · exact h hd
      · exact h hd
      · exact h hf
    have hy : ∀ k, y k ∈ X := by
      intro k; by_contra hk
      rcases hyc k hk with ⟨h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, h, -⟩
      · exact h hf
      · exact h hd
      · exact h hf
    ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
  · rintro rfl
    refine ⟨?_, by simp, by simp, by simp⟩
    rw [mem_L_iff_ex]; simp

lemma cl8 {m : ℕ} (X : Set (Ground m)) :
    (X ∈ L m ∧ d ∈ X ∧ a ∈ X ∧ f ∈ X ↔ X = Set.univ) := by
  constructor
  · rintro ⟨hL, hd, ha, hf⟩
    obtain ⟨-, huc, hvc, hyc⟩ := (mem_L_iff_ex X).1 hL
    have hu : u ∈ X := by
      by_contra hu
      rcases huc hu with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h hd
      · exact h ha
      · exact h ha
    have hv : v ∈ X := by
      by_contra hv
      rcases hvc hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h hd
      · exact h ha
      · exact h ha
    have hy : ∀ k, y k ∈ X := by
      intro k; by_contra hk
      rcases hyc k hk with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h hf
      · exact h ha
      · exact h ha
    ext x; rcases x with _|_|_|_|_|k <;> simp [ha, hu, hv, hd, hf, hy]
  · rintro rfl
    refine ⟨?_, by simp, by simp, by simp⟩
    rw [mem_L_iff_ex]; simp

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma card_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2)).card = m * (m + 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ j : Fin m, (∑ i : Fin m, if i ≤ j then 1 else 0) = j.val + 1 := by
    intro j
    rw [← Finset.card_filter, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => j + 1) m]
  have h2 := Finset.sum_range_succ' (fun i => i) m
  simp only [add_zero] at h2
  rw [← h2, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

lemma ncard_pairs (m : ℕ) : {p : Fin m × Fin m | p.1 ≤ p.2}.ncard = m * (m + 1) / 2 := by
  have : {p : Fin m × Fin m | p.1 ≤ p.2} =
      ↑(Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≤ p.2)) := by
    ext p; simp
  rw [this, Set.ncard_coe_finset, card_pairs]

lemma ncard_YIT {m : ℕ} (T : Set (Ground m)) (hT : ∀ k, y k ∉ T) :
    {X | ∃ i j : Fin m, i ≤ j ∧ X = T ∪ Yint i j}.ncard = m * (m + 1) / 2 := by
  have e : {X | ∃ i j : Fin m, i ≤ j ∧ X = T ∪ Yint i j} =
      (fun p : Fin m × Fin m => T ∪ Yint p.1 p.2) '' {p | p.1 ≤ p.2} := by
    ext X; constructor
    · rintro ⟨i, j, h, rfl⟩; exact ⟨(i, j), h, rfl⟩
    · rintro ⟨p, h, rfl⟩; exact ⟨p.1, p.2, h, rfl⟩
  rw [e, Set.InjOn.ncard_image, ncard_pairs]
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
  simp only [Set.mem_ofPred_eq] at hij hij'
  have key : ∀ k : Fin m, (i ≤ k ∧ k ≤ j) ↔ (i' ≤ k ∧ k ≤ j') := by
    intro k
    have := congrArg (y k ∈ ·) h
    simpa [hT] using this
  have h1 := (key i).1 ⟨le_rfl, hij⟩
  have h2 := (key i').2 ⟨le_rfl, hij'⟩
  have h3 := (key j).1 ⟨hij, le_rfl⟩
  have h4 := (key j').2 ⟨hij', le_rfl⟩
  simp only [Prod.mk.injEq]
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h3.2 h4.2⟩

def fam {m : ℕ} (T : Set (Ground m)) : Set (Set (Ground m)) := {X | ∃ j ≤ m, X = T ∪ Yinit m j}

lemma ncard_fam {m : ℕ} (T : Set (Ground m)) (hT : ∀ k, y k ∉ T) : (fam T).ncard = m + 1 := by
  have e : fam T = (fun j => T ∪ Yinit m j) '' Set.Iic m := by
    ext X; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [e, Set.InjOn.ncard_image]
  · have : Set.Iic m = ↑(Finset.range (m + 1)) := by ext; simp [Nat.lt_succ_iff]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  · intro j hj j' hj' h
    simp only [Set.mem_Iic] at hj hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := congrArg (y ⟨j, by omega⟩ ∈ ·) h
      simp [hT, hlt] at this
    · have := congrArg (y ⟨j', by omega⟩ ∈ ·) h
      simp [hT, hlt] at this

lemma ncard_union_disj {m : ℕ} {A B : Set (Set (Ground m))} (P : Set (Ground m) → Prop)
    (hA : ∀ X ∈ A, P X) (hB : ∀ X ∈ B, ¬ P X) : (A ∪ B).ncard = A.ncard + B.ncard :=
  Set.ncard_union_eq (Set.disjoint_left.2 fun X hXA hXB => hB X hXB (hA X hXA))

lemma ncard_A3 {m : ℕ} : ({{a}, {a, u}, {a, u, v}} : Set (Set (Ground m))).ncard = 3 := by
  rw [Set.ncard_eq_three]
  refine ⟨{a}, {a, u}, {a, u, v}, ?_, ?_, ?_, rfl⟩
  · intro h; have := congrArg (u ∈ ·) h; simp at this
  · intro h; have := congrArg (u ∈ ·) h; simp at this
  · intro h; have := congrArg (v ∈ ·) h; simp at this

lemma DN_eq (m : ℕ) : {X : Set (Ground m) | X ∈ L m ∧ d ∉ X} =
    {{a}, {a, u}, {a, u, v}} ∪ ({{f}} ∪ (fam {f, v} ∪ ({{f, u, v} ∪ Y m} ∪ (fam {u} ∪
      (fam {u, v} ∪ (fam {v} ∪ ({∅} ∪ {X | ∃ i j : Fin m, i ≤ j ∧ X = ∅ ∪ Yint i j}))))))) := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, fam,
    Set.empty_union]
  constructor
  · rintro ⟨hL, hd⟩
    by_cases ha : a ∈ X
    · by_cases hf : f ∈ X
      · exact absurd ⟨hL, hd, ha, hf⟩ (cl4 X)
      · exact Or.inl ((cl2 X).1 ⟨hL, hd, ha, hf⟩)
    · by_cases hf : f ∈ X
      · rcases (cl3 X).1 ⟨hL, hd, ha, hf⟩ with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · rcases (cl1 X).1 ⟨hL, hd, ha, hf⟩ with h | h | ⟨j, hj, h | h | h⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩)))))
  · intro h
    rcases h with h | h | h | h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h
    · have := (cl2 X).2 h; exact ⟨this.1, this.2.1⟩
    · have := (cl3 X).2 (Or.inl h); exact ⟨this.1, this.2.1⟩
    · have := (cl3 X).2 (Or.inr (Or.inl h)); exact ⟨this.1, this.2.1⟩
    · have := (cl3 X).2 (Or.inr (Or.inr h)); exact ⟨this.1, this.2.1⟩
    · have := (cl1 X).2 (Or.inr (Or.inr ⟨j, hj, Or.inl h⟩)); exact ⟨this.1, this.2.1⟩
    · have := (cl1 X).2 (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inr h)⟩)); exact ⟨this.1, this.2.1⟩
    · have := (cl1 X).2 (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inl h)⟩)); exact ⟨this.1, this.2.1⟩
    · have := (cl1 X).2 (Or.inl h); exact ⟨this.1, this.2.1⟩
    · have := (cl1 X).2 (Or.inr (Or.inl h)); exact ⟨this.1, this.2.1⟩

lemma DI_eq (m : ℕ) : {X : Set (Ground m) | X ∈ L m ∧ d ∈ X} =
    {Set.univ} ∪ (fam {a, d, u, v} ∪ ({Set.univ \ {a}} ∪ (fam {d, u, v} ∪ (fam {d, u} ∪
      ({{d}} ∪ {X | ∃ i j : Fin m, i ≤ j ∧ X = {d} ∪ Yint i j}))))) := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, fam]
  constructor
  · rintro ⟨hL, hd⟩
    by_cases ha : a ∈ X
    · by_cases hf : f ∈ X
      · exact Or.inl ((cl8 X).1 ⟨hL, hd, ha, hf⟩)
      · exact Or.inr (Or.inl ((cl6 X).1 ⟨hL, hd, ha, hf⟩))
    · by_cases hf : f ∈ X
      · exact Or.inr (Or.inr (Or.inl ((cl7 X).1 ⟨hL, hd, ha, hf⟩)))
      · rcases (cl5 X).1 ⟨hL, hd, ha, hf⟩ with h | h | ⟨j, hj, h | h⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩)))
  · intro h
    rcases h with h | h | h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩ | h | h
    · have := (cl8 X).2 h; exact ⟨this.1, this.2.1⟩
    · have := (cl6 X).2 h; exact ⟨this.1, this.2.1⟩
    · have := (cl7 X).2 h; exact ⟨this.1, this.2.1⟩
    · have := (cl5 X).2 (Or.inr (Or.inr ⟨j, hj, Or.inr h⟩)); exact ⟨this.1, this.2.1⟩
    · have := (cl5 X).2 (Or.inr (Or.inr ⟨j, hj, Or.inl h⟩)); exact ⟨this.1, this.2.1⟩
    · have := (cl5 X).2 (Or.inl h); exact ⟨this.1, this.2.1⟩
    · have := (cl5 X).2 (Or.inr (Or.inl h)); exact ⟨this.1, this.2.1⟩

lemma ncard_DN (m : ℕ) : {X : Set (Ground m) | X ∈ L m ∧ d ∉ X}.ncard = m * (m + 1) / 2 + 4 * m + 10 := by
  rw [DN_eq, ncard_union_disj (fun X => a ∈ X) ?_ ?_,
    ncard_union_disj (fun X => f ∈ X ∧ v ∉ X) ?_ ?_,
    ncard_union_disj (fun X => f ∈ X ∧ u ∉ X) ?_ ?_,
    ncard_union_disj (fun X => f ∈ X) ?_ ?_,
    ncard_union_disj (fun X => u ∈ X ∧ v ∉ X) ?_ ?_,
    ncard_union_disj (fun X => u ∈ X) ?_ ?_,
    ncard_union_disj (fun X => v ∈ X) ?_ ?_,
    ncard_union_disj (fun X => ∀ k, y k ∉ X) ?_ ?_,
    ncard_A3, Set.ncard_singleton, ncard_fam ({f, v} : Set (Ground m)) (by simp),
    Set.ncard_singleton, ncard_fam ({u} : Set (Ground m)) (by simp),
    ncard_fam ({u, v} : Set (Ground m)) (by simp), ncard_fam ({v} : Set (Ground m)) (by simp),
    Set.ncard_singleton, ncard_YIT (∅ : Set (Ground m)) (by simp)]
  · omega
  all_goals
    intro X hX
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, fam,
      Set.mem_ofPred_eq] at hX
    repeat' (obtain hX | hX := (hX : _ ∨ _))
    all_goals first
    | (subst hX; simp)
    | (obtain ⟨j, hj, rfl⟩ := hX; simp)
    | (obtain ⟨i, j, hij, rfl⟩ := hX; simp; exact ⟨i, le_rfl, hij⟩)
    | (obtain ⟨i, j, hij, rfl⟩ := hX; simp)

lemma ncard_DI (m : ℕ) : {X : Set (Ground m) | X ∈ L m ∧ d ∈ X}.ncard = m * (m + 1) / 2 + 3 * m + 6 := by
  rw [DI_eq, ncard_union_disj (fun X => a ∈ X ∧ f ∈ X) ?_ ?_,
    ncard_union_disj (fun X => a ∈ X) ?_ ?_,
    ncard_union_disj (fun X => f ∈ X) ?_ ?_,
    ncard_union_disj (fun X => v ∈ X) ?_ ?_,
    ncard_union_disj (fun X => u ∈ X) ?_ ?_,
    ncard_union_disj (fun X => ∀ k, y k ∉ X) ?_ ?_,
    Set.ncard_singleton, ncard_fam ({a, d, u, v} : Set (Ground m)) (by simp),
    Set.ncard_singleton, ncard_fam ({d, u, v} : Set (Ground m)) (by simp),
    ncard_fam ({d, u} : Set (Ground m)) (by simp),
    Set.ncard_singleton, ncard_YIT ({d} : Set (Ground m)) (by simp)]
  · omega
  all_goals
    intro X hX
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, fam,
      Set.mem_ofPred_eq] at hX
    repeat' (obtain hX | hX := (hX : _ ∨ _))
    all_goals first
    | (subst hX; simp)
    | (obtain ⟨j, hj, rfl⟩ := hX; simp)
    | (obtain ⟨i, j, hij, rfl⟩ := hX; simp; exact ⟨i, le_rfl, hij⟩)
    | (obtain ⟨i, j, hij, rfl⟩ := hX; simp)

end Fa1


open UnboundedMinimaCG UnboundedMinimaCG.Ground

open Fa1 in
theorem solution (m : ℕ) (hm : 1 ≤ m) :
    {I : Set (Ground m) | ∃ i j : Fin m, i ≤ j ∧ I = Yint i j}.ncard = m * (m + 1) / 2 ∧
    ({X | X ∈ L m ∧ d ∉ X}.ncard = (1 + m * (m + 1) / 2 + 3 * (m + 1)) + 3 + (m + 3) ∧
      {X | X ∈ L m ∧ d ∉ X}.ncard = (m + 4) * (m + 5) / 2) ∧
    ({X | X ∈ L m ∧ d ∈ X}.ncard = (1 + m * (m + 1) / 2 + 2 * (m + 1)) + (m + 1) + 1 + 1 ∧
      {X | X ∈ L m ∧ d ∈ X}.ncard = (m + 3) * (m + 4) / 2) := by
  have hev : (m * (m + 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_succ_self m)
  have h45 : (m + 4) * (m + 5) = m * (m + 1) + 8 * m + 20 := by ring
  have h34 : (m + 3) * (m + 4) = m * (m + 1) + 6 * m + 12 := by ring
  have hY : {I : Set (Ground m) | ∃ i j : Fin m, i ≤ j ∧ I = Yint i j}.ncard = m * (m + 1) / 2 := by
    have := ncard_YIT (∅ : Set (Ground m)) (by simp)
    simpa only [Set.empty_union] using this
  refine ⟨hY, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [ncard_DN]; generalize m * (m + 1) = M at hev ⊢; omega
  · rw [ncard_DN, h45]; generalize m * (m + 1) = M at hev ⊢; omega
  · rw [ncard_DI]; generalize m * (m + 1) = M at hev ⊢; omega
  · rw [ncard_DI, h34]; generalize m * (m + 1) = M at hev ⊢; omega

