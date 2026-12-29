import Mathlib
import Definitions.Def_PretorsionImageClosed_ConvexGeometry_Basic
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


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma rk_injective {m : ℕ} (i : Fin 3) : Function.Injective (rk (m := m) i) := by
  fin_cases i
  · exact rank₁_injective
  · exact rank₂_injective
  · exact rank₃_injective

lemma empty_mem_L {m : ℕ} : (∅ : Set (Ground m)) ∈ L m := by
  rw [mem_L_iff_ex]; simp

lemma closure_empty' {m : ℕ} : closure m ∅ = ∅ := by
  have hc : (closure m).IsClosed (∅ : Set (Ground m)) := empty_mem_L
  exact hc.closure_eq

lemma singleton_y_eq {m : ℕ} (k : Fin m) : ({y k} : Set (Ground m)) = Yint k k := by
  ext z
  rcases z with _|_|_|_|_|j
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [Set.mem_singleton_iff, y_mem_Yint, Ground.y.injEq]
    exact ⟨fun h => by subst h; exact ⟨le_rfl, le_rfl⟩, fun h => le_antisymm h.2 h.1⟩

lemma singleton_mem_L {m : ℕ} (x : Ground m) : ({x} : Set (Ground m)) ∈ L m := by
  rcases x with _|_|_|_|_|k
  · rw [mem_L_iff_ex]; simp
  · rw [mem_L_iff_ex]; simp
  · rw [mem_L_iff_ex]; simp
  · rw [mem_L_iff_ex]; simp
  · rw [mem_L_iff_ex]; simp
  · rw [singleton_y_eq]
    exact ((cl1 _).2 (Or.inr (Or.inl ⟨k, k, le_rfl, rfl⟩))).1

theorem convex_geometry (m : ℕ) :
    PretorsionImageClosed.SetClosure.IsConvexGeometry (closure m) := by
  refine ⟨empty_mem_L, ?_⟩
  intro C x y hC hx hy hxy hxc hyc
  obtain ⟨i, hi⟩ := (mem_L_iff C).1 hC x hx
  obtain ⟨z, hz, hxz⟩ := (mem_closure_iff _ _).1 hxc i
  have hxy' : rk i x ≤ rk i y := by
    rcases hz with rfl | hz
    · exact hxz
    · exact absurd (hi z hz) (not_lt.2 hxz)
  obtain ⟨w, hw, hyw⟩ := (mem_closure_iff _ _).1 hyc i
  rcases hw with rfl | hw
  · exact hxy (rk_injective i (le_antisymm hxy' hyw))
  · exact absurd (lt_of_le_of_lt (hxy'.trans hyw) (hi w hw)) (lt_irrefl _)

theorem atomistic (m : ℕ) : IsAtomistic (closure m).Closeds := by
  refine ⟨fun b => ⟨{A | ∃ x ∈ b.1, A.1 = {x}}, ⟨?_, ?_⟩, ?_⟩⟩
  · rintro A ⟨x, hx, hA⟩
    show A.1 ⊆ b.1
    rw [hA]; exact Set.singleton_subset_iff.2 hx
  · intro c hc
    show b.1 ⊆ c.1
    intro x hx
    have h1 : (⟨{x}, singleton_mem_L x⟩ : (closure m).Closeds) ∈
        {A : (closure m).Closeds | ∃ x ∈ b.1, A.1 = {x}} := ⟨x, hx, rfl⟩
    have h2 : ({x} : Set (Ground m)) ⊆ c.1 := hc h1
    exact h2 (Set.mem_singleton x)
  · rintro A ⟨x, hx, hA⟩
    refine ⟨?_, ?_⟩
    · intro h
      have h1 := congrArg Subtype.val h
      have h2 : (⊥ : (closure m).Closeds).1 = ∅ := closure_empty'
      rw [hA, h2] at h1
      exact Set.singleton_ne_empty x h1
    · intro B hB
      have hB' : B.1 ⊂ A.1 := hB
      rw [hA, Set.ssubset_singleton_iff] at hB'
      apply Subtype.ext
      rw [hB']
      exact closure_empty'.symm

/-- strictly larger closed sets contain the indicated point -/
lemma kP {m : ℕ} : ∀ Z ∈ L m, ({a, u, v} : Set (Ground m)) ⊂ Z → d ∈ Z := by
  intro Z hZL hZ
  by_contra hd
  have hc := ((mem_L_iff_ex Z).1 hZL).1 hd
  have ha : a ∈ Z := hZ.subset (by simp)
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

lemma kQ {m : ℕ} : ∀ Z ∈ L m, ({f, v} ∪ Y m : Set (Ground m)) ⊂ Z → u ∈ Z := by
  intro Z hZL hZ
  by_contra hu
  have hc := ((mem_L_iff_ex Z).1 hZL).2.1 hu
  have hf : f ∈ Z := hZ.subset (by simp)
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
    · simp
  · exact hc hf

lemma kR {m : ℕ} : ∀ Z ∈ L m, ({d} ∪ Y m : Set (Ground m)) ⊂ Z → u ∈ Z := by
  intro Z hZL hZ
  by_contra hu
  have hc := ((mem_L_iff_ex Z).1 hZL).2.1 hu
  have hd : d ∈ Z := hZ.subset (by simp)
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
    · simp

lemma initial_of_cover {m n : ℕ} (o : Fin n → LinearOrder (Ground m))
    (hrep : Represents o (closure m))
    (W : Set (Ground m)) (hW : W ∈ L m) (w : Ground m) (hw : w ∉ W)
    (hcov : ∀ Z ∈ L m, W ⊂ Z → w ∈ Z) : ∃ i, IsInitialSegment (o i) W := by
  obtain ⟨I, hI, hWI⟩ := (hrep W).1 hW
  by_contra hno
  apply hw
  rw [hWI, Set.mem_iInter]
  intro i
  have hsub : W ⊆ I i := by rw [hWI]; exact Set.iInter_subset _ i
  have hne : W ≠ I i := fun h => hno ⟨i, by rw [h]; exact hI i⟩
  have hcl : I i ∈ L m := by
    refine (hrep (I i)).2 ⟨fun j => if j = i then I i else Set.univ, fun j => ?_, ?_⟩
    · show IsInitialSegment (o j) (if j = i then I i else Set.univ)
      split_ifs with h
      · subst h; exact hI j
      · intro x _ z _; exact Set.mem_univ z
    · ext x
      simp only [Set.mem_iInter]
      constructor
      · intro hx j
        split_ifs with h
        · exact hx
        · exact Set.mem_univ x
      · intro hx
        simpa using hx i
  exact hcov _ hcl (Set.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

lemma initial_comparable {E : Type*} (o : LinearOrder E) (I J : Set E)
    (hI : IsInitialSegment o I) (hJ : IsInitialSegment o J) : I ⊆ J ∨ J ⊆ I := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x, hxI, hxJ⟩, ⟨z, hzJ, hzI⟩⟩ := h
  rcases o.le_total x z with h | h
  · exact hxJ (hJ z hzJ x h)
  · exact hzI (hI x hxI z h)

lemma P_mem {m : ℕ} : ({a, u, v} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp
lemma Q_mem {m : ℕ} : ({f, v} ∪ Y m : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp
lemma R_mem {m : ℕ} : ({d} ∪ Y m : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp

theorem cdim3 (m : ℕ) : HasConvexDimension (closure m) 3 := by
  refine ⟨⟨order m, fun X => Iff.rfl⟩, ?_⟩
  rintro n ⟨o, hrep⟩
  obtain ⟨iP, hP⟩ := initial_of_cover o hrep {a, u, v} P_mem d (by simp) kP
  obtain ⟨iQ, hQ⟩ := initial_of_cover o hrep ({f, v} ∪ Y m) Q_mem u (by simp) kQ
  obtain ⟨iR, hR⟩ := initial_of_cover o hrep ({d} ∪ Y m) R_mem u (by simp) kR
  by_contra hn
  have h3 : iP = iQ ∨ iP = iR ∨ iQ = iR := by
    have := iP.isLt; have := iQ.isLt; have := iR.isLt
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; omega
  rcases h3 with h | h | h
  · rw [← h] at hQ
    rcases initial_comparable _ _ _ hP hQ with h' | h'
    · have := h' (show a ∈ ({a, u, v} : Set (Ground m)) by simp); simp at this
    · have := h' (show f ∈ ({f, v} ∪ Y m : Set (Ground m)) by simp); simp at this
  · rw [← h] at hR
    rcases initial_comparable _ _ _ hP hR with h' | h'
    · have := h' (show a ∈ ({a, u, v} : Set (Ground m)) by simp); simp at this
    · have := h' (show d ∈ ({d} ∪ Y m : Set (Ground m)) by simp); simp at this
  · rw [← h] at hR
    rcases initial_comparable _ _ _ hQ hR with h' | h'
    · have := h' (show f ∈ ({f, v} ∪ Y m : Set (Ground m)) by simp); simp at this
    · have := h' (show d ∈ ({d} ∪ Y m : Set (Ground m)) by simp); simp at this

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma mem_M_iff {m : ℕ} (X : Set (Ground m)) :
    X ∈ M m ↔ (X = ∅ ∨ X = {a} ∨ X = {f}) ∨ (X ∈ L m ∧ d ∈ X) := Iff.rfl

lemma small_sub {m : ℕ} (Z T : Set (Ground m)) (hZ : Z = ∅ ∨ Z = {a} ∨ Z = {f}) (hT : T ⊆ Z) :
    T = ∅ ∨ T = {a} ∨ T = {f} := by
  rcases hZ with rfl | rfl | rfl
  · exact Or.inl (Set.subset_empty_iff.1 hT)
  · rcases Set.subset_singleton_iff_eq.1 hT with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases Set.subset_singleton_iff_eq.1 hT with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The sublattice `M_r` of the lattice of closed sets. -/
def Sm (m : ℕ) : Sublattice (closure m).Closeds where
  carrier := {X | X.1 ∈ M m}
  supClosed' := by
    intro X hX Y hY
    show (closure m) (X.1 ∪ Y.1) ∈ M m
    rw [mem_M_iff]
    by_cases hd : d ∈ (closure m) (X.1 ∪ Y.1)
    · exact Or.inr ⟨(closure m).isClosed_closure _, hd⟩
    · left
      have hsmall : ∀ Z : (closure m).Closeds, Z.1 ∈ M m → Z.1 ⊆ X.1 ∪ Y.1 →
          Z.1 ⊆ {a, f} := by
        intro Z hZ hZs
        rw [mem_M_iff] at hZ
        rcases hZ with (h | h | h) | ⟨-, hdZ⟩
        · rw [h]; exact Set.empty_subset _
        · rw [h]; simp
        · rw [h]; simp
        · exact absurd ((closure m).le_closure _ (hZs hdZ)) hd
      have hU : X.1 ∪ Y.1 ⊆ {a, f} :=
        Set.union_subset (hsmall X hX Set.subset_union_left) (hsmall Y hY Set.subset_union_right)
      by_cases ha : a ∈ X.1 ∪ Y.1 <;> by_cases hf : f ∈ X.1 ∪ Y.1
      · exact (cl4 _ ⟨(closure m).isClosed_closure _, hd, (closure m).le_closure _ ha,
          (closure m).le_closure _ hf⟩).elim
      · have h1 : X.1 ∪ Y.1 ⊆ {a} := fun x hx => by
          rcases hU hx with rfl | rfl
          · exact Set.mem_singleton _
          · exact absurd hx hf
        have h2 : (closure m) (X.1 ∪ Y.1) ⊆ {a} :=
          ClosureOperator.closure_min h1 (singleton_mem_L a)
        rcases Set.subset_singleton_iff_eq.1 h2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have h1 : X.1 ∪ Y.1 ⊆ {f} := fun x hx => by
          rcases hU hx with rfl | rfl
          · exact absurd hx ha
          · exact Set.mem_singleton _
        have h2 : (closure m) (X.1 ∪ Y.1) ⊆ {f} :=
          ClosureOperator.closure_min h1 (singleton_mem_L f)
        rcases Set.subset_singleton_iff_eq.1 h2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · have h1 : X.1 ∪ Y.1 ⊆ ∅ := fun x hx => by
          rcases hU hx with rfl | rfl
          · exact absurd hx ha
          · exact absurd hx hf
        have h2 : (closure m) (X.1 ∪ Y.1) ⊆ ∅ := ClosureOperator.closure_min h1 empty_mem_L
        exact Or.inl (Set.subset_empty_iff.1 h2)
  infClosed' := by
    intro X hX Y hY
    show X.1 ∩ Y.1 ∈ M m
    rw [mem_M_iff]
    by_cases hd : d ∈ X.1 ∩ Y.1
    · exact Or.inr ⟨(X ⊓ Y).2, hd⟩
    · left
      have hX' := (mem_M_iff _).1 hX
      have hY' := (mem_M_iff _).1 hY
      rcases hX' with hX' | ⟨-, hdX⟩
      · exact small_sub _ _ hX' Set.inter_subset_left
      · rcases hY' with hY' | ⟨-, hdY⟩
        · exact small_sub _ _ hY' Set.inter_subset_right
        · exact absurd ⟨hdX, hdY⟩ hd

lemma mem_Sm {m : ℕ} (X : (closure m).Closeds) : X ∈ Sm m ↔ X.1 ∈ M m := Iff.rfl

lemma image_Sm (m : ℕ) : Subtype.val '' ((Sm m : Set (closure m).Closeds)) = M m := by
  ext X; constructor
  · rintro ⟨Z, hZ, rfl⟩; exact hZ
  · intro hX
    have hL : X ∈ L m := by
      rcases (mem_M_iff X).1 hX with (rfl | rfl | rfl) | ⟨h, -⟩
      · exact empty_mem_L
      · exact singleton_mem_L _
      · exact singleton_mem_L _
      · exact h
    exact ⟨⟨X, hL⟩, hX, rfl⟩

lemma mem_closure_pair {m : ℕ} (p q x : Ground m) : x ∈ closure m {p, q} ↔
    (rank₁ x ≤ rank₁ p ∨ rank₁ x ≤ rank₁ q) ∧ (rank₂ x ≤ rank₂ p ∨ rank₂ x ≤ rank₂ q) ∧
    (rank₃ x ≤ rank₃ p ∨ rank₃ x ≤ rank₃ q) := by
  rw [mem_closure_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨z, hz, h'⟩ := h 0
      rcases hz with rfl | rfl
      · exact Or.inl h'
      · exact Or.inr h'
    · obtain ⟨z, hz, h'⟩ := h 1
      rcases hz with rfl | rfl
      · exact Or.inl h'
      · exact Or.inr h'
    · obtain ⟨z, hz, h'⟩ := h 2
      rcases hz with rfl | rfl
      · exact Or.inl h'
      · exact Or.inr h'
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · rcases h0 with h | h
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr rfl, h⟩
    · rcases h1 with h | h
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr rfl, h⟩
    · rcases h2 with h | h
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr rfl, h⟩

/-- singleton closed sets -/
def sg {m : ℕ} (x : Ground m) : (closure m).Closeds := ⟨{x}, singleton_mem_L x⟩

lemma C_witness {m : ℕ} {X : Set (Ground m)} (hL : X ∈ L m) (hd : d ∉ X) (h0 : X ≠ ∅)
    (ha : X ≠ {a}) (hf : X ≠ {f}) : u ∈ X ∨ v ∈ X ∨ ∃ k, y k ∈ X := by
  by_contra h
  simp only [not_or, not_exists] at h
  obtain ⟨hu, hv, hy⟩ := h
  by_cases ha' : a ∈ X <;> by_cases hf' : f ∈ X
  · exact cl4 X ⟨hL, hd, ha', hf'⟩
  · apply ha; ext x; rcases x with _|_|_|_|_|k <;> simp [ha', hu, hv, hd, hf', hy]
  · apply hf; ext x; rcases x with _|_|_|_|_|k <;> simp [ha', hu, hv, hd, hf', hy]
  · apply h0; ext x; rcases x with _|_|_|_|_|k <;> simp [ha', hu, hv, hd, hf', hy]

lemma dyk_mem {m : ℕ} (k : Fin m) : ({d, y k} : Set (Ground m)) ∈ L m := by
  have : ({d, y k} : Set (Ground m)) = {d} ∪ Yint k k := by
    rw [← singleton_y_eq, Set.singleton_union]
  rw [this]
  exact ((cl5 _).2 (Or.inr (Or.inl ⟨k, k, le_rfl, rfl⟩))).1

lemma du_mem {m : ℕ} : ({d, u} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp
lemma duv_mem {m : ℕ} : ({d, u, v} : Set (Ground m)) ∈ L m := by rw [mem_L_iff_ex]; simp

lemma coatom_Sm (m : ℕ) (hm : 1 ≤ m) : IsCoatom (Sm m) := by
  refine ⟨?_, fun T hST => ?_⟩
  · intro h
    have h1 : sg u ∈ Sm m := by rw [h]; exact Sublattice.mem_top _
    have h2 : ({u} : Set (Ground m)) ∈ M m := h1
    rw [mem_M_iff] at h2
    rcases h2 with (h3 | h3 | h3) | ⟨-, h3⟩
    · have := congrArg (u ∈ ·) h3; simp at this
    · have := congrArg (u ∈ ·) h3; simp at this
    · have := congrArg (u ∈ ·) h3; simp at this
    · simp at h3
  · have memT : ∀ Z : (closure m).Closeds, Z.1 ∈ M m → Z ∈ T := fun Z hZ => hST.le hZ
    obtain ⟨X, hXT, hXS⟩ := SetLike.exists_of_lt hST
    have hXS' : X.1 ∉ M m := hXS
    rw [mem_M_iff] at hXS'
    have hd : d ∉ X.1 := fun h => hXS' (Or.inr ⟨X.2, h⟩)
    have hsm : ¬ (X.1 = ∅ ∨ X.1 = {a} ∨ X.1 = {f}) := fun h => hXS' (Or.inl h)
    simp only [not_or] at hsm
    have DU : (⟨{d, u}, du_mem⟩ : (closure m).Closeds) ∈ T := memT _ (Or.inr ⟨du_mem, by simp⟩)
    have DUV : (⟨{d, u, v}, duv_mem⟩ : (closure m).Closeds) ∈ T :=
      memT _ (Or.inr ⟨duv_mem, by simp⟩)
    have DY : ∀ k : Fin m, (⟨{d, y k}, dyk_mem k⟩ : (closure m).Closeds) ∈ T :=
      fun k => memT _ (Or.inr ⟨dyk_mem k, by simp⟩)
    have SA : sg a ∈ T := memT _ (Or.inl (Or.inr (Or.inl rfl)))
    have SF : sg f ∈ T := memT _ (Or.inl (Or.inr (Or.inr rfl)))
    have SD : sg d ∈ T := memT _ (Or.inr ⟨singleton_mem_L d, Set.mem_singleton d⟩)
    -- from y_k to v
    have stepB : ∀ k : Fin m, sg (y k) ∈ T → sg v ∈ T := by
      intro k hk
      have hk' := k.isLt
      have e : (sg (y k) ⊔ sg f) ⊓ ⟨{d, u, v}, duv_mem⟩ = sg v := by
        apply Subtype.ext
        show closure m ({y k} ∪ {f}) ∩ {d, u, v} = {v}
        rw [Set.singleton_union]
        have hv : v ∈ closure m {y k, f} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          exact ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega)⟩
        have hd' : d ∉ closure m {y k, f} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          rintro ⟨-, h, -⟩; omega
        have hu' : u ∉ closure m {y k, f} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          rintro ⟨-, h, -⟩; omega
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl⟩
          · exact absurd hz hd'
          · exact absurd hz hu'
          · rfl
        · rintro rfl; exact ⟨hv, Or.inr (Or.inr rfl)⟩
      rw [← e]
      exact Sublattice.inf_mem (Sublattice.sup_mem hk SF) DUV
    -- from v to u
    have stepC : sg v ∈ T → sg u ∈ T := by
      intro hv0
      have e : (sg (m := m) v ⊔ sg a) ⊓ ⟨{d, u}, du_mem⟩ = sg u := by
        apply Subtype.ext
        show closure m ({v} ∪ {a}) ∩ {d, u} = {u}
        rw [Set.singleton_union]
        have hu' : u ∈ closure m {v, a} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          exact ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
        have hd' : d ∉ closure m {v, a} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          rintro ⟨h, -, -⟩; omega
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact absurd hz hd'
          · rfl
        · rintro rfl; exact ⟨hu', Or.inr rfl⟩
      rw [← e]
      exact Sublattice.inf_mem (Sublattice.sup_mem hv0 SA) DU
    -- from u to y_j
    have stepD : sg u ∈ T → ∀ j : Fin m, sg (y j) ∈ T := by
      intro hu0 j
      have hj' := j.isLt
      have e : (sg u ⊔ sg f) ⊓ ⟨{d, y j}, dyk_mem j⟩ = sg (y j) := by
        apply Subtype.ext
        show closure m ({u} ∪ {f}) ∩ {d, y j} = {y j}
        rw [Set.singleton_union]
        have hy' : y j ∈ closure m {u, f} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          exact ⟨Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩
        have hd' : d ∉ closure m {u, f} := by
          rw [mem_closure_pair]; simp only [rank₁, rank₂, rank₃]
          rintro ⟨-, h, -⟩; omega
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, rfl | rfl⟩
          · exact absurd hz hd'
          · rfl
        · rintro rfl; exact ⟨hy', Or.inr rfl⟩
      rw [← e]
      exact Sublattice.inf_mem (Sublattice.sup_mem hu0 SF) (DY j)
    -- an atom of the complement lies in T
    have hU : sg u ∈ T := by
      rcases C_witness X.2 hd hsm.1 hsm.2.1 hsm.2.2 with hu | hv | ⟨k, hk⟩
      · have e : X ⊓ ⟨{d, u}, du_mem⟩ = sg u := by
          apply Subtype.ext
          show X.1 ∩ {d, u} = {u}
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hz, rfl | rfl⟩
            · exact absurd hz hd
            · rfl
          · rintro rfl; exact ⟨hu, Or.inr rfl⟩
        rw [← e]; exact Sublattice.inf_mem hXT DU
      · by_cases hu : u ∈ X.1
        · have e : X ⊓ ⟨{d, u}, du_mem⟩ = sg u := by
            apply Subtype.ext
            show X.1 ∩ {d, u} = {u}
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hz, rfl | rfl⟩
              · exact absurd hz hd
              · rfl
            · rintro rfl; exact ⟨hu, Or.inr rfl⟩
          rw [← e]; exact Sublattice.inf_mem hXT DU
        · have e : X ⊓ ⟨{d, u, v}, duv_mem⟩ = sg v := by
            apply Subtype.ext
            show X.1 ∩ {d, u, v} = {v}
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hz, rfl | rfl | rfl⟩
              · exact absurd hz hd
              · exact absurd hz hu
              · rfl
            · rintro rfl; exact ⟨hv, Or.inr (Or.inr rfl)⟩
          apply stepC
          rw [← e]; exact Sublattice.inf_mem hXT DUV
      · have e : X ⊓ ⟨{d, y k}, dyk_mem k⟩ = sg (y k) := by
          apply Subtype.ext
          show X.1 ∩ {d, y k} = {y k}
          ext z
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hz, rfl | rfl⟩
            · exact absurd hz hd
            · rfl
          · rintro rfl; exact ⟨hk, Or.inr rfl⟩
        apply stepC
        apply stepB k
        rw [← e]; exact Sublattice.inf_mem hXT (DY k)
    have hYall := stepD hU
    have hV : sg v ∈ T := stepB ⟨0, by omega⟩ (hYall _)
    have hall : ∀ x : Ground m, sg x ∈ T := by
      intro x
      rcases x with _|_|_|_|_|k
      · exact SA
      · exact hU
      · exact hV
      · exact SD
      · exact SF
      · exact hYall k
    have hfin : ∀ s : Finset (Ground m),
        (⟨closure m ↑s, (closure m).isClosed_closure _⟩ : (closure m).Closeds) ∈ T := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · apply memT
        show closure m ↑(∅ : Finset (Ground m)) ∈ M m
        rw [Finset.coe_empty, closure_empty']
        exact Or.inl (Or.inl rfl)
      · intro x s _ ih
        have e : (⟨closure m ↑(insert x s), (closure m).isClosed_closure _⟩ : (closure m).Closeds)
            = sg x ⊔ ⟨closure m ↑s, (closure m).isClosed_closure _⟩ := by
          apply Subtype.ext
          show closure m ↑(insert x s) = closure m ({x} ∪ closure m ↑s)
          rw [Finset.coe_insert, Set.insert_eq]
          exact ((closure m).closure_sup_closure_right _ _).symm
        rw [e]
        exact Sublattice.sup_mem (hall x) ih
    rw [eq_top_iff]
    intro Z _
    have hZ : Z = ⟨closure m ↑((Set.toFinite Z.1).toFinset), (closure m).isClosed_closure _⟩ := by
      apply Subtype.ext
      show Z.1 = closure m ↑((Set.toFinite Z.1).toFinset)
      rw [Set.Finite.coe_toFinset]
      exact Z.2.closure_eq.symm
    rw [hZ]; exact hfin _

end Fa1


set_option autoImplicit false

open UnboundedMinimaCG UnboundedMinimaCG.Ground

namespace Fa1

lemma mem_C_iff {m : ℕ} (X : Set (Ground m)) : X ∈ C m ↔ X ∈ L m ∧ X ∉ M m := Iff.rfl

lemma memC {m : ℕ} {X : Set (Ground m)} :
    X ∈ C m ↔ X ∈ L m ∧ d ∉ X ∧ X ≠ ∅ ∧ X ≠ {a} ∧ X ≠ {f} := by
  rw [mem_C_iff, mem_M_iff]
  tauto

lemma sing_mem_C {m : ℕ} (w : Ground m) (hw : w = u ∨ w = v ∨ ∃ k, w = y k) :
    ({w} : Set (Ground m)) ∈ C m := by
  rw [memC]
  refine ⟨singleton_mem_L w, ?_, Set.singleton_ne_empty w, ?_, ?_⟩
  · rcases hw with rfl | rfl | ⟨k, rfl⟩ <;> simp
  · intro h; have := congrArg (w ∈ ·) h
    rcases hw with rfl | rfl | ⟨k, rfl⟩ <;> simp at this
  · intro h; have := congrArg (w ∈ ·) h
    rcases hw with rfl | rfl | ⟨k, rfl⟩ <;> simp at this

theorem min_C (m : ℕ) : {X | Minimal (· ∈ C m) X} =
    {{u}, {v}} ∪ Set.range (fun i : Fin m => ({y i} : Set (Ground m))) := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range]
  constructor
  · rintro ⟨hX, hmin⟩
    have key : ∀ w, w ∈ X → ({w} : Set (Ground m)) ∈ C m → X = {w} := fun w hw hwC =>
      Set.Subset.antisymm (hmin hwC (Set.singleton_subset_iff.2 hw))
        (Set.singleton_subset_iff.2 hw)
    obtain ⟨hL, hd, h0, ha, hf⟩ := memC.1 hX
    rcases C_witness hL hd h0 ha hf with h | h | ⟨k, h⟩
    · exact Or.inl (Or.inl (key u h (sing_mem_C u (Or.inl rfl))))
    · exact Or.inl (Or.inr (key v h (sing_mem_C v (Or.inr (Or.inl rfl)))))
    · exact Or.inr ⟨k, (key _ h (sing_mem_C _ (Or.inr (Or.inr ⟨k, rfl⟩)))).symm⟩
  · have hmin1 : ∀ w, ({w} : Set (Ground m)) ∈ C m → Minimal (· ∈ C m) ({w} : Set (Ground m)) :=
      fun w hw => ⟨hw, fun Z hZ hZw => by
        rcases Set.subset_singleton_iff_eq.1 hZw with h | h
        · exact absurd h (memC.1 hZ).2.2.1
        · rw [h]⟩
    rintro ((rfl | rfl) | ⟨k, rfl⟩)
    · exact hmin1 _ (sing_mem_C u (Or.inl rfl))
    · exact hmin1 _ (sing_mem_C v (Or.inr (Or.inl rfl)))
    · exact hmin1 _ (sing_mem_C _ (Or.inr (Or.inr ⟨k, rfl⟩)))

lemma C_cover {m : ℕ} {X : Set (Ground m)} (hX : X ∈ C m) :
    X ⊆ {a, u, v} ∨ X ⊆ {f, u, v} ∪ Y m := by
  obtain ⟨hL, hd, -, -, -⟩ := memC.1 hX
  have hdc := ((mem_L_iff_ex X).1 hL).1 hd
  by_cases ha : a ∈ X
  · rcases hdc with h | ⟨hf, hy⟩
    · exact absurd ha h
    · left
      intro x hx
      rcases x with _|_|_|_|_|k
      · simp
      · simp
      · simp
      · exact absurd hx hd
      · exact absurd hx hf
      · exact absurd hx (hy _)
  · right
    intro x hx
    rcases x with _|_|_|_|_|k
    · exact absurd hx ha
    · simp
    · simp
    · exact absurd hx hd
    · simp
    · simp

lemma T1C {m : ℕ} : ({a, u, v} : Set (Ground m)) ∈ C m := by
  rw [memC]
  refine ⟨P_mem, by simp, ?_, ?_, ?_⟩
  · intro h; have := congrArg (a ∈ ·) h; simp at this
  · intro h; have := congrArg (u ∈ ·) h; simp at this
  · intro h; have := congrArg (a ∈ ·) h; simp at this

lemma T2C {m : ℕ} : ({f, u, v} ∪ Y m : Set (Ground m)) ∈ C m := by
  rw [memC]
  have hL : ({f, u, v} ∪ Y m : Set (Ground m)) ∈ L m :=
    ((cl3 _).2 (Or.inr (Or.inr rfl))).1
  refine ⟨hL, by simp, ?_, ?_, ?_⟩
  · intro h; have := congrArg (f ∈ ·) h; simp at this
  · intro h; have := congrArg (f ∈ ·) h; simp at this
  · intro h; have := congrArg (u ∈ ·) h; simp at this

theorem max_C (m : ℕ) : {X | Maximal (· ∈ C m) X} = {{a, u, v}, {f, u, v} ∪ Y m} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX, hmax⟩
    rcases C_cover hX with h | h
    · exact Or.inl (Set.Subset.antisymm h (hmax T1C h))
    · exact Or.inr (Set.Subset.antisymm h (hmax T2C h))
  · rintro (rfl | rfl)
    · refine ⟨T1C, fun Z hZ hsub => ?_⟩
      rcases C_cover hZ with h | h
      · exact h
      · have := h (hsub (show a ∈ ({a, u, v} : Set (Ground m)) by simp)); simp at this
    · refine ⟨T2C, fun Z hZ hsub => ?_⟩
      rcases C_cover hZ with h | h
      · have := h (hsub (show f ∈ ({f, u, v} ∪ Y m : Set (Ground m)) by simp)); simp at this
      · exact h

lemma ncard_min (m : ℕ) :
    ({{u}, {v}} ∪ Set.range (fun i : Fin m => ({y i} : Set (Ground m)))).ncard = m + 2 := by
  have hinj : Function.Injective (fun i : Fin m => ({y i} : Set (Ground m))) := by
    intro i j h
    have := congrArg (y i ∈ ·) h
    simpa using this
  have huv : ({u} : Set (Ground m)) ≠ {v} := by
    intro h; have := congrArg (u ∈ ·) h; simp at this
  have hdisj : Disjoint ({{u}, {v}} : Set (Set (Ground m)))
      (Set.range (fun i : Fin m => ({y i} : Set (Ground m)))) := by
    rw [Set.disjoint_left]
    rintro X (rfl | rfl) ⟨i, hi⟩
    · have := congrArg (u ∈ ·) hi; simp at this
    · have := congrArg (v ∈ ·) hi; simp at this
  rw [Set.ncard_union_eq hdisj, Set.ncard_pair huv, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

lemma ncard_max (m : ℕ) : ({{a, u, v}, {f, u, v} ∪ Y m} : Set (Set (Ground m))).ncard = 2 := by
  apply Set.ncard_pair
  intro h; have := congrArg (a ∈ ·) h; simp at this

lemma ncard_L (m : ℕ) : (L m).ncard = m * (m + 1) + 7 * m + 16 := by
  have e : L m = {X | X ∈ L m ∧ d ∉ X} ∪ {X | X ∈ L m ∧ d ∈ X} := by
    ext X; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint {X : Set (Ground m) | X ∈ L m ∧ d ∉ X} {X | X ∈ L m ∧ d ∈ X} :=
    Set.disjoint_left.2 fun X h1 h2 => h1.2 h2.2
  rw [e, Set.ncard_union_eq hdisj, ncard_DN, ncard_DI]
  have hev : (m * (m + 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_succ_self m)
  generalize m * (m + 1) = M at hev ⊢
  omega

lemma ncard_small {m : ℕ} : ({∅, {a}, {f}} : Set (Set (Ground m))).ncard = 3 := by
  rw [Set.ncard_eq_three]
  refine ⟨∅, {a}, {f}, ?_, ?_, ?_, rfl⟩
  · intro h; have := congrArg (a ∈ ·) h; simp at this
  · intro h; have := congrArg (f ∈ ·) h; simp at this
  · intro h; have := congrArg (a ∈ ·) h; simp at this

lemma ncard_M (m : ℕ) : (M m).ncard = m * (m + 1) / 2 + 3 * m + 9 := by
  have hdisj : Disjoint ({∅, {a}, {f}} : Set (Set (Ground m))) {X | X ∈ L m ∧ d ∈ X} := by
    rw [Set.disjoint_left]
    rintro X (rfl | rfl | rfl) ⟨-, h⟩ <;> simp at h
  show ({∅, {a}, {f}} ∪ {X | X ∈ L m ∧ d ∈ X} : Set (Set (Ground m))).ncard = _
  rw [Set.ncard_union_eq hdisj, ncard_small, ncard_DI]
  omega

lemma M_sub_L (m : ℕ) : M m ⊆ L m := by
  intro X hX
  rcases (mem_M_iff X).1 hX with (rfl | rfl | rfl) | ⟨h, -⟩
  · exact empty_mem_L
  · exact singleton_mem_L _
  · exact singleton_mem_L _
  · exact h

lemma ncard_C (m : ℕ) : (C m).ncard + (M m).ncard = (L m).ncard :=
  Set.ncard_sdiff_add_ncard_of_subset (M_sub_L m)

/-- minimal non-members of the sublattice, counted in the lattice of closed sets -/
lemma min_closeds (m : ℕ) :
    {X : (closure m).Closeds | Minimal (· ∉ Sm m) X}.ncard = m + 2 := by
  have e : Subtype.val '' {X : (closure m).Closeds | Minimal (· ∉ Sm m) X} =
      {X | Minimal (· ∈ C m) X} := by
    ext X; constructor
    · rintro ⟨Z, ⟨hZ, hmin⟩, rfl⟩
      refine ⟨(mem_C_iff _).2 ⟨Z.2, hZ⟩, fun W hW hWZ => ?_⟩
      have hW' := (mem_C_iff _).1 hW
      exact @hmin ⟨W, hW'.1⟩ hW'.2 hWZ
    · rintro ⟨hX, hmin⟩
      have hX' := (mem_C_iff _).1 hX
      refine ⟨⟨X, hX'.1⟩, ⟨hX'.2, fun W hW hWX => ?_⟩, rfl⟩
      exact hmin ((mem_C_iff _).2 ⟨W.2, hW⟩) hWX
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, e, min_C, ncard_min]

end Fa1


open UnboundedMinimaCG UnboundedMinimaCG.Ground

open Fa1 in
theorem solution (r m : ℕ) (hr : 3 ≤ r) (hm : m = r - 2) :
    ((∀ X : Set (Ground m), (closure m).IsClosed X ↔ X ∈ L m) ∧
      PretorsionImageClosed.SetClosure.IsConvexGeometry (closure m) ∧ IsAtomistic (closure m).Closeds ∧
      HasConvexDimension (closure m) 3) ∧
    (∃ S : Sublattice (closure m).Closeds,
      Subtype.val '' (S : Set (closure m).Closeds) = M m ∧ IsCoatom S) ∧
    ({X | Minimal (· ∈ C m) X} = {{u}, {v}} ∪ Set.range (fun i : Fin m => {y i}) ∧
      {X | Maximal (· ∈ C m) X} = {{a, u, v}, {f, u, v} ∪ Y m} ∧
      {X | Minimal (· ∈ C m) X}.ncard = r ∧
      {X | Maximal (· ∈ C m) X}.ncard = 2) ∧
    ((L m).ncard = (r + 2) ^ 2 ∧
      (M m).ncard = (r + 1) * (r + 2) / 2 + 3 ∧
      (C m).ncard = r * (r + 5) / 2) := by
  have hr' : r = m + 2 := by omega
  subst hr'
  have hev : (m * (m + 1)) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_succ_self m)
  have e1 : (m + 2 + 2) ^ 2 = m * (m + 1) + 7 * m + 16 := by ring
  have e2 : (m + 2 + 1) * (m + 2 + 2) = m * (m + 1) + 6 * m + 12 := by ring
  have e3 : (m + 2) * (m + 2 + 5) = m * (m + 1) + 8 * m + 14 := by ring
  have hC := ncard_C m
  rw [ncard_L, ncard_M] at hC
  refine ⟨⟨fun X => Iff.rfl, convex_geometry m, atomistic m, cdim3 m⟩,
    ⟨Sm m, image_Sm m, coatom_Sm m (by omega)⟩,
    ⟨min_C m, max_C m, by rw [min_C, ncard_min], by rw [max_C, ncard_max]⟩, ?_, ?_, ?_⟩
  · rw [ncard_L, e1]
  · rw [ncard_M, e2]; generalize m * (m + 1) = M at hev ⊢; omega
  · rw [e3]; generalize m * (m + 1) = M at hev hC ⊢; omega

