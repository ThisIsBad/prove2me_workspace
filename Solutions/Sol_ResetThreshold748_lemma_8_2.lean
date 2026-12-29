import Mathlib
import Definitions.Def_ResetThreshold748_ClosedComponent
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_SyncPrefix_Huffman_Automata

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} (A : σ → α → σ)

@[simp] lemma run_nil' (q : σ) : run A q [] = q := rfl

@[simp] lemma run_cons' (q : σ) (a : α) (w : List α) : run A q (a :: w) = run A (A q a) w := rfl

lemma run_append' (q : σ) (u v : List α) : run A q (u ++ v) = run A (run A q u) v := by
  unfold run; exact List.foldl_append

lemma run_concat' (q : σ) (u : List α) (a : α) : run A q (u ++ [a]) = A (run A q u) a := by
  rw [run_append']; rfl

lemma image_append' (T : Set σ) (u v : List α) :
    image A T (u ++ v) = image A (image A T u) v := by
  unfold image; rw [Set.image_image]
  congr 1; funext q; exact run_append' A q u v

lemma image_nil' (T : Set σ) : image A T [] = T := by
  unfold image; simp

lemma image_mono' {T T' : Set σ} (h : T ⊆ T') (w : List α) : image A T w ⊆ image A T' w :=
  Set.image_mono h

lemma mem_image' {T : Set σ} {q : σ} (hq : q ∈ T) (w : List α) : run A q w ∈ image A T w :=
  Set.mem_image_of_mem _ hq

/-- exit lemma: a run that starts in `S` and ends outside `S` leaves `S` by one letter. -/
lemma exit_lemma (S : Set σ) : ∀ (x : List α) (s : σ), s ∈ S → run A s x ∉ S →
    ∃ s' ∈ S, ∃ a, A s' a ∉ S := by
  intro x
  induction x with
  | nil => intro s hs h; exact absurd hs h
  | cons a x ih =>
    intro s hs h
    by_cases hsa : A s a ∈ S
    · exact ih (A s a) hsa h
    · exact ⟨s, hs, a, hsa⟩

variable [Finite σ]

lemma ncard_image_le' (T : Set σ) (w : List α) : (image A T w).ncard ≤ T.ncard :=
  Set.ncard_image_le (Set.toFinite T)

lemma rank_le' (w : List α) : rank A w ≤ Nat.card σ := by
  unfold rank
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

lemma rank_pos' [Nonempty σ] (w : List α) : 1 ≤ rank A w := by
  unfold rank image
  have : ((fun q => run A q w) '' (Set.univ : Set σ)).Nonempty :=
    Set.image_nonempty.mpr Set.univ_nonempty
  exact (Set.ncard_pos (Set.toFinite _)).mpr this

lemma corank_le_pred' [Nonempty σ] (w : List α) : corank A w ≤ Nat.card σ - 1 := by
  unfold corank; have := rank_pos' A w; omega

lemma rank_eq_sub' (w : List α) : rank A w = Nat.card σ - corank A w := by
  unfold corank; have := rank_le' A w; omega

lemma rank_append_le_right (u v : List α) : rank A (u ++ v) ≤ rank A v := by
  unfold rank; rw [image_append']
  exact Set.ncard_le_ncard (image_mono' A (Set.subset_univ _) v)

lemma rank_append_le_left (u v : List α) : rank A (u ++ v) ≤ rank A u := by
  unfold rank; rw [image_append']
  exact ncard_image_le' A _ v

lemma corank_append_ge_left (u v : List α) : corank A u ≤ corank A (u ++ v) := by
  unfold corank; have := rank_append_le_left A u v; omega

lemma corank_append_ge_right (u v : List α) : corank A v ≤ corank A (u ++ v) := by
  unfold corank; have := rank_append_le_right A u v; omega

lemma compresses_of_merge {T : Set σ} {p q : σ} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (w : List α) (h : run A p w = run A q w) : Compresses A w T := by
  unfold Compresses
  have h1 : image A T w = image A (T \ {p}) w := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_cases hxp : x = p
      · subst hxp
        exact ⟨q, ⟨hq, fun h' => hpq (Set.mem_singleton_iff.mp h').symm⟩, h.symm⟩
      · exact ⟨x, ⟨hx, hxp⟩, rfl⟩
    · exact image_mono' A Set.sdiff_subset w
  rw [h1]
  have h2 := ncard_image_le' A (T \ {p}) w
  have h3 : (T \ {p}).ncard = T.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hp
  have h4 : 1 ≤ T.ncard := (Set.ncard_pos (Set.toFinite T)).mpr ⟨p, hp⟩
  omega

lemma exists_merge_of_compresses {T : Set σ} {w : List α} (h : Compresses A w T) :
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ run A p w = run A q w := by
  by_contra hne
  push Not at hne
  have hinj : Set.InjOn (fun q => run A q w) T := by
    intro p hp q hq hpq
    by_contra h'
    exact hne p hp q hq h' hpq
  unfold Compresses image at h
  rw [hinj.ncard_image] at h
  exact lt_irrefl _ h

/-- In a strongly connected automaton, any state reaches any state within `n - 1` letters. -/
lemma reach_layers (hconn : StronglyConnected A) (p : σ) (i : ℕ) :
    {q | ∃ x : List α, x.length ≤ i ∧ run A p x = q} = Set.univ ∨
      i + 1 ≤ {q | ∃ x : List α, x.length ≤ i ∧ run A p x = q}.ncard := by
  induction i with
  | zero =>
    right
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p, [], by simp, rfl⟩
  | succ i ih =>
    set R : ℕ → Set σ := fun i => {q | ∃ x : List α, x.length ≤ i ∧ run A p x = q} with hR
    have hsub : R i ⊆ R (i + 1) := by
      rintro q ⟨x, hx, rfl⟩; exact ⟨x, by omega, rfl⟩
    by_cases hu : R i = Set.univ
    · left
      exact Set.eq_univ_of_univ_subset (hu ▸ hsub)
    · right
      rcases ih with ih | ih
      · exact absurd ih hu
      change i + 1 ≤ (R i).ncard at ih
      obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
      obtain ⟨x, hx⟩ := hconn p q
      have hp : p ∈ R i := ⟨[], by simp, rfl⟩
      obtain ⟨s', hs', a, ha⟩ := exit_lemma A (R i) x p hp (by rw [hx]; exact hq)
      have hnew : A s' a ∈ R (i + 1) := by
        obtain ⟨y, hy, rfl⟩ := hs'
        exact ⟨y ++ [a], by simp; omega, run_concat' A p y a⟩
      have hss : R i ⊂ R (i + 1) := Set.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => ha (he ▸ hnew)⟩
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      show i + 1 + 1 ≤ (R (i + 1)).ncard
      omega

lemma path_bound (hconn : StronglyConnected A) (p q : σ) :
    ∃ x : List α, x.length ≤ Nat.card σ - 1 ∧ run A p x = q := by
  have hR := reach_layers A hconn p (Nat.card σ - 1)
  have hu : {q | ∃ x : List α, x.length ≤ Nat.card σ - 1 ∧ run A p x = q} = Set.univ := by
    rcases hR with h | h
    · exact h
    · apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
      rw [Set.ncard_univ]
      have : Nonempty σ := ⟨p⟩
      have : 1 ≤ Nat.card σ := Nat.card_pos
      omega
  have : q ∈ {q | ∃ x : List α, x.length ≤ Nat.card σ - 1 ∧ run A p x = q} := hu ▸ Set.mem_univ q
  exact this

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} (A : σ → α → σ)

lemma run_mem_of_closed {K : Set σ} (hK : ∀ q ∈ K, ∀ a, A q a ∈ K) :
    ∀ (x : List α) (q : σ), q ∈ K → run A q x ∈ K := by
  intro x
  induction x with
  | nil => intro q hq; exact hq
  | cons a x ih => intro q hq; exact ih (A q a) (hK q hq a)

lemma run_restrict {K : Set σ} (hK : ∀ q ∈ K, ∀ a, A q a ∈ K) :
    ∀ (x : List α) (q : K), (run (restrict A K hK) q x).val = run A q.val x := by
  intro x
  induction x with
  | nil => intro q; rfl
  | cons a x ih => intro q; exact ih (restrict A K hK q a)

variable [Finite σ]

lemma enter_layers {K : Set σ} (hreach : ∀ q, ∃ x : List α, run A q x ∈ K) (i : ℕ) :
    {q | ∃ x : List α, x.length ≤ i ∧ run A q x ∈ K} = Set.univ ∨
      K.ncard + i ≤ {q | ∃ x : List α, x.length ≤ i ∧ run A q x ∈ K}.ncard := by
  induction i with
  | zero =>
    right
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro q hq; exact ⟨[], by simp, hq⟩
  | succ i ih =>
    set R : ℕ → Set σ := fun i => {q | ∃ x : List α, x.length ≤ i ∧ run A q x ∈ K} with hR
    have hsub : R i ⊆ R (i + 1) := by
      rintro q ⟨x, hx, hq⟩; exact ⟨x, by omega, hq⟩
    by_cases hu : R i = Set.univ
    · left
      exact Set.eq_univ_of_univ_subset (hu ▸ hsub)
    · right
      rcases ih with ih | ih
      · exact absurd ih hu
      change K.ncard + i ≤ (R i).ncard at ih
      obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
      obtain ⟨x, hx⟩ := hreach q
      have hxK : run A q x ∈ R i := ⟨[], by simp, hx⟩
      obtain ⟨s', hs', a, ha⟩ := exit_lemma A (R i)ᶜ x q hq (by simpa using hxK)
      simp only [Set.mem_compl_iff, not_not] at hs' ha
      have hnew : s' ∈ R (i + 1) := by
        obtain ⟨y, hy, hyK⟩ := ha
        exact ⟨a :: y, by simp; omega, hyK⟩
      have hss : R i ⊂ R (i + 1) := Set.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun he => hs' (he ▸ hnew)⟩
      have := Set.ncard_lt_ncard hss (Set.toFinite _)
      show K.ncard + (i + 1) ≤ (R (i + 1)).ncard
      omega

lemma enter_bound {K : Set σ} (hreach : ∀ q, ∃ x : List α, run A q x ∈ K) (q : σ) :
    ∃ x : List α, x.length ≤ Nat.card σ - K.ncard ∧ run A q x ∈ K := by
  have hR := enter_layers A hreach (Nat.card σ - K.ncard)
  have hKle : K.ncard ≤ Nat.card σ := by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
  have hu : {q | ∃ x : List α, x.length ≤ Nat.card σ - K.ncard ∧ run A q x ∈ K} = Set.univ := by
    rcases hR with h | h
    · exact h
    · apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
      rw [Set.ncard_univ]
      omega
  have : q ∈ {q | ∃ x : List α, x.length ≤ Nat.card σ - K.ncard ∧ run A q x ∈ K} :=
    hu ▸ Set.mem_univ q
  exact this

lemma enter_all {K : Set σ} (hK : ∀ q ∈ K, ∀ a, A q a ∈ K)
    (hreach : ∀ q, ∃ x : List α, run A q x ∈ K) :
    ∀ (k : ℕ) (w₀ : List α), (image A Set.univ w₀ \ K).ncard ≤ k →
      ∃ w : List α, w.length ≤ w₀.length + k * (Nat.card σ - K.ncard) ∧ ∀ q, run A q w ∈ K := by
  intro k
  induction k with
  | zero =>
    intro w₀ h0
    refine ⟨w₀, by simp, fun q => ?_⟩
    have hem : image A Set.univ w₀ \ K = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    by_contra hq
    have : run A q w₀ ∈ image A Set.univ w₀ \ K := ⟨mem_image' A (Set.mem_univ q) w₀, hq⟩
    rw [hem] at this; exact this
  | succ k ih =>
    intro w₀ hk
    by_cases hem : image A Set.univ w₀ \ K = ∅
    · refine ⟨w₀, by simp, fun q => ?_⟩
      by_contra hq
      have : run A q w₀ ∈ image A Set.univ w₀ \ K := ⟨mem_image' A (Set.mem_univ q) w₀, hq⟩
      rw [hem] at this; exact this
    · obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hem
      obtain ⟨x, hxlen, hxK⟩ := enter_bound A hreach q
      have hsub : image A Set.univ (w₀ ++ x) \ K ⊆
          image A ((image A Set.univ w₀ \ K) \ {q}) x := by
        rintro y ⟨hy, hyK⟩
        rw [image_append'] at hy
        obtain ⟨p', hp', rfl⟩ := hy
        refine ⟨p', ⟨⟨hp', fun h => hyK (run_mem_of_closed A hK x p' h)⟩, ?_⟩, rfl⟩
        rintro rfl; exact hyK hxK
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := ncard_image_le' A ((image A Set.univ w₀ \ K) \ {q}) x
      have h3 : ((image A Set.univ w₀ \ K) \ {q}).ncard = (image A Set.univ w₀ \ K).ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hq
      obtain ⟨w, hw, hwK⟩ := ih (w₀ ++ x) (by omega)
      refine ⟨w, ?_, hwK⟩
      simp only [List.length_append] at hw
      have : (k + 1) * (Nat.card σ - K.ncard) = k * (Nat.card σ - K.ncard) + (Nat.card σ - K.ncard) := by
        ring
      omega

end RT748

open RT748 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A) :
    ∃ (K : Set σ) (hK : IsClosedComponent A K),
      (∀ K' : Set σ, IsClosedComponent A K' → K' = K) ∧
      (∃ w : List α, w.length ≤ (Nat.card σ - K.ncard) ^ 2 ∧ ∀ q, run A q w ∈ K) ∧
      IsSynchronizing (restrict A K hK.closed) := by
  obtain ⟨w₀, q₀, hq₀⟩ := hsync
  set K : Set σ := {q | ∃ x : List α, run A q₀ x = q} with hKdef
  have hq₀K : q₀ ∈ K := ⟨[], rfl⟩
  have hclosed : ∀ q ∈ K, ∀ a, A q a ∈ K := by
    rintro q ⟨x, rfl⟩ a; exact ⟨x ++ [a], run_concat' A q₀ x a⟩
  have hK : IsClosedComponent A K := by
    refine ⟨⟨q₀, hq₀K⟩, hclosed, ?_⟩
    rintro p - q ⟨y, rfl⟩
    exact ⟨w₀ ++ y, by rw [run_append', hq₀]⟩
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro K' hK'
    obtain ⟨k, hk⟩ := hK'.nonempty
    have hq₀K' : q₀ ∈ K' := by
      have := run_mem_of_closed A hK'.closed w₀ k hk
      rwa [hq₀ k] at this
    apply Set.Subset.antisymm
    · intro k' hk'
      obtain ⟨x, hx⟩ := hK'.connected q₀ hq₀K' k' hk'
      exact ⟨x, hx⟩
    · rintro q ⟨x, rfl⟩
      exact run_mem_of_closed A hK'.closed x q₀ hq₀K'
  · have hreach : ∀ q, ∃ x : List α, run A q x ∈ K := fun q => ⟨w₀, by rw [hq₀ q]; exact hq₀K⟩
    have hc : (image A Set.univ [] \ K).ncard ≤ Nat.card σ - K.ncard := by
      rw [image_nil', ← Set.compl_eq_univ_diff]
      have := Set.ncard_add_ncard_compl K
      omega
    obtain ⟨w, hw, hwK⟩ := enter_all A hclosed hreach _ [] hc
    exact ⟨w, by simpa [sq] using hw, hwK⟩
  · refine ⟨w₀, ⟨q₀, hq₀K⟩, fun q' => ?_⟩
    apply Subtype.ext
    rw [run_restrict]
    exact hq₀ q'.val
