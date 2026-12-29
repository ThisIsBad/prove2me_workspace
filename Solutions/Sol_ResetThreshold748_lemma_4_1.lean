import Mathlib
import Definitions.Def_ResetThreshold748_KernelBlocks
import Definitions.Def_ResetThreshold748_MergeGraph
import Definitions.Def_ResetThreshold748_Plateau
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

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

omit [Finite σ] in
lemma bddMax (t : ℕ) : BddAbove {c | ∃ w : List α, w.length ≤ t ∧ corank A w = c} :=
  ⟨Nat.card σ, by rintro c ⟨w, -, rfl⟩; unfold corank; omega⟩

omit [Finite σ] in
lemma maxCorank_mem (t : ℕ) : ∃ w : List α, w.length ≤ t ∧ corank A w = maxCorank A t := by
  have hne : ({c | ∃ w : List α, w.length ≤ t ∧ corank A w = c} : Set ℕ).Nonempty :=
    ⟨corank A ([] : List α), [], by simp⟩
  exact Nat.sSup_mem hne (bddMax A t)

omit [Finite σ] in
lemma le_maxCorank {t : ℕ} (w : List α) (hw : w.length ≤ t) : corank A w ≤ maxCorank A t :=
  le_csSup (bddMax A t) ⟨w, hw, rfl⟩

omit [Finite σ] in
lemma maxCorank_mono {t t' : ℕ} (h : t ≤ t') : maxCorank A t ≤ maxCorank A t' := by
  obtain ⟨w, hw, he⟩ := maxCorank_mem A t
  rw [← he]; exact le_maxCorank A w (hw.trans h)

lemma maxCorank_le [Nonempty σ] (t : ℕ) : maxCorank A t ≤ Nat.card σ - 1 := by
  obtain ⟨w, -, he⟩ := maxCorank_mem A t
  rw [← he]; exact corank_le_pred' A w

lemma rank_ge_of_len {t : ℕ} (w : List α) (hw : w.length ≤ t) :
    Nat.card σ - maxCorank A t ≤ rank A w := by
  have h1 := le_maxCorank A w hw
  have h2 := rank_le' A w
  unfold corank at h1; omega

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

lemma transport_merge (hconn : StronglyConnected A) (t : ℕ) (p q : σ) :
    degree (mergeGraph A t) q ≤
      maxCorank A (Nat.card σ - 1) + degree (mergeGraph A (t + (Nat.card σ - 1))) p := by
  obtain ⟨x, hx, hpx⟩ := path_bound A hconn p q
  set N := (mergeGraph A t).neighborSet q with hN
  set S : Set σ := {p' | run A p' x ∈ N} with hSdef
  have hS : S ⊆ (mergeGraph A (t + (Nat.card σ - 1))).neighborSet p := by
    intro p' hp'
    obtain ⟨hne, z, hz, hzeq⟩ := hp'
    change p ≠ p' ∧ ∃ w : List α, w.length ≤ t + (Nat.card σ - 1) ∧ run A p w = run A p' w
    refine ⟨fun h => hne ?_, x ++ z, by simp; omega, ?_⟩
    · rw [← h, hpx]
    · rw [run_append', run_append', hpx, hzeq]
  have himg : N ∩ image A Set.univ x ⊆ (fun p' => run A p' x) '' S := by
    rintro y ⟨hyN, p', -, rfl⟩
    exact ⟨p', hyN, rfl⟩
  have h1 : (N ∩ image A Set.univ x).ncard ≤ S.ncard :=
    (Set.ncard_le_ncard himg (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  have h2 := Set.ncard_le_ncard hS (Set.toFinite _)
  have h3 : (N \ image A Set.univ x).ncard ≤ (image A Set.univ x)ᶜ.ncard :=
    Set.ncard_le_ncard (fun y hy => hy.2) (Set.toFinite _)
  have h4 := Set.ncard_add_ncard_compl (image A Set.univ x)
  have h5 := Set.ncard_inter_add_ncard_sdiff_eq_ncard N (image A Set.univ x)
  have h6 := le_maxCorank A x hx
  unfold corank rank at h6
  unfold degree
  rw [← hN]
  omega

lemma deg_block_le (v : List α) (t : ℕ) :
    maxDegree (blockGraph A v t) ≤ maxBlockCount A v t := by
  unfold maxDegree
  apply ciSup_le'
  intro b
  obtain ⟨p, -, hp⟩ := b.2
  have h1 : degree (blockGraph A v t) b ≤ blockCount A v t p := by
    unfold degree blockCount
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro b' hb' q hq
    exact hb'.2 p hp q hq
  exact h1.trans (le_ciSup (Set.finite_range _).bddAbove p)

lemma transport_block (hconn : StronglyConnected A) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ)
    (t : ℕ) (b : image A Set.univ v) :
    maxBlockCount A v t ≤ degree (blockGraph A v (t + (ℓ + (Nat.card σ - 1)))) b +
      (rank A v - (Nat.card σ - maxCorank A (2 * ℓ + (Nat.card σ - 1)))) := by
  unfold maxBlockCount
  apply ciSup_le'
  intro q
  obtain ⟨x, hxlen, hx⟩ := path_bound A hconn b.val q
  let I := image A Set.univ v
  let φ : I → I := fun b' => ⟨run A (run A b'.val x) v, mem_image' A (Set.mem_univ _) v⟩
  set Cnt : Set I := {b'' : I | kernelBlock A v b'' ⊆ (mergeGraph A t).neighborSet q} with hCnt
  set Pre : Set I := φ ⁻¹' Cnt with hPre
  have hPreN : Pre ⊆ (blockGraph A v (t + (ℓ + (Nat.card σ - 1)))).neighborSet b := by
    intro b' hb'
    have key : run A b'.val x ∈ (mergeGraph A t).neighborSet q :=
      hb' (show run A (run A b'.val x) v = (φ b').val from rfl)
    obtain ⟨hne, z, hz, hzeq⟩ := key
    change b ≠ b' ∧ ∀ p ∈ kernelBlock A v b, ∀ p' ∈ kernelBlock A v b',
      (mergeGraph A (t + (ℓ + (Nat.card σ - 1)))).Adj p p'
    constructor
    · rintro rfl; exact hne hx.symm
    · intro p hp p' hp'
      change run A p v = b.val at hp
      change run A p' v = b'.val at hp'
      change p ≠ p' ∧ ∃ w : List α, w.length ≤ t + (ℓ + (Nat.card σ - 1)) ∧
        run A p w = run A p' w
      refine ⟨?_, v ++ x ++ z, ?_, ?_⟩
      · intro hpp; apply hne; rw [← hp', ← hpp, hp, hx]
      · simp; omega
      · simp only [run_append']; rw [hp, hp', hx, hzeq]
  have hcnt1 : Cnt ∩ Set.range φ = φ '' Pre := (Set.image_preimage_eq_inter_range).symm
  have hcnt2 : (φ '' Pre).ncard ≤ Pre.ncard := Set.ncard_image_le (Set.toFinite _)
  have hcnt3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard Cnt (Set.range φ)
  rw [hcnt1] at hcnt3
  have hcnt4 : (Cnt \ Set.range φ).ncard ≤ (Set.range φ)ᶜ.ncard :=
    Set.ncard_le_ncard (fun y hy => hy.2) (Set.toFinite _)
  have hcnt5 := Set.ncard_le_ncard hPreN (Set.toFinite _)
  have hrange : (Subtype.val '' Set.range φ) = image A Set.univ (v ++ x ++ v) := by
    ext y
    simp only [image_append']
    constructor
    · rintro ⟨_, ⟨b', rfl⟩, rfl⟩
      obtain ⟨p0, -, hp0⟩ := b'.2
      exact ⟨run A b'.val x, ⟨b'.val, ⟨p0, Set.mem_univ _, hp0⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      exact ⟨φ ⟨y', hy'⟩, ⟨⟨y', hy'⟩, rfl⟩, rfl⟩
  have hr1 : (Set.range φ).ncard = rank A (v ++ x ++ v) := by
    unfold rank; rw [← hrange, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hr2 := Set.ncard_add_ncard_compl (Set.range φ)
  have hr3 : Nat.card I = rank A v := by
    unfold rank; exact Nat.card_coe_set_eq _
  have hr4 := rank_ge_of_len A (v ++ x ++ v) (t := 2 * ℓ + (Nat.card σ - 1))
    (by simp; omega)
  unfold blockCount degree
  rw [← hCnt]
  unfold degree at hcnt5
  omega

end RT748


open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

omit [Finite σ] in
lemma mergeGraph_mono {t t' : ℕ} (h : t ≤ t') {p q : σ} (hpq : (mergeGraph A t).Adj p q) :
    (mergeGraph A t').Adj p q := by
  obtain ⟨hne, w, hw, he⟩ := hpq
  exact ⟨hne, w, hw.trans h, he⟩

lemma maxBlockCount_mono (v : List α) {t t' : ℕ} (h : t ≤ t') :
    maxBlockCount A v t ≤ maxBlockCount A v t' := by
  unfold maxBlockCount
  apply ciSup_mono (Set.finite_range _).bddAbove
  intro q
  unfold blockCount
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro b hb x hx
  exact mergeGraph_mono A h (hb hx)

lemma maxDegree_mono {t t' : ℕ} (h : t ≤ t') :
    maxDegree (mergeGraph A t) ≤ maxDegree (mergeGraph A t') := by
  unfold maxDegree
  apply ciSup_mono (Set.finite_range _).bddAbove
  intro q
  unfold degree
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro x hx
  exact mergeGraph_mono A h hx

lemma maxBlockCount_le (v : List α) (t : ℕ) : maxBlockCount A v t ≤ Nat.card σ := by
  unfold maxBlockCount
  apply ciSup_le'
  intro q
  unfold blockCount
  have h1 := Set.ncard_le_card {b : image A Set.univ v |
    kernelBlock A v b ⊆ (mergeGraph A t).neighborSet q}
  have h2 : Nat.card (image A Set.univ v) = rank A v := by
    unfold rank; exact Nat.card_coe_set_eq _
  have h3 := rank_le' A v
  omega

lemma maxDegree_le (t : ℕ) : maxDegree (mergeGraph A t) ≤ Nat.card σ := by
  unfold maxDegree
  apply ciSup_le'
  intro q
  unfold degree
  exact Set.ncard_le_card _

lemma maxDeg_le_minDeg [Nonempty σ] (hconn : StronglyConnected A) (t : ℕ) :
    maxDegree (mergeGraph A t) ≤
      maxCorank A (Nat.card σ - 1) + minDegree (mergeGraph A (t + (Nat.card σ - 1))) := by
  unfold maxDegree
  apply ciSup_le'
  intro q
  have : degree (mergeGraph A t) q - maxCorank A (Nat.card σ - 1) ≤
      minDegree (mergeGraph A (t + (Nat.card σ - 1))) := by
    unfold minDegree
    apply le_ciInf
    intro p
    have := transport_merge A hconn t p q
    omega
  omega

end RT748

open SyncPrefix.Huffman ResetThreshold748

open RT748 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ)
    (hconn : StronglyConnected A) (hsync : IsSynchronizing A)
    (J j : ℕ) (hJ : 1 ≤ J) (v : List α) (hv : IsPlateauWord A J j v)
    (M : ℕ) (hM : 1 ≤ M) (h B L τ : ℕ) (hh : h = Nat.card σ - 1)
    (hB : B = plateauLength (Nat.card σ) j + h) (hL : L = B + 3 * h)
    (hτ : τ = 3 * Nat.card σ / M) (T : ℕ) (hT : B + M * L ≤ T) :
    ∃ q : ℕ, B ≤ q ∧ q ≤ T ∧ T ≤ q + M * L ∧
      (∀ b : image A Set.univ v,
        maxBlockCount A v q ≤ degree (blockGraph A v q) b + plateauDefect A j + τ) ∧
      maxDegree (mergeGraph A q) ≤ minDegree (mergeGraph A q) + maxCorank A h + τ := by
  obtain ⟨w0, q0, -⟩ := hsync
  have : Nonempty σ := ⟨q0⟩
  let F : ℕ → ℕ := fun t => maxBlockCount A v t + maxDegree (mergeGraph A t)
  have hFmono : Monotone F := fun a b hab =>
    Nat.add_le_add (maxBlockCount_mono A v hab) (maxDegree_mono A hab)
  have hFle : ∀ t, F t ≤ 2 * Nat.card σ := fun t => by
    have := maxBlockCount_le A v t; have := maxDegree_le A t
    show maxBlockCount A v t + maxDegree (mergeGraph A t) ≤ 2 * Nat.card σ
    omega
  let base := T - M * L
  let f : ℕ → ℕ := fun i => F (base + i * L)
  have hf : Monotone f := fun a b hab => hFmono (by
    have : a * L ≤ b * L := Nat.mul_le_mul_right _ hab
    omega)
  have hsum : ∑ i ∈ Finset.range M, (f (i + 1) - f i) = f M - f 0 := Finset.sum_range_tsub hf M
  have hlt : ∑ i ∈ Finset.range M, (f (i + 1) - f i) < ∑ i ∈ Finset.range M, (τ + 1) := by
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 := Nat.lt_mul_div_succ (3 * Nat.card σ) (show 0 < M by omega)
    have h2 := hFle (base + M * L)
    rw [← hτ] at h1
    show F (base + M * L) - F (base + 0 * L) < M * (τ + 1)
    omega
  obtain ⟨i, hiM, hi⟩ := Finset.exists_lt_of_sum_lt hlt
  rw [Finset.mem_range] at hiM
  have hmul1 : (i + 1) * L = i * L + L := Nat.succ_mul i L
  have hmul2 : (i + 1) * L ≤ M * L := Nat.mul_le_mul_right _ (by omega)
  refine ⟨base + (i + 1) * L, by omega, by omega, by omega, ?_, ?_⟩
  · intro b
    subst hh hB
    have h1 := transport_block A hconn v _ hv.length_le (base + (i + 1) * L -
      (plateauLength (Nat.card σ) j + (Nat.card σ - 1))) b
    have heq : base + (i + 1) * L - (plateauLength (Nat.card σ) j + (Nat.card σ - 1)) +
        (plateauLength (Nat.card σ) j + (Nat.card σ - 1)) = base + (i + 1) * L := by omega
    rw [heq] at h1
    have hr := hv.rank_eq
    have hm := maxCorank_mono A (show plateauLength (Nat.card σ) j ≤
      2 * plateauLength (Nat.card σ) j + (Nat.card σ - 1) by omega)
    have hK1 := maxBlockCount_mono A v (show base + i * L ≤ base + (i + 1) * L -
      (plateauLength (Nat.card σ) j + (Nat.card σ - 1)) by omega)
    have hD1 := maxDegree_mono A (show base + i * L ≤ base + (i + 1) * L by omega)
    have hi' : F (base + (i + 1) * L) - F (base + i * L) < τ + 1 := hi
    have hFi : F (base + (i + 1) * L) = maxBlockCount A v (base + (i + 1) * L) +
      maxDegree (mergeGraph A (base + (i + 1) * L)) := rfl
    have hFi' : F (base + i * L) = maxBlockCount A v (base + i * L) +
      maxDegree (mergeGraph A (base + i * L)) := rfl
    unfold plateauDefect
    omega
  · subst hh
    have h1 := maxDeg_le_minDeg A hconn (base + (i + 1) * L - (Nat.card σ - 1))
    have heq : base + (i + 1) * L - (Nat.card σ - 1) + (Nat.card σ - 1) =
        base + (i + 1) * L := by omega
    rw [heq] at h1
    have hK1 := maxBlockCount_mono A v (show base + i * L ≤ base + (i + 1) * L by omega)
    have hD1 := maxDegree_mono A (show base + i * L ≤ base + (i + 1) * L -
      (Nat.card σ - 1) by omega)
    have hi' : F (base + (i + 1) * L) - F (base + i * L) < τ + 1 := hi
    have hFi : F (base + (i + 1) * L) = maxBlockCount A v (base + (i + 1) * L) +
      maxDegree (mergeGraph A (base + (i + 1) * L)) := rfl
    have hFi' : F (base + i * L) = maxBlockCount A v (base + i * L) +
      maxDegree (mergeGraph A (base + i * L)) := rfl
    omega
