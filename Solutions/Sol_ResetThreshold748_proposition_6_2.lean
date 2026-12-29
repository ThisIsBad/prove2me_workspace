import Mathlib
import Definitions.Def_ResetThreshold748_Gaps
import Definitions.Def_ResetThreshold748_Scalars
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

/-- Szykuła-type avoid-or-compress lemma. -/
theorem avoid_or_compress (P T : Set σ) (hP : P.Nonempty) (hPT : P ⊂ T)
    (hz : ∃ z : List α, ¬ P ⊆ image A T z) :
    ∃ w : List α, w.length ≤ Nat.card σ - P.ncard ∧
      (¬ P ⊆ image A T w ∨ Compresses A w T) := by
  classical
  have _ := Fintype.ofFinite σ
  set N := Nat.card σ - P.ncard with hN
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hz
  -- count vectors
  let r : List α → σ → ℚ := fun w y => ∑ t ∈ T.toFinset, if run A t w = y then 1 else 0
  let Ma : α → Matrix σ σ ℚ := fun a y x => if A x a = y then 1 else 0
  have hr_concat : ∀ (w : List α) (a : α), r (w ++ [a]) = (Ma a).mulVec (r w) := by
    intro w a
    funext y
    simp only [r, Ma, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [run_concat']
    simp [mul_ite, Finset.sum_ite_eq]
  have hr_sum : ∀ w : List α, ∑ y, r w y = (T.ncard : ℚ) := by
    intro w
    simp only [r]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, Set.ncard_eq_toFinset_card']
  have hT0 : (0 : ℚ) < T.ncard := by
    have : 0 < T.ncard := (Set.ncard_pos (Set.toFinite T)).mpr (hP.mono hPT.subset)
    exact_mod_cast this
  -- the constraint subspace
  let Lsub : Submodule ℚ (σ → ℚ) :=
    { carrier := {f | ∀ p ∈ P, (T.ncard : ℚ) * f p = ∑ y, f y}
      add_mem' := by
        intro f g hf hg p hp
        show (T.ncard : ℚ) * (f p + g p) = ∑ y, (f y + g y)
        rw [Finset.sum_add_distrib, ← hf p hp, ← hg p hp]; ring
      zero_mem' := by
        intro p _
        show (T.ncard : ℚ) * 0 = ∑ y : σ, (0 : ℚ)
        simp
      smul_mem' := by
        intro c f hf p hp
        show (T.ncard : ℚ) * (c * f p) = ∑ y, c * f y
        rw [← Finset.mul_sum, ← hf p hp]; ring }
  -- dimension bound for Lsub
  have hLdim : Module.finrank ℚ Lsub ≤ N := by
    let π : Lsub →ₗ[ℚ] ((Pᶜ : Set σ) → ℚ) :=
      (LinearMap.funLeft ℚ ℚ (Subtype.val : (Pᶜ : Set σ) → σ)).comp Lsub.subtype
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      have hf0 : ∀ y, y ∉ P → f.1 y = 0 := by
        intro y hy
        have := congrFun hf ⟨y, hy⟩
        simpa [π, LinearMap.funLeft_apply] using this
      set S := ∑ y, f.1 y with hS
      have hfp : ∀ p ∈ P, f.1 p = S / T.ncard := by
        intro p hp
        have := f.2 p hp
        field_simp
        linarith
      have hS2 : S = ∑ y, (if y ∈ P then S / T.ncard else 0) := by
        rw [hS]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y ∈ P
        · rw [if_pos hy, hfp y hy]
        · rw [if_neg hy, hf0 y hy]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hS2
      have hcard : ((Finset.univ.filter (fun y => y ∈ P)).card : ℚ) = P.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 2
        ext y; simp
      rw [hcard] at hS2
      have hPlt : (P.ncard : ℚ) < T.ncard := by
        exact_mod_cast Set.ncard_lt_ncard hPT (Set.toFinite T)
      have hS0 : S = 0 := by
        have h1 : S * T.ncard = P.ncard * S := by
          calc S * T.ncard = (P.ncard * (S / T.ncard)) * T.ncard := by rw [← hS2]
            _ = P.ncard * S := by field_simp
        have h2 : S * (T.ncard - P.ncard) = 0 := by linarith
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · linarith
      apply Subtype.ext
      funext y
      by_cases hy : y ∈ P
      · rw [hfp y hy, hS0]; simp
      · rw [hf0 y hy]; rfl
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : Fintype.card (Pᶜ : Set σ) = N := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hN]
      have := Set.ncard_add_ncard_compl P
      omega
    omega
  -- the spans
  let W : ℕ → Submodule ℚ (σ → ℚ) := fun i =>
    Submodule.span ℚ {f | ∃ w : List α, w.length ≤ i ∧ r w = f}
  have hWmono : ∀ {i j : ℕ}, i ≤ j → W i ≤ W j := by
    intro i j hij
    apply Submodule.span_mono
    rintro f ⟨w, hw, rfl⟩
    exact ⟨w, hw.trans hij, rfl⟩
  have hmem : ∀ (w : List α) (i : ℕ), w.length ≤ i → r w ∈ W i := fun w i h =>
    Submodule.subset_span ⟨w, h, rfl⟩
  have hstep : ∀ (i : ℕ) (a : α), ∀ f ∈ W i, (Ma a).mulVec f ∈ W (i + 1) := by
    intro i a f hf
    have : Submodule.map (Ma a).mulVecLin (W i) ≤ W (i + 1) := by
      rw [Submodule.map_span_le]
      rintro f ⟨w, hw, rfl⟩
      rw [Matrix.mulVecLin_apply, ← hr_concat]
      exact hmem _ _ (by simp; omega)
    exact this ⟨f, hf, rfl⟩
  have hstab : ∀ i, W i = W (i + 1) → ∀ k, W (i + k) = W i := by
    intro i hi k
    induction k with
    | zero => rfl
    | succ k ih =>
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro f ⟨w, hw, rfl⟩
        by_cases hwl : w.length ≤ i + k
        · rw [← ih]; exact hmem w _ hwl
        · rcases List.eq_nil_or_concat' w with h0 | ⟨w', a, rfl⟩
          · simp [h0] at hwl
          · simp at hw hwl
            have h1 : r w' ∈ W i := by rw [← ih]; exact hmem w' _ (by omega)
            rw [hr_concat]
            have := hstep i a _ h1
            rw [← hi] at this
            exact this
      · exact hWmono (by omega)
  -- words of length ≤ N give vectors in Lsub
  have hgood : ∀ w : List α, w.length ≤ N → r w ∈ Lsub := by
    intro w hw p hp
    obtain ⟨hsub, hnc⟩ := hcon w hw
    rw [hr_sum]
    obtain ⟨t₀, ht₀, he⟩ := hsub hp
    have hone : r w p = 1 := by
      simp only [r]
      rw [Finset.sum_boole]
      have : (T.toFinset.filter (fun t => run A t w = p)) = {t₀} := by
        ext t
        simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨ht, htp⟩
          by_contra hne
          exact hnc (compresses_of_merge A ht ht₀ hne w (htp.trans he.symm))
        · rintro rfl; exact ⟨ht₀, he⟩
      rw [this]; simp
    rw [hone]; ring
  have hWN : W N ≤ Lsub := by
    apply Submodule.span_le.mpr
    rintro f ⟨w, hw, rfl⟩
    exact hgood w hw
  have hbad : r z ∉ Lsub := by
    intro hzL
    obtain ⟨p, hp, hpz⟩ := Set.not_subset.mp hz
    have := hzL p hp
    rw [hr_sum] at this
    have hzero : r z p = 0 := by
      simp only [r]
      apply Finset.sum_eq_zero
      intro t ht
      rw [if_neg]
      intro h
      exact hpz ⟨t, Set.mem_toFinset.mp ht, h⟩
    rw [hzero, mul_zero] at this
    linarith
  have hstrict : ∀ i, i < N → W i < W (i + 1) := by
    intro i hi
    refine lt_of_le_of_ne (hWmono (by omega)) ?_
    intro heq
    apply hbad
    have h1 := hstab i heq z.length
    have h2 : r z ∈ W (i + z.length) := hmem z _ (by omega)
    rw [h1] at h2
    exact hWN (hWmono (by omega) h2)
  have hdim : ∀ i, i ≤ N → i + 1 ≤ Module.finrank ℚ (W i) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hne : r [] ≠ 0 := by
        obtain ⟨t, ht⟩ := hP.mono hPT.subset
        intro h0
        have h1 := congrFun h0 t
        have h2 : r [] t = 1 := by
          simp only [r]
          rw [Finset.sum_eq_single t]
          · exact if_pos rfl
          · intro t' _ ht'; rw [if_neg]; exact ht'
          · intro htn; exact absurd (Set.mem_toFinset.mpr ht) htn
        rw [h2] at h1
        simp at h1
      have h1 : (ℚ ∙ r []) ≤ W 0 := by
        rw [Submodule.span_le]
        intro f hf
        rw [Set.mem_singleton_iff] at hf
        subst hf
        exact hmem [] 0 (by simp)
      have := Submodule.finrank_mono h1
      rw [finrank_span_singleton hne] at this
      omega
    | succ i ih =>
      intro hi
      have := Submodule.finrank_lt_finrank_of_lt (hstrict i (by omega))
      have := ih (by omega)
      omega
  have h1 := hdim N le_rfl
  have h2 := Submodule.finrank_mono hWN
  omega

end RT748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

/-- Shitov-type upgrade. -/
theorem shitov_upgrade (hsync : IsSynchronizing A) (u v : List α) (hr1 : 1 ≤ corank A u)
    (hn : 2 * (corank A u + 1) ≤ Nat.card σ)
    (hmin : ∀ w : List α, w.length ≤ v.length + 2 * corank A u → rank A v ≤ rank A w) :
    ∃ w : List α, corank A u + 1 ≤ corank A w ∧
      w.length ≤ u.length + v.length + 2 * corank A u := by
  classical
  have _ := Fintype.ofFinite σ
  obtain ⟨w₀, q₀, hq₀⟩ := hsync
  by_cases hcv : corank A u + 1 ≤ corank A v
  · exact ⟨v, hcv, by omega⟩
  push Not at hcv
  have hrku := rank_eq_sub' A u
  have hrkv := rank_eq_sub' A v
  have hrkv' := rank_le' A v
  have hrku' := rank_le' A u
  set S₁ : Set σ := {q | ∀ q', run A q' u = run A q u → q' = q} with hS₁
  have hS₁u : Set.InjOn (fun q => run A q u) S₁ := by
    intro s hs s' hs' he
    exact hs' s he
  have hdisj : Disjoint (image A S₁ u) (image A S₁ᶜ u) := by
    rw [Set.disjoint_left]
    rintro y ⟨s, hs, rfl⟩ ⟨q, hq, he⟩
    exact hq (by have := hs q he; rw [this]; exact hs)
  have hunion : image A Set.univ u = image A S₁ u ∪ image A S₁ᶜ u := by
    unfold image; rw [← Set.image_union, Set.union_compl_self]
  have hrank_u : rank A u = S₁.ncard + (image A S₁ᶜ u).ncard := by
    unfold rank
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    unfold image
    rw [hS₁u.ncard_image]
  have hNn2 : 2 * (image A S₁ᶜ u).ncard ≤ (S₁ᶜ).ncard := by
    have h := Finset.mul_card_image_le_card (f := fun q => run A q u) (S₁ᶜ).toFinset 2 (by
      intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      rw [Set.mem_toFinset] at hq
      have hq' : ¬ ∀ q', run A q' u = run A q u → q' = q := hq
      push Not at hq'
      obtain ⟨q', hq'e, hq'ne⟩ := hq'
      rw [Nat.succ_le_iff, Finset.one_lt_card]
      refine ⟨q, ?_, q', ?_, hq'ne.symm⟩
      · simp only [Finset.mem_filter, Set.mem_toFinset, and_true]; exact hq
      · simp only [Finset.mem_filter, Set.mem_toFinset]
        refine ⟨?_, hq'e⟩
        intro hq'S
        exact hq'ne.symm (hq'S q hq'e.symm))
    have e1 : (image A S₁ᶜ u).ncard = ((S₁ᶜ).toFinset.image (fun q => run A q u)).card := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Set.coe_toFinset]; rfl
    have e2 : (S₁ᶜ).ncard = (S₁ᶜ).toFinset.card := Set.ncard_eq_toFinset_card' _
    rw [e1, e2]; exact h
  have hS1N := Set.ncard_add_ncard_compl S₁
  have hNnonempty : 1 ≤ (image A S₁ᶜ u).ncard := by
    rcases Nat.eq_zero_or_pos (image A S₁ᶜ u).ncard with h0 | h0
    · exfalso
      have : image A S₁ᶜ u = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      have h2 : S₁ᶜ = ∅ := by unfold image at this; exact Set.image_eq_empty.mp this
      rw [h2, Set.ncard_empty] at hS1N
      omega
    · exact h0
  set T := image A Set.univ v with hT
  have hTn : T.ncard = rank A v := rfl
  have hx : ∃ x : List α, x.length ≤ 2 * corank A u ∧ ∃ s ∈ S₁, s ∉ image A T x := by
    by_cases hST : S₁ ⊆ T
    · have hss : S₁ ⊂ T := Set.ssubset_iff_subset_ne.mpr ⟨hST, fun h => by
        have : S₁.ncard = T.ncard := by rw [h]
        omega⟩
      have hS1ne : S₁.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
      have hz : ∃ z : List α, ¬ S₁ ⊆ image A T z := by
        refine ⟨w₀, fun hsub => ?_⟩
        have h1 : image A T w₀ ⊆ {q₀} := by
          rintro y ⟨p, -, rfl⟩; exact hq₀ p
        have h2 := Set.ncard_le_ncard (hsub.trans h1) (Set.toFinite _)
        rw [Set.ncard_singleton] at h2
        omega
      obtain ⟨x, hxlen, hx⟩ := avoid_or_compress A S₁ T hS1ne hss hz
      rcases hx with hx | hx
      · obtain ⟨s, hs, hsx⟩ := Set.not_subset.mp hx
        exact ⟨x, by omega, s, hs, hsx⟩
      · exfalso
        have h1 := hmin (v ++ x) (by simp; omega)
        have h2 : rank A (v ++ x) = (image A T x).ncard := by
          unfold rank; rw [image_append']
        unfold Compresses at hx
        omega
    · obtain ⟨s, hs, hsT⟩ := Set.not_subset.mp hST
      exact ⟨[], by simp, s, hs, by rw [image_nil']; exact hsT⟩
  obtain ⟨x, hxlen, s, hs, hsx⟩ := hx
  refine ⟨v ++ x ++ u, ?_, by simp; omega⟩
  have hsub : image A Set.univ (v ++ x ++ u) ⊆ image A Set.univ u \ {run A s u} := by
    rw [image_append', image_append', ← hT]
    rintro y ⟨p', hp', rfl⟩
    refine ⟨mem_image' A (Set.mem_univ _) u, ?_⟩
    intro he
    rw [Set.mem_singleton_iff] at he
    have := hs p' he
    rw [this] at hp'
    exact hsx hp'
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (image A Set.univ u \ {run A s u}).ncard = rank A u - 1 :=
    Set.ncard_sdiff_singleton_of_mem (mem_image' A (Set.mem_univ _) u)
  have h3 := rank_le' A (v ++ x ++ u)
  have h4 : rank A (v ++ x ++ u) = (image A Set.univ (v ++ x ++ u)).ncard := rfl
  unfold corank
  omega

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

omit [Finite σ] in
lemma lam_le {i : ℕ} (w : List α) (hw : i ≤ corank A w) : minCorankLength A i ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

omit [Finite σ] in
lemma lam_zero : minCorankLength A 0 = 0 :=
  Nat.eq_zero_of_le_zero (lam_le A ([] : List α) (Nat.zero_le _))

lemma sync_corank (hsync : IsSynchronizing A) :
    ∃ w : List α, corank A w = Nat.card σ - 1 := by
  obtain ⟨w₀, q₀, hq₀⟩ := hsync
  have : Nonempty σ := ⟨q₀⟩
  refine ⟨w₀, ?_⟩
  have h1 : image A Set.univ w₀ ⊆ {q₀} := by rintro y ⟨p, -, rfl⟩; exact hq₀ p
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_singleton] at h2
  have h3 := rank_pos' A w₀
  have h4 : rank A w₀ = (image A Set.univ w₀).ncard := rfl
  unfold corank
  omega

lemma lam_spec (hsync : IsSynchronizing A) {i : ℕ} (hi : i ≤ Nat.card σ - 1) :
    ∃ w : List α, w.length = minCorankLength A i ∧ i ≤ corank A w := by
  obtain ⟨w₀, hw₀⟩ := sync_corank A hsync
  have hne : ({L | ∃ w : List α, w.length = L ∧ i ≤ corank A w} : Set ℕ).Nonempty :=
    ⟨w₀.length, w₀, rfl, by omega⟩
  exact Nat.sInf_mem hne

lemma lam_mono (hsync : IsSynchronizing A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Nat.card σ - 1) :
    minCorankLength A i ≤ minCorankLength A j := by
  obtain ⟨w, hw, hc⟩ := lam_spec A hsync hj
  rw [← hw]; exact lam_le A w (hij.trans hc)

omit [Finite σ] in
lemma corank_le_of_short {i : ℕ} (w : List α) (hw : w.length < minCorankLength A (i + 1)) :
    corank A w ≤ i := by
  by_contra h
  have := lam_le A w (i := i + 1) (by omega)
  omega

lemma lam_tele (hsync : IsSynchronizing A) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ Nat.card σ - 1) :
    minCorankLength A b = minCorankLength A a + ∑ j ∈ Finset.Ico a b, gap A j := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← add_assoc, ← ih (by omega)]
    have := lam_mono A hsync (show b ≤ b + 1 by omega) hb
    unfold gap
    omega

omit [Finite σ] in
lemma rho_le : firstLongGap A ≤ Nat.card σ / 2 :=
  Nat.sInf_le (Set.mem_union_right _ rfl)

omit [Finite σ] in
lemma rho_spec (h : firstLongGap A < Nat.card σ / 2) : Nat.card σ < gap A (firstLongGap A) := by
  have hne : ({i | i < Nat.card σ / 2 ∧ Nat.card σ < gap A i} ∪ {Nat.card σ / 2} : Set ℕ).Nonempty :=
    ⟨Nat.card σ / 2, Set.mem_union_right _ rfl⟩
  rcases Nat.sInf_mem hne with h1 | h1
  · exact h1.2
  · exfalso
    have : firstLongGap A = Nat.card σ / 2 := h1
    omega

omit [Finite σ] in
lemma gap_le_of_lt_rho {j : ℕ} (hj : j < firstLongGap A) : gap A j ≤ Nat.card σ := by
  by_contra hc
  have := rho_le A
  have : firstLongGap A ≤ j := Nat.sInf_le (Set.mem_union_left _ ⟨by omega, by omega⟩)
  omega

lemma noninj_letter (hsync : IsSynchronizing A) (hn : 2 ≤ Nat.card σ) :
    ∃ a : α, 1 ≤ corank A [a] := by
  by_cases hinj : ∀ a : α, Function.Injective (fun q => A q a)
  · exfalso
    obtain ⟨w₀, q₀, hq₀⟩ := hsync
    have hrun : ∀ w : List α, Function.Injective (fun q => run A q w) := by
      intro w
      induction w with
      | nil => intro p q h; exact h
      | cons a w ih => intro p q h; exact hinj a (ih h)
    have h1 : image A Set.univ w₀ ⊆ {q₀} := by rintro y ⟨p, -, rfl⟩; exact hq₀ p
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_singleton] at h2
    have h3 : (image A Set.univ w₀).ncard = Nat.card σ := by
      unfold image
      rw [((hrun w₀).injOn).ncard_image, Set.ncard_univ]
    omega
  · push Not at hinj
    obtain ⟨a, ha⟩ := hinj
    unfold Function.Injective at ha
    push Not at ha
    obtain ⟨p, q, hpq, hne⟩ := ha
    refine ⟨a, ?_⟩
    have hc := compresses_of_merge A (Set.mem_univ p) (Set.mem_univ q) hne [a] hpq
    unfold Compresses at hc
    rw [Set.ncard_univ] at hc
    unfold corank rank
    omega

lemma rho_pos (hsync : IsSynchronizing A) (h : firstLongGap A < Nat.card σ / 2) :
    1 ≤ firstLongGap A := by
  by_contra h0
  have h0' : firstLongGap A = 0 := by omega
  have hs := rho_spec A h
  rw [h0'] at hs
  obtain ⟨a, ha⟩ := noninj_letter A hsync (by omega)
  have h1 := lam_le A [a] ha
  unfold gap at hs
  rw [lam_zero, zero_add] at hs
  simp at h1
  omega

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

theorem gap_upgrade (hsync : IsSynchronizing A) (hρ : firstLongGap A < Nat.card σ / 2)
    (m : ℕ) (hm : m ≤ firstLongGap A) (u : List α) (hr1 : 1 ≤ corank A u)
    (hrH : corank A u < Nat.card σ / 2) :
    ∃ w : List α, corank A u < corank A w ∧
      w.length ≤ u.length + 2 * corank A u + minCorankLength A m +
        ∑ j ∈ (Finset.Ico m (firstLongGap A)).filter (fun j => (gap A j + 1) / 2 ≤ corank A u),
          2 * ((gap A j + 1) / 2) := by
  classical
  have hn2 : 2 ≤ Nat.card σ := by omega
  have hH : Nat.card σ / 2 ≤ Nat.card σ - 1 := by omega
  have hgρ := rho_spec A hρ
  have hex : ∃ i, m ≤ i ∧ 2 * corank A u < gap A i :=
    ⟨firstLongGap A, hm, by omega⟩
  have hi₀spec := Nat.find_spec hex
  have hi₀le : Nat.find hex ≤ firstLongGap A := Nat.find_min' hex ⟨hm, by omega⟩
  have hbelow : ∀ j, m ≤ j → j < Nat.find hex → gap A j ≤ 2 * corank A u := by
    intro j hmj hj
    have := Nat.find_min hex hj
    push Not at this
    exact this hmj
  generalize Nat.find hex = i₀ at hi₀spec hi₀le hbelow
  obtain ⟨vs, hvslen, hvsc⟩ := lam_spec A hsync (i := i₀) (by omega)
  have htele1 := lam_tele A hsync (a := i₀) (b := i₀ + 1) (by omega) (by omega)
  rw [Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add] at htele1
  have hmin : ∀ w : List α, w.length ≤ vs.length + 2 * corank A u → rank A vs ≤ rank A w := by
    intro w hw
    have h1 := corank_le_of_short A (i := i₀) w (by omega)
    rw [rank_eq_sub' A vs, rank_eq_sub' A w]
    omega
  obtain ⟨w, hw1, hw2⟩ := shitov_upgrade A hsync u vs hr1 (by omega) hmin
  refine ⟨w, by omega, ?_⟩
  have htele2 := lam_tele A hsync (a := m) (b := i₀) hi₀spec.1 (by omega)
  have hsum1 : ∑ j ∈ Finset.Ico m i₀, gap A j ≤ ∑ j ∈ Finset.Ico m i₀, 2 * ((gap A j + 1) / 2) :=
    Finset.sum_le_sum (fun j _ => by omega)
  have hsum2 : ∑ j ∈ Finset.Ico m i₀, 2 * ((gap A j + 1) / 2) ≤
      ∑ j ∈ (Finset.Ico m (firstLongGap A)).filter (fun j => (gap A j + 1) / 2 ≤ corank A u),
        2 * ((gap A j + 1) / 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      have := hbelow j hj.1 hj.2
      exact ⟨⟨hj.1, by omega⟩, by omega⟩
    · intros; exact Nat.zero_le _
  omega

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} (A : σ → α → σ)

lemma iterate_up_aux (H : ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (a : ℕ)
    (step : ∀ u : List α, a ≤ corank A u → corank A u < H →
      ∃ w : List α, corank A u < corank A w ∧ (w.length : ℝ) ≤ u.length + f (corank A u)) :
    ∀ (k : ℕ) (u : List α), a ≤ corank A u → H - corank A u ≤ k →
      ∃ w : List α, H ≤ corank A w ∧
        (w.length : ℝ) ≤ u.length + ∑ r ∈ Finset.Ico (corank A u) H, f r := by
  intro k
  induction k with
  | zero =>
    intro u ha hk
    refine ⟨u, by omega, ?_⟩
    have : Finset.Ico (corank A u) H = ∅ := Finset.Ico_eq_empty (by omega)
    rw [this, Finset.sum_empty, add_zero]
  | succ k ih =>
    intro u ha hk
    by_cases hH : H ≤ corank A u
    · refine ⟨u, hH, ?_⟩
      have : Finset.Ico (corank A u) H = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty, add_zero]
    · obtain ⟨w₁, hw₁c, hw₁l⟩ := step u ha (by omega)
      obtain ⟨w, hwc, hwl⟩ := ih w₁ (by omega) (by omega)
      refine ⟨w, hwc, ?_⟩
      have h1 : ∑ r ∈ Finset.Ico (corank A w₁) H, f r ≤
          ∑ r ∈ Finset.Ico (corank A u + 1) H, f r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Ico_subset_Ico_left (by omega)
        · intros; exact hf _
      have h2 : ∑ r ∈ Finset.Ico (corank A u) H, f r =
          f (corank A u) + ∑ r ∈ Finset.Ico (corank A u + 1) H, f r :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [h2]
      linarith

lemma iterate_up (H : ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (a : ℕ)
    (step : ∀ u : List α, a ≤ corank A u → corank A u < H →
      ∃ w : List α, corank A u < corank A w ∧ (w.length : ℝ) ≤ u.length + f (corank A u))
    (u : List α) (hu : a ≤ corank A u) :
    ∃ w : List α, H ≤ corank A w ∧ (w.length : ℝ) ≤ u.length + ∑ r ∈ Finset.Ico a H, f r := by
  obtain ⟨w, hw1, hw2⟩ := iterate_up_aux A H f hf a step _ u hu le_rfl
  refine ⟨w, hw1, hw2.trans ?_⟩
  have : ∑ r ∈ Finset.Ico (corank A u) H, f r ≤ ∑ r ∈ Finset.Ico a H, f r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico_left hu
    · intros; exact hf _
  linarith

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

lemma W_nonneg {x : ℝ} (hx : x ≤ 1 / 2) : 0 ≤ gapWeight x := by
  unfold gapWeight
  split_ifs with h
  · norm_num
  · push Not at h; nlinarith

lemma W_bound (n ρ i : ℕ) (hρ1 : 1 ≤ ρ) (hρH : ρ < n / 2) :
    ((2 * i * (n / 2 - max ρ i) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 * gapWeight ((ρ : ℝ) / n) := by
  have hn : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hH2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  have hHR : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast hH2
  have hρR : (ρ : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hρH
  have hρ1R : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hx : (ρ : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnR]; linarith
  by_cases hiH : n / 2 ≤ max ρ i
  · have : n / 2 - max ρ i = 0 := by omega
    rw [this, mul_zero, Nat.cast_zero]
    have := W_nonneg hx
    positivity
  · push Not at hiH
    set H := n / 2 with hHdef
    rcases le_total ρ i with h | h
    · rw [max_eq_right h]
      have hiH' : i < H := by rwa [max_eq_right h] at hiH
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hiH'.le]
      have hiR : (i : ℝ) < H := by exact_mod_cast hiH'
      have hρiR : (ρ : ℝ) ≤ i := by exact_mod_cast h
      push_cast
      unfold gapWeight
      split_ifs with hw
      · nlinarith [sq_nonneg ((H : ℝ) - 2 * i)]
      · push Not at hw
        rw [lt_div_iff₀ hnR] at hw
        have e : 2 * (n : ℝ) ^ 2 * (ρ / n * (1 / 2 - ρ / n)) = ρ * n - 2 * ρ ^ 2 := by
          field_simp
        rw [e]
        nlinarith [mul_nonneg (sub_nonneg.mpr hρiR) (by linarith : (0 : ℝ) ≤ i + ρ - H)]
    · rw [max_eq_left h]
      have hρH' : ρ < H := hρH
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hρH'.le]
      have hiρR : (i : ℝ) ≤ ρ := by exact_mod_cast h
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      unfold gapWeight
      split_ifs with hw
      · nlinarith [sq_nonneg ((H : ℝ) - 2 * ρ), mul_le_mul_of_nonneg_right hiρR
          (by linarith : (0 : ℝ) ≤ H - ρ)]
      · push Not at hw
        have e : 2 * (n : ℝ) ^ 2 * (ρ / n * (1 / 2 - ρ / n)) = ρ * n - 2 * ρ ^ 2 := by
          field_simp
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_right hiρR (by linarith : (0 : ℝ) ≤ H - ρ)]

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

theorem cheap_gap_prefix (hsync : IsSynchronizing A) (hρ : firstLongGap A < Nat.card σ / 2)
    (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ) :
    ∃ w : List α, Nat.card σ / 2 ≤ corank A w ∧
      (w.length : ℝ) ≤ 2 * max ((firstLongGap A : ℝ) - corank A v) 0 * (Nat.card σ : ℝ) ^ 2
          * gapWeight ((firstLongGap A : ℝ) / Nat.card σ)
        + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by
  classical
  have hn2 : 2 ≤ Nat.card σ := by omega
  have hρ1 := rho_pos A hsync hρ
  set n := Nat.card σ with hn
  set ρ := firstLongGap A with hρdef
  set C := corank A v with hC
  set H := n / 2 with hH
  set m₀ := min C ρ with hm₀
  set S := Finset.Ico m₀ ρ with hS
  -- phase 1
  have hph1 : ∃ u₀ : List α, ρ ≤ corank A u₀ ∧ u₀.length ≤ ℓ + (ρ - C) * n := by
    by_cases hCρ : ρ ≤ C
    · exact ⟨v, hCρ, by omega⟩
    · push Not at hCρ
      obtain ⟨u₀, hu₀l, hu₀c⟩ := lam_spec A hsync (i := ρ) (by omega)
      refine ⟨u₀, hu₀c, ?_⟩
      have h1 := lam_tele A hsync (a := C) (b := ρ) hCρ.le (by omega)
      have h2 : minCorankLength A C ≤ v.length := lam_le A v le_rfl
      have h3 : ∑ j ∈ Finset.Ico C ρ, gap A j ≤ ∑ j ∈ Finset.Ico C ρ, n :=
        Finset.sum_le_sum (fun j hj => gap_le_of_lt_rho A (Finset.mem_Ico.mp hj).2)
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h3
      rw [hu₀l, h1]
      nlinarith
  obtain ⟨u₀, hu₀c, hu₀l⟩ := hph1
  -- step
  let cost : ℕ → ℕ := fun r =>
    ℓ + 2 * r + ∑ j ∈ S.filter (fun j => (gap A j + 1) / 2 ≤ r), 2 * ((gap A j + 1) / 2)
  have hstep : ∀ u : List α, ρ ≤ corank A u → corank A u < H →
      ∃ w : List α, corank A u < corank A w ∧
        (w.length : ℝ) ≤ u.length + ((cost (corank A u) : ℕ) : ℝ) := by
    intro u hu1 hu2
    obtain ⟨w, hw1, hw2⟩ := gap_upgrade A hsync hρ m₀ (min_le_right _ _) u (by omega) hu2
    rw [← hρdef, ← hS] at hw2
    refine ⟨w, hw1, ?_⟩
    have h1 : minCorankLength A m₀ ≤ ℓ := (lam_le A v (min_le_left _ _)).trans hv
    have h2 : w.length ≤ u.length + cost (corank A u) := by
      simp only [cost]; omega
    exact_mod_cast h2
  obtain ⟨w, hwc, hwl⟩ := iterate_up A H (fun r => ((cost r : ℕ) : ℝ))
    (fun r => Nat.cast_nonneg _) ρ hstep u₀ hu₀c
  refine ⟨w, hwc, hwl.trans ?_⟩
  -- bound the sum
  have hsplit : ∑ r ∈ Finset.Ico ρ H, cost r =
      (H - ρ) * ℓ + ∑ r ∈ Finset.Ico ρ H, 2 * r +
        ∑ j ∈ S, 2 * ((gap A j + 1) / 2) * (H - max ρ ((gap A j + 1) / 2)) := by
    simp only [cost]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      smul_eq_mul]
    congr 1
    rw [Finset.sum_comm' (t' := S) (s' := fun j => (Finset.Ico ρ H).filter
      (fun r => (gap A j + 1) / 2 ≤ r))]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_const, smul_eq_mul, Finset.Ico_filter_le, Nat.card_Ico, mul_comm]
    · intro r j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      tauto
  have hsq : ∑ r ∈ Finset.Ico ρ H, 2 * r ≤ (H - ρ) * (2 * H) := by
    have := Finset.sum_le_card_nsmul (Finset.Ico ρ H) (fun r => 2 * r) (2 * H)
      (fun r hr => by rw [Finset.mem_Ico] at hr; omega)
    rwa [Nat.card_Ico, smul_eq_mul] at this
  have hWj : ∀ j ∈ S, ((2 * ((gap A j + 1) / 2) * (H - max ρ ((gap A j + 1) / 2)) : ℕ) : ℝ) ≤
      2 * (n : ℝ) ^ 2 * gapWeight ((ρ : ℝ) / n) := fun j _ => W_bound n ρ _ hρ1 hρ
  have hWsum : ((∑ j ∈ S, 2 * ((gap A j + 1) / 2) * (H - max ρ ((gap A j + 1) / 2)) : ℕ) : ℝ) ≤
      (S.card : ℝ) * (2 * (n : ℝ) ^ 2 * gapWeight ((ρ : ℝ) / n)) := by
    push_cast
    have := Finset.sum_le_card_nsmul S _ _ hWj
    rw [nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hScard : (S.card : ℝ) = max ((ρ : ℝ) - C) 0 := by
    rw [hS, Nat.card_Ico]
    rcases le_total C ρ with h | h
    · rw [hm₀, min_eq_left h, Nat.cast_sub h, max_eq_left (by
        have : (C : ℝ) ≤ ρ := by exact_mod_cast h
        linarith)]
    · rw [hm₀, min_eq_right h, Nat.sub_self, Nat.cast_zero, max_eq_right (by
        have : (ρ : ℝ) ≤ C := by exact_mod_cast h
        linarith)]
  -- natural number part
  have hHn : H * 2 ≤ n := Nat.div_mul_le_self n 2
  have hnat : ℓ + (ρ - C) * n + (H - ρ) * ℓ + (H - ρ) * (2 * H) ≤ n * ℓ + 3 * n ^ 2 := by
    have e1 : ℓ + (H - ρ) * ℓ ≤ n * ℓ := by
      have : 1 + (H - ρ) ≤ n := by omega
      nlinarith
    have e2 : (ρ - C) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    have e3 : (H - ρ) * (2 * H) ≤ 2 * n * n := by
      have : H - ρ ≤ n := by omega
      have : 2 * H ≤ 2 * n := by omega
      calc (H - ρ) * (2 * H) ≤ n * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * n * n := by ring
    nlinarith
  have hnatR : ((ℓ + (ρ - C) * n + (H - ρ) * ℓ + (H - ρ) * (2 * H) : ℕ) : ℝ) ≤
      (n : ℝ) * ℓ + 3 * (n : ℝ) ^ 2 := by exact_mod_cast hnat
  have hsumR : ((∑ r ∈ Finset.Ico ρ H, cost r : ℕ) : ℝ) ≤
      (((H - ρ) * ℓ + (H - ρ) * (2 * H) : ℕ) : ℝ) +
        ((∑ j ∈ S, 2 * ((gap A j + 1) / 2) * (H - max ρ ((gap A j + 1) / 2)) : ℕ) : ℝ) := by
    rw [hsplit]
    push_cast
    have : ((∑ r ∈ Finset.Ico ρ H, 2 * r : ℕ) : ℝ) ≤ (((H - ρ) * (2 * H) : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast at this
    linarith
  have hu₀R : (u₀.length : ℝ) ≤ ((ℓ + (ρ - C) * n : ℕ) : ℝ) := by exact_mod_cast hu₀l
  have hcastsum : (∑ r ∈ Finset.Ico ρ H, ((cost r : ℕ) : ℝ)) =
      ((∑ r ∈ Finset.Ico ρ H, cost r : ℕ) : ℝ) := by push_cast; rfl
  rw [hcastsum]
  push_cast at hnatR hsumR hu₀R hWsum ⊢
  rw [hScard] at hWsum
  nlinarith

end RT748

open SyncPrefix.Huffman ResetThreshold748

open RT748 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ) :
    ∃ w : List α, Nat.card σ / 2 ≤ corank A w ∧
      (w.length : ℝ) ≤ 2 * max ((firstLongGap A : ℝ) - corank A v) 0 * (Nat.card σ : ℝ) ^ 2
          * gapWeight ((firstLongGap A : ℝ) / Nat.card σ)
        + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 :=
  cheap_gap_prefix A hsync hρ v ℓ hv
