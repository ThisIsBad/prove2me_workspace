import Mathlib
import Definitions.Def_ResetThreshold748_CompressionCap
import Definitions.Def_ResetThreshold748_Gaps
import Definitions.Def_ResetThreshold748_Scalars
import Definitions.Def_ResetThreshold748_Words
import Definitions.Def_SyncPrefix_Huffman_Automata
import Theorems.Thm_ResetThreshold748_lemma_7_1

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

lemma regroup {D : ℕ} (a : Fin D → ℝ) (x y : ℝ) :
    (∑ k, a k * x ^ (k : ℕ)) * (∑ l, a l * y ^ (l : ℕ)) =
      ∑ p : {p : Fin D × Fin D // p.1 ≤ p.2},
        a p.1.1 * a p.1.2 * (x ^ (p.1.1 : ℕ) * y ^ (p.1.2 : ℕ) +
          if p.1.1 < p.1.2 then x ^ (p.1.2 : ℕ) * y ^ (p.1.1 : ℕ) else 0) := by
  classical
  let F : Fin D × Fin D → ℝ := fun p => a p.1 * x ^ (p.1 : ℕ) * (a p.2 * y ^ (p.2 : ℕ))
  have h1 : (∑ k, a k * x ^ (k : ℕ)) * (∑ l, a l * y ^ (l : ℕ)) = ∑ p : Fin D × Fin D, F p := by
    rw [Finset.sum_mul_sum]
    exact (Fintype.sum_prod_type' (fun i j => a i * x ^ (i : ℕ) * (a j * y ^ (j : ℕ)))).symm
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin D × Fin D => p.1 ≤ p.2)]
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => ¬ p.1 ≤ p.2), F p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 < p.2), F p.swap := by
    apply Finset.sum_equiv (Equiv.prodComm (Fin D) (Fin D))
    · intro p; simp
    · intro p _; rfl
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 < p.2), F p.swap =
      ∑ p ∈ Finset.univ.filter (fun p : Fin D × Fin D => p.1 ≤ p.2),
        (if p.1 < p.2 then F p.swap else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h1 : p.1 ≤ p.2 <;> by_cases h2 : p.1 < p.2
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd h2.le h1
    · simp [h1, h2]
  rw [h2, h3, ← Finset.sum_add_distrib]
  have h4 : ∀ p : Fin D × Fin D, (F p + if p.1 < p.2 then F p.swap else 0) =
      a p.1 * a p.2 * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) +
        if p.1 < p.2 then x ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) else 0) := by
    intro p; simp only [F, Prod.fst_swap, Prod.snd_swap]; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun p _ => h4 p)]
  exact Finset.sum_subtype _ (by intro p; simp) (fun p : Fin D × Fin D => a p.1 * a p.2 *
    (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) + if p.1 < p.2 then x ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) else 0))

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

/-- Frankl–Pin bound. -/
theorem frankl_pin (hsync : IsSynchronizing A) (T : Set σ) (hT : 2 ≤ T.ncard) :
    ∃ w : List α, w.length ≤ (Nat.card σ - T.ncard + 2).choose 2 ∧ Compresses A w T := by
  classical
  have _ := Fintype.ofFinite σ
  obtain ⟨w₀, q₀, hq₀⟩ := hsync
  have hex : ∃ m, ∃ w : List α, w.length = m ∧ Compresses A w T := ⟨w₀.length, w₀, rfl, by
    unfold Compresses
    have h1 : image A T w₀ ⊆ {q₀} := by rintro y ⟨p, -, rfl⟩; exact hq₀ p
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_singleton] at h2; omega⟩
  obtain ⟨w, hwlen, hwc⟩ := Nat.find_spec hex
  have hmin : ∀ w' : List α, w'.length < Nat.find hex → ¬ Compresses A w' T :=
    fun w' h hc => Nat.find_min hex h ⟨w', rfl, hc⟩
  generalize Nat.find hex = m at hwlen hmin
  refine ⟨w, ?_, hwc⟩
  rw [hwlen]
  obtain ⟨p, hp, q, hq, hpq, hpqw⟩ := exists_merge_of_compresses A hwc
  set d := Nat.card σ - T.ncard with hd
  let P : ℕ → Set σ := fun i => image A T (w.take i)
  let xs : ℕ → σ := fun i => run A p (w.take i)
  let ys : ℕ → σ := fun i => run A q (w.take i)
  have hxP : ∀ i, xs i ∈ P i := fun i => mem_image' A hp _
  have hyP : ∀ i, ys i ∈ P i := fun i => mem_image' A hq _
  have hPcard : ∀ i, i < m → (P i).ncard = T.ncard := by
    intro i hi
    have h1 := ncard_image_le' A T (w.take i)
    have h2 := hmin (w.take i) (by simp; omega)
    unfold Compresses at h2
    show (image A T (w.take i)).ncard = T.ncard
    omega
  have hBcard : ∀ i, i < m → (P i)ᶜ.ncard = d := by
    intro i hi
    have := Set.ncard_add_ncard_compl (P i)
    have := hPcard i hi
    omega
  have hcross : ∀ i j, i < j → j < m → xs j ∈ (P i)ᶜ ∨ ys j ∈ (P i)ᶜ := by
    intro i j hij hjm
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    simp only [Set.mem_compl_iff, not_not] at hx hy
    obtain ⟨p', hp', hp'e⟩ := hx
    obtain ⟨q', hq', hq'e⟩ := hy
    have hp'e : run A p' (w.take i) = xs j := hp'e
    have hq'e : run A q' (w.take i) = ys j := hq'e
    by_cases hpq' : p' = q'
    · subst hpq'
      apply hmin (w.take j) (by simp; omega)
      apply compresses_of_merge A hp hq hpq (w.take j)
      exact hp'e.symm.trans hq'e
    · apply hmin (w.take i ++ w.drop j) (by simp; omega)
      apply compresses_of_merge A hp' hq' hpq'
      rw [run_append', run_append', hp'e, hq'e]
      show run A (run A p (w.take j)) (w.drop j) = run A (run A q (w.take j)) (w.drop j)
      rw [← run_append', ← run_append', List.take_append_drop]
      exact hpqw
  -- polynomial part
  let e := Finite.equivFin σ
  let ι : σ → ℝ := fun s => ((e s : ℕ) : ℝ)
  have hι : Function.Injective ι := by
    intro a b h
    apply e.injective
    apply Fin.ext
    have h' : ((e a : ℕ) : ℝ) = ((e b : ℕ) : ℝ) := h
    exact_mod_cast h'
  let G : ℕ → Polynomial ℝ := fun i =>
    ∏ b ∈ (P i)ᶜ.toFinset, (Polynomial.C (ι b) - Polynomial.X)
  have hGeval : ∀ i z, (G i).eval z = ∏ b ∈ (P i)ᶜ.toFinset, (ι b - z) := by
    intro i z; simp [G, Polynomial.eval_prod]
  have hGdeg : ∀ i, i < m → (G i).natDegree < d + 1 := by
    intro i hi
    have h1 : (G i).natDegree ≤ ∑ b ∈ (P i)ᶜ.toFinset,
        (Polynomial.C (ι b) - Polynomial.X).natDegree := Polynomial.natDegree_prod_le _ _
    have h2 : ∀ b, (Polynomial.C (ι b) - Polynomial.X).natDegree ≤ 1 := fun b =>
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h3 : ∑ b ∈ (P i)ᶜ.toFinset, (Polynomial.C (ι b) - Polynomial.X).natDegree ≤
        (P i)ᶜ.toFinset.card := by
      calc _ ≤ ∑ b ∈ (P i)ᶜ.toFinset, 1 := Finset.sum_le_sum (fun b _ => h2 b)
        _ = _ := by simp
    have h4 : (P i)ᶜ.toFinset.card = d := by
      rw [← Set.ncard_eq_toFinset_card']; exact hBcard i hi
    omega
  let a : ℕ → Fin (d + 1) → ℝ := fun i k => (G i).coeff k
  have hGsum : ∀ i, i < m → ∀ z, (G i).eval z = ∑ k : Fin (d + 1), a i k * z ^ (k : ℕ) := by
    intro i hi z
    rw [Polynomial.eval_eq_sum_range' (hGdeg i hi), Finset.sum_range]
  let Mx : Matrix (Fin m) (Fin m) ℝ := fun i j =>
    (G i).eval (ι (xs j)) * (G i).eval (ι (ys j))
  let I := {p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2}
  let Cm : Matrix (Fin m) I ℝ := fun i p => a i p.1.1 * a i p.1.2
  let Φ : Matrix I (Fin m) ℝ := fun p j =>
    ι (xs j) ^ (p.1.1 : ℕ) * ι (ys j) ^ (p.1.2 : ℕ) +
      if p.1.1 < p.1.2 then ι (xs j) ^ (p.1.2 : ℕ) * ι (ys j) ^ (p.1.1 : ℕ) else 0
  have hfact : Mx = Cm * Φ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Mx, Cm, Φ]
    rw [hGsum i i.2, hGsum i i.2, regroup]
  have hlow : Mx.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    simp only [Mx]
    rcases hcross i j hij' j.2 with h | h
    · rw [hGeval]
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (Set.mem_toFinset.mpr h)
      ring
    · rw [hGeval (↑i) (ι (ys j))]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Set.mem_toFinset.mpr h)
      ring
  have hdiag : ∀ i, Mx i i ≠ 0 := by
    intro i
    simp only [Mx]
    rw [hGeval, hGeval]
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro b hb h0
      rw [Set.mem_toFinset] at hb
      have := hι (sub_eq_zero.mp h0)
      exact hb (this ▸ hxP i)
    · apply Finset.prod_ne_zero_iff.mpr
      intro b hb h0
      rw [Set.mem_toFinset] at hb
      have := hι (sub_eq_zero.mp h0)
      exact hb (this ▸ hyP i)
  have hdet : Mx.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hrank : Mx.rank = m := by
    have := Matrix.rank_of_isUnit Mx ((Matrix.isUnit_iff_isUnit_det Mx).mpr (Ne.isUnit hdet))
    simpa using this
  have h1 : Mx.rank ≤ Fintype.card I := by
    rw [hfact]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  have h2 : Fintype.card I ≤ (d + 2).choose 2 := by
    have := Fintype.card_le_of_injective (fun p : I => s(p.1.1, p.1.2)) (by
      intro p q h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · have hp : p.1.1 ≤ p.1.2 := p.2
        have hq : q.1.1 ≤ q.1.2 := q.2
        apply Subtype.ext; apply Prod.ext
        · exact le_antisymm (hp.trans_eq h2) (hq.trans_eq h1.symm)
        · exact le_antisymm (h2.trans_le hq) (h1.symm.trans_le hp))
    rw [Sym2.card, Fintype.card_fin] at this
    exact this
  omega

lemma choose_two_mul (k : ℕ) : 2 * (k + 1).choose 2 = (k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

lemma choose_three_mul (k : ℕ) : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.choose_succ_succ, mul_add, ih]
    have := choose_two_mul (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring] at this
    nlinarith

lemma hockey (C : ℕ) : ∀ N, C ≤ N →
    ∑ r ∈ Finset.Ico C N, (r + 2).choose 2 + (C + 2).choose 3 = (N + 2).choose 3 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hCN ih =>
    rw [Finset.sum_Ico_succ_top hCN, add_right_comm, ih,
      show N + 1 + 2 = (N + 2) + 1 by ring, Nat.choose_succ_succ (N + 2) 2]
    ring

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

lemma pf_step (hsync : IsSynchronizing A) (u : List α) (h : corank A u + 2 ≤ Nat.card σ) :
    ∃ z : List α, z.length ≤ (corank A u + 2).choose 2 ∧ corank A u < corank A (u ++ z) := by
  have hrk := rank_le' A u
  have hT : 2 ≤ (image A Set.univ u).ncard := by
    unfold corank rank at h; omega
  obtain ⟨z, hz, hc⟩ := frankl_pin A hsync (image A Set.univ u) hT
  refine ⟨z, ?_, ?_⟩
  · have : Nat.card σ - (image A Set.univ u).ncard = corank A u := rfl
    rw [this] at hz; exact hz
  · unfold Compresses at hc
    have h2 : rank A (u ++ z) = (image A (image A Set.univ u) z).ncard := by
      unfold rank; rw [image_append']
    have h3 : rank A u = (image A Set.univ u).ncard := rfl
    unfold corank
    omega

lemma pf_sync (hsync : IsSynchronizing A) : ∀ (k : ℕ) (u : List α) (C : ℕ), C ≤ corank A u →
    Nat.card σ - 1 - C ≤ k →
    ∃ z : List α, z.length ≤ ∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 ∧
      IsSyncWord A (u ++ z) := by
  have : Nonempty σ := by obtain ⟨w0, q0, -⟩ := hsync; exact ⟨q0⟩
  have base : ∀ (u : List α) (C : ℕ), C ≤ corank A u → Nat.card σ - 1 ≤ C →
      ∃ z : List α, z.length ≤ ∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 ∧
        IsSyncWord A (u ++ z) := by
    intro u C hC hC2
    refine ⟨[], by simp, ?_⟩
    have h1 := rank_pos' A u
    have h0 := rank_le' A u
    have h2 : rank A u = 1 := by unfold corank at hC; omega
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h2
    refine ⟨q, fun q' => ?_⟩
    rw [List.append_nil]
    have : run A q' u ∈ image A Set.univ u := mem_image' A (Set.mem_univ _) u
    rw [hq] at this
    exact this
  intro k
  induction k with
  | zero => intro u C hC hk; exact base u C hC (by omega)
  | succ k ih =>
    intro u C hC hk
    by_cases hC2 : Nat.card σ - 1 ≤ C
    · exact base u C hC hC2
    · have hz1 : ∃ z₁ : List α, z₁.length ≤ (C + 2).choose 2 ∧ C + 1 ≤ corank A (u ++ z₁) := by
        by_cases hc : C + 1 ≤ corank A u
        · exact ⟨[], by simp, by simpa using hc⟩
        · have hce : corank A u = C := by omega
          obtain ⟨z₁, hz₁, hc₁⟩ := pf_step A hsync u (by omega)
          exact ⟨z₁, hce ▸ hz₁, by omega⟩
      obtain ⟨z₁, hz₁, hc₁⟩ := hz1
      obtain ⟨z₂, hz₂, hs₂⟩ := ih (u ++ z₁) (C + 1) hc₁ (by omega)
      refine ⟨z₁ ++ z₂, ?_, by rw [← List.append_assoc]; exact hs₂⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : C < Nat.card σ - 1), List.length_append]
      omega

lemma pf_real (n C : ℕ) (hC : C < n) :
    ((∑ r ∈ Finset.Ico C (n - 1), (r + 2).choose 2 : ℕ) : ℝ)
        = ((n + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ) ∧
      ((n + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ) ≤ ((n : ℝ) ^ 3 - (C : ℝ) ^ 3) / 6 := by
  have h1 := hockey C (n - 1) (by omega)
  have hn : n - 1 + 2 = n + 1 := by omega
  rw [hn] at h1
  constructor
  · have h2 : ((∑ r ∈ Finset.Ico C (n - 1), (r + 2).choose 2 + (C + 2).choose 3 : ℕ) : ℝ) =
        ((n + 1).choose 3 : ℝ) := by rw [h1]
    push_cast at h2 ⊢
    linarith
  · have h3 := choose_three_mul (n - 1)
    rw [hn, show n - 1 + 1 = n by omega] at h3
    have h4 := choose_three_mul C
    have h3' : (6 : ℝ) * ((n + 1).choose 3 : ℝ) = ((n : ℝ) + 1) * n * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h3
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n)] at this
      push_cast at this
      linarith
    have h4' : (6 : ℝ) * ((C + 2).choose 3 : ℝ) = ((C : ℝ) + 2) * (C + 1) * C := by
      have := congrArg (Nat.cast (R := ℝ)) h4
      push_cast at this
      linarith
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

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

namespace RT748

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

lemma corank_up_of_compress (u z : List α) (hc : Compresses A z (image A Set.univ u)) :
    corank A u < corank A (u ++ z) := by
  unfold Compresses at hc
  have h1 := rank_le' A u
  have h2 : rank A (u ++ z) = (image A (image A Set.univ u) z).ncard := by
    unfold rank; rw [image_append']
  have h3 : rank A u = (image A Set.univ u).ncard := rfl
  unfold corank
  omega

/-- one compression step using either the cap or Pin–Frankl. -/
lemma cap_step (hsync : IsSynchronizing A) (v : List α) (ε U : ℝ)
    (hcap : HasCompressionCap A v ε U) (u : List α) (hu : corank A u + 2 ≤ Nat.card σ) :
    ∃ w : List α, corank A u < corank A w ∧ (w.length : ℝ) ≤ u.length +
      (if ((Nat.card σ : ℝ) - corank A v) / 2 + ε * Nat.card σ ≤
          (Nat.card σ : ℝ) - corank A u
       then min ((corank A v : ℝ) ^ 2 + U) (((corank A u + 2).choose 2 : ℕ) : ℝ)
       else (((corank A u + 2).choose 2 : ℕ) : ℝ)) := by
  obtain ⟨z, hz, hzc⟩ := pf_step A hsync u hu
  have hzR : ((u ++ z).length : ℝ) ≤ u.length + (((corank A u + 2).choose 2 : ℕ) : ℝ) := by
    rw [List.length_append]; push_cast
    have : (z.length : ℝ) ≤ (((corank A u + 2).choose 2 : ℕ) : ℝ) := by exact_mod_cast hz
    linarith
  split_ifs with hc
  · have hrk := rank_le' A u
    have hT : 2 ≤ (image A Set.univ u).ncard := by unfold corank rank at hu; omega
    have hTR : ((Nat.card σ : ℝ) - corank A v) / 2 + ε * Nat.card σ ≤
        ((image A Set.univ u).ncard : ℝ) := by
      have : ((image A Set.univ u).ncard : ℝ) = (Nat.card σ : ℝ) - corank A u := by
        have e : (image A Set.univ u).ncard = Nat.card σ - corank A u := by
          unfold corank rank; unfold rank at hrk; omega
        rw [e, Nat.cast_sub (by unfold corank; omega)]
      rw [this]; exact hc
    obtain ⟨w', hw'l, hw'c⟩ := hcap _ hT hTR
    rcases min_choice ((corank A v : ℝ) ^ 2 + U) (((corank A u + 2).choose 2 : ℕ) : ℝ) with h | h
    · rw [h]
      refine ⟨u ++ w', corank_up_of_compress A u w' hw'c, ?_⟩
      rw [List.length_append]; push_cast; linarith
    · rw [h]; exact ⟨u ++ z, hzc, hzR⟩
  · exact ⟨u ++ z, hzc, hzR⟩

lemma phase1 (hsync : IsSynchronizing A) (hρ : firstLongGap A < Nat.card σ / 2)
    (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ) :
    ∃ u₀ : List α, firstLongGap A ≤ corank A u₀ ∧
      u₀.length ≤ ℓ + (firstLongGap A - corank A v) * Nat.card σ := by
  by_cases hCρ : firstLongGap A ≤ corank A v
  · exact ⟨v, hCρ, by omega⟩
  · push Not at hCρ
    obtain ⟨u₀, hu₀l, hu₀c⟩ := lam_spec A hsync (i := firstLongGap A) (by omega)
    refine ⟨u₀, hu₀c, ?_⟩
    have h1 := lam_tele A hsync (a := corank A v) (b := firstLongGap A) hCρ.le (by omega)
    have h2 : minCorankLength A (corank A v) ≤ v.length := lam_le A v le_rfl
    have h3 : ∑ j ∈ Finset.Ico (corank A v) (firstLongGap A), gap A j ≤
        ∑ j ∈ Finset.Ico (corank A v) (firstLongGap A), Nat.card σ :=
      Finset.sum_le_sum (fun j hj => gap_le_of_lt_rho A (Finset.mem_Ico.mp hj).2)
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h3
    rw [hu₀l, h1]
    nlinarith

lemma pf_le_sq (r n : ℕ) (hr : r + 2 ≤ n) : ((((r + 2).choose 2 : ℕ)) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h := choose_two_mul (r + 1)
  have hR : (2 : ℝ) * (((r + 2).choose 2 : ℕ) : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast at this
    linarith
  have hrn : (r : ℝ) + 2 ≤ n := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem combined_prefix (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ)
    (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U) :
    ∃ u : List α, Nat.card σ / 2 ≤ corank A u ∧
      (u.length : ℝ) ≤
        prefixCost ((corank A v : ℝ) / Nat.card σ) ((firstLongGap A : ℝ) / Nat.card σ)
            * (Nat.card σ : ℝ) ^ 3
          + Nat.card σ * U / 2 + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
          + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by
  classical
  have hn2 : 2 ≤ Nat.card σ := by omega
  have hnR : (0 : ℝ) < Nat.card σ := by exact_mod_cast (show 0 < Nat.card σ by omega)
  have hρ1 := rho_pos A hsync hρ
  have hE0 : (0 : ℝ) ≤ ⌈ε * Nat.card σ⌉₊ := Nat.cast_nonneg _
  have hEge : ε * Nat.card σ ≤ ⌈ε * Nat.card σ⌉₊ := Nat.le_ceil _
  have hHn : Nat.card σ / 2 * 2 ≤ Nat.card σ := Nat.div_mul_le_self _ 2
  have hHR : ((Nat.card σ / 2 : ℕ) : ℝ) * 2 ≤ Nat.card σ := by exact_mod_cast hHn
  have hρR : (firstLongGap A : ℝ) < ((Nat.card σ / 2 : ℕ) : ℝ) := by exact_mod_cast hρ
  have hρ1R : (1 : ℝ) ≤ firstLongGap A := by exact_mod_cast hρ1
  have hC0 : (0 : ℝ) ≤ corank A v := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  -- option B
  have optB : ∃ u : List α, Nat.card σ / 2 ≤ corank A u ∧ (u.length : ℝ) ≤
      2 * max ((firstLongGap A : ℝ) / Nat.card σ - (corank A v : ℝ) / Nat.card σ) 0 *
        gapWeight ((firstLongGap A : ℝ) / Nat.card σ) * (Nat.card σ : ℝ) ^ 3
      + Nat.card σ * U / 2 + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
      + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by
    obtain ⟨w, hw1, hw2⟩ := cheap_gap_prefix A hsync hρ v ℓ hv
    refine ⟨w, hw1, hw2.trans ?_⟩
    have e : 2 * max ((firstLongGap A : ℝ) / Nat.card σ - (corank A v : ℝ) / Nat.card σ) 0 *
        gapWeight ((firstLongGap A : ℝ) / Nat.card σ) * (Nat.card σ : ℝ) ^ 3 =
        2 * max ((firstLongGap A : ℝ) - corank A v) 0 * (Nat.card σ : ℝ) ^ 2
          * gapWeight ((firstLongGap A : ℝ) / Nat.card σ) := by
      have : max ((firstLongGap A : ℝ) / Nat.card σ - (corank A v : ℝ) / Nat.card σ) 0 =
          max ((firstLongGap A : ℝ) - corank A v) 0 / Nat.card σ := by
        rw [← sub_div, ← max_div_div_right hnR.le, zero_div]
      rw [this]; field_simp
    rw [e]
    have : 0 ≤ (Nat.card σ : ℝ) * U / 2 := by positivity
    have : 0 ≤ (⌈ε * Nat.card σ⌉₊ : ℝ) * (Nat.card σ : ℝ) ^ 2 / 2 := by positivity
    linarith
  -- option A
  have optA : ∃ u : List α, Nat.card σ / 2 ≤ corank A u ∧ (u.length : ℝ) ≤
      ((corank A v : ℝ) / Nat.card σ) ^ 2 * (1 / 2 - (firstLongGap A : ℝ) / Nat.card σ)
        * (Nat.card σ : ℝ) ^ 3
      + Nat.card σ * U / 2 + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
      + Nat.card σ * ℓ + 3 * (Nat.card σ : ℝ) ^ 2 := by
    obtain ⟨u₀, hu₀c, hu₀l⟩ := phase1 A hsync hρ v ℓ hv
    let f : ℕ → ℝ := fun r =>
      if ((Nat.card σ : ℝ) - corank A v) / 2 + ε * Nat.card σ ≤ (Nat.card σ : ℝ) - r
      then min ((corank A v : ℝ) ^ 2 + U) (((r + 2).choose 2 : ℕ) : ℝ)
      else (((r + 2).choose 2 : ℕ) : ℝ)
    have hf0 : ∀ r, 0 ≤ f r := by
      intro r; simp only [f]
      split_ifs
      · exact le_min (by positivity) (Nat.cast_nonneg _)
      · exact Nat.cast_nonneg _
    have hstep : ∀ u : List α, firstLongGap A ≤ corank A u → corank A u < Nat.card σ / 2 →
        ∃ w : List α, corank A u < corank A w ∧ (w.length : ℝ) ≤ u.length + f (corank A u) := by
      intro u _ hu2
      exact cap_step A hsync v ε U hcap u (by omega)
    obtain ⟨w, hwc, hwl⟩ := iterate_up A (Nat.card σ / 2) f hf0 (firstLongGap A) hstep u₀ hu₀c
    refine ⟨w, hwc, hwl.trans ?_⟩
    set n := Nat.card σ with hn
    set H := n / 2 with hH
    set ρ := firstLongGap A with hρdef
    set C := corank A v with hCdef
    set E := ⌈ε * n⌉₊ with hEdef
    -- pointwise bound
    have hfb : ∀ r ∈ Finset.Ico ρ H, f r ≤ ((C : ℝ) ^ 2 + U) +
        (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then 0 else (n : ℝ) ^ 2 / 2) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      simp only [f]
      split_ifs with h
      · have := min_le_left ((C : ℝ) ^ 2 + U) (((r + 2).choose 2 : ℕ) : ℝ); linarith
      · have := pf_le_sq r n (by omega); nlinarith
    have hsum1 := Finset.sum_le_sum hfb
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum1
    -- count of the non-cap indices
    have hcnt : ((Finset.Ico ρ H).filter
        (fun r : ℕ => ¬ (((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ)))).card ≤ E := by
      have hsub : (Finset.Ico ρ H).filter
          (fun r : ℕ => ¬ (((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ))) ⊆ Finset.Ico (H - E) H := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_Ico] at hr
        rw [Finset.mem_Ico]
        refine ⟨?_, hr.1.2⟩
        have h1 := hr.2
        push Not at h1
        have : (H : ℝ) < r + E := by nlinarith
        have : H < r + E := by exact_mod_cast this
        omega
      calc _ ≤ (Finset.Ico (H - E) H).card := Finset.card_le_card hsub
        _ ≤ E := by rw [Nat.card_Ico]; omega
    have hsum2 : ∑ r ∈ Finset.Ico ρ H,
        (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then 0 else (n : ℝ) ^ 2 / 2) ≤
        (E : ℝ) * ((n : ℝ) ^ 2 / 2) := by
      rw [← Finset.sum_filter_not_add_sum_filter (Finset.Ico ρ H)
        (fun r : ℕ => ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ))]
      rw [Finset.sum_filter, Finset.sum_filter]
      have e1 : ∑ r ∈ Finset.Ico ρ H, (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then 0 else (n : ℝ) ^ 2 / 2) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r _; split_ifs <;> rfl
      rw [e1, add_zero, ← Finset.sum_filter]
      have e2 : ∑ r ∈ (Finset.Ico ρ H).filter
          (fun r : ℕ => ¬ (((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ))),
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then 0 else (n : ℝ) ^ 2 / 2) =
          ∑ r ∈ (Finset.Ico ρ H).filter
          (fun r : ℕ => ¬ (((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ))), (n : ℝ) ^ 2 / 2 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [if_neg hr.2]
      rw [e2, Finset.sum_const, nsmul_eq_mul]
      have : (((Finset.Ico ρ H).filter
          (fun r : ℕ => ¬ (((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - (r : ℝ)))).card : ℝ) ≤ E := by
        exact_mod_cast hcnt
      have : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by positivity
      nlinarith
    have hHρ : ((H - ρ : ℕ) : ℝ) = (H : ℝ) - ρ := by
      rw [Nat.cast_sub hρ.le]
    rw [hHρ] at hsum1
    have hu₀R : (u₀.length : ℝ) ≤ ℓ + ((ρ - C : ℕ) : ℝ) * n := by exact_mod_cast hu₀l
    have hρC : ((ρ - C : ℕ) : ℝ) ≤ n := by
      have : ρ - C ≤ n := by omega
      exact_mod_cast this
    have e3 : ((C : ℝ) / n) ^ 2 * (1 / 2 - (ρ : ℝ) / n) * (n : ℝ) ^ 3 = (C : ℝ) ^ 2 * (n / 2 - ρ) := by
      field_simp
    rw [e3]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hHle : (H : ℝ) ≤ n / 2 := by linarith
    have hC2 : (0 : ℝ) ≤ (C : ℝ) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hHle hC2, mul_le_mul_of_nonneg_right hρC hnR.le,
      mul_le_mul_of_nonneg_right hn1 hl0]
  -- combine
  unfold prefixCost
  rcases min_choice (((corank A v : ℝ) / Nat.card σ) ^ 2 * (1 / 2 - (firstLongGap A : ℝ) / Nat.card σ))
      (2 * max ((firstLongGap A : ℝ) / Nat.card σ - (corank A v : ℝ) / Nat.card σ) 0 *
        gapWeight ((firstLongGap A : ℝ) / Nat.card σ)) with h | h
  · rw [h]; exact optA
  · rw [h]; exact optB

end RT748

open SyncPrefix.Huffman ResetThreshold748

namespace RT748

noncomputable def Gs (C t : ℝ) : ℝ := max (t ^ 2 / 2 - C ^ 2) 0

lemma Gs_nonneg (C t : ℝ) : 0 ≤ Gs C t := le_max_right _ _

lemma Gs_cont (C : ℝ) : Continuous (Gs C) :=
  ((continuous_id.pow 2).div_const 2 |>.sub continuous_const).max continuous_const

lemma saving_scale (n C : ℝ) (hn : 0 < n) :
    completionSaving (C / n) * n ^ 3 = ∫ t in n / 2..(n + C) / 2, Gs C t := by
  unfold completionSaving
  have h1 : ∀ a : ℝ, max (a ^ 2 / 2 - (C / n) ^ 2) 0 = (n ^ 2)⁻¹ * Gs C (n * a) := by
    intro a
    unfold Gs
    have e : (n * a) ^ 2 / 2 - C ^ 2 = n ^ 2 * (a ^ 2 / 2 - (C / n) ^ 2) := by
      field_simp
    rw [e, mul_max_of_nonneg _ _ (by positivity), mul_zero, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_mul_left (a := 1 / 2) (b := (1 + C / n) / 2)
    (Gs C) hn.ne'
  rw [h2, smul_eq_mul]
  have e2 : n * (1 / 2) = n / 2 := by ring
  have e3 : n * ((1 + C / n) / 2) = (n + C) / 2 := by field_simp
  rw [e2, e3]
  field_simp

lemma pf_sum_half (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Ico (n / 2) (n - 1), (((r + 2).choose 2 : ℕ) : ℝ) ≤
      7 / 48 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 / 16 := by
  obtain ⟨h1, -⟩ := pf_real n (n / 2) (by omega)
  push_cast at h1
  rw [h1]
  have h3 := choose_three_mul (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h3
  have h4 := choose_three_mul (n / 2)
  have h3' : (6 : ℝ) * ((n + 1).choose 3 : ℝ) = ((n : ℝ) + 1) * n * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast (R := ℝ)) h3
    push_cast at this
    rw [Nat.cast_sub hn] at this
    push_cast at this
    linarith
  have h4' : (6 : ℝ) * ((n / 2 + 2).choose 3 : ℝ) =
      (((n / 2 : ℕ) : ℝ) + 2) * (((n / 2 : ℕ) : ℝ) + 1) * ((n / 2 : ℕ) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h4
    push_cast at this
    linarith
  have hK0 : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) hK 3
  nlinarith [mul_nonneg hK0 hK0, mul_nonneg (mul_nonneg hK0 hK0) hK0]

variable {σ α : Type} [Finite σ] (A : σ → α → σ)

theorem mixed_completion (hsync : IsSynchronizing A)
    (v : List α) (ε U : ℝ) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U)
    (hc : (corank A v : ℝ) / Nat.card σ ≤ 1 / 2)
    (u : List α) (hu : Nat.card σ / 2 ≤ corank A u) :
    ∃ w : List α, IsSyncWord A w ∧
      (w.length : ℝ) ≤ u.length
          + (7 / 48 - completionSaving ((corank A v : ℝ) / Nat.card σ)) * (Nat.card σ : ℝ) ^ 3
          + Nat.card σ * U + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 / 2
          + 3 * (Nat.card σ : ℝ) ^ 2 := by
  classical
  have hne : Nonempty σ := by obtain ⟨w0, q0, -⟩ := hsync; exact ⟨q0⟩
  have hn1 : 1 ≤ Nat.card σ := Nat.card_pos
  let f : ℕ → ℝ := fun r =>
    if ((Nat.card σ : ℝ) - corank A v) / 2 + ε * Nat.card σ ≤ (Nat.card σ : ℝ) - r
    then min ((corank A v : ℝ) ^ 2 + U) (((r + 2).choose 2 : ℕ) : ℝ)
    else (((r + 2).choose 2 : ℕ) : ℝ)
  have hf0 : ∀ r, 0 ≤ f r := by
    intro r; simp only [f]
    split_ifs
    · exact le_min (by positivity) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  have hstep : ∀ u : List α, Nat.card σ / 2 ≤ corank A u → corank A u < Nat.card σ - 1 →
      ∃ w : List α, corank A u < corank A w ∧ (w.length : ℝ) ≤ u.length + f (corank A u) := by
    intro u _ hu2
    exact cap_step A hsync v ε U hcap u (by omega)
  obtain ⟨w, hwc, hwl⟩ := iterate_up A (Nat.card σ - 1) f hf0 (Nat.card σ / 2) hstep u hu
  refine ⟨w, ?_, hwl.trans ?_⟩
  · have h1 := rank_pos' A w
    have h0 := rank_le' A w
    have h2 : rank A w = 1 := by unfold corank at hwc; omega
    obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp h2
    refine ⟨q, fun q' => ?_⟩
    have : run A q' w ∈ image A Set.univ w := mem_image' A (Set.mem_univ _) w
    rw [hq] at this
    exact this
  · have hS := saving_scale (Nat.card σ : ℝ) (corank A v : ℝ)
      (by exact_mod_cast (show 0 < Nat.card σ by omega))
    set n := Nat.card σ with hn
    set H := n / 2 with hH
    set C := corank A v with hCdef
    set E := ⌈ε * n⌉₊ with hEdef
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hCn : (C : ℝ) ≤ n / 2 := by rw [div_le_iff₀ hnR] at hc; linarith
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have hHn : H * 2 ≤ n := Nat.div_mul_le_self n 2
    have hHR : (H : ℝ) * 2 ≤ n := by exact_mod_cast hHn
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    -- pointwise bound
    have hpt : ∀ r : ℕ, f r ≤ (((r + 2).choose 2 : ℕ) : ℝ) + U -
        (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0) := by
      intro r
      have hpf : ((r : ℝ) + 1) ^ 2 / 2 ≤ (((r + 2).choose 2 : ℕ) : ℝ) := by
        have h := choose_two_mul (r + 1)
        have hR : (2 : ℝ) * (((r + 2).choose 2 : ℕ) : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) := by
          have := congrArg (Nat.cast (R := ℝ)) h
          push_cast at this
          linarith
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      simp only [f, Gs]
      split_ifs with h
      · rcases le_total (((r : ℝ) + 1) ^ 2 / 2 - (C : ℝ) ^ 2) 0 with h' | h'
        · rw [max_eq_right h']
          have := min_le_right ((C : ℝ) ^ 2 + U) (((r + 2).choose 2 : ℕ) : ℝ)
          linarith
        · rw [max_eq_left h']
          have := min_le_left ((C : ℝ) ^ 2 + U) (((r + 2).choose 2 : ℕ) : ℝ)
          linarith
      · linarith
    have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.Ico H (n - 1)) => hpt r)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul] at hsum
    have hPF := pf_sum_half n hn1
    rw [← hH] at hPF
    have hUn : (((n - 1 - H : ℕ) : ℝ)) * U ≤ n * U := by
      have : ((n - 1 - H : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 1 - H ≤ n by omega)
      nlinarith
    -- the saving
    set R' := ⌊((n : ℝ) + C) / 2 - ε * n⌋₊ with hR'
    set T := max (min (n - 1) (R' + 1)) H with hT
    have hHT : H ≤ T := le_max_right _ _
    have hTn : T ≤ n - 1 := max_le (min_le_left _ _) (by omega)
    have hsub : Finset.Ico H T ⊆ Finset.Ico H (n - 1) := Finset.Ico_subset_Ico_right hTn
    have hcapT : ∀ r ∈ Finset.Ico H T, ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hrT : r < min (n - 1) (R' + 1) := by
        rcases le_total (min (n - 1) (R' + 1)) H with h | h
        · rw [hT, max_eq_right h] at hr; omega
        · rw [hT, max_eq_left h] at hr; exact hr.2
      have hr1 : r ≤ R' := by have := min_le_right (n - 1) (R' + 1); omega
      have hr2 : r < n - 1 := by have := min_le_left (n - 1) (R' + 1); omega
      have hrpos : 1 ≤ r := by omega
      have hx : (1 : ℝ) ≤ ((n : ℝ) + C) / 2 - ε * n := by
        have : 1 ≤ R' := le_trans hrpos hr1
        rw [hR'] at this
        exact (Nat.one_le_floor_iff _).mp this
      have h1 : (r : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hr1
      have h2 : (R' : ℝ) ≤ ((n : ℝ) + C) / 2 - ε * n := by
        rw [hR']; exact Nat.floor_le (by linarith)
      linarith
    have hsav1 : ∑ r ∈ Finset.Ico H T, Gs C ((r : ℝ) + 1) ≤
        ∑ r ∈ Finset.Ico H (n - 1),
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0) := by
      calc ∑ r ∈ Finset.Ico H T, Gs C ((r : ℝ) + 1)
          = ∑ r ∈ Finset.Ico H T,
              (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0) :=
            Finset.sum_congr rfl (fun r hr => (if_pos (hcapT r hr)).symm)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by
            split_ifs
            · exact Gs_nonneg _ _
            · exact le_rfl)
    have hGmono : MonotoneOn (Gs C) (Set.Icc (H : ℝ) (T : ℝ)) := by
      intro a ha b hb hab
      have ha0 : 0 ≤ a := le_trans hH0 ha.1
      unfold Gs
      apply max_le_max _ le_rfl
      have := pow_le_pow_left₀ ha0 hab 2
      linarith
    have hint1 : ∫ t in (H : ℝ)..(T : ℝ), Gs C t ≤ ∑ r ∈ Finset.Ico H T, Gs C ((r : ℝ) + 1) := by
      have := hGmono.integral_le_sum_Ico hHT
      push_cast at this
      exact this
    have hGc := Gs_cont C
    have hint2 : ∫ t in (n : ℝ) / 2..(T : ℝ), Gs C t ≤ ∫ t in (H : ℝ)..(T : ℝ), Gs C t := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hGc.intervalIntegrable (H : ℝ) ((n : ℝ) / 2)) (hGc.intervalIntegrable ((n : ℝ) / 2) (T : ℝ))
      have hnn : 0 ≤ ∫ t in (H : ℝ)..((n : ℝ) / 2), Gs C t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => Gs_nonneg C t)
      linarith
    have hTmin : min (n - 1) (R' + 1) ≤ T := le_max_left _ _
    have hlen : ((n : ℝ) + C) / 2 - T ≤ (E : ℝ) + 1 := by
      rcases le_total (n - 1) (R' + 1) with h | h
      · rw [min_eq_left h] at hTmin
        have : ((n - 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hTmin
        rw [Nat.cast_sub hn1, Nat.cast_one] at this
        linarith
      · rw [min_eq_right h] at hTmin
        have : ((R' + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hTmin
        have h2 := Nat.lt_floor_add_one (((n : ℝ) + C) / 2 - ε * n)
        rw [← hR'] at h2
        have hEge : ε * n ≤ ⌈ε * n⌉₊ := Nat.le_ceil _
        rw [← hEdef] at hEge
        push_cast at this
        linarith
    have hGle : ∀ t ∈ Set.Icc (T : ℝ) (((n : ℝ) + C) / 2), Gs C t ≤ (n : ℝ) ^ 2 / 2 := by
      intro t ht
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      have ht0 : 0 ≤ t := le_trans hT0 ht.1
      have ht1 : t ≤ 3 / 4 * (n : ℝ) := by linarith [ht.2]
      have := pow_le_pow_left₀ ht0 ht1 2
      unfold Gs
      apply max_le
      · nlinarith [sq_nonneg (C : ℝ)]
      · positivity
    have hint3 : ∫ t in (n : ℝ) / 2..((n : ℝ) + C) / 2, Gs C t ≤
        (∫ t in (n : ℝ) / 2..(T : ℝ), Gs C t) + ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hGc.intervalIntegrable ((n : ℝ) / 2) (T : ℝ))
        (hGc.intervalIntegrable (T : ℝ) (((n : ℝ) + C) / 2))
      rw [← hsplit]
      have : ∫ t in (T : ℝ)..(((n : ℝ) + C) / 2), Gs C t ≤ ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) := by
        rcases le_total (T : ℝ) (((n : ℝ) + C) / 2) with h | h
        · have hb : ∫ t in (T : ℝ)..(((n : ℝ) + C) / 2), Gs C t ≤
              ∫ t in (T : ℝ)..(((n : ℝ) + C) / 2), ((n : ℝ) ^ 2 / 2) :=
            intervalIntegral.integral_mono_on h (hGc.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _) hGle
          rw [intervalIntegral.integral_const, smul_eq_mul] at hb
          have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by positivity
          nlinarith
        · rw [intervalIntegral.integral_symm]
          have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h
            (fun t _ => Gs_nonneg C t)
          have hsq : (0 : ℝ) ≤ ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) := by positivity
          linarith
      exact add_le_add_right this _
    have hexp : (7 / 48 - completionSaving ((C : ℝ) / n)) * (n : ℝ) ^ 3 =
        7 / 48 * (n : ℝ) ^ 3 - completionSaving ((C : ℝ) / n) * (n : ℝ) ^ 3 := by ring
    rw [hexp, hS]
    have hEn : ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) = (E : ℝ) * (n : ℝ) ^ 2 / 2 + (n : ℝ) ^ 2 / 2 := by
      ring
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have k1 : (∫ t in (n : ℝ) / 2..((n : ℝ) + C) / 2, Gs C t) - ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) ≤
        ∑ r ∈ Finset.Ico H (n - 1),
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0) := by
      have a1 : (∫ t in (n : ℝ) / 2..((n : ℝ) + C) / 2, Gs C t) - ((E : ℝ) + 1) * ((n : ℝ) ^ 2 / 2) ≤
          ∫ t in (n : ℝ) / 2..(T : ℝ), Gs C t := sub_le_iff_le_add.mpr hint3
      exact a1.trans (hint2.trans (hint1.trans hsav1))
    have k2 : ∑ r ∈ Finset.Ico H (n - 1), f r ≤ 7 / 48 * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 / 16 + n * U -
        ∑ r ∈ Finset.Ico H (n - 1),
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0) := by
      exact hsum.trans (sub_le_sub_right (add_le_add hPF hUn) _)
    generalize (∑ r ∈ Finset.Ico H (n - 1), f r) = SF at k2 ⊢
    generalize (∑ r ∈ Finset.Ico H (n - 1),
          (if ((n : ℝ) - C) / 2 + ε * n ≤ (n : ℝ) - r then Gs C ((r : ℝ) + 1) else 0)) = SI at k1 k2
    generalize (∫ t in (n : ℝ) / 2..((n : ℝ) + C) / 2, Gs C t) = I at k1 ⊢
    linarith [k1, k2, hEn, hn2]

end RT748

open SyncPrefix.Huffman ResetThreshold748

open RT748 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A)
    (hρ : firstLongGap A < Nat.card σ / 2) (v : List α) (ℓ : ℕ) (hv : v.length ≤ ℓ)
    (ε U : ℝ) (hε : 0 ≤ ε) (hU : 0 ≤ U) (hcap : HasCompressionCap A v ε U)
    (hc : (corank A v : ℝ) / Nat.card σ ≤ 1 / 2) :
    ∃ w : List α, IsSyncWord A w ∧
      (w.length : ℝ) ≤ 7 / 48 * (Nat.card σ : ℝ) ^ 3 + 3 / 2 * Nat.card σ * U
          + ⌈ε * Nat.card σ⌉₊ * (Nat.card σ : ℝ) ^ 2 + Nat.card σ * ℓ
          + 6 * (Nat.card σ : ℝ) ^ 2 := by
  obtain ⟨u, hu1, hu2⟩ := combined_prefix A hsync hρ v ℓ hv ε U hε hU hcap
  obtain ⟨w, hw1, hw2⟩ := mixed_completion A hsync v ε U hU hcap hc u hu1
  refine ⟨w, hw1, ?_⟩
  have hn2 : 2 ≤ Nat.card σ := by omega
  have hnR : (0 : ℝ) < Nat.card σ := by exact_mod_cast (show 0 < Nat.card σ by omega)
  have hx0 : (0 : ℝ) ≤ (firstLongGap A : ℝ) / Nat.card σ := by positivity
  have hx : (firstLongGap A : ℝ) / Nat.card σ ≤ 1 / 2 := by
    rw [div_le_iff₀ hnR]
    have h1 : (firstLongGap A : ℝ) < ((Nat.card σ / 2 : ℕ) : ℝ) := by exact_mod_cast hρ
    have h2 : ((Nat.card σ / 2 : ℕ) : ℝ) * 2 ≤ Nat.card σ := by
      exact_mod_cast Nat.div_mul_le_self (Nat.card σ) 2
    linarith
  have hc0 : (0 : ℝ) ≤ (corank A v : ℝ) / Nat.card σ := by positivity
  have hp := ResetThreshold748.lemma_7_1 _ _ hc0 hc hx0 hx
  have hn3 : (0 : ℝ) ≤ (Nat.card σ : ℝ) ^ 3 := by positivity
  have hpn := mul_le_mul_of_nonneg_right hp hn3
  generalize prefixCost ((corank A v : ℝ) / Nat.card σ) ((firstLongGap A : ℝ) / Nat.card σ) = P
    at hu2 hpn
  generalize completionSaving ((corank A v : ℝ) / Nat.card σ) = S at hw2 hpn
  have e : (7 / 48 - S) * (Nat.card σ : ℝ) ^ 3 = 7 / 48 * (Nat.card σ : ℝ) ^ 3 - S * (Nat.card σ : ℝ) ^ 3 := by
    ring
  rw [e] at hw2
  linarith
