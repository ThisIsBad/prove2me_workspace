import Mathlib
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

open RT748 in
theorem solution {σ α : Type} [Finite σ] [Finite α] (A : σ → α → σ) (hsync : IsSynchronizing A) :
    (∀ T : Set σ, 2 ≤ T.ncard →
      ∃ w : List α, w.length ≤ (Nat.card σ - T.ncard + 2).choose 2 ∧ Compresses A w T) ∧
    (∀ u : List α, corank A u + 2 ≤ Nat.card σ →
      ∃ z : List α, z.length ≤ (corank A u + 2).choose 2 ∧ corank A u < corank A (u ++ z)) ∧
    (∀ (u : List α) (C : ℕ), C ≤ corank A u →
      ∃ z : List α, z.length ≤ ∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 ∧
        IsSyncWord A (u ++ z)) ∧
    (∀ C : ℕ, C < Nat.card σ →
      ((∑ r ∈ Finset.Ico C (Nat.card σ - 1), (r + 2).choose 2 : ℕ) : ℝ)
          = ((Nat.card σ + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ) ∧
      ((Nat.card σ + 1).choose 3 : ℝ) - ((C + 2).choose 3 : ℝ)
          ≤ ((Nat.card σ : ℝ) ^ 3 - (C : ℝ) ^ 3) / 6) :=
  ⟨fun T hT => frankl_pin A hsync T hT, fun u hu => pf_step A hsync u hu,
   fun u C hC => pf_sync A hsync _ u C hC le_rfl, fun C hC => pf_real _ C hC⟩
