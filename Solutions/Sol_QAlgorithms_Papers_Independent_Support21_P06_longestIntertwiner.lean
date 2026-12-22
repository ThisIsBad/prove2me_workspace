import Definitions.Def_QAlgorithms_Papers_Independent_Support21_P06

noncomputable section

open scoped BigOperators

open QAlgorithms.Papers.Independent.Renew46.P26 (Adjacent nextPosition)
open QAlgorithms.Papers.Independent.Support21.P06

attribute [local instance] Classical.propDecidable

section permpart

variable {n : ℕ}

theorem sp_sq (i : Adjacent n) : simplePerm i * simplePerm i = 1 := Equiv.swap_mul_self _ _

theorem sp_cancel (i : Adjacent n) (w : Equiv.Perm (Fin n)) :
    simplePerm i * (simplePerm i * w) = w := by rw [← mul_assoc, sp_sq, one_mul]

theorem sp_invol (i : Adjacent n) (a : Fin n) : simplePerm i (simplePerm i a) = a :=
  by simp [simplePerm]

theorem sp_fix (i : Adjacent n) (a : Fin n) (h1 : a.val ≠ i.val.val) (h2 : a.val ≠ i.val.val + 1) :
    simplePerm i a = a :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e))

theorem sp_left (i : Adjacent n) : simplePerm i i.val = nextPosition i := Equiv.swap_apply_left _ _

theorem sp_right (i : Adjacent n) : simplePerm i (nextPosition i) = i.val :=
  Equiv.swap_apply_right _ _

theorem sp_val (i : Adjacent n) (a : Fin n) : (simplePerm i a).val =
    if a.val = i.val.val then i.val.val + 1 else if a.val = i.val.val + 1 then i.val.val else a.val := by
  rw [simplePerm, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, nextPosition]
  split_ifs <;> rfl

theorem sp_lt (i : Adjacent n) (a b : Fin n) (h : a < b) (hn : ¬ (a = i.val ∧ b = nextPosition i)) :
    simplePerm i a < simplePerm i b := by
  rw [Fin.lt_def] at h ⊢
  simp only [Fin.ext_iff, nextPosition] at hn
  rw [sp_val, sp_val]
  split_ifs <;> omega

theorem len_right (w : Equiv.Perm (Fin n)) (i : Adjacent n) (h : w i.val < w (nextPosition i)) :
    permLength (w * simplePerm i) = permLength w + 1 := by
  have hlt : i.val < nextPosition i := by rw [Fin.lt_def]; simp [nextPosition]
  unfold permLength
  have hs : Function.Injective (Prod.map (simplePerm i) (simplePerm i)) :=
    (simplePerm i).injective.prodMap (simplePerm i).injective
  have key : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (w * simplePerm i) p.2 < (w * simplePerm i) p.1)) =
      insert (i.val, nextPosition i) (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).image (Prod.map (simplePerm i) (simplePerm i))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Prod.exists, Prod.map_apply, Prod.mk.injEq]
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : a = i.val ∧ b = nextPosition i
      · exact Or.inl hc
      · exact Or.inr ⟨_, _, ⟨sp_lt i a b h1 hc, h2⟩, sp_invol i a, sp_invol i b⟩
    · rintro (⟨rfl, rfl⟩ | ⟨c, d, ⟨h1, h2⟩, rfl, rfl⟩)
      · rw [sp_left, sp_right]; exact ⟨hlt, h⟩
      · rw [sp_invol, sp_invol]
        refine ⟨sp_lt i c d h1 ?_, h2⟩
        rintro ⟨rfl, rfl⟩
        exact absurd h2 (not_lt.mpr h.le)
  rw [key, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hs]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.map_apply, Prod.mk.injEq, not_exists, not_and]
    rintro c d ⟨h1, -⟩ hc hd
    have e1 : c = nextPosition i := by rw [← sp_invol i c, hc, sp_left]
    have e2 : d = i.val := by rw [← sp_invol i d, hd, sp_right]
    rw [e1, e2] at h1
    exact absurd h1 (not_lt.mpr hlt.le)

theorem len_inv (w : Equiv.Perm (Fin n)) : permLength w⁻¹ = permLength w := by
  unfold permLength
  apply Finset.card_nbij' (fun p => (w⁻¹ p.2, w⁻¹ p.1)) (fun p => (w p.2, w p.1))
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    simpa using h.symm
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h ⊢
    simpa using h.symm
  · rintro ⟨a, b⟩ _; simp
  · rintro ⟨a, b⟩ _; simp

theorem sp_inv (i : Adjacent n) : (simplePerm i)⁻¹ = simplePerm i := Equiv.swap_inv _ _

theorem len_left (w : Equiv.Perm (Fin n)) (i : Adjacent n) (h : w⁻¹ i.val < w⁻¹ (nextPosition i)) :
    permLength (simplePerm i * w) = permLength w + 1 := by
  rw [← len_inv, mul_inv_rev, sp_inv, len_right _ i h, len_inv]

theorem len_left' (w : Equiv.Perm (Fin n)) (i : Adjacent n) (h : w⁻¹ (nextPosition i) < w⁻¹ i.val) :
    permLength (simplePerm i * w) + 1 = permLength w := by
  have := len_left (simplePerm i * w) i (by
    rw [mul_inv_rev, sp_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, sp_left, sp_right]; exact h)
  rw [sp_cancel] at this
  exact this.symm

theorem len_right' (w : Equiv.Perm (Fin n)) (i : Adjacent n) (h : w (nextPosition i) < w i.val) :
    permLength (w * simplePerm i) + 1 = permLength w := by
  have := len_left' w⁻¹ i (by simpa using h)
  rwa [len_inv, ← len_inv, mul_inv_rev, inv_inv, sp_inv] at this

theorem next_ne (i : Adjacent n) : i.val ≠ nextPosition i := fun e => by
  have := congrArg Fin.val e; simp [nextPosition] at this

theorem wp_cons (i : Adjacent n) (l : List (Adjacent n)) :
    wordPerm (i :: l) = simplePerm i * wordPerm l := by simp [wordPerm]

theorem wp_append (l l' : List (Adjacent n)) : wordPerm (l ++ l') = wordPerm l * wordPerm l' := by
  simp [wordPerm]

theorem len_one : permLength (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold permLength
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro p _ hp
  exact lt_asymm hp.1 hp.2

theorem len_word (l : List (Adjacent n)) : permLength (wordPerm l) ≤ l.length := by
  induction l with
  | nil => simp [wordPerm, len_one]
  | cons i l ih =>
    rw [wp_cons, List.length_cons]
    rcases lt_or_gt_of_ne (fun e => next_ne i ((wordPerm l)⁻¹.injective e)) with h | h
    · rw [len_left _ _ h]; omega
    · have := len_left' _ _ h; omega

def Red (l : List (Adjacent n)) : Prop := l.length = permLength (wordPerm l)

theorem red_cons {i : Adjacent n} {l : List (Adjacent n)} (h : Red (i :: l)) :
    Red l ∧ (wordPerm (i :: l))⁻¹ (nextPosition i) < (wordPerm (i :: l))⁻¹ i.val := by
  unfold Red at *
  rw [wp_cons] at *
  rw [List.length_cons] at h
  have h0 := len_word l
  rcases lt_or_gt_of_ne (fun e => next_ne i ((wordPerm l)⁻¹.injective e)) with h1 | h1
  · rw [len_left _ _ h1] at h
    refine ⟨by omega, ?_⟩
    rw [mul_inv_rev, sp_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, sp_left, sp_right]
    exact h1
  · have := len_left' _ _ h1; omega

variable {M : Type*} [Monoid M]

def FW (g : Adjacent n → Equiv.Perm (Fin n) → M) : List (Adjacent n) → M
  | [] => 1
  | i :: l => g i (wordPerm l) * FW g l

/-- Word independence (Matsumoto) for weighted products over reduced words. -/
theorem mats (r : ReducedExpressions n) (g : Adjacent n → Equiv.Perm (Fin n) → M)
    (hd : ∀ (i j : Adjacent n) u, i.val.val + 1 < j.val.val →
      g i (simplePerm j * u) * g j u = g j (simplePerm i * u) * g i u)
    (hb : ∀ (i j : Adjacent n) u, j.val.val = i.val.val + 1 →
      g i (simplePerm j * (simplePerm i * u)) * (g j (simplePerm i * u) * g i u) =
      g j (simplePerm i * (simplePerm j * u)) * (g i (simplePerm j * u) * g j u)) :
    ∀ (N : ℕ) (l l' : List (Adjacent n)), l.length = N → Red l → Red l' →
      wordPerm l = wordPerm l' → FW g l = FW g l' := by
  intro N
  induction N with
  | zero =>
    intro l l' h0 h1 h2 e
    have : l'.length = 0 := by rw [h2, ← e, ← h1, h0]
    rw [List.length_eq_zero_iff] at h0 this
    rw [h0, this]
  | succ N ih =>
    have key : ∀ (i j : Adjacent n) (l l' : List (Adjacent n)), i.val.val < j.val.val →
        l.length = N → Red (i :: l) → Red (j :: l') → wordPerm (i :: l) = wordPerm (j :: l') →
        FW g (i :: l) = FW g (j :: l') := by
      intro i j l l' hij hN h1 h2 e
      obtain ⟨r1, d1⟩ := red_cons h1
      obtain ⟨r2, d2⟩ := red_cons h2
      rw [← e] at d2
      have hN' : l'.length = N := by
        have : (j :: l').length = (i :: l).length := by rw [h2, ← e, ← h1]
        simpa [hN] using this
      set w := wordPerm (i :: l) with hw
      have w1 : wordPerm l = simplePerm i * w := by rw [hw, wp_cons, sp_cancel]
      have w2 : wordPerm l' = simplePerm j * w := by rw [e, wp_cons, sp_cancel]
      have L1 := len_left' w i d1
      have L2 := len_left' w j d2
      rcases Nat.lt_or_ge (i.val.val + 1) j.val.val with hc | hc
      · -- distant
        have f1 : simplePerm i j.val = j.val := sp_fix i _ (by omega) (by omega)
        have f2 : simplePerm i (nextPosition j) = nextPosition j :=
          sp_fix i _ (by simp only [nextPosition]; omega) (by simp only [nextPosition]; omega)
        have comm : simplePerm i * simplePerm j = simplePerm j * simplePerm i := by
          have := Equiv.mul_swap_eq_swap_mul (simplePerm i) j.val (nextPosition j)
          rw [f1, f2] at this
          exact this
        have L3 := len_left' (simplePerm i * w) j (by
          rw [mul_inv_rev, sp_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f1, f2]; exact d2)
        obtain ⟨rv, hv1, hv2⟩ := r (simplePerm j * (simplePerm i * w))
        have p1 : wordPerm (j :: rv) = wordPerm l := by rw [wp_cons, hv1, sp_cancel, w1]
        have p2 : wordPerm (i :: rv) = wordPerm l' := by
          rw [wp_cons, hv1, w2, ← mul_assoc, ← mul_assoc, comm, mul_assoc, mul_assoc, sp_cancel]
        have q1 : Red (j :: rv) := by
          unfold Red; rw [p1, w1, List.length_cons, hv2, L3]
        have q2 : Red (i :: rv) := by
          unfold Red; rw [p2, w2, List.length_cons, hv2, L3]; omega
        have i1 := ih l (j :: rv) hN r1 q1 p1.symm
        have i2 := ih l' (i :: rv) hN' r2 q2 p2.symm
        change g i (wordPerm l) * FW g l = g j (wordPerm l') * FW g l'
        rw [i1, i2, ← p1, ← p2, wp_cons, wp_cons]
        change _ * (g j (wordPerm rv) * _) = _ * (g i (wordPerm rv) * _)
        rw [← mul_assoc, ← mul_assoc, hd i j _ hc]
      · -- adjacent
        have hj : j.val.val = i.val.val + 1 := by omega
        have n1 : nextPosition i = j.val := Fin.ext hj.symm
        have f1 : simplePerm i j.val = i.val := by rw [← n1, sp_right]
        have f2 : simplePerm i (nextPosition j) = nextPosition j :=
          sp_fix i _ (by simp only [nextPosition]; omega) (by simp only [nextPosition]; omega)
        have f3 : simplePerm j i.val = i.val := sp_fix j _ (by omega) (by omega)
        have br : simplePerm i * (simplePerm j * simplePerm i) =
            simplePerm j * (simplePerm i * simplePerm j) := by
          have b1 : i.val ≠ j.val := fun e => by have := congrArg Fin.val e; omega
          have b2 : i.val ≠ nextPosition j := fun e => by
            have := congrArg Fin.val e; simp only [nextPosition] at this; omega
          have g1 := Equiv.swap_mul_swap_mul_swap b1 b2
          have g2 := Equiv.swap_mul_swap_mul_swap (next_ne j).symm b2.symm
          simp only [simplePerm, n1]
          rw [← mul_assoc, ← mul_assoc, g1, Equiv.swap_comm i.val j.val,
            Equiv.swap_comm j.val (nextPosition j), g2, Equiv.swap_comm]
        have br' : ∀ v, simplePerm i * (simplePerm j * (simplePerm i * v)) =
            simplePerm j * (simplePerm i * (simplePerm j * v)) := fun v => by
          simpa only [mul_assoc] using congrArg (· * v) br
        rw [n1] at d1
        have L3 := len_left' (simplePerm i * w) j (by
          rw [mul_inv_rev, sp_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, f1, f2]
          exact d2.trans d1)
        have L4 := len_left' (simplePerm j * (simplePerm i * w)) i (by
          rw [mul_inv_rev, mul_inv_rev, sp_inv, sp_inv]
          simp only [Equiv.Perm.mul_apply]
          rw [n1, sp_left, f2, f3, sp_left, n1]; exact d2)
        obtain ⟨rv, hv1, hv2⟩ := r (simplePerm i * (simplePerm j * (simplePerm i * w)))
        have p1 : wordPerm (j :: i :: rv) = wordPerm l := by
          rw [wp_cons, wp_cons, hv1, sp_cancel, sp_cancel, w1]
        have p2 : wordPerm (i :: j :: rv) = wordPerm l' := by
          rw [wp_cons, wp_cons, hv1, br', sp_cancel, sp_cancel, w2]
        have q1 : Red (j :: i :: rv) := by
          unfold Red; rw [p1, w1, List.length_cons, List.length_cons, hv2]; omega
        have q2 : Red (i :: j :: rv) := by
          unfold Red; rw [p2, w2, List.length_cons, List.length_cons, hv2]; omega
        have i1 := ih l (j :: i :: rv) hN r1 q1 p1.symm
        have i2 := ih l' (i :: j :: rv) hN' r2 q2 p2.symm
        change g i (wordPerm l) * FW g l = g j (wordPerm l') * FW g l'
        rw [i1, i2, ← p1, ← p2]
        simp only [wp_cons]
        change _ * (g j (wordPerm (i :: rv)) * (g i (wordPerm rv) * _)) =
          _ * (g i (wordPerm (j :: rv)) * (g j (wordPerm rv) * _))
        have := hb i j (wordPerm rv) hj
        simp only [wp_cons]
        simp only [← mul_assoc] at this ⊢
        rw [this]
    intro l l' h0 h1 h2 e
    have h0' : l'.length = N + 1 := by rw [h2, ← e, ← h1, h0]
    match l, l', h0, h0' with
    | i :: l, j :: l', h0, h0' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h0 h0'
      rcases lt_trichotomy i.val.val j.val.val with hc | hc | hc
      · exact key i j l l' hc h0 h1 h2 e
      · have : i = j := Subtype.ext (Fin.ext hc)
        subst this
        rw [wp_cons, wp_cons] at e
        have e' := mul_left_cancel e
        change g i (wordPerm l) * FW g l = g i (wordPerm l') * FW g l'
        rw [e', ih l l' h0 (red_cons h1).1 (red_cons h2).1 e']
      · exact (key j i l' l hc h0' h2 h1 e.symm).symm

end permpart
section heckepart

variable {n : ℕ} {q : ℂ}

theorem hT_sq (i : Adjacent n) : heckeT q i * heckeT q i = (q - q⁻¹) • heckeT q i + 1 := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := FiniteHeckeRelations n q) (Or.inl ⟨i, rfl, rfl⟩)
  simpa [heckeT] using h

theorem hT_dist (i j : Adjacent n) (hij : i.val.val + 1 < j.val.val ∨ j.val.val + 1 < i.val.val) :
    heckeT q i * heckeT q j = heckeT q j * heckeT q i := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := FiniteHeckeRelations n q)
    (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩))
  simpa [heckeT] using h

theorem hT_braid (i j : Adjacent n) (hij : j.val.val = i.val.val + 1) :
    heckeT q i * heckeT q j * heckeT q i = heckeT q j * heckeT q i * heckeT q j := by
  have h := RingQuot.mkAlgHom_rel ℂ (s := FiniteHeckeRelations n q)
    (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩))
  simpa [heckeT] using h

theorem hw_FW (l : List (Adjacent n)) : heckeWord q l = FW (fun i _ => heckeT q i) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change _ = heckeT q i * FW _ l
    rw [← ih]; simp [heckeWord]

theorem hw_append (l l' : List (Adjacent n)) :
    heckeWord q (l ++ l') = heckeWord q l * heckeWord q l' := by simp [heckeWord]

theorem hw_cons (i : Adjacent n) (l : List (Adjacent n)) :
    heckeWord q (i :: l) = heckeT q i * heckeWord q l := by simp [heckeWord]

theorem hw_mats (r : ReducedExpressions n) (l l' : List (Adjacent n)) (h1 : Red l) (h2 : Red l')
    (e : wordPerm l = wordPerm l') : heckeWord q l = heckeWord q l' := by
  rw [hw_FW, hw_FW]
  refine mats r _ ?_ ?_ _ l l' rfl h1 h2 e
  · intro i j _ h; exact hT_dist i j (Or.inl h)
  · intro i j _ h; simpa only [mul_assoc] using hT_braid (q := q) i j h

/-- The scalar in the evaluated intertwiner. -/
def cf (q x y : ℂ) : ℂ := (q - q⁻¹) * y / (y - x)

theorem cf_ybe (q x y z : ℂ) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) :
    cf q x y * cf q x z + cf q x z * cf q y z - (q - q⁻¹) * cf q x z = cf q x y * cf q y z := by
  have a1 : y - x ≠ 0 := sub_ne_zero.mpr h1.symm
  have a2 : z - x ≠ 0 := sub_ne_zero.mpr h2.symm
  have a3 : z - y ≠ 0 := sub_ne_zero.mpr h3.symm
  unfold cf
  generalize q - q⁻¹ = h
  field_simp
  ring

theorem pw_mul (v w : Equiv.Perm (Fin n)) (t : Fin n → ℂ) :
    permuteWeight (v * w) t = permuteWeight v (permuteWeight w t) := by
  funext j
  simp [permuteWeight, Equiv.Perm.mul_def]

theorem pw_simple (t : Fin n → ℂ) (i : Adjacent n) (j : Fin n) :
    permuteWeight (simplePerm i) t j = t (simplePerm i j) := by
  simp [permuteWeight, simplePerm]

theorem pw_inj (w : Equiv.Perm (Fin n)) (t : Fin n → ℂ) (ht : Function.Injective t) :
    Function.Injective (permuteWeight w t) := ht.comp w.symm.injective

/-- The local factor. -/
def tg (q : ℂ) (t : Fin n → ℂ) (i : Adjacent n) (u : Equiv.Perm (Fin n)) : FiniteHecke n q :=
  heckeT q i - algebraMap ℂ (FiniteHecke n q)
    (cf q (permuteWeight u t i.val) (permuteWeight u t (nextPosition i)))

theorem tw_FW (l : List (Adjacent n)) (t : Fin n → ℂ) :
    tauEvaluatedWord q l t = FW (tg q t) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change _ = tg q t i _ * FW _ l
    rw [← ih]; rfl

theorem tw_append (l l' : List (Adjacent n)) (t : Fin n → ℂ) :
    tauEvaluatedWord q (l ++ l') t =
      tauEvaluatedWord q l (permuteWeight (wordPerm l') t) * tauEvaluatedWord q l' t := by
  induction l with
  | nil => simp [tauEvaluatedWord]
  | cons i l ih =>
    simp only [List.cons_append, tauEvaluatedWord, ih, wp_append, pw_mul, mul_assoc]

theorem yb_alg {H : Type*} [Ring H] [Algebra ℂ H] (S T : H) (h a p r : ℂ)
    (hS : S * S = h • S + 1) (hT : T * T = h • T + 1) (hb : S * T * S = T * S * T)
    (hy : a * p + p * r - h * p = a * r) :
    (S - algebraMap ℂ H r) * ((T - algebraMap ℂ H p) * (S - algebraMap ℂ H a)) =
    (T - algebraMap ℂ H a) * ((S - algebraMap ℂ H p) * (T - algebraMap ℂ H r)) := by
  simp only [Algebra.algebraMap_eq_smul_one]
  have e1 : (S - r • (1 : H)) * ((T - p • (1 : H)) * (S - a • (1 : H))) =
      S * T * S - a • (S * T) - p • (S * S) + (p * a) • S - r • (T * S) + (r * a) • T + (r * p) • S
        - (r * p * a) • (1 : H) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, mul_assoc]
    module
  have e2 : (T - a • (1 : H)) * ((S - p • (1 : H)) * (T - r • (1 : H))) =
      T * S * T - r • (T * S) - p • (T * T) + (p * r) • T - a • (S * T) + (a * r) • S + (a * p) • T
        - (r * p * a) • (1 : H) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, mul_assoc]
    module
  rw [e1, e2, hS, hT, hb]
  have h1 : (r * a) • T = (a * p + p * r - h * p) • T := by rw [hy, mul_comm]
  have h2 : (a * r) • S = (a * p + p * r - h * p) • S := by rw [hy]
  rw [h1, h2]
  module

theorem tw_mats (r : ReducedExpressions n) (t : Fin n → ℂ) (ht : Function.Injective t)
    (l l' : List (Adjacent n)) (h1 : Red l) (h2 : Red l')
    (e : wordPerm l = wordPerm l') : tauEvaluatedWord q l t = tauEvaluatedWord q l' t := by
  rw [tw_FW, tw_FW]
  refine mats r _ ?_ ?_ _ l l' rfl h1 h2 e
  · intro i j u h
    have f1 : simplePerm i j.val = j.val := sp_fix i _ (by omega) (by omega)
    have f2 : simplePerm i (nextPosition j) = nextPosition j :=
      sp_fix i _ (by simp only [nextPosition]; omega) (by simp only [nextPosition]; omega)
    have f3 : simplePerm j i.val = i.val := sp_fix j _ (by omega) (by omega)
    have f4 : simplePerm j (nextPosition i) = nextPosition i :=
      sp_fix j _ (by simp only [nextPosition]; omega) (by simp only [nextPosition]; omega)
    unfold tg
    simp only [pw_mul, pw_simple, f1, f2, f3, f4]
    generalize cf q _ _ = a
    generalize cf q _ _ = b
    simp only [mul_sub, sub_mul, hT_dist i j (Or.inl h), ← map_mul, mul_comm a b,
      Algebra.commutes]
    abel
  · intro i j u h
    have n1 : nextPosition i = j.val := Fin.ext h.symm
    have f0 : simplePerm i i.val = j.val := by rw [sp_left, n1]
    have f1 : simplePerm i j.val = i.val := by rw [← n1, sp_right]
    have f2 : simplePerm i (nextPosition j) = nextPosition j :=
      sp_fix i _ (by simp only [nextPosition]; omega) (by simp only [nextPosition]; omega)
    have f3 : simplePerm j i.val = i.val := sp_fix j _ (by omega) (by omega)
    have hs := pw_inj u t ht
    have b1 : i.val ≠ j.val := fun e => by have := congrArg Fin.val e; omega
    have b2 : i.val ≠ nextPosition j := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    unfold tg
    simp only [pw_mul, pw_simple, n1, f0, f1, f2, f3, sp_left, sp_right]
    exact yb_alg _ _ (q - q⁻¹) _ _ _ (hT_sq i) (hT_sq j) (hT_braid i j h)
      (cf_ybe q _ _ _ (hs.ne b1) (hs.ne b2) (hs.ne (next_ne j)))

theorem wd_inj (l : List (Adjacent n)) (t : Fin n → ℂ) (ht : Function.Injective t) :
    WordDefined l t := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ⟨(pw_inj _ t ht).ne (next_ne i), ih⟩

end heckepart
section mainpart

variable {n : ℕ} {q : ℂ}

def lt' (k : ℕ) (h : k + 1 < n) : Adjacent n := ⟨⟨k, by omega⟩, h⟩

/-- The descending word `[m-1, ..., k]`. -/
def D (n : ℕ) : ℕ → ℕ → List (Adjacent n)
  | 0, _ => []
  | m + 1, k => if h : k ≤ m ∧ m + 1 < n then lt' m h.2 :: D n m k else []

theorem D_succ (m k : ℕ) (h : k ≤ m) (hm : m + 1 < n) :
    D n (m + 1) k = lt' m hm :: D n m k := by rw [D, dif_pos ⟨h, hm⟩]

theorem D_self (m : ℕ) : D n m m = [] := by
  cases m with
  | zero => rfl
  | succ m => rw [D, dif_neg (by omega)]

theorem D_len (m k : ℕ) (hk : k ≤ m) (hm : m < n) : (D n m k).length = m - k := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rcases Nat.lt_or_ge m k with h | h
    · have : k = m + 1 := by omega
      subst this; simp [D_self]
    · rw [D_succ m k h hm, List.length_cons, ih h (by omega)]; omega

theorem D_right (m k : ℕ) (hk : k < m) (hm : m < n) :
    D n m k = D n m (k + 1) ++ [lt' k (by omega)] := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [D_succ m k (by omega) hm]
    rcases Nat.lt_or_ge k m with h | h
    · rw [D_succ m (k + 1) h hm, ih h (by omega)]; rfl
    · have : k = m := by omega
      subst this; rw [D_self, D_self]; rfl

theorem D_val (m k : ℕ) (hk : k ≤ m) (hm : m < n) (j : Fin n) :
    (wordPerm (D n m k) j).val =
      if j.val = k then m else if k < j.val ∧ j.val ≤ m then j.val - 1 else j.val := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp only [D, wordPerm, List.map_nil, List.prod_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rcases Nat.lt_or_ge m k with h | h
    · have : k = m + 1 := by omega
      subst this
      simp only [D_self, wordPerm, List.map_nil, List.prod_nil, Equiv.Perm.one_apply]
      split_ifs <;> omega
    · rw [D_succ m k h hm, wp_cons, Equiv.Perm.mul_apply, sp_val, ih h (by omega)]
      simp only [lt']
      split_ifs <;> omega

/-- Permutations fixing every position `≥ m`. -/
def W (n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun v => ∀ j : Fin n, m ≤ j.val → v j = j)

theorem mem_W {m : ℕ} {v : Equiv.Perm (Fin n)} : v ∈ W n m ↔ ∀ j : Fin n, m ≤ j.val → v j = j := by
  simp [W]

theorem W_lt {m : ℕ} {v : Equiv.Perm (Fin n)} (hv : v ∈ W n m) (j : Fin n) (hj : j.val < m) :
    (v j).val < m := by
  by_contra h
  have := v.injective (mem_W.mp hv (v j) (by omega))
  rw [this] at h; exact h hj

theorem W_len {m k : ℕ} (hk : k ≤ m) (hm : m < n) {v : Equiv.Perm (Fin n)} (hv : v ∈ W n m) :
    permLength (v * wordPerm (D n m k)) = permLength v + (m - k) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction c generalizing k with
  | zero => simp [D_self, wordPerm]
  | succ c ih =>
    have ih' := ih (k := k + 1) (by omega) (by rwa [show k + 1 + c = k + (c + 1) by ring])
    rw [show k + 1 + c = k + (c + 1) by ring] at ih'
    rw [D_right _ k (by omega) hm, wp_append, ← mul_assoc]
    have : wordPerm [lt' k (by omega : k + 1 < n)] = simplePerm (lt' k (by omega)) := by
      simp [wordPerm]
    rw [this, len_right, ih']
    · omega
    · have h1 : wordPerm (D n (k + (c + 1)) (k + 1)) (lt' k (by omega : k + 1 < n)).val =
          (lt' k (by omega)).val := by
        apply Fin.ext; rw [D_val _ _ (by omega) hm]; simp [lt']
      have h2 : wordPerm (D n (k + (c + 1)) (k + 1)) (nextPosition (lt' k (by omega : k + 1 < n))) =
          ⟨k + (c + 1), hm⟩ := by
        apply Fin.ext; rw [D_val _ _ (by omega) hm]; simp [lt', nextPosition]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2, mem_W.mp hv ⟨k + (c + 1), hm⟩ le_rfl,
        Fin.lt_def]
      exact W_lt hv _ (by simp [lt'])

theorem W_mul {m k : ℕ} (hk : k ≤ m) (hm : m < n) {v : Equiv.Perm (Fin n)} (hv : v ∈ W n m) :
    v * wordPerm (D n m k) ∈ W n (m + 1) := by
  rw [mem_W]
  intro j hj
  have : wordPerm (D n m k) j = j := by
    apply Fin.ext; rw [D_val _ _ hk hm]; split_ifs <;> omega
  rw [Equiv.Perm.mul_apply, this]
  exact mem_W.mp hv j (by omega)

theorem D_at (m k : ℕ) (hk : k ≤ m) (hm : m < n) :
    wordPerm (D n m k) ⟨k, by omega⟩ = ⟨m, hm⟩ := by
  apply Fin.ext; rw [D_val _ _ hk hm]; simp

theorem W_dec {m : ℕ} (hm : m < n) {v : Equiv.Perm (Fin n)} (hv : v ∈ W n (m + 1)) :
    ((v⁻¹ ⟨m, hm⟩).val ≤ m) ∧ v * (wordPerm (D n m (v⁻¹ ⟨m, hm⟩).val))⁻¹ ∈ W n m := by
  have h1 : (v⁻¹ ⟨m, hm⟩).val ≤ m := by
    by_contra h
    have := mem_W.mp hv (v⁻¹ ⟨m, hm⟩) (by omega)
    rw [show v (v⁻¹ ⟨m, hm⟩) = ⟨m, hm⟩ by simp] at this
    rw [← this] at h; exact h le_rfl
  refine ⟨h1, mem_W.mpr ?_⟩
  intro j hj
  rw [Equiv.Perm.mul_apply]
  rcases Nat.lt_or_ge m j.val with h | h
  · have : wordPerm (D n m (v⁻¹ ⟨m, hm⟩).val) j = j := by
      apply Fin.ext; rw [D_val _ _ h1 hm]; split_ifs <;> omega
    rw [Equiv.Perm.inv_eq_iff_eq.mpr this.symm]
    exact mem_W.mp hv j (by omega)
  · have e : j = ⟨m, hm⟩ := Fin.ext (by simp; omega)
    have := D_at m _ h1 hm
    rw [e, Equiv.Perm.inv_eq_iff_eq.mpr this.symm]
    simp

theorem W_sum {H : Type*} [AddCommMonoid H] (m : ℕ) (hm : m < n) (f : Equiv.Perm (Fin n) → H) :
    ∑ v ∈ W n (m + 1), f v =
      ∑ k ∈ Finset.range (m + 1), ∑ v ∈ W n m, f (v * wordPerm (D n m k)) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => p.2 * wordPerm (D n m p.1))
    (fun v _ => ((v⁻¹ ⟨m, hm⟩).val, v * (wordPerm (D n m (v⁻¹ ⟨m, hm⟩).val))⁻¹)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, v⟩ h
    rw [Finset.mem_product, Finset.mem_range] at h
    exact W_mul (by have := h.1; simp only at this; omega) hm h.2
  · intro v hv
    have := W_dec hm hv
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨by have := this.1; simp only; omega, this.2⟩
  · rintro ⟨k, v⟩ h
    rw [Finset.mem_product, Finset.mem_range] at h
    obtain ⟨h1, h2⟩ := h
    simp only at h1 h2
    have e : ((v * wordPerm (D n m k))⁻¹ ⟨m, hm⟩) = ⟨k, by omega⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply, D_at m k (by omega) hm]
      exact (mem_W.mp h2 _ le_rfl).symm
    simp only [e, mul_inv_cancel_right]
  · intro v _; simp
  · intros; rfl

theorem W_bound (m : ℕ) (hm : m ≤ n) : ∀ v ∈ W n m, permLength v ≤ m.choose 2 := by
  induction m with
  | zero =>
    intro v hv
    have : v = 1 := Equiv.ext fun j => mem_W.mp hv j (Nat.zero_le _)
    rw [this, len_one]; simp
  | succ m ih =>
    intro v hv
    obtain ⟨h1, h2⟩ := W_dec hm hv
    have := W_len h1 hm h2
    rw [inv_mul_cancel_right] at this
    have h3 := ih (by omega) _ h2
    have h4 : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    omega

theorem red_r (r : ReducedExpressions n) (w : Equiv.Perm (Fin n)) : Red (r w).val := by
  unfold Red; rw [(r w).property.1]; exact (r w).property.2

/-- The claimed expansion for the parabolic subgroup on the first `m` letters. -/
def P (q : ℂ) (r : ReducedExpressions n) (m : ℕ) : FiniteHecke n q :=
  ∑ v ∈ W n m, ((-q) ^ m.choose 2 * ((-q)⁻¹) ^ permLength v) • heckeWord q (r v).val

theorem gq (hq : GenericParameter q) (k : ℕ) (hk : 0 < k) : q ^ (2 * k) - 1 ≠ 0 :=
  sub_ne_zero.mpr (hq.2 _ (by omega))

/-- The scalar occurring at the letter `k` of the descending word. -/
theorem up_factor (a : ℂ) (ha : a ≠ 0) (hq : GenericParameter q) (t : Fin n → ℂ) (m : ℕ) (hm : m + 1 < n)
    (ht : ∀ j : Fin n, j.val ≤ m + 1 → t j = a * q ^ (2 * j.val)) :
    tauEvaluatedWord q (D n (m + 1) 0) t =
      (heckeT q (lt' m hm) - algebraMap ℂ (FiniteHecke n q)
        ((q - q⁻¹) * q ^ (2 * (m + 1)) / (q ^ (2 * (m + 1)) - 1))) *
        tauEvaluatedWord q (D n m 0) t := by
  rw [D_succ m 0 (Nat.zero_le _) hm]
  simp only [tauEvaluatedWord]
  have h1 : permuteWeight (wordPerm (D n m 0)) t (lt' m hm).val = a := by
    have e := D_at m 0 (Nat.zero_le _) (by omega : m < n)
    have : (lt' m hm).val = wordPerm (D n m 0) ⟨0, by omega⟩ := e.symm
    rw [this]
    simp only [permuteWeight, Equiv.symm_apply_apply]
    rw [ht _ (by simp)]; simp
  have h2 : permuteWeight (wordPerm (D n m 0)) t (nextPosition (lt' m hm)) =
      a * q ^ (2 * (m + 1)) := by
    have : wordPerm (D n m 0) (nextPosition (lt' m hm)) = nextPosition (lt' m hm) := by
      apply Fin.ext; rw [D_val _ _ (Nat.zero_le _) (by omega)]; simp [lt', nextPosition]
    have h3 : (wordPerm (D n m 0)).symm (nextPosition (lt' m hm)) = nextPosition (lt' m hm) := by
      rw [Equiv.symm_apply_eq]; exact this.symm
    simp only [permuteWeight]
    rw [h3, ht _ (by simp [lt', nextPosition])]; simp [lt', nextPosition]
  rw [h1, h2]
  congr 3
  have := gq hq (m + 1) (by omega)
  have h5 : a * q ^ (2 * (m + 1)) - a = a * (q ^ (2 * (m + 1)) - 1) := by ring
  rw [h5]
  field_simp

theorem aM (c : ℂ) (G : FiniteHecke n q) : G * algebraMap ℂ (FiniteHecke n q) c = c • G := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

theorem ssub (c d : ℂ) (G : FiniteHecke n q) : c • G - d • G = (c - d) • G := (sub_smul c d G).symm

theorem absorb (a : ℂ) (ha : a ≠ 0) (hq : GenericParameter q) (t : Fin n → ℂ) (m : ℕ) (hm : m < n)
    (ht : ∀ j : Fin n, j.val ≤ m → t j = a * q ^ (2 * j.val)) (G : FiniteHecke n q)
    (hG : ∀ i : Adjacent n, i.val.val < m → G * heckeT q i = (-q⁻¹) • G) :
    G * tauEvaluatedWord q (D n m 0) t =
      ((-q⁻¹) ^ m * (q ^ (2 * (m + 1)) - 1) / (q ^ 2 - 1)) • G := by
  have hq2 : q ^ 2 - 1 ≠ 0 := gq hq 1 (by omega)
  induction m with
  | zero =>
    simp only [D, tauEvaluatedWord, mul_one, pow_zero, one_mul, zero_add]
    rw [div_self hq2, one_smul]
  | succ m ih =>
    rw [up_factor a ha hq t m hm ht, ← mul_assoc, mul_sub, hG (lt' m hm) (by simp [lt']),
      aM, ssub, smul_mul_assoc,
      ih (by omega) (fun j hj => ht j (by omega)) (fun i hi => hG i (by omega)), smul_smul]
    congr 1
    have h1 := gq hq (m + 1) (by omega)
    have h0 := hq.1
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, pow_add q]
    generalize q ^ (2 * (m + 1)) = z at *
    rw [pow_succ (-q⁻¹) m]
    generalize (-q⁻¹) ^ m = b
    field_simp
    ring

theorem expand (a : ℂ) (ha : a ≠ 0) (hq : GenericParameter q) (t : Fin n → ℂ) (m : ℕ) (hm : m < n)
    (ht : ∀ j : Fin n, j.val ≤ m → t j = a * q ^ (2 * j.val)) (G : FiniteHecke n q)
    (hG : ∀ i : Adjacent n, i.val.val + 1 < m → G * heckeT q i = (-q⁻¹) • G) :
    G * tauEvaluatedWord q (D n m 0) t =
      ∑ k ∈ Finset.range (m + 1), (-q) ^ k • (G * heckeWord q (D n m k)) := by
  have hq2 : q ^ 2 - 1 ≠ 0 := gq hq 1 (by omega)
  induction m generalizing G with
  | zero => simp [D, tauEvaluatedWord, heckeWord]
  | succ m ih =>
    rw [up_factor a ha hq t m hm ht, Finset.sum_range_succ, D_self, ← mul_assoc, mul_sub, sub_mul,
      ih (by omega) (fun j hj => ht j (by omega)) (G * heckeT q (lt' m hm)) (fun i hi => by
        rw [mul_assoc, hT_dist _ i (Or.inr (by simpa [lt'] using hi)), ← mul_assoc,
          hG i (by omega), smul_mul_assoc]),
      aM, smul_mul_assoc,
      absorb a ha hq t m (by omega) (fun j hj => ht j (by omega)) G (fun i hi => hG i (by omega)),
      smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [D_succ m k (by omega) hm, hw_cons, mul_assoc]
    · simp only [heckeWord, List.map_nil, List.prod_nil, mul_one]
      congr 1
      have h1 := gq hq (m + 1) (by omega)
      have h0 := hq.1
      have e : q ^ (2 * (m + 1)) = q ^ (m + 1) * q ^ (m + 1) := by rw [← pow_add]; ring_nf
      have e3 : (-q⁻¹) ^ m = (-1) ^ m * (q ^ m)⁻¹ := by rw [neg_pow, inv_pow]
      have e4 : (-q) ^ (m + 1) = (-1) ^ m * (-1) * (q ^ m * q) := by
        rw [neg_pow, pow_succ, pow_succ]
      have h6 : q ^ m ≠ 0 := pow_ne_zero _ h0
      rw [e3, e4]
      rw [show (q - q⁻¹) * q ^ (2 * (m + 1)) / (q ^ (2 * (m + 1)) - 1) *
        ((-1) ^ m * (q ^ m)⁻¹ * (q ^ (2 * (m + 1)) - 1) / (q ^ 2 - 1)) =
        (q - q⁻¹) * q ^ (2 * (m + 1)) * ((-1) ^ m * (q ^ m)⁻¹) / (q ^ 2 - 1) by
          field_simp]
      rw [e, pow_succ]
      field_simp

def IsLong (m : ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, (w j).val = if j.val < m then m - 1 - j.val else j.val

theorem main (hq : GenericParameter q) (r : ReducedExpressions n) (m : ℕ) (hm : m ≤ n) :
    ∀ (a : ℂ), a ≠ 0 → ∀ t : Fin n → ℂ, Function.Injective t →
      (∀ j : Fin n, j.val < m → t j = a * q ^ (2 * j.val)) →
      ∀ w, IsLong m w → ∀ l, Red l → wordPerm l = w → tauEvaluatedWord q l t = P q r m := by
  have h0 := hq.1
  induction m with
  | zero =>
    intro a _ t _ _ w hw l hl e
    have hw1 : w = 1 := Equiv.ext fun j => Fin.ext (by rw [hw j]; simp)
    have hl0 : l = [] := by
      rw [← List.length_eq_zero_iff, hl, e, hw1, len_one]
    have hW : W n 0 = {1} := by
      ext v
      rw [mem_W, Finset.mem_singleton]
      constructor
      · intro h; exact Equiv.ext fun j => h j (Nat.zero_le _)
      · rintro rfl j _; rfl
    have hr : (r 1).val = [] := by
      rw [← List.length_eq_zero_iff, (r 1).property.2, len_one]
    rw [hl0, P, hW, Finset.sum_singleton, hr, len_one]
    simp [tauEvaluatedWord, heckeWord]
  | succ m ih =>
    intro a ha t ht hta w hw l hl e
    have hmn : m < n := hm
    set c := wordPerm (D n m 0) with hc
    set w' := w * c⁻¹ with hw'
    have hc1 : ∀ j : Fin n, (c j).val = if j.val = 0 then m else if 0 < j.val ∧ j.val ≤ m
        then j.val - 1 else j.val := fun j => D_val m 0 (Nat.zero_le _) hmn j
    have hwl : IsLong m w' := by
      intro j
      obtain ⟨i, rfl⟩ := c.surjective j
      rw [hw', Equiv.Perm.mul_apply, show c⁻¹ (c i) = i by simp, hw i, hc1 i]
      split_ifs <;> omega
    have hwW : w' ∈ W n m := mem_W.mpr fun j hj => Fin.ext (by
      rw [hwl j, if_neg (by omega)])
    set t' := permuteWeight c t with ht'
    have ht'i : Function.Injective t' := pw_inj c t ht
    have ht'a : ∀ j : Fin n, j.val < m → t' j = (a * q ^ 2) * q ^ (2 * j.val) := by
      intro j hj
      have : c.symm j = ⟨j.val + 1, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [hc1]; simp; omega
      rw [ht']
      simp only [permuteWeight]
      rw [this, hta _ (by simp; omega)]
      simp only
      ring
    have IH := ih (by omega) (a * q ^ 2) (mul_ne_zero ha (pow_ne_zero _ h0)) t' ht'i ht'a w' hwl
    -- absorption
    have hG : ∀ i : Adjacent n, i.val.val + 1 < m →
        P q r m * heckeT q i = (-q⁻¹) • P q r m := by
      intro i hi
      have hlt : w' (nextPosition i) < w' i.val := by
        have u1 := hwl (nextPosition i)
        have u2 := hwl i.val
        rw [if_pos (show (nextPosition i).val < m from hi)] at u1
        rw [if_pos (by omega)] at u2
        have u3 : (nextPosition i).val = i.val.val + 1 := rfl
        rw [Fin.lt_def]; omega
      have hL := len_right' w' i hlt
      have e1 : wordPerm ((r (w' * simplePerm i)).val ++ [i]) = w' := by
        rw [wp_append, (r _).property.1, mul_assoc]
        simp [wordPerm, sp_sq]
      have e2 : Red ((r (w' * simplePerm i)).val ++ [i]) := by
        unfold Red
        rw [e1, List.length_append, (r _).property.2, List.length_singleton, hL]
      rw [← IH _ e2 e1, tw_append, mul_assoc]
      have e3 : tauEvaluatedWord q [i] t' = heckeT q i - algebraMap ℂ (FiniteHecke n q) q := by
        have hwp : permuteWeight (wordPerm ([] : List (Adjacent n))) t' = t' := rfl
        simp only [tauEvaluatedWord, mul_one, hwp]
        congr 2
        rw [ht'a i.val (by omega), ht'a (nextPosition i) (by simp only [nextPosition]; omega)]
        have hq2 : q ^ 2 - 1 ≠ 0 := gq hq 1 (by omega)
        simp only [nextPosition]
        have h7 : a * q ^ 2 * q ^ (2 * (i.val.val + 1)) - a * q ^ 2 * q ^ (2 * i.val.val) =
          a * q ^ 2 * q ^ (2 * i.val.val) * (q ^ 2 - 1) := by ring
        have h8 : q ^ (2 * i.val.val) ≠ 0 := pow_ne_zero _ h0
        rw [h7, show 2 * (i.val.val + 1) = 2 * i.val.val + 2 by ring, pow_add]
        field_simp
      rw [e3, ← mul_smul_comm]
      congr 1
      rw [sub_mul, hT_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
        smul_smul, neg_mul, inv_mul_cancel₀ h0]
      module
    -- replace the word
    have k1 : wordPerm ((r w').val ++ D n m 0) = w := by
      rw [wp_append, (r _).property.1, ← hc, hw', inv_mul_cancel_right]
    have k2 : ∀ v ∈ W n m, ∀ k ≤ m, Red ((r v).val ++ D n m k) := by
      intro v hv k hk
      unfold Red
      rw [wp_append, (r _).property.1, W_len hk hmn hv, List.length_append, (r _).property.2,
        D_len m k hk hmn]
    rw [tw_mats r t ht l _ hl (k2 w' hwW 0 (Nat.zero_le _)) (e.trans k1.symm), tw_append, ← hc,
      ← ht', IH _ (red_r r w') (r w').property.1,
      expand a ha hq t m hmn (fun j hj => hta j (by omega)) _ hG, P, P, W_sum m hmn]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [smul_mul_assoc, smul_smul, ← hw_append, W_len (by omega) hmn hv,
      hw_mats r _ (r (v * wordPerm (D n m k))).val (k2 v hv k (by omega))
        (red_r r _) (by rw [wp_append, (r _).property.1, (r _).property.1])]
    congr 1
    have h4 : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
    rw [h4, Nat.add_sub_cancel_left, pow_add, pow_add, pow_add, inv_pow _ d]
    have : (-q) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h0)
    field_simp

end mainpart

theorem solution
    (n : ℕ) (hn : 0 < n) (q : ℂ) (hq : GenericParameter q)
    (a : ℂ) (ha : a ≠ 0) (r : ReducedExpressions n) :
    WordDefined (r (Fin.revPerm : Equiv.Perm (Fin n))).val (progressionWeight q a) ∧
    tauEvaluatedWord q (r (Fin.revPerm : Equiv.Perm (Fin n))).val
      (progressionWeight q a) =
      ∑ w : Equiv.Perm (Fin n),
        ((-q) ^ (n.choose 2 - permLength w)) • heckeWord q (r w).val := by
  have h0 := hq.1
  have hlt : ∀ i j : Fin n, i.val < j.val → (progressionWeight q a : Fin n → ℂ) i ≠
      progressionWeight q a j := by
    intro i j hij h
    unfold progressionWeight at h
    have h1 := mul_left_cancel₀ ha h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    rw [hd, show 2 * (i.val + d + 1) = 2 * i.val + 2 * (d + 1) by ring, pow_add] at h1
    have h2 : q ^ (2 * (d + 1)) = 1 :=
      mul_left_cancel₀ (pow_ne_zero (2 * i.val) h0) (by rw [← h1, mul_one])
    exact hq.2 _ (by omega) h2
  have hinj : Function.Injective (progressionWeight q a : Fin n → ℂ) := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h1 | h1
    · exact hlt i j h1 h
    · exact hlt j i h1 h.symm
  refine ⟨wd_inj _ _ hinj, ?_⟩
  have hl : IsLong n (Fin.revPerm : Equiv.Perm (Fin n)) := by
    intro j
    rw [if_pos j.isLt, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [main hq r n le_rfl a ha _ hinj (fun j _ => rfl) _ hl _ (red_r r _)
    (r _).property.1, P]
  have hW : W n n = Finset.univ := by
    ext v; rw [mem_W]; simp only [Finset.mem_univ, iff_true]
    intro j hj; exact absurd j.isLt (by omega)
  have hb := W_bound n (le_refl n)
  rw [hW] at hb ⊢
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  rw [pow_sub₀ _ (neg_ne_zero.mpr h0) (hb v hv), inv_pow]
