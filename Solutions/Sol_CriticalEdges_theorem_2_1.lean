import Mathlib
import Definitions.Def_CriticalEdges_Setting
import Definitions.Def_CriticalEdges_Gamma
import Definitions.Def_CriticalEdges_BlockConstruction
import Definitions.Def_CriticalEdges_LayeredConstruction

open CriticalEdges Finset

namespace Eq5

/-- labels of the layered construction as natural numbers -/
def lv (m : ℕ) : Option (Fin m) → Option (Fin m) → ℕ
  | some i, some j => max 1 (min (i.val + 1) (j.val + 1) - 1)
  | some i, none => i.val + 1
  | none, some j => j.val + 1
  | none, none => m + 1

def idx (m : ℕ) : Option (Fin m) → ℕ
  | some i => i.val + 1
  | none => m + 1

lemma lv_symm (m : ℕ) (x y : Option (Fin m)) : lv m x y = lv m y x := by
  cases x <;> cases y <;> simp [lv, min_comm]

lemma entry_eq (m : ℕ) (x y : Option (Fin m)) :
    ((layeredLabels m).entry x y : ℕ) = lv m x y := by
  cases x <;> cases y <;> rfl

lemma idx_inj (m : ℕ) {x y : Option (Fin m)} (h : idx m x = idx m y) : x = y := by
  rcases x with _ | i <;> rcases y with _ | j <;> simp only [idx] at h
  · rfl
  · have := j.isLt; omega
  · have := i.isLt; omega
  · exact congrArg some (Fin.ext (by omega))

section core
variable {V : Type*}
variable (m : ℕ) (p : V → Option (Fin m)) (π : V → V)

def bl (v : V) : ℕ := lv m (p v) (p (π v))

def crit (u v : V) : Prop := lv m (p u) (p v) < max (bl m p π u) (bl m p π v)

instance (u v : V) : Decidable (crit m p π u v) := by unfold crit; infer_instance

lemma crit_symm (u v : V) : crit m p π u v ↔ crit m p π v u := by
  unfold crit; rw [lv_symm, max_comm]

lemma bl_le (v : V) : bl m p π v ≤ idx m (p v) := by
  unfold bl
  rcases p v with _ | ⟨i, hi⟩ <;> rcases p (π v) with _ | ⟨j, hj⟩ <;> simp only [lv, idx] <;> omega

lemma bl_R (v : V) (hv : p v = none) : bl m p π v = idx m (p (π v)) := by
  unfold bl; rw [hv]; rcases p (π v) with _ | j <;> rfl

lemma crit_AR (u v : V) (hu : p u ≠ none) (hv : p v = none) :
    crit m p π u v ↔ idx m (p u) < idx m (p (π v)) := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu
  have h1 := bl_le m p π u
  unfold crit
  rw [bl_R m p π v hv]
  rw [hi] at h1 ⊢
  rw [hv]
  simp only [lv, idx] at h1 ⊢
  rw [lt_max_iff]
  omega

lemma not_crit_RR (u v : V) (hu : p u = none) (hv : p v = none) : ¬ crit m p π u v := by
  have h1 := bl_le m p π u
  have h2 := bl_le m p π v
  unfold crit
  rw [hu] at h1 ⊢
  rw [hv] at h2 ⊢
  simp only [lv, idx] at h1 h2 ⊢
  rw [lt_max_iff]
  omega

lemma crit_of_X (u v : V) (i : Fin m) (hu : p u = some i) (hi : i.val ≠ 0)
    (hπu : p (π u) = none) (hv : p v ≠ none) : crit m p π u v := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hv
  unfold crit bl
  rw [hu, hπu, hj]
  simp only [lv]
  rw [lt_max_iff]
  left
  omega

lemma not_crit_A1 (h0 : 0 < m) (u v : V) (hu : p u = some ⟨0, h0⟩) (hv : p v = some ⟨0, h0⟩) :
    ¬ crit m p π u v := by
  have h1 := bl_le m p π u
  have h2 := bl_le m p π v
  unfold crit
  rw [hu] at h1 ⊢
  rw [hv] at h2 ⊢
  simp only [lv, idx] at h1 h2 ⊢
  rw [lt_max_iff]
  omega

end core


section count
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (m : ℕ) (p : V → Option (Fin m)) (π : V → V)

def Aset : Finset V := univ.filter (fun v => p v ≠ none)
def Rset : Finset V := univ.filter (fun v => p v = none)
def Xset : Finset V := univ.filter (fun v => p v ≠ none ∧ p (π v) = none)
def Yset (h0 : 0 < m) : Finset V :=
  univ.filter (fun v => p v ≠ none ∧ p v ≠ some ⟨0, h0⟩ ∧ p (π v) ≠ none)
def A1set (h0 : 0 < m) : Finset V := univ.filter (fun v => p v = some ⟨0, h0⟩)

def Qset : Finset (V × V) := univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ crit m p π x.1 x.2)
def QAA : Finset (V × V) := (Aset m p).offDiag.filter (fun x => crit m p π x.1 x.2)
def NAA : Finset (V × V) := (Aset m p).offDiag.filter (fun x => ¬ crit m p π x.1 x.2)
def QAR : Finset (V × V) := (Aset m p ×ˢ Rset m p).filter (fun x => crit m p π x.1 x.2)
def QRA : Finset (V × V) := (Rset m p ×ˢ Aset m p).filter (fun x => crit m p π x.1 x.2)
def Tset : Finset (V × V) :=
  (Xset m p π ×ˢ Aset m p).filter (fun x => idx m (p x.1) ≤ idx m (p x.2))
def TY (h0 : 0 < m) : Finset (V × V) :=
  (Yset m p π h0 ×ˢ Aset m p).filter (fun x => idx m (p x.1) ≤ idx m (p x.2))
def Tfull : Finset (V × V) :=
  (Aset m p ×ˢ Aset m p).filter (fun x => idx m (p x.1) ≤ idx m (p x.2))
def Eset : Finset (V × V) := (Aset m p ×ˢ Aset m p).filter (fun x => p x.1 = p x.2)

omit [Fintype V] in
lemma card_swap (s : Finset V) (P : V → V → Prop) [∀ a b, Decidable (P a b)] :
    #((s ×ˢ s).filter (fun x => P x.1 x.2)) = #((s ×ˢ s).filter (fun x => P x.2 x.1)) := by
  apply card_equiv (Equiv.prodComm V V)
  intro x
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  tauto

lemma card_Q : #(Qset m p π) = #(QAA m p π) + #(QAR m p π) + #(QRA m p π) := by
  have hQ : Qset m p π = QAA m p π ∪ (QAR m p π ∪ QRA m p π) := by
    ext x
    simp only [Qset, QAA, QAR, QRA, Aset, Rset, mem_union, mem_filter, mem_univ, true_and,
      mem_offDiag, mem_product]
    have h3 := not_crit_RR m p π x.1 x.2
    have h4 : p x.1 = none → p x.2 ≠ none → x.1 ≠ x.2 := fun a b e => b (e ▸ a)
    have h5 : p x.1 ≠ none → p x.2 = none → x.1 ≠ x.2 := fun a b e => a (e ▸ b)
    tauto
  rw [hQ, card_union_of_disjoint, card_union_of_disjoint, add_assoc]
  · rw [disjoint_left]
    intro x h1 h2
    simp only [QAR, QRA, Aset, Rset, mem_filter, mem_univ, true_and, mem_product] at h1 h2
    tauto
  · rw [disjoint_left]
    intro x h1 h2
    simp only [QAA, QAR, QRA, Aset, Rset, mem_union, mem_filter, mem_univ, true_and,
      mem_product, mem_offDiag] at h1 h2
    tauto

lemma card_QAA : #(QAA m p π) + #(NAA m p π) + #(Aset m p) = #(Aset m p) * #(Aset m p) := by
  have h1 := card_filter_add_card_filter_not (s := (Aset m p).offDiag)
    (fun x : V × V => crit m p π x.1 x.2)
  have h2 := offDiag_card (s := Aset m p)
  have h3 := Nat.le_mul_self #(Aset m p)
  simp only [QAA, NAA]
  omega

lemma card_QRA : #(QRA m p π) = #(QAR m p π) := by
  apply card_equiv (Equiv.prodComm V V)
  intro x
  simp only [QRA, QAR, mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, crit_symm m p π x.1 x.2]
  tauto

lemma idx_lt_of_ne (x : Option (Fin m)) (hx : x ≠ none) : idx m x ≤ m := by
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hx
  simp only [idx]; omega

lemma card_QAR (hπ2 : ∀ v, π (π v) = v) :
    #(QAR m p π) + #(Tset m p π) = #(Aset m p) * #(Rset m p) := by
  have h1 := card_filter_add_card_filter_not (s := Aset m p ×ˢ Rset m p)
    (fun x : V × V => crit m p π x.1 x.2)
  rw [card_product] at h1
  rw [← h1]
  congr 1
  symm
  apply card_nbij' (fun x => (π x.2, x.1)) (fun x => (x.2, π x.1))
  · intro x hx
    rw [mem_coe, mem_filter, mem_product] at hx
    simp only [Aset, Rset, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨hu, hv⟩, hc⟩ := hx
    rw [crit_AR m p π x.1 x.2 hu hv] at hc
    have hle : idx m (p (π x.2)) ≤ idx m (p x.1) := by omega
    have hne : p (π x.2) ≠ none := by
      intro h
      have := idx_lt_of_ne m (p x.1) hu
      rw [h] at hle
      have e : idx m none = m + 1 := rfl
      rw [e] at hle
      omega
    rw [mem_coe]
    simp only [Tset, Xset, Aset, mem_product, mem_filter, mem_univ, true_and, hπ2]
    exact ⟨⟨⟨hne, hv⟩, hu⟩, hle⟩
  · intro x hx
    rw [mem_coe] at hx
    simp only [Tset, Xset, Aset, mem_product, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨⟨hx1, hx2⟩, hu⟩, hle⟩ := hx
    rw [mem_coe]
    simp only [Aset, Rset, mem_product, mem_filter, mem_univ, true_and]
    refine ⟨⟨hu, hx2⟩, ?_⟩
    rw [crit_AR m p π x.2 (π x.1) hu hx2, hπ2]
    omega
  · intro x _
    simp [hπ2]
  · intro x _
    simp [hπ2]

lemma card_NAA (h0 : 0 < m) :
    #(NAA m p π) + #(A1set m p h0 ∪ Yset m p π h0) ≤
      #(A1set m p h0 ∪ Yset m p π h0) * #(A1set m p h0 ∪ Yset m p π h0) := by
  have hsub : NAA m p π ⊆ (A1set m p h0 ∪ Yset m p π h0).offDiag := by
    intro x hx
    simp only [NAA, Aset, mem_filter, mem_offDiag, mem_univ, true_and] at hx
    obtain ⟨⟨h1, h2, h3⟩, hc⟩ := hx
    have key : ∀ u v, p u ≠ none → p v ≠ none → ¬ crit m p π u v →
        u ∈ A1set m p h0 ∪ Yset m p π h0 := by
      intro u v hu hv hcuv
      simp only [A1set, Yset, mem_union, mem_filter, mem_univ, true_and]
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu
      have hi0 : i.val ≠ 0 := by
        intro e
        apply ha
        rw [hi]
        exact congrArg some (Fin.ext e)
      have hπu : p (π u) = none := hb hu ha
      exact hcuv (crit_of_X m p π u v i hi hi0 hπu hv)
    simp only [mem_offDiag]
    refine ⟨key _ _ h1 h2 hc, key _ _ h2 h1 (fun h => hc ((crit_symm m p π _ _).2 h)), h3⟩
  have := card_le_card hsub
  rw [offDiag_card] at this
  have h3 := Nat.le_mul_self #(A1set m p h0 ∪ Yset m p π h0)
  omega

lemma card_T (h0 : 0 < m) : #(Tset m p π) + #(TY m p π h0) ≤ #(Tfull m p) := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro x hx
    simp only [Tset, TY, Tfull, Xset, Yset, Aset, mem_union, mem_filter, mem_product,
      mem_univ, true_and] at hx ⊢
    tauto
  · rw [disjoint_left]
    intro x h1 h2
    simp only [Tset, TY, Xset, Yset, mem_filter, mem_product, mem_univ, true_and] at h1 h2
    tauto

lemma card_Tfull : 2 * #(Tfull m p) = #(Aset m p) * #(Aset m p) + #(Eset m p) := by
  have h1 := card_filter_add_card_filter_not (s := Aset m p ×ˢ Aset m p)
    (fun x : V × V => idx m (p x.1) ≤ idx m (p x.2))
  rw [card_product] at h1
  have h2 := card_filter_add_card_filter_not (s := Tfull m p)
    (fun x : V × V => idx m (p x.1) < idx m (p x.2))
  have h3 : (Tfull m p).filter (fun x : V × V => ¬ idx m (p x.1) < idx m (p x.2)) = Eset m p := by
    ext x
    simp only [Tfull, Eset, mem_filter]
    constructor
    · rintro ⟨⟨hx, h1⟩, h2⟩
      exact ⟨hx, idx_inj m (by omega)⟩
    · rintro ⟨hx, h⟩
      rw [h]
      exact ⟨⟨hx, le_rfl⟩, lt_irrefl _⟩
  have h4 : (Tfull m p).filter (fun x : V × V => idx m (p x.1) < idx m (p x.2)) =
      (Aset m p ×ˢ Aset m p).filter (fun x : V × V => idx m (p x.1) < idx m (p x.2)) := by
    ext x
    simp only [Tfull, mem_filter]
    constructor
    · rintro ⟨⟨hx, _⟩, h2⟩; exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩; exact ⟨⟨hx, h2.le⟩, h2⟩
  have h5 : (Aset m p ×ˢ Aset m p).filter (fun x : V × V => ¬ idx m (p x.1) ≤ idx m (p x.2)) =
      (Aset m p ×ˢ Aset m p).filter (fun x : V × V => idx m (p x.2) < idx m (p x.1)) := by
    ext x
    simp only [mem_filter, not_le]
  have h6 := card_swap (Aset m p) (fun a b => idx m (p a) < idx m (p b))
  rw [h3, h4] at h2
  rw [h5, ← h6] at h1
  simp only [Tfull] at h2 ⊢
  omega


omit [DecidableEq V] in
lemma card_filter_prod (s t : Finset V) (P : V → V → Prop) [∀ a b, Decidable (P a b)] :
    #((s ×ˢ t).filter (fun x => P x.1 x.2)) = ∑ a ∈ s, #(t.filter (fun b => P a b)) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl (fun a _ => (card_filter _ _).symm)

section sizes
variable (q : ℕ)
  (hs : ∀ i : Fin m, #(univ.filter (fun v => p v = some i)) = if i.val = 0 then q else 2 * q)
include hs

omit [DecidableEq V] in
lemma fiber (v : V) (i : Fin m) (hv : p v = some i) :
    #((Aset m p).filter (fun u => p v = p u)) = if i.val = 0 then q else 2 * q := by
  rw [← hs i]
  congr 1
  ext u
  simp only [Aset, mem_filter, mem_univ, true_and, hv]
  constructor
  · rintro ⟨_, h⟩; exact h.symm
  · intro h; exact ⟨by rw [h]; simp, h.symm⟩

omit [DecidableEq V] in
lemma card_A1 (h0 : 0 < m) : #(A1set m p h0) = q := by
  have := hs ⟨0, h0⟩
  simp only at this
  exact this

omit [DecidableEq V] in
lemma card_E (h0 : 0 < m) : #(Eset m p) + q * q = 2 * q * #(Aset m p) := by
  unfold Eset
  have hc := card_filter_prod (Aset m p) (Aset m p) (fun a b => p a = p b)
  rw [hc]
  have h1 : ∑ a ∈ Aset m p, #((Aset m p).filter (fun b => p a = p b)) =
      ∑ a ∈ Aset m p, (if p a = some ⟨0, h0⟩ then q else 2 * q) := by
    refine sum_congr rfl (fun a ha => ?_)
    simp only [Aset, mem_filter, mem_univ, true_and] at ha
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ha
    rw [fiber m p q hs a i hi, hi]
    by_cases h : i.val = 0
    · have : i = ⟨0, h0⟩ := Fin.ext h
      subst this
      simp
    · rw [if_neg h, if_neg]
      intro e
      apply h
      have := Option.some_injective _ e
      rw [this]
  rw [h1, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have h2 : (Aset m p).filter (fun a => p a = some ⟨0, h0⟩) = A1set m p h0 := by
    ext a
    simp only [Aset, A1set, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; simp, h⟩
  have h3 := card_filter_add_card_filter_not (s := Aset m p)
    (fun a => p a = some ⟨0, h0⟩)
  rw [h2, card_A1 m p q hs h0] at h3 ⊢
  rw [← h3]
  ring

lemma card_TYb (h0 : 0 < m) :
    #(Yset m p π h0) * #(Yset m p π h0) + 2 * q * #(Yset m p π h0) ≤ 2 * #(TY m p π h0) := by
  set Y := Yset m p π h0 with hY
  have hYA : ∀ y ∈ Y, y ∈ Aset m p := by
    intro y hy
    simp only [hY, Yset, Aset, mem_filter, mem_univ, true_and] at hy ⊢
    exact hy.1
  let D1 := (Y ×ˢ Aset m p).filter (fun x : V × V => p x.1 = p x.2)
  let D2 := (Y ×ˢ Y).filter (fun x : V × V => idx m (p x.1) < idx m (p x.2))
  have hD : #D1 + #D2 ≤ #(TY m p π h0) := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x hx
      simp only [D1, D2, TY, mem_union, mem_filter, mem_product] at hx ⊢
      rcases hx with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨h1, h2⟩, by rw [h3]⟩
      · exact ⟨⟨h1, hYA _ h2⟩, h3.le⟩
    · rw [disjoint_left]
      intro x h1 h2
      simp only [D1, D2, mem_filter, mem_product] at h1 h2
      rw [h1.2] at h2
      exact lt_irrefl _ h2.2
  have hD1 : #D1 = #Y * (2 * q) := by
    simp only [D1]
    have hc := card_filter_prod Y (Aset m p) (fun a b => p a = p b)
    rw [hc]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun y hy => ?_)
    simp only [hY, Yset, mem_filter, mem_univ, true_and] at hy
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hy.1
    rw [fiber m p q hs y i hi, if_neg]
    intro e
    apply hy.2.1
    rw [hi]
    exact congrArg some (Fin.ext e)
  have hsplit1 := card_filter_add_card_filter_not (s := Y ×ˢ Y)
    (fun x : V × V => idx m (p x.1) < idx m (p x.2))
  have hsplit2 := card_filter_add_card_filter_not
    (s := (Y ×ˢ Y).filter (fun x : V × V => ¬ idx m (p x.1) < idx m (p x.2)))
    (fun x : V × V => idx m (p x.2) < idx m (p x.1))
  rw [filter_filter, filter_filter] at hsplit2
  have e1 : (Y ×ˢ Y).filter (fun x : V × V => ¬ idx m (p x.1) < idx m (p x.2) ∧
      idx m (p x.2) < idx m (p x.1)) =
      (Y ×ˢ Y).filter (fun x : V × V => idx m (p x.2) < idx m (p x.1)) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
  have e2 : (Y ×ˢ Y).filter (fun x : V × V => ¬ idx m (p x.1) < idx m (p x.2) ∧
      ¬ idx m (p x.2) < idx m (p x.1)) ⊆ D1 := by
    intro x hx
    simp only [D1, mem_filter, mem_product] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    exact ⟨⟨h1, hYA _ h2⟩, idx_inj m (by omega)⟩
  have e3 := card_le_card e2
  rw [e1] at hsplit2
  have e4 := card_swap Y (fun a b => idx m (p a) < idx m (p b))
  rw [card_product] at hsplit1
  simp only [D2] at hD
  rw [← e4] at hsplit2
  rw [hD1] at hD e3
  nlinarith

lemma card_Z (h0 : 0 < m) : #(A1set m p h0 ∪ Yset m p π h0) = q + #(Yset m p π h0) := by
  rw [card_union_of_disjoint, card_A1 m p q hs h0]
  rw [disjoint_left]
  intro x h1 h2
  simp only [A1set, Yset, mem_filter, mem_univ, true_and] at h1 h2
  exact h2.2.1 h1

lemma core_lower (h0 : 0 < m) (hA : #(Aset m p) + q = 2 * m * q)
    (hR : #(Rset m p) = (2 * m + 1) * q) (hπ2 : ∀ v, π (π v) = v) :
    (8 * (m : ℤ) ^ 2 - 4 * m) * q ^ 2 - 2 * ((m : ℤ) - 1) * q ≤ #(Qset m p π) := by
  have h1 := card_Q m p π
  have h2 := card_QAA m p π
  have h3 := card_QRA m p π
  have h4 := card_QAR m p π hπ2
  have h5 := card_NAA m p π h0
  have h6 := card_T m p π h0
  have h7 := card_Tfull m p
  have h8 := card_E m p q hs h0
  have h9 := card_TYb m p π q hs h0
  have h10 := card_Z m p π q hs h0
  rw [h10] at h5
  zify at h1 h2 h3 h4 h5 h6 h7 h8 h9 hA hR
  have ha : (#(Aset m p) : ℤ) = 2 * m * q - q := by linarith
  rw [ha] at h2 h4 h7 h8
  rw [hR] at h4
  nlinarith

lemma core_eq (h0 : 0 < m) (hA : #(Aset m p) + q = 2 * m * q)
    (hR : #(Rset m p) = (2 * m + 1) * q) (hπ2 : ∀ v, π (π v) = v)
    (hX : ∀ v, p v ≠ none → p (π v) = none) :
    (#(Qset m p π) : ℤ) = (8 * (m : ℤ) ^ 2 - 4 * m) * q ^ 2 - 2 * ((m : ℤ) - 1) * q := by
  have h1 := card_Q m p π
  have h2 := card_QAA m p π
  have h3 := card_QRA m p π
  have h4 := card_QAR m p π hπ2
  have h7 := card_Tfull m p
  have h8 := card_E m p q hs h0
  have hXA : Xset m p π = Aset m p := by
    ext v
    simp only [Xset, Aset, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, hX v h⟩⟩
  have h6 : Tset m p π = Tfull m p := by
    unfold Tset Tfull; rw [hXA]
  have hN : NAA m p π = (A1set m p h0).offDiag := by
    ext x
    simp only [NAA, Aset, A1set, mem_filter, mem_offDiag, mem_univ, true_and]
    have key : ∀ u v, p u ≠ none → p v ≠ none → ¬ crit m p π u v → p u = some ⟨0, h0⟩ := by
      intro u v hu hv hc
      by_contra hne
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hu
      have hi0 : i.val ≠ 0 := by
        intro e
        apply hne
        rw [hi]
        exact congrArg some (Fin.ext e)
      exact hc (crit_of_X m p π u v i hi hi0 (hX u hu) hv)
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hc⟩
      exact ⟨key _ _ h1 h2 hc, key _ _ h2 h1 (fun h => hc ((crit_symm m p π _ _).2 h)), h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨by rw [h1]; simp, by rw [h2]; simp, h3⟩, ?_⟩
      exact not_crit_A1 m p π h0 _ _ h1 h2
  have hNc : #(NAA m p π) + q = q * q := by
    rw [hN, offDiag_card, card_A1 m p q hs h0]
    have := Nat.le_mul_self q
    omega
  rw [h6] at h4
  zify at h1 h2 h3 h4 h7 h8 hA hR hNc
  have ha : (#(Aset m p) : ℤ) = 2 * m * q - q := by linarith
  rw [ha] at h2 h4 h7 h8
  rw [hR] at h4
  nlinarith

end sizes
end count

section matching
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_mul_criticalCount {ℓ : ℕ} (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    (𝓜 : (⊤ : SimpleGraph V).Subgraph) (L : V → V → ℕ)
    (hL : ∀ u v (h : (⊤ : SimpleGraph V).Adj u v), (lab ⟨s(u,v), h⟩ : ℕ) = L u v)
    (hLs : ∀ u v, L u v = L v u) (b : V → ℕ) (hb : ∀ v, birthLabel lab 𝓜 v = b v) :
    2 * criticalCount lab 𝓜 =
      #(univ.filter (fun x : V × V => x.1 ≠ x.2 ∧ L x.1 x.2 < max (b x.1) (b x.2))) := by
  let G : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ L u v < max (b u) (b v)
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [hLs, max_comm]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let _ : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ L u v < max (b u) (b v)))
  have h1 : criticalCount lab 𝓜 = #G.edgeFinset := by
    unfold criticalCount
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset]
    congr 1
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨e', he'⟩, hmem, h⟩
        simp only at h
        subst h
        have hadj : (⊤ : SimpleGraph V).Adj u v := he'
        have := (mem_criticalEdges_iff lab 𝓜 hadj).1 hmem
        rw [hL, hb, hb] at this
        exact ⟨hadj, this⟩
      · rintro ⟨huv, hlt⟩
        have hadj : (⊤ : SimpleGraph V).Adj u v := huv
        refine ⟨⟨s(u,v), hadj⟩, ?_, rfl⟩
        rw [mem_criticalEdges_iff lab 𝓜 hadj, hL, hb, hb]
        exact hlt
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges, card_filter, ← univ_product_univ,
    sum_product]
  refine sum_congr rfl (fun u _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

def invMatching (π : V → V) (h2 : ∀ v, π (π v) = v) (h1 : ∀ v, π v ≠ v) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := Set.univ
  Adj u v := v = π u
  adj_sub := by
    intro u v h
    subst h
    exact (SimpleGraph.top_adj _ _).2 (h1 u).symm
  edge_vert := by intros; trivial
  symm := ⟨fun u v h => by subst h; exact (h2 u).symm⟩

lemma invMatching_perfect (π : V → V) (h2 : ∀ v, π (π v) = v) (h1 : ∀ v, π v ≠ v) :
    (invMatching π h2 h1).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  exact ⟨π v, rfl, fun w hw => hw⟩

omit [DecidableEq V] in
lemma exists_sigma (P : V → Prop) [DecidablePred P] (a c : ℕ) (ha' : #(univ.filter P) = a)
    (hc' : #(univ.filter (fun v => ¬ P v)) = c) :
    ∃ σ : V ≃ Fin (a + c), ∀ v, ((σ v : ℕ) < a ↔ P v) := by
  have ha : Fintype.card {v // P v} = a := (Fintype.card_subtype P).trans ha'
  have hc : Fintype.card {v // ¬ P v} = c := (Fintype.card_subtype _).trans hc'
  refine ⟨(Equiv.sumCompl P).symm.trans ((Equiv.sumCongr (Fintype.equivFinOfCardEq ha)
    (Fintype.equivFinOfCardEq hc)).trans finSumFinEquiv), fun v => ?_⟩
  by_cases hv : P v
  · simp [Equiv.sumCompl_symm_apply_of_pos hv, hv]
  · simp [Equiv.sumCompl_symm_apply_of_neg hv, hv]

theorem layered_isLeast (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) (p : V → Option (Fin m))
    (lab : SimpleGraph.TopEdgeLabeling V (LabelSet (m + 1)))
    (hlab : ∀ u v (h : (⊤ : SimpleGraph V).Adj u v), (lab ⟨s(u,v), h⟩ : ℕ) = lv m (p u) (p v))
    (hs : ∀ i : Fin m, #(univ.filter (fun v => p v = some i)) = if i.val = 0 then q else 2 * q)
    (hR : #(Rset m p) = (2 * m + 1) * q) (hV : Fintype.card V = 4 * m * q) :
    IsLeast {c : ℤ | ∃ 𝓜 : (⊤ : SimpleGraph V).Subgraph, 𝓜.IsPerfectMatching ∧
        c = (criticalCount lab 𝓜 : ℤ)}
      ((4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * (q : ℤ) ^ 2 - ((m : ℤ) - 1) * (q : ℤ)) := by
  have h0 : 0 < m := hm
  have hAR : #(Aset m p) + #(Rset m p) = Fintype.card V := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => p v = none)
    rw [card_univ] at this
    rw [← this, add_comm]
    rfl
  have hA : #(Aset m p) + q = 2 * m * q := by
    rw [hR, hV] at hAR
    nlinarith
  have hcount : ∀ (𝓜 : (⊤ : SimpleGraph V).Subgraph), 𝓜.IsPerfectMatching → ∀ π : V → V,
      (∀ v, 𝓜.Adj v (π v)) → 2 * criticalCount lab 𝓜 = #(Qset m p π) := by
    intro 𝓜 h𝓜 π hπ
    rw [two_mul_criticalCount lab 𝓜 (fun u v => lv m (p u) (p v)) hlab
      (fun u v => lv_symm m _ _) (bl m p π) (fun v => by
        rw [birthLabel_of_adj lab h𝓜.1 (hπ v), hlab]; rfl)]
    rfl
  refine ⟨?_, ?_⟩
  · have hc' : #(univ.filter (fun v => ¬ p v ≠ none)) = #(Rset m p) := by
      unfold Rset; congr 1; ext v; simp
    obtain ⟨σ, hσ⟩ := exists_sigma (fun v => p v ≠ none) (#(Aset m p)) (#(Rset m p)) rfl hc'
    have hca : #(Rset m p) = #(Aset m p) + 2 * q := by
      rw [hR]
      nlinarith
    have hqa : q ≤ #(Aset m p) := by nlinarith
    let τ : Fin (#(Aset m p) + #(Rset m p)) → Fin (#(Aset m p) + #(Rset m p)) := fun k =>
      ⟨if (k : ℕ) < #(Aset m p) then k + #(Aset m p) else if (k : ℕ) < 2 * #(Aset m p) then
        k - #(Aset m p) else if (k : ℕ) < 2 * #(Aset m p) + q then k + q else k - q, by
          have := k.isLt; split_ifs <;> omega⟩
    have hτ2 : ∀ k, τ (τ k) = k := by
      intro k
      apply Fin.ext
      have := k.isLt
      simp only [τ]
      split_ifs <;> omega
    have hτ1 : ∀ k, τ k ≠ k := by
      intro k e
      have := k.isLt
      have e' := congrArg Fin.val e
      simp only [τ] at e'
      split_ifs at e' <;> omega
    have hτA : ∀ k : Fin (#(Aset m p) + #(Rset m p)), (k : ℕ) < #(Aset m p) →
        ¬ ((τ k : ℕ) < #(Aset m p)) := by
      intro k hk
      simp only [τ, if_pos hk]
      omega
    let π : V → V := fun v => σ.symm (τ (σ v))
    have hπ2 : ∀ v, π (π v) = v := by
      intro v; simp [π, hτ2]
    have hπ1 : ∀ v, π v ≠ v := by
      intro v e
      apply hτ1 (σ v)
      have := congrArg σ e
      simpa [π] using this
    have hX : ∀ v, p v ≠ none → p (π v) = none := by
      intro v hv
      have h1 := (hσ v).2 hv
      have h2 := hτA (σ v) h1
      have h3 : σ (π v) = τ (σ v) := by simp [π]
      by_contra hne
      apply h2
      rw [← h3]
      exact (hσ (π v)).2 hne
    refine ⟨invMatching π hπ2 hπ1, invMatching_perfect π hπ2 hπ1, ?_⟩
    have e1 := hcount _ (invMatching_perfect π hπ2 hπ1) π (fun v => rfl)
    have e2 := core_eq m p π q hs h0 hA hR hπ2 hX
    rw [← e1] at e2
    push_cast at e2
    linarith
  · rintro c ⟨𝓜, h𝓜, rfl⟩
    choose π hπ using fun v => (SimpleGraph.Subgraph.isPerfectMatching_iff.1 h𝓜 v).exists
    have hπ2 : ∀ v, π (π v) = v := fun v =>
      h𝓜.1.eq_of_adj_left (hπ (π v)) (hπ v).symm
    have e1 := hcount 𝓜 h𝓜 π hπ
    have e2 := core_lower m p π q hs h0 hA hR hπ2
    rw [← e1] at e2
    push_cast at e2
    linarith

end matching

/-- fibres of `Sigma.fst` -/
lemma card_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (i : ι) :
    #(univ.filter (fun v : Σ j, Fin (n j) => v.1 = i)) = n i := by
  have : univ.filter (fun v : Σ j, Fin (n j) => v.1 = i) =
      (univ : Finset (Fin (n i))).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨k, rfl⟩
    · rintro ⟨k', hk'⟩
      exact (Sigma.mk.inj hk').1.symm
  rw [this, card_map, card_univ, Fintype.card_fin]

lemma card_layered (m q : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Σ i, Fin (layeredSizes m q i)) = 4 * m * q := by
  rw [Fintype.card_sigma, Fintype.sum_option]
  simp only [Fintype.card_fin]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp [layeredSizes, Fin.val_succ]
  ring
end Eq5


namespace Eq5

lemma ncard_verts_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (𝓜 : G.Subgraph) (h : 𝓜.IsMatching) : 𝓜.verts.ncard = 2 * 𝓜.edgeSet.ncard := by
  classical
  let H : SimpleGraph V := 𝓜.spanningCoe
  have hdeg : ∀ v, H.degree v = if v ∈ 𝓜.verts then 1 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hv
    · obtain ⟨w, hw, huniq⟩ := h hv
      rw [card_eq_one]
      refine ⟨w, ?_⟩
      ext x
      simp only [SimpleGraph.mem_neighborFinset, mem_singleton, H,
        SimpleGraph.Subgraph.spanningCoe_adj]
      exact ⟨fun hx => huniq x hx, fun hx => hx ▸ hw⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.Subgraph.spanningCoe_adj] at hx
      exact hv (𝓜.edge_vert hx)
  have h1 := H.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_boole, Nat.cast_id] at h1
  have h2 : #H.edgeFinset = 𝓜.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    congr 1
  have h3 : #(univ.filter (fun v => v ∈ 𝓜.verts)) = 𝓜.verts.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  rw [← h3, ← h2]
  exact h1

lemma perfect_iff_card (M : ℕ) (𝓜 : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph) :
    𝓜.IsPerfectMatching ↔ 𝓜.IsMatching ∧ 𝓜.edgeSet.ncard = M := by
  constructor
  · rintro ⟨hm, hsp⟩
    refine ⟨hm, ?_⟩
    have := ncard_verts_eq 𝓜 hm
    have hv : 𝓜.verts = Set.univ := Set.eq_univ_of_forall hsp
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · rintro ⟨hm, hc⟩
    refine ⟨hm, ?_⟩
    have := ncard_verts_eq 𝓜 hm
    rw [hc] at this
    have hv : 𝓜.verts = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro v
    rw [hv]
    trivial

lemma minCriticalPerfect_eq {ℓ : ℕ} (M : ℕ)
    (lab : SimpleGraph.TopEdgeLabeling (Fin (2 * M)) (LabelSet ℓ)) :
    minCriticalPerfect lab = minCritical lab M := by
  unfold minCriticalPerfect minCritical
  congr 1
  ext c
  constructor
  · rintro ⟨𝓜, h, hc⟩
    exact ⟨𝓜, ((perfect_iff_card M 𝓜).1 h).1, ((perfect_iff_card M 𝓜).1 h).2, hc⟩
  · rintro ⟨𝓜, h1, h2, hc⟩
    exact ⟨𝓜, (perfect_iff_card M 𝓜).2 ⟨h1, h2⟩, hc⟩

lemma gammaPrime_le_gamma (ℓ : ℕ) : gammaPrime ℓ ≤ gamma ℓ := by
  unfold gammaPrime gamma
  apply Filter.limsup_le_limsup (Filter.Eventually.of_forall fun M => ?_)
  apply iSup_le
  intro lab
  refine le_iSup₂_of_le (2 * M) le_rfl (le_iSup_of_le lab ?_)
  rw [minCriticalPerfect_eq M lab]

/-- the layered labeling transported to `Fin (2 * M)` with `M = 2 m q` has every perfect
matching with at least the extremal number of critical edges -/
lemma layered_bound (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    ∃ lab : SimpleGraph.TopEdgeLabeling (Fin (2 * (2 * m * q))) (LabelSet (m + 1)),
      ((4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * (q : ℤ) ^ 2 - ((m : ℤ) - 1) * (q : ℤ)) ≤
        (minCriticalPerfect lab : ℤ) := by
  have hcard : Fintype.card (Fin (2 * (2 * m * q))) =
      Fintype.card (Σ i, Fin (layeredSizes m q i)) := by
    rw [Fintype.card_fin, card_layered m q hm]; ring
  let e : Fin (2 * (2 * m * q)) ≃ Σ i, Fin (layeredSizes m q i) := Fintype.equivOfCardEq hcard
  let lab : SimpleGraph.TopEdgeLabeling (Fin (2 * (2 * m * q))) (LabelSet (m + 1)) :=
    (blockLabeling (layeredLabels m) (layeredSizes m q)).pullback e.toEmbedding
  refine ⟨lab, ?_⟩
  have hL := layered_isLeast m q hm hq (fun k => (e k).1) lab
    (fun u v h => entry_eq m (e u).1 (e v).1)
    (by
      intro i
      refine (card_equiv (t := univ.filter (fun v : Σ j, Fin (layeredSizes m q j) => v.1 = some i))
        e (fun k => by simp)).trans ?_
      exact card_fiber (layeredSizes m q) (some i))
    (by
      unfold Rset
      refine (card_equiv (t := univ.filter (fun v : Σ j, Fin (layeredSizes m q j) => v.1 = none))
        e (fun k => by simp)).trans ?_
      exact card_fiber (layeredSizes m q) none)
    (by rw [Fintype.card_fin]; ring)
  obtain ⟨⟨𝓜₀, h𝓜₀, hc₀⟩, hlow⟩ := hL
  have hne : {c | ∃ 𝓜 : (⊤ : SimpleGraph (Fin (2 * (2 * m * q)))).Subgraph,
      𝓜.IsPerfectMatching ∧ criticalCount lab 𝓜 = c}.Nonempty := ⟨_, 𝓜₀, h𝓜₀, rfl⟩
  obtain ⟨𝓜, h𝓜, hc⟩ := Nat.sInf_mem hne
  unfold minCriticalPerfect
  rw [← hc]
  exact hlow ⟨𝓜, h𝓜, rfl⟩

end Eq5

open Eq5 Filter Topology in
theorem solution :
    (∀ ℓ : ℕ, 2 ≤ ℓ → gammaPrime ℓ ≤ gamma ℓ ∧
      ((1 / 2 - 1 / (4 * ((ℓ : ℝ) - 1)) : ℝ) : EReal) ≤ gammaPrime ℓ) ∧
    Tendsto (fun ℓ : ℕ => 1 / 2 - 1 / (4 * ((ℓ : ℝ) - 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
  refine ⟨fun ℓ hℓ => ⟨gammaPrime_le_gamma ℓ, ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    unfold gammaPrime
    apply le_limsup_of_frequently_le'
    rw [frequently_atTop]
    intro a
    refine ⟨2 * m * (a + 1), by nlinarith, ?_⟩
    obtain ⟨lab, hlab⟩ := layered_bound m (a + 1) hm (by omega)
    refine le_iSup_of_le lab ?_
    rw [EReal.coe_le_coe_iff]
    have hF : ((4 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) * ((a + 1 : ℕ) : ℝ) ^ 2 -
        ((m : ℝ) - 1) * ((a + 1 : ℕ) : ℝ)) ≤ (minCriticalPerfect lab : ℝ) := by
      exact_mod_cast hlab
    set q : ℝ := ((a + 1 : ℕ) : ℝ) with hq
    have hq1 : (1 : ℝ) ≤ q := by rw [hq]; push_cast; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hC : (((2 * (2 * m * (a + 1))).choose 2 : ℕ) : ℝ) =
        (4 * m * q) * (4 * m * q - 1) / 2 := by
      rw [Nat.cast_choose_two]
      rw [hq]
      push_cast
      ring
    have h4 : (4 : ℝ) ≤ 4 * m * q := by nlinarith
    have hCpos : (0 : ℝ) < (4 * m * q) * (4 * m * q - 1) / 2 := by
      apply div_pos _ (by norm_num)
      apply mul_pos <;> linarith
    rw [hC, le_div_iff₀ hCpos]
    have e1 : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    rw [e1]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have key : (1 / 2 - 1 / (4 * (m : ℝ))) * ((4 * m * q) * (4 * m * q - 1) / 2) =
        (2 * m - 1) * q * (4 * m * q - 1) / 2 := by
      field_simp
      ring
    rw [key]
    nlinarith
  · have h1 : Tendsto (fun ℓ : ℕ => 4 * ((ℓ : ℝ) - 1)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    have h2 := h1.inv_tendsto_atTop
    have h3 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h2
    simp only [sub_zero] at h3
    convert h3 using 2 with ℓ
    simp [one_div]
