import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P49

set_option autoImplicit false

noncomputable section

open scoped Classical Matrix ComplexConjugate Matrix.Norms.Frobenius

open MeasureTheory

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P49

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Op" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Op (Qubits n))

local notation "Vec" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Vec (Qubits n))

local notation "WireSupported" => QAlgorithms.Papers.Independent.Information100.P69.Supported

namespace P49H

/-- Tensor product operator built from one 2x2 matrix per wire. -/
def prodOp {N : ℕ} (f : Fin N → Matrix Bool Bool ℂ) : Matrix (Qubits N) (Qubits N) ℂ :=
  fun x y => ∏ q, f q (x q) (y q)

lemma prodOp_mul {N : ℕ} (f g : Fin N → Matrix Bool Bool ℂ) :
    prodOp f * prodOp g = prodOp (fun q => f q * g q) := by
  ext x y
  simp only [Matrix.mul_apply, prodOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma prodOp_one {N : ℕ} : prodOp (fun _ : Fin N => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.one_apply]
  rw [Fintype.prod_boole]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext h')

lemma onWire_eq {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    onWire q A = prodOp (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) q A) := by
  ext x y
  simp only [onWire, prodOp]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hrq : r ≠ q := Finset.ne_of_mem_erase hr
  rw [Function.update_of_ne hrq, Matrix.one_apply]

def pauli : Fin 3 → Matrix Bool Bool ℂ := ![pauliX, pauliY, pauliZ]

lemma heis_eq {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    heisenbergExchange a b = ∑ k : Fin 3, (1 / 2 : ℂ) •
      prodOp (fun q => if q = a ∨ q = b then pauli k else 1) := by
  have key : ∀ A : Matrix Bool Bool ℂ, onWire a A * onWire b A =
      prodOp (fun q => if q = a ∨ q = b then A else 1) := by
    intro A
    rw [onWire_eq, onWire_eq, prodOp_mul]
    congr 1
    funext q
    by_cases hqa : q = a
    · subst hqa
      simp [Function.update_of_ne hab]
    · by_cases hqb : q = b
      · subst hqb
        simp [Function.update_of_ne hqa]
      · simp [Function.update_of_ne hqa, Function.update_of_ne hqb, hqa, hqb]
  rw [heisenbergExchange, key, key, key, Fin.sum_univ_three]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_add]

lemma list_prod_ofFn_one {m : ℕ} (F : Fin m → Matrix Bool Bool ℂ) (h : ∀ r, F r = 1) :
    (List.ofFn F).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨r, rfl⟩ := hx
  exact h r

lemma list_prod_ofFn_single : ∀ {m : ℕ} (F : Fin m → Matrix Bool Bool ℂ) (r0 : Fin m),
    (∀ r, r ≠ r0 → F r = 1) → (List.ofFn F).prod = F r0
  | 0, _, r0, _ => r0.elim0
  | m+1, F, r0, h => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun r1 => ?_) r0 (motive := fun r0 => (∀ r, r ≠ r0 → F r = 1) →
      F 0 * (List.ofFn fun i : Fin m => F i.succ).prod = F r0) h
    · intro h
      rw [list_prod_ofFn_one, mul_one]
      intro r
      exact h r.succ (Fin.succ_ne_zero r)
    · intro h
      rw [h 0 (Fin.succ_ne_zero r1).symm, one_mul]
      exact list_prod_ofFn_single (fun i : Fin m => F i.succ) r1
        (fun r hr => h r.succ (fun e => hr (Fin.succ_injective _ e)))

def pairOp {N m : ℕ} (pairs : Fin m → Fin N × Fin N) (k : Fin m → Fin 3) (q : Fin N) :
    Matrix Bool Bool ℂ :=
  (List.ofFn fun r => if q = (pairs r).1 ∨ q = (pairs r).2 then pauli (k r) else 1).prod

lemma heis_list_prod {N : ℕ} : ∀ (m : ℕ) (pairs : Fin m → Fin N × Fin N),
    (∀ r, (pairs r).1 ≠ (pairs r).2) →
    (List.ofFn fun r => heisenbergExchange (pairs r).1 (pairs r).2).prod =
      ∑ k : Fin m → Fin 3, ((1/2 : ℂ)^m) • prodOp (pairOp pairs k)
  | 0, pairs, _ => by
      have h1 : ∀ k : Fin 0 → Fin 3, pairOp pairs k = fun _ => (1 : Matrix Bool Bool ℂ) := by
        intro k; funext q; simp [pairOp]
      simp only [h1, prodOp_one, List.ofFn_zero, List.prod_nil, pow_zero, one_smul]
      simp
  | m+1, pairs, hp => by
      rw [List.ofFn_succ, List.prod_cons,
        heis_list_prod m (fun r => pairs r.succ) (fun r => hp r.succ),
        heis_eq _ _ (hp 0), Finset.sum_mul_sum,
        ← (Fin.consEquiv (fun _ => Fin 3)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, prodOp_mul, pow_succ, mul_comm ((1/2 : ℂ)^m)]
      congr 2
      funext q
      simp only [pairOp, List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ]

lemma trace_pauli (k : Fin 3) : (pauli k).trace = 0 := by
  fin_cases k <;> simp [pauli, Matrix.trace, pauliX, pauliY, pauliZ, Fintype.sum_bool]

/-- The disjoint pairs of an injective tuple. -/
def pairsOf {N l : ℕ} (i : Fin l ↪ Fin N) (r : Fin (l/2)) : Fin N × Fin N :=
  (i ⟨2 * r.val, by omega⟩, i ⟨2 * r.val + 1, by omega⟩)

lemma monomial_eq {N l : ℕ} (i : Fin l ↪ Fin N) :
    monomial i = ∑ k : Fin (l/2) → Fin 3, ((1/2 : ℂ)^(l/2)) • prodOp (pairOp (pairsOf i) k) := by
  rw [← heis_list_prod]
  · rfl
  · intro r h
    have := i.injective h
    simp [Fin.ext_iff] at this

lemma pairOp_out {N m : ℕ} (pairs : Fin m → Fin N × Fin N) (k : Fin m → Fin 3) (q : Fin N)
    (h : ∀ r, q ≠ (pairs r).1 ∧ q ≠ (pairs r).2) : pairOp pairs k q = 1 := by
  apply list_prod_ofFn_one
  intro r
  rw [if_neg]
  rintro (h1 | h1)
  · exact (h r).1 h1
  · exact (h r).2 h1

lemma pairOp_in {N l : ℕ} (hl : Even l) (i : Fin l ↪ Fin N) (k : Fin (l/2) → Fin 3) (p : Fin l) :
    (pairOp (pairsOf i) k (i p)).trace = 0 := by
  obtain ⟨t, ht⟩ := hl
  have hp2 : p.val / 2 < l / 2 := by omega
  have hval : pairOp (pairsOf i) k (i p) = pauli (k ⟨p.val / 2, hp2⟩) := by
    unfold pairOp
    rw [list_prod_ofFn_single _ ⟨p.val / 2, hp2⟩]
    · rw [if_pos]
      simp only [pairsOf]
      rcases Nat.even_or_odd' p.val with ⟨u, hu | hu⟩
      · left; congr 1; ext; simp only; omega
      · right; congr 1; ext; simp only; omega
    · intro r hr
      rw [if_neg]
      simp only [pairsOf]
      rintro (h1 | h1)
      · have := i.injective h1
        apply hr; ext; simp only [Fin.ext_iff] at this; simp only; omega
      · have := i.injective h1
        apply hr; ext; simp only [Fin.ext_iff] at this; simp only; omega
  rw [hval, trace_pauli]

/-- Partial trace over the first register as a linear map. -/
def TL (nA nB : ℕ) :
    Matrix (Qubits (nA+nB)) (Qubits (nA+nB)) ℂ →ₗ[ℂ] Matrix (Qubits nB) (Qubits nB) ℂ where
  toFun M := QAlgorithms.traceLeft (registerSplit (n := nA) (m := nB) M)
  map_add' M M' := by
    ext b b'
    simp [QAlgorithms.traceLeft, registerSplit, Finset.sum_add_distrib]
  map_smul' c M := by
    ext b b'
    simp [QAlgorithms.traceLeft, registerSplit, Finset.mul_sum]

def TR (nA nB : ℕ) :
    Matrix (Qubits (nA+nB)) (Qubits (nA+nB)) ℂ →ₗ[ℂ] Matrix (Qubits nA) (Qubits nA) ℂ where
  toFun M := QAlgorithms.traceRight (registerSplit (n := nA) (m := nB) M)
  map_add' M M' := by
    ext b b'
    simp [QAlgorithms.traceRight, registerSplit, Finset.sum_add_distrib]
  map_smul' c M := by
    ext b b'
    simp [QAlgorithms.traceRight, registerSplit, Finset.mul_sum]

lemma TL_prodOp {nA nB : ℕ} (f : Fin (nA + nB) → Matrix Bool Bool ℂ) :
    TL nA nB (prodOp f) =
      (∏ q : Fin nA, (f (Fin.castAdd nB q)).trace) •
        prodOp (fun q : Fin nB => f (Fin.natAdd nA q)) := by
  ext b b'
  simp only [TL, LinearMap.coe_mk, AddHom.coe_mk, QAlgorithms.traceLeft, registerSplit, prodOp,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.appendEquiv_apply, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Matrix.trace, Matrix.diag]
  rw [Fintype.prod_sum, Finset.sum_mul]

lemma TR_prodOp {nA nB : ℕ} (f : Fin (nA + nB) → Matrix Bool Bool ℂ) :
    TR nA nB (prodOp f) =
      (∏ q : Fin nB, (f (Fin.natAdd nA q)).trace) •
        prodOp (fun q : Fin nA => f (Fin.castAdd nB q)) := by
  ext b b'
  simp only [TR, LinearMap.coe_mk, AddHom.coe_mk, QAlgorithms.traceRight, registerSplit, prodOp,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.appendEquiv_apply, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Matrix.trace, Matrix.diag]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

lemma trace_one_bool : (1 : Matrix Bool Bool ℂ).trace = 2 := by
  rw [Matrix.trace_one]; simp

/-- Embedding of tuples into the second register. -/
def embR (nA nB l : ℕ) : (Fin l ↪ Fin nB) ↪ (Fin l ↪ Fin (nA + nB)) where
  toFun i' := i'.trans (Fin.natAddEmb nA)
  inj' a b h := by
    ext p
    have := DFunLike.congr_fun h p
    simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.ext_iff,
      Fin.coe_natAdd] at this
    omega

def embL (nA nB l : ℕ) : (Fin l ↪ Fin nA) ↪ (Fin l ↪ Fin (nA + nB)) where
  toFun i' := i'.trans (Fin.castAddEmb nB)
  inj' a b h := by
    ext p
    have := DFunLike.congr_fun h p
    simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, Fin.ext_iff,
      Fin.coe_castAdd] at this
    omega

lemma embR_apply {nA nB l : ℕ} (i' : Fin l ↪ Fin nB) (p : Fin l) :
    embR nA nB l i' p = Fin.natAdd nA (i' p) := rfl

lemma embL_apply {nA nB l : ℕ} (i' : Fin l ↪ Fin nA) (p : Fin l) :
    embL nA nB l i' p = Fin.castAdd nB (i' p) := rfl

lemma TL_monomial_in {nA nB l : ℕ} (i' : Fin l ↪ Fin nB) :
    TL nA nB (monomial (embR nA nB l i')) = (2 : ℂ)^nA • monomial i' := by
  rw [monomial_eq, monomial_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, TL_prodOp, smul_comm]
  have h1 : ∀ q : Fin nA, pairOp (pairsOf (embR nA nB l i')) k (Fin.castAdd nB q) = 1 := by
    intro q
    apply pairOp_out
    intro r
    simp only [pairsOf, embR_apply, ne_eq, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd]
    omega
  have h2 : (fun q : Fin nB => pairOp (pairsOf (embR nA nB l i')) k (Fin.natAdd nA q)) =
      pairOp (pairsOf i') k := by
    funext q
    simp only [pairOp, pairsOf, embR_apply]
    congr 1
    apply List.ofFn_inj.mpr
    funext r
    have e1 : Fin.natAdd nA q = Fin.natAdd nA (i' ⟨2 * r.val, by omega⟩) ↔
        q = i' ⟨2 * r.val, by omega⟩ := by
      simp [Fin.ext_iff]
    have e2 : Fin.natAdd nA q = Fin.natAdd nA (i' ⟨2 * r.val + 1, by omega⟩) ↔
        q = i' ⟨2 * r.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [e1, e2]
    by_cases h : (q = i' ⟨2 * r.val, by omega⟩ ∨ q = i' ⟨2 * r.val + 1, by omega⟩) <;>
      simp only [h, if_true, if_false]
  congr 1 <;> first
    | (rw [h2])
    | simp only [h1, trace_one_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma TR_monomial_in {nA nB l : ℕ} (i' : Fin l ↪ Fin nA) :
    TR nA nB (monomial (embL nA nB l i')) = (2 : ℂ)^nB • monomial i' := by
  rw [monomial_eq, monomial_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, TR_prodOp, smul_comm]
  have h1 : ∀ q : Fin nB, pairOp (pairsOf (embL nA nB l i')) k (Fin.natAdd nA q) = 1 := by
    intro q
    apply pairOp_out
    intro r
    simp only [pairsOf, embL_apply, ne_eq, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd]
    omega
  have h2 : (fun q : Fin nA => pairOp (pairsOf (embL nA nB l i')) k (Fin.castAdd nB q)) =
      pairOp (pairsOf i') k := by
    funext q
    simp only [pairOp, pairsOf, embL_apply]
    congr 1
    apply List.ofFn_inj.mpr
    funext r
    have e1 : Fin.castAdd nB q = Fin.castAdd nB (i' ⟨2 * r.val, by omega⟩) ↔
        q = i' ⟨2 * r.val, by omega⟩ := by
      simp [Fin.ext_iff]
    have e2 : Fin.castAdd nB q = Fin.castAdd nB (i' ⟨2 * r.val + 1, by omega⟩) ↔
        q = i' ⟨2 * r.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [e1, e2]
    by_cases h : (q = i' ⟨2 * r.val, by omega⟩ ∨ q = i' ⟨2 * r.val + 1, by omega⟩) <;>
      simp only [h, if_true, if_false]
  congr 1 <;> first
    | (rw [h2])
    | simp only [h1, trace_one_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma TL_monomial_out {nA nB l : ℕ} (hl : Even l) (i : Fin l ↪ Fin (nA + nB)) (p : Fin l)
    (hp : (i p).val < nA) : TL nA nB (monomial i) = 0 := by
  rw [monomial_eq, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, TL_prodOp]
  have : (∏ q : Fin nA, (pairOp (pairsOf i) k (Fin.castAdd nB q)).trace) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨(i p).val, hp⟩)
    have : Fin.castAdd nB (⟨(i p).val, hp⟩ : Fin nA) = i p := by ext; simp
    rw [this]
    exact pairOp_in hl i k p
  rw [this, zero_smul, smul_zero]

lemma TR_monomial_out {nA nB l : ℕ} (hl : Even l) (i : Fin l ↪ Fin (nA + nB)) (p : Fin l)
    (hp : nA ≤ (i p).val) : TR nA nB (monomial i) = 0 := by
  rw [monomial_eq, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, TR_prodOp]
  have hlt : (i p).val - nA < nB := by have := (i p).isLt; omega
  have : (∏ q : Fin nB, (pairOp (pairsOf i) k (Fin.natAdd nA q)).trace) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨(i p).val - nA, hlt⟩)
    have : Fin.natAdd nA (⟨(i p).val - nA, hlt⟩ : Fin nB) = i p := by ext; simp; omega
    rw [this]
    exact pairOp_in hl i k p
  rw [this, zero_smul, smul_zero]

lemma sum_TL {nA nB l : ℕ} (hl : Even l) :
    ∑ i : Fin l ↪ Fin (nA + nB), TL nA nB (monomial i) =
      (2 : ℂ)^nA • ∑ i' : Fin l ↪ Fin nB, monomial i' := by
  rw [Finset.smul_sum]
  simp_rw [← TL_monomial_in (nA := nA)]
  rw [← Finset.sum_map Finset.univ (embR nA nB l) (fun i => TL nA nB (monomial i))]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_contra hne
  apply hi
  have hall : ∀ p, nA ≤ (i p).val := by
    intro p
    by_contra hlt
    exact hne (TL_monomial_out hl i p (by omega))
  let i' : Fin l ↪ Fin nB :=
    ⟨fun p => ⟨(i p).val - nA, by have := (i p).isLt; have := hall p; omega⟩, by
      intro a b h
      simp only [Fin.mk.injEq] at h
      have ha := hall a
      have hb := hall b
      exact i.injective (Fin.ext (by omega))⟩
  rw [Finset.mem_map]
  refine ⟨i', Finset.mem_univ _, ?_⟩
  ext p
  show nA + ((i p).val - nA) = (i p).val
  have := hall p
  omega

lemma sum_TR {nA nB l : ℕ} (hl : Even l) :
    ∑ i : Fin l ↪ Fin (nA + nB), TR nA nB (monomial i) =
      (2 : ℂ)^nB • ∑ i' : Fin l ↪ Fin nA, monomial i' := by
  rw [Finset.smul_sum]
  simp_rw [← TR_monomial_in (nB := nB)]
  rw [← Finset.sum_map Finset.univ (embL nA nB l) (fun i => TR nA nB (monomial i))]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_contra hne
  apply hi
  have hall : ∀ p, (i p).val < nA := by
    intro p
    by_contra hlt
    exact hne (TR_monomial_out hl i p (by omega))
  let i' : Fin l ↪ Fin nA :=
    ⟨fun p => ⟨(i p).val, hall p⟩, by
      intro a b h
      simp only [Fin.mk.injEq] at h
      exact i.injective (Fin.ext h)⟩
  rw [Finset.mem_map]
  refine ⟨i', Finset.mem_univ _, ?_⟩
  ext p
  rfl

end P49H

open P49H in
theorem solution (nA nB l : ℕ) (hl : Even l) :
    (2 * ((nA+nB)/2) < l → central (nA+nB) l = 0) ∧
    traceLeft (registerSplit (n := nA) (m := nB) (central (nA+nB) l)) =
      (2 : ℂ)^nA • central nB l ∧
    QAlgorithms.traceRight (registerSplit (n := nA) (m := nB) (central (nA+nB) l)) =
      (2 : ℂ)^nB • central nA l := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨t, ht⟩ := hl
    have hlt : Fintype.card (Fin (nA + nB)) < Fintype.card (Fin l) := by
      simp only [Fintype.card_fin]; omega
    haveI := Function.Embedding.isEmpty_of_card_lt hlt
    rw [central, if_pos ⟨t, ht⟩]
    simp
  · change TL nA nB (central (nA+nB) l) = _
    rw [central, central, if_pos hl, if_pos hl, map_smul, map_sum, sum_TL hl, smul_comm]
  · change TR nA nB (central (nA+nB) l) = _
    rw [central, central, if_pos hl, if_pos hl, map_smul, map_sum, sum_TR hl, smul_comm]
