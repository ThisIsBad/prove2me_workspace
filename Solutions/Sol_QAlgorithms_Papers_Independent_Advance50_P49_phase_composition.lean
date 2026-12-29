import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P49

set_option autoImplicit false

noncomputable section

open scoped Classical Matrix ComplexConjugate Matrix.Norms.Frobenius

open MeasureTheory
open scoped ComplexOrder
open Polynomial

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P49

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- New wire 0 carrying `A`, old wires carrying `M`. -/
def tens {n : ℕ} (A : Matrix Bool Bool ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ :=
  fun x y => A (x 0) (y 0) * M (Fin.tail x) (Fin.tail y)

lemma tens_mul {n : ℕ} (A B : Matrix Bool Bool ℂ) (M N : Matrix (Qubits n) (Qubits n) ℂ) :
    tens A M * tens B N = tens (A * B) (M * N) := by
  ext x y
  simp only [tens, Matrix.mul_apply]
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  have ht : Fin.tail ((Fin.consEquiv fun _ => Bool) (b, z)) = z := rfl
  rw [ht]
  ring

lemma tens_add_left {n : ℕ} (A B : Matrix Bool Bool ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    tens (A + B) M = tens A M + tens B M := by
  ext x y; simp [tens, add_mul]

lemma tens_add_right {n : ℕ} (A : Matrix Bool Bool ℂ) (M N : Matrix (Qubits n) (Qubits n) ℂ) :
    tens A (M + N) = tens A M + tens A N := by
  ext x y; simp [tens, mul_add]

lemma tens_smul_left {n : ℕ} (c : ℂ) (A : Matrix Bool Bool ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    tens (c • A) M = c • tens A M := by
  ext x y; simp [tens, mul_assoc]

lemma tens_smul_right {n : ℕ} (c : ℂ) (A : Matrix Bool Bool ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    tens A (c • M) = c • tens A M := by
  ext x y; simp [tens]; ring

lemma tens_sum_right {n : ℕ} {ι : Type} (s : Finset ι) (A : Matrix Bool Bool ℂ)
    (M : ι → Matrix (Qubits n) (Qubits n) ℂ) :
    tens A (∑ i ∈ s, M i) = ∑ i ∈ s, tens A (M i) := by
  ext x y; simp [tens, Matrix.sum_apply, Finset.mul_sum]

lemma tens_one_one {n : ℕ} : tens (1 : Matrix Bool Bool ℂ) (1 : Matrix (Qubits n) (Qubits n) ℂ) = 1 := by
  ext x y
  simp only [tens, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases h0 : x 0 = y 0
    · rw [if_pos h0, one_mul, if_neg]
      intro ht
      apply h
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun ht j
    · rw [if_neg h0, zero_mul]

lemma prodOp_cons {n : ℕ} (A : Matrix Bool Bool ℂ) (g : Fin n → Matrix Bool Bool ℂ) :
    prodOp (Fin.cons A g : Fin (n+1) → Matrix Bool Bool ℂ) = tens A (prodOp g) := by
  ext x y
  simp only [prodOp, tens, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

lemma onWire_zero {n : ℕ} (A : Matrix Bool Bool ℂ) :
    onWire (0 : Fin (n+1)) A = tens A 1 := by
  rw [onWire_eq]
  have : Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) (0 : Fin (n+1)) A =
      Fin.cons A (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) := by
    funext q
    refine Fin.cases ?_ (fun j => ?_) q
    · simp
    · simp [Function.update_of_ne (Fin.succ_ne_zero j)]
  rw [this, prodOp_cons, prodOp_one]

lemma onWire_succ {n : ℕ} (q : Fin n) (A : Matrix Bool Bool ℂ) :
    onWire q.succ A = tens 1 (onWire q A) := by
  rw [onWire_eq, onWire_eq]
  have : Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) q.succ A =
      Fin.cons 1 (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) q A) := by
    funext p
    refine Fin.cases ?_ (fun j => ?_) p
    · simp [Function.update_of_ne (Fin.succ_ne_zero q).symm]
    · by_cases h : j = q
      · subst h; simp
      · simp [Function.update_of_ne h, Function.update_of_ne (fun e => h (Fin.succ_injective _ e))]
  rw [this, prodOp_cons]

lemma angular_succ {n : ℕ} (A : Matrix Bool Bool ℂ) :
    angular (n+1) A = tens ((1/2 : ℂ) • A) 1 + tens 1 (angular n A) := by
  unfold angular
  rw [Fin.sum_univ_succ, onWire_zero, smul_add, tens_smul_left, tens_smul_right]
  congr 1
  rw [tens_sum_right]
  simp only [onWire_succ]

lemma angular_zero (A : Matrix Bool Bool ℂ) : angular 0 A = 0 := by
  simp [angular]

lemma pX_mul_pY : pauliX * pauliY = Complex.I • pauliZ := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pY_mul_pX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pY_mul_pZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pZ_mul_pY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pZ_mul_pX : pauliZ * pauliX = Complex.I • pauliY := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pX_mul_pZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext a b; cases a <;> cases b <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]
lemma pX_sq : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply, Fintype.sum_bool]
lemma pY_sq : pauliY * pauliY = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Fintype.sum_bool]
lemma pZ_sq : pauliZ * pauliZ = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply, Fintype.sum_bool]

lemma comm_expand {n : ℕ} (A B : Matrix Bool Bool ℂ) (M N : Matrix (Qubits n) (Qubits n) ℂ) :
    (tens ((1/2 : ℂ) • A) 1 + tens 1 M) * (tens ((1/2 : ℂ) • B) 1 + tens 1 N) -
      (tens ((1/2 : ℂ) • B) 1 + tens 1 N) * (tens ((1/2 : ℂ) • A) 1 + tens 1 M) =
    tens ((1/4 : ℂ) • (A * B - B * A)) 1 + tens 1 (M * N - N * M) := by
  simp only [add_mul, mul_add, tens_mul, smul_mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  ext x y
  simp only [tens, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma sq_expand {n : ℕ} (A : Matrix Bool Bool ℂ) (M : Matrix (Qubits n) (Qubits n) ℂ) :
    (tens ((1/2 : ℂ) • A) 1 + tens 1 M) ^ 2 =
    tens ((1/4 : ℂ) • (A * A)) 1 + tens A M + tens 1 (M * M) := by
  rw [sq]
  simp only [add_mul, mul_add, tens_mul, smul_mul_smul_comm, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  ext x y
  simp only [tens, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

abbrev Jx (n : ℕ) := angular n pauliX
abbrev Jy (n : ℕ) := angular n pauliY
abbrev Jz (n : ℕ) := angular n pauliZ

lemma comm_rel : ∀ n : ℕ,
    Jx n * Jy n - Jy n * Jx n = Complex.I • Jz n ∧
    Jy n * Jz n - Jz n * Jy n = Complex.I • Jx n ∧
    Jz n * Jx n - Jx n * Jz n = Complex.I • Jy n
  | 0 => by simp [angular_zero]
  | n+1 => by
    obtain ⟨h1, h2, h3⟩ := comm_rel n
    simp only [Jx, Jy, Jz, angular_succ, comm_expand]
    simp only [Jx, Jy, Jz] at h1 h2 h3
    rw [h1, h2, h3, pX_mul_pY, pY_mul_pX, pY_mul_pZ, pZ_mul_pY, pZ_mul_pX, pX_mul_pZ]
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext x y
      simp only [tens, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring

def Kop (n : ℕ) : Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ :=
  tens pauliX (Jx n) + tens pauliY (Jy n) + tens pauliZ (Jz n)

lemma casimir_succ (n : ℕ) :
    casimir (n+1) = (3/4 : ℂ) • (1 : Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ) +
      tens 1 (casimir n) + Kop n := by
  simp only [casimir, angular_succ, sq_expand, pX_sq, pY_sq, pZ_sq, Kop]
  rw [← tens_one_one]
  simp only [sq]
  ext x y
  simp only [tens, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma Kop_sq (n : ℕ) : Kop n * Kop n = tens 1 (casimir n) - Kop n := by
  obtain ⟨h1, h2, h3⟩ := comm_rel n
  have e1 : Jy n * Jx n = Jx n * Jy n - Complex.I • Jz n := by rw [← h1]; abel
  have e2 : Jz n * Jy n = Jy n * Jz n - Complex.I • Jx n := by rw [← h2]; abel
  have e3 : Jx n * Jz n = Jz n * Jx n - Complex.I • Jy n := by rw [← h3]; abel
  simp only [Kop, add_mul, mul_add, tens_mul, pX_mul_pY, pY_mul_pX, pY_mul_pZ, pZ_mul_pY,
    pZ_mul_pX, pX_mul_pZ, pX_sq, pY_sq, pZ_sq, e1, e2, e3, casimir, sq]
  ext x y
  simp only [tens, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma prodOp_conjTranspose {N : ℕ} (f : Fin N → Matrix Bool Bool ℂ) :
    (prodOp f)ᴴ = prodOp (fun q => (f q)ᴴ) := by
  ext x y
  simp [prodOp, Matrix.conjTranspose_apply, star_prod]

lemma onWire_conjTranspose {N : ℕ} (q : Fin N) (A : Matrix Bool Bool ℂ) :
    (onWire q A)ᴴ = onWire q Aᴴ := by
  rw [onWire_eq, onWire_eq, prodOp_conjTranspose]
  congr 1
  funext r
  by_cases h : r = q
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma pX_herm : pauliXᴴ = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.conjTranspose_apply]
lemma pY_herm : pauliYᴴ = pauliY := by
  ext a b; cases a <;> cases b <;> simp [pauliY, Matrix.conjTranspose_apply]
lemma pZ_herm : pauliZᴴ = pauliZ := by
  ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.conjTranspose_apply, Matrix.diagonal]

lemma angular_herm {N : ℕ} (A : Matrix Bool Bool ℂ) (hA : Aᴴ = A) :
    (angular N A)ᴴ = angular N A := by
  unfold angular
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [onWire_conjTranspose, hA]
  congr 1
  simp

lemma casimir_posDef (m : ℕ) :
    ((4 : ℂ) • casimir m + (1 : Matrix (Qubits m) (Qubits m) ℂ)).PosDef := by
  have h : (4 : ℂ) • casimir m =
      ((2 : ℂ) • Jx m)ᴴ * ((2 : ℂ) • Jx m) + ((2 : ℂ) • Jy m)ᴴ * ((2 : ℂ) • Jy m) +
        ((2 : ℂ) • Jz m)ᴴ * ((2 : ℂ) • Jz m) := by
    simp only [Matrix.conjTranspose_smul, Jx, Jy, Jz, angular_herm _ pX_herm,
      angular_herm _ pY_herm, angular_herm _ pZ_herm, casimir, sq, smul_mul_smul_comm, smul_add]
    norm_num
  rw [h]
  exact Matrix.PosDef.posSemidef_add
    (((Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)).add
      (Matrix.posSemidef_conjTranspose_mul_self _)) Matrix.PosDef.one

def lam (n r : ℕ) : ℂ := ((n : ℂ) / 2 - r) * ((n : ℂ) / 2 - r + 1)

def Qr (n : ℕ) : ℂ[X] := ∏ r ∈ Finset.range (n / 2 + 1), (X - C (lam n r))

lemma fac1 (a : ℂ) : (X ^ 2 + X : ℂ[X]) - C (a * (a + 1)) = (X - C a) * (X + C (a + 1)) := by
  simp only [C_mul, C_add, C_1]; ring

lemma fac2 (b : ℂ) : (X ^ 2 + C 2 * X + C (3 / 4) : ℂ[X]) - C ((b + 1 / 2) * (b + 1 / 2 + 1)) =
    (X - C b) * (X + C (b + 2)) := by
  have : C ((b + 1 / 2) * (b + 1 / 2 + 1)) = (C b) ^ 2 + C 2 * C b + C (3 / 4) := by
    rw [← C_pow, ← C_mul, ← C_add, ← C_add]; congr 1; ring
  rw [this, C_add]; ring

lemma poly_step (n : ℕ) :
    (Qr n).comp (X ^ 2 + X) ∣ (Qr (n+1)).comp (X ^ 2 + C 2 * X + C (3 / 4)) * (X + 1) ^ 2 := by
  unfold Qr
  rw [Polynomial.prod_comp, Polynomial.prod_comp]
  simp only [sub_comp, X_comp, C_comp]
  have h1 : ∀ r : ℕ, (X ^ 2 + X : ℂ[X]) - C (lam n r) =
      (X - C ((n : ℂ) / 2 - r)) * (X + C ((n : ℂ) / 2 - r + 1)) := fun r => fac1 _
  have h2 : ∀ r : ℕ, (X ^ 2 + C 2 * X + C (3 / 4) : ℂ[X]) - C (lam (n+1) r) =
      (X - C ((n : ℂ) / 2 - r)) * (X + C ((n : ℂ) / 2 - r + 2)) := by
    intro r
    rw [← fac2]
    congr 3
    unfold lam; push_cast; ring
  simp only [h1, h2, Finset.prod_mul_distrib]
  have hB : ∀ r : ℕ, (X + C ((n : ℂ) / 2 - ((r + 1 : ℕ) : ℂ) + 2) : ℂ[X]) =
      X + C ((n : ℂ) / 2 - r + 1) := by
    intro r; congr 2; push_cast; ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have e1 : 2 * m / 2 = m := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    rw [e1, e2, Finset.prod_range_succ' (fun r => (X + C (((2 * m : ℕ) : ℂ) / 2 - r + 2) : ℂ[X])),
      Finset.prod_range_succ (fun r => (X + C (((2 * m : ℕ) : ℂ) / 2 - r + 1) : ℂ[X]))]
    simp only [hB]
    have hm : (X + C (((2 * m : ℕ) : ℂ) / 2 - (m : ℕ) + 1) : ℂ[X]) = X + 1 := by
      rw [← C_1]; congr 2; push_cast; ring
    rw [hm]
    exact Dvd.intro ((X + C (((2 * m : ℕ) : ℂ) / 2 - ((0 : ℕ) : ℂ) + 2)) * (X + 1)) (by ring)
  · have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [e1, e2, Finset.prod_range_succ' (fun r => (X + C (((2 * m + 1 : ℕ) : ℂ) / 2 - r + 2) : ℂ[X])),
      Finset.prod_range_succ (fun r => (X - C (((2 * m + 1 : ℕ) : ℂ) / 2 - r) : ℂ[X])) (m + 1)]
    simp only [hB]
    exact Dvd.intro ((X - C (((2 * m + 1 : ℕ) : ℂ) / 2 - ((m + 1 : ℕ) : ℂ))) *
      (X + C (((2 * m + 1 : ℕ) : ℂ) / 2 - ((0 : ℕ) : ℂ) + 2)) * (X + 1) ^ 2) (by ring)

def embAlg (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ →ₐ[ℂ] Matrix (Qubits (n+1)) (Qubits (n+1)) ℂ where
  toFun M := tens 1 M
  map_one' := tens_one_one
  map_mul' M N := by rw [tens_mul, mul_one]
  map_zero' := by ext x y; simp [tens]
  map_add' M N := tens_add_right _ _ _
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [tens_smul_right, tens_one_one]

theorem casimir_min : ∀ n : ℕ, aeval (casimir n) (Qr n) = 0
  | 0 => by
    have : casimir 0 = 0 := by simp [casimir, angular_zero]
    simp [this, Qr, lam]
  | n+1 => by
    have IH := casimir_min n
    have hK : tens 1 (casimir n) = Kop n * Kop n + Kop n := by rw [Kop_sq]; abel
    have hemb : aeval (Kop n * Kop n + Kop n) (Qr n) = 0 := by
      rw [← hK]
      have := aeval_algHom_apply (embAlg n) (casimir n) (Qr n)
      simp only [embAlg, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
      rw [this, IH]
      ext x y; simp [tens]
    have hq : aeval (Kop n) ((Qr n).comp (X ^ 2 + X)) = 0 := by
      rw [aeval_comp]
      convert hemb using 2
      simp [sq]
    have hC : casimir (n+1) = aeval (Kop n) (X ^ 2 + C 2 * X + C (3 / 4) : ℂ[X]) := by
      rw [casimir_succ, hK]
      simp only [map_add, map_mul, aeval_X, aeval_C, map_pow, Algebra.algebraMap_eq_smul_one, sq,
        Matrix.smul_mul, Matrix.one_mul]
      module
    obtain ⟨H, hH⟩ := poly_step n
    have h0 : aeval (Kop n) ((Qr (n+1)).comp (X ^ 2 + C 2 * X + C (3 / 4))) *
        aeval (Kop n) ((X + 1) ^ 2 * C 4 : ℂ[X]) = 0 := by
      rw [← map_mul, ← mul_assoc, hH, map_mul, map_mul, hq, zero_mul, zero_mul]
    have hD : aeval (Kop n) ((X + 1) ^ 2 * C 4 : ℂ[X]) = (4 : ℂ) • casimir (n+1) + 1 := by
      rw [casimir_succ, hK]
      simp only [map_add, map_mul, aeval_X, aeval_C, map_pow, map_one,
        Algebra.algebraMap_eq_smul_one, sq, Matrix.mul_smul, Matrix.mul_one, add_mul, mul_add,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [hD] at h0
    rw [hC, ← aeval_comp]
    exact ((casimir_posDef (n+1)).isUnit).mul_left_eq_zero.mp h0

/-- Lagrange polynomial behind `spinProjector`. -/
def Lj (n : ℕ) (j : Spin n) : ℂ[X] :=
  ((List.ofFn fun r : Spin n => r).filter (fun r => r ≠ j)).map
    (fun r => C (((spin n j * (spin n j + 1) - spin n r * (spin n r + 1) : ℝ)⁻¹ : ℂ)) *
      (X - C ((spin n r * (spin n r + 1) : ℂ)))) |>.prod

def muS (n : ℕ) (r : Spin n) : ℂ := (spin n r * (spin n r + 1) : ℂ)

lemma spinProjector_eq (n : ℕ) (j : Spin n) : spinProjector n j = aeval (casimir n) (Lj n j) := by
  unfold spinProjector Lj
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp, map_mul, aeval_C, map_sub, aeval_X, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul]
  try rw [smul_smul]

lemma spin_nonneg (n : ℕ) (r : Spin n) : 0 ≤ spin n r := by
  unfold spin
  have h1 : r.val ≤ n / 2 := Nat.lt_succ_iff.mp r.isLt
  have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have h3 : (r.val : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

lemma muS_real (n : ℕ) (r : Spin n) : muS n r = ((spin n r * (spin n r + 1) : ℝ) : ℂ) := by
  unfold muS; push_cast; ring

lemma muS_inj (n : ℕ) : Function.Injective (muS n) := by
  intro a b h
  rw [muS_real, muS_real] at h
  have h' := Complex.ofReal_injective h
  have ha := spin_nonneg n a
  have hb := spin_nonneg n b
  have hs : spin n a = spin n b := by nlinarith
  unfold spin at hs
  ext
  exact_mod_cast (by linarith : (a.val : ℝ) = b.val)

lemma eval_Lj (n : ℕ) (j s : Spin n) :
    eval (muS n s) (Lj n j) = if s = j then 1 else 0 := by
  unfold Lj
  rw [eval_list_prod, List.map_map]
  split_ifs with hs
  · subst hs
    apply List.prod_eq_one
    intro x hx
    simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Function.comp] at hx
    obtain ⟨r, ⟨_, hr⟩, rfl⟩ := hx
    have hr' : r ≠ s := by simpa using hr
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    have hne : muS n s - muS n r ≠ 0 := sub_ne_zero.mpr (fun e => hr' (muS_inj n e).symm)
    rw [muS_real, muS_real] at hne
    unfold muS at *
    push_cast at hne ⊢
    field_simp
  · apply List.prod_eq_zero
    simp only [List.mem_map, List.mem_filter, List.mem_ofFn, Function.comp]
    refine ⟨s, ⟨⟨s, rfl⟩, by simpa using hs⟩, ?_⟩
    simp [muS]

lemma Qr_eq (n : ℕ) : Qr n = ∏ r : Spin n, (X - C (muS n r)) := by
  unfold Qr
  rw [← Fin.prod_univ_eq_prod_range (fun r => (X - C (lam n r) : ℂ[X]))]
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 2
  unfold lam muS spin
  push_cast; ring

lemma spinProjector_idem (n : ℕ) (j : Spin n) : spinProjector n j * spinProjector n j = spinProjector n j := by
  have hdvd : (∏ r : Spin n, (X - C (muS n r))) ∣ Lj n j * Lj n j - Lj n j := by
    apply Finset.prod_dvd_of_coprime
    · exact (Polynomial.pairwise_coprime_X_sub_C (muS_inj n)).set_pairwise _
    · intro s _
      rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_Lj]
      split_ifs <;> simp
  obtain ⟨H, hH⟩ := hdvd
  have : aeval (casimir n) (Lj n j * Lj n j - Lj n j) = 0 := by
    rw [hH, map_mul, ← Qr_eq, casimir_min, zero_mul]
  rw [map_sub, map_mul] at this
  rw [spinProjector_eq]
  exact sub_eq_zero.mp this

open QAlgorithms.Papers.Independent.Information100.P69 in
lemma matrixPower_eq (U : Matrix Bool Bool ℂ) (n : ℕ) :
    matrixPower U n = prodOp (fun _ : Fin n => U) := rfl

lemma conj_onWire {n : ℕ} (U A : Matrix Bool Bool ℂ) (hU : U * Uᴴ = 1) (q : Fin n) :
    prodOp (fun _ : Fin n => U) * onWire q A * prodOp (fun _ : Fin n => Uᴴ) = onWire q (U * A * Uᴴ) := by
  rw [onWire_eq, onWire_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext r
  by_cases h : r = q
  · subst h; simp
  · simp [Function.update_of_ne h, hU]

lemma conj_angular {n : ℕ} (U A : Matrix Bool Bool ℂ) (hU : U * Uᴴ = 1) :
    prodOp (fun _ : Fin n => U) * angular n A * prodOp (fun _ : Fin n => Uᴴ) = angular n (U * A * Uᴴ) := by
  unfold angular
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [conj_onWire U A hU]

lemma rotInv_conj {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : RotationInvariant V)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ)
    (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : V * M = M * V) :
    V * (prodOp (fun _ : Fin n => U) * M * prodOp (fun _ : Fin n => Uᴴ)) =
      (prodOp (fun _ : Fin n => U) * M * prodOp (fun _ : Fin n => Uᴴ)) * V := by
  have h1 := hV U hU
  have h2 := hV (star U) (Unitary.star_mem hU)
  rw [matrixPower_eq] at h1 h2
  rw [Matrix.star_eq_conjTranspose] at h2
  calc V * (prodOp (fun _ : Fin n => U) * M * prodOp (fun _ : Fin n => Uᴴ))
      = (V * prodOp (fun _ : Fin n => U)) * M * prodOp (fun _ : Fin n => Uᴴ) := by
        simp only [mul_assoc]
    _ = prodOp (fun _ : Fin n => U) * (V * M) * prodOp (fun _ : Fin n => Uᴴ) := by
        rw [h1]; simp only [mul_assoc]
    _ = prodOp (fun _ : Fin n => U) * M * (V * prodOp (fun _ : Fin n => Uᴴ)) := by
        rw [hM]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

def phaseGate (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b : Bool => if b then Complex.exp (φ * Complex.I) else 1)

lemma phaseGate_unitary (φ : ℝ) : phaseGate φ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, phaseGate, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  cases b
  · simp
  · simp only [if_true, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp

def wt {n : ℕ} (x : Qubits n) : ℕ := (Finset.univ.filter fun q => x q = true).card

lemma phaseGate_pow_apply {n : ℕ} (φ : ℝ) (x y : Qubits n) :
    prodOp (fun _ : Fin n => phaseGate φ) x y =
      if x = y then Complex.exp (φ * Complex.I) ^ wt x else 0 := by
  unfold prodOp phaseGate
  simp only [Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  · rw [if_neg hxy]
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma wt_eq_of_ne_zero {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : RotationInvariant V)
    (x y : Qubits n) (hxy : V x y ≠ 0) : wt x = wt y := by
  by_contra hne
  have hd : ((wt y : ℝ) - wt x) ≠ 0 := by
    intro h; apply hne; exact_mod_cast (by linarith : (wt x : ℝ) = wt y)
  set φ : ℝ := Real.pi / ((wt y : ℝ) - wt x)
  have h := congrFun (congrFun (hV _ (phaseGate_unitary φ)) x) y
  rw [matrixPower_eq, Matrix.mul_apply, Matrix.mul_apply] at h
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x] at h
  · rw [phaseGate_pow_apply, phaseGate_pow_apply, if_pos rfl, if_pos rfl] at h
    have h2 : Complex.exp (φ * Complex.I) ^ wt y = Complex.exp (φ * Complex.I) ^ wt x := by
      have := mul_left_cancel₀ hxy (h.trans (mul_comm _ _))
      exact this
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h2
    have h3 : Complex.exp ((wt y : ℂ) * (φ * Complex.I) - (wt x : ℂ) * (φ * Complex.I)) = 1 := by
      rw [Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
    have h4 : (wt y : ℂ) * (φ * Complex.I) - (wt x : ℂ) * (φ * Complex.I) = Real.pi * Complex.I := by
      have : ((wt y : ℝ) - wt x) * φ = Real.pi := by
        simp only [φ]; field_simp
      have h5 : ((((wt y : ℝ) - wt x) * φ : ℝ) : ℂ) = (Real.pi : ℂ) := by rw [this]
      push_cast at h5
      rw [← h5]; ring
    rw [h4, Complex.exp_pi_mul_I] at h3
    norm_num at h3
  · intro z _ hz
    rw [phaseGate_pow_apply, if_neg (Ne.symm hz), zero_mul]
  · simp
  · intro z _ hz
    rw [phaseGate_pow_apply, if_neg hz, mul_zero]
  · simp

lemma onWire_Z_apply {n : ℕ} (q : Fin n) (x y : Qubits n) :
    onWire q pauliZ x y = if x = y then pauliZ (x q) (x q) else 0 := by
  unfold onWire
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    by_cases hrq : r = q
    · subst hrq
      simp [pauliZ, Matrix.diagonal_apply, hr]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩) (by simp [hr]),
        mul_zero]

lemma Jz_apply {n : ℕ} (x y : Qubits n) :
    Jz n x y = if x = y then (1/2 : ℂ) * ∑ q, pauliZ (x q) (x q) else 0 := by
  simp only [Jz, angular, Matrix.smul_apply, Matrix.sum_apply, onWire_Z_apply, smul_eq_mul]
  split_ifs <;> simp

lemma sumZ_eq {n : ℕ} (x : Qubits n) :
    ∑ q, pauliZ (x q) (x q) = (n : ℂ) - 2 * (wt x : ℂ) := by
  have hz : ∀ b : Bool, pauliZ b b = if b = true then -1 else 1 := by
    intro b; cases b <;> simp [pauliZ]
  simp only [hz]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun q => x q = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hc' : ((Finset.univ.filter fun q => x q = true).card : ℂ) +
      ((Finset.univ.filter fun q => ¬x q = true).card : ℂ) = n := by exact_mod_cast hc
  unfold wt
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  linear_combination hc'

lemma rotInv_Jz {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : RotationInvariant V) :
    V * Jz n = Jz n * V := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [Jz_apply, Jz_apply, if_pos rfl, if_pos rfl, sumZ_eq, sumZ_eq]
    by_cases hv : V x y = 0
    · rw [hv]; ring
    · rw [wt_eq_of_ne_zero V hV x y hv]; ring
  · intro z _ hz; rw [Jz_apply, if_neg (Ne.symm hz), zero_mul]
  · simp
  · intro z _ hz; rw [Jz_apply, if_neg hz, mul_zero]
  · simp

def gM : Matrix Bool Bool ℂ := fun a b => if a then 1 else (if b then -1 else 1)

def cH : ℂ := (1 + Complex.I) / 2

def gH : Matrix Bool Bool ℂ := cH • gM

def gS : Matrix Bool Bool ℂ := Matrix.diagonal (fun b : Bool => if b then Complex.I else 1)

lemma cH_sq : cH * star cH = 1 / 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
  have h1 : cH.re = 1 / 2 := by simp [cH]
  have h2 : cH.im = 1 / 2 := by simp [cH]
  rw [h1, h2]; push_cast; norm_num

lemma gH_unit : gH * gHᴴ = 1 := by
  rw [gH, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cH_sq]
  ext a b
  cases a <;> cases b <;>
    simp [gM, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply] <;> norm_num

lemma gS_unit : gS * gSᴴ = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [gS, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

lemma gH_conj : gH * pauliZ * gHᴴ = pauliX := by
  rw [gH, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cH_sq]
  ext a b
  cases a <;> cases b <;>
    simp [gM, pauliZ, pauliX, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply] <;> norm_num

lemma gS_conj : gS * pauliX * gSᴴ = pauliY := by
  ext a b
  cases a <;> cases b <;>
    simp [gS, pauliX, pauliY, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply]

lemma gH_mem : gH ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact gH_unit

lemma gS_mem : gS ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact gS_unit

lemma rotInv_casimir {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : RotationInvariant V) :
    Commute V (casimir n) := by
  have hz : Commute V (Jz n) := rotInv_Jz V hV
  have hx : Commute V (Jx n) := by
    have := rotInv_conj V hV gH gH_mem (Jz n) hz
    rw [Jz, conj_angular gH pauliZ gH_unit, gH_conj] at this
    exact this
  have hy : Commute V (Jy n) := by
    have := rotInv_conj V hV gS gS_mem (Jx n) hx
    rw [Jx, conj_angular gS pauliX gS_unit, gS_conj] at this
    exact this
  unfold casimir
  exact ((hx.pow_right 2).add_right (hy.pow_right 2)).add_right (hz.pow_right 2)

lemma rotInv_proj {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : RotationInvariant V)
    (j : Spin n) : Commute V (spinProjector n j) := by
  have hc := rotInv_casimir V hV
  unfold spinProjector
  apply Commute.list_prod_right
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨r, _, rfl⟩ := hx
  exact (hc.sub_right ((Commute.one_right V).smul_right _)).smul_right _

lemma conjT_commute {n : ℕ} (V P : Matrix (Qubits n) (Qubits n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits n) ℂ) (h : Commute V P) : Commute (star V) P := by
  have h1 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h2 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  show star V * P = P * star V
  calc star V * P = star V * P * (V * star V) := by rw [h2, mul_one]
    _ = star V * (P * V) * star V := by simp only [mul_assoc]
    _ = star V * (V * P) * star V := by rw [h.eq]
    _ = (star V * V) * P * star V := by simp only [mul_assoc]
    _ = P * star V := by rw [h1, one_mul]

lemma block_mul {n : ℕ} (W V P : Matrix (Qubits n) (Qubits n) ℂ) (hP : P * P = P)
    (hV : Commute V P) :
    (W * P + (1 - P)) * (V * P + (1 - P)) = W * V * P + (1 - P) := by
  have e1 : P * V = V * P := hV.eq.symm
  have e2 : W * P * (V * P) = W * V * P := by
    rw [mul_assoc, ← mul_assoc P, e1, mul_assoc V, hP, mul_assoc]
  have e3 : W * P * (1 - P) = 0 := by rw [mul_sub, mul_one, mul_assoc, hP, sub_self]
  have e4 : (1 - P) * (V * P) = 0 := by
    rw [sub_mul, one_mul, ← mul_assoc, e1, mul_assoc, hP, sub_self]
  have e5 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP]; abel
  rw [add_mul, mul_add, mul_add, e2, e3, e4, e5]; abel

lemma sectorDet_mul {n : ℕ} (V W : Matrix (Qubits n) (Qubits n) ℂ) (hV : SymUnitary V)
    (j : Spin n) : sectorDet (W * V) j = sectorDet W j * sectorDet V j := by
  unfold sectorDet
  rw [← Matrix.det_mul, block_mul W V _ (spinProjector_idem n j) (rotInv_proj V hV.2 j)]

lemma sectorDet_ne_zero {n : ℕ} (V : Matrix (Qubits n) (Qubits n) ℂ) (hV : SymUnitary V)
    (j : Spin n) : sectorDet V j ≠ 0 := by
  have hc := rotInv_proj V hV.2 j
  have hc' := conjT_commute V _ hV.1 hc
  have h := block_mul V (star V) _ (spinProjector_idem n j) hc'
  have h' : V * star V * spinProjector n j + (1 - spinProjector n j) = 1 := by
    rw [Matrix.mem_unitaryGroup_iff.mp hV.1, one_mul]; abel
  rw [h'] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  unfold sectorDet
  intro h0
  rw [h0, zero_mul] at hd
  exact zero_ne_one hd

lemma sectorDet_one {n : ℕ} (j : Spin n) : sectorDet (1 : Matrix (Qubits n) (Qubits n) ℂ) j = 1 := by
  unfold sectorDet
  rw [one_mul, add_sub_cancel, Matrix.det_one]

end P49H

local notation "Op" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Op (Qubits n))

local notation "Vec" => (fun n : ℕ => QAlgorithms.Papers.Independent.Information100.P21.Vec (Qubits n))

local notation "WireSupported" => QAlgorithms.Papers.Independent.Information100.P69.Supported

open P49H in
theorem solution (n l : ℕ) (hl : Even l) :
    bodyPhase (1 : Op n) l = 0 ∧
    (∀ V W : Op n, SymUnitary V → SymUnitary W →
      bodyPhase (W*V) l = bodyPhase W l + bodyPhase V l) ∧
    (2*(n/2)<l → ∀ V : Op n, bodyPhase V l=0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bodyPhase
    split_ifs
    · refine Finset.sum_eq_zero fun j _ => ?_
      unfold sectorAngle
      rw [sectorDet_one, Complex.arg_one, Real.Angle.coe_zero, smul_zero]
    · rfl
  · intro V W hV hW
    unfold bodyPhase
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold sectorAngle
      rw [sectorDet_mul V W hV j,
        Complex.arg_mul_coe_angle (sectorDet_ne_zero W hW j) (sectorDet_ne_zero V hV j), smul_add]
    · rw [add_zero]
  · intro h V
    unfold bodyPhase
    rw [if_neg (by omega)]
