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

lemma heis_symm {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    heisenbergExchange b a = heisenbergExchange a b := by
  rw [heis_eq a b hab, heis_eq b a hab.symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  funext q
  by_cases h1 : q = a <;> by_cases h2 : q = b <;> simp [h1, h2]

lemma prodOp_split {N : ℕ} (a b : Fin N) (hab : a ≠ b) (f : Fin N → Matrix Bool Bool ℂ)
    (x y : Qubits N) :
    prodOp f x y = f a (x a) (y a) * f b (x b) (y b) *
      ∏ q ∈ (Finset.univ.erase a).erase b, f q (x q) (y q) := by
  unfold prodOp
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _ (by simp [Ne.symm hab] : b ∈ Finset.univ.erase a),
    mul_assoc]

lemma swap_cond {N : ℕ} (a b : Fin N) (hab : a ≠ b) (x y : Qubits N) :
    (x = fun q => y ((Equiv.swap a b).symm q)) ↔
      (x a = y b ∧ x b = y a ∧ ∀ q ∈ (Finset.univ.erase a).erase b, x q = y q) := by
  rw [Equiv.symm_swap, funext_iff]
  constructor
  · intro h
    refine ⟨by simpa using h a, by simpa using h b, fun q hq => ?_⟩
    have hqb : q ≠ b := Finset.ne_of_mem_erase hq
    have hqa : q ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    simpa [Equiv.swap_apply_of_ne_of_ne hqa hqb] using h q
  · rintro ⟨h1, h2, h3⟩ q
    by_cases hqa : q = a
    · subst hqa; simpa using h1
    by_cases hqb : q = b
    · subst hqb; simpa using h2
    rw [Equiv.swap_apply_of_ne_of_ne hqa hqb]
    exact h3 q (by simp [hqa, hqb])

lemma pauli_sum (α β γ δ : Bool) :
    ∑ k : Fin 3, (1 / 2 : ℂ) * (pauli k α β * pauli k γ δ) =
      (if α = δ ∧ γ = β then 1 else 0) -
        (1 / 2 : ℂ) * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0)) := by
  rw [Fin.sum_univ_three]
  cases α <;> cases β <;> cases γ <;> cases δ <;>
    simp [pauli, pauliX, pauliY, pauliZ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma swap_eq {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    heisenbergExchange a b = wireSwap a b - (1 / 2 : ℂ) • (1 : Matrix (Qubits N) (Qubits N) ℂ) := by
  ext x y
  rw [heis_eq a b hab, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp_rw [prodOp_split a b hab]
  have h1 : (1 : Matrix (Qubits N) (Qubits N) ℂ) x y =
      (1 : Matrix Bool Bool ℂ) (x a) (y a) * (1 : Matrix Bool Bool ℂ) (x b) (y b) *
        ∏ q ∈ (Finset.univ.erase a).erase b, (1 : Matrix Bool Bool ℂ) (x q) (y q) := by
    rw [← prodOp_split a b hab (fun _ => 1), prodOp_one]
  rw [h1]
  simp only [wireSwap, wirePermutation]
  have hE : ∀ q ∈ (Finset.univ.erase a).erase b,
      (if q = a ∨ q = b then (0 : Matrix Bool Bool ℂ) else 1) (x q) (y q) =
        (1 : Matrix Bool Bool ℂ) (x q) (y q) := by
    intro q hq
    have hqb : q ≠ b := Finset.ne_of_mem_erase hq
    have hqa : q ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    simp [hqa, hqb]
  have hE' : ∀ k : Fin 3, ∀ q ∈ (Finset.univ.erase a).erase b,
      (if q = a ∨ q = b then pauli k else 1) (x q) (y q) =
        (1 : Matrix Bool Bool ℂ) (x q) (y q) := by
    intro k q hq
    have hqb : q ≠ b := Finset.ne_of_mem_erase hq
    have hqa : q ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
    simp [hqa, hqb]
  simp only [fun k => Finset.prod_congr rfl (hE' k), if_true, true_or, or_true]
  simp only [Matrix.one_apply]
  rw [Finset.prod_boole]
  have hsum : ∀ (E : ℂ), ∑ k : Fin 3, (1 / 2 : ℂ) * (pauli k (x a) (y a) * pauli k (x b) (y b) * E) =
      (∑ k : Fin 3, (1 / 2 : ℂ) * (pauli k (x a) (y a) * pauli k (x b) (y b))) * E := by
    intro E
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, pauli_sum]
  by_cases hc : (x = fun q => y ((Equiv.swap a b).symm q))
  · obtain ⟨h1, h2, h3⟩ := (swap_cond a b hab x y).1 hc
    rw [if_pos hc, if_pos h3, if_pos ⟨h1, h2⟩]
    ring
  · rw [if_neg hc]
    by_cases hP : ∀ q ∈ (Finset.univ.erase a).erase b, x q = y q
    · have hA : ¬(x a = y b ∧ x b = y a) := fun h => hc ((swap_cond a b hab x y).2 ⟨h.1, h.2, hP⟩)
      rw [if_pos hP, if_neg hA]
      ring
    · rw [if_neg hP]
      ring

lemma swap_mul_apply {N : ℕ} (u v : Fin N) (M : Matrix (Qubits N) (Qubits N) ℂ) (x y : Qubits N) :
    (wireSwap u v * M) x y = M (fun q => x (Equiv.swap u v q)) y := by
  simp only [wireSwap, wirePermutation, Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun q => x (Equiv.swap u v q))]
  · have : x = fun q => (fun q => x (Equiv.swap u v q)) ((Equiv.swap u v).symm q) := by
      funext q; simp [Equiv.symm_swap, Equiv.swap_apply_self]
    rw [if_pos this, one_mul]
  · intro z _ hz
    have : ¬ (x = fun q => z ((Equiv.swap u v).symm q)) := by
      intro h; apply hz; rw [h]; funext q; simp [Equiv.symm_swap, Equiv.swap_apply_self]
    rw [if_neg this, zero_mul]
  · simp

lemma mul_swap_apply {N : ℕ} (u v : Fin N) (M : Matrix (Qubits N) (Qubits N) ℂ) (x y : Qubits N) :
    (M * wireSwap u v) x y = M x (fun q => y (Equiv.swap u v q)) := by
  simp only [wireSwap, wirePermutation, Matrix.mul_apply]
  rw [Finset.sum_eq_single (fun q => y ((Equiv.swap u v).symm q))]
  · rw [if_pos rfl, mul_one, Equiv.symm_swap]
  · intro z _ hz
    rw [if_neg hz, mul_zero]
  · simp

lemma swap_sq {N : ℕ} (u v : Fin N) : wireSwap u v * wireSwap u v = 1 := by
  ext x y
  rw [swap_mul_apply]
  simp only [wireSwap, wirePermutation, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos, if_pos rfl]
    funext q; simp [Equiv.symm_swap, Equiv.swap_apply_self]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    funext q
    have := congrFun h' (Equiv.swap u v q)
    simpa [Equiv.symm_swap, Equiv.swap_apply_self] using this

lemma swap_conj_prodOp {N : ℕ} (u v : Fin N) (f : Fin N → Matrix Bool Bool ℂ) :
    wireSwap u v * prodOp f * wireSwap u v = prodOp (fun q => f (Equiv.swap u v q)) := by
  ext x y
  rw [mul_swap_apply, swap_mul_apply]
  simp only [prodOp]
  rw [← Equiv.prod_comp (Equiv.swap u v) (fun q => f (Equiv.swap u v q) (x q) (y q))]
  simp only [Equiv.swap_apply_self]

lemma swap_conj_heis {N : ℕ} (u v a b : Fin N) (hab : a ≠ b) :
    wireSwap u v * heisenbergExchange a b * wireSwap u v =
      heisenbergExchange (Equiv.swap u v a) (Equiv.swap u v b) := by
  rw [heis_eq a b hab, heis_eq _ _ ((Equiv.swap u v).injective.ne hab), Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, swap_conj_prodOp]
  congr 2
  funext q
  have e1 : Equiv.swap u v q = a ↔ q = Equiv.swap u v a := Equiv.swap_apply_eq_iff
  have e2 : Equiv.swap u v q = b ↔ q = Equiv.swap u v b := Equiv.swap_apply_eq_iff
  by_cases h1 : q = Equiv.swap u v a <;> by_cases h2 : q = Equiv.swap u v b <;>
    simp [e1, e2, h1, h2]

/-- The commutator identity behind the chain reduction. -/
lemma lie_identity {N : ℕ} (S Y : Matrix (Qubits N) (Qubits N) ℂ) (hS : S * S = 1) :
    Complex.I • (S * Y * S) = Complex.I • Y + (1 / 2 : ℝ) •
      ⁅Complex.I • (S - (1 / 2 : ℂ) • (1 : Matrix (Qubits N) (Qubits N) ℂ)),
        ⁅Complex.I • (S - (1 / 2 : ℂ) • (1 : Matrix (Qubits N) (Qubits N) ℂ)), Complex.I • Y⁆⁆ := by
  have key : ∀ W : Matrix (Qubits N) (Qubits N) ℂ,
      ⁅Complex.I • (S - (1 / 2 : ℂ) • (1 : Matrix (Qubits N) (Qubits N) ℂ)), W⁆ =
        Complex.I • (S * W - W * S) := by
    intro W
    rw [Ring.lie_def]
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    module
  rw [key, key]
  have hYSS : Y * S * S = Y := by rw [mul_assoc, hS, mul_one]
  have hSSY : S * (S * Y) = Y := by rw [← mul_assoc, hS, one_mul]
  have hr : ∀ X : Matrix (Qubits N) (Qubits N) ℂ, (1 / 2 : ℝ) • X = (1 / 2 : ℂ) • X := by
    intro X; ext i j; simp [Complex.real_smul]
  rw [hr]
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, smul_sub, hYSS, hSSY,
    mul_assoc]
  have hYSS' : Y * (S * S) = Y := by rw [hS, mul_one]
  simp only [hYSS', smul_smul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [hI]
  module

lemma exp_invol {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (hS : S * S = 1)
    (z : ℂ) :
    NormedSpace.exp (z • S) = Complex.cosh z • (1 : Matrix ι ι ℂ) + Complex.sinh z • S := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • S)
  refine h.unique ?_
  have hpow : ∀ k : ℕ, S ^ (2 * k) = 1 := by intro k; rw [pow_mul, sq, hS, one_pow]
  apply HasSum.even_add_odd
  · have := (Complex.hasSum_cosh z).smul_const (1 : Matrix ι ι ℂ)
    convert this using 1
    all_goals first
      | rfl
      | (funext k; rw [smul_pow, hpow, smul_smul, div_eq_inv_mul])
  · have := (Complex.hasSum_sinh z).smul_const S
    convert this using 1
    all_goals first
      | rfl
      | (funext k; rw [smul_pow, pow_succ S, hpow, one_mul, smul_smul, div_eq_inv_mul])

lemma evolve_heis {N : ℕ} (a b : Fin N) (hab : a ≠ b) (t : ℝ) :
    evolve (heisenbergExchange a b) t =
      Complex.exp (Complex.I * t / 2) • (Complex.cos t • (1 : Matrix (Qubits N) (Qubits N) ℂ) +
        (-(Complex.sin t) * Complex.I) • wireSwap a b) := by
  unfold evolve
  rw [swap_eq a b hab]
  have h1 : (-Complex.I * (t : ℂ)) •
      (wireSwap a b - (1 / 2 : ℂ) • (1 : Matrix (Qubits N) (Qubits N) ℂ)) =
      (Complex.I * t / 2) • (1 : Matrix (Qubits N) (Qubits N) ℂ) +
        ((-(t : ℂ)) * Complex.I) • wireSwap a b := by
    rw [smul_sub, smul_smul]
    module
  rw [h1, Matrix.exp_add_of_commute _ _ (Commute.smul_left (Commute.one_left _) _),
    exp_invol (1 : Matrix (Qubits N) (Qubits N) ℂ) (mul_one 1),
    exp_invol (wireSwap a b) (swap_sq a b), ← add_smul, Complex.cosh_add_sinh,
    Matrix.smul_mul, Matrix.one_mul, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_neg,
    Complex.sin_neg]

lemma evolve_quarter {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    ∃ w1 w2 : ℂ, w1 * w2 = 1 ∧
      evolve (heisenbergExchange a b) (Real.pi / 2) = w1 • wireSwap a b ∧
      evolve (heisenbergExchange a b) (-(Real.pi / 2)) = w2 • wireSwap a b := by
  refine ⟨Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) / 2) * (-Complex.I),
    Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) / 2) * Complex.I, ?_, ?_, ?_⟩
  · have : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) / 2) *
        Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) / 2) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) / 2 + Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) / 2 = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    calc _ = (Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) / 2) *
        Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) / 2)) * (-(Complex.I * Complex.I)) := by ring
      _ = 1 := by rw [this, Complex.I_mul_I]; ring
  · rw [evolve_heis a b hab]
    have hc : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      push_cast; exact Complex.cos_pi_div_two
    have hs : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
      push_cast; exact Complex.sin_pi_div_two
    rw [hc, hs, zero_smul, zero_add, smul_smul]
    congr 1
    ring
  · rw [evolve_heis a b hab]
    have hc : Complex.cos ((-(Real.pi / 2) : ℝ) : ℂ) = 0 := by
      push_cast; rw [Complex.cos_neg]; exact Complex.cos_pi_div_two
    have hs : Complex.sin ((-(Real.pi / 2) : ℝ) : ℂ) = -1 := by
      push_cast; rw [Complex.sin_neg, Complex.sin_pi_div_two]
    rw [hc, hs, zero_smul, zero_add, smul_smul]
    congr 1
    ring

lemma evolve_conj {N : ℕ} (S Y : Matrix (Qubits N) (Qubits N) ℂ) (hS : S * S = 1) (t : ℝ) :
    evolve (S * Y * S) t = S * evolve Y t * S := by
  unfold evolve
  have hinv : S⁻¹ = S := Matrix.inv_eq_right_inv hS
  have hU : IsUnit S := ⟨⟨S, S, hS, hS⟩, rfl⟩
  have : (-Complex.I * (t : ℂ)) • (S * Y * S) = S * ((-Complex.I * (t : ℂ)) • Y) * S⁻¹ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [this, Matrix.exp_conj _ _ hU, hinv]

lemma chain_step {N : ℕ} (d : ℕ) (a c : Fin N) (h : a.val + (d + 1) + 1 = c.val) :
    ∃ b : Fin N, a.val + d + 1 = b.val ∧ b.val + 1 = c.val ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      heisenbergExchange a c = wireSwap b c * heisenbergExchange a b * wireSwap b c := by
  refine ⟨⟨c.val - 1, by omega⟩, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
  · intro e; rw [Fin.ext_iff] at e; simp at e; omega
  · intro e; rw [Fin.ext_iff] at e; simp at e; omega
  · intro e; rw [Fin.ext_iff] at e; omega
  · have hab : a ≠ ⟨c.val - 1, by omega⟩ := by intro e; rw [Fin.ext_iff] at e; simp at e; omega
    have hac : a ≠ c := by intro e; rw [Fin.ext_iff] at e; omega
    rw [swap_conj_heis _ _ a _ hab, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

lemma lie_mem {N : ℕ} (scalar : Bool) : ∀ d : ℕ, ∀ a c : Fin N, a.val + d + 1 = c.val →
    Complex.I • heisenbergExchange a c ∈ exchangeLie N true scalar
  | 0, a, c, h => LieSubalgebra.subset_lieSpan
      (Or.inr ⟨a, c, fun e => by rw [Fin.ext_iff] at e; omega,
        fun _ => (show a.val + 1 = c.val by omega), rfl⟩)
  | d+1, a, c, h => by
    obtain ⟨b, h1, h2, hab, hbc, hac, hconj⟩ := chain_step d a c h
    have hY := lie_mem scalar d a b h1
    have hZ : Complex.I • heisenbergExchange b c ∈ exchangeLie N true scalar :=
      LieSubalgebra.subset_lieSpan (Or.inr ⟨b, c, hbc, fun _ => h2, rfl⟩)
    rw [hconj, lie_identity (wireSwap b c) (heisenbergExchange a b) (swap_sq b c),
      ← swap_eq b c hbc]
    exact add_mem hY (LieSubalgebra.smul_mem _ _ (LieSubalgebra.lie_mem _ hZ
      (LieSubalgebra.lie_mem _ hZ hY)))

lemma grp_mem {N : ℕ} (scalar : Bool) : ∀ d : ℕ, ∀ a c : Fin N, a.val + d + 1 = c.val →
    ∀ t : ℝ, evolve (heisenbergExchange a c) t ∈ exchangeGroup N true scalar
  | 0, a, c, h, t => Submonoid.subset_closure
      (Or.inr ⟨a, c, fun e => by rw [Fin.ext_iff] at e; omega,
        fun _ => (show a.val + 1 = c.val by omega), t, rfl⟩)
  | d+1, a, c, h, t => by
    obtain ⟨b, h1, h2, hab, hbc, hac, hconj⟩ := chain_step d a c h
    have hX := grp_mem scalar d a b h1 t
    obtain ⟨w1, w2, hw, hE1, hE2⟩ := evolve_quarter b c hbc
    have hm1 : evolve (heisenbergExchange b c) (Real.pi / 2) ∈ exchangeGroup N true scalar :=
      Submonoid.subset_closure (Or.inr ⟨b, c, hbc, fun _ => h2, _, rfl⟩)
    have hm2 : evolve (heisenbergExchange b c) (-(Real.pi / 2)) ∈ exchangeGroup N true scalar :=
      Submonoid.subset_closure (Or.inr ⟨b, c, hbc, fun _ => h2, _, rfl⟩)
    rw [hconj, evolve_conj _ _ (swap_sq b c)]
    have key : wireSwap b c * evolve (heisenbergExchange a b) t * wireSwap b c =
        evolve (heisenbergExchange b c) (Real.pi / 2) * evolve (heisenbergExchange a b) t *
          evolve (heisenbergExchange b c) (-(Real.pi / 2)) := by
      rw [hE1, hE2]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm w2 w1, hw, one_smul]
    rw [key]
    exact mul_mem (mul_mem hm1 hX) hm2

lemma lie_eq (N : ℕ) (s : Bool) : exchangeLie N false s = exchangeLie N true s := by
  apply le_antisymm
  · refine (LieSubalgebra.lieSpan_le).mpr ?_
    rintro A (⟨hs, rfl⟩ | ⟨a, b, hab, -, rfl⟩)
    · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨hs, rfl⟩)
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact lie_mem s (b.val - a.val - 1) a b (by omega)
      · rw [heis_symm b a hab.symm]
        exact lie_mem s (a.val - b.val - 1) b a (by omega)
  · apply LieSubalgebra.lieSpan_mono
    rintro A (⟨hs, rfl⟩ | ⟨a, b, hab, -, rfl⟩)
    · exact Or.inl ⟨hs, rfl⟩
    · exact Or.inr ⟨a, b, hab, fun h => absurd h (by decide), rfl⟩

lemma grp_eq (N : ℕ) (s : Bool) : exchangeGroup N false s = exchangeGroup N true s := by
  apply le_antisymm
  · refine (Submonoid.closure_le).mpr ?_
    rintro U (⟨hs, t, rfl⟩ | ⟨a, b, hab, -, t, rfl⟩)
    · exact Submonoid.subset_closure (Or.inl ⟨hs, t, rfl⟩)
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact grp_mem s (b.val - a.val - 1) a b (by omega) t
      · rw [heis_symm b a hab.symm]
        exact grp_mem s (a.val - b.val - 1) b a (by omega) t
  · apply Submonoid.closure_mono
    rintro U (⟨hs, t, rfl⟩ | ⟨a, b, hab, -, t, rfl⟩)
    · exact Or.inl ⟨hs, t, rfl⟩
    · exact Or.inr ⟨a, b, hab, fun h => absurd h (by decide), t, rfl⟩

end P49H

open P49H in
theorem solution (N : ℕ) (hN : 2 ≤ N) :
    exchangeLie N false false = exchangeLie N true false ∧
    exchangeLie N false true = exchangeLie N true true ∧
    exchangeGroup N false false = exchangeGroup N true false ∧
    exchangeGroup N false true = exchangeGroup N true true :=
  ⟨lie_eq N false, lie_eq N true, grp_eq N false, grp_eq N true⟩
