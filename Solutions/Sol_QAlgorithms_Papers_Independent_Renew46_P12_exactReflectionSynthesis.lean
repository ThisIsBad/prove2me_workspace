import Definitions.Def_QAlgorithms_Papers_Independent_Renew46_P12

open QAlgorithms QAlgorithms.Papers.Independent.Renew46.P12

namespace Eo5
noncomputable section

/-! ### circuits as a cost predicate -/
def Imp (N : ℕ) (M : Matrix (Qubits N) (Qubits N) ℂ) (s : ℕ) : Prop :=
  ∃ c : Circuit htcxGateSet N, c.unitary = M ∧ c.size ≤ s

theorem Imp.mul {N s t : ℕ} {A B : Matrix (Qubits N) (Qubits N) ℂ} (hA : Imp N A s)
    (hB : Imp N B t) : Imp N (A * B) (s + t) := by
  obtain ⟨c, hc, hs⟩ := hA
  obtain ⟨d, hd, ht⟩ := hB
  refine ⟨d ++ c, ?_, ?_⟩
  · rw [← hc, ← hd]; simp [Circuit.unitary]
  · simp only [Circuit.size, List.length_append] at *; omega

theorem Imp.one {N : ℕ} : Imp N 1 0 := ⟨[], rfl, le_refl _⟩

theorem Imp.mono {N s t : ℕ} {A : Matrix (Qubits N) (Qubits N) ℂ} (hA : Imp N A s) (h : s ≤ t) :
    Imp N A t := by
  obtain ⟨c, hc, hs⟩ := hA
  exact ⟨c, hc, hs.trans h⟩

theorem Imp.pow {N s : ℕ} {A : Matrix (Qubits N) (Qubits N) ℂ} (hA : Imp N A s) (k : ℕ) :
    Imp N (A ^ k) (k * s) := by
  induction k with
  | zero => simpa using Imp.one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hA

/-! ### permutation-like, block and diagonal matrices -/
def pm {N : ℕ} (f : Qubits N → Qubits N) : Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

theorem pm_mul {N : ℕ} (f g : Qubits N → Qubits N) : pm f * pm g = pm (f ∘ g) := by
  ext y z
  simp [pm, Matrix.mul_apply]

theorem pm_id {N : ℕ} : pm (id : Qubits N → Qubits N) = 1 := by
  ext y z
  simp [pm, Matrix.one_apply]

theorem pm_diag {N : ℕ} (f : Qubits N → Qubits N) (hf : ∀ z, f (f z) = z) (d : Qubits N → ℂ) :
    pm f * Matrix.diagonal d * pm f = Matrix.diagonal (d ∘ f) := by
  ext y z
  simp only [pm, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.of_apply]
  rw [Finset.sum_eq_single (f z)]
  · simp [hf, Matrix.diagonal_apply]
    by_cases h : y = z
    · simp [h]
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

def Blk {N : ℕ} (t : Fin N) (g : Qubits N → Matrix Bool Bool ℂ) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun y z => if ∀ a, a ≠ t → y a = z a then g z (y t) (z t) else 0

theorem Blk_mul {N : ℕ} (t : Fin N) (g h : Qubits N → Matrix Bool Bool ℂ)
    (hg : ∀ z b, g (Function.update z t b) = g z) :
    Blk t g * Blk t h = Blk t (fun z => g z * h z) := by
  ext y z
  simp only [Blk, Matrix.mul_apply, Matrix.of_apply]
  rw [← Fintype.sum_of_injective (fun b : Bool => Function.update z t b)
    (Function.update_injective z t) (fun b => if ∀ a, a ≠ t → y a = z a then
      g z (y t) b * h z b (z t) else 0)]
  · split_ifs <;> simp
  · intro u hu
    have : ¬ ∀ a, a ≠ t → u a = z a := by
      intro H
      apply hu
      refine ⟨u t, ?_⟩
      funext a
      by_cases ha : a = t
      · subst ha; simp
      · simp [ha, H a ha]
    simp [this]
  · intro b
    have h1 : (∀ a, a ≠ t → (Function.update z t b) a = z a) := by
      intro a ha; simp [ha]
    have h2 : (∀ a, a ≠ t → y a = (Function.update z t b) a) ↔ (∀ a, a ≠ t → y a = z a) := by
      constructor
      · intro H a ha; have := H a ha; simpa [ha] using this
      · intro H a ha; simpa [ha] using H a ha
    simp only [h1, h2, hg]
    split_ifs <;> simp

def E {N : ℕ} (t : Fin N) (M : Matrix Bool Bool ℂ) : Matrix (Qubits N) (Qubits N) ℂ :=
  Blk t (fun _ => M)

theorem E_mul {N : ℕ} (t : Fin N) (A B : Matrix Bool Bool ℂ) : E t A * E t B = E t (A * B) :=
  Blk_mul t _ _ (fun _ _ => rfl)

theorem agree_iff {N : ℕ} (t : Fin N) (y z : Qubits N) :
    ((∀ a, a ≠ t → y a = z a) ∧ y t = z t) ↔ y = z := by
  constructor
  · rintro ⟨h, h'⟩; funext a
    by_cases ha : a = t
    · subst ha; exact h'
    · exact h a ha
  · rintro rfl; simp

theorem Blk_diag {N : ℕ} (t : Fin N) (d : Qubits N → Bool → ℂ) :
    Blk t (fun z => Matrix.diagonal (d z)) = Matrix.diagonal (fun z => d z (z t)) := by
  ext y z
  simp only [Blk, Matrix.of_apply, Matrix.diagonal_apply]
  rw [← ite_and]
  simp only [agree_iff]
  split_ifs with h
  · rw [h]
  · rfl

def xorIn {N : ℕ} (t : Fin N) (f : Qubits N → Bool) (z : Qubits N) : Qubits N :=
  Function.update z t (xor (z t) (f z))

theorem Blk_xor {N : ℕ} (t : Fin N) (f : Qubits N → Bool) :
    Blk t (fun z => if f z then pauliX else 1) = pm (xorIn t f) := by
  ext y z
  simp only [Blk, Matrix.of_apply, pm, xorIn]
  have key : (y = Function.update z t (xor (z t) (f z))) ↔
      ((∀ a, a ≠ t → y a = z a) ∧ y t = xor (z t) (f z)) := by
    rw [← agree_iff t]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
  simp only [key, ite_and]
  split_ifs with h h2 h3 h3
  · cases hy : y t <;> cases hz : z t <;> simp_all [pauliX]
  · cases hy : y t <;> cases hz : z t <;> simp_all [pauliX]
  · cases hy : y t <;> cases hz : z t <;> simp_all
  · cases hy : y t <;> cases hz : z t <;> simp_all
  · rfl

theorem E_one {N : ℕ} (t : Fin N) : E t (1 : Matrix Bool Bool ℂ) = 1 := by
  have := Blk_diag t (fun _ _ => 1)
  simpa [E] using this

/-! ### elementary gates -/
def om : ℂ := Complex.exp (Complex.I * Real.pi / 4)

theorem om_pow_four : om ^ 4 = -1 := by
  rw [om, ← Complex.exp_nat_mul]
  rw [show ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem om_pow_eight : om ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, om_pow_four]; norm_num

theorem om_ne : om ≠ 0 := Complex.exp_ne_zero _

theorem imp_single {N : ℕ} (t : Fin N) (M : Matrix Bool Bool ℂ)
    (hM : Gate.ofMatrix1 M ∈ htcxGateSet) : Imp N (E t M) 1 := by
  let w : Fin (Gate.ofMatrix1 M).arity ↪ Fin N :=
    ⟨fun _ => t, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩
  refine ⟨[⟨Gate.ofMatrix1 M, hM, w⟩], ?_, le_refl _⟩
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_singleton,
    List.prod_singleton]
  ext y z
  simp only [embedOp, E, Blk, Matrix.of_apply]
  have : (∀ a, a ∉ Set.range w → y a = z a) ↔ (∀ a, a ≠ t → y a = z a) := by
    constructor
    · intro h a ha; apply h; rintro ⟨b, hb⟩; exact ha hb.symm
    · intro h a ha; apply h; rintro rfl; exact ha ⟨(0 : Fin 1), rfl⟩
  simp only [this]
  rfl

theorem imp_H {N : ℕ} (t : Fin N) : Imp N (E t hadamard) 1 :=
  imp_single t _ (by simp [htcxGateSet])

theorem imp_T {N : ℕ} (t : Fin N) : Imp N (E t gateT) 1 :=
  imp_single t _ (by simp [htcxGateSet])

def pairEmb {N : ℕ} (a t : Fin N) (h : a ≠ t) : Fin 2 ↪ Fin N :=
  ⟨![a, t], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem imp_cnot {N : ℕ} (a t : Fin N) (h : a ≠ t) : Imp N (pm (xorIn t (fun z => z a))) 1 := by
  let w : Fin (Gate.ofMatrix2 cnot).arity ↪ Fin N := pairEmb a t h
  refine ⟨[⟨Gate.ofMatrix2 cnot, by simp [htcxGateSet], w⟩], ?_, le_refl _⟩
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_singleton,
    List.prod_singleton]
  rw [← Blk_xor]
  ext y z
  simp only [embedOp, Blk, Matrix.of_apply]
  have h1 : (∀ b, b ∉ Set.range w → y b = z b) ↔ (∀ b, b ≠ a → b ≠ t → y b = z b) := by
    constructor
    · intro H b hb hb'; apply H; rintro ⟨i, hi⟩
      change Fin 2 at i
      fin_cases i
      · exact hb hi.symm
      · exact hb' hi.symm
    · intro H b hb
      exact H b (fun h => hb ⟨(0 : Fin 2), h.symm⟩) (fun h => hb ⟨(1 : Fin 2), h.symm⟩)
  have h2 : (∀ b, b ≠ t → y b = z b) ↔ ((∀ b, b ≠ a → b ≠ t → y b = z b) ∧ y a = z a) := by
    constructor
    · intro H; exact ⟨fun b _ hb => H b hb, H a h⟩
    · rintro ⟨H, H'⟩ b hb
      by_cases hba : b = a
      · rw [hba, H']
      · exact H b hba hb
  simp only [h1, h2, ite_and]
  split_ifs with H H' h3 h3
  · change cnot (y a, y t) (z a, z t) = _
    cases hy : y t <;> cases hz : z t <;> simp_all [cnot, pauliX]
  · change cnot (y a, y t) (z a, z t) = _
    cases hy : y t <;> cases hz : z t <;> simp_all [cnot]
  · change cnot (y a, y t) (z a, z t) = _
    simp [cnot, H']
  · rfl

theorem E_T_eq {N : ℕ} (t : Fin N) :
    E t gateT = Matrix.diagonal (fun z : Qubits N => om ^ (if z t then 1 else 0)) := by
  have := Blk_diag t (fun _ b => om ^ (if b then 1 else 0))
  rw [← this]
  congr 1
  funext z
  unfold gateT
  congr 1
  funext b
  cases b <;> simp [om]

/-- phases -/
def Dg {N : ℕ} (e : Qubits N → ℕ) : Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.diagonal (fun z => om ^ (e z))

theorem Dg_mul {N : ℕ} (e f : Qubits N → ℕ) : Dg e * Dg f = Dg (fun z => e z + f z) := by
  simp only [Dg, Matrix.diagonal_mul_diagonal, pow_add]

theorem Dg_congr {N : ℕ} (e f : Qubits N → ℕ) (h : ∀ z, e z % 8 = f z % 8) : Dg e = Dg f := by
  have key : ∀ k : ℕ, om ^ k = om ^ (k % 8) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, om_pow_eight, one_pow, one_mul]
  unfold Dg
  congr 1
  funext z
  rw [key (e z), key (f z), h z]

theorem Dg_pow {N : ℕ} (e : Qubits N → ℕ) (m : ℕ) : Dg e ^ m = Dg (fun z => m * e z) := by
  induction m with
  | zero => simp [Dg]
  | succ m ih => rw [pow_succ, ih, Dg_mul]; congr 1; funext z; ring

theorem imp_Tpow {N : ℕ} (t : Fin N) (m : ℕ) :
    Imp N (Dg (fun z : Qubits N => m * (z t).toNat)) m := by
  have := (imp_T t).pow m
  have e : E t gateT = Dg (fun z : Qubits N => (z t).toNat) := by
    rw [E_T_eq]; unfold Dg; congr 1; funext z; cases h : z t <;> simp [h]
  rw [e, Dg_pow, mul_one] at this
  exact this

end
end Eo5

namespace Eo5
noncomputable section

theorem om_eq : om = ((Real.sqrt 2 : ℝ) : ℂ) / 2 * (1 + Complex.I) := by
  rw [om, show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

theorem sq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sq2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := sq2; rw [h] at this; norm_num at this

theorem om_sq : om ^ 2 = Complex.I := by
  rw [om_eq]
  have := sq2
  have hI := Complex.I_sq
  linear_combination (1 + Complex.I) ^ 2 / 4 * this + (1 / 2 : ℂ) * hI

theorem sqrt2_om : ((Real.sqrt 2 : ℝ) : ℂ) = om - om ^ 3 := by
  rw [show om ^ 3 = om ^ 2 * om by ring, om_sq, om_eq]
  linear_combination (((Real.sqrt 2 : ℝ) : ℂ) / 2) * Complex.I_sq

theorem r_eq : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (om - om ^ 3) / 2 := by
  rw [← sqrt2_om, inv_eq_iff_eq_inv, inv_div, eq_div_iff sq2_ne, ← sq2]; ring

theorem hZh : hadamard * Matrix.diagonal (fun b : Bool => om ^ (4 * b.toNat)) * hadamard
    = pauliX := by
  have h := om_pow_four
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, Matrix.mul_apply, pauliX, Matrix.diagonal_apply, h, r_eq] <;>
    first | ring1 | linear_combination ((om ^ 2 - 2) / 2 : ℂ) * h

/-! ### Toffoli -/
theorem xorIn_invol {N : ℕ} (t : Fin N) (f : Qubits N → Bool)
    (hf : ∀ z b, f (Function.update z t b) = f z) (z : Qubits N) :
    xorIn t f (xorIn t f z) = z := by
  unfold xorIn
  rw [hf]
  simp

theorem imp_phaseXor {N s : ℕ} (t : Fin N) (f : Qubits N → Bool)
    (hf : ∀ z b, f (Function.update z t b) = f z) (hs : Imp N (pm (xorIn t f)) s) (m : ℕ) :
    Imp N (Dg (fun z => m * (xor (z t) (f z)).toNat)) (s + m + s) := by
  have := (hs.mul (imp_Tpow t m)).mul hs
  unfold Dg at this
  rw [pm_diag _ (xorIn_invol t f hf)] at this
  convert this using 3 with z
  simp [Dg, Function.comp_def, xorIn]

theorem hPhaseH {N : ℕ} (t : Fin N) (f : Qubits N → Bool)
    (hf : ∀ z b, f (Function.update z t b) = f z) :
    E t hadamard * Dg (fun z => 4 * (f z && z t).toNat) * E t hadamard = pm (xorIn t f) := by
  have e : Dg (fun z : Qubits N => 4 * (f z && z t).toNat) =
      Blk t (fun z => Matrix.diagonal (fun b => om ^ (4 * (f z && b).toNat))) := by
    rw [Blk_diag]; rfl
  rw [e, E, Blk_mul _ _ _ (fun _ _ => rfl), Blk_mul _ _ _ (fun z b => by simp only [hf]), ← Blk_xor]
  congr 1
  funext z
  cases f z
  · simp [hadamard_mul_self]
  · simpa using hZh

theorem update_ne' {N : ℕ} (z : Qubits N) (t a : Fin N) (b : Bool) (h : a ≠ t) :
    Function.update z t b a = z a := by simp [h]

theorem imp_xor2 {N : ℕ} (a b t : Fin N) (hat : a ≠ t) (hbt : b ≠ t) :
    Imp N (pm (xorIn t (fun z => xor (z a) (z b)))) 2 := by
  have := (imp_cnot a t hat).mul (imp_cnot b t hbt)
  rw [pm_mul] at this
  convert this using 2
  funext z w
  by_cases hw : w = t
  · subst hw
    simp only [xorIn, Function.comp, Function.update_self, update_ne' _ _ _ _ hat]
    cases z w <;> cases z a <;> cases z b <;> rfl
  · simp [xorIn, hw]

theorem imp_toffoli {N : ℕ} (a b t : Fin N) (hat : a ≠ t) (hbt : b ≠ t) :
    Imp N (pm (xorIn t (fun z => z a && z b))) 37 := by
  by_cases hab : a = b
  · subst hab
    simpa using (imp_cnot a t hat).mono (by norm_num)
  · have i1 := imp_Tpow a 1
    have i2 := imp_Tpow b 1
    have i3 := imp_Tpow t 1
    have i4 := imp_phaseXor b (fun z => z a) (fun z c => update_ne' _ _ _ _ hab)
      (imp_cnot a b hab) 7
    have i5 := imp_phaseXor t (fun z => z a) (fun z c => update_ne' _ _ _ _ hat)
      (imp_cnot a t hat) 7
    have i6 := imp_phaseXor t (fun z => z b) (fun z c => update_ne' _ _ _ _ hbt)
      (imp_cnot b t hbt) 7
    have i7 := imp_phaseXor t (fun z => xor (z a) (z b))
      (fun z c => by simp only [update_ne' _ _ _ _ hat, update_ne' _ _ _ _ hbt])
      (imp_xor2 a b t hat hbt) 1
    have h := (((((i1.mul i2).mul i3).mul i4).mul i5).mul i6).mul i7
    simp only [Dg_mul] at h
    have h2 := ((imp_H t).mul h).mul (imp_H t)
    rw [← hPhaseH t (fun z => z a && z b)
      (fun z c => by simp only [update_ne' _ _ _ _ hat, update_ne' _ _ _ _ hbt])]
    refine Imp.mono ?_ (le_refl 37)
    convert h2 using 3
    apply Dg_congr
    intro z
    cases z a <;> cases z b <;> cases z t <;> rfl

/-! ### multiply controlled NOT with borrowed wires -/
def andc {N : ℕ} (c : ℕ → Fin N) : ℕ → Qubits N → Bool
  | 0, z => z (c 0)
  | j + 1, z => andc c j z && z (c (j + 1))

theorem andc_congr {N : ℕ} (c : ℕ → Fin N) (j : ℕ) (z z' : Qubits N)
    (h : ∀ l, l ≤ j → z (c l) = z' (c l)) : andc c j z = andc c j z' := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih => simp only [andc]; rw [ih (fun l hl => h l (by omega)), h (j + 1) le_rfl]

theorem andc_iff {N : ℕ} (c : ℕ → Fin N) (j : ℕ) (z : Qubits N) :
    andc c j z = true ↔ ∀ l, l ≤ j → z (c l) = true := by
  induction j with
  | zero => simp [andc]
  | succ j ih =>
    simp only [andc, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ l hl
      rcases Nat.lt_or_ge l (j + 1) with h1 | h1
      · exact h l (by omega)
      · rw [show l = j + 1 by omega]; exact h'
    · intro h; exact ⟨fun l hl => h l (by omega), h _ le_rfl⟩

def chain {N : ℕ} (c d : ℕ → Fin N) : ℕ → Qubits N → Qubits N
  | 0 => id
  | 1 => xorIn (d 1) (fun z => z (c 0) && z (c 1))
  | j + 2 => xorIn (d (j + 2)) (fun z => z (d (j + 1)) && z (c (j + 2))) ∘ chain c d (j + 1) ∘
      xorIn (d (j + 2)) (fun z => z (d (j + 1)) && z (c (j + 2)))

theorem xorIn_same {N : ℕ} (t : Fin N) (f : Qubits N → Bool) (z : Qubits N) :
    xorIn t f z t = xor (z t) (f z) := by simp [xorIn]

theorem xorIn_ne {N : ℕ} (t a : Fin N) (f : Qubits N → Bool) (z : Qubits N) (h : a ≠ t) :
    xorIn t f z a = z a := by simp [xorIn, h]

theorem chain_spec {N : ℕ} (c d : ℕ → Fin N) (J : ℕ)
    (hd : ∀ i i', 1 ≤ i → i ≤ J → 1 ≤ i' → i' ≤ J → d i = d i' → i = i')
    (hcd : ∀ l i, l ≤ J → 1 ≤ i → i ≤ J → c l ≠ d i) (j : ℕ) (hj : j ≤ J) (z : Qubits N) :
    (∀ i, 1 ≤ i → i ≤ j → chain c d j z (d i) = xor (z (d i)) (andc c i z)) ∧
    (∀ w, (∀ i, 1 ≤ i → i ≤ j → w ≠ d i) → chain c d j z w = z w) := by
  induction j using Nat.strong_induction_on generalizing z with
  | _ j ih =>
    match j, ih, hj with
    | 0, _, _ => exact ⟨fun i h1 h2 => by omega, fun w _ => rfl⟩
    | 1, _, _ =>
      refine ⟨fun i h1 h2 => ?_, fun w hw => ?_⟩
      · obtain rfl : i = 1 := by omega
        simp only [chain]; rw [xorIn_same]; rfl
      · simp only [chain]; rw [xorIn_ne _ _ _ _ (hw 1 le_rfl le_rfl)]
    | j + 2, ih, hj =>
      set g : Qubits N → Bool := fun z => z (d (j + 1)) && z (c (j + 2)) with hg
      set T := xorIn (d (j + 2)) g with hT
      have hne : ∀ i, 1 ≤ i → i ≤ j + 1 → d i ≠ d (j + 2) := by
        intro i h1 h2 h3
        have := hd i (j + 2) h1 (by omega) (by omega) hj h3
        omega
      have hcne : ∀ l, l ≤ j + 2 → c l ≠ d (j + 2) := fun l hl => hcd l _ (by omega) (by omega) hj
      obtain ⟨ih1, ih2⟩ := ih (j + 1) (by omega) (by omega) (T z)
      have hch : chain c d (j + 2) z = T (chain c d (j + 1) (T z)) := rfl
      have ha : ∀ i, i ≤ j + 1 → andc c i (T z) = andc c i z := by
        intro i hi
        apply andc_congr
        intro l hl
        exact xorIn_ne _ _ _ _ (hcne l (by omega))
      refine ⟨fun i h1 h2 => ?_, fun w hw => ?_⟩
      · rcases Nat.lt_or_ge i (j + 2) with h3 | h3
        · rw [hch, hT, xorIn_ne _ _ _ _ (hne i h1 (by omega)), ← hT, ih1 i h1 (by omega),
            ha i (by omega), hT, xorIn_ne _ _ _ _ (hne i h1 (by omega))]
        · obtain rfl : i = j + 2 := by omega
          rw [hch, hT, xorIn_same, ← hT]
          rw [ih2 (d (j + 2)) (fun i h1 h2 h3 => hne i h1 h2 h3.symm)]
          simp only [hg]
          rw [ih1 (j + 1) (by omega) le_rfl, ha _ le_rfl,
            ih2 (c (j + 2)) (fun i h1 h2 => hcd _ _ hj h1 (by omega))]
          rw [hT, xorIn_same, xorIn_ne _ _ _ _ (hne (j + 1) (by omega) le_rfl),
            xorIn_ne _ _ _ _ (hcne (j + 2) le_rfl)]
          simp only [hg]
          have : andc c (j + 2) z = (andc c (j + 1) z && z (c (j + 2))) := rfl
          rw [this]
          cases z (d (j + 2)) <;> cases z (d (j + 1)) <;> cases z (c (j + 2)) <;>
            cases andc c (j + 1) z <;> rfl
      · rw [hch, hT, xorIn_ne _ _ _ _ (hw _ (by omega) le_rfl), ← hT,
          ih2 w (fun i h1 h2 => hw i h1 (by omega)), hT, xorIn_ne _ _ _ _ (hw _ (by omega) le_rfl)]

theorem imp_chain {N : ℕ} (c d : ℕ → Fin N) (J : ℕ)
    (hd : ∀ i i', 1 ≤ i → i ≤ J → 1 ≤ i' → i' ≤ J → d i = d i' → i = i')
    (hcd : ∀ l i, l ≤ J → 1 ≤ i → i ≤ J → c l ≠ d i) (j : ℕ) (hj : j ≤ J) :
    Imp N (pm (chain c d j)) (74 * j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih, hj with
    | 0, _, _ =>
      have : pm (chain c d 0) = 1 := pm_id
      rw [this]; exact Imp.one
    | 1, _, hj =>
      exact (imp_toffoli _ _ _ (hcd 0 1 (by omega) le_rfl hj) (hcd 1 1 hj le_rfl hj)).mono
        (by norm_num)
    | j + 2, ih, hj =>
      have ht := imp_toffoli (d (j + 1)) (c (j + 2)) (d (j + 2))
        (fun h => by have := hd _ _ (by omega) (by omega) (by omega) hj h; omega)
        (hcd _ _ hj (by omega) hj)
      have := (ht.mul (ih (j + 1) (by omega) (by omega))).mul ht
      rw [pm_mul, pm_mul] at this
      exact this.mono (by omega)

theorem imp_mcx {N : ℕ} (c d : ℕ → Fin N) (j : ℕ) (h1 : 1 ≤ j)
    (hd : ∀ i i', 1 ≤ i → i ≤ j → 1 ≤ i' → i' ≤ j → d i = d i' → i = i')
    (hcd : ∀ l i, l ≤ j → 1 ≤ i → i ≤ j → c l ≠ d i) :
    Imp N (pm (xorIn (d j) (andc c j))) (148 * j) := by
  have := (imp_chain c d j hd hcd j le_rfl).mul (imp_chain c d j hd hcd (j - 1) (by omega))
  rw [pm_mul] at this
  refine Imp.mono ?_ (show 74 * j + 74 * (j - 1) ≤ 148 * j by omega)
  convert this using 2
  funext z w
  obtain ⟨b1, b2⟩ := chain_spec c d j hd hcd (j - 1) (by omega) z
  obtain ⟨a1, a2⟩ := chain_spec c d j hd hcd j le_rfl (chain c d (j - 1) z)
  have ha : ∀ i, i ≤ j → andc c i (chain c d (j - 1) z) = andc c i z := by
    intro i hi
    apply andc_congr
    intro l hl
    exact b2 _ (fun i h1 h2 => hcd _ _ (by omega) h1 (by omega))
  simp only [Function.comp]
  by_cases hw : ∃ i, 1 ≤ i ∧ i ≤ j ∧ w = d i
  · obtain ⟨i, hi1, hi2, rfl⟩ := hw
    rw [a1 i hi1 hi2, ha i hi2]
    rcases Nat.lt_or_ge i j with h3 | h3
    · rw [b1 i hi1 (by omega), xorIn_ne _ _ _ _ (fun h => by have := hd _ _ hi1 hi2 h1 le_rfl h; omega)]
      cases z (d i) <;> cases andc c i z <;> rfl
    · obtain rfl : i = j := by omega
      rw [xorIn_same, b2 _ (fun i' h1' h2' h => by
        have := hd _ _ hi1 hi2 h1' (by omega) h; omega)]
  · push Not at hw
    rw [a2 w hw, b2 w (fun i h1 h2 => hw i h1 (by omega)), xorIn_ne _ _ _ _ (hw j h1 le_rfl)]

end
end Eo5

namespace Eo5
noncomputable section

/-! ### the phase gate on all data wires and the workspace wire -/
abbrev anc (n : ℕ) : Fin (n + 1) := Fin.natAdd n (0 : Fin 1)

def allT {n : ℕ} (z : Qubits (n + 1)) : Bool := decide (∀ i : Fin n, z (Fin.castAdd 1 i) = true)

def wr (n k : ℕ) : Fin (n + 1) := ⟨min k n, by omega⟩

theorem wr_ne {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (h : k ≠ l) : wr n k ≠ wr n l := by
  intro H
  have := congrArg Fin.val H
  simp only [wr] at this
  omega

theorem anc_eq (n : ℕ) : anc n = wr n n := by
  apply Fin.ext; simp [wr]

/-- the two halves -/
theorem halves (n : ℕ) (hn : 1 ≤ n) : ∃ a b : Qubits (n + 1) → Bool,
    (∀ z, (a z && b z) = allT z) ∧
    (∀ z v, a (Function.update z (anc n) v) = a z) ∧
    (∀ z v, b (Function.update z (anc n) v) = b z) ∧
    Imp (n + 1) (pm (xorIn (anc n) a)) (148 * n) ∧
    Imp (n + 1) (pm (xorIn (anc n) b)) (148 * n) := by
  set h := n / 2 with hh
  have ind : ∀ (c : ℕ → Fin (n + 1)) (j : ℕ), (∀ l, l ≤ j → c l ≠ anc n) →
      ∀ z v, andc c j (Function.update z (anc n) v) = andc c j z := by
    intro c j hc z v
    apply andc_congr
    intro l hl
    exact update_ne' _ _ _ _ (hc l hl)
  have gen : ∀ (c d : ℕ → Fin (n + 1)) (j : ℕ), j ≤ n → (∀ l, l ≤ j → c l ≠ anc n) →
      (∀ i i', 1 ≤ i → i < j → 1 ≤ i' → i' < j → d i = d i' → i = i') →
      (∀ i, 1 ≤ i → i < j → d i ≠ anc n) →
      (∀ l i, l ≤ j → 1 ≤ i → i < j → c l ≠ d i) →
      Imp (n + 1) (pm (xorIn (anc n) (andc c j))) (148 * n) := by
    intro c d j hj hc hd hda hcd
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact (imp_cnot (c 0) (anc n) (hc 0 le_rfl)).mono (by omega)
    · have := imp_mcx c (fun i => if i = j then anc n else d i) j h0 (by
        intro i i' h1 h2 h3 h4 h5
        by_cases e1 : i = j <;> by_cases e2 : i' = j
        · omega
        · simp only [e1, e2, if_true, if_false] at h5
          exact absurd h5.symm (hda i' h3 (by omega))
        · simp only [e1, e2, if_true, if_false] at h5
          exact absurd h5 (hda i h1 (by omega))
        · simp only [e1, e2, if_false] at h5
          exact hd i i' h1 (by omega) h3 (by omega) h5) (by
        intro l i hl h1 h2
        by_cases e1 : i = j
        · simpa [e1] using hc l hl
        · simpa [e1] using hcd l i hl h1 (by omega))
      simp only [if_true] at this
      exact this.mono (Nat.mul_le_mul_left _ hj)
  refine ⟨andc (fun l => wr n l) h, andc (fun l => wr n (h + l)) (n - 1 - h), ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [Bool.eq_iff_iff, Bool.and_eq_true, andc_iff, andc_iff, allT, decide_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      have e : ∀ k, (i : ℕ) = k → Fin.castAdd 1 i = wr n k := by
        intro k hk
        apply Fin.ext
        have := i.isLt
        simp only [wr, Fin.val_castAdd]; omega
      rcases Nat.lt_or_ge h (i : ℕ) with h3 | h3
      · rw [e (h + (i - h)) (by omega)]; exact h2 _ (by have := i.isLt; omega)
      · rw [e i rfl]; exact h1 _ h3
    · intro H
      have e : ∀ k, k < n → z (wr n k) = true := by
        intro k hk
        have := H ⟨k, hk⟩
        convert this using 2
        apply Fin.ext
        simp only [wr, Fin.val_castAdd]; omega
      exact ⟨fun l hl => e l (by omega), fun l hl => e _ (by omega)⟩
  · refine ind _ _ (fun l hl => ?_)
    rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
  · refine ind _ _ (fun l hl => ?_)
    rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
  · refine gen _ (fun i => wr n (h + i)) h (by omega) (fun l hl => ?_) ?_ ?_ ?_
    · rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
    · intro i i' h1 h2 h3 h4 h5
      by_contra hne
      exact wr_ne (by omega) (by omega) (show h + i ≠ h + i' by omega) h5
    · intro i h1 h2
      rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
    · intro l i hl h1 h2
      exact wr_ne (by omega) (by omega) (by omega)
  · refine gen _ (fun i => wr n (i - 1)) (n - 1 - h) (by omega) (fun l hl => ?_) ?_ ?_ ?_
    · rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
    · intro i i' h1 h2 h3 h4 h5
      by_contra hne
      exact wr_ne (by omega) (by omega) (show i - 1 ≠ i' - 1 by omega) h5
    · intro i h1 h2
      rw [anc_eq]; exact wr_ne (by omega) le_rfl (by omega)
    · intro l i hl h1 h2
      exact wr_ne (by omega) (by omega) (by omega)

def kexp {n : ℕ} (z : Qubits (n + 1)) : ℕ :=
  if allT z then (if z (anc n) then 2 else 6) else 0

theorem imp_K (n : ℕ) (hn : 1 ≤ n) : Imp (n + 1) (Dg (kexp (n := n))) (1200 * n) := by
  obtain ⟨a, b, hab, ha, hb, ia, ib⟩ := halves n hn
  have iab : Imp (n + 1) (pm (xorIn (anc n) (fun z => xor (a z) (b z)))) (148 * n + 148 * n) := by
    have := ia.mul ib
    rw [pm_mul] at this
    convert this using 2
    funext z w
    by_cases hw : w = anc n
    · subst hw
      have : a (xorIn (anc n) b z) = a z := ha _ _
      simp only [Function.comp, xorIn_same, this]
      cases z (anc n) <;> cases a z <;> cases b z <;> rfl
    · simp only [Function.comp, xorIn_ne _ _ _ _ hw]
  have h := (((imp_Tpow (anc n) 1).mul (imp_phaseXor _ a ha ia 7)).mul
    (imp_phaseXor _ b hb ib 7)).mul (imp_phaseXor _ _ (fun z v => by simp only [ha, hb]) iab 1)
  simp only [Dg_mul] at h
  have e : Dg (kexp (n := n)) = Dg (fun z => 1 * (z (anc n)).toNat +
      7 * (xor (z (anc n)) (a z)).toNat + 7 * (xor (z (anc n)) (b z)).toNat +
        1 * (xor (z (anc n)) (xor (a z) (b z))).toNat) := by
    apply Dg_congr
    intro z
    simp only [kexp, ← hab]
    cases a z <;> cases b z <;> cases z (anc n) <;> rfl
  rw [e]
  exact h.mono (by omega)

/-! ### clean implementation -/
def CI (n : ℕ) (V : Matrix (Qubits n) (Qubits n) ℂ) (s : ℕ) : Prop :=
  ∃ M : Matrix (Qubits (n + 1)) (Qubits (n + 1)) ℂ, Imp (n + 1) M s ∧
    ImplementsWithCleanAncillas (w := 1) M V

theorem act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

theorem clean_mul {n w : ℕ} {M M' : Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ}
    {V V' : Matrix (Qubits n) (Qubits n) ℂ} (h : ImplementsWithCleanAncillas M V)
    (h' : ImplementsWithCleanAncillas M' V') : ImplementsWithCleanAncillas (M * M') (V * V') := by
  intro ψ
  rw [act_mul, h', h, act_mul]

theorem CI.mul {n s t : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ} (hA : CI n A s)
    (hB : CI n B t) : CI n (A * B) (s + t) := by
  obtain ⟨M, h1, h2⟩ := hA
  obtain ⟨M', h1', h2'⟩ := hB
  exact ⟨M * M', h1.mul h1', clean_mul h2 h2'⟩

theorem CI.mono {n s t : ℕ} {A : Matrix (Qubits n) (Qubits n) ℂ} (hA : CI n A s) (h : s ≤ t) :
    CI n A t := by
  obtain ⟨M, h1, h2⟩ := hA
  exact ⟨M, h1.mono h, h2⟩

theorem clean_one {n w : ℕ} :
    ImplementsWithCleanAncillas (w := w) (1 : Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ)
      (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  intro ψ; simp [act]

theorem CI.one {n : ℕ} : CI n 1 0 := ⟨1, Imp.one, clean_one⟩

theorem act_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (i : ι) :
    act A ψ i = ∑ j, A i j * ψ j := rfl

theorem act_zero {n w : ℕ} (M : Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits n)) (y : Qubits (n + w)) :
    act M (zeroAncillaVec ψ w) y =
      ∑ x : Qubits n, M y (Fin.append x (fun _ : Fin w => false)) * ψ x := by
  rw [act_apply, ← (qubitsAppendEquiv n w).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (fun _ => false)]
  · change M y (Fin.append x _) * (if ((qubitsAppendEquiv n w)
      ((qubitsAppendEquiv n w).symm (x, _))).2 = _ then _ else _) = _
    simp
  · intro b _ hb
    change _ * (if ((qubitsAppendEquiv n w)
      ((qubitsAppendEquiv n w).symm (x, _))).2 = _ then _ else _) = _
    simp [hb]
  · simp

theorem clean_of_col {n w : ℕ} {M : Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ}
    {V : Matrix (Qubits n) (Qubits n) ℂ}
    (h : ∀ y x, M y (Fin.append x (fun _ : Fin w => false)) = idealMap V w y x) :
    ImplementsWithCleanAncillas M V := by
  intro ψ
  ext y
  rw [act_zero]
  simp only [h, idealMap, Matrix.of_apply]
  change _ = if (qubitsAppendEquiv n w y).2 = (fun _ => false) then
    act V ψ (qubitsAppendEquiv n w y).1 else 0
  split_ifs
  · rfl
  · simp

theorem col_of_clean {n w : ℕ} {M : Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ}
    {V : Matrix (Qubits n) (Qubits n) ℂ} (h : ImplementsWithCleanAncillas M V) (y x) :
    M y (Fin.append x (fun _ : Fin w => false)) = idealMap V w y x := by
  have := congrArg (fun v : EuclideanSpace ℂ (Qubits (n + w)) => v y) (h (ket x))
  simp only [act_zero] at this
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [ket, hb]) (by simp)] at this
  have e : M y (Fin.append x (fun _ : Fin w => false)) * (ket x : EuclideanSpace ℂ (Qubits n)) x =
      M y (Fin.append x (fun _ : Fin w => false)) := by simp [ket]
  rw [e] at this
  rw [this]
  change (if (qubitsAppendEquiv n w y).2 = (fun _ => false) then
    act V (ket x) (qubitsAppendEquiv n w y).1 else 0) = _
  simp only [idealMap, Matrix.of_apply]
  split_ifs
  · rw [act_apply, Finset.sum_eq_single x (fun b _ hb => by simp [ket, hb]) (by simp)]
    simp [ket]
  · rfl

end
end Eo5

namespace Eo5
noncomputable section

theorem gateT_pow (k : ℕ) : gateT ^ k = Matrix.diagonal (fun b : Bool => om ^ (k * b.toNat)) := by
  have : gateT = Matrix.diagonal (fun b : Bool => om ^ (b.toNat)) := by
    unfold gateT; congr 1; funext b; cases b <;> simp [om]
  rw [this, Matrix.diagonal_pow]
  congr 1; funext b; simp [← pow_mul, mul_comm]

theorem E_pow {N : ℕ} (t : Fin N) (M : Matrix Bool Bool ℂ) (k : ℕ) : E t M ^ k = E t (M ^ k) := by
  induction k with
  | zero => simp [E_one]
  | succ k ih => rw [pow_succ, ih, E_mul, pow_succ]

theorem r_sq : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← sq, sq2]; norm_num

theorem HDH (k : ℕ) : hadamard * gateT ^ k * hadamard =
    Matrix.of (fun a b : Bool => if a = b then (1 + om ^ k) / 2 else (1 - om ^ k) / 2) := by
  have h := r_sq
  rw [gateT_pow]
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, Matrix.mul_apply, Matrix.diagonal_apply] <;>
    first | linear_combination (1 + om ^ k) * h | linear_combination (1 - om ^ k) * h

theorem HDH' (k : ℕ) : hadamard * gateT ^ k * hadamard =
    Matrix.of (fun a b : Bool => if a = b then (1 + om ^ k) / 2 else (1 - om ^ k) / 2) := HDH k

theorem om6 : om ^ 6 = - om ^ 2 := by
  rw [show (6 : ℕ) = 4 + 2 by norm_num, pow_add, om_pow_four]; ring

theorem om7 : om ^ 7 = - om ^ 3 := by
  rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add, om_pow_four]; ring

def Bm : Matrix Bool Bool ℂ := hadamard * gateT ^ 2 * hadamard * gateT * hadamard
def Bm' : Matrix Bool Bool ℂ := hadamard * gateT ^ 7 * (hadamard * gateT ^ 6 * hadamard)

theorem Bm_inv : Bm * Bm' = 1 := by
  have e : Bm * Bm' = (hadamard * gateT ^ 2 * hadamard) * (gateT * (hadamard * hadamard) *
      gateT ^ 7) * (hadamard * gateT ^ 6 * hadamard) := by
    simp only [Bm, Bm', Matrix.mul_assoc]
  have e8 : gateT * gateT ^ 7 = 1 := by
    rw [← pow_succ', gateT_pow, ← Matrix.diagonal_one]
    congr 1; funext b; cases b <;> simp [om_pow_eight]
  rw [e, hadamard_mul_self, mul_one, e8, mul_one, HDH, HDH]
  have h := om_pow_four
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, om6] <;>
    first | linear_combination (-(1:ℂ) / 2) * h | linear_combination ((1:ℂ) / 2) * h | ring1

theorem Bm_Z : Bm * gateT ^ 4 * Bm' = hadamard := by
  have e : Bm * gateT ^ 4 * Bm' = (hadamard * gateT ^ 2 * hadamard) * (gateT *
      (hadamard * gateT ^ 4 * hadamard) * gateT ^ 7) * (hadamard * gateT ^ 6 * hadamard) := by
    simp only [Bm, Bm', Matrix.mul_assoc]
  have hX : hadamard * gateT ^ 4 * hadamard = pauliX := by rw [gateT_pow]; exact hZh
  have eT : gateT = gateT ^ 1 := (pow_one _).symm
  have eW : gateT * pauliX * gateT ^ 7 = Matrix.of (fun a b : Bool =>
      if a = b then 0 else if a then om else - om ^ 3) := by
    rw [eT, ← pow_mul, gateT_pow, gateT_pow]
    ext a b
    cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply, Matrix.diagonal_apply, om7]
  rw [e, hX, eW, HDH, HDH]
  have h := om_pow_four
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, om6, hadamard, r_eq] <;> ring_nf <;>
    simp only [show om ^ 5 = - om by rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, h]; ring, om7]
    <;> ring

theorem imp_B {N : ℕ} (t : Fin N) : Imp N (E t Bm) 6 := by
  have := (((((imp_H t).mul ((imp_T t).pow 2)).mul (imp_H t)).mul (imp_T t)).mul (imp_H t))
  simp only [E_pow, E_mul] at this
  exact this

theorem imp_B' {N : ℕ} (t : Fin N) : Imp N (E t Bm') 16 := by
  have := (((imp_H t).mul ((imp_T t).pow 7)).mul (((imp_H t).mul ((imp_T t).pow 6)).mul (imp_H t)))
  simp only [E_pow, E_mul] at this
  exact this

/-! ### phase at the all-ones string -/
def PhT (n m : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.diagonal (fun z => if ∀ i, z i = true then om ^ m else 1)

theorem allT_update {n : ℕ} (z : Qubits (n + 1)) (b : Bool) :
    allT (Function.update z (anc n) b) = allT z := by
  unfold allT
  congr 1
  apply propext
  refine forall_congr' (fun i => ?_)
  rw [update_ne']
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem HKH {n : ℕ} (u : ℕ) (hu : om ^ (2 * u) = - om ^ (6 * u)) :
    E (anc n) hadamard * Dg (fun z => u * kexp z) * E (anc n) hadamard =
      Blk (anc n) (fun z => if allT z then om ^ (6 * u) • pauliX else 1) := by
  have e : Dg (fun z : Qubits (n + 1) => u * kexp z) = Blk (anc n) (fun z => Matrix.diagonal
      (fun b => om ^ (u * (if allT z then (if b then 2 else 6) else 0)))) := by
    rw [Blk_diag]; rfl
  rw [e, E, Blk_mul _ _ _ (fun _ _ => rfl), Blk_mul _ _ _ (fun z b => by simp only [allT_update])]
  congr 1
  funext z
  cases allT z
  · simp [hadamard_mul_self]
  · have h := r_sq
    ext a b
    cases a <;> cases b <;>
      simp [hadamard, Matrix.mul_apply, Matrix.diagonal_apply, pauliX, mul_comm u, hu]
      <;> linear_combination (2 * om ^ (6 * u)) * h

theorem ci_PhT (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ 28) : CI n (PhT n m) (10000 * n) := by
  have k1 := imp_K n hn
  have k7 := k1.pow 7
  rw [Dg_pow] at k7
  have k1' : Imp (n + 1) (Dg (fun z => 1 * kexp (n := n) z)) (1200 * n) := by simpa using k1
  have q1 := ((imp_H (anc n)).mul k1').mul (imp_H (anc n))
  have q7 := ((imp_H (anc n)).mul k7).mul (imp_H (anc n))
  rw [HKH 1 (by norm_num [om6])] at q1
  rw [HKH 7 (by
    rw [show 2 * 7 = 8 + 6 by norm_num, show 6 * 7 = 8 * 5 + 2 by norm_num, pow_add, pow_add,
      pow_mul, om_pow_eight, om6]; ring)] at q7
  have tot := (q7.mul (imp_Tpow (anc n) m)).mul q1
  have e : Dg (fun z : Qubits (n + 1) => m * (z (anc n)).toNat) =
      Blk (anc n) (fun z => Matrix.diagonal (fun b => om ^ (m * b.toNat))) := by
    rw [Blk_diag]; rfl
  rw [e, Blk_mul _ _ _ (fun z b => by simp only [allT_update]),
    Blk_mul _ _ _ (fun z b => by simp only [allT_update])] at tot
  refine ⟨_, tot.mono (by omega), clean_of_col ?_⟩
  intro y x
  have hall : allT (Fin.append x (fun _ : Fin 1 => false)) = decide (∀ i, x i = true) := by
    simp [allT]
  have hanc : Fin.append x (fun _ : Fin 1 => false) (anc n) = false := by simp [anc]
  simp only [Blk, Matrix.of_apply, hall, hanc, idealMap, PhT, Matrix.diagonal_apply]
  have c1 : (∀ a, a ≠ anc n → y a = Fin.append x (fun _ : Fin 1 => false) a) ↔
      (qubitsAppendEquiv n 1 y).1 = x := by
    constructor
    · intro H; funext i
      have := H (Fin.castAdd 1 i) (by
        intro h; have := congrArg Fin.val h; simp at this; omega)
      simpa [qubitsAppendEquiv] using this
    · intro H a
      refine Fin.addCases (fun i _ => ?_) (fun j hj => ?_) a
      · rw [← H]; simp [qubitsAppendEquiv]
      · exact absurd (by rw [Subsingleton.elim j 0]) hj
  have c2 : (qubitsAppendEquiv n 1 y).2 = (fun _ => false) ↔ y (anc n) = false := by
    constructor
    · intro H; exact congrFun H 0
    · intro H; funext j; rw [Subsingleton.elim j 0]; exact H
  simp only [c1, c2]
  by_cases h1 : (qubitsAppendEquiv n 1 y).1 = x
  · simp only [h1, if_true]
    have h8 : om ^ (6 * 7) * om ^ m * om ^ 6 = om ^ m := by
      rw [mul_right_comm, ← pow_add, show 6 * 7 + 6 = 8 * 6 by norm_num, pow_mul, om_pow_eight]
      ring
    by_cases h2 : ∀ i, x i = true
    · cases h3 : y (anc n) <;>
        simp [h2, pauliX, Matrix.mul_apply, Matrix.diagonal_apply]
      linear_combination h8
    · cases h3 : y (anc n) <;>
        simp [h2, Matrix.diagonal_apply]
  · simp [h1]

/-! ### lifting circuits without workspace -/
theorem lift_gate {n k : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    ImplementsWithCleanAncillas (w := 1) (embedOp M (w.trans (Fin.castAddEmb 1))) (embedOp M w) := by
  apply clean_of_col
  intro y x
  simp only [embedOp, idealMap, Matrix.of_apply]
  have c : (∀ a : Fin (n + 1), a ∉ Set.range (w.trans (Fin.castAddEmb 1)) →
      y a = Fin.append x (fun _ : Fin 1 => false) a) ↔
      ((qubitsAppendEquiv n 1 y).2 = (fun _ => false) ∧
        ∀ a, a ∉ Set.range w → (qubitsAppendEquiv n 1 y).1 a = x a) := by
    constructor
    · intro H
      constructor
      · funext j
        have := H (Fin.natAdd n j) (by
          rintro ⟨b, hb⟩
          have := congrArg Fin.val hb
          have h2 := (w b).isLt
          simp at this; omega)
        simpa [qubitsAppendEquiv] using this
      · intro a ha
        have := H (Fin.castAdd 1 a) (by
          rintro ⟨b, hb⟩
          apply ha
          refine ⟨b, ?_⟩
          have := congrArg Fin.val hb
          exact Fin.ext (by simpa using this))
        simpa [qubitsAppendEquiv] using this
    · rintro ⟨H1, H2⟩ a
      refine Fin.addCases (fun i hi => ?_) (fun j _ => ?_) a
      · have := H2 i (by rintro ⟨b, hb⟩; exact hi ⟨b, by rw [← hb]; rfl⟩)
        simpa [qubitsAppendEquiv] using this
      · have := congrFun H1 j
        simpa [qubitsAppendEquiv] using this
  have e1 : y ∘ (w.trans (Fin.castAddEmb 1)) = (qubitsAppendEquiv n 1 y).1 ∘ w := rfl
  have e2 : Fin.append x (fun _ : Fin 1 => false) ∘ (w.trans (Fin.castAddEmb 1)) = x ∘ w := by
    funext b; simp
  simp only [c, e1, e2, ite_and]

theorem Imp.lift {n s : ℕ} {V : Matrix (Qubits n) (Qubits n) ℂ} (h : Imp n V s) : CI n V s := by
  obtain ⟨c, rfl, hs⟩ := h
  refine CI.mono ?_ hs
  clear hs
  induction c with
  | nil => exact CI.one
  | cons g c ih =>
    have e : Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
      simp [Circuit.unitary]
    rw [e]
    refine CI.mono (ih.mul (t := 1) ?_) (by simp [Circuit.size])
    refine ⟨embedOp g.gate.mat (g.wires.trans (Fin.castAddEmb 1)), 
      ⟨[⟨g.gate, g.mem, g.wires.trans (Fin.castAddEmb 1)⟩], ?_, le_refl 1⟩,
      lift_gate _ _⟩
    simp [Circuit.unitary]

end
end Eo5

namespace Eo5
noncomputable section

theorem imp_X {N : ℕ} (t : Fin N) : Imp N (pm (xorIn t (fun _ => true))) 6 := by
  have := ((imp_H t).mul (imp_Tpow t 4)).mul (imp_H t)
  have e := hPhaseH t (fun _ => true) (fun _ _ => rfl)
  simp only [Bool.true_and] at e
  rw [e] at this
  exact this

def fan {N : ℕ} (g : Qubits N → Bool) (δ : Fin N → Bool) (z : Qubits N) : Qubits N :=
  fun a => xor (z a) (g z && δ a)

theorem imp_fan {N s : ℕ} (g : Qubits N → Bool) (δ : Fin N → Bool)
    (hg : ∀ a, δ a = true → ∀ z b, g (Function.update z a b) = g z)
    (hi : ∀ a, δ a = true → Imp N (pm (xorIn a g)) s) : Imp N (pm (fan g δ)) (N * s) := by
  have key : ∀ S : Finset (Fin N),
      Imp N (pm (fan g (fun a => δ a && decide (a ∈ S)))) (S.card * s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : fan g (fun a => δ a && decide (a ∈ (∅ : Finset (Fin N)))) = id := by
        funext z a; simp [fan]
      rw [this, pm_id]; simpa using Imp.one
    | insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha]
      cases hδ : δ a
      · have : fan g (fun b => δ b && decide (b ∈ insert a S)) =
            fan g (fun b => δ b && decide (b ∈ S)) := by
          funext z b
          by_cases hb : b = a
          · subst hb; simp [fan, hδ]
          · simp [fan, hb]
        rw [this]; exact ih.mono (Nat.mul_le_mul_right _ (by omega))
      · have h := ih.mul (hi a hδ)
        rw [pm_mul] at h
        have e : fan g (fun b => δ b && decide (b ∈ insert a S)) =
            fan g (fun b => δ b && decide (b ∈ S)) ∘ xorIn a g := by
          funext z b
          have h1 : g (xorIn a g z) = g z := hg a hδ z _
          simp only [Function.comp, fan, h1]
          by_cases hb : b = a
          · subst hb; rw [xorIn_same]; simp [hδ, ha]
          · rw [xorIn_ne _ _ _ _ hb]; simp [hb]
        rw [e]; exact h.mono (by rw [Nat.succ_mul])
  have := key Finset.univ
  simpa using this

theorem fan_invol {N : ℕ} (g : Qubits N → Bool) (δ : Fin N → Bool)
    (hg : ∀ z, g (fan g δ z) = g z) (z : Qubits N) : fan g δ (fan g δ z) = z := by
  funext a
  have : fan g δ (fan g δ z) a = xor (fan g δ z a) (g (fan g δ z) && δ a) := rfl
  rw [this, hg]
  simp [fan]

/-- phase `ω^m` at one basis state -/
def Phg {ι : Type*} [DecidableEq ι] (x : ι) (m : ℕ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun z => if z = x then om ^ m else 1)

theorem ci_Ph (n : ℕ) (hn : 1 ≤ n) (x : Qubits n) (m : ℕ) (hm : m ≤ 28) :
    CI n (Phg x m) (10012 * n) := by
  set μ : Fin n → Bool := fun a => !x a with hμ
  have h1 := (imp_fan (s := 6) (fun _ : Qubits n => true) μ (fun _ _ _ _ => rfl)
    (fun a _ => imp_X a)).lift
  have h := (h1.mul (ci_PhT n hn m hm)).mul h1
  rw [PhT, pm_diag _ (fan_invol _ _ (fun _ => rfl))] at h
  have e : Phg x m = Matrix.diagonal ((fun z : Qubits n => if ∀ i, z i = true then om ^ m else 1) ∘
      fan (fun _ => true) μ) := by
    unfold Phg
    congr 1
    funext z
    have : (∀ i, fan (fun _ => true) μ z i = true) ↔ z = x := by
      rw [funext_iff]
      refine forall_congr' (fun i => ?_)
      simp only [fan, hμ]
      cases z i <;> cases x i <;> simp
    simp only [Function.comp, this]
  rw [e]
  exact h.mono (by omega)

/-- Hadamard on the ordered pair of basis states `(x, y)`. -/
def G2 {ι : Type*} [DecidableEq ι] (x y : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i = x then (if j = x then (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ else
      if j = y then (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ else 0)
    else if i = y then (if j = x then (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ else
      if j = y then -(((Real.sqrt 2 : ℝ) : ℂ))⁻¹ else 0)
    else if i = j then 1 else 0

theorem G2_conj {N : ℕ} (f : Qubits N → Qubits N) (hf : ∀ z, f (f z) = z) (x y : Qubits N) :
    pm f * G2 (f x) (f y) * pm f = G2 x y := by
  have inj : ∀ a b, f a = f b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← hf a, h, hf], fun h => by rw [h]⟩
  have e : ∀ i u, (i = f u) ↔ (u = f i) := fun i u =>
    ⟨fun h => by rw [h, hf], fun h => by rw [h, hf]⟩
  ext i j
  simp only [pm, Matrix.mul_apply, Matrix.of_apply, e i, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
  simp only [G2, Matrix.of_apply, inj]

theorem G2_blk {N : ℕ} (t : Fin N) (x : Qubits N) (hx : x t = false) :
    G2 x (Function.update x t true) =
      Blk t (fun z => if (∀ a, a ≠ t → z a = x a) then hadamard else 1) := by
  have hxi : ∀ i : Qubits N, i = x ↔ ((∀ a, a ≠ t → i a = x a) ∧ i t = false) := by
    intro i; rw [← agree_iff t, hx]
  have hyi : ∀ i : Qubits N, i = Function.update x t true ↔
      ((∀ a, a ≠ t → i a = x a) ∧ i t = true) := by
    intro i
    rw [← agree_iff t]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
  ext i j
  simp only [G2, Blk, Matrix.of_apply, hxi, hyi]
  by_cases h1 : ∀ a, a ≠ t → i a = j a
  · by_cases h2 : ∀ a, a ≠ t → j a = x a
    · have h3 : ∀ a, a ≠ t → i a = x a := fun a ha => (h1 a ha).trans (h2 a ha)
      rw [if_pos h1]
      simp only [eq_true h2, eq_true h3, true_and, if_true]
      cases i t <;> cases j t <;> simp [hadamard]
    · have h3 : ¬ ∀ a, a ≠ t → i a = x a := fun H => h2 (fun a ha => (h1 a ha).symm.trans (H a ha))
      rw [if_pos h1]
      simp only [h2, h3, false_and, if_false, ← agree_iff t i j]
      simp only [eq_true h1, true_and, Matrix.one_apply]
  · rw [if_neg h1]
    have hij : i ≠ j := fun h => h1 (fun a _ => by rw [h])
    by_cases h3 : ∀ a, a ≠ t → i a = x a
    · have h2 : ¬ ∀ a, a ≠ t → j a = x a := fun H => h1 (fun a ha => (h3 a ha).trans (H a ha).symm)
      simp only [h2, false_and, if_false, hij]
      simp only [eq_true h3, true_and]
      cases i t <;> simp
    · simp only [h3, false_and, if_false, hij]

theorem ci_G2_adj (n : ℕ) (hn : 1 ≤ n) (t : Fin n) (x : Qubits n) (hx : x t = false) :
    CI n (G2 x (Function.update x t true)) (10034 * n) := by
  have h := ((imp_B t).lift.mul (ci_Ph n hn (Function.update x t true) 4 (by norm_num))).mul
    (imp_B' t).lift
  have e : Phg (Function.update x t true) 4 = Blk t (fun z =>
      if (∀ a, a ≠ t → z a = x a) then gateT ^ 4 else 1) := by
    have : (fun z : Qubits n => if (∀ a, a ≠ t → z a = x a) then gateT ^ 4 else 1) =
        fun z => Matrix.diagonal (fun b : Bool =>
          if (∀ a, a ≠ t → z a = x a) then om ^ (4 * b.toNat) else 1) := by
      funext z
      split_ifs
      · exact gateT_pow 4
      · simp
    rw [this, Blk_diag]
    unfold Phg
    congr 1
    funext z
    have hz : z = Function.update x t true ↔ ((∀ a, a ≠ t → z a = x a) ∧ z t = true) := by
      rw [← agree_iff t]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨fun a ha => by simpa [ha] using h a ha, by simpa using h'⟩
    simp only [hz]
    by_cases h1 : ∀ a, a ≠ t → z a = x a
    · cases h2 : z t <;> simp [h1]
    · simp [h1]
  have hind : ∀ z b, (∀ a, a ≠ t → (Function.update z t b) a = x a) ↔
      (∀ a, a ≠ t → z a = x a) := by
    intro z b
    refine forall_congr' (fun a => ?_)
    refine imp_congr_right (fun ha => ?_)
    rw [update_ne' _ _ _ _ ha]
  rw [e, E, Blk_mul _ _ _ (fun _ _ => rfl), E, Blk_mul _ _ _ (fun z b => by simp only [hind])] at h
  rw [G2_blk t x hx]
  refine CI.mono (s := 6 + 10012 * n + 16) ?_ (by omega)
  convert h using 2
  funext z
  split_ifs
  · exact Bm_Z.symm
  · rw [mul_one]; exact Bm_inv.symm

theorem ci_G2 (n : ℕ) (hn : 1 ≤ n) (x y : Qubits n) (hxy : x ≠ y) :
    CI n (G2 x y) (10060 * n) := by
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := by
    by_contra h; push Not at h; exact hxy (funext h)
  -- first step: normalise the bit `t` of `x`
  set f1 : Qubits n → Qubits n := fan (fun _ => true) (fun a => decide (a = t) && x t) with hf1
  have i1 : Imp n (pm f1) (n * 6) := imp_fan _ _ (fun _ _ _ _ => rfl) (fun a _ => imp_X a)
  have v1 : ∀ z, f1 (f1 z) = z := fan_invol _ _ (fun _ => rfl)
  set x1 := f1 x
  set y1 := f1 y
  have hx1 : x1 t = false := by simp [x1, hf1, fan]
  have hy1 : y1 t = true := by
    simp only [y1, hf1, fan]
    revert ht
    cases x t <;> cases y t <;> simp
  set f2 : Qubits n → Qubits n :=
    fan (fun z => z t) (fun a => !decide (a = t) && xor (x1 a) (y1 a)) with hf2
  have i2 : Imp n (pm f2) (n * 1) := by
    apply imp_fan
    · intro a ha z b
      have : a ≠ t := by rintro rfl; simp at ha
      exact update_ne' _ _ _ _ this.symm
    · intro a ha
      have : a ≠ t := by rintro rfl; simp at ha
      exact imp_cnot t a this.symm
  have v2 : ∀ z, f2 (f2 z) = z := fan_invol _ _ (fun z => by simp [fan])
  have hx2 : f2 x1 = x1 := by
    funext a; simp [hf2, fan, hx1]
  have hy2 : f2 y1 = Function.update x1 t true := by
    funext a
    by_cases ha : a = t
    · subst ha; simp [hf2, fan, hy1]
    · simp only [hf2, fan, hy1, ha, Function.update_of_ne ha, ne_eq, not_false_eq_true]
      cases x1 a <;> cases y1 a <;> simp
  have h := ci_G2_adj n hn t x1 hx1
  rw [← hy2] at h
  have h' := (i2.lift.mul h).mul i2.lift
  have e2 : pm f2 * G2 x1 (f2 y1) * pm f2 = G2 x1 y1 := by
    have := G2_conj f2 v2 x1 y1
    rwa [hx2] at this
  rw [e2] at h'
  have h'' := (i1.lift.mul h').mul i1.lift
  rw [G2_conj f1 v1 x y] at h''
  exact h''.mono (by omega)

end
end Eo5

namespace Eo5
noncomputable section

/-! ### the cyclotomic integers `ℤ[ω]` -/
def zv (q : Fin 4 → ℤ) : ℂ := q 0 + q 1 * om + q 2 * om ^ 2 + q 3 * om ^ 3

abbrev s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

def odd4 (q : Fin 4 → ℤ) : Prop := (q 0 + q 1 + q 2 + q 3) % 2 = 1
def T0 (q : Fin 4 → ℤ) : Prop := (q 0 + q 2) % 2 = 0 ∧ (q 1 + q 3) % 2 = 0

instance : DecidablePred odd4 := fun q => by unfold odd4; infer_instance
instance : DecidablePred T0 := fun q => by unfold T0; infer_instance

theorem div_s2 (s : Fin 4 → ℤ) (h0 : (s 0 + s 2) % 2 = 0) (h1 : (s 1 + s 3) % 2 = 0) :
    ∃ u : Fin 4 → ℤ, zv s = s2 * zv u ∧ u 0 + u 2 = s 1 ∧ u 1 + u 3 = s 2 := by
  obtain ⟨e, he⟩ : ∃ e, s 0 + s 2 = 2 * e := ⟨(s 0 + s 2) / 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, s 1 + s 3 = 2 * f := ⟨(s 1 + s 3) / 2, by omega⟩
  refine ⟨![s 1 - f, e, f, s 2 - e], ?_, by simp, by simp⟩
  have he' : (s 0 : ℂ) = 2 * e - s 2 := by
    have : s 0 = 2 * e - s 2 := by omega
    rw [this]; push_cast; ring
  have hf' : (s 3 : ℂ) = 2 * f - s 1 := by
    have : s 3 = 2 * f - s 1 := by omega
    rw [this]; push_cast; ring
  have h := om_pow_four
  simp only [zv, s2, sqrt2_om, he', hf']
  simp
  linear_combination (e + f * om + (s 2 - e) * om ^ 2 - (s 2 - e) : ℂ) * h

theorem parA : ∀ a b c d a' b' c' d' : ZMod 2, a + b + c + d = 1 → a' + b' + c' + d' = 1 →
    (a + a' = b + b' ∧ b + b' = c + c' ∧ c + c' = d + d') ∨
    (a + d' = b + a' ∧ b + a' = c + b' ∧ c + b' = d + c') ∨
    (a + c' = b + d' ∧ b + d' = c + a' ∧ c + a' = d + b') ∨
    (a + b' = b + c' ∧ b + c' = c + d' ∧ c + d' = d + a') := by decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem parB : ∀ a b c d a' b' c' d' : ZMod 2, a + c = 1 → b + d = 1 → a' + c' = 1 → b' + d' = 1 →
    (a + a' = 0 ∧ b + b' = 0 ∧ c + c' = 0 ∧ d + d' = 0) ∨
    (a + d' = 0 ∧ b + a' = 0 ∧ c + b' = 0 ∧ d + c' = 0) ∨
    (a + c' = 0 ∧ b + d' = 0 ∧ c + a' = 0 ∧ d + b' = 0) ∨
    (a + b' = 0 ∧ b + c' = 0 ∧ c + d' = 0 ∧ d + a' = 0) := by decide

def rot (q : Fin 4 → ℤ) : ℕ → Fin 4 → ℤ
  | 0 => q
  | m + 1 => ![-(rot q m) 3, (rot q m) 0, (rot q m) 1, (rot q m) 2]

theorem zv_rot (q : Fin 4 → ℤ) (m : ℕ) : zv (rot q m) = om ^ m * zv q := by
  induction m with
  | zero => simp [rot]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← ih]
    have h := om_pow_four
    simp [zv, rot]
    linear_combination (-(rot q m 3) : ℂ) * h

theorem z2 (a : ℤ) : (a : ZMod 2) = 0 ↔ a % 2 = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega

theorem z2' (a b : ℤ) : (a : ZMod 2) = (b : ZMod 2) ↔ a % 2 = b % 2 := by
  rw [ZMod.intCast_eq_intCast_iff]; rfl

theorem rotA (p q : Fin 4 → ℤ) (hp : odd4 p) (hq : odd4 q) : ∃ m, m < 4 ∧
    (p 0 + rot q m 0) % 2 = (p 1 + rot q m 1) % 2 ∧ (p 1 + rot q m 1) % 2 = (p 2 + rot q m 2) % 2 ∧
    (p 2 + rot q m 2) % 2 = (p 3 + rot q m 3) % 2 := by
  have h1 : ((p 0 : ZMod 2) + p 1 + p 2 + p 3) = 1 := by
    have := (z2' (p 0 + p 1 + p 2 + p 3) 1).2 (by simpa [odd4] using hp)
    push_cast at this; exact this
  have h2 : ((q 0 : ZMod 2) + q 1 + q 2 + q 3) = 1 := by
    have := (z2' (q 0 + q 1 + q 2 + q 3) 1).2 (by simpa [odd4] using hq)
    push_cast at this; exact this
  rcases parA _ _ _ _ _ _ _ _ h1 h2 with h | h | h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2'] at this
    exact this
  · refine ⟨1, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2'] at this
    simp [rot]; omega
  · refine ⟨2, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2'] at this
    simp [rot]; omega
  · refine ⟨3, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2'] at this
    simp [rot]; omega

theorem rotB (p q : Fin 4 → ℤ) (hp : (p 0 + p 2) % 2 = 1 ∧ (p 1 + p 3) % 2 = 1)
    (hq : (q 0 + q 2) % 2 = 1 ∧ (q 1 + q 3) % 2 = 1) : ∃ m, m < 4 ∧
    (p 0 + rot q m 0) % 2 = 0 ∧ (p 1 + rot q m 1) % 2 = 0 ∧ (p 2 + rot q m 2) % 2 = 0 ∧
    (p 3 + rot q m 3) % 2 = 0 := by
  have c : ∀ a b : ℤ, (a + b) % 2 = 1 → (a : ZMod 2) + b = 1 := by
    intro a b h
    have := (z2' (a + b) 1).2 (by simpa using h)
    push_cast at this; exact this
  rcases parB _ _ _ _ _ _ _ _ (c _ _ hp.1) (c _ _ hp.2) (c _ _ hq.1) (c _ _ hq.2)
    with h | h | h | h
  · refine ⟨0, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2] at this
    exact this
  · refine ⟨1, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2] at this
    simp [rot]; omega
  · refine ⟨2, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2] at this
    simp [rot]; omega
  · refine ⟨3, by norm_num, ?_⟩
    have := h
    simp only [← Int.cast_add, z2] at this
    simp [rot]; omega

theorem zv_add (p q : Fin 4 → ℤ) : zv (fun i => p i + q i) = zv p + zv q := by
  simp only [zv]; push_cast; ring

theorem zv_sub (p q : Fin 4 → ℤ) : zv (fun i => p i - q i) = zv p - zv q := by
  simp only [zv]; push_cast; ring

/-- combining two residues with odd weight -/
theorem pairA (p q : Fin 4 → ℤ) (hp : odd4 p) (hq : odd4 q) : ∃ m, m < 4 ∧ ∃ u v : Fin 4 → ℤ,
    zv p + om ^ m * zv q = s2 * zv u ∧ zv p - om ^ m * zv q = s2 * zv v ∧ ¬ odd4 u ∧ ¬ odd4 v := by
  obtain ⟨m, hm, h1, h2, h3⟩ := rotA p q hp hq
  obtain ⟨u, hu, hu1, hu2⟩ := div_s2 (fun i => p i + rot q m i) (by omega)
    (by omega)
  obtain ⟨v, hv, hv1, hv2⟩ := div_s2 (fun i => p i - rot q m i) (by omega)
    (by omega)
  rw [zv_add, zv_rot] at hu
  rw [zv_sub, zv_rot] at hv
  exact ⟨m, hm, u, v, hu, hv, by unfold odd4; omega, by unfold odd4; omega⟩

/-- combining two residues of type `1+ω` -/
theorem pairB (p q : Fin 4 → ℤ) (hp : ¬ T0 p) (hp' : ¬ odd4 p) (hq : ¬ T0 q) (hq' : ¬ odd4 q) :
    ∃ m, m < 4 ∧ ∃ u v : Fin 4 → ℤ,
    zv p + om ^ m * zv q = s2 * zv u ∧ zv p - om ^ m * zv q = s2 * zv v ∧ T0 u ∧ T0 v := by
  unfold T0 odd4 at *
  obtain ⟨m, hm, h0, h1, h2, h3⟩ := rotB p q (by omega) (by omega)
  obtain ⟨u, hu, hu1, hu2⟩ := div_s2 (fun i => p i + rot q m i) (by omega)
    (by omega)
  obtain ⟨v, hv, hv1, hv2⟩ := div_s2 (fun i => p i - rot q m i) (by omega)
    (by omega)
  rw [zv_add, zv_rot] at hu
  rw [zv_sub, zv_rot] at hv
  exact ⟨m, hm, u, v, hu, hv, by omega, by omega⟩

/-! ### norms -/
def nA (q : Fin 4 → ℤ) : ℤ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2
def nB (q : Fin 4 → ℤ) : ℤ := q 0 * q 1 + q 1 * q 2 + q 2 * q 3 - q 3 * q 0

theorem normSq_zv (q : Fin 4 → ℤ) : ‖zv q‖ ^ 2 = nA q + nB q * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : zv q = ((q 0 + (q 1 - q 3) * (Real.sqrt 2 / 2) : ℝ) : ℂ) +
      ((q 2 + (q 1 + q 3) * (Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I := by
    simp only [zv]
    rw [show om ^ 3 = om ^ 2 * om by ring, om_sq, om_eq]
    push_cast
    linear_combination ((q 3 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) / 2)) * Complex.I_sq
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  simp only [nA, nB]
  push_cast
  linear_combination (((q 1 : ℝ) - q 3) ^ 2 / 4 + ((q 1 : ℝ) + q 3) ^ 2 / 4) * hs

variable {ι : Type*} [Fintype ι]

def Rep (k : ℕ) (φ : ι → ℂ) (q : ι → Fin 4 → ℤ) : Prop := ∀ i, φ i * s2 ^ k = zv (q i)

theorem irr (a b : ℤ) (c : ℕ) (h : (a : ℝ) + b * Real.sqrt 2 = c) : b = 0 ∧ a = c := by
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have : Real.sqrt 2 = ((((c : ℤ) - a : ℤ) : ℚ) / (b : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hb']; linarith
    exact irrational_sqrt_two ⟨_, this.symm⟩
  refine ⟨hb, ?_⟩
  rw [hb] at h
  simp at h
  exact_mod_cast h

theorem sums {k : ℕ} {φ : ι → ℂ} {q : ι → Fin 4 → ℤ} (h : Rep k φ q)
    (hn : ∑ i, ‖φ i‖ ^ 2 = 1) : ∑ i, nB (q i) = 0 ∧ ∑ i, nA (q i) = 2 ^ k := by
  have h1 : ∀ i, ‖φ i‖ ^ 2 * 2 ^ k = nA (q i) + nB (q i) * Real.sqrt 2 := by
    intro i
    rw [← normSq_zv, ← h i, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    congr 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have h2 : ((∑ i, nA (q i) : ℤ) : ℝ) + ((∑ i, nB (q i) : ℤ) : ℝ) * Real.sqrt 2 =
      ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [← h1]
    rw [← Finset.sum_mul, hn, one_mul]
  have := irr _ _ _ h2
  exact_mod_cast this

/-- a parity argument -/
theorem card_even (f : ι → ℤ) (P : ι → Prop) [DecidablePred P]
    (hf : ∀ i, f i % 2 = if P i then 1 else 0) (hs : (∑ i, f i) % 2 = 0) :
    (Finset.univ.filter P).card % 2 = 0 := by
  have h : ((∑ i, f i) : ℤ) % 2 = ((Finset.univ.filter P).card : ℤ) % 2 := by
    rw [Finset.sum_int_mod]
    simp only [hf]
    simp
  omega

theorem even_odd {k : ℕ} (hk : 1 ≤ k) {φ : ι → ℂ} {q : ι → Fin 4 → ℤ} (h : Rep k φ q)
    (hn : ∑ i, ‖φ i‖ ^ 2 = 1) : (Finset.univ.filter (fun i => odd4 (q i))).card % 2 = 0 := by
  apply card_even (fun i => nA (q i))
  · intro i
    have e : ∀ a : ℤ, a ^ 2 % 2 = a % 2 := by
      intro a; rcases Int.emod_two_eq_zero_or_one a with h | h <;> simp [pow_two, Int.mul_emod, h]
    have h0 := e (q i 0); have h1 := e (q i 1); have h2 := e (q i 2); have h3 := e (q i 3)
    simp only [nA, odd4]
    split_ifs <;> omega
  · rw [(sums h hn).2]
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; omega

theorem even_T {k : ℕ} {φ : ι → ℂ} {q : ι → Fin 4 → ℤ} (h : Rep k φ q)
    (hn : ∑ i, ‖φ i‖ ^ 2 = 1) (ho : ∀ i, ¬ odd4 (q i)) :
    (Finset.univ.filter (fun i => ¬ T0 (q i))).card % 2 = 0 := by
  apply card_even (fun i => nB (q i))
  · intro i
    have ho := ho i
    have e : nB (q i) = (q i 0 + q i 2) * (q i 1 + q i 3) - 2 * (q i 0 * q i 3) := by
      simp only [nB]; ring
    unfold odd4 at ho
    simp only [T0]
    have e2 : nB (q i) % 2 = ((q i 0 + q i 2) % 2 * ((q i 1 + q i 3) % 2)) % 2 := by
      rw [e, Int.sub_mul_emod_self_left, Int.mul_emod]
    rw [e2]
    rcases Int.emod_two_eq_zero_or_one (q i 0 + q i 2) with h1 | h1
    · have h2 : (q i 1 + q i 3) % 2 = 0 := by omega
      simp [h1, h2]
    · have h2 : (q i 1 + q i 3) % 2 = 1 := by omega
      simp [h1, h2]
  · rw [(sums h hn).1]; rfl

end
end Eo5

namespace Eo5
noncomputable section

section act
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem G2_mulVec (x y : ι) (hxy : x ≠ y) (φ : ι → ℂ) (i : ι) :
    Matrix.mulVec (G2 x y) φ i = if i = x then s2⁻¹ * (φ x + φ y) else
      if i = y then s2⁻¹ * (φ x - φ y) else φ i := by
  simp only [Matrix.mulVec, dotProduct, G2, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_add x y hxy]
    · simp [hxy.symm]; ring
    · rintro c _ ⟨h, h'⟩; simp [h, h']
    · simp
    · simp
  · rw [Finset.sum_eq_add x y hxy]
    · simp [hxy.symm]; ring
    · rintro c _ ⟨h, h'⟩; simp [h, h']
    · simp
    · simp
  · simp

theorem eq_one_of_mulVec (A : Matrix ι ι ℂ) (h : ∀ φ, Matrix.mulVec A φ = φ) : A = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro φ
  simp [Matrix.toLin'_apply, h φ]

theorem s2_inv_sq : s2⁻¹ * s2⁻¹ = 1 / 2 := r_sq

theorem G2_sq (x y : ι) (hxy : x ≠ y) : G2 x y * G2 x y = 1 := by
  apply eq_one_of_mulVec
  intro φ
  funext i
  have h := s2_inv_sq
  rw [← Matrix.mulVec_mulVec, G2_mulVec x y hxy]
  simp only [G2_mulVec x y hxy φ, hxy.symm, if_true, if_false]
  split_ifs with h1 h2
  · rw [h1]; linear_combination (2 * φ x) * h
  · rw [h2]; linear_combination (2 * φ y) * h
  · rfl

theorem G2_star (x y : ι) (hxy : x ≠ y) : star (G2 x y) = G2 x y := by
  ext i j
  simp only [Matrix.star_apply, G2, Matrix.of_apply]
  by_cases h1 : i = x <;> by_cases h2 : i = y <;> by_cases h3 : j = x <;> by_cases h4 : j = y <;>
    simp [h1, h2, h3, h4, hxy, hxy.symm, Complex.conj_ofReal, eq_comm] <;> simp_all [eq_comm]

theorem om_star : star om = om ^ 7 := by
  have h : star om * om = 1 := by
    have : ‖om‖ = 1 := by
      rw [om, show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have h2 := Complex.conj_mul' om
    rw [this] at h2
    simpa using h2
  have h8 : om ^ 7 * om = 1 := by rw [← pow_succ]; exact om_pow_eight
  exact mul_right_cancel₀ om_ne (h.trans h8.symm)

theorem Phg_star (y : ι) (m : ℕ) : star (Phg y m) = Phg y (7 * m) := by
  unfold Phg
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs
  · rw [star_pow, om_star, pow_mul]
  · simp

theorem Phg_unit (y : ι) (m : ℕ) : star (Phg y m) * Phg y m = 1 := by
  rw [Phg_star]
  unfold Phg
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext z
  split_ifs
  · rw [← pow_add, show 7 * m + m = 8 * m by ring, pow_mul, om_pow_eight, one_pow]
  · simp

theorem norm_pres {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) (φ : ι → ℂ) :
    ∑ i, ‖Matrix.mulVec V φ i‖ ^ 2 = ∑ i, ‖φ i‖ ^ 2 := by
  have h := act_norm_of_mem_unitaryGroup hV (WithLp.toLp 2 φ)
  have h2 := congrArg (· ^ 2) h
  simp only [EuclideanSpace.norm_sq_eq] at h2
  exact h2

end act

def Red (n s : ℕ) (φ φ' : Qubits n → ℂ) : Prop :=
  ∃ V : Matrix (Qubits n) (Qubits n) ℂ, V ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ CI n V s ∧
    CI n (star V) s ∧ Matrix.mulVec V φ = φ'

theorem Red.refl {n : ℕ} (φ : Qubits n → ℂ) : Red n 0 φ φ :=
  ⟨1, one_mem _, CI.one, by rw [star_one]; exact CI.one, by simp⟩

theorem Red.mono {n s t : ℕ} {φ φ' : Qubits n → ℂ} (h : Red n s φ φ') (hst : s ≤ t) :
    Red n t φ φ' := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  exact ⟨V, h1, h2.mono hst, h3.mono hst, h4⟩

theorem Red.trans {n s t : ℕ} {φ φ' φ'' : Qubits n → ℂ} (h : Red n s φ φ') (h' : Red n t φ' φ'') :
    Red n (s + t) φ φ'' := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  obtain ⟨W, g1, g2, g3, g4⟩ := h'
  refine ⟨W * V, mul_mem g1 h1, (g2.mul h2).mono (by omega), ?_, ?_⟩
  · rw [star_mul]; exact h3.mul g3
  · rw [← Matrix.mulVec_mulVec, h4, g4]

theorem Red.norm {n s : ℕ} {φ φ' : Qubits n → ℂ} (h : Red n s φ φ') (hn : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ i, ‖φ' i‖ ^ 2 = 1 := by
  obtain ⟨V, h1, _, _, h4⟩ := h
  rw [← h4, norm_pres h1, hn]

theorem red_pair {n c : ℕ} (hG : ∀ x y : Qubits n, x ≠ y → CI n (G2 x y) c)
    (hP : ∀ (x : Qubits n) (m : ℕ), m ≤ 28 → CI n (Phg x m) c) (x y : Qubits n) (hxy : x ≠ y)
    (m : ℕ) (hm : m < 4) (φ : Qubits n → ℂ) :
    Red n (2 * c) φ (fun i => if i = x then s2⁻¹ * (φ x + om ^ m * φ y) else
      if i = y then s2⁻¹ * (φ x - om ^ m * φ y) else φ i) := by
  refine ⟨G2 x y * Phg y m, ?_, ?_, ?_, ?_⟩
  · refine mul_mem ?_ ?_
    · rw [Matrix.mem_unitaryGroup_iff, G2_star x y hxy, G2_sq x y hxy]
    · rw [Matrix.mem_unitaryGroup_iff', Phg_unit]
  · exact ((hG x y hxy).mul (hP y m (by omega))).mono (by omega)
  · rw [star_mul, G2_star x y hxy, Phg_star]
    exact ((hP y (7 * m) (by omega)).mul (hG x y hxy)).mono (by omega)
  · funext i
    rw [← Matrix.mulVec_mulVec, G2_mulVec x y hxy]
    simp only [Phg, Matrix.mulVec_diagonal, hxy, if_true, if_false]
    by_cases h1 : i = x
    · simp [h1]
    · by_cases h2 : i = y
      · simp [h2]
      · simp [h1, h2]

theorem elim {n c k : ℕ} (hG : ∀ x y : Qubits n, x ≠ y → CI n (G2 x y) c)
    (hP : ∀ (x : Qubits n) (m : ℕ), m ≤ 28 → CI n (Phg x m) c)
    (Bad Inv : (Fin 4 → ℤ) → Prop) [DecidablePred Bad]
    (hev : ∀ (φ : Qubits n → ℂ) q, Rep k φ q → ∑ i, ‖φ i‖ ^ 2 = 1 → (∀ i, Inv (q i)) →
      (Finset.univ.filter (fun i => Bad (q i))).card % 2 = 0)
    (hpair : ∀ p q, Bad p → Inv p → Bad q → Inv q → ∃ m, m < 4 ∧ ∃ u v : Fin 4 → ℤ,
      zv p + om ^ m * zv q = s2 * zv u ∧ zv p - om ^ m * zv q = s2 * zv v ∧
        (¬ Bad u ∧ Inv u) ∧ (¬ Bad v ∧ Inv v)) (N : ℕ) :
    ∀ (φ : Qubits n → ℂ) q, (Finset.univ.filter (fun i => Bad (q i))).card ≤ N → Rep k φ q →
      ∑ i, ‖φ i‖ ^ 2 = 1 → (∀ i, Inv (q i)) →
      ∃ φ' q', Red n (2 * c * N) φ φ' ∧ Rep k φ' q' ∧ (∀ i, ¬ Bad (q' i)) ∧ ∀ i, Inv (q' i) := by
  induction N with
  | zero =>
    intro φ q hc hr hn hi
    refine ⟨φ, q, Red.refl φ, hr, ?_, hi⟩
    intro i hb
    have : i ∈ Finset.univ.filter (fun i => Bad (q i)) := by simp [hb]
    have h0 : Finset.univ.filter (fun i => Bad (q i)) = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [h0] at this
    simp at this
  | succ N ih =>
    intro φ q hc hr hn hi
    rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun i => Bad (q i))).card with h0 | h0
    · obtain ⟨φ', q', h1, h2⟩ := ih φ q (by omega) hr hn hi
      exact ⟨φ', q', h1.mono (Nat.mul_le_mul_left _ (by omega)), h2⟩
    · have he := hev φ q hr hn hi
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show
        1 < (Finset.univ.filter (fun i => Bad (q i))).card by omega)
      have hbx : Bad (q x) := by simpa using hx
      have hby : Bad (q y) := by simpa using hy
      obtain ⟨m, hm, u, v, e1, e2, hu, hv⟩ := hpair _ _ hbx (hi x) hby (hi y)
      have r := red_pair hG hP x y hxy m hm φ
      set φ1 : Qubits n → ℂ := fun i => if i = x then s2⁻¹ * (φ x + om ^ m * φ y) else
        if i = y then s2⁻¹ * (φ x - om ^ m * φ y) else φ i with hφ1
      set q1 : Qubits n → Fin 4 → ℤ := fun i => if i = x then u else if i = y then v else q i
        with hq1
      have hne : s2 ≠ 0 := sq2_ne
      have hr1 : Rep k φ1 q1 := by
        intro i
        simp only [hφ1, hq1]
        split_ifs
        · rw [show s2⁻¹ * (φ x + om ^ m * φ y) * s2 ^ k =
            s2⁻¹ * (φ x * s2 ^ k + om ^ m * (φ y * s2 ^ k)) by ring, hr x, hr y, e1,
            inv_mul_cancel_left₀ hne]
        · rw [show s2⁻¹ * (φ x - om ^ m * φ y) * s2 ^ k =
            s2⁻¹ * (φ x * s2 ^ k - om ^ m * (φ y * s2 ^ k)) by ring, hr x, hr y, e2,
            inv_mul_cancel_left₀ hne]
        · exact hr i
      have hcard : (Finset.univ.filter (fun i => Bad (q1 i))).card ≤ N := by
        have hsub : Finset.univ.filter (fun i => Bad (q1 i)) ⊆
            (Finset.univ.filter (fun i => Bad (q i))).erase x := by
          intro i hi'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq1] at hi'
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs at hi' with h1 h2
          · exact absurd hi' hu.1
          · exact absurd hi' hv.1
          · exact ⟨h1, hi'⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx] at this
        omega
      obtain ⟨φ', q', h1, h2⟩ := ih φ1 q1 hcard hr1 (r.norm hn) (by
        intro i; simp only [hq1]; split_ifs
        · exact hu.2
        · exact hv.2
        · exact hi i)
      exact ⟨φ', q', (r.trans h1).mono (by rw [Nat.mul_succ]; omega), h2⟩

theorem level {n c k : ℕ} (hG : ∀ x y : Qubits n, x ≠ y → CI n (G2 x y) c)
    (hP : ∀ (x : Qubits n) (m : ℕ), m ≤ 28 → CI n (Phg x m) c) (φ : Qubits n → ℂ) (q)
    (hr : Rep (k + 1) φ q) (hn : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∃ φ' q', Red n (4 * c * 2 ^ n) φ φ' ∧ Rep k φ' q' := by
  have hcard : ∀ P : Qubits n → Prop, ∀ [DecidablePred P], (Finset.univ.filter P).card ≤ 2 ^ n := by
    intro P _
    refine (Finset.card_le_univ _).trans ?_
    simp
  obtain ⟨φ1, q1, r1, hr1, ho1, _⟩ := elim (k := k + 1) hG hP odd4 (fun _ => True)
    (fun φ q hr hn _ => even_odd (by omega) hr hn)
    (fun p q hp _ hq _ => by
      obtain ⟨m, hm, u, v, h1, h2, h3, h4⟩ := pairA p q hp hq
      exact ⟨m, hm, u, v, h1, h2, ⟨h3, trivial⟩, ⟨h4, trivial⟩⟩) (2 ^ n) φ q (hcard _) hr hn
    (fun _ => trivial)
  have hn1 := r1.norm hn
  obtain ⟨φ2, q2, r2, hr2, ho2, _⟩ := elim (k := k + 1) hG hP (fun q => ¬ T0 q) (fun q => ¬ odd4 q)
    (fun φ q hr hn hi => even_T hr hn hi)
    (fun p q hp hp' hq hq' => by
      obtain ⟨m, hm, u, v, h1, h2, h3, h4⟩ := pairB p q hp hp' hq hq'
      have aux : ∀ u, T0 u → ¬ odd4 u := by intro u hu; unfold T0 odd4 at *; omega
      exact ⟨m, hm, u, v, h1, h2, ⟨not_not.2 h3, aux _ h3⟩, ⟨not_not.2 h4, aux _ h4⟩⟩)
    (2 ^ n) φ1 q1 (hcard _) hr1 hn1 ho1
  have hd : ∀ i, ∃ u, zv (q2 i) = s2 * zv u := by
    intro i
    have := not_not.1 (ho2 i)
    obtain ⟨u, hu, _⟩ := div_s2 (q2 i) this.1 this.2
    exact ⟨u, hu⟩
  choose q3 hq3 using hd
  refine ⟨φ2, q3, (r1.trans r2).mono (by ring_nf; rfl), ?_⟩
  intro i
  have h := hr2 i
  rw [hq3, pow_succ] at h
  have hne : s2 ≠ 0 := sq2_ne
  exact mul_left_cancel₀ hne (by rw [← h]; ring)

theorem reduce {n c : ℕ} (hG : ∀ x y : Qubits n, x ≠ y → CI n (G2 x y) c)
    (hP : ∀ (x : Qubits n) (m : ℕ), m ≤ 28 → CI n (Phg x m) c) (k : ℕ) :
    ∀ (φ : Qubits n → ℂ) (q), Rep k φ q → ∑ i, ‖φ i‖ ^ 2 = 1 →
    ∃ φ' q', Red n (4 * c * 2 ^ n * k) φ φ' ∧ Rep 0 φ' q' := by
  induction k with
  | zero => intro φ q hr hn; exact ⟨φ, q, Red.refl φ, hr⟩
  | succ k ih =>
    intro φ q hr hn
    obtain ⟨φ1, q1, r1, h1⟩ := level hG hP φ q hr hn
    obtain ⟨φ2, q2, r2, h2⟩ := ih φ1 q1 h1 (r1.norm hn)
    exact ⟨φ2, q2, (r1.trans r2).mono (by rw [Nat.mul_succ]; omega), h2⟩

theorem zero_level {n : ℕ} (φ : Qubits n → ℂ) (q) (hr : Rep 0 φ q)
    (hn : ∑ i, ‖φ i‖ ^ 2 = 1) : ∃ x, ∀ i, i ≠ x → φ i = 0 := by
  have hs := (sums hr hn).2
  have hnn : ∀ i, 0 ≤ nA (q i) := fun i => by unfold nA; positivity
  obtain ⟨x, hx⟩ : ∃ x, nA (q x) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hs
  refine ⟨x, fun i hi => ?_⟩
  have h1 : nA (q x) + nA (q i) ≤ 1 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {x, i})
      (fun j _ _ => hnn j)
    rw [Finset.sum_pair hi.symm, hs] at this
    simpa using this
  have h2 : nA (q i) = 0 := by
    have := hnn x; have := hnn i; omega
  have a0 := sq_nonneg (q i 0); have a1 := sq_nonneg (q i 1)
  have a2 := sq_nonneg (q i 2); have a3 := sq_nonneg (q i 3)
  unfold nA at h2
  have b0 : q i 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (show q i 0 ^ 2 = 0 by omega)
  have b1 : q i 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (show q i 1 ^ 2 = 0 by omega)
  have b2 : q i 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (show q i 2 ^ 2 = 0 by omega)
  have b3 : q i 3 = 0 := (pow_eq_zero_iff two_ne_zero).1 (show q i 3 ^ 2 = 0 by omega)
  have := hr i
  simp [zv, b0, b1, b2, b3] at this
  exact this

/-- reflection as a function of the coordinate vector -/
def Rf {ι : Type*} [DecidableEq ι] (φ : ι → ℂ) : Matrix ι ι ℂ :=
  1 - (2 : ℂ) • Matrix.vecMulVec φ (star φ)

theorem Rf_eq {ι : Type*} [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    householderReflection v = Rf (WithLp.ofLp v) := by
  ext i j
  simp [householderReflection, Rf, Matrix.vecMulVec_apply, Matrix.one_apply, mul_assoc]

theorem Rf_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℂ}
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (φ : ι → ℂ) :
    star V * Rf (Matrix.mulVec V φ) * V = Rf φ := by
  have h1 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hV
  unfold Rf
  rw [mul_sub, sub_mul, mul_one, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.star_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, h1, Matrix.vecMul_one]

theorem Rf_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℂ) (x : ι)
    (hx : ∀ i, i ≠ x → φ i = 0) (hn : ∑ i, ‖φ i‖ ^ 2 = 1) : Rf φ = Phg x 4 := by
  rw [Finset.sum_eq_single x (fun i _ hi => by simp [hx i hi]) (by simp)] at hn
  have h1 : φ x * star (φ x) = 1 := by
    have := Complex.mul_conj' (φ x)
    rw [show ((‖φ x‖ : ℝ) : ℂ) ^ 2 = 1 by exact_mod_cast hn] at this
    exact this
  ext i j
  simp only [Rf, Phg, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul, om_pow_four]
  by_cases h : i = j
  · subst h
    by_cases hi : i = x
    · subst hi; simp only [if_true, h1]; norm_num
    · simp [hi, hx i hi]
  · by_cases hi : i = x
    · have hj : j ≠ x := fun hj => h (hi.trans hj.symm)
      simp [h, hx j hj]
    · simp [h, hx i hi]

theorem ci_reflection {n c : ℕ} (hG : ∀ x y : Qubits n, x ≠ y → CI n (G2 x y) c)
    (hP : ∀ (x : Qubits n) (m : ℕ), m ≤ 28 → CI n (Phg x m) c) (k : ℕ)
    (φ : Qubits n → ℂ) (q) (hr : Rep k φ q) (hn : ∑ i, ‖φ i‖ ^ 2 = 1) :
    CI n (Rf φ) (8 * c * 2 ^ n * k + c) := by
  obtain ⟨φ1, q1, r, h1⟩ := reduce hG hP k φ q hr hn
  have hn1 := r.norm hn
  obtain ⟨x, hx⟩ := zero_level φ1 q1 h1 hn1
  obtain ⟨V, hV, c1, c2, rfl⟩ := r
  rw [← Rf_conj hV, Rf_ket _ x hx hn1]
  exact ((c2.mul (hP x 4 (by norm_num))).mul c1).mono (by ring_nf; omega)

/-- the uniform reflection bound -/
theorem refl_main (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (φ : Qubits n → ℂ) (q) (hr : Rep k φ q)
    (h1 : ∑ i, ‖φ i‖ ^ 2 = 1) : CI n (Rf φ) (90000 * 2 ^ n * n * (k + 1)) := by
  refine (ci_reflection (c := 10060 * n) (fun x y h => ci_G2 n hn x y h)
    (fun x m hm => (ci_Ph n hn x m hm).mono (by omega)) k φ q hr h1).mono ?_
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  calc 8 * (10060 * n) * 2 ^ n * k + 10060 * n
      ≤ 90000 * 2 ^ n * n * k + 90000 * 2 ^ n * n := by
        apply Nat.add_le_add
        · have : 8 * (10060 * n) * 2 ^ n * k = 80480 * (2 ^ n * n * k) := by ring
          rw [this, show 90000 * 2 ^ n * n * k = 90000 * (2 ^ n * n * k) by ring]
          exact Nat.mul_le_mul_right _ (by norm_num)
        · exact Nat.mul_le_mul_right _ (by omega)
    _ = 90000 * 2 ^ n * n * (k + 1) := by ring

theorem rep_of_den {ι : Type*} {k : ℕ} {φ : ι → ℂ}
    (h : ∀ i, HasDenominator (Real.sqrt 2) k (φ i)) : ∃ q, Rep k φ q := by
  have : ∀ i, ∃ q : Fin 4 → ℤ, φ i * s2 ^ k = zv q := by
    intro i
    obtain ⟨a, b, c, d, h⟩ := h i
    refine ⟨![a, b + d, c, d - b], ?_⟩
    have hne : s2 ^ k ≠ 0 := pow_ne_zero _ sq2_ne
    rw [h, div_mul_cancel₀ _ hne, ← om_sq, sqrt2_om]
    have h4 := om_pow_four
    simp [zv]
    linear_combination (-(d : ℂ) * om) * h4
  choose q hq using this
  exact ⟨q, hq⟩

end
end Eo5


theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → ∀ kappa : ℕ,
      ∀ phi : EuclideanSpace ℂ (Qubits n), IsState phi →
        (∀ i, HasDenominator (Real.sqrt 2) kappa (phi i)) →
      ∃ w : ℕ, w ≤ 1 ∧ ∃ c : Circuit htcxGateSet (n + w),
        ImplementsWithCleanAncillas c.unitary (householderReflection phi) ∧
        (c.size : ℝ) ≤ A * (2 : ℝ) ^ n * (n : ℝ) * ((kappa : ℝ) + 1) := by
  refine ⟨90000, by norm_num, fun n hn k phi hs hd => ⟨1, le_rfl, ?_⟩⟩
  obtain ⟨q, hq⟩ := Eo5.rep_of_den (φ := WithLp.ofLp phi) hd
  have h1 : ∑ i, ‖(WithLp.ofLp phi) i‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq phi
    rw [show ‖phi‖ = 1 from hs] at h
    simpa using h.symm
  obtain ⟨M, ⟨c, rfl, hc⟩, hM⟩ := Eo5.refl_main n hn k _ q hq h1
  refine ⟨c, ?_, by exact_mod_cast hc⟩
  rw [Eo5.Rf_eq]
  exact hM
