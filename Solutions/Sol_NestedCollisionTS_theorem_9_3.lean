import Mathlib
import Definitions.Def_NestedCollisionTS_Basic
import Definitions.Def_NestedCollisionTS_Models
import Definitions.Def_NestedCollisionTS_Compressed
import Definitions.Def_NestedCollisionTS_Advice
import Definitions.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace Gb9T93

/-- the working register: one query `(x, u, w)` -/
abbrev QQ := Tup 1 1 × Fin (2 ^ 1) × Unit

/-- the unique `1`-tuple of `[1]` -/
def t0 : Tup 1 1 := fun _ => 0

/-- the query port (every basis state is a well-formed query) -/
abbrev port : Port QQ (Tup 1 1) (Fin (2 ^ 1)) where
  W := Unit
  Z := Empty
  e := (Equiv.sumEmpty QQ Empty).symm

/-- the algorithm: a single `HaO` query writing `u = 1` into entry `t0` of `R` -/
abbrev alg (n : ℕ) : USpaceAlg 1 1 n 1 where
  Q := QQ
  q0 := (t0, 1, ())
  prog := [QStep.qG port]

/-- the target: the sum of `t0` -/
def yH (n : ℕ) : (Fin 1 → Fin (2 ^ n)) → Fin (2 ^ n) := fun H => tupleSum H t0

lemma conj_permMat_proj {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) (s : ι) :
    conj (permMat σ) (proj (ket s)) = proj (ket (σ s)) := by
  ext i j
  simp only [conj, permMat, proj, ket, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply]
  have h1 : ∀ b : ι, (∑ a : ι, (if i = σ a then (1 : ℂ) else 0) *
      ((if a = s then 1 else 0) * star (if b = s then (1 : ℂ) else 0))) =
      (if i = σ s then 1 else 0) * star (if b = s then (1 : ℂ) else 0) := by
    intro b
    rw [Finset.sum_eq_single s]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp only [h1]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ s) h

lemma bxor01 : bxor (0 : Fin (2 ^ 1)) (1 : Fin (2 ^ 1)) = 1 := by decide

/-- the state after the query -/
def s1 : QQ × OutReg 1 1 1 := ((t0, 1, ()), Function.update (fun _ => 0) t0 1)

lemma hw : writeEquiv port ((t0, 1, ()), fun _ => 0) = s1 := by
  have e : port.e (t0, 1, ()) = Sum.inl (t0, 1, ()) := rfl
  simp only [writeEquiv, Equiv.coe_fn_mk, e, s1]
  rw [bxor01]

lemma capacity_eq (n : ℕ) : capacity (yH n) (alg n).q0 (alg n).prog = 1 := by
  have hrun : ∀ H : Fin 1 → Fin (2 ^ n),
      runWrite H (alg n).prog (initQR (alg n).q0) = proj (ket s1) := by
    intro H
    have : runWrite H (alg n).prog (initQR (alg n).q0) =
        conj (permMat (writeEquiv port)) (proj (ket ((t0, 1, ()), fun _ => 0))) := rfl
    rw [this, conj_permMat_proj, hw]
  have hcap : ∀ H : Fin 1 → Fin (2 ^ n), capCount (yH n) H s1.2 = 1 := by
    intro H
    unfold capCount
    rw [Finset.card_eq_one]
    refine ⟨t0, ?_⟩
    ext i
    have hi : i = t0 := Subsingleton.elim _ _
    subst hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; trivial
    · intro _
      refine ⟨⟨Subsingleton.strictMono _, rfl⟩, ?_⟩
      decide
  unfold capacity
  have hsum : ∀ H : Fin 1 → Fin (2 ^ n),
      (∑ z : (alg n).Q × OutReg 1 1 1,
        ((runWrite H (alg n).prog (initQR (alg n).q0)) z z).re *
          (capCount (yH n) H z.2 : ℝ)) = 1 := by
    intro H
    rw [hrun H]
    rw [Finset.sum_eq_single s1]
    · simp only [proj, ket, Matrix.of_apply, if_true, star_one, mul_one, Complex.one_re, one_mul]
      rw [hcap H]; simp
    · intro z _ hz
      simp [proj, ket, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hsum]
  simp [avg]

end Gb9T93

open Gb9T93 in
theorem solution : ¬ (∀ (l : ℕ) (hl : 1 ≤ l) (cM clo chi : ℝ) (hcM : 0 < cM) (hclo : 0 < clo)
    (hchi : 0 < chi),
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ n n0 M : ℕ, Nstar ≤ 2 ^ n → (M : ℝ) ≤ ((2 : ℝ) ^ n) ^ cM →
      ∀ S T : ℕ, clo * Real.log ((2 : ℝ) ^ n) ≤ S →
        (S : ℝ) ≤ chi * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (((l : ℝ) + 1) * (2 * l + 1))) →
      ∀ (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (A : USpaceAlg M l n n0),
        Fintype.card A.Q ≤ 2 ^ S → numH A.prog ≤ T → numG A.prog ≤ T →
        capacity yH A.q0 A.prog ≤
          C * n0 * (S : ℝ) ^ (2 * l + 2) * (T : ℝ) ^ 2 *
            ((2 : ℝ) ^ n) ^ (-(2 : ℝ) / ((l : ℝ) + 1))) := by
  intro h
  obtain ⟨C, hC, Nstar, hN⟩ := h 1 le_rfl 1 1 1 one_pos one_pos one_pos
  -- choose `n` large
  have e6 := (tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have e4 := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (inv_pos.mpr hC))
  obtain ⟨n, h6, h4, hn1, hn2⟩ :=
    (e6.and (e4.and ((Filter.eventually_ge_atTop Nstar).and (Filter.eventually_ge_atTop 1)))).exists
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have h6' : (n : ℝ) ^ 6 ≤ 2 ^ n := by
    rw [div_lt_one h2pos] at h6; exact h6.le
  have h4' : C * (n : ℝ) ^ 4 < 2 ^ n := by
    rw [div_lt_iff₀ h2pos] at h4
    calc C * (n : ℝ) ^ 4 < C * (C⁻¹ * 2 ^ n) := by gcongr
      _ = 2 ^ n := by field_simp
  have hNs : Nstar ≤ 2 ^ n := le_trans hn1 (Nat.lt_two_pow_self).le
  have hM : ((1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Nat.cast_one]; exact one_le_pow₀ (by norm_num)
  have hlog : (1 : ℝ) * Real.log ((2 : ℝ) ^ n) ≤ (n : ℝ) := by
    rw [Real.log_pow, one_mul]
    have := Real.log_two_lt_d9
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hS : (n : ℝ) ≤ 1 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1))) := by
    have e : (1 : ℝ) / ((((1 : ℕ) : ℝ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1)) = ((6 : ℕ) : ℝ)⁻¹ := by
      norm_num
    rw [e, one_mul]
    calc (n : ℝ) = ((n : ℝ) ^ 6) ^ ((6 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (Nat.cast_nonneg n) (by norm_num)).symm
      _ ≤ ((2 : ℝ) ^ n) ^ ((6 : ℕ) : ℝ)⁻¹ := by
          apply Real.rpow_le_rpow (by positivity) h6' (by positivity)
  have hcard : Fintype.card (alg n).Q ≤ 2 ^ n := by
    show Fintype.card QQ ≤ 2 ^ n
    have : Fintype.card QQ = 2 := by simp [QQ]
    rw [this]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
  have hH : numH (alg n).prog ≤ 1 := by
    have : numH (alg n).prog = 0 := rfl
    omega
  have hG : numG (alg n).prog ≤ 1 := by
    have : numG (alg n).prog = 1 := rfl
    omega
  have key := hN n 1 1 hNs hM n 1 hlog hS (yH n) (alg n) hcard hH hG
  rw [capacity_eq] at key
  have hpow : ((2 : ℝ) ^ n) ^ (-(2 : ℝ) / (((1 : ℕ) : ℝ) + 1)) = ((2 : ℝ) ^ n)⁻¹ := by
    have : (-(2 : ℝ) / (((1 : ℕ) : ℝ) + 1)) = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
  rw [hpow] at key
  have hre : C * ((1 : ℕ) : ℝ) * (n : ℝ) ^ (2 * 1 + 2) * ((1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ n)⁻¹ =
      C * (n : ℝ) ^ 4 / 2 ^ n := by
    push_cast; ring
  rw [hre, le_div_iff₀ h2pos, one_mul] at key
  linarith
