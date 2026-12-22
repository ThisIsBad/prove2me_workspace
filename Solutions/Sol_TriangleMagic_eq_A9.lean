import Mathlib
import Definitions.Def_TriangleMagic_Basic
import Definitions.Def_TriangleMagic_TriangleCriterion
import Definitions.Def_TriangleMagic_Protocol

section
/- Proof of TriangleMagic.lemma_2, reproduced from the accepted public Prove2Me submission
e860813e-cc8c-47e4-818d-719c2bdcdc86 by user wurtle (Apache 2.0). -/

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace W77L2

/-! ## Single-qubit Paulis and tensor products -/

lemma sum_prod_univ {Q : Type} [Fintype Q] [DecidableEq Q] (g : Q → Bool → ℂ) :
    ∑ x : Q → Bool, ∏ q, g q (x q) = ∏ q, ∑ b, g q b := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma pauli1_ff (a : Fin 4) : pauli1 a false false = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauli1_ft (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a false true = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma pauli1_tf (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a true false = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma tensorOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a c
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_univ (fun q b => M q (a q) b * N q b (c q))

lemma tensorOp_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a c
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h q => by rw [h]⟩

lemma trace_tensorOp {Q : Type} [Fintype Q] [DecidableEq Q] (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  exact sum_prod_univ (fun q b => M q b b)

lemma pauliOp_zero {Q : Type} [Fintype Q] [DecidableEq Q] : pauliOp (0 : PauliWord Q) = 1 := by
  simp only [pauliOp, Pi.zero_apply, pauli1_zero]
  exact tensorOp_one

lemma pauliOp_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    pauliOp P * pauliOp P = 1 := by
  rw [pauliOp, tensorOp_mul]
  simp only [pauli1_mul_self]
  exact tensorOp_one

lemma trace_pauliOp_ne {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) (hP : P ≠ 0) :
    (pauliOp P).trace = 0 := by
  rw [pauliOp, trace_tensorOp]
  obtain ⟨q, hq⟩ : ∃ q, P q ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [pauli1_trace, if_neg hq]

/-! ## Stabilizer groups -/

/-- The defining properties of the stabilizer group of a pure stabilizer state (without the
cardinality condition). -/
def SG {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) : Prop :=
  S ⊆ pauliGroup Q ∧ (1 : Op Q) ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧
    (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ (-1 : Op Q) ∉ S

lemma pauliGroup_finite (Q : Type) [Fintype Q] [DecidableEq Q] : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun jP : Fin 4 × PauliWord Q =>
      (Complex.I ^ (jP.1 : ℕ)) • pauliOp jP.2) := by
    ext M
    simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
  rw [this]
  exact Set.finite_range _

lemma SG.finite {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) :
    S.Finite :=
  (pauliGroup_finite Q).subset hS.1

lemma I_pow_sq (j : ℕ) : (Complex.I ^ j) ^ 2 = 1 ∨ (Complex.I ^ j) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd j with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma SG.sq {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) : g * g = 1 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  have hgg : ((Complex.I ^ (j : ℕ)) • pauliOp P) * ((Complex.I ^ (j : ℕ)) • pauliOp P) =
      ((Complex.I ^ (j : ℕ)) ^ 2) • (1 : Op Q) := by
    rw [smul_mul_smul_comm, pauliOp_mul_self, ← pow_two]
  rw [hgg]
  rcases I_pow_sq (j : ℕ) with h | h
  · rw [h, one_smul]
  · exfalso
    apply hS.2.2.2.2
    have := hS.2.2.1 _ hg _ hg
    rw [hgg, h, neg_one_smul] at this
    exact this

lemma SG.trace {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) (hg1 : g ≠ 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  by_cases hP : P = 0
  · exfalso
    subst hP
    rw [pauliOp_zero] at hg hg1
    have hsq := hS.sq hg
    rw [smul_mul_smul_comm, one_mul] at hsq
    have hsq' : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hsq' with h2 | h2
    · exact hg1 (by rw [h2, one_smul])
    · apply hS.2.2.2.2
      rw [h2, neg_one_smul] at hg
      exact hg
  · rw [Matrix.trace_smul, trace_pauliOp_ne P hP, smul_zero]


/-! ## The averaging projector of a stabilizer group -/

/-- `Π_S = |S|⁻¹ Σ_{g ∈ S} g`. -/
noncomputable def avgP {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) (hf : S.Finite) :
    Op Q :=
  ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g

section avg

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)}

lemma card_ne_zero_of_SG (hS : SG S) (hf : S.Finite) : (hf.toFinset.card : ℂ) ≠ 0 := by
  have : 0 < hf.toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using hS.2.1⟩
  exact_mod_cast this.ne'

lemma avgP_mul_left (hS : SG S) (hf : S.Finite) {h : Op Q} (hh : h ∈ S) :
    h * avgP S hf = avgP S hf := by
  unfold avgP
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun g => h * g) (fun g => h * g)
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rfl

lemma avgP_idem (hS : SG S) (hf : S.Finite) : avgP S hf * avgP S hf = avgP S hf := by
  have e : avgP S hf * avgP S hf =
      ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g * avgP S hf := by
    calc avgP S hf * avgP S hf =
        (((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g) * avgP S hf := rfl
      _ = _ := by rw [Matrix.smul_mul, Finset.sum_mul]
  rw [e]
  have : ∀ g ∈ hf.toFinset, g * avgP S hf = avgP S hf := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact avgP_mul_left hS hf hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_fix (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) (hv : ∀ g ∈ S, g *ᵥ v = v) :
    avgP S hf *ᵥ v = v := by
  unfold avgP
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have : ∀ g ∈ hf.toFinset, g *ᵥ v = v := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hv g hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_inv (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) {h : Op Q} (hh : h ∈ S) :
    h *ᵥ (avgP S hf *ᵥ v) = avgP S hf *ᵥ v := by
  rw [Matrix.mulVec_mulVec, avgP_mul_left hS hf hh]

lemma avgP_trace (hS : SG S) (hf : S.Finite) :
    (avgP S hf).trace = (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  unfold avgP
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
  · rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    push_cast
    ring
  · intro g hg hg1
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.trace hg hg1
  · intro h
    exact absurd (by simpa using hS.2.1) h

lemma avgP_finrank (hS : SG S) (hf : S.Finite) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP S hf))) : ℂ) =
      (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  have hidem : IsIdempotentElem (Matrix.toLin' (avgP S hf)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, avgP_idem hS hf]
  rw [← avgP_trace hS hf, ← Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace]

end avg


lemma stab_range {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    (hf : S.Finite) (hcard : S.ncard = 2 ^ Fintype.card Q) (ψ : (Q → Bool) → ℂ) (hψ0 : ψ ≠ 0)
    (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ) (v : (Q → Bool) → ℂ) : ∃ c : ℂ, avgP S hf *ᵥ v = c • ψ := by
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S hf))) = 1 := by
    have h := avgP_finrank hS hf
    rw [← Set.ncard_eq_toFinset_card S hf, hcard] at h
    push_cast at h
    rw [div_self (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hψmem : ψ ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨ψ, by rw [toLin'_apply, avgP_fix hS hf ψ hfix]⟩
  have hvmem : avgP S hf *ᵥ v ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨v, by rw [toLin'_apply]⟩
  have hne : (⟨ψ, hψmem⟩ : LinearMap.range (toLin' (avgP S hf))) ≠ 0 := by
    intro h
    apply hψ0
    exact congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hrank ⟨_, hvmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm


/-! ## Overlaps of stabilizer states -/

lemma pauli1_conjTranspose (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply]

lemma pauliOp_conjTranspose {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, tensorOp, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro q _
  have := congrFun (congrFun (pauli1_conjTranspose (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma pauli1_trace_mul (a b : Fin 4) : (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma trace_pauliOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (P R : PauliWord Q) :
    (pauliOp P * pauliOp R).trace = if P = R then (2 : ℂ) ^ Fintype.card Q else 0 := by
  rw [pauliOp, pauliOp, tensorOp_mul, trace_tensorOp]
  simp only [pauli1_trace_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨q, hq⟩ : ∃ q, P q ≠ R q := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

section ovlsec

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma SG.herm {S : Set (Op Q)} (hS : SG S) {g : Op Q} (hg : g ∈ S) : gᴴ = g := by
  have hsq := hS.sq hg
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  rw [Matrix.conjTranspose_smul, pauliOp_conjTranspose]
  congr 1
  rcases mul_self_eq_one_iff.mp hc with h | h
  · rw [h, star_one]
  · rw [h, star_neg, star_one]

lemma avgP_herm {S : Set (Op Q)} (hS : SG S) (hf : S.Finite) : (avgP S hf)ᴴ = avgP S hf := by
  unfold avgP
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.herm hg

lemma dot_herm (A : Op Q) (hA : Aᴴ = A) (x y : (Q → Bool) → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]

/-- The projector of a stabilizer state is the average of its stabilizer group. -/
lemma proj_eq_avgP (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : proj ψ = avgP S hf := by
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  have hAv : ∀ v, avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    intro v
    obtain ⟨c, hc⟩ := stab_range hS hf hcard ψ hψ0 hfix v
    have h1 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = c := by
      rw [hc, dotProduct_smul, hψψ, smul_eq_mul, mul_one]
    have h2 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = star ψ ⬝ᵥ v := by
      rw [dot_herm _ (avgP_herm hS hf), avgP_fix hS hf ψ hfix]
    rw [hc, ← h1, h2]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hAv, proj, vecMulVec_mulVec, op_smul_eq_smul]

lemma ovl_proj (ψ φ : (Q → Bool) → ℂ) :
    ovl (proj ψ) (proj φ) = Complex.normSq (star ψ ⬝ᵥ φ) := by
  simp only [ovl, proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, dotProduct]
  have key : ∑ i, ∑ j, ψ i * star (ψ j) * (φ j * star (φ i)) =
      ((Complex.normSq (∑ x, star (ψ x) * φ x) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  rw [key, Complex.ofReal_re]


lemma pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have := pauliOp_mul_self P
  rw [h, zero_mul] at this
  have h2 := congrFun (congrFun this (fun _ => false)) (fun _ => false)
  simp at h2

lemma I_pow_pm (S : Set (Op Q)) (hS : SG S) (j : Fin 4) (P : PauliWord Q)
    (h : (Complex.I ^ (j : ℕ)) • pauliOp P ∈ S) :
    Complex.I ^ (j : ℕ) = 1 ∨ Complex.I ^ (j : ℕ) = -1 := by
  have hsq := hS.sq h
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  exact mul_self_eq_one_iff.mp hc

lemma trace_one_Q : (1 : Op Q).trace = (2 : ℂ) ^ Fintype.card Q := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

lemma trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) {g h : Op Q} (hg : g ∈ S)
    (hh : h ∈ T) :
    (g * h).trace.re = (if h = g then (2 : ℝ) ^ Fintype.card Q else 0) +
      (if h = -g then -(2 : ℝ) ^ Fintype.card Q else 0) := by
  obtain ⟨a, P, rfl⟩ := hS.1 hg
  obtain ⟨b, R, rfl⟩ := hT.1 hh
  have hP0 := pauliOp_ne_zero P
  have ha := I_pow_pm S hS a P hg
  have hb := I_pow_pm T hT b R hh
  by_cases hPR : P = R
  · subst hPR
    have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp P) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (1 : Op Q) := by
      rw [smul_mul_smul_comm, pauliOp_mul_self]
    rw [e, Matrix.trace_smul, trace_one_Q, smul_eq_mul]
    have hne : (-1 : ℂ) • pauliOp P ≠ (1 : ℂ) • pauliOp P := by
      intro h
      apply hP0
      have : (2 : ℂ) • pauliOp P = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← one_smul ℂ (pauliOp P)]
        rw [← h, neg_one_smul, neg_add_cancel]
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have hnn : ∀ c : ℂ, c ≠ 0 → c • pauliOp P ≠ -(c • pauliOp P) := by
      intro c hc h
      have : (2 : ℂ) • (c • pauliOp P) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      rcases smul_eq_zero.mp this with h2 | h2
      · exact two_ne_zero h2
      · rcases smul_eq_zero.mp h2 with h3 | h3
        · exact hc h3
        · exact hP0 h3
    have h2re : ((2 : ℂ) ^ Fintype.card Q).re = (2 : ℝ) ^ Fintype.card Q := by
      rw [show (2 : ℂ) ^ Fintype.card Q = (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [if_pos rfl, if_neg (hnn 1 one_ne_zero)]
      simp [h2re]
    · rw [if_neg hne, if_pos (by rw [neg_one_smul, one_smul])]
      simp [h2re]
    · rw [if_neg (Ne.symm hne), if_pos (by rw [neg_one_smul, one_smul, neg_neg])]
      simp [h2re]
    · rw [if_pos rfl, if_neg (hnn (-1) (by norm_num))]
      simp [h2re]
  · have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp R) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (pauliOp P * pauliOp R) := by
      rw [smul_mul_smul_comm]
    rw [e, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero, Complex.zero_re]
    have t1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero]
    have t2 : (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace =
        Complex.I ^ (a : ℕ) * (2 : ℂ) ^ Fintype.card Q := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, smul_eq_mul]
    have hIa : Complex.I ^ (a : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne1 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ (Complex.I ^ (a : ℕ)) • pauliOp P := by
      intro h
      have h1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace =
          (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace := by rw [h]
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 h1.symm
    have hne2 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ -((Complex.I ^ (a : ℕ)) • pauliOp P) := by
      intro h
      have h1 := congrArg (fun M => (pauliOp P * M).trace) h
      simp only [Matrix.mul_neg, Matrix.trace_neg] at h1
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 (neg_eq_zero.mp h1.symm)
    rw [if_neg hne1, if_neg hne2]
    simp

open scoped Classical in
/-- `Σ_{g ∈ S, h ∈ T} Re Tr(gh) = 2^N (|S ∩ T| − |S ∩ (−T)|)`. -/
lemma sum_trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) (hfS : S.Finite)
    (hfT : T.Finite) :
    ∑ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (2 : ℝ) ^ Fintype.card Q * (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) := by
  classical
  have inner : ∀ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (if g ∈ T then (2 : ℝ) ^ Fintype.card Q else 0) +
        (if -g ∈ T then -(2 : ℝ) ^ Fintype.card Q else 0) := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [Finset.sum_congr rfl (fun h hh => trace_pair hS hT hg ((Set.Finite.mem_toFinset hfT).mp hh)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset]
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

open scoped Classical in
lemma ovl_formula (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S) (hT : SG T)
    (hfS : S.Finite) (hfT : T.Finite)
    (hcS : S.ncard = 2 ^ Fintype.card Q) (hcT : T.ncard = 2 ^ Fintype.card Q)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hnS : ∑ a, ‖ψ a‖ ^ 2 = 1) (hnT : ∑ a, ‖φ a‖ ^ 2 = 1) :
    ovl (proj ψ) (proj φ) = (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) / (2 : ℝ) ^ Fintype.card Q := by
  rw [proj_eq_avgP ψ S hS hfS hcS hfixS hnS, proj_eq_avgP φ T hT hfT hcT hfixT hnT]
  have hcS' : (hfS.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card S hfS, hcS]
    push_cast
    ring
  have hcT' : (hfT.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card T hfT, hcT]
    push_cast
    ring
  simp only [ovl, avgP]
  rw [hcS', hcT', Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul_sum, smul_smul,
    Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  have e : ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ((2 : ℂ) ^ Fintype.card Q)⁻¹ =
      ((((2 : ℝ) ^ Fintype.card Q)⁻¹ * ((2 : ℝ) ^ Fintype.card Q)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum]
  rw [sum_trace_pair hS hT hfS hfT]
  have h2 : (2 : ℝ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp


lemma neg_not_mem (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hne : ovl (proj ψ) (proj φ) ≠ 0) : ∀ g ∈ S, -g ∉ T := by
  intro g hg hgT
  apply hne
  have h1 : g *ᵥ φ = -φ := by
    have := hfixT _ hgT
    rw [Matrix.neg_mulVec] at this
    calc g *ᵥ φ = -(-(g *ᵥ φ)) := (neg_neg _).symm
      _ = -φ := by rw [this]
  have h2 : star ψ ⬝ᵥ φ = -(star ψ ⬝ᵥ φ) := by
    have := dot_herm g (hS.herm hg) ψ φ
    rw [h1, hfixS g hg, dotProduct_neg] at this
    exact this.symm
  have h3 : star ψ ⬝ᵥ φ = 0 := by
    have : (2 : ℂ) * (star ψ ⬝ᵥ φ) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [ovl_proj, h3, map_zero]

lemma inter_SG {S T : Set (Op Q)} (hS : SG S) (hT : SG T) : SG (S ∩ T) :=
  ⟨fun g hg => hS.1 hg.1, ⟨hS.2.1, hT.2.1⟩,
    fun g hg h hh => ⟨hS.2.2.1 g hg.1 h hh.1, hT.2.2.1 g hg.2 h hh.2⟩,
    fun g hg h hh => hS.2.2.2.1 g hg.1 h hh.1, fun h => hS.2.2.2.2 h.1⟩

lemma card_pow_two {G : Set (Op Q)} (hG : SG G) (hf : G.Finite) :
    ∃ j : ℕ, hf.toFinset.card = 2 ^ j := by
  have h := avgP_finrank hG hf
  have hc := card_ne_zero_of_SG hG hf
  have h2 : (Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) : ℂ) *
      (hf.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [h]
    field_simp
  have h3 : Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) * hf.toFinset.card =
      2 ^ Fintype.card Q := by
    exact_mod_cast h2
  have hdvd : hf.toFinset.card ∣ 2 ^ Fintype.card Q := ⟨_, by rw [← h3, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hj⟩

open scoped Classical in
lemma index_two {S₁ S₂ T : Set (Op Q)} (h1 : SG S₁) (h2 : SG S₂) (hT : SG T) (hf1 : S₁.Finite)
    (hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card) :
    (hf1.toFinset.filter (fun g => g ∈ T)).card ≤
      2 * (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
  set S1f := hf1.toFinset with hS1f
  have hA : (S1f.filter (fun g => g ∈ T)).card =
      (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card + (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S1f.filter (fun g => g ∈ T))
      (fun g => g ∈ S₂)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2 <;> (ext g; simp only [Finset.mem_filter]; tauto)
  by_cases hex : ∃ a₀ ∈ S1f, a₀ ∈ T ∧ a₀ ∉ S₂
  · obtain ⟨a₀, ha₀S, ha₀T, ha₀n⟩ := hex
    have ha₀S' : a₀ ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha₀S
    have hkey : ∀ a ∈ S1f, a ∉ S₂ → a₀ * a ∈ S₂ := by
      intro a ha han
      set Bf := S1f.filter (fun g => g ∈ S₂) with hBf
      set Cf := S1f.filter (fun g => g ∉ S₂) with hCf
      have hcard : Bf.card = Cf.card := by
        have h3 : Bf.card + Cf.card = S1f.card :=
          Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ S₂)
        omega
      have hmaps : ∀ b (hb : b ∈ Bf), a₀ * b ∈ Cf := by
        intro b hb
        rw [hBf, Finset.mem_filter] at hb
        rw [hCf, Finset.mem_filter]
        have hbS : b ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp hb.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' b hbS), ?_⟩
        intro hm
        apply ha₀n
        have : a₀ * b * b = a₀ := by rw [mul_assoc, h1.sq hbS, mul_one]
        rw [← this]
        exact h2.2.2.1 _ hm _ hb.2
      have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a₀ * b₁ = a₀ * b₂ → b₁ = b₂ := by
        intro b₁ b₂ _ _ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
      have haC : a ∈ Cf := by
        rw [hCf, Finset.mem_filter]
        exact ⟨ha, han⟩
      obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a₀ * b) hmaps hinj
        (le_of_eq hcard.symm) a haC
      rw [hab, ← mul_assoc, h1.sq ha₀S', one_mul]
      rw [hBf, Finset.mem_filter] at hb
      exact hb.2
    have hDE : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card ≤
        (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a₀ * a)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        have haS : a ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' a haS), hkey a ha.1 ha.2.2,
          hT.2.2.1 a₀ ha₀T a ha.2.1⟩
      · intro b₁ hb₁ b₂ hb₂ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
    omega
  · push Not at hex
    have hD : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg hgg
      exact hgg.2 (hex g hg hgg.1)
    omega



/-! ## Nearest-neighbour triples -/

lemma vnorm_ne (v : (Q → Bool) → ℂ) (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h
  apply hv
  funext x
  have h2 : ∑ y, Complex.normSq (v y) = 0 := by
    have := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro y _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (v y))).mp h2 x
    (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp this

lemma dot_conj (u v : (Q → Bool) → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma three_orth (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u₁ u₂ u₃ : (Q → Bool) → ℂ) (h1 : u₁ ∈ V) (h2 : u₂ ∈ V) (h3 : u₃ ∈ V)
    (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (o12 : star u₁ ⬝ᵥ u₂ = 0) (o13 : star u₁ ⬝ᵥ u₃ = 0) (o23 : star u₂ ⬝ᵥ u₃ = 0) : False := by
  have o21 : star u₂ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o12, star_zero]
  have o31 : star u₃ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o13, star_zero]
  have o32 : star u₃ ⬝ᵥ u₂ = 0 := by rw [dot_conj, o23, star_zero]
  let v : Fin 3 → (Q → Bool) → ℂ := ![u₁, u₂, u₃]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hd : ∀ w : (Q → Bool) → ℂ, star w ⬝ᵥ (∑ i, g i • v i) = 0 := by
      intro w
      rw [hg, dotProduct_zero]
    simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hd
    fin_cases i
    · have := hd u₁
      rw [o12, o13, mul_zero, mul_zero, add_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₁ n1)
    · have := hd u₂
      rw [o21, o23, mul_zero, mul_zero, zero_add, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₂ n2)
    · have := hd u₃
      rw [o31, o32, mul_zero, mul_zero, zero_add, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₃ n3)
  have hspan : Submodule.span ℂ (Set.range v) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin, hV] at this
  omega

open scoped Classical in
lemma coset_two {A B : Set (Op Q)} (hA : SG A) (hB : SG B) (hfA : A.Finite)
    (hcard : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    {a x : Op Q} (ha : a ∈ A) (haB : a ∉ B) (hx : x ∈ A) (hxB : x ∉ B) : a * x ∈ B := by
  set S1f := hfA.toFinset with hS1f
  set Bf := S1f.filter (fun g => g ∈ B) with hBf
  set Cf := S1f.filter (fun g => g ∉ B) with hCf
  have hcard' : Bf.card = Cf.card := by
    have h3 : Bf.card + Cf.card = S1f.card :=
      Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ B)
    omega
  have hmaps : ∀ b (hb : b ∈ Bf), a * b ∈ Cf := by
    intro b hb
    rw [hBf, Finset.mem_filter] at hb
    rw [hCf, Finset.mem_filter]
    have hbS : b ∈ A := (Set.Finite.mem_toFinset hfA).mp hb.1
    refine ⟨(Set.Finite.mem_toFinset hfA).mpr (hA.2.2.1 a ha b hbS), ?_⟩
    intro hm
    apply haB
    have : a * b * b = a := by rw [mul_assoc, hA.sq hbS, mul_one]
    rw [← this]
    exact hB.2.2.1 _ hm _ hb.2
  have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a * b₁ = a * b₂ → b₁ = b₂ := by
    intro b₁ b₂ _ _ h
    have := congrArg (fun M => a * M) h
    simp only [← mul_assoc, hA.sq ha, one_mul] at this
    exact this
  have hxC : x ∈ Cf := by
    rw [hCf, Finset.mem_filter]
    exact ⟨(Set.Finite.mem_toFinset hfA).mpr hx, hxB⟩
  obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a * b) hmaps hinj
    (le_of_eq hcard'.symm) x hxC
  rw [hab, ← mul_assoc, hA.sq ha, one_mul]
  rw [hBf, Finset.mem_filter] at hb
  exact hb.2


lemma avgP_apply_eq (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (v : (Q → Bool) → ℂ) :
    avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  rw [← proj_eq_avgP ψ S hS hf hcard hfix hn, proj, vecMulVec_mulVec, op_smul_eq_smul]

/-- A Pauli element commuting with a maximal stabilizer group belongs to it up to sign. -/
lemma max_comm (ψ : (Q → Bool) → ℂ) (A : Set (Op Q)) (hA : SG A) (hfA : A.Finite)
    (hcard : A.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ A, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) {c : Op Q} (hcP : c ∈ pauliGroup Q) (hc2 : c * c = 1)
    (hcm : c ≠ -1) (hcomm : ∀ g ∈ A, g * c = c * g) : c ∈ A ∨ -c ∈ A := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hcA, hncA⟩ := hcon
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  -- `cψ = λψ`
  have hcfix : ∀ g ∈ A, g *ᵥ (c *ᵥ ψ) = c *ᵥ ψ := by
    intro g hg
    rw [Matrix.mulVec_mulVec, hcomm g hg, ← Matrix.mulVec_mulVec, hfix g hg]
  set lam := star ψ ⬝ᵥ (c *ᵥ ψ) with hlam
  have hcψ : c *ᵥ ψ = lam • ψ := by
    rw [← avgP_fix hA hfA _ hcfix, avgP_apply_eq ψ A hA hfA hcard hfix hn]
  have hlam2 : lam * lam = 1 := by
    have h1 : c *ᵥ (c *ᵥ ψ) = ψ := by rw [Matrix.mulVec_mulVec, hc2, Matrix.one_mulVec]
    have h2 : c *ᵥ (c *ᵥ ψ) = (lam * lam) • ψ := by
      rw [hcψ, Matrix.mulVec_smul, hcψ, smul_smul]
    have : (lam * lam - 1) • ψ = 0 := by rw [sub_smul, ← h2, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h1 | h1
    · linear_combination h1
    · exact absurd h1 hψ0
  -- the group `{1, c}`
  set T : Set (Op Q) := {1, c} with hT
  have hTSG : SG T := by
    refine ⟨?_, by simp [hT], ?_, ?_, ?_⟩
    · intro g hg
      rcases hg with rfl | rfl
      · exact ⟨0, 0, by simp [pauliOp_zero]⟩
      · exact hcP
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [hT, hc2]
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
        first
          | exact Commute.one_left _
          | exact Commute.one_right _
          | exact Commute.refl _
    · intro hm
      rcases hm with h | h
      · have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
        simp at this
        norm_num at this
      · exact hcm h.symm
  -- trace computation
  have hcT : c ∈ T := by simp [hT]
  have hsum : ∑ g ∈ hfA.toFinset, (g * c).trace.re = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [trace_pair hA hTSG hg hcT]
    have h1 : c ≠ g := fun h => hcA (h ▸ hg)
    have h2 : c ≠ -g := fun h => hncA (by rw [h, neg_neg]; exact hg)
    rw [if_neg h1, if_neg h2, add_zero]
  have htr : (avgP A hfA * c).trace = lam := by
    rw [← proj_eq_avgP ψ A hA hfA hcard hfix hn]
    simp only [proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, hlam,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htr2 : (avgP A hfA * c).trace.re = 0 := by
    unfold avgP
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    have e : ((hfA.toFinset.card : ℂ)⁻¹) = (((hfA.toFinset.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, hsum, mul_zero]
  rw [htr] at htr2
  rcases mul_self_eq_one_iff.mp hlam2 with h | h
  · rw [h] at htr2; norm_num at htr2
  · rw [h] at htr2; norm_num at htr2

open scoped Classical in
/-- In a nearest-neighbour configuration the pairwise intersections coincide. -/
lemma inter_sub (ψA ψB : (Q → Bool) → ℂ) {A B C : Set (Op Q)} (hA : SG A) (hB : SG B)
    (hC : SG C) (hfA : A.Finite) (hfB : B.Finite) (hcardA : A.ncard = 2 ^ Fintype.card Q)
    (hfixA : ∀ g ∈ A, g *ᵥ ψA = ψA) (hnA : ∑ a, ‖ψA a‖ ^ 2 = 1)
    (hAB : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    (hAC : 2 * (hfA.toFinset.filter (fun g => g ∈ C)).card = hfA.toFinset.card)
    (hBC : 2 * (hfB.toFinset.filter (fun g => g ∈ C)).card = hfB.toFinset.card)
    (hABcard : hfA.toFinset.card = hfB.toFinset.card)
    (hnoAB : ∀ g ∈ A, -g ∉ B) : ∀ x ∈ A, x ∈ C → x ∈ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haA, haC, haB⟩ := hcon
  -- some `c ∈ B ∩ C` lies outside `A`
  obtain ⟨c, hcB, hcC, hcA⟩ : ∃ c ∈ B, c ∈ C ∧ c ∉ A := by
    by_contra h
    push Not at h
    have hsub : hfB.toFinset.filter (fun g => g ∈ C) ⊆ hfA.toFinset.filter (fun g => g ∈ C) := by
      intro g hg
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
      exact ⟨h g hg.1 hg.2, hg.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have : a ∈ hfB.toFinset.filter (fun g => g ∈ C) := by
      rw [heq]
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨haA, haC⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact haB this.1
  -- `c` commutes with all of `A`
  have hcomm : ∀ g ∈ A, g * c = c * g := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact (hB.2.2.2.1 x hxB c hcB).eq
    · have hax : a * x ∈ B := coset_two hA hB hfA hAB haA haB hx hxB
      have e : x = a * (a * x) := by rw [← mul_assoc, hA.sq haA, one_mul]
      rw [e]
      have h1 : a * c = c * a := (hC.2.2.2.1 a haC c hcC).eq
      have h2 : (a * x) * c = c * (a * x) := (hB.2.2.2.1 _ hax c hcB).eq
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hcm : c ≠ -1 := fun h => hB.2.2.2.2 (h ▸ hcB)
  rcases max_comm ψA A hA hfA hcardA hfixA hnA (hB.1 hcB) (hB.sq hcB) hcm hcomm with h | h
  · exact hcA h
  · exact hnoAB _ h (by rw [neg_neg]; exact hcB)


lemma dot_self_one (ψ : (Q → Bool) → ℂ) (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : star ψ ⬝ᵥ ψ = 1 := by
  simp only [dotProduct, Pi.star_apply]
  have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [this]
  rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]

lemma dot_self_real (w : (Q → Bool) → ℂ) :
    star w ⬝ᵥ w = ((∑ x, Complex.normSq (w x) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- The two-dimensional computation. -/
lemma two_dim (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u v w : (Q → Bool) → ℂ) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hu1 : star u ⬝ᵥ u = 1) (hv1 : star v ⬝ᵥ v = 1)
    (huv : Complex.normSq (star u ⬝ᵥ v) = 1 / 2) (huw : star u ⬝ᵥ w = 0) :
    Complex.normSq (star v ⬝ᵥ w) = (∑ x, Complex.normSq (w x)) / 2 := by
  set Wr := ∑ x, Complex.normSq (w x) with hWr
  have hW : star w ⬝ᵥ w = (Wr : ℂ) := dot_self_real w
  by_cases hw0 : w = 0
  · subst hw0
    simp [hWr]
  have hWne : star w ⬝ᵥ w ≠ 0 := vnorm_ne w hw0
  set α := star u ⬝ᵥ v with hα
  set β := (star w ⬝ᵥ v) / (star w ⬝ᵥ w) with hβ
  set r := v - α • u - β • w with hr
  have hwu : star w ⬝ᵥ u = 0 := by rw [dot_conj, huw, star_zero]
  have hur : star u ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hu1, huw,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
  have hwr : star w ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hwu,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero, hβ]
    field_simp
    ring
  have hrV : r ∈ V := by
    rw [hr]
    exact V.sub_mem (V.sub_mem hv (V.smul_mem _ hu)) (V.smul_mem _ hw)
  have hr0 : r = 0 := by
    by_contra hr0
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, dotProduct_zero] at hu1
      exact zero_ne_one hu1
    exact three_orth V hV u w r hu hw hrV hu0 hw0 hr0 huw hur hwr
  have hvdec : v = α • u + β • w := by
    have : v - α • u - β • w = 0 := hr0
    rw [sub_sub, sub_eq_zero] at this
    exact this
  -- `⟨v, w⟩ = conj β ⟨w, w⟩`
  have hvw : star v ⬝ᵥ w = star β * (Wr : ℂ) := by
    rw [hvdec, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      huw, hW, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  -- `1 = |α|² + |β|² W`
  have hvv : star v ⬝ᵥ v = star α * α + star β * β * (Wr : ℂ) := by
    rw [hvdec]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hu1, huw, hwu, hW, smul_eq_mul]
    ring
  rw [hv1] at hvv
  have hre := congrArg Complex.re hvv
  simp only [Complex.one_re] at hre
  have e1 : (star α * α).re = Complex.normSq α := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have e2 : (star β * β * (Wr : ℂ)).re = Complex.normSq β * Wr := by
    rw [Complex.star_def, Complex.re_mul_ofReal]
    congr 1
    rw [mul_comm, Complex.mul_conj]
    simp
  rw [Complex.add_re, e1, e2] at hre
  have hα2 : Complex.normSq α = 1 / 2 := huv
  rw [hvw, Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
  have : Complex.normSq β * Wr = 1 / 2 := by linarith
  calc Complex.normSq β * (Wr * Wr) = (Complex.normSq β * Wr) * Wr := by ring
    _ = Wr / 2 := by rw [this]; ring

end ovlsec

end W77L2

open W77L2 in
open scoped Classical in
theorem TriangleMagic.lemma_2 {n : ℕ} (ψ : Fin 3 → Ket n) (φ : Ket n)
    (hψ : ∀ i, IsStabilizerState (ψ i)) (hφ : IsStabilizerState φ)
    (hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : ovl (proj (ψ i)) (proj φ) = 0) :
    ovl (proj (ψ j)) (proj φ) = ovl (proj (ψ k)) (proj φ) := by
  choose hn S hsub h1 hmul hcomm hneg hcard hfix using hψ
  have hG : ∀ a, SG (S a) := fun a => ⟨hsub a, h1 a, hmul a, hcomm a, hneg a⟩
  have hf : ∀ a, (S a).Finite := fun a => (hG a).finite
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hno : ∀ a b, a ≠ b → ∀ g ∈ S a, -g ∉ S b := fun a b hab =>
    neg_not_mem (ψ a) (ψ b) (S a) (S b) (hG a) (hfix a) (hfix b) (by rw [hnn a b hab]; norm_num)
  have hcardf : ∀ a, (hf a).toFinset.card = 2 ^ n := by
    intro a
    rw [← Set.ncard_eq_toFinset_card (S a) (hf a), hcard a, hN]
  have hpair : ∀ a b, a ≠ b →
      2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card = (hf a).toFinset.card := by
    intro a b hab
    have hov := ovl_formula (ψ a) (ψ b) (S a) (S b) (hG a) (hG b) (hf a) (hf b) (hcard a)
      (hcard b) (hfix a) (hfix b) (hn a) (hn b)
    have hz : ((hf a).toFinset.filter (fun g => -g ∈ S b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      exact hno a b hab g ((Set.Finite.mem_toFinset (hf a)).mp hg)
    rw [hz, Nat.cast_zero, sub_zero, hnn a b hab, hN] at hov
    have h2 : ((2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card : ℕ) : ℝ) =
        ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov
      linarith
    rw [hcardf a]
    exact_mod_cast h2
  -- `S j ∩ S k ⊆ S i`
  have hGsub : ∀ x ∈ S j, x ∈ S k → x ∈ S i :=
    inter_sub (ψ j) (ψ i) (hG j) (hG i) (hG k) (hf j) (hf i) (hcard j) (hfix j) (hn j)
      (hpair j i hij.symm) (hpair j k hjk) (hpair i k hik) (by rw [hcardf, hcardf])
      (hno j i hij.symm)
  -- the two-dimensional space fixed by `S j ∩ S k`
  set G := S j ∩ S k with hGdef
  have hGSG : SG G := inter_SG (hG j) (hG k)
  have hfG : G.Finite := (hf j).inter_of_left (S k)
  have hGcard : 2 * hfG.toFinset.card = 2 ^ n := by
    have e : hfG.toFinset = (hf j).toFinset.filter (fun g => g ∈ S k) := by
      ext g
      simp only [hGdef, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
    rw [e, hpair j k hjk, hcardf]
  set P := avgP G hfG with hP
  set V := LinearMap.range (Matrix.toLin' P) with hV
  have hVdim : Module.finrank ℂ V = 2 := by
    have h := avgP_finrank hGSG hfG
    rw [hN] at h
    have hc : (hfG.toFinset.card : ℂ) ≠ 0 := card_ne_zero_of_SG hGSG hfG
    have h2 : (Module.finrank ℂ V : ℂ) * (hfG.toFinset.card : ℂ) = (2 : ℂ) ^ n := by
      rw [h]
      field_simp
    have h3 : Module.finrank ℂ V * hfG.toFinset.card = 2 ^ n := by exact_mod_cast h2
    have h4 : 0 < hfG.toFinset.card := by
      rcases Nat.eq_zero_or_pos hfG.toFinset.card with h0 | h0
      · exfalso
        apply hc
        rw [h0]
        simp
      · exact h0
    nlinarith
  have hmem : ∀ a, (∀ g ∈ G, g *ᵥ ψ a = ψ a) → ψ a ∈ V := by
    intro a ha
    exact ⟨ψ a, by rw [Matrix.toLin'_apply, avgP_fix hGSG hfG (ψ a) ha]⟩
  have hiV : ψ i ∈ V := hmem i (fun g hg => hfix i g (hGsub g hg.1 hg.2))
  have hjV : ψ j ∈ V := hmem j (fun g hg => hfix j g hg.1)
  have hkV : ψ k ∈ V := hmem k (fun g hg => hfix k g hg.2)
  have hPherm : Pᴴ = P := avgP_herm hGSG hfG
  set w := P *ᵥ φ with hw
  have hwV : w ∈ V := ⟨φ, by rw [Matrix.toLin'_apply]⟩
  have hfixG : ∀ a, ψ a ∈ V → P *ᵥ ψ a = ψ a := by
    intro a ha
    obtain ⟨v, hv⟩ := ha
    rw [Matrix.toLin'_apply] at hv
    rw [← hv, Matrix.mulVec_mulVec, avgP_idem hGSG hfG]
  have hdot : ∀ a, ψ a ∈ V → star (ψ a) ⬝ᵥ w = star (ψ a) ⬝ᵥ φ := by
    intro a ha
    rw [hw, dot_herm P hPherm, hfixG a ha]
  have hiw : star (ψ i) ⬝ᵥ w = 0 := by
    rw [hdot i hiV]
    rw [ovl_proj] at h0
    exact Complex.normSq_eq_zero.mp h0
  have key : ∀ a, a ≠ i → ψ a ∈ V →
      ovl (proj (ψ a)) (proj φ) = (∑ x, Complex.normSq (w x)) / 2 := by
    intro a ha haV
    rw [ovl_proj, ← hdot a haV]
    have huv : Complex.normSq (star (ψ i) ⬝ᵥ ψ a) = 1 / 2 := by
      rw [← ovl_proj]
      exact hnn i a (Ne.symm ha)
    exact two_dim V hVdim (ψ i) (ψ a) w hiV haV hwV (dot_self_one _ (hn i))
      (dot_self_one _ (hn a)) huv hiw
  rw [key j hij.symm hjV, key k hik.symm hkV]
end

section
/- Supporting lemmas for the proof of TriangleMagic.theorem_2, reproduced from the accepted public Prove2Me submission
93ebf982-b6f5-47c9-9ec7-94dfe23a0e2e by user wurtle (Apache 2.0). -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

open scoped Kronecker ComplexOrder

open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace W12TM2

/-! ## Single-qubit Paulis and tensor products -/

lemma sum_prod_univ {Q : Type} [Fintype Q] [DecidableEq Q] (g : Q → Bool → ℂ) :
    ∑ x : Q → Bool, ∏ q, g q (x q) = ∏ q, ∑ b, g q b := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma pauli1_ff (a : Fin 4) : pauli1 a false false = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauli1_ft (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a false true = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma pauli1_tf (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a true false = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma tensorOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a c
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_univ (fun q b => M q (a q) b * N q b (c q))

lemma tensorOp_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a c
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h q => by rw [h]⟩

lemma trace_tensorOp {Q : Type} [Fintype Q] [DecidableEq Q] (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  exact sum_prod_univ (fun q b => M q b b)

lemma pauliOp_zero {Q : Type} [Fintype Q] [DecidableEq Q] : pauliOp (0 : PauliWord Q) = 1 := by
  simp only [pauliOp, Pi.zero_apply, pauli1_zero]
  exact tensorOp_one

lemma pauliOp_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    pauliOp P * pauliOp P = 1 := by
  rw [pauliOp, tensorOp_mul]
  simp only [pauli1_mul_self]
  exact tensorOp_one

lemma trace_pauliOp_ne {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) (hP : P ≠ 0) :
    (pauliOp P).trace = 0 := by
  rw [pauliOp, trace_tensorOp]
  obtain ⟨q, hq⟩ : ∃ q, P q ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [pauli1_trace, if_neg hq]

/-! ## Stabilizer groups -/

/-- The defining properties of the stabilizer group of a pure stabilizer state (without the
cardinality condition). -/
def SG {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) : Prop :=
  S ⊆ pauliGroup Q ∧ (1 : Op Q) ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧
    (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ (-1 : Op Q) ∉ S

lemma pauliGroup_finite (Q : Type) [Fintype Q] [DecidableEq Q] : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun jP : Fin 4 × PauliWord Q =>
      (Complex.I ^ (jP.1 : ℕ)) • pauliOp jP.2) := by
    ext M
    simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
  rw [this]
  exact Set.finite_range _

lemma SG.finite {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) :
    S.Finite :=
  (pauliGroup_finite Q).subset hS.1

lemma I_pow_sq (j : ℕ) : (Complex.I ^ j) ^ 2 = 1 ∨ (Complex.I ^ j) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd j with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma SG.sq {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) : g * g = 1 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  have hgg : ((Complex.I ^ (j : ℕ)) • pauliOp P) * ((Complex.I ^ (j : ℕ)) • pauliOp P) =
      ((Complex.I ^ (j : ℕ)) ^ 2) • (1 : Op Q) := by
    rw [smul_mul_smul_comm, pauliOp_mul_self, ← pow_two]
  rw [hgg]
  rcases I_pow_sq (j : ℕ) with h | h
  · rw [h, one_smul]
  · exfalso
    apply hS.2.2.2.2
    have := hS.2.2.1 _ hg _ hg
    rw [hgg, h, neg_one_smul] at this
    exact this

lemma SG.trace {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) (hg1 : g ≠ 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  by_cases hP : P = 0
  · exfalso
    subst hP
    rw [pauliOp_zero] at hg hg1
    have hsq := hS.sq hg
    rw [smul_mul_smul_comm, one_mul] at hsq
    have hsq' : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hsq' with h2 | h2
    · exact hg1 (by rw [h2, one_smul])
    · apply hS.2.2.2.2
      rw [h2, neg_one_smul] at hg
      exact hg
  · rw [Matrix.trace_smul, trace_pauliOp_ne P hP, smul_zero]


/-! ## The averaging projector of a stabilizer group -/

/-- `Π_S = |S|⁻¹ Σ_{g ∈ S} g`. -/
noncomputable def avgP {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) (hf : S.Finite) :
    Op Q :=
  ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g

section avg

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)}

lemma card_ne_zero_of_SG (hS : SG S) (hf : S.Finite) : (hf.toFinset.card : ℂ) ≠ 0 := by
  have : 0 < hf.toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using hS.2.1⟩
  exact_mod_cast this.ne'

lemma avgP_mul_left (hS : SG S) (hf : S.Finite) {h : Op Q} (hh : h ∈ S) :
    h * avgP S hf = avgP S hf := by
  unfold avgP
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun g => h * g) (fun g => h * g)
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rfl

lemma avgP_idem (hS : SG S) (hf : S.Finite) : avgP S hf * avgP S hf = avgP S hf := by
  have e : avgP S hf * avgP S hf =
      ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g * avgP S hf := by
    calc avgP S hf * avgP S hf =
        (((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g) * avgP S hf := rfl
      _ = _ := by rw [Matrix.smul_mul, Finset.sum_mul]
  rw [e]
  have : ∀ g ∈ hf.toFinset, g * avgP S hf = avgP S hf := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact avgP_mul_left hS hf hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_fix (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) (hv : ∀ g ∈ S, g *ᵥ v = v) :
    avgP S hf *ᵥ v = v := by
  unfold avgP
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have : ∀ g ∈ hf.toFinset, g *ᵥ v = v := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hv g hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_inv (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) {h : Op Q} (hh : h ∈ S) :
    h *ᵥ (avgP S hf *ᵥ v) = avgP S hf *ᵥ v := by
  rw [Matrix.mulVec_mulVec, avgP_mul_left hS hf hh]

lemma avgP_trace (hS : SG S) (hf : S.Finite) :
    (avgP S hf).trace = (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  unfold avgP
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
  · rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    push_cast
    ring
  · intro g hg hg1
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.trace hg hg1
  · intro h
    exact absurd (by simpa using hS.2.1) h

lemma avgP_finrank (hS : SG S) (hf : S.Finite) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP S hf))) : ℂ) =
      (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  have hidem : IsIdempotentElem (Matrix.toLin' (avgP S hf)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, avgP_idem hS hf]
  rw [← avgP_trace hS hf, ← Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace]

end avg


lemma stab_range {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    (hf : S.Finite) (hcard : S.ncard = 2 ^ Fintype.card Q) (ψ : (Q → Bool) → ℂ) (hψ0 : ψ ≠ 0)
    (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ) (v : (Q → Bool) → ℂ) : ∃ c : ℂ, avgP S hf *ᵥ v = c • ψ := by
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S hf))) = 1 := by
    have h := avgP_finrank hS hf
    rw [← Set.ncard_eq_toFinset_card S hf, hcard] at h
    push_cast at h
    rw [div_self (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hψmem : ψ ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨ψ, by rw [toLin'_apply, avgP_fix hS hf ψ hfix]⟩
  have hvmem : avgP S hf *ᵥ v ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨v, by rw [toLin'_apply]⟩
  have hne : (⟨ψ, hψmem⟩ : LinearMap.range (toLin' (avgP S hf))) ≠ 0 := by
    intro h
    apply hψ0
    exact congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hrank ⟨_, hvmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm


/-! ## Overlaps of stabilizer states -/

lemma pauli1_conjTranspose (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply]

lemma pauliOp_conjTranspose {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp, tensorOp, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl
  intro q _
  have := congrFun (congrFun (pauli1_conjTranspose (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma pauli1_trace_mul (a b : Fin 4) : (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma trace_pauliOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (P R : PauliWord Q) :
    (pauliOp P * pauliOp R).trace = if P = R then (2 : ℂ) ^ Fintype.card Q else 0 := by
  rw [pauliOp, pauliOp, tensorOp_mul, trace_tensorOp]
  simp only [pauli1_trace_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨q, hq⟩ : ∃ q, P q ≠ R q := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

section ovlsec

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma SG.herm {S : Set (Op Q)} (hS : SG S) {g : Op Q} (hg : g ∈ S) : gᴴ = g := by
  have hsq := hS.sq hg
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  rw [Matrix.conjTranspose_smul, pauliOp_conjTranspose]
  congr 1
  rcases mul_self_eq_one_iff.mp hc with h | h
  · rw [h, star_one]
  · rw [h, star_neg, star_one]

lemma avgP_herm {S : Set (Op Q)} (hS : SG S) (hf : S.Finite) : (avgP S hf)ᴴ = avgP S hf := by
  unfold avgP
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.herm hg

lemma dot_herm (A : Op Q) (hA : Aᴴ = A) (x y : (Q → Bool) → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]

/-- The projector of a stabilizer state is the average of its stabilizer group. -/
lemma proj_eq_avgP (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : proj ψ = avgP S hf := by
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]
  have hAv : ∀ v, avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    intro v
    obtain ⟨c, hc⟩ := stab_range hS hf hcard ψ hψ0 hfix v
    have h1 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = c := by
      rw [hc, dotProduct_smul, hψψ, smul_eq_mul, mul_one]
    have h2 : star ψ ⬝ᵥ (avgP S hf *ᵥ v) = star ψ ⬝ᵥ v := by
      rw [dot_herm _ (avgP_herm hS hf), avgP_fix hS hf ψ hfix]
    rw [hc, ← h1, h2]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hAv, proj, vecMulVec_mulVec, op_smul_eq_smul]

lemma ovl_proj (ψ φ : (Q → Bool) → ℂ) :
    ovl (proj ψ) (proj φ) = Complex.normSq (star ψ ⬝ᵥ φ) := by
  simp only [ovl, proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
    Pi.star_apply, dotProduct]
  have key : ∑ i, ∑ j, ψ i * star (ψ j) * (φ j * star (φ i)) =
      ((Complex.normSq (∑ x, star (ψ x) * φ x) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_mul, Complex.star_def, Complex.conj_conj]
    ring
  rw [key, Complex.ofReal_re]


lemma pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have := pauliOp_mul_self P
  rw [h, zero_mul] at this
  have h2 := congrFun (congrFun this (fun _ => false)) (fun _ => false)
  simp at h2

lemma I_pow_pm (S : Set (Op Q)) (hS : SG S) (j : Fin 4) (P : PauliWord Q)
    (h : (Complex.I ^ (j : ℕ)) • pauliOp P ∈ S) :
    Complex.I ^ (j : ℕ) = 1 ∨ Complex.I ^ (j : ℕ) = -1 := by
  have hsq := hS.sq h
  rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
  have hc : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  exact mul_self_eq_one_iff.mp hc

lemma trace_one_Q : (1 : Op Q).trace = (2 : ℂ) ^ Fintype.card Q := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

lemma trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) {g h : Op Q} (hg : g ∈ S)
    (hh : h ∈ T) :
    (g * h).trace.re = (if h = g then (2 : ℝ) ^ Fintype.card Q else 0) +
      (if h = -g then -(2 : ℝ) ^ Fintype.card Q else 0) := by
  obtain ⟨a, P, rfl⟩ := hS.1 hg
  obtain ⟨b, R, rfl⟩ := hT.1 hh
  have hP0 := pauliOp_ne_zero P
  have ha := I_pow_pm S hS a P hg
  have hb := I_pow_pm T hT b R hh
  by_cases hPR : P = R
  · subst hPR
    have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp P) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (1 : Op Q) := by
      rw [smul_mul_smul_comm, pauliOp_mul_self]
    rw [e, Matrix.trace_smul, trace_one_Q, smul_eq_mul]
    have hne : (-1 : ℂ) • pauliOp P ≠ (1 : ℂ) • pauliOp P := by
      intro h
      apply hP0
      have : (2 : ℂ) • pauliOp P = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← one_smul ℂ (pauliOp P)]
        rw [← h, neg_one_smul, neg_add_cancel]
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    have hnn : ∀ c : ℂ, c ≠ 0 → c • pauliOp P ≠ -(c • pauliOp P) := by
      intro c hc h
      have : (2 : ℂ) • (c • pauliOp P) = 0 := by
        rw [two_smul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      rcases smul_eq_zero.mp this with h2 | h2
      · exact two_ne_zero h2
      · rcases smul_eq_zero.mp h2 with h3 | h3
        · exact hc h3
        · exact hP0 h3
    have h2re : ((2 : ℂ) ^ Fintype.card Q).re = (2 : ℝ) ^ Fintype.card Q := by
      rw [show (2 : ℂ) ^ Fintype.card Q = (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [if_pos rfl, if_neg (hnn 1 one_ne_zero)]
      simp [h2re]
    · rw [if_neg hne, if_pos (by rw [neg_one_smul, one_smul])]
      simp [h2re]
    · rw [if_neg (Ne.symm hne), if_pos (by rw [neg_one_smul, one_smul, neg_neg])]
      simp [h2re]
    · rw [if_pos rfl, if_neg (hnn (-1) (by norm_num))]
      simp [h2re]
  · have e : ((Complex.I ^ (a : ℕ)) • pauliOp P) * ((Complex.I ^ (b : ℕ)) • pauliOp R) =
        (Complex.I ^ (a : ℕ) * Complex.I ^ (b : ℕ)) • (pauliOp P * pauliOp R) := by
      rw [smul_mul_smul_comm]
    rw [e, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero, Complex.zero_re]
    have t1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_neg hPR, smul_zero]
    have t2 : (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace =
        Complex.I ^ (a : ℕ) * (2 : ℂ) ^ Fintype.card Q := by
      rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, smul_eq_mul]
    have hIa : Complex.I ^ (a : ℕ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (2 : ℂ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
    have hne1 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ (Complex.I ^ (a : ℕ)) • pauliOp P := by
      intro h
      have h1 : (pauliOp P * ((Complex.I ^ (b : ℕ)) • pauliOp R)).trace =
          (pauliOp P * ((Complex.I ^ (a : ℕ)) • pauliOp P)).trace := by rw [h]
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 h1.symm
    have hne2 : (Complex.I ^ (b : ℕ)) • pauliOp R ≠ -((Complex.I ^ (a : ℕ)) • pauliOp P) := by
      intro h
      have h1 := congrArg (fun M => (pauliOp P * M).trace) h
      simp only [Matrix.mul_neg, Matrix.trace_neg] at h1
      rw [t1, t2] at h1
      exact mul_ne_zero hIa h2 (neg_eq_zero.mp h1.symm)
    rw [if_neg hne1, if_neg hne2]
    simp

open scoped Classical in
/-- `Σ_{g ∈ S, h ∈ T} Re Tr(gh) = 2^N (|S ∩ T| − |S ∩ (−T)|)`. -/
lemma sum_trace_pair {S T : Set (Op Q)} (hS : SG S) (hT : SG T) (hfS : S.Finite)
    (hfT : T.Finite) :
    ∑ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (2 : ℝ) ^ Fintype.card Q * (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) := by
  classical
  have inner : ∀ g ∈ hfS.toFinset, ∑ h ∈ hfT.toFinset, (g * h).trace.re =
      (if g ∈ T then (2 : ℝ) ^ Fintype.card Q else 0) +
        (if -g ∈ T then -(2 : ℝ) ^ Fintype.card Q else 0) := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [Finset.sum_congr rfl (fun h hh => trace_pair hS hT hg ((Set.Finite.mem_toFinset hfT).mp hh)),
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Set.Finite.mem_toFinset]
  rw [Finset.sum_congr rfl inner, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

open scoped Classical in
lemma ovl_formula (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S) (hT : SG T)
    (hfS : S.Finite) (hfT : T.Finite)
    (hcS : S.ncard = 2 ^ Fintype.card Q) (hcT : T.ncard = 2 ^ Fintype.card Q)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hnS : ∑ a, ‖ψ a‖ ^ 2 = 1) (hnT : ∑ a, ‖φ a‖ ^ 2 = 1) :
    ovl (proj ψ) (proj φ) = (((hfS.toFinset.filter (fun g => g ∈ T)).card : ℝ) -
        ((hfS.toFinset.filter (fun g => -g ∈ T)).card : ℝ)) / (2 : ℝ) ^ Fintype.card Q := by
  rw [proj_eq_avgP ψ S hS hfS hcS hfixS hnS, proj_eq_avgP φ T hT hfT hcT hfixT hnT]
  have hcS' : (hfS.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card S hfS, hcS]
    push_cast
    ring
  have hcT' : (hfT.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [← Set.ncard_eq_toFinset_card T hfT, hcT]
    push_cast
    ring
  simp only [ovl, avgP]
  rw [hcS', hcT', Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul_sum, smul_smul,
    Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_sum]
  have e : ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ((2 : ℂ) ^ Fintype.card Q)⁻¹ =
      ((((2 : ℝ) ^ Fintype.card Q)⁻¹ * ((2 : ℝ) ^ Fintype.card Q)⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum]
  rw [sum_trace_pair hS hT hfS hfT]
  have h2 : (2 : ℝ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp


lemma neg_not_mem (ψ φ : (Q → Bool) → ℂ) (S T : Set (Op Q)) (hS : SG S)
    (hfixS : ∀ g ∈ S, g *ᵥ ψ = ψ) (hfixT : ∀ g ∈ T, g *ᵥ φ = φ)
    (hne : ovl (proj ψ) (proj φ) ≠ 0) : ∀ g ∈ S, -g ∉ T := by
  intro g hg hgT
  apply hne
  have h1 : g *ᵥ φ = -φ := by
    have := hfixT _ hgT
    rw [Matrix.neg_mulVec] at this
    calc g *ᵥ φ = -(-(g *ᵥ φ)) := (neg_neg _).symm
      _ = -φ := by rw [this]
  have h2 : star ψ ⬝ᵥ φ = -(star ψ ⬝ᵥ φ) := by
    have := dot_herm g (hS.herm hg) ψ φ
    rw [h1, hfixS g hg, dotProduct_neg] at this
    exact this.symm
  have h3 : star ψ ⬝ᵥ φ = 0 := by
    have : (2 : ℂ) * (star ψ ⬝ᵥ φ) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  rw [ovl_proj, h3, map_zero]

lemma inter_SG {S T : Set (Op Q)} (hS : SG S) (hT : SG T) : SG (S ∩ T) :=
  ⟨fun g hg => hS.1 hg.1, ⟨hS.2.1, hT.2.1⟩,
    fun g hg h hh => ⟨hS.2.2.1 g hg.1 h hh.1, hT.2.2.1 g hg.2 h hh.2⟩,
    fun g hg h hh => hS.2.2.2.1 g hg.1 h hh.1, fun h => hS.2.2.2.2 h.1⟩

lemma card_pow_two {G : Set (Op Q)} (hG : SG G) (hf : G.Finite) :
    ∃ j : ℕ, hf.toFinset.card = 2 ^ j := by
  have h := avgP_finrank hG hf
  have hc := card_ne_zero_of_SG hG hf
  have h2 : (Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) : ℂ) *
      (hf.toFinset.card : ℂ) = (2 : ℂ) ^ Fintype.card Q := by
    rw [h]
    field_simp
  have h3 : Module.finrank ℂ (LinearMap.range (toLin' (avgP G hf))) * hf.toFinset.card =
      2 ^ Fintype.card Q := by
    exact_mod_cast h2
  have hdvd : hf.toFinset.card ∣ 2 ^ Fintype.card Q := ⟨_, by rw [← h3, mul_comm]⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨j, hj⟩

open scoped Classical in
lemma index_two {S₁ S₂ T : Set (Op Q)} (h1 : SG S₁) (h2 : SG S₂) (hT : SG T) (hf1 : S₁.Finite)
    (hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card) :
    (hf1.toFinset.filter (fun g => g ∈ T)).card ≤
      2 * (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
  set S1f := hf1.toFinset with hS1f
  have hA : (S1f.filter (fun g => g ∈ T)).card =
      (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card + (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card := by
    have := Finset.card_filter_add_card_filter_not (s := S1f.filter (fun g => g ∈ T))
      (fun g => g ∈ S₂)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2 <;> (ext g; simp only [Finset.mem_filter]; tauto)
  by_cases hex : ∃ a₀ ∈ S1f, a₀ ∈ T ∧ a₀ ∉ S₂
  · obtain ⟨a₀, ha₀S, ha₀T, ha₀n⟩ := hex
    have ha₀S' : a₀ ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha₀S
    have hkey : ∀ a ∈ S1f, a ∉ S₂ → a₀ * a ∈ S₂ := by
      intro a ha han
      set Bf := S1f.filter (fun g => g ∈ S₂) with hBf
      set Cf := S1f.filter (fun g => g ∉ S₂) with hCf
      have hcard : Bf.card = Cf.card := by
        have h3 : Bf.card + Cf.card = S1f.card :=
          Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ S₂)
        omega
      have hmaps : ∀ b (hb : b ∈ Bf), a₀ * b ∈ Cf := by
        intro b hb
        rw [hBf, Finset.mem_filter] at hb
        rw [hCf, Finset.mem_filter]
        have hbS : b ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp hb.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' b hbS), ?_⟩
        intro hm
        apply ha₀n
        have : a₀ * b * b = a₀ := by rw [mul_assoc, h1.sq hbS, mul_one]
        rw [← this]
        exact h2.2.2.1 _ hm _ hb.2
      have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a₀ * b₁ = a₀ * b₂ → b₁ = b₂ := by
        intro b₁ b₂ _ _ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
      have haC : a ∈ Cf := by
        rw [hCf, Finset.mem_filter]
        exact ⟨ha, han⟩
      obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a₀ * b) hmaps hinj
        (le_of_eq hcard.symm) a haC
      rw [hab, ← mul_assoc, h1.sq ha₀S', one_mul]
      rw [hBf, Finset.mem_filter] at hb
      exact hb.2
    have hDE : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card ≤
        (S1f.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a₀ * a)
      · intro a ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha
        simp only [Finset.coe_filter, Set.mem_setOf_eq]
        have haS : a ∈ S₁ := (Set.Finite.mem_toFinset hf1).mp ha.1
        refine ⟨(Set.Finite.mem_toFinset hf1).mpr (h1.2.2.1 a₀ ha₀S' a haS), hkey a ha.1 ha.2.2,
          hT.2.2.1 a₀ ha₀T a ha.2.1⟩
      · intro b₁ hb₁ b₂ hb₂ h
        have := congrArg (fun M => a₀ * M) h
        simp only [← mul_assoc, h1.sq ha₀S', one_mul] at this
        exact this
    omega
  · push Not at hex
    have hD : (S1f.filter (fun g => g ∈ T ∧ g ∉ S₂)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg hgg
      exact hgg.2 (hex g hg hgg.1)
    omega



/-! ## Nearest-neighbour triples -/

lemma vnorm_ne (v : (Q → Bool) → ℂ) (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h
  apply hv
  funext x
  have h2 : ∑ y, Complex.normSq (v y) = 0 := by
    have := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro y _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (v y))).mp h2 x
    (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp this

lemma dot_conj (u v : (Q → Bool) → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma three_orth (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u₁ u₂ u₃ : (Q → Bool) → ℂ) (h1 : u₁ ∈ V) (h2 : u₂ ∈ V) (h3 : u₃ ∈ V)
    (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (o12 : star u₁ ⬝ᵥ u₂ = 0) (o13 : star u₁ ⬝ᵥ u₃ = 0) (o23 : star u₂ ⬝ᵥ u₃ = 0) : False := by
  have o21 : star u₂ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o12, star_zero]
  have o31 : star u₃ ⬝ᵥ u₁ = 0 := by rw [dot_conj, o13, star_zero]
  have o32 : star u₃ ⬝ᵥ u₂ = 0 := by rw [dot_conj, o23, star_zero]
  let v : Fin 3 → (Q → Bool) → ℂ := ![u₁, u₂, u₃]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hd : ∀ w : (Q → Bool) → ℂ, star w ⬝ᵥ (∑ i, g i • v i) = 0 := by
      intro w
      rw [hg, dotProduct_zero]
    simp only [Fin.sum_univ_three, dotProduct_add, dotProduct_smul, smul_eq_mul, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hd
    fin_cases i
    · have := hd u₁
      rw [o12, o13, mul_zero, mul_zero, add_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₁ n1)
    · have := hd u₂
      rw [o21, o23, mul_zero, mul_zero, zero_add, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₂ n2)
    · have := hd u₃
      rw [o31, o32, mul_zero, mul_zero, zero_add, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_right (vnorm_ne u₃ n3)
  have hspan : Submodule.span ℂ (Set.range v) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_fin, hV] at this
  omega

open scoped Classical in
lemma coset_two {A B : Set (Op Q)} (hA : SG A) (hB : SG B) (hfA : A.Finite)
    (hcard : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    {a x : Op Q} (ha : a ∈ A) (haB : a ∉ B) (hx : x ∈ A) (hxB : x ∉ B) : a * x ∈ B := by
  set S1f := hfA.toFinset with hS1f
  set Bf := S1f.filter (fun g => g ∈ B) with hBf
  set Cf := S1f.filter (fun g => g ∉ B) with hCf
  have hcard' : Bf.card = Cf.card := by
    have h3 : Bf.card + Cf.card = S1f.card :=
      Finset.card_filter_add_card_filter_not (s := S1f) (fun g => g ∈ B)
    omega
  have hmaps : ∀ b (hb : b ∈ Bf), a * b ∈ Cf := by
    intro b hb
    rw [hBf, Finset.mem_filter] at hb
    rw [hCf, Finset.mem_filter]
    have hbS : b ∈ A := (Set.Finite.mem_toFinset hfA).mp hb.1
    refine ⟨(Set.Finite.mem_toFinset hfA).mpr (hA.2.2.1 a ha b hbS), ?_⟩
    intro hm
    apply haB
    have : a * b * b = a := by rw [mul_assoc, hA.sq hbS, mul_one]
    rw [← this]
    exact hB.2.2.1 _ hm _ hb.2
  have hinj : ∀ b₁ b₂ (hb₁ : b₁ ∈ Bf) (hb₂ : b₂ ∈ Bf), a * b₁ = a * b₂ → b₁ = b₂ := by
    intro b₁ b₂ _ _ h
    have := congrArg (fun M => a * M) h
    simp only [← mul_assoc, hA.sq ha, one_mul] at this
    exact this
  have hxC : x ∈ Cf := by
    rw [hCf, Finset.mem_filter]
    exact ⟨(Set.Finite.mem_toFinset hfA).mpr hx, hxB⟩
  obtain ⟨b, hb, hab⟩ := Finset.surj_on_of_inj_on_of_card_le (fun b _ => a * b) hmaps hinj
    (le_of_eq hcard'.symm) x hxC
  rw [hab, ← mul_assoc, hA.sq ha, one_mul]
  rw [hBf, Finset.mem_filter] at hb
  exact hb.2


lemma avgP_apply_eq (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (v : (Q → Bool) → ℂ) :
    avgP S hf *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  rw [← proj_eq_avgP ψ S hS hf hcard hfix hn, proj, vecMulVec_mulVec, op_smul_eq_smul]

/-- A Pauli element commuting with a maximal stabilizer group belongs to it up to sign. -/
lemma max_comm (ψ : (Q → Bool) → ℂ) (A : Set (Op Q)) (hA : SG A) (hfA : A.Finite)
    (hcard : A.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ A, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) {c : Op Q} (hcP : c ∈ pauliGroup Q) (hc2 : c * c = 1)
    (hcm : c ≠ -1) (hcomm : ∀ g ∈ A, g * c = c * g) : c ∈ A ∨ -c ∈ A := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hcA, hncA⟩ := hcon
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  -- `cψ = λψ`
  have hcfix : ∀ g ∈ A, g *ᵥ (c *ᵥ ψ) = c *ᵥ ψ := by
    intro g hg
    rw [Matrix.mulVec_mulVec, hcomm g hg, ← Matrix.mulVec_mulVec, hfix g hg]
  set lam := star ψ ⬝ᵥ (c *ᵥ ψ) with hlam
  have hcψ : c *ᵥ ψ = lam • ψ := by
    rw [← avgP_fix hA hfA _ hcfix, avgP_apply_eq ψ A hA hfA hcard hfix hn]
  have hlam2 : lam * lam = 1 := by
    have h1 : c *ᵥ (c *ᵥ ψ) = ψ := by rw [Matrix.mulVec_mulVec, hc2, Matrix.one_mulVec]
    have h2 : c *ᵥ (c *ᵥ ψ) = (lam * lam) • ψ := by
      rw [hcψ, Matrix.mulVec_smul, hcψ, smul_smul]
    have : (lam * lam - 1) • ψ = 0 := by rw [sub_smul, ← h2, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h1 | h1
    · linear_combination h1
    · exact absurd h1 hψ0
  -- the group `{1, c}`
  set T : Set (Op Q) := {1, c} with hT
  have hTSG : SG T := by
    refine ⟨?_, by simp [hT], ?_, ?_, ?_⟩
    · intro g hg
      rcases hg with rfl | rfl
      · exact ⟨0, 0, by simp [pauliOp_zero]⟩
      · exact hcP
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;> simp [hT, hc2]
    · intro g hg h hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
        first
          | exact Commute.one_left _
          | exact Commute.one_right _
          | exact Commute.refl _
    · intro hm
      rcases hm with h | h
      · have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
        simp at this
        norm_num at this
      · exact hcm h.symm
  -- trace computation
  have hcT : c ∈ T := by simp [hT]
  have hsum : ∑ g ∈ hfA.toFinset, (g * c).trace.re = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    rw [trace_pair hA hTSG hg hcT]
    have h1 : c ≠ g := fun h => hcA (h ▸ hg)
    have h2 : c ≠ -g := fun h => hncA (by rw [h, neg_neg]; exact hg)
    rw [if_neg h1, if_neg h2, add_zero]
  have htr : (avgP A hfA * c).trace = lam := by
    rw [← proj_eq_avgP ψ A hA hfA hcard hfix hn]
    simp only [proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, hlam,
      dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have htr2 : (avgP A hfA * c).trace.re = 0 := by
    unfold avgP
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    have e : ((hfA.toFinset.card : ℂ)⁻¹) = (((hfA.toFinset.card : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum, hsum, mul_zero]
  rw [htr] at htr2
  rcases mul_self_eq_one_iff.mp hlam2 with h | h
  · rw [h] at htr2; norm_num at htr2
  · rw [h] at htr2; norm_num at htr2

open scoped Classical in
/-- In a nearest-neighbour configuration the pairwise intersections coincide. -/
lemma inter_sub (ψA ψB : (Q → Bool) → ℂ) {A B C : Set (Op Q)} (hA : SG A) (hB : SG B)
    (hC : SG C) (hfA : A.Finite) (hfB : B.Finite) (hcardA : A.ncard = 2 ^ Fintype.card Q)
    (hfixA : ∀ g ∈ A, g *ᵥ ψA = ψA) (hnA : ∑ a, ‖ψA a‖ ^ 2 = 1)
    (hAB : 2 * (hfA.toFinset.filter (fun g => g ∈ B)).card = hfA.toFinset.card)
    (hAC : 2 * (hfA.toFinset.filter (fun g => g ∈ C)).card = hfA.toFinset.card)
    (hBC : 2 * (hfB.toFinset.filter (fun g => g ∈ C)).card = hfB.toFinset.card)
    (hABcard : hfA.toFinset.card = hfB.toFinset.card)
    (hnoAB : ∀ g ∈ A, -g ∉ B) : ∀ x ∈ A, x ∈ C → x ∈ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, haA, haC, haB⟩ := hcon
  -- some `c ∈ B ∩ C` lies outside `A`
  obtain ⟨c, hcB, hcC, hcA⟩ : ∃ c ∈ B, c ∈ C ∧ c ∉ A := by
    by_contra h
    push Not at h
    have hsub : hfB.toFinset.filter (fun g => g ∈ C) ⊆ hfA.toFinset.filter (fun g => g ∈ C) := by
      intro g hg
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
      exact ⟨h g hg.1 hg.2, hg.2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have : a ∈ hfB.toFinset.filter (fun g => g ∈ C) := by
      rw [heq]
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨haA, haC⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at this
    exact haB this.1
  -- `c` commutes with all of `A`
  have hcomm : ∀ g ∈ A, g * c = c * g := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact (hB.2.2.2.1 x hxB c hcB).eq
    · have hax : a * x ∈ B := coset_two hA hB hfA hAB haA haB hx hxB
      have e : x = a * (a * x) := by rw [← mul_assoc, hA.sq haA, one_mul]
      rw [e]
      have h1 : a * c = c * a := (hC.2.2.2.1 a haC c hcC).eq
      have h2 : (a * x) * c = c * (a * x) := (hB.2.2.2.1 _ hax c hcB).eq
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hcm : c ≠ -1 := fun h => hB.2.2.2.2 (h ▸ hcB)
  rcases max_comm ψA A hA hfA hcardA hfixA hnA (hB.1 hcB) (hB.sq hcB) hcm hcomm with h | h
  · exact hcA h
  · exact hnoAB _ h (by rw [neg_neg]; exact hcB)


lemma dot_self_one (ψ : (Q → Bool) → ℂ) (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) : star ψ ⬝ᵥ ψ = 1 := by
  simp only [dotProduct, Pi.star_apply]
  have : ∀ x, star (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [this]
  rw [← Complex.ofReal_sum, hn, Complex.ofReal_one]

lemma dot_self_real (w : (Q → Bool) → ℂ) :
    star w ⬝ᵥ w = ((∑ x, Complex.normSq (w x) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

/-- The two-dimensional computation. -/
lemma two_dim (V : Submodule ℂ ((Q → Bool) → ℂ)) (hV : Module.finrank ℂ V = 2)
    (u v w : (Q → Bool) → ℂ) (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hu1 : star u ⬝ᵥ u = 1) (hv1 : star v ⬝ᵥ v = 1)
    (huv : Complex.normSq (star u ⬝ᵥ v) = 1 / 2) (huw : star u ⬝ᵥ w = 0) :
    Complex.normSq (star v ⬝ᵥ w) = (∑ x, Complex.normSq (w x)) / 2 := by
  set Wr := ∑ x, Complex.normSq (w x) with hWr
  have hW : star w ⬝ᵥ w = (Wr : ℂ) := dot_self_real w
  by_cases hw0 : w = 0
  · subst hw0
    simp [hWr]
  have hWne : star w ⬝ᵥ w ≠ 0 := vnorm_ne w hw0
  set α := star u ⬝ᵥ v with hα
  set β := (star w ⬝ᵥ v) / (star w ⬝ᵥ w) with hβ
  set r := v - α • u - β • w with hr
  have hwu : star w ⬝ᵥ u = 0 := by rw [dot_conj, huw, star_zero]
  have hur : star u ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hu1, huw,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
  have hwr : star w ⬝ᵥ r = 0 := by
    rw [hr, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hwu,
      smul_eq_mul, smul_eq_mul, mul_zero, sub_zero, hβ]
    field_simp
    ring
  have hrV : r ∈ V := by
    rw [hr]
    exact V.sub_mem (V.sub_mem hv (V.smul_mem _ hu)) (V.smul_mem _ hw)
  have hr0 : r = 0 := by
    by_contra hr0
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, dotProduct_zero] at hu1
      exact zero_ne_one hu1
    exact three_orth V hV u w r hu hw hrV hu0 hw0 hr0 huw hur hwr
  have hvdec : v = α • u + β • w := by
    have : v - α • u - β • w = 0 := hr0
    rw [sub_sub, sub_eq_zero] at this
    exact this
  -- `⟨v, w⟩ = conj β ⟨w, w⟩`
  have hvw : star v ⬝ᵥ w = star β * (Wr : ℂ) := by
    rw [hvdec, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      huw, hW, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
  -- `1 = |α|² + |β|² W`
  have hvv : star v ⬝ᵥ v = star α * α + star β * β * (Wr : ℂ) := by
    rw [hvdec]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hu1, huw, hwu, hW, smul_eq_mul]
    ring
  rw [hv1] at hvv
  have hre := congrArg Complex.re hvv
  simp only [Complex.one_re] at hre
  have e1 : (star α * α).re = Complex.normSq α := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have e2 : (star β * β * (Wr : ℂ)).re = Complex.normSq β * Wr := by
    rw [Complex.star_def, Complex.re_mul_ofReal]
    congr 1
    rw [mul_comm, Complex.mul_conj]
    simp
  rw [Complex.add_re, e1, e2] at hre
  have hα2 : Complex.normSq α = 1 / 2 := huv
  rw [hvw, Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
  have : Complex.normSq β * Wr = 1 / 2 := by linarith
  calc Complex.normSq β * (Wr * Wr) = (Complex.normSq β * Wr) * Wr := by ring
    _ = Wr / 2 := by rw [this]; ring



/-! ## Products of Pauli operators -/

/-- The word of the product of two single-qubit Paulis. -/
def mw (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

/-- The phase exponent of the product of two single-qubit Paulis. -/
def ph (a b : Fin 4) : ℕ :=
  ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]] a b

lemma pauli1_mul (a b : Fin 4) :
    pauli1 a * pauli1 b = (Complex.I ^ ph a b) • pauli1 (mw a b) := by
  fin_cases a <;> fin_cases b <;> ext x y <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply, mw, ph]

lemma pauli1_comm (a b : Fin 4) :
    pauli1 a * pauli1 b = pauli1 b * pauli1 a ∨ pauli1 a * pauli1 b = -(pauli1 b * pauli1 a) := by
  fin_cases a <;> fin_cases b <;>
  first
    | (left; ext x y; cases x <;> cases y <;>
        simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
          Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]; done)
    | (right; ext x y; cases x <;> cases y <;>
        simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
          Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]; done)

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma pauliOp_mul_pauliOp (P R : PauliWord Q) :
    pauliOp P * pauliOp R = (Complex.I ^ ((∑ q, ph (P q) (R q)) % 4)) •
      pauliOp (fun q => mw (P q) (R q)) := by
  rw [pauliOp, pauliOp, tensorOp_mul]
  simp only [pauli1_mul]
  rw [tensorOp_smul, Finset.prod_pow_eq_pow_sum, ← I_pow_mod]
  rfl

lemma pauliGroup_mul {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) :
    g * h ∈ pauliGroup Q := by
  obtain ⟨a, P, rfl⟩ := hg
  obtain ⟨b, R, rfl⟩ := hh
  rw [smul_mul_smul_comm, pauliOp_mul_pauliOp, smul_smul, ← pow_add, ← pow_add, I_pow_mod]
  exact ⟨⟨_, Nat.mod_lt _ (by norm_num)⟩, _, rfl⟩

lemma pauliGroup_smul_I {g : Op Q} (hg : g ∈ pauliGroup Q) (k : ℕ) :
    (Complex.I ^ k) • g ∈ pauliGroup Q := by
  obtain ⟨a, P, rfl⟩ := hg
  rw [smul_smul, ← pow_add, I_pow_mod]
  exact ⟨⟨_, Nat.mod_lt _ (by norm_num)⟩, _, rfl⟩

lemma tensorOp_comm_sign (V W : PauliWord Q) :
    pauliOp V * pauliOp W = pauliOp W * pauliOp V ∨
      pauliOp V * pauliOp W = -(pauliOp W * pauliOp V) := by
  classical
  have h : ∀ q, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧
      pauli1 (V q) * pauli1 (W q) = e • (pauli1 (W q) * pauli1 (V q)) := by
    intro q
    rcases pauli1_comm (V q) (W q) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  choose e he hmul using h
  have hprod : (∏ q, e q) = 1 ∨ (∏ q, e q) = -1 := by
    induction (Finset.univ : Finset Q) using Finset.induction_on with
    | empty => left; simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      rcases he x with h1 | h1 <;> rcases ih with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have key : pauliOp V * pauliOp W = (∏ q, e q) • (pauliOp W * pauliOp V) := by
    rw [pauliOp, pauliOp, tensorOp_mul, tensorOp_mul]
    simp only [hmul]
    rw [tensorOp_smul]
  rcases hprod with h | h
  · left; rw [key, h, one_smul]
  · right; rw [key, h, neg_one_smul]

lemma pauliGroup_comm {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) :
    g * h = h * g ∨ g * h = -(h * g) := by
  obtain ⟨a, P, rfl⟩ := hg
  obtain ⟨b, R, rfl⟩ := hh
  rcases tensorOp_comm_sign P R with h1 | h1
  · left
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, mul_comm (Complex.I ^ (a : ℕ))]
  · right
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, mul_comm (Complex.I ^ (a : ℕ)), smul_neg]


/-! ## Neighbours of a stabilizer state -/

lemma pauliOp_mem (W : PauliWord Q) : pauliOp W ∈ pauliGroup Q :=
  ⟨0, W, by simp⟩

lemma mulVec_ne_zero_of_sq {P : Op Q} (hP : P * P = 1) {v : (Q → Bool) → ℂ} (hv : v ≠ 0) :
    P *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => P *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

lemma op_ne_zero_of_sq {g : Op Q} (hg : g * g = 1) : g ≠ 0 := by
  intro h
  rw [h, zero_mul] at hg
  have := congrFun (congrFun hg (fun _ => false)) (fun _ => false)
  simp at this

lemma comm_all_fix (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (P : Op Q) (hcomm : ∀ g ∈ S, g * P = P * g) :
    P *ᵥ ψ = (star ψ ⬝ᵥ (P *ᵥ ψ)) • ψ := by
  have hPfix : ∀ g ∈ S, g *ᵥ (P *ᵥ ψ) = P *ᵥ ψ := by
    intro g hg
    rw [Matrix.mulVec_mulVec, hcomm g hg, ← Matrix.mulVec_mulVec, hfix g hg]
  have h1 := avgP_fix hS hf _ hPfix
  rw [avgP_apply_eq ψ S hS hf hcard hfix hn] at h1
  exact h1.symm

lemma exists_anti (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q)
    (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) :
    ∃ g₀ ∈ S, g₀ * pauliOp W = -(pauliOp W * g₀) := by
  by_contra h
  push Not at h
  have hcomm : ∀ g ∈ S, g * pauliOp W = pauliOp W * g := by
    intro g hg
    rcases pauliGroup_comm (hS.1 hg) (pauliOp_mem W) with h1 | h1
    · exact h1
    · exact absurd h1 (h g hg)
  have := comm_all_fix ψ S hS hf hcard hfix hn _ hcomm
  rw [horth, zero_smul] at this
  have hψ0 : ψ ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp at hn
  exact mulVec_ne_zero_of_sq (pauliOp_mul_self W) hψ0 this

lemma I_pow_star_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]


open scoped Classical in
lemma neighbor_stab (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q)
    (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ψ + (Complex.I ^ k) • (pauliOp W *ᵥ ψ))) := by
  set P := pauliOp W with hPdef
  have hP2 : P * P = 1 := pauliOp_mul_self W
  have hPH : Pᴴ = P := pauliOp_conjTranspose W
  have hψψ : star ψ ⬝ᵥ ψ = 1 := dot_self_one ψ hn
  have hPψψ : star (P *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = 1 := by
    rw [← dot_herm P hPH ψ (P *ᵥ ψ), Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec, hψψ]
  obtain ⟨g₀, hg₀S, hg₀a⟩ := exists_anti ψ S hS hf hcard hfix hn W horth
  set lam := Complex.I ^ k with hlam
  obtain ⟨h, hhS, ε, hhP, hlam2⟩ : ∃ h ∈ S, ∃ ε : ℂ, h * P = ε • (P * h) ∧ lam * lam * ε = 1 := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨1, hS.2.1, 1, by simp, ?_⟩
      rw [hlam, ← pow_add, show k + k = 4 * m by omega, pow_mul, Complex.I_pow_four, one_pow,
        one_mul]
    · refine ⟨g₀, hg₀S, -1, by rw [hg₀a, neg_one_smul], ?_⟩
      rw [hlam, ← pow_add, show k + k = 4 * m + 2 by omega, pow_add, pow_mul, Complex.I_pow_four,
        one_pow, one_mul, Complex.I_sq]
      ring
  have hh2 : h * h = 1 := hS.sq hhS
  set Q' := lam • (P * h) with hQ'
  have hQ'mem : Q' ∈ pauliGroup Q := pauliGroup_smul_I (pauliGroup_mul (pauliOp_mem W) (hS.1 hhS)) k
  have hQ'2 : Q' * Q' = 1 := by
    have e : P * h * (P * h) = ε • (1 : Op Q) := by
      calc P * h * (P * h) = P * (h * P) * h := by simp only [mul_assoc]
        _ = P * (ε • (P * h)) * h := by rw [hhP]
        _ = ε • (P * P * (h * h)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
        _ = ε • (1 : Op Q) := by rw [hP2, hh2, one_mul]
    rw [hQ', smul_mul_smul_comm, e, smul_smul, hlam2, one_smul]
  set v := ψ + lam • (P *ᵥ ψ) with hv
  have e1 : Q' *ᵥ ψ = lam • (P *ᵥ ψ) := by
    rw [hQ', Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hfix h hhS]
  have hQ'v : Q' *ᵥ v = v := by
    have e2 : Q' *ᵥ (P *ᵥ ψ) = (lam * ε) • ψ := by
      rw [hQ', Matrix.smul_mulVec, Matrix.mulVec_mulVec, mul_assoc, hhP, Matrix.mul_smul,
        ← mul_assoc, hP2, one_mul, Matrix.smul_mulVec, hfix h hhS, smul_smul]
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, e1, e2, smul_smul, add_comm]
    congr 1
    rw [show lam * (lam * ε) = lam * lam * ε by ring, hlam2, one_smul]
  set C : Set (Op Q) := {g | g ∈ S ∧ g * P = P * g} with hC
  have hCcomm : ∀ g ∈ C, g * Q' = Q' * g := by
    intro g hg
    have hgh : g * h = h * g := (hS.2.2.2.1 g hg.1 h hhS).eq
    rw [hQ', Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← mul_assoc, hg.2, mul_assoc, hgh, mul_assoc]
  have hCfix : ∀ g ∈ C, g *ᵥ v = v := by
    intro g hg
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, hfix g hg.1, Matrix.mulVec_mulVec, hg.2,
      ← Matrix.mulVec_mulVec, hfix g hg.1]
  have hv0 : v ≠ 0 := by
    intro h0
    have : star ψ ⬝ᵥ v = 1 := by
      rw [hv, dotProduct_add, dotProduct_smul, hψψ, horth, smul_zero, add_zero]
    rw [h0, dotProduct_zero] at this
    exact zero_ne_one this
  set S' : Set (Op Q) := C ∪ (fun g => Q' * g) '' C with hS'
  have hCmul : ∀ a ∈ C, ∀ b ∈ C, a * b ∈ C := by
    intro a ha b hb
    refine ⟨hS.2.2.1 _ ha.1 _ hb.1, ?_⟩
    rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc]
  have hCQ : ∀ a ∈ C, Commute a Q' := fun a ha => hCcomm a ha
  have hCC : ∀ a ∈ C, ∀ b ∈ C, Commute a b := fun a ha b hb => hS.2.2.2.1 a ha.1 b hb.1
  have hvv : star v ⬝ᵥ v = 2 := by
    rw [hv]
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hψψ, horth, hPψψ, hPP, smul_eq_mul]
    linear_combination I_pow_star_mul k
  have hcc : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    push_cast
    ring
  have hcardS : S'.ncard = 2 ^ Fintype.card Q := by
    set Sf := hf.toFinset with hSf
    set Cf := Sf.filter (fun g => g * P = P * g) with hCf
    set Df := Sf.filter (fun g => ¬ (g * P = P * g)) with hDf
    have hsum : Cf.card + Df.card = Sf.card := Finset.card_filter_add_card_filter_not (s := Sf) _
    have hSfc : Sf.card = 2 ^ Fintype.card Q := by
      rw [hSf, ← Set.ncard_eq_toFinset_card S hf, hcard]
    have hg₀2 : g₀ * g₀ = 1 := hS.sq hg₀S
    have hinj : Set.InjOn (fun g => g₀ * g) (↑Cf ∪ ↑Df) := by
      intro a _ b _ hab
      have := congrArg (fun M => g₀ * M) hab
      simp only [← mul_assoc, hg₀2, one_mul] at this
      exact this
    have hCD : Cf.card ≤ Df.card := by
      apply Finset.card_le_card_of_injOn (fun g => g₀ * g)
      · intro g hg
        simp only [hCf, hDf, Finset.coe_filter, Set.mem_setOf_eq, hSf,
          Set.Finite.mem_toFinset] at hg ⊢
        refine ⟨hS.2.2.1 _ hg₀S _ hg.1, ?_⟩
        intro heq
        have e : g₀ * g * P = -(P * (g₀ * g)) := by
          rw [mul_assoc, hg.2, ← mul_assoc, hg₀a, neg_mul, mul_assoc]
        rw [e] at heq
        have hX : P * (g₀ * g) = 0 := by
          have : (2 : ℂ) • (P * (g₀ * g)) = 0 := by
            rw [two_smul]
            nth_rewrite 1 [← heq]
            exact neg_add_cancel _
          exact (smul_eq_zero.mp this).resolve_left two_ne_zero
        have : g₀ * g = 0 := by rw [← one_mul (g₀ * g), ← hP2, mul_assoc, hX, mul_zero]
        exact op_ne_zero_of_sq (hS.sq (hS.2.2.1 _ hg₀S _ hg.1)) this
      · exact hinj.mono Set.subset_union_left
    have hDC : Df.card ≤ Cf.card := by
      apply Finset.card_le_card_of_injOn (fun g => g₀ * g)
      · intro g hg
        simp only [hCf, hDf, Finset.coe_filter, Set.mem_setOf_eq, hSf,
          Set.Finite.mem_toFinset] at hg ⊢
        refine ⟨hS.2.2.1 _ hg₀S _ hg.1, ?_⟩
        have hgP : g * P = -(P * g) :=
          (pauliGroup_comm (hS.1 hg.1) (pauliOp_mem W)).resolve_left hg.2
        rw [mul_assoc, hgP, mul_neg, ← mul_assoc, hg₀a, neg_mul, neg_neg, mul_assoc]
      · exact hinj.mono Set.subset_union_right
    have hS'eq : S' = ↑(Cf ∪ Cf.image (fun g => Q' * g)) := by
      ext x
      simp only [hS', hC, Set.mem_union, Set.mem_setOf_eq, Set.mem_image, Finset.coe_union,
        Finset.coe_image, Finset.coe_filter, hCf, hSf, Set.Finite.mem_toFinset]
    have hdisj : Disjoint Cf (Cf.image (fun g => Q' * g)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_image] at hb
      obtain ⟨b, hb, hab⟩ := hb
      simp only [hCf, hSf, Finset.mem_filter, Set.Finite.mem_toFinset] at ha hb
      have hQ'S : Q' ∈ S := by
        have : Q' = a * b := by rw [← hab, mul_assoc, hS.sq hb.1, mul_one]
        rw [this]
        exact hS.2.2.1 _ ha.1 _ hb.1
      have h1 : star ψ ⬝ᵥ (Q' *ᵥ ψ) = 1 := by rw [hfix _ hQ'S, hψψ]
      have h2 : star ψ ⬝ᵥ (Q' *ᵥ ψ) = 0 := by rw [e1, dotProduct_smul, horth, smul_zero]
      rw [h1] at h2
      exact one_ne_zero h2
    have himg : (Cf.image (fun g => Q' * g)).card = Cf.card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg (fun M => Q' * M) hab
      simp only [← mul_assoc, hQ'2, one_mul] at this
      exact this
    rw [hS'eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, himg]
    omega
  refine ⟨?_, S', ?_, Or.inl ⟨hS.2.1, by simp⟩, ?_, ?_, ?_, hcardS, ?_⟩
  · have hχχ : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) = 1 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hcc]
      norm_num
    rw [dot_self_real] at hχχ
    simp only [Complex.sq_norm]
    exact_mod_cast hχχ
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · exact hS.1 hg.1
    · exact pauliGroup_mul hQ'mem (hS.1 hg'.1)
  · rintro g (hg | ⟨g', hg', rfl⟩) h' (hh' | ⟨h'', hh'', rfl⟩)
    · exact Or.inl (hCmul g hg h' hh')
    · refine Or.inr ⟨g * h'', hCmul g hg h'' hh'', ?_⟩
      simp only
      rw [← mul_assoc, ← mul_assoc, (hCQ g hg).eq]
    · refine Or.inr ⟨g' * h', hCmul g' hg' h' hh', ?_⟩
      simp only
      rw [mul_assoc]
    · refine Or.inl ?_
      have : Q' * g' * (Q' * h'') = g' * h'' := by
        rw [mul_assoc, ← mul_assoc g', (hCQ g' hg').eq, mul_assoc, ← mul_assoc, hQ'2, one_mul]
      rw [this]
      exact hCmul g' hg' h'' hh''
  · rintro g (hg | ⟨g', hg', rfl⟩) h' (hh' | ⟨h'', hh'', rfl⟩)
    · exact hCC g hg h' hh'
    · exact (hCQ g hg).mul_right (hCC g hg h'' hh'')
    · exact ((hCQ h' hh').symm.mul_left (hCC g' hg' h' hh'))
    · exact ((Commute.refl Q').mul_right (hCQ h'' hh'').symm).mul_left
        ((hCQ g' hg').mul_right (hCC g' hg' h'' hh''))
  · rintro (h1 | ⟨g', hg', he⟩)
    · exact hS.2.2.2.2 h1.1
    · apply hv0
      have h1 : (Q' * g') *ᵥ v = v := by
        rw [← Matrix.mulVec_mulVec, hCfix g' hg', hQ'v]
      simp only at he
      rw [he, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      have : (2 : ℂ) • v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  · rintro g (hg | ⟨g', hg', rfl⟩)
    · rw [Matrix.mulVec_smul, hCfix g hg]
    · rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hCfix g' hg', hQ'v]


/-! ## Pauli twirl -/

lemma pauli1_twirl (x a b y : Bool) :
    ∑ c : Fin 4, pauli1 c x a * pauli1 c b y = if x = y ∧ a = b then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases x <;> cases a <;> cases b <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

lemma pauliOp_twirl (x a b y : Q → Bool) :
    ∑ W : PauliWord Q, pauliOp W x a * pauliOp W b y =
      if x = y ∧ a = b then (2 : ℂ) ^ Fintype.card Q else 0 := by
  simp only [pauliOp, tensorOp, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun q c => pauli1 c (x q) (a q) * pauli1 c (b q) (y q))]
  simp only [pauli1_twirl]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have : ∃ q, ¬ (x q = y q ∧ a q = b q) := by
      by_contra h'
      push Not at h'
      exact h ⟨funext fun q => (h' q).1, funext fun q => (h' q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma twirl_matrix (X : Op Q) :
    ∑ W : PauliWord Q, pauliOp W * X * pauliOp W =
      ((2 : ℂ) ^ Fintype.card Q * X.trace) • (1 : Op Q) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : ∀ W : PauliWord Q, ∑ b, (∑ a, pauliOp W x a * X a b) * pauliOp W b y =
      ∑ a, ∑ b, X a b * (pauliOp W x a * pauliOp W b y) := by
    intro W
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a, ∑ W : PauliWord Q, ∑ b, X a b * (pauliOp W x a * pauliOp W b y) =
      ∑ b, X a b * (if x = y ∧ a = b then (2 : ℂ) ^ Fintype.card Q else 0) := by
    intro a
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, pauliOp_twirl]
  simp only [h2]
  by_cases hxy : x = y
  · subst hxy
    simp only [true_and, if_true, Matrix.trace, Matrix.diag, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp [hxy]

lemma twirl_sum (φ ψ : (Q → Bool) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ W : PauliWord Q, Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) =
      (2 : ℝ) ^ Fintype.card Q := by
  set X := vecMulVec ψ (star ψ) with hX
  have key : ∀ W : PauliWord Q, ((Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) : ℝ) : ℂ) =
      star φ ⬝ᵥ ((pauliOp W * X * pauliOp W) *ᵥ φ) := by
    intro W
    have hPH := pauliOp_conjTranspose W
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, vecMulVec_mulVec, op_smul_eq_smul,
      Matrix.mulVec_smul, dotProduct_smul, dot_herm _ hPH ψ φ, dot_conj φ (pauliOp W *ᵥ ψ),
      Complex.normSq_eq_conj_mul_self, smul_eq_mul, Complex.star_def]
  have htr : X.trace = 1 := by
    rw [hX, Matrix.trace, ← hψ]
    simp only [Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h2 : ((∑ W : PauliWord Q, Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)) : ℝ) : ℂ) =
      (((2 : ℝ) ^ Fintype.card Q : ℝ) : ℂ) := by
    push_cast
    simp only [key]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, twirl_matrix, htr, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hφ, smul_eq_mul]
    ring
  exact_mod_cast h2


/-! ## The computational basis state and finiteness -/

/-- `Z`-type Pauli words. -/
def zw (b : Q → Bool) : PauliWord Q := fun q => if b q then 3 else 0

lemma pauliOp_zw_mul (b c : Q → Bool) :
    pauliOp (zw b) * pauliOp (zw c) = pauliOp (zw (fun q => xor (b q) (c q))) := by
  rw [pauliOp, pauliOp, pauliOp, tensorOp_mul]
  congr 1
  funext q
  simp only [zw]
  by_cases hb : b q <;> by_cases hc : c q <;> simp [hb, hc, pauli1_zero, pauli1_mul_self]

/-- The all-zeros basis state. -/
def e0 : (Q → Bool) → ℂ := fun x => if x = (fun _ => false) then 1 else 0

lemma pauliOp_zw_e0 (b : Q → Bool) : pauliOp (zw b) *ᵥ (e0 : (Q → Bool) → ℂ) = e0 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [pauliOp, tensorOp, Matrix.of_apply, zw]
  by_cases hx : x = fun _ => false
  · subst hx
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro q _
    by_cases hb : b q <;> simp [hb, pauli1, QAlgorithms.pauliZ]
  · rw [if_neg hx]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ false := by
      by_contra h
      push Not at h
      exact hx (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    have : x q = true := by simpa using hq
    by_cases hb : b q <;> simp [hb, this, pauli1, QAlgorithms.pauliZ]

lemma e0_stab : IsStabilizerState (e0 : (Q → Bool) → ℂ) := by
  classical
  have hzw0 : zw (fun _ : Q => false) = 0 := by
    funext q
    simp [zw]
  have hinj : Function.Injective (fun b : Q → Bool => pauliOp (zw b)) := by
    intro b c hbc
    simp only at hbc
    have h1 := trace_pauliOp_mul (zw b) (zw c)
    rw [← hbc, pauliOp_mul_self, trace_one_Q] at h1
    have h2 : zw b = zw c := by
      by_contra hne
      rw [if_neg hne] at h1
      exact pow_ne_zero _ two_ne_zero h1
    funext q
    have := congrFun h2 q
    simp only [zw] at this
    by_cases hb : b q <;> by_cases hc : c q <;> simp_all
  refine ⟨?_, Set.range (fun b : Q → Bool => pauliOp (zw b)), ?_, ⟨fun _ => false, ?_⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [e0]
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · rintro _ ⟨b, rfl⟩
    exact pauliOp_mem _
  · simp only [hzw0, pauliOp_zero]
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨_, (pauliOp_zw_mul b c).symm⟩
  · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    show pauliOp (zw b) * pauliOp (zw c) = pauliOp (zw c) * pauliOp (zw b)
    rw [pauliOp_zw_mul, pauliOp_zw_mul]
    congr 2
    funext q
    exact Bool.xor_comm _ _
  · rintro ⟨b, hb⟩
    have := congrFun (congrFun hb (fun _ => false)) (fun _ => false)
    simp only [pauliOp, tensorOp, Matrix.of_apply, zw, Matrix.neg_apply, Matrix.one_apply_eq] at this
    have h1 : ∏ q, pauli1 (if b q then 3 else 0) false false = 1 := by
      apply Finset.prod_eq_one
      intro q _
      by_cases hb : b q <;> simp [hb, pauli1, QAlgorithms.pauliZ]
    rw [h1] at this
    norm_num at this
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool]
  · rintro _ ⟨b, rfl⟩
    exact pauliOp_zw_e0 b

lemma stabProj_finite' : {X : Op Q | ∃ ψ, IsStabilizerState ψ ∧ X = proj ψ}.Finite := by
  classical
  let f : Set (Op Q) → Op Q := fun S => if h : S.Finite then avgP S h else 0
  apply ((pauliGroup_finite Q).finite_subsets.image f).subset
  rintro X ⟨ψ, ⟨hn, S, hs, h1, hm, hc, hneg, hcard, hfix⟩, rfl⟩
  have hG : SG S := ⟨hs, h1, hm, hc, hneg⟩
  refine ⟨S, hs, ?_⟩
  simp only [f, dif_pos hG.finite]
  exact (proj_eq_avgP ψ S hG hG.finite hcard hfix hn).symm

/-- Either `⟨ψ|P|ψ⟩ = 0`, or `Pψ = μψ` with `|μ| = 1`. -/
lemma pauli_dichotomy (ψ : (Q → Bool) → ℂ) (S : Set (Op Q)) (hS : SG S) (hf : S.Finite)
    (hcard : S.ncard = 2 ^ Fintype.card Q) (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ)
    (hn : ∑ a, ‖ψ a‖ ^ 2 = 1) (W : PauliWord Q) :
    star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0 ∨
      (pauliOp W *ᵥ ψ = (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) • ψ ∧
        Complex.normSq (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) = 1) := by
  have hψψ : star ψ ⬝ᵥ ψ = 1 := dot_self_one ψ hn
  have hPH := pauliOp_conjTranspose W
  by_cases hanti : ∃ g ∈ S, g * pauliOp W = -(pauliOp W * g)
  · left
    obtain ⟨g, hg, hga⟩ := hanti
    have h1 : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = -(star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) := by
      calc star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = star (g *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ (g *ᵥ ψ)) := by
            rw [hfix g hg]
        _ = star ψ ⬝ᵥ (g *ᵥ (pauliOp W *ᵥ (g *ᵥ ψ))) := by rw [dot_herm g (hS.herm hg)]
        _ = star ψ ⬝ᵥ ((g * pauliOp W * g) *ᵥ ψ) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = -(star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) := by
            rw [hga, neg_mul, mul_assoc, hS.sq hg, mul_one, Matrix.neg_mulVec, dotProduct_neg]
    have : (2 : ℂ) * (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · right
    push Not at hanti
    have hcomm : ∀ g ∈ S, g * pauliOp W = pauliOp W * g := by
      intro g hg
      exact (pauliGroup_comm (hS.1 hg) (pauliOp_mem W)).resolve_right (hanti g hg)
    have hμ := comm_all_fix ψ S hS hf hcard hfix hn _ hcomm
    refine ⟨hμ, ?_⟩
    have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
      rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
        Matrix.one_mulVec, hψψ]
    set μ := star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)
    rw [hμ, star_smul, smul_dotProduct, dotProduct_smul, hψψ, smul_eq_mul, smul_eq_mul,
      mul_one] at hPP
    have : ((Complex.normSq μ : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hPP]
    exact_mod_cast this


/-! ## Overlap computations for neighbours -/

lemma ovl_proj_comm (a b : (Q → Bool) → ℂ) : ovl (proj a) (proj b) = ovl (proj b) (proj a) := by
  rw [ovl_proj, ovl_proj, dot_conj a b, Complex.star_def, Complex.normSq_conj]

lemma proj_eq_of_full (φ ψ : (Q → Bool) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) (hψ : star ψ ⬝ᵥ ψ = 1)
    (h1 : Complex.normSq (star ψ ⬝ᵥ φ) = 1) : proj φ = proj ψ := by
  set α := star ψ ⬝ᵥ φ with hα
  have hαα : star α * α = 1 := by
    have : ((Complex.normSq α : ℝ) : ℂ) = 1 := by rw [h1]; simp
    rw [Complex.normSq_eq_conj_mul_self] at this
    rw [Complex.star_def]
    exact this
  have hφψ : star φ ⬝ᵥ ψ = star α := by rw [hα, dot_conj]
  set r := φ - α • ψ with hr
  have hrr : star r ⬝ᵥ r = 0 := by
    rw [hr]
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hφ, hψ, hφψ, smul_eq_mul]
    rw [← hα]
    linear_combination (1 - star α * α) * 0 + hαα * 0 - hαα + hαα * 0
  have hr0 : r = 0 := by
    by_contra h
    exact vnorm_ne r h hrr
  have hφeq : φ = α • ψ := by
    have : φ - α • ψ = 0 := hr0
    exact sub_eq_zero.mp this
  rw [hφeq]
  ext x y
  simp only [proj, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_smul, Pi.star_apply]
  calc α * ψ x * (star α * star (ψ y)) = (star α * α) * (ψ x * star (ψ y)) := by ring
    _ = ψ x * star (ψ y) := by rw [hαα, one_mul]

section nb
variable (ψ : (Q → Bool) → ℂ) (W : PauliWord Q)

/-- The neighbour `(ψ + i^k Pψ)/√2`. -/
noncomputable def nbr (k : ℕ) : (Q → Bool) → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ψ + (Complex.I ^ k) • (pauliOp W *ᵥ ψ))

lemma csq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma normSq_c : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  have h := csq
  rw [Complex.star_def] at h
  have : ((Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, h]
    push_cast
    ring
  exact_mod_cast this

variable {ψ W}

lemma nbr_ovl_base (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj ψ) (proj (nbr ψ W k)) = 1 / 2 := by
  rw [ovl_proj, nbr, dotProduct_smul, dotProduct_add, dotProduct_smul, hψ, horth, smul_zero,
    add_zero, smul_eq_mul, mul_one, normSq_c]

lemma nbr_ovl_pair (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj (nbr ψ W k)) (proj (nbr ψ W (k + 1))) = 1 / 2 := by
  have hPH := pauliOp_conjTranspose W
  have hPψψ : star (pauliOp W *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
    rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
      Matrix.one_mulVec, hψ]
  have e : star (nbr ψ W k) ⬝ᵥ nbr ψ W (k + 1) =
      (1 / 2 : ℂ) * (1 + Complex.I) := by
    simp only [nbr, star_smul, smul_dotProduct, dotProduct_smul, star_add, add_dotProduct,
      dotProduct_add, hψ, horth, hPψψ, hPP, smul_eq_mul]
    have hk : star (Complex.I ^ k) * Complex.I ^ (k + 1) = Complex.I := by
      rw [pow_succ, ← mul_assoc, I_pow_star_mul, one_mul]
    rw [mul_comm (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) _] 
    linear_combination (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * hk +
      (1 + Complex.I) * (by rw [mul_comm]; exact csq :
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2)
  rw [ovl_proj, e, Complex.normSq_mul]
  simp [Complex.normSq_apply]
  norm_num

lemma nbr_F (φ : (Q → Bool) → ℂ) (k : ℕ) :
    Complex.normSq (star φ ⬝ᵥ nbr ψ W k) =
      (Complex.normSq (star φ ⬝ᵥ ψ) + Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ))) / 2 +
        (Complex.I ^ k * (star (star φ ⬝ᵥ ψ) * (star φ ⬝ᵥ (pauliOp W *ᵥ ψ)))).re := by
  set a := star φ ⬝ᵥ ψ
  set b := star φ ⬝ᵥ (pauliOp W *ᵥ ψ)
  have e : star φ ⬝ᵥ nbr ψ W k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (a + Complex.I ^ k * b) := by
    simp only [nbr, dotProduct_smul, dotProduct_add, smul_eq_mul]
    rfl
  rw [e, Complex.normSq_mul, normSq_c, Complex.normSq_add, Complex.normSq_mul]
  have hI : Complex.normSq (Complex.I ^ k) = 1 := by
    rw [map_pow, Complex.normSq_I, one_pow]
  rw [hI, one_mul]
  have hre : (a * (starRingEnd ℂ) (Complex.I ^ k * b)).re =
      (Complex.I ^ k * (star a * b)).re := by
    rw [← Complex.conj_re]
    congr 1
    simp only [map_mul, Complex.conj_conj, Complex.star_def]
    ring
  rw [hre]
  ring

lemma nbr_ovl_flip (hψ : star ψ ⬝ᵥ ψ = 1) (horth : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = 0) (k : ℕ) :
    ovl (proj (pauliOp W *ᵥ ψ)) (proj (nbr ψ W k)) = 1 / 2 := by
  have hPH := pauliOp_conjTranspose W
  have hPψψ : star (pauliOp W *ᵥ ψ) ⬝ᵥ ψ = 0 := by rw [dot_conj, horth, star_zero]
  have hPP : star (pauliOp W *ᵥ ψ) ⬝ᵥ (pauliOp W *ᵥ ψ) = 1 := by
    rw [← dot_herm _ hPH ψ (pauliOp W *ᵥ ψ), Matrix.mulVec_mulVec, pauliOp_mul_self,
      Matrix.one_mulVec, hψ]
  rw [ovl_proj, nbr, dotProduct_smul, dotProduct_add, dotProduct_smul, hPψψ, hPP, smul_eq_mul,
    smul_eq_mul, mul_one, zero_add, Complex.normSq_mul, normSq_c, map_pow, Complex.normSq_I,
    one_pow, mul_one]

lemma nbr_four (k : ℕ) : nbr ψ W (k + 4) = nbr ψ W k := by
  simp only [nbr, pow_add, Complex.I_pow_four, mul_one]

end nb


end ovlsec

/-! ## Part (3): pure magic states are detected -/

lemma part3 {n : ℕ} (φ : Ket n) (hφ : IsUnitKet φ) (hns : proj φ ∉ STAB) :
    TriangleDetected (proj φ) := by
  classical
  have hφφ : star φ ⬝ᵥ φ = 1 := dot_self_one φ hφ
  obtain ⟨X₁, ⟨ψ₁, hψ₁, rfl⟩, hmax⟩ := Set.exists_max_image
    {X : Op (Fin n) | ∃ ψ, IsStabilizerState ψ ∧ X = proj ψ} (fun X => ovl (proj φ) X)
    stabProj_finite' ⟨proj e0, e0, e0_stab, rfl⟩
  have hmax' : ∀ χ, IsStabilizerState χ →
      Complex.normSq (star φ ⬝ᵥ χ) ≤ Complex.normSq (star φ ⬝ᵥ ψ₁) := by
    intro χ hχ
    have := hmax (proj χ) ⟨χ, hχ, rfl⟩
    simp only [ovl_proj] at this
    exact this
  have hψ₁' := hψ₁
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := hψ₁'
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hf1 := hG1.finite
  have hψψ : star ψ₁ ⬝ᵥ ψ₁ = 1 := dot_self_one ψ₁ hn1
  obtain ⟨W, horth, hb⟩ : ∃ W : PauliWord (Fin n), star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁) = 0 ∧
      star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    set A := Complex.normSq (star φ ⬝ᵥ ψ₁) with hAdef
    have hterm : ∀ W : PauliWord (Fin n), Complex.normSq (star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) =
        A * Complex.normSq (star ψ₁ ⬝ᵥ (pauliOp W *ᵥ ψ₁)) := by
      intro W
      rcases pauli_dichotomy ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W with h0 | ⟨hμ, hμ1⟩
      · rw [hcon W h0, h0]
        simp
      · rw [hμ1, mul_one, hμ, dotProduct_smul, smul_eq_mul, Complex.normSq_mul, hμ1, one_mul]
    have h1 := twirl_sum φ ψ₁ hφφ hψψ
    have h2 := twirl_sum ψ₁ ψ₁ hψψ hψψ
    simp only [hterm] at h1
    rw [← Finset.mul_sum, h2] at h1
    have hA : A = 1 := by
      have h2pos : (0 : ℝ) < 2 ^ Fintype.card (Fin n) := by positivity
      have : (A - 1) * 2 ^ Fintype.card (Fin n) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    apply hns
    have := proj_eq_of_full φ ψ₁ hφφ hψψ (by
      rw [dot_conj, Complex.star_def, Complex.normSq_conj]
      exact hA)
    rw [this]
    exact subset_convexHull ℝ _ ⟨ψ₁, hψ₁, rfl⟩
  set a := star φ ⬝ᵥ ψ₁ with ha
  set b := star φ ⬝ᵥ (pauliOp W *ᵥ ψ₁) with hbdef
  set z := star a * b with hz
  have hstab : ∀ k, IsStabilizerState (nbr ψ₁ W k) := fun k =>
    neighbor_stab ψ₁ S₁ hG1 hf1 hcard1 hfix1 hn1 W horth k
  have hF : ∀ k, Complex.normSq (star φ ⬝ᵥ nbr ψ₁ W k) =
      (Complex.normSq a + Complex.normSq b) / 2 + (Complex.I ^ k * z).re := fun k => nbr_F φ k
  have hle : ∀ k, (Complex.normSq a + Complex.normSq b) / 2 + (Complex.I ^ k * z).re ≤
      Complex.normSq a := fun k => (hF k) ▸ hmax' _ (hstab k)
  have hz0 : (Complex.I ^ 0 * z).re = z.re := by simp
  have hz1 : (Complex.I ^ 1 * z).re = -z.im := by simp
  have hz2 : (Complex.I ^ 2 * z).re = -z.re := by simp
  have hz3 : (Complex.I ^ 3 * z).re = z.im := by
    rw [pow_succ, Complex.I_sq]
    simp
  have hz4 : (Complex.I ^ 4 * z).re = z.re := by
    rw [Complex.I_pow_four]
    simp
  have hzn : z.re * z.re + z.im * z.im = Complex.normSq a * Complex.normSq b := by
    rw [← Complex.normSq_apply, hz, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  have hB : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb
  have key : |z.re| + |z.im| > Complex.normSq b := by
    have h0 := hle 0
    have h1 := hle 1
    have h2 := hle 2
    have h3 := hle 3
    rw [hz0] at h0
    rw [hz1] at h1
    rw [hz2] at h2
    rw [hz3] at h3
    set x := z.re
    set y := z.im
    set A := Complex.normSq a
    set B := Complex.normSq b
    have hs : A ≥ B + (|x| + |y|) := by
      rcases abs_cases x with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;> rcases abs_cases y with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
        rw [hx1, hy1] <;> linarith
    have hsq : (|x| + |y|) * (|x| + |y|) ≥ x * x + y * y := by
      have h1 : |x| * |x| = x * x := by rw [← abs_mul, abs_mul_self]
      have h2 : |y| * |y| = y * y := by rw [← abs_mul, abs_mul_self]
      nlinarith [abs_nonneg x, abs_nonneg y]
    by_contra hcon
    push Not at hcon
    have hs0 : 0 ≤ |x| + |y| := by positivity
    nlinarith
  rcases le_or_gt 0 z.re with hx | hx <;> rcases le_or_gt 0 z.im with hy | hy
  · refine ⟨ψ₁, nbr ψ₁ W 1, nbr ψ₁ W (1 + 1), ⟨hψ₁, hstab 1, hstab (1 + 1),
      nbr_ovl_base hψψ horth 1, nbr_ovl_pair hψψ horth 1, nbr_ovl_base hψψ horth (1 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz1, show 1 + 1 = 2 by rfl, hz2]
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 2, nbr ψ₁ W (2 + 1), ⟨hψ₁, hstab 2, hstab (2 + 1),
      nbr_ovl_base hψψ horth 2, nbr_ovl_pair hψψ horth 2, nbr_ovl_base hψψ horth (2 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz2, show 2 + 1 = 3 by rfl, hz3]
    rw [abs_of_nonneg hx, abs_of_neg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 0, nbr ψ₁ W (0 + 1), ⟨hψ₁, hstab 0, hstab (0 + 1),
      nbr_ovl_base hψψ horth 0, nbr_ovl_pair hψψ horth 0, nbr_ovl_base hψψ horth (0 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz0, show 0 + 1 = 1 by rfl, hz1]
    rw [abs_of_neg hx, abs_of_nonneg hy] at key
    linarith
  · refine ⟨ψ₁, nbr ψ₁ W 3, nbr ψ₁ W (3 + 1), ⟨hψ₁, hstab 3, hstab (3 + 1),
      nbr_ovl_base hψψ horth 3, nbr_ovl_pair hψψ horth 3, nbr_ovl_base hψψ horth (3 + 1)⟩, ?_⟩
    simp only [ovl_proj]
    rw [hF, hF, hz3, show 3 + 1 = 4 by rfl, hz4]
    rw [abs_of_neg hx, abs_of_neg hy] at key
    linarith

open scoped Classical in
lemma lem1 {n : ℕ} (ψ₁ ψ₂ φ : Ket n) (h₁ : IsStabilizerState ψ₁)
    (h₂ : IsStabilizerState ψ₂) (hφ : IsStabilizerState φ)
    (h12 : ovl (proj ψ₁) (proj ψ₂) = 1 / 2)
    (h1φ : ovl (proj ψ₁) (proj φ) ≠ 0) (h2φ : ovl (proj ψ₂) (proj φ) ≠ 0) :
    ovl (proj ψ₁) (proj φ) / ovl (proj ψ₂) (proj φ) ∈ ({1 / 2, 1, 2} : Set ℝ) := by
  obtain ⟨hn1, S₁, hs1, h11, hm1, hc1, hneg1, hcard1, hfix1⟩ := h₁
  obtain ⟨hn2, S₂, hs2, h12', hm2, hc2, hneg2, hcard2, hfix2⟩ := h₂
  obtain ⟨hnT, T, hsT, h1T, hmT, hcT, hnegT, hcardT, hfixT⟩ := hφ
  have hG1 : SG S₁ := ⟨hs1, h11, hm1, hc1, hneg1⟩
  have hG2 : SG S₂ := ⟨hs2, h12', hm2, hc2, hneg2⟩
  have hGT : SG T := ⟨hsT, h1T, hmT, hcT, hnegT⟩
  have hf1 := hG1.finite
  have hf2 := hG2.finite
  have hfT := hGT.finite
  have hov12 := ovl_formula ψ₁ ψ₂ S₁ S₂ hG1 hG2 hf1 hf2 hcard1 hcard2 hfix1 hfix2 hn1 hn2
  have hov1 := ovl_formula ψ₁ φ S₁ T hG1 hGT hf1 hfT hcard1 hcardT hfix1 hfixT hn1 hnT
  have hov2 := ovl_formula ψ₂ φ S₂ T hG2 hGT hf2 hfT hcard2 hcardT hfix2 hfixT hn2 hnT
  have hne12 : ovl (proj ψ₁) (proj ψ₂) ≠ 0 := by rw [h12]; norm_num
  have hz : ∀ (ψ χ : Ket n) (A B : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      (∀ g ∈ A, g *ᵥ ψ = ψ) → (∀ g ∈ B, g *ᵥ χ = χ) → ovl (proj ψ) (proj χ) ≠ 0 →
      (hfA.toFinset.filter (fun g => -g ∈ B)).card = 0 := by
    intro ψ χ A B hA hfA hfa hfb hne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg
    exact neg_not_mem ψ χ A B hA hfa hfb hne g ((Set.Finite.mem_toFinset hfA).mp hg)
  rw [hz ψ₁ ψ₂ S₁ S₂ hG1 hf1 hfix1 hfix2 hne12, Nat.cast_zero, sub_zero] at hov12
  rw [hz ψ₁ φ S₁ T hG1 hf1 hfix1 hfixT h1φ, Nat.cast_zero, sub_zero] at hov1
  rw [hz ψ₂ φ S₂ T hG2 hf2 hfix2 hfixT h2φ, Nat.cast_zero, sub_zero] at hov2
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcS1 : hf1.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₁ hf1, hcard1, hN]
  have hcS2 : hf2.toFinset.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card S₂ hf2, hcard2, hN]
  have hB : 2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card = hf1.toFinset.card := by
    rw [h12, hN] at hov12
    have h2 : ((2 * (hf1.toFinset.filter (fun g => g ∈ S₂)).card : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov12
      linarith
    rw [hcS1]
    exact_mod_cast h2
  have hsame : (hf2.toFinset.filter (fun g => g ∈ S₁)) = (hf1.toFinset.filter (fun g => g ∈ S₂)) := by
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    tauto
  have hB' : 2 * (hf2.toFinset.filter (fun g => g ∈ S₁)).card = hf2.toFinset.card := by
    rw [hsame, hB, hcS1, hcS2]
  have hx := index_two hG1 hG2 hGT hf1 hB
  have hy := index_two hG2 hG1 hGT hf2 hB'
  have hsub1 : (hf1.toFinset.filter (fun g => g ∈ S₂ ∧ g ∈ T)).card ≤
      (hf2.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hsub2 : (hf2.toFinset.filter (fun g => g ∈ S₁ ∧ g ∈ T)).card ≤
      (hf1.toFinset.filter (fun g => g ∈ T)).card := by
    apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg ⊢
    exact ⟨hg.2.1, hg.2.2⟩
  have hpow : ∀ (A : Set (Op (Fin n))) (hA : SG A) (hfA : A.Finite),
      ∃ j : ℕ, (hfA.toFinset.filter (fun g => g ∈ T)).card = 2 ^ j := by
    intro A hA hfA
    obtain ⟨j, hj⟩ := card_pow_two (inter_SG hA hGT) (hfA.inter_of_left T)
    refine ⟨j, ?_⟩
    rw [← hj]
    congr 1
    ext g
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  obtain ⟨a, ha⟩ := hpow S₁ hG1 hf1
  obtain ⟨b, hb⟩ := hpow S₂ hG2 hf2
  rw [ha] at hov1 hx hsub2
  rw [hb] at hov2 hy hsub1
  have hab1 : 2 ^ a ≤ 2 ^ (b + 1) := by rw [pow_succ]; omega
  have hab2 : 2 ^ b ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
  have hle1 : a ≤ b + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab1
  have hle2 : b ≤ a + 1 := (Nat.pow_le_pow_iff_right (by norm_num)).mp hab2
  rw [hov1, hov2]
  have h2n : (2 : ℝ) ^ Fintype.card (Fin n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : ((2 ^ a : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n) /
      (((2 ^ b : ℕ) : ℝ) / (2 : ℝ) ^ Fintype.card (Fin n)) = (2 : ℝ) ^ a / (2 : ℝ) ^ b := by
    push_cast
    field_simp
  rw [e]
  rcases (show a = b + 1 ∨ a = b ∨ b = a + 1 by omega) with h | h | h
  · subst h
    right; right
    rw [pow_succ]
    field_simp
    exact Set.mem_singleton _
  · subst h
    right; left
    field_simp
  · subst h
    left
    rw [pow_succ]
    field_simp

open scoped Classical in
lemma lem2 {n : ℕ} (ψ : Fin 3 → Ket n) (φ : Ket n)
    (hψ : ∀ i, IsStabilizerState (ψ i)) (hφ : IsStabilizerState φ)
    (hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : ovl (proj (ψ i)) (proj φ) = 0) :
    ovl (proj (ψ j)) (proj φ) = ovl (proj (ψ k)) (proj φ) := by
  choose hn S hsub h1 hmul hcomm hneg hcard hfix using hψ
  have hG : ∀ a, SG (S a) := fun a => ⟨hsub a, h1 a, hmul a, hcomm a, hneg a⟩
  have hf : ∀ a, (S a).Finite := fun a => (hG a).finite
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hno : ∀ a b, a ≠ b → ∀ g ∈ S a, -g ∉ S b := fun a b hab =>
    neg_not_mem (ψ a) (ψ b) (S a) (S b) (hG a) (hfix a) (hfix b) (by rw [hnn a b hab]; norm_num)
  have hcardf : ∀ a, (hf a).toFinset.card = 2 ^ n := by
    intro a
    rw [← Set.ncard_eq_toFinset_card (S a) (hf a), hcard a, hN]
  have hpair : ∀ a b, a ≠ b →
      2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card = (hf a).toFinset.card := by
    intro a b hab
    have hov := ovl_formula (ψ a) (ψ b) (S a) (S b) (hG a) (hG b) (hf a) (hf b) (hcard a)
      (hcard b) (hfix a) (hfix b) (hn a) (hn b)
    have hz : ((hf a).toFinset.filter (fun g => -g ∈ S b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      exact hno a b hab g ((Set.Finite.mem_toFinset (hf a)).mp hg)
    rw [hz, Nat.cast_zero, sub_zero, hnn a b hab, hN] at hov
    have h2 : ((2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card : ℕ) : ℝ) =
        ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov
      linarith
    rw [hcardf a]
    exact_mod_cast h2
  -- `S j ∩ S k ⊆ S i`
  have hGsub : ∀ x ∈ S j, x ∈ S k → x ∈ S i :=
    inter_sub (ψ j) (ψ i) (hG j) (hG i) (hG k) (hf j) (hf i) (hcard j) (hfix j) (hn j)
      (hpair j i hij.symm) (hpair j k hjk) (hpair i k hik) (by rw [hcardf, hcardf])
      (hno j i hij.symm)
  -- the two-dimensional space fixed by `S j ∩ S k`
  set G := S j ∩ S k with hGdef
  have hGSG : SG G := inter_SG (hG j) (hG k)
  have hfG : G.Finite := (hf j).inter_of_left (S k)
  have hGcard : 2 * hfG.toFinset.card = 2 ^ n := by
    have e : hfG.toFinset = (hf j).toFinset.filter (fun g => g ∈ S k) := by
      ext g
      simp only [hGdef, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
    rw [e, hpair j k hjk, hcardf]
  set P := avgP G hfG with hP
  set V := LinearMap.range (Matrix.toLin' P) with hV
  have hVdim : Module.finrank ℂ V = 2 := by
    have h := avgP_finrank hGSG hfG
    rw [hN] at h
    have hc : (hfG.toFinset.card : ℂ) ≠ 0 := card_ne_zero_of_SG hGSG hfG
    have h2 : (Module.finrank ℂ V : ℂ) * (hfG.toFinset.card : ℂ) = (2 : ℂ) ^ n := by
      rw [h]
      field_simp
    have h3 : Module.finrank ℂ V * hfG.toFinset.card = 2 ^ n := by exact_mod_cast h2
    have h4 : 0 < hfG.toFinset.card := by
      rcases Nat.eq_zero_or_pos hfG.toFinset.card with h0 | h0
      · exfalso
        apply hc
        rw [h0]
        simp
      · exact h0
    nlinarith
  have hmem : ∀ a, (∀ g ∈ G, g *ᵥ ψ a = ψ a) → ψ a ∈ V := by
    intro a ha
    exact ⟨ψ a, by rw [Matrix.toLin'_apply, avgP_fix hGSG hfG (ψ a) ha]⟩
  have hiV : ψ i ∈ V := hmem i (fun g hg => hfix i g (hGsub g hg.1 hg.2))
  have hjV : ψ j ∈ V := hmem j (fun g hg => hfix j g hg.1)
  have hkV : ψ k ∈ V := hmem k (fun g hg => hfix k g hg.2)
  have hPherm : Pᴴ = P := avgP_herm hGSG hfG
  set w := P *ᵥ φ with hw
  have hwV : w ∈ V := ⟨φ, by rw [Matrix.toLin'_apply]⟩
  have hfixG : ∀ a, ψ a ∈ V → P *ᵥ ψ a = ψ a := by
    intro a ha
    obtain ⟨v, hv⟩ := ha
    rw [Matrix.toLin'_apply] at hv
    rw [← hv, Matrix.mulVec_mulVec, avgP_idem hGSG hfG]
  have hdot : ∀ a, ψ a ∈ V → star (ψ a) ⬝ᵥ w = star (ψ a) ⬝ᵥ φ := by
    intro a ha
    rw [hw, dot_herm P hPherm, hfixG a ha]
  have hiw : star (ψ i) ⬝ᵥ w = 0 := by
    rw [hdot i hiV]
    rw [ovl_proj] at h0
    exact Complex.normSq_eq_zero.mp h0
  have key : ∀ a, a ≠ i → ψ a ∈ V →
      ovl (proj (ψ a)) (proj φ) = (∑ x, Complex.normSq (w x)) / 2 := by
    intro a ha haV
    rw [ovl_proj, ← hdot a haV]
    have huv : Complex.normSq (star (ψ i) ⬝ᵥ ψ a) = 1 / 2 := by
      rw [← ovl_proj]
      exact hnn i a (Ne.symm ha)
    exact two_dim V hVdim (ψ i) (ψ a) w hiV haV hwV (dot_self_one _ (hn i))
      (dot_self_one _ (hn a)) huv hiw
  rw [key j hij.symm hjV, key k hik.symm hkV]

lemma triangle_ineq_pure {n : ℕ} (ψ₁ ψ₂ ψ₃ : Ket n) (hT : IsNNTriple ψ₁ ψ₂ ψ₃) (φ : Ket n)
    (hφ : IsStabilizerState φ) :
    ovl (proj φ) (proj ψ₁) ≤ ovl (proj φ) (proj ψ₂) + ovl (proj φ) (proj ψ₃) := by
  obtain ⟨h1, h2, h3, h12, h23, h13⟩ := hT
  rw [ovl_proj_comm φ ψ₁, ovl_proj_comm φ ψ₂, ovl_proj_comm φ ψ₃]
  have hnn0 : ∀ a b : (Fin n → Bool) → ℂ, 0 ≤ ovl (proj a) (proj b) := by
    intro a b
    rw [ovl_proj]
    exact Complex.normSq_nonneg _
  set ψ : Fin 3 → Ket n := ![ψ₁, ψ₂, ψ₃] with hψdef
  have hψs : ∀ i, IsStabilizerState (ψ i) := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      first
        | exact absurd rfl hij
        | exact h12
        | exact h23
        | exact h13
        | (rw [ovl_proj_comm]; exact h12)
        | (rw [ovl_proj_comm]; exact h23)
        | (rw [ovl_proj_comm]; exact h13)
  by_cases hF1 : ovl (proj ψ₁) (proj φ) = 0
  · rw [hF1]
    exact add_nonneg (hnn0 _ _) (hnn0 _ _)
  by_cases hF2 : ovl (proj ψ₂) (proj φ) = 0
  · have := lem2 ψ φ hψs hφ hnn 1 0 2 (by decide) (by decide) (by decide) hF2
    simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [hF2, this, zero_add]
  by_cases hF3 : ovl (proj ψ₃) (proj φ) = 0
  · have := lem2 ψ φ hψs hφ hnn 2 0 1 (by decide) (by decide) (by decide) hF3
    simp only [hψdef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [hF3, this, add_zero]
  have r2 := lem1 ψ₁ ψ₂ φ h1 h2 hφ h12 hF1 hF2
  have r3 := lem1 ψ₁ ψ₃ φ h1 h3 hφ h13 hF1 hF3
  have p2 : 0 < ovl (proj ψ₂) (proj φ) := lt_of_le_of_ne (hnn0 _ _) (Ne.symm hF2)
  have p3 : 0 < ovl (proj ψ₃) (proj φ) := lt_of_le_of_ne (hnn0 _ _) (Ne.symm hF3)
  have b2 : ovl (proj ψ₁) (proj φ) ≤ 2 * ovl (proj ψ₂) (proj φ) := by
    rcases r2 with h | h | h <;> (try simp only [Set.mem_singleton_iff] at h) <;>
      rw [div_eq_iff p2.ne'] at h <;> linarith
  have b3 : ovl (proj ψ₁) (proj φ) ≤ 2 * ovl (proj ψ₃) (proj φ) := by
    rcases r3 with h | h | h <;> (try simp only [Set.mem_singleton_iff] at h) <;>
      rw [div_eq_iff p3.ne'] at h <;> linarith
  linarith

lemma ovl_smul_add {n : ℕ} (a b : ℝ) (ρ₁ ρ₂ X : Mat n) :
    ovl (a • ρ₁ + b • ρ₂) X = a * ovl ρ₁ X + b * ovl ρ₂ X := by
  simp only [ovl, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]

lemma part1 {n : ℕ} (ρ : Mat n) (hdet : TriangleDetected ρ) : ρ ∉ STAB := by
  intro hρ
  obtain ⟨ψ₁, ψ₂, ψ₃, hT, hgt⟩ := hdet
  have hsub : STAB ⊆ {ρ : Mat n | ovl ρ (proj ψ₁) ≤ ovl ρ (proj ψ₂) + ovl ρ (proj ψ₃)} := by
    apply convexHull_min
    · rintro _ ⟨φ, hφ, rfl⟩
      exact triangle_ineq_pure ψ₁ ψ₂ ψ₃ hT φ hφ
    · intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
      simp only [Set.mem_setOf_eq] at h₁ h₂ ⊢
      rw [ovl_smul_add, ovl_smul_add, ovl_smul_add]
      nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have := hsub hρ
  simp only [Set.mem_setOf_eq] at this
  linarith

/-! ## Part (2): single-qubit states -/

lemma pauli_image_stab {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ)
    (hψ : IsStabilizerState ψ) (W : PauliWord Q) : IsStabilizerState (pauliOp W *ᵥ ψ) := by
  obtain ⟨hn, S, hs, h1, hm, hc, hneg, hcard, hfix⟩ := hψ
  have hG : SG S := ⟨hs, h1, hm, hc, hneg⟩
  set P := pauliOp W with hPdef
  have hP2 : P * P = 1 := pauliOp_mul_self W
  have hPH : Pᴴ = P := pauliOp_conjTranspose W
  have hinj : Function.Injective (fun g : Op Q => P * g * P) := by
    intro g h hgh
    have := congrArg (fun M => P * M * P) hgh
    simp only [← mul_assoc, hP2, one_mul] at this
    simp only [mul_assoc, hP2, mul_one] at this
    exact this
  refine ⟨?_, (fun g => P * g * P) '' S, ?_, ⟨1, h1, by simp [hP2]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hψψ := dot_self_one ψ hn
    have hPP : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = 1 := by
      rw [← dot_herm _ hPH ψ (P *ᵥ ψ), Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec, hψψ]
    rw [dot_self_real] at hPP
    simp only [Complex.sq_norm]
    exact_mod_cast hPP
  · rintro _ ⟨g, hg, rfl⟩
    exact pauliGroup_mul (pauliGroup_mul (pauliOp_mem W) (hs hg)) (pauliOp_mem W)
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g * h, hm g hg h hh, ?_⟩
    simp only
    calc P * (g * h) * P = P * g * (P * P) * h * P := by rw [hP2]; simp only [mul_one, mul_assoc]
      _ = P * g * P * (P * h * P) := by simp only [mul_assoc]
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    have hgh : g * h = h * g := (hc g hg h hh).eq
    show P * g * P * (P * h * P) = P * h * P * (P * g * P)
    calc P * g * P * (P * h * P) = P * (g * h) * P := by
          simp only [mul_assoc]; rw [← mul_assoc P P, hP2, one_mul]
      _ = P * (h * g) * P := by rw [hgh]
      _ = P * h * P * (P * g * P) := by
          simp only [mul_assoc]; rw [← mul_assoc P P, hP2, one_mul]
  · rintro ⟨g, hg, he⟩
    simp only at he
    apply hneg
    have hg' : g = P * (P * g * P) * P := by
      simp only [← mul_assoc, hP2, one_mul]
      simp only [mul_assoc, hP2, mul_one]
    rw [he, mul_neg, mul_one, neg_mul, hP2] at hg'
    rw [← hg']
    exact hg
  · rw [Set.ncard_image_of_injective S hinj, hcard]
  · rintro _ ⟨g, hg, rfl⟩
    rw [Matrix.mulVec_mulVec, mul_assoc, mul_assoc, hP2, mul_one, ← Matrix.mulVec_mulVec,
      hfix g hg]

def x0 : Fin 1 → Bool := fun _ => false
def x1 : Fin 1 → Bool := fun _ => true
def WX : PauliWord (Fin 1) := fun _ => 1

lemma f1_cases (x : Fin 1 → Bool) : x = x0 ∨ x = x1 := by
  cases h : x 0
  · left
    funext i
    fin_cases i
    simpa [x0] using h
  · right
    funext i
    fin_cases i
    simpa [x1] using h

lemma x0_ne_x1 : x0 ≠ x1 := fun h => by
  have := congrFun h 0
  simp [x0, x1] at this

lemma sum_f1 {M : Type} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x, f x = f x0 + f x1 := by
  have : (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact f1_cases x
  rw [this, Finset.sum_pair x0_ne_x1]

lemma e0_x0 : (e0 : (Fin 1 → Bool) → ℂ) x0 = 1 := by
  show (if x0 = (fun _ => false) then (1 : ℂ) else 0) = 1
  exact if_pos rfl
lemma e0_x1 : (e0 : (Fin 1 → Bool) → ℂ) x1 = 0 := by
  simp only [e0]
  rw [if_neg]
  intro h
  have := congrFun h 0
  simp [x1] at this

lemma e1_x0 : (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) x0 = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_f1, e0_x0, e0_x1]
  simp [pauliOp, tensorOp, WX, x0, pauli1, QAlgorithms.pauliX]

lemma e1_x1 : (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) x1 = 1 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_f1, e0_x0, e0_x1]
  simp [pauliOp, tensorOp, WX, x0, x1, pauli1, QAlgorithms.pauliX]

lemma e0_orth : star (e0 : (Fin 1 → Bool) → ℂ) ⬝ᵥ (pauliOp WX *ᵥ e0) = 0 := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_f1, e0_x0, e0_x1, e1_x0, e1_x1]
  simp

lemma e0_self : star (e0 : (Fin 1 → Bool) → ℂ) ⬝ᵥ e0 = 1 := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_f1, e0_x0, e0_x1]
  simp

lemma nbr_x0 (k : ℕ) : nbr (e0 : (Fin 1 → Bool) → ℂ) WX k x0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [nbr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0_x0, e1_x0, mul_zero, add_zero,
    mul_one]

lemma nbr_x1 (k : ℕ) :
    nbr (e0 : (Fin 1 → Bool) → ℂ) WX k x1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k := by
  simp only [nbr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e0_x1, e1_x1, mul_one, zero_add]

lemma ovl_f1 (ρ : Mat 1) (χ : (Fin 1 → Bool) → ℂ) :
    ovl ρ (proj χ) = (ρ x0 x0 * (χ x0 * star (χ x0)) + ρ x0 x1 * (χ x1 * star (χ x0)) +
      (ρ x1 x0 * (χ x0 * star (χ x1)) + ρ x1 x1 * (χ x1 * star (χ x1)))).re := by
  simp only [ovl, Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, vecMulVec_apply,
    Pi.star_apply]
  rw [sum_f1, sum_f1, sum_f1]

lemma cstar_c : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
  rw [mul_comm]
  exact csq

lemma proj_nbr_00 (k : ℕ) : proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x0 x0 = 1 / 2 := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, cstar_c]

lemma proj_nbr_01 (k : ℕ) :
    proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x0 x1 = 1 / 2 * star (Complex.I ^ k) := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, nbr_x1, star_mul', ← mul_assoc, cstar_c]

lemma proj_nbr_10 (k : ℕ) :
    proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x1 x0 = 1 / 2 * Complex.I ^ k := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x0, nbr_x1, mul_comm _ (Complex.I ^ k), mul_assoc,
    cstar_c, mul_comm]

lemma proj_nbr_11 (k : ℕ) : proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) x1 x1 = 1 / 2 := by
  rw [proj, vecMulVec_apply, Pi.star_apply, nbr_x1, star_mul']
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k * (star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        star (Complex.I ^ k)) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
        (star (Complex.I ^ k) * Complex.I ^ k) := by ring
    _ = 1 / 2 := by rw [cstar_c, I_pow_star_mul, mul_one]

lemma part2 (ρ : Mat 1) (hρ : IsDensity ρ) (hns : ρ ∉ STAB) : TriangleDetected ρ := by
  have hH : ρᴴ = ρ := hρ.1.1
  have htr : ρ x0 x0 + ρ x1 x1 = 1 := by
    have := hρ.2
    rw [Matrix.trace] at this
    simp only [Matrix.diag] at this
    rwa [sum_f1] at this
  have h10 : ρ x1 x0 = star (ρ x0 x1) := by
    have := congrFun (congrFun hH x1) x0
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  have h00 : star (ρ x0 x0) = ρ x0 x0 := by
    have := congrFun (congrFun hH x0) x0
    rw [Matrix.conjTranspose_apply] at this
    exact this
  have h00im : (ρ x0 x0).im = 0 := Complex.conj_eq_iff_im.mp h00
  have h11 : ρ x1 x1 = 1 - ρ x0 x0 := by linear_combination htr
  set p := (ρ x0 x0).re with hp
  set u := (ρ x0 x1).re with hu
  set v := (ρ x0 x1).im with hv
  have hρ00 : ρ x0 x0 = (p : ℂ) := Complex.ext (by simp [hp]) (by simp [h00im])
  have hρ01 : ρ x0 x1 = ⟨u, v⟩ := Complex.ext rfl rfl
  have hF0 : ovl ρ (proj e0) = p := by
    rw [ovl_f1, e0_x0, e0_x1]
    simp [hp]
  have hF1 : ovl ρ (proj (pauliOp WX *ᵥ e0)) = 1 - p := by
    rw [ovl_f1, e1_x0, e1_x1]
    simp [h11, hp]
  have hFk : ∀ k, ovl ρ (proj (nbr e0 WX k)) = 1 / 2 + (ρ x0 x1 * Complex.I ^ k).re := by
    intro k
    rw [ovl_f1, nbr_x0, nbr_x1, h10, h11]
    set c := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    set w := ρ x0 x1 * Complex.I ^ k
    have hI := I_pow_star_mul k
    have hcs : c * star c = 1 / 2 := cstar_c
    have hE : ρ x0 x0 * (c * star c) + ρ x0 x1 * (c * Complex.I ^ k * star c) +
        (star (ρ x0 x1) * (c * star (c * Complex.I ^ k)) +
          (1 - ρ x0 x0) * (c * Complex.I ^ k * star (c * Complex.I ^ k))) =
        (((1 / 2 + w.re : ℝ)) : ℂ) := by
      have hw : w + star w = ((2 * w.re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.add_conj]
      simp only [star_mul']
      have : (((1 / 2 + w.re : ℝ)) : ℂ) = 1 / 2 * (1 + (w + star w)) := by
        rw [hw]
        push_cast
        ring
      rw [this]
      simp only [w, star_mul']
      linear_combination (ρ x0 x0 + ρ x0 x1 * Complex.I ^ k +
          star (ρ x0 x1) * star (Complex.I ^ k) +
          (1 - ρ x0 x0) * (Complex.I ^ k * star (Complex.I ^ k))) * hcs +
        1 / 2 * (1 - ρ x0 x0) * hI
    rw [hE, Complex.ofReal_re]
  have hR0 : (ρ x0 x1 * Complex.I ^ 0).re = u := by simp [hu]
  have hR1 : (ρ x0 x1 * Complex.I ^ 1).re = -v := by simp [hv]
  have hR2 : (ρ x0 x1 * Complex.I ^ 2).re = -u := by simp [hu]
  have hR3 : (ρ x0 x1 * Complex.I ^ 3).re = v := by
    rw [pow_succ, Complex.I_sq]
    simp [hv]
  have hS1 : IsStabilizerState (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)) :=
    pauli_image_stab e0 e0_stab WX
  obtain ⟨hn0, S0, hs0, h10', hm0, hc0, hneg0, hcard0, hfix0⟩ :=
    (e0_stab : IsStabilizerState (e0 : (Fin 1 → Bool) → ℂ))
  have hG0 : SG S0 := ⟨hs0, h10', hm0, hc0, hneg0⟩
  have hN : ∀ k, IsStabilizerState (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k) := fun k =>
    neighbor_stab e0 S0 hG0 hG0.finite hcard0 hfix0 hn0 WX e0_orth k
  have hbase : ∀ k, ovl (proj e0) (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2 :=
    nbr_ovl_base e0_self e0_orth
  have hflip : ∀ k, ovl (proj (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2 := nbr_ovl_flip e0_self e0_orth
  have hpair : ∀ k, ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX (k + 1))) = 1 / 2 := nbr_ovl_pair e0_self e0_orth
  have hp01 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1)) = 1 / 2 := hpair 0
  have hp23 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)) = 1 / 2 := hpair 2
  have hp21 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1)) = 1 / 2 := by
    rw [ovl_proj_comm]
    exact hpair 1
  have hp03 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0))
      (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)) = 1 / 2 := by
    rw [ovl_proj_comm]
    have := hpair 3
    rwa [show (3 : ℕ) + 1 = 0 + 4 by rfl, nbr_four] at this
  by_cases hcond : |p - 1 / 2| + |u| + |v| ≤ 1 / 2
  · exfalso
    apply hns
    have hpa : 0 ≤ p - (|u| + |v|) := by
      have := neg_abs_le (p - 1 / 2)
      linarith
    have hpb : 0 ≤ 1 - p - (|u| + |v|) := by
      have := le_abs_self (p - 1 / 2)
      linarith
    have hmax : ∀ t : ℝ, max t 0 - max (-t) 0 = t ∧ max t 0 + max (-t) 0 = |t| := by
      intro t
      rcases le_total 0 t with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
        constructor <;> ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]
        constructor <;> ring
    obtain ⟨hu1, hu2⟩ := hmax u
    obtain ⟨hv1, hv2⟩ := hmax v
    have hua0 : 0 ≤ max u 0 := le_max_right _ _
    have hub0 : 0 ≤ max (-u) 0 := le_max_right _ _
    have hva0 : 0 ≤ max v 0 := le_max_right _ _
    have hvb0 : 0 ≤ max (-v) 0 := le_max_right _ _
    let w : Fin 6 → ℝ := ![p - (|u| + |v|), 1 - p - (|u| + |v|), 2 * max u 0, 2 * max (-v) 0,
      2 * max (-u) 0, 2 * max v 0]
    let z : Fin 6 → Mat 1 := ![proj e0, proj (pauliOp WX *ᵥ (e0 : (Fin 1 → Bool) → ℂ)),
      proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 0), proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 1),
      proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 2), proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX 3)]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i, w i = 1 := by
      simp only [Fin.sum_univ_six, w, Matrix.cons_val]
      linarith
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 6)), z i ∈
        {ρ : Mat 1 | ∃ ψ : (Fin 1 → Bool) → ℂ, IsStabilizerState ψ ∧ ρ = vecMulVec ψ (star ψ)} := by
      intro i _
      fin_cases i
      · exact ⟨e0, e0_stab, rfl⟩
      · exact ⟨_, hS1, rfl⟩
      · exact ⟨_, hN 0, rfl⟩
      · exact ⟨_, hN 1, rfl⟩
      · exact ⟨_, hN 2, rfl⟩
      · exact ⟨_, hN 3, rfl⟩
    have hmem := (convex_convexHull ℝ _).sum_mem hw0 hw1
      (fun i hi => subset_convexHull ℝ _ (hz i hi))
    have hI1 : star (Complex.I ^ 1) = -Complex.I := by simp
    have hI2 : star (Complex.I ^ 2) = -1 := by simp
    have hI3 : star (Complex.I ^ 3) = Complex.I := by
      rw [pow_succ, Complex.I_sq]
      simp
    have hJ2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hJ3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have heq : ∑ i, w i • z i = ρ := by
      ext x y
      rw [Matrix.sum_apply, Fin.sum_univ_six]
      simp only [Matrix.smul_apply, w, z, Matrix.cons_val]
      rcases f1_cases x with rfl | rfl <;> rcases f1_cases y with rfl | rfl
      · rw [proj_nbr_00, proj_nbr_00, proj_nbr_00, proj_nbr_00, hρ00]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e1_x0]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_01, proj_nbr_01, proj_nbr_01, proj_nbr_01, hρ01, hI1, hI2, hI3]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e0_x1, e1_x0, e1_x1]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_10, proj_nbr_10, proj_nbr_10, proj_nbr_10, h10, hρ01, hJ2, hJ3]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x0, e0_x1, e1_x0, e1_x1]
        apply Complex.ext <;> simp <;> linarith
      · rw [proj_nbr_11, proj_nbr_11, proj_nbr_11, proj_nbr_11, h11, hρ00]
        simp only [proj, vecMulVec_apply, Pi.star_apply, e0_x1, e1_x1]
        apply Complex.ext <;> simp <;> linarith
    rw [← heq]
    exact hmem
  · push Not at hcond
    obtain ⟨ψ₁, hψ₁s, hψ₁b, hFψ₁⟩ : ∃ ψ₁ : Ket 1, IsStabilizerState ψ₁ ∧
        (∀ k, ovl (proj ψ₁) (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k)) = 1 / 2) ∧
        ovl ρ (proj ψ₁) = 1 / 2 + |p - 1 / 2| := by
      rcases le_or_gt (1 / 2) p with h | h
      · exact ⟨e0, e0_stab, hbase, by rw [hF0, abs_of_nonneg (by linarith)]; ring⟩
      · exact ⟨_, hS1, hflip, by rw [hF1, abs_of_neg (by linarith)]; ring⟩
    obtain ⟨k₂, hk₂, hF₂⟩ : ∃ k₂ : ℕ, (k₂ = 0 ∨ k₂ = 2) ∧
        ovl ρ (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₂)) = 1 / 2 - |u| := by
      rcases le_or_gt 0 u with h | h
      · exact ⟨2, Or.inr rfl, by rw [hFk, hR2, abs_of_nonneg h]; ring⟩
      · exact ⟨0, Or.inl rfl, by rw [hFk, hR0, abs_of_neg h]; ring⟩
    obtain ⟨k₃, hk₃, hF₃⟩ : ∃ k₃ : ℕ, (k₃ = 1 ∨ k₃ = 3) ∧
        ovl ρ (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₃)) = 1 / 2 - |v| := by
      rcases le_or_gt 0 v with h | h
      · exact ⟨1, Or.inl rfl, by rw [hFk, hR1, abs_of_nonneg h]; ring⟩
      · exact ⟨3, Or.inr rfl, by rw [hFk, hR3, abs_of_neg h]; ring⟩
    have h23 : ovl (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₂))
        (proj (nbr (e0 : (Fin 1 → Bool) → ℂ) WX k₃)) = 1 / 2 := by
      rcases hk₂ with rfl | rfl <;> rcases hk₃ with rfl | rfl
      · exact hp01
      · exact hp03
      · exact hp21
      · exact hp23
    refine ⟨ψ₁, nbr e0 WX k₂, nbr e0 WX k₃, ⟨hψ₁s, hN k₂, hN k₃, hψ₁b k₂, h23, hψ₁b k₃⟩, ?_⟩
    rw [hFψ₁, hF₂, hF₃]
    linarith

section Tens
variable {m k : ℕ}

lemma split_apply (x : Fin (m + k) → Bool) :
    splitEquiv m k x = (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd m j)) := rfl

lemma split_symm_castAdd (p : (Fin m → Bool) × (Fin k → Bool)) (i : Fin m) :
    (splitEquiv m k).symm p (Fin.castAdd k i) = p.1 i := by
  have h := congrArg Prod.fst ((splitEquiv m k).apply_symm_apply p)
  rw [split_apply] at h
  exact congrFun h i

lemma split_symm_natAdd (p : (Fin m → Bool) × (Fin k → Bool)) (j : Fin k) :
    (splitEquiv m k).symm p (Fin.natAdd m j) = p.2 j := by
  have h := congrArg Prod.snd ((splitEquiv m k).apply_symm_apply p)
  rw [split_apply] at h
  exact congrFun h j

lemma tensorQ_apply (A : Mat m) (B : Mat k) (x y : Fin (m + k) → Bool) :
    tensorQ A B x y = A (splitEquiv m k x).1 (splitEquiv m k y).1 * B (splitEquiv m k x).2 (splitEquiv m k y).2 := by
  simp [tensorQ, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

lemma tensorQ_mul (A A' : Mat m) (B B' : Mat k) :
    tensorQ A B * tensorQ A' B' = tensorQ (A * A') (B * B') := by
  unfold tensorQ
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul]

lemma tensorQ_one : tensorQ (1 : Mat m) (1 : Mat k) = 1 := by
  unfold tensorQ
  rw [Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

lemma tensorQ_smul_left (c : ℂ) (A : Mat m) (B : Mat k) : tensorQ (c • A) B = c • tensorQ A B := by
  ext x y; simp [tensorQ_apply, mul_assoc]

lemma tensorQ_smul_right (c : ℂ) (A : Mat m) (B : Mat k) : tensorQ A (c • B) = c • tensorQ A B := by
  ext x y; simp [tensorQ_apply]; ring

lemma tensorQ_add_right (A : Mat m) (B B' : Mat k) : tensorQ A (B + B') = tensorQ A B + tensorQ A B' := by
  ext x y; simp [tensorQ_apply, mul_add]

lemma tensorQ_sub_right (A : Mat m) (B B' : Mat k) : tensorQ A (B - B') = tensorQ A B - tensorQ A B' := by
  ext x y; simp [tensorQ_apply, mul_sub]

lemma tensorQ_add_left (A A' : Mat m) (B : Mat k) : tensorQ (A + A') B = tensorQ A B + tensorQ A' B := by
  ext x y; simp [tensorQ_apply, add_mul]

lemma tensorQ_conjTranspose (A : Mat m) (B : Mat k) : (tensorQ A B)ᴴ = tensorQ Aᴴ Bᴴ := by
  ext x y; simp [tensorQ_apply, Matrix.conjTranspose_apply, mul_comm]

lemma tensorQ_star (A : Mat m) (B : Mat k) : star (tensorQ A B) = tensorQ (star A) (star B) :=
  tensorQ_conjTranspose A B

lemma sum_split {M : Type} [AddCommMonoid M] (f : (Fin (m + k) → Bool) → M) :
    ∑ x, f x = ∑ a : Fin m → Bool, ∑ b : Fin k → Bool, f ((splitEquiv m k).symm (a, b)) := by
  rw [← (splitEquiv m k).symm.sum_comp, Fintype.sum_prod_type]

lemma trace_tensorQ (A : Mat m) (B : Mat k) : (tensorQ A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, tensorQ_apply]
  rw [sum_split, Finset.sum_mul_sum]
  simp [Equiv.apply_symm_apply]

/-- tensor product of vectors. -/
def tensorV (u : Ket m) (w : Ket k) : Ket (m + k) := fun x => u (splitEquiv m k x).1 * w (splitEquiv m k x).2

lemma tensorV_symm (u : Ket m) (w : Ket k) (a : Fin m → Bool) (b : Fin k → Bool) :
    tensorV u w ((splitEquiv m k).symm (a, b)) = u a * w b := by
  simp [tensorV, Equiv.apply_symm_apply]

lemma tensorQ_mulVec (A : Mat m) (B : Mat k) (u : Ket m) (w : Ket k) :
    tensorQ A B *ᵥ tensorV u w = tensorV (A *ᵥ u) (B *ᵥ w) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, tensorV]
  rw [sum_split, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tensorQ_apply]
  simp [Equiv.apply_symm_apply]
  ring

lemma dot_tensorV (u u' : Ket m) (w w' : Ket k) :
    star (tensorV u w) ⬝ᵥ tensorV u' w' = (star u ⬝ᵥ u') * (star w ⬝ᵥ w') := by
  simp only [dotProduct, Pi.star_apply]
  rw [sum_split, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tensorV_symm, tensorV_symm, star_mul']
  ring

lemma normsq_tensorV (u : Ket m) (w : Ket k) :
    ∑ x, ‖tensorV u w x‖ ^ 2 = (∑ a, ‖u a‖ ^ 2) * (∑ b, ‖w b‖ ^ 2) := by
  rw [sum_split, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tensorV_symm, norm_mul, mul_pow]

lemma proj_tensorV (u : Ket m) (w : Ket k) : proj (tensorV u w) = tensorQ (proj u) (proj w) := by
  ext x y
  simp only [proj, Matrix.vecMulVec_apply, tensorQ_apply, tensorV, Pi.star_apply, star_mul']
  ring

/-- concatenation of Pauli words. -/
def joinW (W1 : PauliWord (Fin m)) (W2 : PauliWord (Fin k)) : PauliWord (Fin (m + k)) :=
  fun q => Sum.elim W1 W2 (finSumFinEquiv.symm q)

lemma tensorQ_pauliOp (W1 : PauliWord (Fin m)) (W2 : PauliWord (Fin k)) :
    tensorQ (pauliOp W1) (pauliOp W2) = pauliOp (joinW W1 W2) := by
  ext x y
  rw [tensorQ_apply]
  simp only [pauliOp, tensorOp, Matrix.of_apply, split_apply]
  rw [Fin.prod_univ_add]
  simp [joinW]

lemma tensorQ_pauliGroup {g : Mat m} {h : Mat k} (hg : g ∈ pauliGroup (Fin m)) (hh : h ∈ pauliGroup (Fin k)) :
    tensorQ g h ∈ pauliGroup (Fin (m + k)) := by
  obtain ⟨a, W1, rfl⟩ := hg
  obtain ⟨b, W2, rfl⟩ := hh
  rw [tensorQ_smul_left, tensorQ_smul_right, tensorQ_pauliOp, smul_smul, ← pow_add, I_pow_mod]
  exact ⟨⟨((a : ℕ) + b) % 4, Nat.mod_lt _ (by norm_num)⟩, joinW W1 W2, rfl⟩

lemma kron_eq_one (A : Mat m) (B : Mat k) (h : tensorQ A B = 1) :
    ∃ c : ℂ, A = c • 1 ∧ B = c⁻¹ • 1 := by
  have he : ∀ a a' b b', A a a' * B b b' = if a = a' ∧ b = b' then 1 else 0 := by
    intro a a' b b'
    have := congrFun (congrFun h ((splitEquiv m k).symm (a, b))) ((splitEquiv m k).symm (a', b'))
    rw [tensorQ_apply, Matrix.one_apply] at this
    simp only [Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at this
    exact this
  set a0 : Fin m → Bool := fun _ => false
  set b0 : Fin k → Bool := fun _ => false
  have h00 := he a0 a0 b0 b0
  simp only [and_self, if_true] at h00
  have hA0 : A a0 a0 ≠ 0 := left_ne_zero_of_mul_eq_one h00
  have hB0 : B b0 b0 ≠ 0 := right_ne_zero_of_mul_eq_one h00
  refine ⟨A a0 a0, ?_, ?_⟩
  · ext a a'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 := he a a' b0 b0
    by_cases haa : a = a'
    · subst haa
      simp only [and_self, if_true] at h1
      rw [if_pos rfl, mul_one]
      have : A a a * B b0 b0 = A a0 a0 * B b0 b0 := by rw [h1, h00]
      exact mul_right_cancel₀ hB0 this
    · rw [if_neg haa, mul_zero]
      rw [if_neg (fun h => haa h.1)] at h1
      exact (mul_eq_zero.mp h1).resolve_right hB0
  · ext b b'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h1 := he a0 a0 b b'
    by_cases hbb : b = b'
    · subst hbb
      simp only [and_self, if_true] at h1
      rw [if_pos rfl, mul_one]
      field_simp
      rw [mul_comm]; exact h1
    · rw [if_neg hbb, mul_zero]
      rw [if_neg (fun h => hbb h.2)] at h1
      exact (mul_eq_zero.mp h1).resolve_left hA0

end Tens

section ProdStab
variable {m k : ℕ}

lemma SG.smul_one_mem {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {c : ℂ}
    (hc : c • (1 : Op Q) ∈ S) : c = 1 := by
  have h2 := hS.sq hc
  rw [smul_mul_smul_comm, Matrix.one_mul] at h2
  have hc2 : c * c = 1 := by
    have := congrFun (congrFun h2 (fun _ => false)) (fun _ => false)
    simpa using this
  have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hc' : c = -1 := eq_neg_of_add_eq_zero_left h
    rw [hc', neg_smul, one_smul] at hc
    exact hS.2.2.2.2 hc

lemma SG.eq_of_mul_eq_smul {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    {g g' : Op Q} (hg : g ∈ S) (hg' : g' ∈ S) {c : ℂ} (h : g' * g = c • 1) : g = g' := by
  have hm : g' * g ∈ S := hS.2.2.1 _ hg' _ hg
  rw [h] at hm
  have hc := hS.smul_one_mem hm
  rw [hc, one_smul] at h
  calc g = g' * g' * g := by rw [hS.sq hg', Matrix.one_mul]
    _ = g' := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

lemma stab_data {Q : Type} [Fintype Q] [DecidableEq Q] {ψ : (Q → Bool) → ℂ} (h : IsStabilizerState ψ) :
    ∃ S : Set (Op Q), SG S ∧ S.ncard = 2 ^ Fintype.card Q ∧ (∀ g ∈ S, g *ᵥ ψ = ψ) := by
  obtain ⟨_, S, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨S, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩

lemma tensorV_stab {u : Ket m} {w : Ket k} (hu : IsStabilizerState u) (hw : IsStabilizerState w) :
    IsStabilizerState (tensorV u w) := by
  obtain ⟨S, hS, hcS, hfS⟩ := stab_data hu
  obtain ⟨T, hT, hcT, hfT⟩ := stab_data hw
  set G : Set (Mat (m + k)) := (fun p : Mat m × Mat k => tensorQ p.1 p.2) '' (S ×ˢ T) with hG
  have hinj : Set.InjOn (fun p : Mat m × Mat k => tensorQ p.1 p.2) (S ×ˢ T) := by
    rintro ⟨g, h⟩ ⟨hg, hh⟩ ⟨g', h'⟩ ⟨hg', hh'⟩ heq
    simp only at heq
    have h1 : tensorQ (g' * g) (h' * h) = 1 := by
      rw [← tensorQ_mul, heq, tensorQ_mul, hS.sq hg', hT.sq hh', tensorQ_one]
    obtain ⟨c, hc1, hc2⟩ := kron_eq_one _ _ h1
    simp only [Prod.mk.injEq]
    exact ⟨hS.eq_of_mul_eq_smul hg hg' hc1, hT.eq_of_mul_eq_smul hh hh' hc2⟩
  refine ⟨by rw [normsq_tensorV, hu.1, hw.1, one_mul], G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨g, h⟩, ⟨hg, hh⟩, rfl⟩
    exact tensorQ_pauliGroup (hS.1 hg) (hT.1 hh)
  · exact ⟨(1, 1), ⟨hS.2.1, hT.2.1⟩, tensorQ_one⟩
  · rintro _ ⟨⟨g, h⟩, ⟨hg, hh⟩, rfl⟩ _ ⟨⟨g', h'⟩, ⟨hg', hh'⟩, rfl⟩
    exact ⟨(g * g', h * h'), ⟨hS.2.2.1 _ hg _ hg', hT.2.2.1 _ hh _ hh'⟩, (tensorQ_mul _ _ _ _).symm⟩
  · rintro _ ⟨⟨g, h⟩, ⟨hg, hh⟩, rfl⟩ _ ⟨⟨g', h'⟩, ⟨hg', hh'⟩, rfl⟩
    show tensorQ g h * tensorQ g' h' = tensorQ g' h' * tensorQ g h
    rw [tensorQ_mul, tensorQ_mul, (hS.2.2.2.1 _ hg _ hg').eq, (hT.2.2.2.1 _ hh _ hh').eq]
  · rintro ⟨⟨g, h⟩, ⟨hg, hh⟩, he⟩
    simp only at he
    have h1 : tensorQ (-g) h = 1 := by
      rw [show -g = (-1 : ℂ) • g by simp, tensorQ_smul_left, he]; simp
    obtain ⟨c, hc1, hc2⟩ := kron_eq_one _ _ h1
    rw [hc2] at hh
    have := hT.smul_one_mem hh
    have hc : c = 1 := by rw [inv_eq_one] at this; exact this
    rw [hc, one_smul] at hc1
    apply hS.2.2.2.2
    rw [show (-1 : Mat m) = g by rw [← neg_neg g, hc1]]
    exact hg
  · rw [Set.ncard_image_of_injOn hinj, Set.ncard_prod, hcS, hcT]
    simp [Fintype.card_fin, pow_add]
  · rintro _ ⟨⟨g, h⟩, ⟨hg, hh⟩, rfl⟩
    show tensorQ g h *ᵥ tensorV u w = tensorV u w
    rw [tensorQ_mulVec, hfS g hg, hfT h hh]

/-- computational basis vector. -/
def bvec {Q : Type} [DecidableEq (Q → Bool)] (z : Q → Bool) : (Q → Bool) → ℂ := fun x => if x = z then 1 else 0

def xw {Q : Type} (z : Q → Bool) : PauliWord Q := fun q => if z q then 1 else 0

lemma pauli1_xw_false (b c : Bool) : pauli1 (if b then 1 else 0) c false = if c = b then 1 else 0 := by
  cases b <;> cases c <;> simp [pauli1, QAlgorithms.pauliX]

lemma bvec_eq {Q : Type} [Fintype Q] [DecidableEq Q] (z : Q → Bool) :
    (bvec z : (Q → Bool) → ℂ) = pauliOp (xw z) *ᵥ e0 := by
  funext x
  have h1 : (pauliOp (xw z) *ᵥ (e0 : (Q → Bool) → ℂ)) x = ∏ q, pauli1 (xw z q) (x q) false := by
    simp only [Matrix.mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, pauliOp, tensorOp, Matrix.of_apply]
  rw [h1]
  simp only [xw, pauli1_xw_false, bvec]
  by_cases hx : x = z
  · subst hx; simp
  · obtain ⟨q, hq⟩ : ∃ q, x q ≠ z q := Function.ne_iff.mp hx
    rw [if_neg hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])).symm

lemma bvec_stab {Q : Type} [Fintype Q] [DecidableEq Q] (z : Q → Bool) :
    IsStabilizerState (bvec z : (Q → Bool) → ℂ) := by
  rw [bvec_eq]; exact pauli_image_stab _ e0_stab _

lemma sum_proj_bvec {Q : Type} [Fintype Q] [DecidableEq Q] :
    ∑ z : Q → Bool, proj (bvec z : (Q → Bool) → ℂ) = 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [proj, Matrix.vecMulVec_apply, bvec, Pi.star_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h : x = z
    · subst h; simp [Ne.symm hxy, hxy]
    · simp [h]

lemma ovl_ptrace (ρ : Mat (m + k)) (A : Mat m) : ovl (ptraceRight ρ) A = ovl ρ (tensorQ A 1) := by
  unfold ovl
  congr 1
  have e1 : (ptraceRight ρ * A).trace = ∑ a : Fin m → Bool, ∑ a' : Fin m → Bool, ∑ b : Fin k → Bool,
      ρ ((splitEquiv m k).symm (a, b)) ((splitEquiv m k).symm (a', b)) * A a' a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceRight, WildeQIT.partialTraceRight,
      Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Finset.sum_mul]
  have e2 : (ρ * tensorQ A 1).trace = ∑ a : Fin m → Bool, ∑ a' : Fin m → Bool, ∑ b : Fin k → Bool,
      ρ ((splitEquiv m k).symm (a, b)) ((splitEquiv m k).symm (a', b)) * A a' a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [sum_split (f := fun x => ∑ y, ρ x y * tensorQ A 1 y x)]
    have h3 : ∀ a b, ∑ y, ρ ((splitEquiv m k).symm (a, b)) y * tensorQ A 1 y ((splitEquiv m k).symm (a, b)) =
        ∑ a', ρ ((splitEquiv m k).symm (a, b)) ((splitEquiv m k).symm (a', b)) * A a' a := by
      intro a b
      rw [sum_split (f := fun y => ρ ((splitEquiv m k).symm (a, b)) y * tensorQ A 1 y ((splitEquiv m k).symm (a, b)))]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq, mul_one]
      · intro b' _ hb'
        rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_ne hb', mul_zero,
          mul_zero]
      · simp
    simp_rw [h3]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [e1, e2]

end ProdStab

section MeasBasic
variable {n : ℕ}

lemma herm_pauli_sq {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) : P * P = 1 := by
  obtain ⟨j, W, rfl⟩ := hP
  have hW : pauliOp W * pauliOp W = 1 := pauliOp_mul_self W
  have hWh : (pauliOp W)ᴴ = pauliOp W := pauliOp_conjTranspose W
  have hne : pauliOp W ≠ 0 := pauliOp_ne_zero W
  have h1 : (Complex.I ^ (j : ℕ)) • pauliOp W = (star (Complex.I ^ (j : ℕ))) • pauliOp W := by
    have := hH.eq
    rw [Matrix.conjTranspose_smul, hWh] at this
    exact this.symm
  have h2 : Complex.I ^ (j : ℕ) = star (Complex.I ^ (j : ℕ)) := by
    by_contra hc
    have : (Complex.I ^ (j : ℕ) - star (Complex.I ^ (j : ℕ))) • pauliOp W = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact hc (sub_eq_zero.mp h)
    · exact hne h
  rw [smul_mul_smul_comm, hW]
  have h3 : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
    conv_lhs => arg 2; rw [h2]
    have := I_pow_star_mul (j : ℕ)
    rw [mul_comm]; exact this
  rw [h3, one_smul]

lemma pauliProjector_herm {P : Mat n} (hH : P.IsHermitian) (s : Bool) :
    (pauliProjector P s)ᴴ = pauliProjector P s := by
  unfold pauliProjector
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH.eq,
    Matrix.conjTranspose_one]
  congr 1
  · simp
  · congr 1; cases s <;> simp

lemma sgn_sq (s : Bool) : (if s then (1 : ℂ) else -1) * (if s then (1 : ℂ) else -1) = 1 := by
  cases s <;> simp

lemma pauliProjector_idem {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool) :
    pauliProjector P s * pauliProjector P s = pauliProjector P s := by
  unfold pauliProjector
  have hsq := herm_pauli_sq hP hH
  set σ : ℂ := if s then 1 else -1
  have hσ : σ * σ = 1 := sgn_sq s
  rw [smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, smul_mul_smul_comm, hsq, hσ, one_smul]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

lemma pauliProjector_compl {P : Mat n} (s : Bool) :
    pauliProjector P s + pauliProjector P (!s) = 1 := by
  unfold pauliProjector
  ext x y
  cases s <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> ring

lemma pauliProjector_orth {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool) :
    pauliProjector P s * pauliProjector P (!s) = 0 := by
  have h1 : pauliProjector P (!s) = 1 - pauliProjector P s := by
    rw [← pauliProjector_compl (P := P) s]; abel
  rw [h1, Matrix.mul_sub, Matrix.mul_one, pauliProjector_idem hP hH, sub_self]

lemma pauliProjector_orth' {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool) :
    pauliProjector P (!s) * pauliProjector P s = 0 := by
  have := pauliProjector_orth hP hH (!s)
  rwa [Bool.not_not] at this

lemma proj_mulVec_herm (M : Mat n) (hM : Mᴴ = M) (v : Ket n) : proj (M *ᵥ v) = M * proj v * M := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, hM]

lemma ip_herm (M : Mat n) (hM : Mᴴ = M) (u v : Ket n) : star u ⬝ᵥ (M *ᵥ v) = star (M *ᵥ u) ⬝ᵥ v :=
  (dot_herm M hM u v)

lemma trace_mul_vecMulVec (X : Mat n) (v : Ket n) :
    (X * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (X *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma ovl_proj_nonneg (X : Mat n) (hX : X.PosSemidef) (v : Ket n) : 0 ≤ ovl X (proj v) := by
  unfold ovl proj
  rw [trace_mul_vecMulVec]
  exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg v)).1

end MeasBasic

section MeasType
variable {n : ℕ}

lemma sqrt2_half : ((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; norm_num at h
  field_simp
  rw [sq, h]

lemma meas_type (χ : Ket n) (hχ : IsStabilizerState χ) {P : Mat n} (hP : P ∈ pauliGroup (Fin n))
    (hH : P.IsHermitian) (s : Bool) :
    (pauliProjector P s *ᵥ χ = χ) ∨ (pauliProjector P s *ᵥ χ = 0) ∨
    (star χ ⬝ᵥ (P *ᵥ χ) = 0 ∧ IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P s *ᵥ χ)) ∧
      IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P (!s) *ᵥ χ))) := by
  have hsq := herm_pauli_sq hP hH
  obtain ⟨hn, S, hsub, h1, hmul, hcomm, hneg, hcard, hfix⟩ := hχ
  have hS : SG S := ⟨hsub, h1, hmul, hcomm, hneg⟩
  have hf : S.Finite := hS.finite
  obtain ⟨j, W, rfl⟩ := hP
  have hPv : ∀ v : Ket n, ((Complex.I ^ (j : ℕ)) • pauliOp W) *ᵥ v = (Complex.I ^ (j : ℕ)) • (pauliOp W *ᵥ v) :=
    fun v => Matrix.smul_mulVec _ _ _
  have hproj : ∀ t : Bool, pauliProjector ((Complex.I ^ (j : ℕ)) • pauliOp W) t *ᵥ χ =
      (1 / 2 : ℂ) • (χ + ((if t then (1 : ℂ) else -1) * Complex.I ^ (j : ℕ)) • (pauliOp W *ᵥ χ)) := by
    intro t
    unfold pauliProjector
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPv,
      smul_smul]
  rcases pauli_dichotomy χ S hS hf hcard hfix hn W with horth | ⟨heig, hnorm⟩
  · right; right
    refine ⟨by rw [hPv, dotProduct_smul, horth, smul_zero], ?_, ?_⟩
    · rw [hproj, smul_smul, sqrt2_half]
      cases s
      · have := neighbor_stab χ S hS hf hcard hfix hn W horth ((j : ℕ) + 2)
        convert this using 3
        simp [pow_add, Complex.I_sq]
      · have := neighbor_stab χ S hS hf hcard hfix hn W horth (j : ℕ)
        convert this using 3
        simp
    · rw [hproj, smul_smul, sqrt2_half]
      cases s
      · have := neighbor_stab χ S hS hf hcard hfix hn W horth (j : ℕ)
        convert this using 3
        simp
      · have := neighbor_stab χ S hS hf hcard hfix hn W horth ((j : ℕ) + 2)
        convert this using 3
        simp [pow_add, Complex.I_sq]
  · set c := star χ ⬝ᵥ (pauliOp W *ᵥ χ)
    set lam := Complex.I ^ (j : ℕ) * c
    have hPχ : ((Complex.I ^ (j : ℕ)) • pauliOp W) *ᵥ χ = lam • χ := by
      rw [hPv, heig, smul_smul]
    have hχ0 : χ ≠ 0 := by
      intro h0; rw [h0] at hn; simp at hn
    have hlam2 : lam * lam = 1 := by
      have h2 : ((Complex.I ^ (j : ℕ)) • pauliOp W * ((Complex.I ^ (j : ℕ)) • pauliOp W)) *ᵥ χ = χ := by
        rw [hsq, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, hPχ, Matrix.mulVec_smul, hPχ, smul_smul] at h2
      by_contra hc
      have : (lam * lam - 1) • χ = 0 := by rw [sub_smul, h2, one_smul, sub_self]
      rcases smul_eq_zero.mp this with h | h
      · exact hc (sub_eq_zero.mp h)
      · exact hχ0 h
    have hl : lam = 1 ∨ lam = -1 := by
      have : (lam - 1) * (lam + 1) = 0 := by linear_combination hlam2
      rcases mul_eq_zero.mp this with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    have hPi : pauliProjector ((Complex.I ^ (j : ℕ)) • pauliOp W) s *ᵥ χ =
        ((1 / 2 : ℂ) * (1 + (if s then (1 : ℂ) else -1) * lam)) • χ := by
      unfold pauliProjector
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPχ,
        smul_smul, ← one_smul ℂ χ, smul_smul, smul_smul, ← add_smul, smul_smul]
      congr 1; ring
    rw [hPi]
    rcases hl with hl | hl <;> cases s <;> simp [hl] <;> norm_num

end MeasType

section NNCommon

open scoped Classical in
lemma nn_common {n : ℕ} (ψ : Fin 3 → Ket n) (hψ : ∀ i, IsStabilizerState (ψ i))
    (hnn : ∀ i j, i ≠ j → ovl (proj (ψ i)) (proj (ψ j)) = 1 / 2) :
    ∃ G : Set (Mat n), ∃ hGSG : SG G, ∃ hfG : G.Finite, (∀ a, ∀ g ∈ G, g *ᵥ ψ a = ψ a) ∧
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP G hfG))) = 2 := by
  have hij : (0 : Fin 3) ≠ 1 := by decide
  have hik : (0 : Fin 3) ≠ 2 := by decide
  have hjk : (1 : Fin 3) ≠ 2 := by decide
  set i : Fin 3 := 0
  set j : Fin 3 := 1
  set k : Fin 3 := 2
  choose hn S hsub h1 hmul hcomm hneg hcard hfix using hψ
  have hG : ∀ a, SG (S a) := fun a => ⟨hsub a, h1 a, hmul a, hcomm a, hneg a⟩
  have hf : ∀ a, (S a).Finite := fun a => (hG a).finite
  have hN : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hno : ∀ a b, a ≠ b → ∀ g ∈ S a, -g ∉ S b := fun a b hab =>
    neg_not_mem (ψ a) (ψ b) (S a) (S b) (hG a) (hfix a) (hfix b) (by rw [hnn a b hab]; norm_num)
  have hcardf : ∀ a, (hf a).toFinset.card = 2 ^ n := by
    intro a
    rw [← Set.ncard_eq_toFinset_card (S a) (hf a), hcard a, hN]
  have hpair : ∀ a b, a ≠ b →
      2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card = (hf a).toFinset.card := by
    intro a b hab
    have hov := ovl_formula (ψ a) (ψ b) (S a) (S b) (hG a) (hG b) (hf a) (hf b) (hcard a)
      (hcard b) (hfix a) (hfix b) (hn a) (hn b)
    have hz : ((hf a).toFinset.filter (fun g => -g ∈ S b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      exact hno a b hab g ((Set.Finite.mem_toFinset (hf a)).mp hg)
    rw [hz, Nat.cast_zero, sub_zero, hnn a b hab, hN] at hov
    have h2 : ((2 * ((hf a).toFinset.filter (fun g => g ∈ S b)).card : ℕ) : ℝ) =
        ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      field_simp at hov
      linarith
    rw [hcardf a]
    exact_mod_cast h2
  -- `S j ∩ S k ⊆ S i`
  have hGsub : ∀ x ∈ S j, x ∈ S k → x ∈ S i :=
    inter_sub (ψ j) (ψ i) (hG j) (hG i) (hG k) (hf j) (hf i) (hcard j) (hfix j) (hn j)
      (hpair j i hij.symm) (hpair j k hjk) (hpair i k hik) (by rw [hcardf, hcardf])
      (hno j i hij.symm)
  -- the two-dimensional space fixed by `S j ∩ S k`
  set G := S j ∩ S k with hGdef
  have hGSG : SG G := inter_SG (hG j) (hG k)
  have hfG : G.Finite := (hf j).inter_of_left (S k)
  have hGcard : 2 * hfG.toFinset.card = 2 ^ n := by
    have e : hfG.toFinset = (hf j).toFinset.filter (fun g => g ∈ S k) := by
      ext g
      simp only [hGdef, Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_inter_iff]
    rw [e, hpair j k hjk, hcardf]
  set P := avgP G hfG with hP
  set V := LinearMap.range (Matrix.toLin' P) with hV
  have hVdim : Module.finrank ℂ V = 2 := by
    have h := avgP_finrank hGSG hfG
    rw [hN] at h
    have hc : (hfG.toFinset.card : ℂ) ≠ 0 := card_ne_zero_of_SG hGSG hfG
    have h2 : (Module.finrank ℂ V : ℂ) * (hfG.toFinset.card : ℂ) = (2 : ℂ) ^ n := by
      rw [h]
      field_simp
    have h3 : Module.finrank ℂ V * hfG.toFinset.card = 2 ^ n := by exact_mod_cast h2
    have h4 : 0 < hfG.toFinset.card := by
      rcases Nat.eq_zero_or_pos hfG.toFinset.card with h0 | h0
      · exfalso
        apply hc
        rw [h0]
        simp
      · exact h0
    nlinarith
  have hmem : ∀ a, (∀ g ∈ G, g *ᵥ ψ a = ψ a) → ψ a ∈ V := by
    intro a ha
    exact ⟨ψ a, by rw [Matrix.toLin'_apply, avgP_fix hGSG hfG (ψ a) ha]⟩
  have hiV : ψ i ∈ V := hmem i (fun g hg => hfix i g (hGsub g hg.1 hg.2))
  have hjV : ψ j ∈ V := hmem j (fun g hg => hfix j g hg.1)
  have hkV : ψ k ∈ V := hmem k (fun g hg => hfix k g hg.2)
  refine ⟨G, hGSG, hfG, ?_, hVdim⟩
  intro a g hg
  fin_cases a
  · exact hfix i g (hGsub g hg.1 hg.2)
  · exact hfix j g hg.1
  · exact hfix k g hg.2

end NNCommon

section Fine
variable {n : ℕ}

def TriOK (p1 p2 p3 : Mat n) : Prop := ∀ X : Mat n, X.PosSemidef → ovl X p1 ≤ ovl X p2 + ovl X p3

def NNtrip (φ : Fin 3 → Ket n) : Prop :=
  (∀ i, IsStabilizerState (φ i)) ∧ (∀ i j, i ≠ j → ovl (proj (φ i)) (proj (φ j)) = 1 / 2)

def NNish (p1 p2 p3 : Mat n) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ φ : Fin 3 → Ket n, NNtrip φ ∧
    p1 = (c : ℂ) • proj (φ 0) ∧ p2 = (c : ℂ) • proj (φ 1) ∧ p3 = (c : ℂ) • proj (φ 2)

def Fine (p1 p2 p3 : Mat n) : Prop := NNish p1 p2 p3 ∨ TriOK p1 p2 p3

def Good (ρ : Mat n) : Prop :=
  ρ.PosSemidef ∧ ∀ ψ₁ ψ₂ ψ₃ : Ket n, IsNNTriple ψ₁ ψ₂ ψ₃ →
    ovl ρ (proj ψ₁) ≤ ovl ρ (proj ψ₂) + ovl ρ (proj ψ₃)

lemma ovl_smul_right (X A : Mat n) (c : ℝ) : ovl X ((c : ℂ) • A) = c * ovl X A := by
  unfold ovl
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma NNtrip_iff (ψ₁ ψ₂ ψ₃ : Ket n) : IsNNTriple ψ₁ ψ₂ ψ₃ ↔ NNtrip ![ψ₁, ψ₂, ψ₃] := by
  constructor
  · rintro ⟨h1, h2, h3, h12, h23, h13⟩
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [ovl_proj_comm]
  · rintro ⟨hs, ho⟩
    exact ⟨hs 0, hs 1, hs 2, ho 0 1 (by decide), ho 1 2 (by decide), ho 0 2 (by decide)⟩

lemma good_fine {ρ : Mat n} (hρ : Good ρ) {p1 p2 p3 : Mat n} (h : Fine p1 p2 p3) :
    ovl ρ p1 ≤ ovl ρ p2 + ovl ρ p3 := by
  rcases h with ⟨c, hc, φ, hφ, rfl, rfl, rfl⟩ | h
  · rw [ovl_smul_right, ovl_smul_right, ovl_smul_right, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hT : IsNNTriple (φ 0) (φ 1) (φ 2) := by
      rw [NNtrip_iff]
      have : ![φ 0, φ 1, φ 2] = φ := by funext i; fin_cases i <;> rfl
      rw [this]; exact hφ
    exact hρ.2 _ _ _ hT
  · exact h ρ hρ.1

lemma triOK_of_eq12 {p1 p3 : Mat n} (hp3 : ∀ X : Mat n, X.PosSemidef → 0 ≤ ovl X p3) :
    TriOK p1 p1 p3 := fun X hX => by linarith [hp3 X hX]

lemma proj_smul (c : ℂ) (v : Ket n) : proj (c • v) = (c * star c) • proj v := by
  unfold proj
  ext x y
  simp [Matrix.vecMulVec_apply, Matrix.smul_apply]
  ring

lemma ovl_proj_smul_left (c : ℂ) (u v : Ket n) :
    ovl (proj (c • u)) (proj v) = Complex.normSq c * ovl (proj u) (proj v) := by
  rw [ovl_proj, ovl_proj, star_smul, smul_dotProduct, smul_eq_mul, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj]

lemma ovl_proj_smul_right (c : ℂ) (u v : Ket n) :
    ovl (proj u) (proj (c • v)) = Complex.normSq c * ovl (proj u) (proj v) := by
  rw [ovl_proj_comm, ovl_proj_smul_left, ovl_proj_comm]

lemma normSq_sqrt2 : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)) = 2 := by
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

end Fine

section MeasFine
variable {n : ℕ} {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
include hP hH

lemma ipC (χ : Ket n) (hu : star χ ⬝ᵥ χ = 1) (h0 : star χ ⬝ᵥ (P *ᵥ χ) = 0) (t : Bool) :
    star χ ⬝ᵥ (pauliProjector P t *ᵥ χ) = 1 / 2 := by
  unfold pauliProjector
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_smul, h0, hu]
  simp

lemma ip_sym (t : Bool) (u w : Ket n) :
    star u ⬝ᵥ (pauliProjector P t *ᵥ w) = star (pauliProjector P t *ᵥ u) ⬝ᵥ w :=
  dot_herm _ (pauliProjector_herm hH t) u w

lemma Pv_idem (t : Bool) (w : Ket n) : pauliProjector P t *ᵥ (pauliProjector P t *ᵥ w) = pauliProjector P t *ᵥ w := by
  rw [Matrix.mulVec_mulVec, pauliProjector_idem hP hH]

lemma Pv_orth (t : Bool) (w : Ket n) : pauliProjector P (!t) *ᵥ (pauliProjector P t *ᵥ w) = 0 := by
  rw [Matrix.mulVec_mulVec, pauliProjector_orth' hP hH, Matrix.zero_mulVec]

lemma ip_PP (t : Bool) (u w : Ket n) :
    star (pauliProjector P t *ᵥ u) ⬝ᵥ (pauliProjector P t *ᵥ w) = star u ⬝ᵥ (pauliProjector P t *ᵥ w) := by
  rw [← ip_sym hP hH, Pv_idem hP hH]

lemma ip_PP' (t : Bool) (u w : Ket n) :
    star (pauliProjector P (!t) *ᵥ u) ⬝ᵥ (pauliProjector P t *ᵥ w) = 0 := by
  rw [← ip_sym hP hH, Pv_orth hP hH, dotProduct_zero]

/-- the unit vector `√2 Π χ`. -/
lemma unitC (χ : Ket n) (hu : star χ ⬝ᵥ χ = 1) (h0 : star χ ⬝ᵥ (P *ᵥ χ) = 0) (t : Bool) :
    star (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P t *ᵥ χ)) ⬝ᵥ
      (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P t *ᵥ χ)) = 1 := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, ip_PP hP hH, ipC hP hH χ hu h0, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have : star (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this]; norm_num

end MeasFine

section MeasFine2
variable {n : ℕ} {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
  (χ : Fin 3 → Ket n) (hχ : NNtrip χ)
include hP hH hχ

lemma nn_unit (i : Fin 3) : star (χ i) ⬝ᵥ χ i = 1 := dot_self_one _ (hχ.1 i).1

lemma nn_ov (i j : Fin 3) (hij : i ≠ j) : Complex.normSq (star (χ i) ⬝ᵥ χ j) = 1 / 2 := by
  rw [← ovl_proj]; exact hχ.2 i j hij

lemma SL_AB (i j : Fin 3) (hij : i ≠ j) (hA : pauliProjector P s *ᵥ χ i = χ i) :
    pauliProjector P s *ᵥ χ j ≠ 0 := by
  intro h0
  have h1 : star (χ i) ⬝ᵥ (pauliProjector P s *ᵥ χ j) = star (χ i) ⬝ᵥ χ j := by
    rw [ip_sym hP hH, hA]
  rw [h0, dotProduct_zero] at h1
  have := nn_ov hP hH χ hχ i j hij
  rw [← h1] at this
  simp at this

lemma SL_AC (i j : Fin 3) (hij : i ≠ j) (hA : pauliProjector P s *ᵥ χ i = χ i)
    (hC : star (χ j) ⬝ᵥ (P *ᵥ χ j) = 0) :
    proj (pauliProjector P s *ᵥ χ j) = (1 / 2 : ℂ) • proj (χ i) := by
  have hφ := unitC hP hH (χ j) (nn_unit hP hH χ hχ j) hC s
  have hip : Complex.normSq (star (χ i) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P s *ᵥ χ j))) = 1 := by
    rw [dotProduct_smul, ip_sym hP hH, hA, smul_eq_mul, Complex.normSq_mul, normSq_sqrt2,
      nn_ov hP hH χ hχ i j hij]; norm_num
  have heq := proj_eq_of_full _ _ hφ (nn_unit hP hH χ hχ i) hip
  rw [proj_smul] at heq
  rw [← heq, smul_smul]
  have : star (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [mul_comm (((Real.sqrt 2 : ℝ) : ℂ)), this]; norm_num

lemma ovl_phi (i j : Fin 3) (t : Bool) :
    ovl (proj (χ i)) (proj (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P t *ᵥ χ j))) =
      2 * Complex.normSq (star (pauliProjector P t *ᵥ χ i) ⬝ᵥ χ j) := by
  rw [ovl_proj_smul_right, normSq_sqrt2, ovl_proj, ip_sym hP hH]

lemma SL_AAC (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hAi : pauliProjector P s *ᵥ χ i = χ i) (hAj : pauliProjector P s *ᵥ χ j = χ j)
    (hC : star (χ k) ⬝ᵥ (P *ᵥ χ k) = 0)
    (hstab : IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P (!s) *ᵥ χ k))) : False := by
  have hz : ∀ a, pauliProjector P s *ᵥ χ a = χ a → pauliProjector P (!s) *ᵥ χ a = 0 := by
    intro a ha
    rw [← ha, Pv_orth hP hH]
  have h0 := ovl_phi hP hH χ hχ i k (!s)
  rw [hz i hAi] at h0
  simp only [star_zero, zero_dotProduct, map_zero, mul_zero] at h0
  have h2 := TriangleMagic.lemma_2 χ _ hχ.1 hstab hχ.2 i j k hij hik hjk h0
  rw [ovl_phi hP hH χ hχ j k (!s), hz j hAj, ovl_phi hP hH χ hχ k k (!s), ← ip_sym hP hH,
    ipC hP hH (χ k) (nn_unit hP hH χ hχ k) hC] at h2
  simp at h2

lemma SL_CB (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hC : star (χ i) ⬝ᵥ (P *ᵥ χ i) = 0)
    (hstab : IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P s *ᵥ χ i)))
    (hB : pauliProjector P s *ᵥ χ j = 0) :
    2 * Complex.normSq (star (pauliProjector P s *ᵥ χ k) ⬝ᵥ χ i) = 1 / 2 := by
  have h0 := ovl_phi hP hH χ hχ j i s
  rw [hB] at h0
  simp only [star_zero, zero_dotProduct, map_zero, mul_zero] at h0
  have h2 := TriangleMagic.lemma_2 χ _ hχ.1 hstab hχ.2 j i k (Ne.symm hij) hjk hik h0
  rw [ovl_phi hP hH χ hχ i i s, ovl_phi hP hH χ hχ k i s, ← ip_sym hP hH,
    ipC hP hH (χ i) (nn_unit hP hH χ hχ i) hC] at h2
  rw [← h2]; norm_num

end MeasFine2

section MeasCCC
variable {n : ℕ} {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
  (χ : Fin 3 → Ket n) (hχ : NNtrip χ)
include hP hH hχ

lemma avgP_comm_mul {G : Set (Mat n)} (hfG : G.Finite) (M : Mat n) (hc : ∀ g ∈ G, g * M = M * g) :
    avgP G hfG * M = M * avgP G hfG := by
  unfold avgP
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g hg => hc g ((Set.Finite.mem_toFinset hfG).mp hg)

lemma CCC_anti {G : Set (Mat n)} (hG : SG G) (hfix : ∀ a, ∀ g ∈ G, g *ᵥ χ a = χ a)
    {a : Mat n} (ha : a ∈ G) (hanti : a * P = -(P * a)) (x y : Fin 3) :
    star (χ x) ⬝ᵥ (P *ᵥ χ y) = 0 := by
  have hah : aᴴ = a := hG.herm ha
  have h1 : star (χ x) ⬝ᵥ (P *ᵥ χ y) = -(star (χ x) ⬝ᵥ (P *ᵥ χ y)) := by
    calc star (χ x) ⬝ᵥ (P *ᵥ χ y) = star (χ x) ⬝ᵥ (P *ᵥ (a *ᵥ χ y)) := by rw [hfix y a ha]
      _ = star (χ x) ⬝ᵥ ((P * a) *ᵥ χ y) := by rw [Matrix.mulVec_mulVec]
      _ = star (χ x) ⬝ᵥ (-(a * P) *ᵥ χ y) := by rw [hanti, neg_neg]
      _ = -(star (χ x) ⬝ᵥ (a *ᵥ (P *ᵥ χ y))) := by
          rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]
      _ = -(star (a *ᵥ χ x) ⬝ᵥ (P *ᵥ χ y)) := by rw [dot_herm a hah]
      _ = -(star (χ x) ⬝ᵥ (P *ᵥ χ y)) := by rw [hfix x a ha]
  have h2 : (2 : ℂ) * (star (χ x) ⬝ᵥ (P *ᵥ χ y)) = 0 := by linear_combination h1
  simpa using h2

lemma ipPP_half (x y : Fin 3) (h0 : star (χ x) ⬝ᵥ (P *ᵥ χ y) = 0) :
    star (pauliProjector P s *ᵥ χ x) ⬝ᵥ (pauliProjector P s *ᵥ χ y) = (1 / 2 : ℂ) * (star (χ x) ⬝ᵥ χ y) := by
  rw [ip_PP hP hH]
  unfold pauliProjector
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_smul, h0]
  simp

end MeasCCC

section MeasMain
variable {n : ℕ} {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
  (χ : Fin 3 → Ket n) (hχ : NNtrip χ)

lemma sq2_mul_conj : ((Real.sqrt 2 : ℝ) : ℂ) * star (((Real.sqrt 2 : ℝ) : ℂ)) = 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma projC (v : Ket n) : proj v = ((1 / 2 : ℝ) : ℂ) • proj (((Real.sqrt 2 : ℝ) : ℂ) • v) := by
  rw [proj_smul, sq2_mul_conj, smul_smul]; norm_num

lemma parallel_proj (u w : Ket n) (hu : star u ⬝ᵥ u = 1 / 2) (hw : star w ⬝ᵥ w = 1 / 2)
    (huw : Complex.normSq (star w ⬝ᵥ u) = 1 / 4) : proj u = proj w := by
  have h1 : star (((Real.sqrt 2 : ℝ) : ℂ) • u) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ) • u) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (star _), sq2_mul_conj]; norm_num
  have h2 : star (((Real.sqrt 2 : ℝ) : ℂ) • w) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ) • w) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (star _), sq2_mul_conj]; norm_num
  have h3 : Complex.normSq (star (((Real.sqrt 2 : ℝ) : ℂ) • w) ⬝ᵥ (((Real.sqrt 2 : ℝ) : ℂ) • u)) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, normSq_sqrt2, huw]; norm_num
  have := proj_eq_of_full _ _ h1 h2 h3
  rw [projC u, projC w, this]

include hP hH hχ

lemma ipCC (x : Fin 3) (hC : star (χ x) ⬝ᵥ (P *ᵥ χ x) = 0) (t : Bool) :
    star (pauliProjector P t *ᵥ χ x) ⬝ᵥ (pauliProjector P t *ᵥ χ x) = 1 / 2 := by
  rw [ip_PP hP hH, ipC hP hH (χ x) (nn_unit hP hH χ hχ x) hC]

lemma CCC_comm {G : Set (Mat n)} (hG : SG G) (hfG : G.Finite) (hfix : ∀ a, ∀ g ∈ G, g *ᵥ χ a = χ a)
    (hV : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP G hfG))) = 2)
    (hcomm : ∀ g ∈ G, g * P = P * g) (hC0 : star (χ 0) ⬝ᵥ (P *ᵥ χ 0) = 0)
    (hC1 : star (χ 1) ⬝ᵥ (P *ᵥ χ 1) = 0) :
    proj (pauliProjector P s *ᵥ χ 0) = proj (pauliProjector P s *ᵥ χ 1) := by
  set A := avgP G hfG with hA
  set V := LinearMap.range (Matrix.toLin' A) with hVdef
  have memV : ∀ v, A *ᵥ v = v → v ∈ V := fun v hv => ⟨v, by rw [Matrix.toLin'_apply, hv]⟩
  have hAP : A * P = P * A := avgP_comm_mul hP hH χ hχ hfG P hcomm
  have hAPi : ∀ t, A * pauliProjector P t = pauliProjector P t * A := by
    intro t
    unfold pauliProjector
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hAP]
  have hAχ : ∀ x, A *ᵥ χ x = χ x := fun x => avgP_fix hG hfG (χ x) (hfix x)
  have hAPv : ∀ t x, A *ᵥ (pauliProjector P t *ᵥ χ x) = pauliProjector P t *ᵥ χ x := by
    intro t x
    rw [Matrix.mulVec_mulVec, hAPi, ← Matrix.mulVec_mulVec, hAχ]
  set u := pauliProjector P s *ᵥ χ 0 with hu
  set u' := pauliProjector P (!s) *ᵥ χ 0 with hu'
  set v1 := pauliProjector P s *ᵥ χ 1 with hv1
  have huu : star u ⬝ᵥ u = 1 / 2 := ipCC hP hH χ hχ 0 hC0 s
  have hu'u' : star u' ⬝ᵥ u' = 1 / 2 := ipCC hP hH χ hχ 0 hC0 (!s)
  have hv1v1 : star v1 ⬝ᵥ v1 = 1 / 2 := ipCC hP hH χ hχ 1 hC1 s
  set c := (star u ⬝ᵥ v1) / (star u ⬝ᵥ u) with hc
  set w := v1 - c • u with hw
  have hwV : w ∈ V := memV w (by rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hAPv, hAPv])
  have huV : u ∈ V := memV u (hAPv s 0)
  have hu'V : u' ∈ V := memV u' (hAPv (!s) 0)
  have hu0 : u ≠ 0 := by intro h; rw [h] at huu; simp at huu
  have hu'0 : u' ≠ 0 := by intro h; rw [h] at hu'u'; simp at hu'u'
  have o_u'u : star u' ⬝ᵥ u = 0 := ip_PP' hP hH s (χ 0) (χ 0)
  have o_u'v : star u' ⬝ᵥ v1 = 0 := ip_PP' hP hH s (χ 0) (χ 1)
  have o12 : star u ⬝ᵥ u' = 0 := by rw [dot_conj, o_u'u, star_zero]
  have o13 : star u ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, huu]; field_simp; ring
  have o23 : star u' ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, o_u'u, o_u'v]; simp
  have hw0 : w = 0 := by
    by_contra hne
    exact three_orth V hV u u' w huV hu'V hwV hu0 hu'0 hne o12 o13 o23
  have hv1eq : v1 = c • u := by rw [hw] at hw0; exact sub_eq_zero.mp hw0
  have hcc : c * star c = 1 := by
    have := hv1v1
    rw [hv1eq, star_smul, smul_dotProduct, dotProduct_smul, huu, smul_eq_mul, smul_eq_mul] at this
    linear_combination (2 : ℂ) * this
  rw [hv1eq, proj_smul, hcc, one_smul]

end MeasMain

section MeasAssemble
variable {n : ℕ} {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
  (χ : Fin 3 → Ket n) (hχ : NNtrip χ)
include hP hH hχ

lemma proj_par_CB (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCi : star (χ i) ⬝ᵥ (P *ᵥ χ i) = 0)
    (hsi : IsStabilizerState (((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P s *ᵥ χ i)))
    (hB : pauliProjector P s *ᵥ χ j = 0) (hCk : star (χ k) ⬝ᵥ (P *ᵥ χ k) = 0) :
    proj (pauliProjector P s *ᵥ χ i) = proj (pauliProjector P s *ᵥ χ k) := by
  have h := SL_CB hP hH s χ hχ i j k hij hik hjk hCi hsi hB
  refine parallel_proj _ _ (ipCC hP hH χ hχ i hCi s) (ipCC hP hH χ hχ k hCk s) ?_
  rw [ip_PP hP hH, ip_sym hP hH]
  linarith

lemma meas_fine :
    Fine (proj (pauliProjector P s *ᵥ χ 0)) (proj (pauliProjector P s *ᵥ χ 1))
      (proj (pauliProjector P s *ᵥ χ 2)) := by
  have hnn : ∀ X : Mat n, X.PosSemidef → ∀ v : Ket n, 0 ≤ ovl X (proj v) := fun X hX v => ovl_proj_nonneg X hX v
  have ovl_half : ∀ X : Mat n, ovl X ((1 / 2 : ℂ) • proj (χ 0)) = (1 / 2) * ovl X (proj (χ 0)) := by
    intro X
    have := ovl_smul_right X (proj (χ 0)) (1 / 2)
    simpa using this
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases meas_type (χ 0) (hχ.1 0) hP hH s with A0 | B0 | ⟨C0, s0, s0'⟩
  · rcases meas_type (χ 1) (hχ.1 1) hP hH s with A1 | B1 | ⟨C1, s1, s1'⟩
    · rcases meas_type (χ 2) (hχ.1 2) hP hH s with A2 | B2 | ⟨C2, s2, s2'⟩
      · left
        refine ⟨1, zero_le_one, χ, hχ, ?_, ?_, ?_⟩ <;> simp [A0, A1, A2]
      · exact absurd B2 (SL_AB hP hH s χ hχ 0 2 h02 A0)
      · exact (SL_AAC hP hH s χ hχ 0 1 2 h01 h02 h12 A0 A1 C2 s2').elim
    · exact absurd B1 (SL_AB hP hH s χ hχ 0 1 h01 A0)
    · rcases meas_type (χ 2) (hχ.1 2) hP hH s with A2 | B2 | ⟨C2, s2, s2'⟩
      · exact (SL_AAC hP hH s χ hχ 0 2 1 h02 h01 h12.symm A0 A2 C1 s1').elim
      · exact absurd B2 (SL_AB hP hH s χ hχ 0 2 h02 A0)
      · right
        intro X hX
        rw [A0, SL_AC hP hH s χ hχ 0 1 h01 A0 C1, SL_AC hP hH s χ hχ 0 2 h02 A0 C2, ovl_half]
        linarith
  · right
    intro X hX
    rw [B0]
    have h0 : ovl X (proj (0 : Ket n)) = 0 := by simp [ovl, proj]
    rw [h0]
    linarith [hnn X hX (pauliProjector P s *ᵥ χ 1), hnn X hX (pauliProjector P s *ᵥ χ 2)]
  · rcases meas_type (χ 1) (hχ.1 1) hP hH s with A1 | B1 | ⟨C1, s1, s1'⟩
    · right
      intro X hX
      have e := SL_AC hP hH s χ hχ 1 0 h01.symm A1 C0
      rw [e, A1]
      have := ovl_smul_right X (proj (χ 1)) (1 / 2)
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at this
      rw [this]
      linarith [hnn X hX (χ 1), hnn X hX (pauliProjector P s *ᵥ χ 2)]
    · rcases meas_type (χ 2) (hχ.1 2) hP hH s with A2 | B2 | ⟨C2, s2, s2'⟩
      · right
        intro X hX
        have e := SL_AC hP hH s χ hχ 2 0 h02.symm A2 C0
        rw [e, A2]
        have := ovl_smul_right X (proj (χ 2)) (1 / 2)
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at this
        rw [this]
        linarith [hnn X hX (χ 2), hnn X hX (pauliProjector P s *ᵥ χ 1)]
      · exfalso
        have h := SL_CB hP hH s χ hχ 0 1 2 h01 h02 h12 C0 s0 B1
        rw [B2] at h
        simp at h
      · right
        intro X hX
        rw [proj_par_CB hP hH s χ hχ 0 1 2 h01 h02 h12 C0 s0 B1 C2]
        linarith [hnn X hX (pauliProjector P s *ᵥ χ 1)]
    · rcases meas_type (χ 2) (hχ.1 2) hP hH s with A2 | B2 | ⟨C2, s2, s2'⟩
      · right
        intro X hX
        have e := SL_AC hP hH s χ hχ 2 0 h02.symm A2 C0
        rw [e, A2]
        have := ovl_smul_right X (proj (χ 2)) (1 / 2)
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at this
        rw [this]
        linarith [hnn X hX (χ 2), hnn X hX (pauliProjector P s *ᵥ χ 1)]
      · right
        intro X hX
        rw [proj_par_CB hP hH s χ hχ 0 2 1 h02 h01 h12.symm C0 s0 B2 C1]
        linarith [hnn X hX (pauliProjector P s *ᵥ χ 2)]
      · obtain ⟨G, hG, hfG, hfix, hV⟩ := nn_common χ hχ.1 hχ.2
        by_cases hanti : ∃ a ∈ G, a * P = -(P * a)
        · obtain ⟨a, ha, hanti⟩ := hanti
          left
          refine ⟨1 / 2, by norm_num, fun x => ((Real.sqrt 2 : ℝ) : ℂ) • (pauliProjector P s *ᵥ χ x),
            ⟨fun x => ?_, fun x y hxy => ?_⟩, ?_, ?_, ?_⟩
          · fin_cases x
            · exact s0
            · exact s1
            · exact s2
          · rw [ovl_proj, star_smul, smul_dotProduct, dotProduct_smul,
              ipPP_half hP hH s χ hχ x y (CCC_anti hP hH χ hχ hG hfix ha hanti x y), smul_eq_mul,
              smul_eq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.star_def,
              Complex.normSq_conj, normSq_sqrt2, ← ovl_proj, hχ.2 x y hxy]
            norm_num
          · exact projC _
          · exact projC _
          · exact projC _
        · push Not at hanti
          have hcomm : ∀ g ∈ G, g * P = P * g := by
            intro g hg
            rcases pauliGroup_comm (hG.1 hg) hP with h | h
            · exact h
            · exact absurd h (hanti g hg)
          right
          intro X hX
          rw [CCC_comm hP hH s χ hχ hG hfG hfix hV hcomm C0 C1]
          linarith [hnn X hX (pauliProjector P s *ᵥ χ 2)]

end MeasAssemble

section GoodSteps
variable {n : ℕ}

lemma ovl_conj_herm (X A M : Mat n) (hM : Mᴴ = M) : ovl X (M * A * M) = ovl (M * X * M) A := by
  unfold ovl
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

lemma psd_conj_herm {X : Mat n} (hX : X.PosSemidef) (M : Mat n) (hM : Mᴴ = M) : (M * X * M).PosSemidef := by
  have := hX.conjTranspose_mul_mul_same M
  rwa [hM] at this

lemma fine_smul {p1 p2 p3 : Mat n} (h : Fine p1 p2 p3) (c : ℝ) (hc : 0 ≤ c) :
    Fine ((c : ℂ) • p1) ((c : ℂ) • p2) ((c : ℂ) • p3) := by
  rcases h with ⟨d, hd, φ, hφ, rfl, rfl, rfl⟩ | h
  · left
    refine ⟨c * d, mul_nonneg hc hd, φ, hφ, ?_, ?_, ?_⟩ <;> rw [smul_smul] <;> push_cast <;> rfl
  · right
    intro X hX
    rw [ovl_smul_right, ovl_smul_right, ovl_smul_right]
    have := h X hX
    nlinarith

lemma fine_conj {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
    {p1 p2 p3 : Mat n} (h : Fine p1 p2 p3) :
    Fine (pauliProjector P s * p1 * pauliProjector P s) (pauliProjector P s * p2 * pauliProjector P s)
      (pauliProjector P s * p3 * pauliProjector P s) := by
  have hM := pauliProjector_herm hH s
  rcases h with ⟨c, hc, φ, hφ, rfl, rfl, rfl⟩ | h
  · have h1 := meas_fine hP hH s φ hφ
    have h2 := fine_smul h1 c hc
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [← proj_mulVec_herm _ hM, ← proj_mulVec_herm _ hM, ← proj_mulVec_herm _ hM]
    exact h2
  · right
    intro X hX
    rw [ovl_conj_herm _ _ _ hM, ovl_conj_herm _ _ _ hM, ovl_conj_herm _ _ _ hM]
    exact h _ (psd_conj_herm hX _ hM)

lemma fine_nn (ψ : Fin 3 → Ket n) (hψ : NNtrip ψ) : Fine (proj (ψ 0)) (proj (ψ 1)) (proj (ψ 2)) :=
  Or.inl ⟨1, zero_le_one, ψ, hψ, by simp, by simp, by simp⟩

lemma good_measure {P : Mat n} (hP : P ∈ pauliGroup (Fin n)) (hH : P.IsHermitian) (s : Bool)
    {ρ : Mat n} (hρ : Good ρ) : Good (pauliProjector P s * ρ * pauliProjector P s) := by
  have hM := pauliProjector_herm hH s
  refine ⟨psd_conj_herm hρ.1 _ hM, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
  rw [NNtrip_iff] at hT
  have hf := fine_conj hP hH s (fine_nn _ hT)
  have := good_fine hρ hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at this
  rw [← ovl_conj_herm _ _ _ hM, ← ovl_conj_herm _ _ _ hM, ← ovl_conj_herm _ _ _ hM]
  exact this

lemma good_smul {ρ : Mat n} (hρ : Good ρ) (c : ℝ) (hc : 0 ≤ c) : Good ((c : ℂ) • ρ) := by
  refine ⟨hρ.1.smul (by exact_mod_cast hc), fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
  have h := hρ.2 ψ₁ ψ₂ ψ₃ hT
  have e : ∀ A : Mat n, ovl ((c : ℂ) • ρ) A = c * ovl ρ A := by
    intro A; unfold ovl; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [e, e, e]
  nlinarith

lemma good_add {ρ ρ' : Mat n} (hρ : Good ρ) (hρ' : Good ρ') : Good (ρ + ρ') := by
  refine ⟨hρ.1.add hρ'.1, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
  have h := hρ.2 ψ₁ ψ₂ ψ₃ hT
  have h' := hρ'.2 ψ₁ ψ₂ ψ₃ hT
  have e : ∀ A : Mat n, ovl (ρ + ρ') A = ovl ρ A + ovl ρ' A := by
    intro A; unfold ovl; rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [e, e, e]
  linarith

end GoodSteps

section Cliff
variable {n : ℕ}

lemma sumsq_dot (v : Ket n) : ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj']

lemma unitary_dot {U : Mat n} (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (u v : Ket n) :
    star (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = star u ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mulVec]

lemma unitary_sumsq {U : Mat n} (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (v : Ket n) :
    ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h : ((∑ x, ‖(U *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = ((∑ x, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sumsq_dot, sumsq_dot, unitary_dot hU]
  exact_mod_cast h

lemma clifford_star {U : Mat n} (hU : IsClifford U) : IsClifford (star U) := by
  refine ⟨Unitary.star_mem hU.1, fun P hP => ?_⟩
  have hmaps : Set.MapsTo (fun Q => U * Q * star U) (pauliGroup (Fin n)) (pauliGroup (Fin n)) :=
    fun Q hQ => hU.2 Q hQ
  have hinj : Set.InjOn (fun Q => U * Q * star U) (pauliGroup (Fin n)) := by
    intro Q _ Q' _ h
    simp only at h
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
    calc Q = star U * (U * Q * star U) * U := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = star U * (U * Q' * star U) * U := by rw [h]
      _ = Q' := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hbij := ((pauliGroup_finite (Fin n)).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj
  obtain ⟨Q, hQ, hQe⟩ := hbij.surjOn hP
  simp only at hQe
  rw [star_star, ← hQe]
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  exact hQ

lemma clifford_stab {U : Mat n} (hU : IsClifford U) {ψ : Ket n} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (U *ᵥ ψ) := by
  obtain ⟨S, hS, hcS, hfS⟩ := stab_data hψ
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  have hinj : Set.InjOn (fun g => U * g * star U) S := by
    intro g _ g' _ h
    simp only at h
    calc g = star U * (U * g * star U) * U := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      _ = star U * (U * g' * star U) * U := by rw [h]
      _ = g' := by
          simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  refine ⟨by rw [unitary_sumsq hU.1]; exact hψ.1, (fun g => U * g * star U) '' S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; exact hU.2 g (hS.1 hg)
  · exact ⟨1, hS.2.1, by simp [hUU']⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    refine ⟨g * h, hS.2.2.1 _ hg _ hh, ?_⟩
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    show U * g * star U * (U * h * star U) = U * h * star U * (U * g * star U)
    have e : ∀ a b : Mat n, U * a * star U * (U * b * star U) = U * (a * b) * star U := by
      intro a b; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
    rw [e, e, (hS.2.2.2.1 _ hg _ hh).eq]
  · rintro ⟨g, hg, he⟩
    simp only at he
    have : g = -1 := by
      calc g = star U * (U * g * star U) * U := by
            simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
        _ = -1 := by rw [he]; simp [hUU]
    exact hS.2.2.2.2 (this ▸ hg)
  · rw [Set.ncard_image_of_injOn hinj, hcS]
  · rintro _ ⟨g, hg, rfl⟩
    show (U * g * star U) *ᵥ (U *ᵥ ψ) = U *ᵥ ψ
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hfS g hg]

lemma good_clifford {U : Mat n} (hU : IsClifford U) {ρ : Mat n} (hρ : Good ρ) : Good (U * ρ * star U) := by
  have hUs := clifford_star hU
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU.1
  refine ⟨?_, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
  · have := hρ.1.mul_mul_conjTranspose_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  · have key : ∀ ψ : Ket n, ovl (U * ρ * star U) (proj ψ) = ovl ρ (proj (star U *ᵥ ψ)) := by
      intro ψ
      unfold ovl proj
      rw [trace_mul_vecMulVec, trace_mul_vecMulVec]
      congr 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        ← Matrix.star_eq_conjTranspose, star_star]
    rw [key, key, key]
    obtain ⟨h1, h2, h3, h12, h23, h13⟩ := hT
    have hov : ∀ a b : Ket n, ovl (proj (star U *ᵥ a)) (proj (star U *ᵥ b)) = ovl (proj a) (proj b) := by
      intro a b
      rw [ovl_proj, ovl_proj, unitary_dot hUs.1]
    exact hρ.2 _ _ _ ⟨clifford_stab hUs h1, clifford_stab hUs h2, clifford_stab hUs h3,
      by rw [hov]; exact h12, by rw [hov]; exact h23, by rw [hov]; exact h13⟩

end Cliff

section Discard
variable {m k : ℕ}

lemma tensorQ_sum_right (A : Mat m) (B : (Fin k → Bool) → Mat k) :
    tensorQ A (∑ z, B z) = ∑ z, tensorQ A (B z) := by
  ext x y
  simp only [tensorQ_apply, Matrix.sum_apply, Finset.mul_sum]

lemma ovl_sum_right {N : ℕ} (X : Mat N) {ι : Type} (s : Finset ι) (A : ι → Mat N) :
    ovl X (∑ i ∈ s, A i) = ∑ i ∈ s, ovl X (A i) := by
  unfold ovl
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- `I ⊗ ⟨z|`. -/
def Kz (z : Fin k → Bool) : Matrix (Fin m → Bool) (Fin (m + k) → Bool) ℂ :=
  fun x y => if splitEquiv m k y = (x, z) then 1 else 0

lemma ptrace_eq_sum (ρ : Mat (m + k)) :
    ptraceRight ρ = ∑ z, Kz (m := m) (k := k) z * ρ * (Kz (m := m) (k := k) z)ᴴ := by
  ext x x'
  rw [Matrix.sum_apply]
  simp only [ptraceRight, WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Kz]
  rw [Finset.sum_eq_single ((splitEquiv m k).symm (x', z))]
  · rw [Finset.sum_eq_single ((splitEquiv m k).symm (x, z))]
    · simp
    · intro b _ hb
      have : ¬ splitEquiv m k b = (x, z) := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · simp
  · intro b _ hb
    have : ¬ splitEquiv m k b = (x', z) := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · simp

lemma good_discard {ρ : Mat (m + k)} (hρ : Good ρ) : Good (ptraceRight ρ) := by
  refine ⟨?_, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
  · rw [ptrace_eq_sum]
    exact Matrix.posSemidef_sum _ fun z _ => hρ.1.mul_mul_conjTranspose_same _
  · have key : ∀ ψ : Ket m, ovl (ptraceRight ρ) (proj ψ) = ∑ z, ovl ρ (proj (tensorV ψ (bvec z))) := by
      intro ψ
      rw [ovl_ptrace, ← sum_proj_bvec, tensorQ_sum_right, ovl_sum_right]
      simp only [proj_tensorV]
    rw [key, key, key, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    obtain ⟨h1, h2, h3, h12, h23, h13⟩ := hT
    have hb : star (bvec z : Ket k) ⬝ᵥ bvec z = 1 := by
      simp [dotProduct, bvec]
    have hov : ∀ a b : Ket m, ovl (proj (tensorV a (bvec z))) (proj (tensorV b (bvec z))) =
        ovl (proj a) (proj b) := by
      intro a b
      rw [ovl_proj, ovl_proj, dot_tensorV, hb, mul_one]
    exact hρ.2 _ _ _ ⟨tensorV_stab h1 (bvec_stab z), tensorV_stab h2 (bvec_stab z),
      tensorV_stab h3 (bvec_stab z), by rw [hov]; exact h12, by rw [hov]; exact h23, by rw [hov]; exact h13⟩

end Discard

section Factor
variable {m k : ℕ}

lemma joinW_split (W : PauliWord (Fin (m + k))) :
    W = joinW (fun i => W (Fin.castAdd k i)) (fun j => W (Fin.natAdd m j)) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp [joinW]

lemma pauliOp_split (W : PauliWord (Fin (m + k))) :
    pauliOp W = tensorQ (pauliOp (fun i => W (Fin.castAdd k i))) (pauliOp (fun j => W (Fin.natAdd m j))) := by
  rw [tensorQ_pauliOp, ← joinW_split]

lemma tensorQ_inj_left {A B : Mat m} (h : tensorQ A (1 : Mat k) = tensorQ B 1) : A = B := by
  ext x x'
  have := congrFun (congrFun h ((splitEquiv m k).symm (x, fun _ => false)))
    ((splitEquiv m k).symm (x', fun _ => false))
  rw [tensorQ_apply, tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq,
    mul_one, mul_one] at this
  exact this

lemma tensorQ_inj_right {A : Mat m} (hA : A ≠ 0) {B C : Mat k} (h : tensorQ A B = tensorQ A C) : B = C := by
  obtain ⟨x, x', hx⟩ : ∃ x x', A x x' ≠ 0 := by
    by_contra hc; push Not at hc; exact hA (Matrix.ext hc)
  ext y y'
  have := congrFun (congrFun h ((splitEquiv m k).symm (x, y))) ((splitEquiv m k).symm (x', y'))
  simp only [tensorQ_apply, Equiv.apply_symm_apply] at this
  exact mul_left_cancel₀ hx this

lemma tensorV_inj_left {u u' : Ket m} {φ : Ket k} (hφ : φ ≠ 0) (h : tensorV u φ = tensorV u' φ) : u = u' := by
  obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
    by_contra hc; push Not at hc; exact hφ (funext hc)
  funext x
  have := congrFun h ((splitEquiv m k).symm (x, y))
  rw [tensorV_symm, tensorV_symm] at this
  exact mul_right_cancel₀ hy this

lemma one_mem_pauli {Q : Type} [Fintype Q] [DecidableEq Q] : (1 : Op Q) ∈ pauliGroup Q :=
  ⟨0, 0, by simp [pauliOp_zero]⟩

lemma pauliOp_ne_neg_one {Q : Type} [Fintype Q] [DecidableEq Q] (W : PauliWord Q) : pauliOp W ≠ -1 := by
  intro h
  by_cases hW : W = 0
  · subst hW
    rw [pauliOp_zero] at h
    have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    simp at this; norm_num at this
  · have h1 := trace_pauliOp_ne W hW
    rw [h, Matrix.trace_neg, Matrix.trace_one] at h1
    simp at h1

lemma vec_ne_zero_of_sumsq {Q : Type} [Fintype Q] [DecidableEq Q] {v : (Q → Bool) → ℂ} (h : ∑ a, ‖v a‖ ^ 2 = 1) : v ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

lemma factor_stab {w : Ket m} {φ : Ket k} (hφ : IsStabilizerState φ) (hχ : IsStabilizerState (tensorV w φ)) :
    IsStabilizerState w := by
  obtain ⟨G, hG, hcG, hfG⟩ := stab_data hχ
  obtain ⟨T, hT, hcT, hfT⟩ := stab_data hφ
  have hφ0 : φ ≠ 0 := vec_ne_zero_of_sumsq hφ.1
  have hχ0 : tensorV w φ ≠ 0 := vec_ne_zero_of_sumsq hχ.1
  have hw : ∑ a, ‖w a‖ ^ 2 = 1 := by
    have := hχ.1; rw [normsq_tensorV, hφ.1, mul_one] at this; exact this
  have hfinG : G.Finite := hG.finite
  -- elements fixing χ commute with G
  have comm_of_fix : ∀ c ∈ pauliGroup (Fin (m + k)), c *ᵥ tensorV w φ = tensorV w φ →
      ∀ g ∈ G, g * c = c * g := by
    intro c hc hcf g hg
    rcases pauliGroup_comm (hG.1 hg) hc with h | h
    · exact h
    · exfalso
      have e : tensorV w φ = -(tensorV w φ) := by
        calc tensorV w φ = (g * c) *ᵥ tensorV w φ := by rw [← Matrix.mulVec_mulVec, hcf, hfG g hg]
          _ = -((c * g) *ᵥ tensorV w φ) := by rw [h, Matrix.neg_mulVec]
          _ = -(tensorV w φ) := by rw [← Matrix.mulVec_mulVec, hfG g hg, hcf]
      apply hχ0
      have : (2 : ℂ) • tensorV w φ = 0 := by rw [two_smul]; nth_rw 2 [e]; exact add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have mem_of_fix : ∀ c ∈ pauliGroup (Fin (m + k)), c * c = 1 → c *ᵥ tensorV w φ = tensorV w φ → c ∈ G := by
    intro c hc hcc hcf
    have hcm : c ≠ -1 := by
      intro h; rw [h, Matrix.neg_mulVec, Matrix.one_mulVec] at hcf
      apply hχ0
      have : (2 : ℂ) • tensorV w φ = 0 := by rw [two_smul]; nth_rw 1 [← hcf]; exact neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rcases max_comm (tensorV w φ) G hG hfinG (by rw [hcG]) hfG hχ.1 hc hcc hcm (comm_of_fix c hc hcf) with h | h
    · exact h
    · exfalso
      have := hfG _ h
      rw [Matrix.neg_mulVec, hcf] at this
      apply hχ0
      have : (2 : ℂ) • tensorV w φ = 0 := by rw [two_smul]; nth_rw 1 [← this]; exact neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  -- step 1
  have h1T : ∀ t ∈ T, tensorQ (1 : Mat m) t ∈ G := by
    intro t ht
    refine mem_of_fix _ (tensorQ_pauliGroup one_mem_pauli (hT.1 ht)) ?_ ?_
    · rw [tensorQ_mul, Matrix.one_mul, hT.sq ht, tensorQ_one]
    · rw [tensorQ_mulVec, Matrix.one_mulVec, hfT t ht]
  -- the group H
  set H : Set (Mat m) := {a | tensorQ a (1 : Mat k) ∈ G} with hHdef
  have hHpauli : ∀ a ∈ H, a ∈ pauliGroup (Fin m) := by
    intro a ha
    obtain ⟨j, W, hW⟩ := hG.1 ha
    rw [pauliOp_split] at hW
    set W1 : PauliWord (Fin m) := fun i => W (Fin.castAdd k i)
    set W2 : PauliWord (Fin k) := fun j => W (Fin.natAdd m j)
    have e1 : tensorQ (a * pauliOp W1) (pauliOp W2) = (Complex.I ^ (j : ℕ)) • (1 : Mat (m + k)) := by
      rw [show tensorQ (a * pauliOp W1) (pauliOp W2) = tensorQ a 1 * tensorQ (pauliOp W1) (pauliOp W2) by
        rw [tensorQ_mul, Matrix.one_mul], hW, Matrix.smul_mul, tensorQ_mul, pauliOp_mul_self, pauliOp_mul_self,
        tensorQ_one]
    have e2 : tensorQ ((Complex.I ^ (j : ℕ))⁻¹ • (a * pauliOp W1)) (pauliOp W2) = 1 := by
      rw [tensorQ_smul_left, e1, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul]
    obtain ⟨c, hc1, hc2⟩ := kron_eq_one _ _ e2
    have hW2 : W2 = 0 := by
      by_contra hne
      have := trace_pauliOp_ne W2 hne
      rw [hc2, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at this
      have hc0 : c⁻¹ = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso; simp at h
      rw [hc0, zero_smul] at hc2
      exact pauliOp_ne_zero W2 hc2
    rw [hW2, pauliOp_zero] at hc2
    have hc : c = 1 := by
      have h5 := congrFun (congrFun hc2 (fun _ => false)) (fun _ => false)
      simp at h5
      first | exact h5 | exact h5.symm | exact inv_eq_one.mp h5 | exact inv_eq_one.mp h5.symm
    rw [hc, one_smul] at hc1
    have : a = (Complex.I ^ (j : ℕ)) • pauliOp W1 := by
      have h3 : a * pauliOp W1 = (Complex.I ^ (j : ℕ)) • (1 : Mat m) := by
        have := congrArg (fun M => (Complex.I ^ (j : ℕ)) • M) hc1
        simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul] at this
        exact this
      calc a = a * pauliOp W1 * pauliOp W1 := by rw [Matrix.mul_assoc, pauliOp_mul_self, Matrix.mul_one]
        _ = (Complex.I ^ (j : ℕ)) • pauliOp W1 := by rw [h3, Matrix.smul_mul, Matrix.one_mul]
    exact ⟨j, W1, this⟩
  have hHSG : SG H := by
    refine ⟨hHpauli, by show tensorQ 1 1 ∈ G; rw [tensorQ_one]; exact hG.2.1, ?_, ?_, ?_⟩
    · intro a ha b hb
      show tensorQ (a * b) 1 ∈ G
      rw [← Matrix.mul_one (1 : Mat k), ← tensorQ_mul]
      exact hG.2.2.1 _ ha _ hb
    · intro a ha b hb
      have := (hG.2.2.2.1 _ ha _ hb).eq
      rw [tensorQ_mul, tensorQ_mul, Matrix.mul_one] at this
      exact tensorQ_inj_left this
    · intro h
      apply hG.2.2.2.2
      have : tensorQ (-1 : Mat m) (1 : Mat k) = -1 := by
        rw [show (-1 : Mat m) = (-1 : ℂ) • 1 by simp, tensorQ_smul_left, tensorQ_one]; simp
      rw [← this]; exact h
  have hHfix : ∀ a ∈ H, a *ᵥ w = w := by
    intro a ha
    have := hfG _ ha
    rw [tensorQ_mulVec, Matrix.one_mulVec] at this
    exact tensorV_inj_left hφ0 this
  -- counting
  have hinj : Set.InjOn (fun p : Mat m × Mat k => tensorQ p.1 p.2) (H ×ˢ T) := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩ ⟨a', t'⟩ ⟨ha', ht'⟩ heq
    simp only at heq
    have h1 : tensorQ (a' * a) (t' * t) = 1 := by
      rw [← tensorQ_mul, heq, tensorQ_mul, hHSG.sq ha', hT.sq ht', tensorQ_one]
    obtain ⟨c, hc1, hc2⟩ := kron_eq_one _ _ h1
    simp only [Prod.mk.injEq]
    exact ⟨hHSG.eq_of_mul_eq_smul ha ha' hc1, hT.eq_of_mul_eq_smul ht ht' hc2⟩
  have himg : (fun p : Mat m × Mat k => tensorQ p.1 p.2) '' (H ×ˢ T) = G := by
    ext g
    constructor
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      show tensorQ a t ∈ G
      have : tensorQ a t = tensorQ a 1 * tensorQ 1 t := by rw [tensorQ_mul, Matrix.mul_one, Matrix.one_mul]
      rw [this]; exact hG.2.2.1 _ ha _ (h1T t ht)
    · intro hg
      obtain ⟨j, W, hW⟩ := hG.1 hg
      rw [pauliOp_split] at hW
      set W1 : PauliWord (Fin m) := fun i => W (Fin.castAdd k i)
      set W2 : PauliWord (Fin k) := fun j => W (Fin.natAdd m j)
      have hcomT : ∀ t ∈ T, t * pauliOp W2 = pauliOp W2 * t := by
        intro t ht
        have h := (hG.2.2.2.1 _ hg _ (h1T t ht)).eq
        rw [hW, Matrix.smul_mul, Matrix.mul_smul, tensorQ_mul, tensorQ_mul, Matrix.mul_one, Matrix.one_mul] at h
        have h' := smul_right_injective _ (pow_ne_zero (j : ℕ) Complex.I_ne_zero) h
        exact (tensorQ_inj_right (pauliOp_ne_zero W1) h').symm
      have hT' := max_comm φ T hT hT.finite (by rw [hcT]) hfT hφ.1 (pauliOp_mem W2) (pauliOp_mul_self W2)
        (pauliOp_ne_neg_one W2) hcomT
      obtain ⟨ε, t, ht, hε, hεt⟩ : ∃ ε : ℂ, ∃ t ∈ T, ε * ε = 1 ∧ pauliOp W2 = ε • t := by
        rcases hT' with h | h
        · exact ⟨1, _, h, by norm_num, by simp⟩
        · exact ⟨-1, _, h, by norm_num, by simp⟩
      refine ⟨((ε * Complex.I ^ (j : ℕ)) • pauliOp W1, t), ⟨?_, ht⟩, ?_⟩
      · show tensorQ ((ε * Complex.I ^ (j : ℕ)) • pauliOp W1) 1 ∈ G
        have : tensorQ ((ε * Complex.I ^ (j : ℕ)) • pauliOp W1) 1 = g * tensorQ 1 t := by
          rw [hW, hεt, Matrix.smul_mul, tensorQ_smul_right, Matrix.smul_mul, tensorQ_mul, hT.sq ht,
            Matrix.mul_one, smul_smul, ← tensorQ_smul_left, mul_comm]
        rw [this]; exact hG.2.2.1 _ hg _ (h1T t ht)
      · show tensorQ ((ε * Complex.I ^ (j : ℕ)) • pauliOp W1) t = g
        rw [hW, hεt, tensorQ_smul_right, tensorQ_smul_left, smul_smul, mul_comm]
  have hcard : H.ncard = 2 ^ Fintype.card (Fin m) := by
    have := Set.ncard_image_of_injOn hinj
    rw [himg, Set.ncard_prod, hcT, hcG] at this
    simp only [Fintype.card_fin, pow_add] at this
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    rw [Fintype.card_fin]
    first | exact (Nat.eq_of_mul_eq_mul_right hpos this).symm | exact (Nat.eq_of_mul_eq_mul_right hpos this)
  exact ⟨hw, H, hHSG.1, hHSG.2.1, hHSG.2.2.1, hHSG.2.2.2.1, hHSG.2.2.2.2, hcard, hHfix⟩

end Factor

section Ancilla1
variable {m k : ℕ}

lemma tensorQ_psd {A : Mat m} {B : Mat k} (hA : A.PosSemidef) (hB : B.PosSemidef) : (tensorQ A B).PosSemidef := by
  unfold tensorQ
  rw [Matrix.reindex_apply]
  exact (hA.kronecker hB).submatrix _

/-- conjugate by a list of Pauli projectors (outcome `+1`). -/
noncomputable def conjL {N : ℕ} : List (Mat N) → Mat N → Mat N
  | [], p => p
  | t :: L, p => pauliProjector t true * conjL L p * pauliProjector t true

noncomputable def prodL {N : ℕ} : List (Mat N) → Mat N
  | [] => 1
  | t :: L => pauliProjector t true * prodL L

lemma fine_conjL {N : ℕ} (L : List (Mat N)) (hL : ∀ t ∈ L, t ∈ pauliGroup (Fin N) ∧ t.IsHermitian)
    {p1 p2 p3 : Mat N} (h : Fine p1 p2 p3) : Fine (conjL L p1) (conjL L p2) (conjL L p3) := by
  induction L with
  | nil => exact h
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    exact fine_conj ht.1 ht.2 true (ih fun u hu => hL u (List.mem_cons_of_mem t hu))

lemma pp_comm {N : ℕ} {t u : Mat N} (h : t * u = u * t) :
    pauliProjector t true * pauliProjector u true = pauliProjector u true * pauliProjector t true := by
  unfold pauliProjector
  simp only [if_true, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h]
  congr 1
  rw [smul_add, smul_add, smul_add, smul_add]
  abel

lemma prodL_comm {N : ℕ} (L : List (Mat N)) {t : Mat N} (h : ∀ u ∈ L, t * u = u * t) :
    pauliProjector t true * prodL L = prodL L * pauliProjector t true := by
  induction L with
  | nil => simp [prodL]
  | cons u L ih =>
    simp only [prodL]
    rw [← Matrix.mul_assoc, pp_comm (h u List.mem_cons_self), Matrix.mul_assoc,
      ih (fun v hv => h v (List.mem_cons_of_mem u hv)), Matrix.mul_assoc]

lemma conjL_eq {N : ℕ} (L : List (Mat N)) (hc : ∀ t ∈ L, ∀ u ∈ L, t * u = u * t) (p : Mat N) :
    conjL L p = prodL L * p * prodL L := by
  induction L with
  | nil => simp [conjL, prodL]
  | cons t L ih =>
    simp only [conjL, prodL]
    rw [ih (fun a ha b hb => hc a (List.mem_cons_of_mem t ha) b (List.mem_cons_of_mem t hb))]
    have := prodL_comm L (t := t) (fun u hu => hc t List.mem_cons_self u (List.mem_cons_of_mem t hu))
    simp only [Matrix.mul_assoc]
    rw [this]

end Ancilla1

section ProdFormula
variable {N : ℕ}

lemma comm_pp {t u : Mat N} (h : t * u = u * t) : t * pauliProjector u true = pauliProjector u true * t := by
  unfold pauliProjector
  simp only [if_true, one_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, h]

lemma comm_prodL (L : List (Mat N)) {t : Mat N} (h : ∀ u ∈ L, t * u = u * t) : t * prodL L = prodL L * t := by
  induction L with
  | nil => simp [prodL]
  | cons u L ih =>
    simp only [prodL]
    rw [← Matrix.mul_assoc, comm_pp (h u List.mem_cons_self), Matrix.mul_assoc,
      ih (fun v hv => h v (List.mem_cons_of_mem u hv)), Matrix.mul_assoc]

lemma prodL_absorb {T : Set (Mat N)} (hT : SG T) (L : List (Mat N)) (hL : ∀ t ∈ L, t ∈ T) :
    ∀ g ∈ L, prodL L * g = prodL L := by
  induction L with
  | nil => intro g hg; simp at hg
  | cons t L ih =>
    intro g hg
    simp only [prodL]
    rcases List.mem_cons.mp hg with rfl | hgL
    · rw [Matrix.mul_assoc, ← comm_prodL L (fun u hu => (hT.2.2.2.1 _ (hL g List.mem_cons_self) _
        (hL u (List.mem_cons_of_mem g hu))).eq), ← Matrix.mul_assoc]
      congr 1
      unfold pauliProjector
      simp only [if_true, one_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hT.sq (hL g List.mem_cons_self)]
      rw [add_comm]
    · rw [Matrix.mul_assoc, ih (fun u hu => hL u (List.mem_cons_of_mem t hu)) g hgL]

lemma prodL_avgP {T : Set (Mat N)} (hT : SG T) (hf : T.Finite) (L : List (Mat N)) (hL : ∀ t ∈ L, t ∈ T) :
    prodL L * avgP T hf = avgP T hf := by
  induction L with
  | nil => simp [prodL]
  | cons t L ih =>
    simp only [prodL]
    rw [Matrix.mul_assoc, ih (fun u hu => hL u (List.mem_cons_of_mem t hu))]
    unfold pauliProjector
    simp only [if_true, one_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      avgP_mul_left hT hf (hL t List.mem_cons_self)]
    rw [smul_add, ← add_smul]; norm_num

lemma prodL_eq_avgP {T : Set (Mat N)} (hT : SG T) (hf : T.Finite) :
    prodL hf.toFinset.toList = avgP T hf := by
  set L := hf.toFinset.toList
  have hL : ∀ t ∈ L, t ∈ T := fun t ht => (Set.Finite.mem_toFinset hf).mp (Finset.mem_toList.mp ht)
  have h1 := prodL_avgP hT hf L hL
  have h2 : prodL L * avgP T hf = prodL L := by
    unfold avgP
    rw [Matrix.mul_smul, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun g hg => prodL_absorb hT L hL g (Finset.mem_toList.mpr hg)), Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (card_ne_zero_of_SG hT hf), one_smul]
  rw [← h2, h1]

end ProdFormula

section Ancilla2
variable {m k : ℕ}

lemma tensorQ_one_pp (t : Mat k) :
    tensorQ (1 : Mat m) (pauliProjector t true) = pauliProjector (tensorQ (1 : Mat m) t) true := by
  unfold pauliProjector
  simp only [if_true, one_smul]
  rw [tensorQ_smul_right, tensorQ_add_right, tensorQ_one]

lemma tensorQ_one_prodL (L : List (Mat k)) :
    tensorQ (1 : Mat m) (prodL L) = prodL (L.map (tensorQ (1 : Mat m))) := by
  induction L with
  | nil => simp [prodL, tensorQ_one]
  | cons t L ih =>
    simp only [prodL, List.map_cons]
    rw [← ih, ← tensorQ_one_pp, tensorQ_mul, Matrix.one_mul]

/-- contraction `(I ⊗ ⟨φ|) χ`. -/
def contr (φ : Ket k) (χ : Ket (m + k)) : Ket m :=
  fun x => ∑ y, star (φ y) * χ ((splitEquiv m k).symm (x, y))

lemma tensorQ_one_proj_mulVec (φ : Ket k) (χ : Ket (m + k)) :
    tensorQ (1 : Mat m) (proj φ) *ᵥ χ = tensorV (contr φ χ) φ := by
  funext x
  simp only [Matrix.mulVec, dotProduct, tensorV, contr]
  rw [sum_split (f := fun y => tensorQ (1 : Mat m) (proj φ) x y * χ y)]
  rw [Finset.sum_eq_single (splitEquiv m k x).1]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq]
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  · intro a _ ha
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Matrix.one_apply_ne (Ne.symm ha)]
    simp
  · simp

lemma proj_idem {N : ℕ} (φ : Ket N) (hφ : star φ ⬝ᵥ φ = 1) : proj φ * proj φ = proj φ := by
  unfold proj
  rw [Matrix.vecMulVec_mul_vecMulVec, hφ, one_smul]

lemma ovl_tensorQ_proj (ρ : Mat m) (w : Ket m) (φ : Ket k) (hφ : star φ ⬝ᵥ φ = 1) :
    ovl (tensorQ ρ 1) (proj (tensorV w φ)) = ovl ρ (proj w) := by
  unfold ovl
  rw [proj_tensorV, tensorQ_mul, trace_tensorQ, Matrix.one_mul]
  have : (proj φ).trace = 1 := by
    unfold proj
    rw [Matrix.trace_vecMulVec, dotProduct_comm]
    simpa [dotProduct, mul_comm] using hφ
  rw [this, mul_one]

end Ancilla2

section Ancilla3
variable {m k : ℕ}

lemma proj_herm {N : ℕ} (v : Ket N) : (proj v)ᴴ = proj v := by
  unfold proj; rw [Matrix.conjTranspose_vecMulVec, star_star]

lemma fixed_of_proj_eq {N : ℕ} (M : Mat N) (hMh : Mᴴ = M) (hMM : M * M = M) (χ : Ket N)
    (hχ : star χ ⬝ᵥ χ = 1) (h : M * proj χ * M = proj χ) : M *ᵥ χ = χ := by
  have h1 : proj (M *ᵥ χ) = proj χ := by rw [proj_mulVec_herm M hMh, h]
  set v := M *ᵥ χ
  have vmv : ∀ a b c : Ket N, Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
    intro a b c
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h2 : χ = (star v ⬝ᵥ χ) • v := by
    have e1 : proj χ *ᵥ χ = χ := by
      unfold proj; rw [vmv, hχ, one_smul]
    have e2 : proj v *ᵥ χ = (star v ⬝ᵥ χ) • v := by
      unfold proj; rw [vmv]
    calc χ = proj χ *ᵥ χ := e1.symm
      _ = proj v *ᵥ χ := by rw [h1]
      _ = (star v ⬝ᵥ χ) • v := e2
  have h3 : M *ᵥ v = v := by
    show M *ᵥ (M *ᵥ χ) = M *ᵥ χ
    rw [Matrix.mulVec_mulVec, hMM]
  calc M *ᵥ χ = M *ᵥ ((star v ⬝ᵥ χ) • v) := by rw [← h2]
    _ = (star v ⬝ᵥ χ) • v := by rw [Matrix.mulVec_smul, h3]
    _ = χ := h2.symm

lemma good_ancilla_pure {ρ : Mat m} (hρ : Good ρ) {φ : Ket k} (hφ : IsStabilizerState φ) :
    Good (tensorQ ρ (proj φ)) := by
  have hφ1 : star φ ⬝ᵥ φ = 1 := dot_self_one φ hφ.1
  obtain ⟨T, hT, hcT, hfT⟩ := stab_data hφ
  have hfin : T.Finite := hT.finite
  have hproj : proj φ = avgP T hfin := proj_eq_avgP φ T hT hfin hcT hfT hφ.1
  set L := (hfin.toFinset.toList).map (tensorQ (1 : Mat m)) with hLdef
  set M := tensorQ (1 : Mat m) (proj φ) with hMdef
  have hM : M = prodL L := by rw [hMdef, hproj, ← prodL_eq_avgP hT hfin, tensorQ_one_prodL]
  have hmemT : ∀ t ∈ hfin.toFinset.toList, t ∈ T := fun t ht =>
    (Set.Finite.mem_toFinset hfin).mp (Finset.mem_toList.mp ht)
  have hLmem : ∀ t ∈ L, t ∈ pauliGroup (Fin (m + k)) ∧ t.IsHermitian := by
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    have ht0T := hmemT t0 ht0
    refine ⟨tensorQ_pauliGroup one_mem_pauli (hT.1 ht0T), ?_⟩
    show (tensorQ 1 t0)ᴴ = tensorQ 1 t0
    rw [tensorQ_conjTranspose, Matrix.conjTranspose_one, hT.herm ht0T]
  have hLcomm : ∀ t ∈ L, ∀ u ∈ L, t * u = u * t := by
    intro t ht u hu
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    rw [tensorQ_mul, tensorQ_mul, (hT.2.2.2.1 _ (hmemT t0 ht0) _ (hmemT u0 hu0)).eq]
  have hconj : ∀ p, conjL L p = M * p * M := fun p => by rw [conjL_eq L hLcomm, ← hM]
  have hMh : Mᴴ = M := by rw [hMdef, tensorQ_conjTranspose, Matrix.conjTranspose_one, proj_herm]
  have hMM : M * M = M := by rw [hMdef, tensorQ_mul, Matrix.one_mul, proj_idem φ hφ1]
  have key : ∀ ψ : Ket (m + k), ovl (tensorQ ρ (proj φ)) (proj ψ) = ovl (tensorQ ρ 1) (M * proj ψ * M) := by
    intro ψ
    rw [ovl_conj_herm _ _ _ hMh, hMdef, tensorQ_mul, tensorQ_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      proj_idem φ hφ1]
  have hX : (tensorQ ρ (1 : Mat k)).PosSemidef := tensorQ_psd hρ.1 Matrix.PosSemidef.one
  refine ⟨tensorQ_psd hρ.1 (Matrix.posSemidef_vecMulVec_self_star φ), fun ψ₁ ψ₂ ψ₃ hT3 => ?_⟩
  rw [NNtrip_iff] at hT3
  have hfine := fine_conjL L hLmem (fine_nn _ hT3)
  simp only [hconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hfine
  rw [key, key, key]
  rcases hfine with ⟨c, hc, χ, hχ, e1, e2, e3⟩ | htri
  · rw [e1, e2, e3, ovl_smul_right, ovl_smul_right, ovl_smul_right]
    rcases eq_or_lt_of_le hc with hc0 | hcpos
    · rw [← hc0]; simp
    · have hfix : ∀ i (ψ : Ket (m + k)), M * proj ψ * M = (c : ℂ) • proj (χ i) → M *ᵥ χ i = χ i := by
        intro i ψ he
        refine fixed_of_proj_eq M hMh hMM (χ i) (dot_self_one _ (hχ.1 i).1) ?_
        have h1 : M * (M * proj ψ * M) * M = M * proj ψ * M := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, Matrix.mul_assoc, Matrix.mul_assoc, hMM,
            ← Matrix.mul_assoc]
        rw [he, Matrix.mul_smul, Matrix.smul_mul] at h1
        have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
        exact smul_right_injective _ hc' h1
      have hχeq : ∀ i, χ i = tensorV (contr φ (χ i)) φ := by
        intro i
        have hf : M *ᵥ χ i = χ i := by
          fin_cases i
          · exact hfix 0 _ e1
          · exact hfix 1 _ e2
          · exact hfix 2 _ e3
        rw [← tensorQ_one_proj_mulVec, ← hMdef, hf]
      set w : Fin 3 → Ket m := fun i => contr φ (χ i) with hw
      have hwst : ∀ i, IsStabilizerState (w i) := by
        intro i
        refine factor_stab hφ ?_
        rw [← hχeq i]; exact hχ.1 i
      have hwov : ∀ i j, i ≠ j → ovl (proj (w i)) (proj (w j)) = 1 / 2 := by
        intro i j hij
        have := hχ.2 i j hij
        rw [hχeq i, hχeq j, ovl_proj, dot_tensorV, hφ1, mul_one, ← ovl_proj] at this
        exact this
      have hTw : IsNNTriple (w 0) (w 1) (w 2) := by
        rw [NNtrip_iff]
        have : ![w 0, w 1, w 2] = w := by funext i; fin_cases i <;> rfl
        rw [this]; exact ⟨hwst, hwov⟩
      have hval : ∀ i, ovl (tensorQ ρ 1) (proj (χ i)) = ovl ρ (proj (w i)) := by
        intro i
        rw [hχeq i, ovl_tensorQ_proj ρ _ φ hφ1]
      rw [hval, hval, hval, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hρ.2 _ _ _ hTw) hc
  · exact htri _ hX

lemma good_ancilla {ρ : Mat m} (hρ : Good ρ) {σ : Mat k} (hσ : σ ∈ (STAB : Set (Mat k))) :
    Good (tensorQ ρ σ) := by
  have hsub : {ρ' : Mat k | ∃ ψ : Ket k, IsStabilizerState ψ ∧ ρ' = Matrix.vecMulVec ψ (star ψ)} ⊆
      {σ' | Good (tensorQ ρ σ')} := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact good_ancilla_pure hρ hψ
  have hconv : Convex ℝ {σ' : Mat k | Good (tensorQ ρ σ')} := by
    intro x hx y hy a b ha hb _
    show Good (tensorQ ρ (a • x + b • y))
    rw [tensorQ_add_right, show a • x = ((a : ℂ)) • x from (Complex.coe_smul a x).symm,
      show b • y = ((b : ℂ)) • y from (Complex.coe_smul b y).symm, tensorQ_smul_right, tensorQ_smul_right]
    exact good_add (good_smul hx a ha) (good_smul hy b hb)
  exact convexHull_min hsub hconv hσ

end Ancilla3


section Logical
variable {n : ℕ}

lemma comm_of_common_fix {g h : Mat n} (hg : g ∈ pauliGroup (Fin n)) (hh : h ∈ pauliGroup (Fin n))
    {v : Ket n} (hv : v ≠ 0) (hgv : g *ᵥ v = v) (hhv : h *ᵥ v = v) : g * h = h * g := by
  rcases pauliGroup_comm hg hh with e | e
  · exact e
  · exfalso
    have e2 : v = -v := by
      calc v = (g * h) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hhv, hgv]
        _ = -((h * g) *ᵥ v) := by rw [e, Matrix.neg_mulVec]
        _ = -v := by rw [← Matrix.mulVec_mulVec, hgv, hhv]
    apply hv
    have : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rw 2 [e2]; exact add_neg_cancel _
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma exists_orth_elem (ψ φ : Ket n) (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ)
    (hov : ovl (proj ψ) (proj φ) = 1 / 2) :
    ∃ S : Set (Mat n), SG S ∧ S.ncard = 2 ^ Fintype.card (Fin n) ∧ (∀ g ∈ S, g *ᵥ φ = φ) ∧
      ∃ g ∈ S, star ψ ⬝ᵥ (g *ᵥ ψ) = 0 := by
  obtain ⟨S, hS, hcS, hfS⟩ := stab_data hφ
  refine ⟨S, hS, hcS, hfS, ?_⟩
  by_contra hne
  push Not at hne
  have hψ1 := dot_self_one ψ hψ.1
  have hφ1 := dot_self_one φ hφ.1
  have hfix : ∀ g ∈ S, g *ᵥ ψ = ψ := by
    intro g hg
    obtain ⟨j, W, rfl⟩ := hS.1 hg
    obtain ⟨Sψ, hSψ, hcSψ, hfSψ⟩ := stab_data hψ
    rcases pauli_dichotomy ψ Sψ hSψ hSψ.finite hcSψ hfSψ hψ.1 W with h0 | ⟨heig, _⟩
    · exfalso; apply hne _ hg
      rw [Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero]
    · set c := star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)
      have hgψ : ((Complex.I ^ (j : ℕ)) • pauliOp W) *ᵥ ψ = (Complex.I ^ (j : ℕ) * c) • ψ := by
        rw [Matrix.smul_mulVec, heig, smul_smul]
      have hgh : ((Complex.I ^ (j : ℕ)) • pauliOp W)ᴴ = (Complex.I ^ (j : ℕ)) • pauliOp W := hS.herm hg
      have hov' : star ψ ⬝ᵥ φ ≠ 0 := by
        intro h0; rw [ovl_proj, h0] at hov; simp at hov
      have e1 : star ψ ⬝ᵥ φ = star (Complex.I ^ (j : ℕ) * c) * (star ψ ⬝ᵥ φ) := by
        calc star ψ ⬝ᵥ φ = star ψ ⬝ᵥ (((Complex.I ^ (j : ℕ)) • pauliOp W) *ᵥ φ) := by rw [hfS _ hg]
          _ = star (((Complex.I ^ (j : ℕ)) • pauliOp W) *ᵥ ψ) ⬝ᵥ φ := dot_herm _ hgh _ _
          _ = _ := by rw [hgψ, star_smul, smul_dotProduct, smul_eq_mul]
      have hl : star (Complex.I ^ (j : ℕ) * c) = 1 := by
        have := mul_right_cancel₀ hov' (e1.symm.trans (one_mul _).symm)
        exact this
      have hl' : Complex.I ^ (j : ℕ) * c = 1 := by
        have := congrArg star hl; rwa [star_star, star_one] at this
      rw [hgψ, hl', one_smul]
  obtain ⟨c, hc⟩ := stab_range hS hS.finite hcS φ (vec_ne_zero_of_sumsq hφ.1) hfS ψ
  rw [avgP_fix hS hS.finite ψ hfix] at hc
  have h1 : star ψ ⬝ᵥ ψ = star c * c := by
    rw [hc, star_smul, smul_dotProduct, dotProduct_smul, hφ1, smul_eq_mul, smul_eq_mul, mul_one]
  have h2 : ovl (proj ψ) (proj φ) = 1 := by
    rw [ovl_proj, hc, star_smul, smul_dotProduct, hφ1, smul_eq_mul, mul_one, Complex.normSq_eq_norm_sq,
      norm_star]
    have : (‖c‖ : ℝ) ^ 2 = 1 := by
      have h3 : ((‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← hψ1, h1, Complex.star_def, mul_comm, Complex.mul_conj']; push_cast; ring
      exact_mod_cast h3
    exact this
  rw [hov] at h2; norm_num at h2

end Logical

section Logical2
variable {n : ℕ}

lemma avgP_comm' {G : Set (Mat n)} (hfG : G.Finite) (M : Mat n) (hc : ∀ g ∈ G, g * M = M * g) :
    avgP G hfG * M = M * avgP G hfG := by
  unfold avgP
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g hg => hc g ((Set.Finite.mem_toFinset hfG).mp hg)

lemma herm_unit_dot {M : Mat n} (hMh : Mᴴ = M) (hMM : M * M = 1) (v : Ket n) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
  rw [← dot_herm M hMh, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]

lemma logical (ψ : Fin 3 → Ket n) (hψ : NNtrip ψ) :
    ∃ (G : Set (Mat n)) (hG : SG G) (hfG : G.Finite) (Xb Zb : Mat n),
      (∀ a, ∀ g ∈ G, g *ᵥ ψ a = ψ a) ∧
      (Xb ∈ pauliGroup (Fin n) ∧ Xbᴴ = Xb ∧ Xb * Xb = 1) ∧ (∀ g ∈ G, g * Xb = Xb * g) ∧
      (Zb ∈ pauliGroup (Fin n) ∧ Zbᴴ = Zb ∧ Zb * Zb = 1) ∧ (∀ g ∈ G, g * Zb = Zb * g) ∧
      Zb * Xb = -(Xb * Zb) ∧ Zb *ᵥ ψ 0 = ψ 0 ∧ Xb *ᵥ ψ 1 = ψ 1 ∧ star (ψ 0) ⬝ᵥ (Xb *ᵥ ψ 0) = 0 ∧
      (∀ v, avgP G hfG *ᵥ v = (star (ψ 0) ⬝ᵥ v) • ψ 0 + (star (Xb *ᵥ ψ 0) ⬝ᵥ v) • (Xb *ᵥ ψ 0)) := by
  obtain ⟨G, hG, hfG, hfix, hV⟩ := nn_common ψ hψ.1 hψ.2
  obtain ⟨S1, hS1, hcS1, hfS1, Xb, hXS1, hXorth⟩ :=
    exists_orth_elem (ψ 0) (ψ 1) (hψ.1 0) (hψ.1 1) (hψ.2 0 1 (by decide))
  have hXP := hS1.1 hXS1
  have hXh := hS1.herm hXS1
  have hXX := hS1.sq hXS1
  have hψ0 : ∀ a, ψ a ≠ 0 := fun a => vec_ne_zero_of_sumsq (hψ.1 a).1
  have hXG : ∀ g ∈ G, g * Xb = Xb * g := fun g hg =>
    comm_of_common_fix (hG.1 hg) hXP (hψ0 1) (hfix 1 g hg) (hfS1 _ hXS1)
  obtain ⟨j, W, hXW⟩ := hXP
  have horth : star (ψ 0) ⬝ᵥ (pauliOp W *ᵥ ψ 0) = 0 := by
    rw [hXW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hXorth
    exact (mul_eq_zero.mp hXorth).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
  obtain ⟨S0, hS0, hcS0, hfS0⟩ := stab_data (hψ.1 0)
  obtain ⟨Zb, hZS0, hZanti⟩ := exists_anti (ψ 0) S0 hS0 hS0.finite hcS0 hfS0 (hψ.1 0).1 W horth
  have hZP := hS0.1 hZS0
  have hZG : ∀ g ∈ G, g * Zb = Zb * g := fun g hg =>
    comm_of_common_fix (hG.1 hg) hZP (hψ0 0) (hfix 0 g hg) (hfS0 _ hZS0)
  have hZX : Zb * Xb = -(Xb * Zb) := by
    rw [hXW, Matrix.mul_smul, hZanti, Matrix.smul_mul, smul_neg]
  refine ⟨G, hG, hfG, Xb, Zb, hfix, ⟨hS1.1 hXS1, hXh, hXX⟩, hXG, ⟨hZP, hS0.herm hZS0, hS0.sq hZS0⟩, hZG,
    hZX, hfS0 _ hZS0, hfS1 _ hXS1, hXorth, ?_⟩
  -- decomposition of the projector
  intro v
  set Q := avgP G hfG with hQ
  set u := ψ 0
  set u' := Xb *ᵥ ψ 0
  have hQh : Qᴴ = Q := avgP_herm hG hfG
  have hQQ : Q * Q = Q := avgP_idem hG hfG
  have hQu : Q *ᵥ u = u := avgP_fix hG hfG u (hfix 0)
  have hQu' : Q *ᵥ u' = u' := by
    show Q *ᵥ (Xb *ᵥ ψ 0) = Xb *ᵥ ψ 0
    rw [Matrix.mulVec_mulVec, avgP_comm' hfG Xb hXG, ← Matrix.mulVec_mulVec, hQu]
  have hu1 : star u ⬝ᵥ u = 1 := dot_self_one _ (hψ.1 0).1
  have hu'1 : star u' ⬝ᵥ u' = 1 := by rw [herm_unit_dot hXh hXX, hu1]
  set w := Q *ᵥ v - ((star u ⬝ᵥ v) • u + (star u' ⬝ᵥ v) • u') with hw
  set V := LinearMap.range (Matrix.toLin' Q) with hVdef
  have memV : ∀ x, Q *ᵥ x = x → x ∈ V := fun x hx => ⟨x, by rw [Matrix.toLin'_apply, hx]⟩
  have hwV : w ∈ V := memV w (by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hQu, hQu',
      Matrix.mulVec_mulVec, hQQ])
  have o13 : star u ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, hu1, hXorth, dot_herm Q hQh, hQu]
    simp
  have o23 : star u' ⬝ᵥ w = 0 := by
    have hu'u : star u' ⬝ᵥ u = 0 := by rw [dot_conj, hXorth, star_zero]
    rw [hw, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, hu'1, hu'u, dot_herm Q hQh, hQu']
    simp
  have hw0 : w = 0 := by
    by_contra hne
    have hu0 : u ≠ 0 := hψ0 0
    have hu'0 : u' ≠ 0 := by intro h; rw [h] at hu'1; simp at hu'1
    exact three_orth V hV u u' w (memV u hQu) (memV u' hQu') hwV hu0 hu'0 hne hXorth o13 o23
  exact sub_eq_zero.mp hw0

end Logical2

section Perm
variable {n : ℕ}

/-- swap the code register and the ancilla. -/
def Fsw (n : ℕ) : (Fin (1 + n) → Bool) ≃ (Fin (n + 1) → Bool) :=
  (splitEquiv 1 n).trans ((Equiv.prodComm _ _).trans (splitEquiv n 1).symm)

def cst (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin (1 + n) → Bool) :=
  Equiv.arrowCongr (finCongr (Nat.add_comm n 1)) (Equiv.refl Bool)

def Fp (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) := (cst n).trans (Fsw n)

def piq (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) := finAddFlip.trans (finCongr (Nat.add_comm n 1)).symm

lemma Fp_apply (x : Fin (n + 1) → Bool) : Fp n x = x ∘ piq n := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · have h1 : Fp n x (Fin.castAdd 1 i) = (splitEquiv 1 n (cst n x)).2 i := by
      unfold Fp Fsw
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
      exact split_symm_castAdd _ i
    rw [h1, split_apply]
    simp [cst, piq, Equiv.arrowCongr_apply]
  · have h1 : Fp n x (Fin.natAdd n j) = (splitEquiv 1 n (cst n x)).1 j := by
      unfold Fp Fsw
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
      exact split_symm_natAdd _ j
    rw [h1, split_apply]
    simp [cst, piq, Equiv.arrowCongr_apply]

/-- the permutation matrix. -/
def Uperm (n : ℕ) : Mat (n + 1) := fun x y => if y = Fp n x then 1 else 0

lemma Uperm_conj (W : Mat (n + 1)) : Uperm n * W * star (Uperm n) = W.submatrix (Fp n) (Fp n) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, Uperm, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (Fp n y)]
  · rw [Finset.sum_eq_single (Fp n x)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    have : ¬ Fp n y = b := fun h => hb h.symm
    simp [this, hb]
  · simp

lemma Uperm_unitary : Uperm n ∈ Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have := Uperm_conj (n := n) 1
  rw [Matrix.mul_one] at this
  rw [this]
  ext x y
  simp [Matrix.one_apply, Matrix.submatrix_apply, (Fp n).injective.eq_iff]

lemma Uperm_clifford : IsClifford (Uperm n) := by
  refine ⟨Uperm_unitary, fun P hP => ?_⟩
  obtain ⟨j, W, rfl⟩ := hP
  rw [Matrix.mul_smul, Matrix.smul_mul, Uperm_conj]
  refine ⟨j, W ∘ (piq n).symm, ?_⟩
  congr 1
  ext x y
  simp only [Matrix.submatrix_apply, Fp_apply, pauliOp, tensorOp, Matrix.of_apply, Function.comp]
  rw [← Equiv.prod_comp (piq n) (fun q => pauli1 (W ((piq n).symm q)) (x q) (y q))]
  simp only [Equiv.symm_apply_apply]

lemma sigma_cast {a b : ℕ} (h : a = b) (X : Mat a) :
    (⟨a, X⟩ : Σ m, Mat m) = ⟨b, X.submatrix (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).symm
      (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).symm⟩ := by
  subst h
  congr 1

lemma cast_conj (W : Mat (n + 1)) :
    (Uperm n * W * star (Uperm n)).submatrix (cst n).symm (cst n).symm = W.submatrix (Fsw n) (Fsw n) := by
  rw [Uperm_conj]
  ext x y
  simp [Matrix.submatrix_apply, Fp]

end Perm

section TeleComp
variable {n : ℕ}

lemma ovl_submatrix {α β : Type} [Fintype α] [Fintype β] (W : Matrix β β ℂ) (F : α ≃ β) (u : α → ℂ) :
    ovl (W.submatrix F F) (proj u) = ovl W (proj (fun x => u (F.symm x))) := by
  unfold ovl proj
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.submatrix_apply,
    Pi.star_apply]
  rw [← F.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← F.sum_comp]
  simp

lemma ovl_ptrace_proj (R : Mat (1 + n)) (φ : Ket 1) :
    ovl (ptraceRight R) (proj φ) = ∑ z, ovl R (proj (tensorV φ (bvec z))) := by
  rw [ovl_ptrace, ← sum_proj_bvec, tensorQ_sum_right, ovl_sum_right]
  simp only [proj_tensorV]

lemma tensorV_Fsw (φ : Ket 1) (e : Ket n) :
    (fun x => tensorV φ e ((Fsw n).symm x)) = tensorV e φ := by
  funext x
  simp only [tensorV, Fsw, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap]
  ring

lemma ovl_conj_proj {N : ℕ} (M : Mat N) (hM : Mᴴ = M) (X : Mat N) (v : Ket N) :
    ovl (M * X * M) (proj v) = ovl X (proj (M *ᵥ v)) := by
  rw [← ovl_conj_herm _ _ _ hM, proj_mulVec_herm _ hM]

lemma dot_tensorV_contr (u : Ket (n + 1)) (a : Ket n) (e : Ket 1) :
    star u ⬝ᵥ tensorV a e = star (contr e u) ⬝ᵥ a := by
  simp only [dotProduct, Pi.star_apply, contr, star_sum, star_mul', star_star]
  rw [sum_split (f := fun x => star (u x) * tensorV a e x)]
  simp only [tensorV_symm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma ovl_tensorQ_proj_contr (X : Mat n) (e : Ket 1) (u : Ket (n + 1)) :
    ovl (tensorQ X (proj e)) (proj u) = ovl X (proj (contr e u)) := by
  unfold ovl
  rw [show proj u = Matrix.vecMulVec u (star u) from rfl, show proj (contr e u) = Matrix.vecMulVec (contr e u)
    (star (contr e u)) from rfl, trace_mul_vecMulVec, trace_mul_vecMulVec]
  congr 1
  have h1 : tensorQ X (proj e) = tensorQ X 1 * tensorQ 1 (proj e) := by rw [tensorQ_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h1, ← Matrix.mulVec_mulVec, tensorQ_one_proj_mulVec, tensorQ_mulVec, Matrix.one_mulVec,
    dot_tensorV_contr]

lemma contr_e0 (a : Ket n) (b : Ket 1) : contr (e0 : Ket 1) (tensorV a b) = b x0 • a := by
  funext x
  simp only [contr, tensorV_symm, Pi.smul_apply, smul_eq_mul]
  rw [sum_f1]
  have h0 : x0 = (fun _ => false) := rfl
  have h1 : ¬ x1 = (fun _ => false) := by intro h; have := congrFun h 0; simp [x1] at this
  simp only [e0, if_pos h0, if_neg h1, star_one, star_zero, one_mul, zero_mul, add_zero]
  ring

lemma Xq_x0 (φ : Ket 1) : (pauliOp WX *ᵥ φ) x0 = φ x1 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_f1]
  simp [pauliOp, tensorOp, WX, x0, x1, pauli1, QAlgorithms.pauliX]

lemma pp_tensor_one (Z : Mat n) : pauliProjector (tensorQ Z (1 : Mat 1)) true = tensorQ (pauliProjector Z true) 1 := by
  unfold pauliProjector
  simp only [if_true, one_smul]
  rw [tensorQ_smul_left, tensorQ_add_left, tensorQ_one]

lemma pp_tensor_mulVec (X : Mat n) (Y : Mat 1) (a : Ket n) (b : Ket 1) :
    pauliProjector (tensorQ X Y) true *ᵥ tensorV a b = (1 / 2 : ℂ) • (tensorV a b + tensorV (X *ᵥ a) (Y *ᵥ b)) := by
  unfold pauliProjector
  simp only [if_true, one_smul]
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, tensorQ_mulVec]

lemma contr_add (e : Ket 1) (u v : Ket (n + 1)) : contr e (u + v) = contr e u + contr e v := by
  funext x; simp [contr, mul_add, Finset.sum_add_distrib]

lemma contr_smul (e : Ket 1) (c : ℂ) (u : Ket (n + 1)) : contr e (c • u) = c • contr e u := by
  funext x; simp [contr, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring

end TeleComp




section Backward3
variable {n : ℕ}

lemma dot_comb (u u' : Ket n) (hu : star u ⬝ᵥ u = 1) (hu' : star u' ⬝ᵥ u' = 1) (h0 : star u ⬝ᵥ u' = 0)
    (α β γ δ : ℂ) : star (α • u + β • u') ⬝ᵥ (γ • u + δ • u') = star α * γ + star β * δ := by
  have h0' : star u' ⬝ᵥ u = 0 := by rw [dot_conj, h0, star_zero]
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu, hu', h0,
    h0', smul_eq_mul]
  ring

lemma nbr_stab1 (k : ℕ) : IsStabilizerState (nbr (e0 : Ket 1) WX k) := by
  obtain ⟨S, hS, hcS, hfS⟩ := stab_data (e0_stab : IsStabilizerState (e0 : Ket 1))
  exact neighbor_stab _ S hS hS.finite hcS hfS e0_stab.1 WX e0_orth k

lemma single_nn (k : ℕ) (hk : k = 1 ∨ k = 3) :
    IsNNTriple (e0 : Ket 1) (nbr (e0 : Ket 1) WX 0) (nbr (e0 : Ket 1) WX k) := by
  refine ⟨e0_stab, nbr_stab1 0, nbr_stab1 k, nbr_ovl_base e0_self e0_orth 0, ?_, nbr_ovl_base e0_self e0_orth k⟩
  rcases hk with rfl | rfl
  · exact nbr_ovl_pair e0_self e0_orth 0
  · have h := nbr_ovl_pair (ψ := (e0 : Ket 1)) (W := WX) e0_self e0_orth 3
    rw [show (3 + 1 : ℕ) = 0 + 4 by norm_num, nbr_four, ovl_proj_comm] at h
    exact h

lemma unit_of_im (r : ℂ) (h1 : Complex.normSq r = 1) (h2 : r.re = 0) : r = Complex.I ^ 1 ∨ r = Complex.I ^ 3 := by
  have him : r.im = 1 ∨ r.im = -1 := by
    rw [Complex.normSq_apply, h2] at h1
    have : (r.im - 1) * (r.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases him with h | h
  · left; apply Complex.ext <;> simp [h2, h]
  · right; apply Complex.ext <;> simp [h2, h, pow_succ, Complex.I_sq]

end Backward3


end W12TM2
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace CL
open W12TM2

section words
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def sgn (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauli1_sgn (a b : Fin 4) : pauli1 a * pauli1 b = sgn a b • (pauli1 b * pauli1 a) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sgn, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply])

lemma pauliOp_sgn (V W : PauliWord Q) :
    pauliOp V * pauliOp W = (∏ q, sgn (V q) (W q)) • (pauliOp W * pauliOp V) := by
  unfold pauliOp
  rw [W12TM2.tensorOp_mul, W12TM2.tensorOp_mul, ← W12TM2.tensorOp_smul]
  congr 1
  funext q
  exact pauli1_sgn _ _

lemma anti_one : ∀ a : Fin 4, a ≠ 0 → ∃ b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by decide
lemma anti_two : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → ∃ c : Fin 4, c ≠ 0 ∧ a ≠ c ∧ b ≠ c := by decide

lemma sgn_neg {a b : Fin 4} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a ≠ b) : sgn a b = -1 := by
  simp [sgn, h1, h2, h3]
lemma sgn_zero (a : Fin 4) : sgn a 0 = 1 := by simp [sgn]
lemma sgn_zero' (a : Fin 4) : sgn 0 a = 1 := by simp [sgn]

lemma prod_single (V : PauliWord Q) (q : Q) (c : Fin 4) :
    ∏ x, sgn (V x) (Function.update (fun _ => (0 : Fin 4)) q c x) = sgn (V q) c := by
  rw [Finset.prod_eq_single q]
  · simp
  · intro b _ hb; rw [Function.update_of_ne hb, sgn_zero]
  · simp

lemma prod_double (V : PauliWord Q) (q q' : Q) (hq : q ≠ q') (c c' : Fin 4) :
    ∏ x, sgn (V x) (Function.update (Function.update (fun _ => (0 : Fin 4)) q c) q' c' x) = sgn (V q) c * sgn (V q') c' := by
  rw [Finset.prod_eq_mul q q' hq]
  · rw [Function.update_of_ne hq]; simp
  · intro b _ hb; rw [Function.update_of_ne hb.2, Function.update_of_ne hb.1, sgn_zero]
  · simp
  · simp

lemma exists_anti_word (V : PauliWord Q) (hV : V ≠ 0) : ∃ W, pauliOp V * pauliOp W = -(pauliOp W * pauliOp V) := by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hV
  obtain ⟨b, h1, h2, h3⟩ := anti_one (V q) hq
  exact ⟨Function.update (fun _ => (0 : Fin 4)) q b, by rw [pauliOp_sgn, prod_single, sgn_neg h1 h2 h3, neg_one_smul]⟩

lemma exists_anti_word2 (V V' : PauliWord Q) (hV : V ≠ 0) (hV' : V' ≠ 0) : ∃ W,
    pauliOp V * pauliOp W = -(pauliOp W * pauliOp V) ∧ pauliOp V' * pauliOp W = -(pauliOp W * pauliOp V') := by
  by_cases h : ∃ q, V q ≠ 0 ∧ V' q ≠ 0
  · obtain ⟨q, h1, h2⟩ := h
    obtain ⟨c, h3, h4, h5⟩ := anti_two _ _ h1 h2
    refine ⟨Function.update (fun _ => (0 : Fin 4)) q c, ?_, ?_⟩
    · rw [pauliOp_sgn, prod_single, sgn_neg h1 h3 h4, neg_one_smul]
    · rw [pauliOp_sgn, prod_single, sgn_neg h2 h3 h5, neg_one_smul]
  · push Not at h
    obtain ⟨q, hq⟩ := Function.ne_iff.mp hV
    obtain ⟨q', hq'⟩ := Function.ne_iff.mp hV'
    have h1 : V' q = 0 := h q hq
    have h2 : V q' = 0 := by by_contra hc; exact hq' (h q' hc)
    have hne : q ≠ q' := by rintro rfl; exact hq h2
    obtain ⟨b, a1, a2, a3⟩ := anti_one (V q) hq
    obtain ⟨b', a1', a2', a3'⟩ := anti_one (V' q') hq'
    refine ⟨Function.update (Function.update (fun _ => (0 : Fin 4)) q b) q' b', ?_, ?_⟩
    · rw [pauliOp_sgn, prod_double _ _ _ hne, sgn_neg a1 a2 a3, h2, sgn_zero', mul_one, neg_one_smul]
    · rw [pauliOp_sgn, prod_double _ _ _ hne, sgn_neg a1' a2' a3', h1, sgn_zero', one_mul, neg_one_smul]

end words

variable {n : ℕ}

/-- nontrivial Hermitian Pauli -/
def HP (g : Mat n) : Prop := ∃ (W : PauliWord (Fin n)) (s : ℂ), W ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ g = s • pauliOp W

lemma HP.mem {g : Mat n} (h : HP g) : g ∈ pauliGroup (Fin n) := by
  obtain ⟨W, s, _, hs, rfl⟩ := h
  rcases hs with rfl | rfl
  · exact ⟨0, W, by simp⟩
  · exact ⟨2, W, by simp⟩

lemma HP.herm {g : Mat n} (h : HP g) : gᴴ = g := by
  obtain ⟨W, s, _, hs, rfl⟩ := h
  rw [Matrix.conjTranspose_smul, pauliOp_conjTranspose]
  rcases hs with rfl | rfl <;> simp

lemma HP.sq {g : Mat n} (h : HP g) : g * g = 1 := herm_pauli_sq h.mem h.herm

lemma HP.neg {g : Mat n} (h : HP g) : HP (-g) := by
  obtain ⟨W, s, h1, hs, rfl⟩ := h
  exact ⟨W, -s, h1, by rcases hs with rfl | rfl <;> simp, by simp⟩

lemma HP_word {W : PauliWord (Fin n)} (h : W ≠ 0) : HP (pauliOp W) := ⟨W, 1, h, Or.inl rfl, by simp⟩

lemma HP_of {g : Mat n} (h1 : g ∈ pauliGroup (Fin n)) (h2 : gᴴ = g) (h3 : g ≠ 1) (h4 : g ≠ -1) : HP g := by
  have hsq := herm_pauli_sq h1 h2
  obtain ⟨j, W, rfl⟩ := h1
  have hs : Complex.I ^ (j:ℕ) = 1 ∨ Complex.I ^ (j:ℕ) = -1 := by
    rw [smul_mul_smul_comm, pauliOp_mul_self] at hsq
    have h0 := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    exact mul_self_eq_one_iff.mp h0
  refine ⟨W, _, ?_, hs, rfl⟩
  rintro rfl
  rw [pauliOp_zero] at h3 h4
  rcases hs with h | h <;> rw [h] at h3 h4
  · simp at h3
  · simp at h4

lemma HP_anti_ne {g h : Mat n} (hg : g ∈ pauliGroup (Fin n)) (h2 : gᴴ = g) (hh0 : h * h = 1) (e : g * h = -(h * g)) : HP g := by
  have hg0 : g * g = 1 := herm_pauli_sq hg h2
  have key : ∀ c : ℂ, g ≠ c • 1 := by
    rintro c rfl
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at e
    have h3 : (2 * c) • h = 0 := by rw [two_mul, add_smul]; nth_rw 1 [e]; exact neg_add_cancel _
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have : c = 0 := by simpa using h4
      rw [this] at hg0
      have := congrFun (congrFun hg0 (fun _ => false)) (fun _ => false)
      simp at this
    · rw [h4] at hh0
      have := congrFun (congrFun hh0 (fun _ => false)) (fun _ => false)
      simp at this
  exact HP_of hg h2 (fun h => key 1 (by simp [h])) (fun h => key (-1) (by simp [h]))

noncomputable def r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
lemma r2_mul : r2 * r2 = 1 / 2 := by
  unfold r2
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
lemma r2_star : star r2 = r2 := by unfold r2; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- the Clifford swapping two anticommuting Paulis -/
noncomputable def SW (g h : Mat n) : Mat n := r2 • (g + h)

lemma SW_star {g h : Mat n} (hg : HP g) (hh : HP h) : star (SW g h) = SW g h := by
  unfold SW
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hg.herm, hh.herm, r2_star]

lemma SW_conj (g h X : Mat n) : SW g h * X * SW g h = (1/2 : ℂ) • ((g + h) * X * (g + h)) := by
  unfold SW
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, r2_mul]

lemma half_two (A : Mat n) : (1/2 : ℂ) • (A + A) = A := by
  rw [← two_smul ℂ A, smul_smul]; norm_num

lemma SW_cliff {g h : Mat n} (hg : HP g) (hh : HP h) (e : g * h = -(h * g)) : IsClifford (SW g h) := by
  have e' : h * g = -(g * h) := by rw [e, neg_neg]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, SW_star hg hh]
    have := SW_conj g h 1
    rw [Matrix.mul_one] at this
    rw [this, Matrix.mul_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hg.sq, hh.sq, e]
    have : (1 : Mat n) + -(h * g) + (h * g + 1) = 1 + 1 := by abel
    rw [this, half_two]
  · intro P hP
    rw [SW_star hg hh, SW_conj]
    have hgh := pauliGroup_mul hg.mem hh.mem
    have a1 : g * g = 1 := hg.sq
    have a2 : h * h = 1 := hh.sq
    rcases pauliGroup_comm hP hg.mem with c1 | c1 <;> rcases pauliGroup_comm hP hh.mem with c2 | c2
    · have : (g + h) * P * (g + h) = P + P := by
        rw [Matrix.add_mul, ← c1, ← c2]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, a1, a2, e']
        simp only [Matrix.mul_neg, Matrix.mul_one]; abel
      rw [this, half_two]; exact hP
    · have c2' : h * P = -(P * h) := by rw [c2, neg_neg]
      have : (g + h) * P * (g + h) = P * (g * h) + P * (g * h) := by
        rw [Matrix.add_mul, ← c1, c2']
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc, a1, a2, e']
        simp only [Matrix.mul_neg, Matrix.mul_one]; abel
      rw [this, half_two]; exact pauliGroup_mul hP hgh
    · have c1' : g * P = -(P * g) := by rw [c1, neg_neg]
      have : (g + h) * P * (g + h) = P * (h * g) + P * (h * g) := by
        rw [Matrix.add_mul, ← c2, c1']
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc, a1, a2, e]
        simp only [Matrix.mul_neg, Matrix.mul_one]; abel
      rw [this, half_two]; exact pauliGroup_mul hP (pauliGroup_mul hh.mem hg.mem)
    · have c1' : g * P = -(P * g) := by rw [c1, neg_neg]
      have c2' : h * P = -(P * h) := by rw [c2, neg_neg]
      have : (g + h) * P * (g + h) = -P + -P := by
        rw [Matrix.add_mul, c1', c2']
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc, a1, a2, e]
        simp only [Matrix.mul_neg, Matrix.mul_one]; abel
      rw [this, half_two]
      obtain ⟨j, W, rfl⟩ := hP
      have := pauliGroup_smul_I (pauliOp_mem W) ((j:ℕ) + 2)
      rw [pow_add, Complex.I_sq] at this
      simpa using this

lemma SW_swap {g h : Mat n} (hg : HP g) (hh : HP h) (e : g * h = -(h * g)) : SW g h * g * star (SW g h) = h := by
  have a1 : g * g = 1 := hg.sq
  have a2 : h * h = 1 := hh.sq
  rw [SW_star hg hh, SW_conj]
  have : (g + h) * g * (g + h) = h + h := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, a1, a2, e]
    simp only [Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc, a2, Matrix.one_mul]
    abel
  rw [this, half_two]

lemma SW_neg {g h P : Mat n} (hg : HP g) (hh : HP h) (e : g * h = -(h * g)) 
    (c1 : P * g = -(g * P)) (c2 : P * h = -(h * P)) : SW g h * P * star (SW g h) = -P := by
  have a1 : g * g = 1 := hg.sq
  have a2 : h * h = 1 := hh.sq
  rw [SW_star hg hh, SW_conj]
  have c1' : g * P = -(P * g) := by rw [c1, neg_neg]
  have c2' : h * P = -(P * h) := by rw [c2, neg_neg]
  have : (g + h) * P * (g + h) = -P + -P := by
    rw [Matrix.add_mul, c1', c2']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_assoc, a1, a2, e]
    simp only [Matrix.mul_neg, Matrix.mul_one]; abel
  rw [this, half_two]

lemma cl_mul {U V : Mat n} (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun P hP => ?_⟩
  have := hU.2 _ (hV.2 P hP)
  rw [star_mul]
  simpa only [Matrix.mul_assoc] using this

lemma cl_one : IsClifford (1 : Mat n) := ⟨one_mem _, fun P hP => by simpa using hP⟩

lemma conj_mul (U V X : Mat n) : (U * V) * X * star (U * V) = U * (V * X * star V) * star U := by
  rw [star_mul]; simp only [Matrix.mul_assoc]

lemma smul_anti {A B : Mat n} {s : ℂ} (h : A * B = -(B * A)) : (s • A) * B = -(B * (s • A)) := by
  rw [Matrix.smul_mul, h, Matrix.mul_smul, smul_neg]

lemma exists_anti2 {g h : Mat n} (hg : HP g) (hh : HP h) : ∃ r, HP r ∧ g * r = -(r * g) ∧ h * r = -(r * h) := by
  obtain ⟨V, s, h1, _, rfl⟩ := hg
  obtain ⟨V', s', h1', _, rfl⟩ := hh
  obtain ⟨W, a, b⟩ := exists_anti_word2 V V' h1 h1'
  refine ⟨pauliOp W, HP_word ?_, smul_anti a, smul_anti b⟩
  rintro rfl
  rw [pauliOp_zero, Matrix.mul_one, Matrix.one_mul] at a
  have h3 : (2:ℂ) • pauliOp V = 0 := by rw [two_smul]; nth_rw 1 [a]; exact neg_add_cancel _
  exact pauliOp_ne_zero V ((smul_eq_zero.mp h3).resolve_left (by norm_num))

lemma trans {g h : Mat n} (hg : HP g) (hh : HP h) : ∃ U : Mat n, IsClifford U ∧ U * g * star U = h := by
  obtain ⟨r, hr, e1, e2⟩ := exists_anti2 hg hh
  have e2' : r * h = -(h * r) := by rw [e2, neg_neg]
  refine ⟨SW r h * SW g r, cl_mul (SW_cliff hr hh e2') (SW_cliff hg hr e1), ?_⟩
  rw [conj_mul, SW_swap hg hr e1, SW_swap hr hh e2']

/-- `V ⊗ 1` is Clifford -/
lemma tensor_cliff {m k : ℕ} {V : Mat m} (hV : IsClifford V) : IsClifford (tensorQ V (1 : Mat k)) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, tensorQ_star, tensorQ_mul, Matrix.mem_unitaryGroup_iff.mp hV.1, star_one, Matrix.mul_one, tensorQ_one]
  · rintro _ ⟨j, W, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, pauliOp_split, tensorQ_star, tensorQ_mul, tensorQ_mul, star_one, Matrix.mul_one, Matrix.one_mul]
    exact pauliGroup_smul_I (tensorQ_pauliGroup (hV.2 _ (pauliOp_mem _)) (pauliOp_mem _)) _

def WZ : PauliWord (Fin 1) := fun _ => 3

/-- `Z` on the last qubit -/
def Zl (n : ℕ) : Mat (n+1) := tensorQ (1 : Mat n) (pauliOp WZ)
def Xl (n : ℕ) : Mat (n+1) := tensorQ (1 : Mat n) (pauliOp WX)

lemma HP_last (W : PauliWord (Fin 1)) (h : W ≠ 0) : HP (tensorQ (1 : Mat n) (pauliOp W)) := by
  refine ⟨joinW 0 W, 1, ?_, Or.inl rfl, ?_⟩
  · intro h0
    apply h
    funext j
    have := congrFun h0 (Fin.natAdd n j)
    simpa [joinW] using this
  · rw [one_smul, ← tensorQ_pauliOp, pauliOp_zero]

lemma Zl_HP : HP (Zl n) := HP_last _ (fun h => by simpa [WZ] using congrFun h 0)
lemma Xl_HP : HP (Xl n) := HP_last _ (fun h => by simpa [WX] using congrFun h 0)

lemma projE0 : proj (e0 : Ket 1) = (1/2 : ℂ) • (1 + pauliOp WZ) := by
  ext x y
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, e0, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliOp, tensorOp, Matrix.of_apply, WZ]
  rcases f1_cases x with rfl | rfl <;> rcases f1_cases y with rfl | rfl <;>
    simp [x0, x1, pauli1, QAlgorithms.pauliZ, funext_iff] <;> norm_num

lemma projZl : tensorQ (1 : Mat n) (proj (e0 : Ket 1)) = (1/2 : ℂ) • (1 + Zl n) := by
  rw [projE0, tensorQ_smul_right, tensorQ_add_right, tensorQ_one]; rfl

lemma fixed_Zl {χ : Ket (n+1)} (h : Zl n *ᵥ χ = χ) : χ = tensorV (contr (e0 : Ket 1) χ) e0 := by
  rw [← tensorQ_one_proj_mulVec, projZl, Matrix.smul_mulVec, Matrix.add_mulVec, h, Matrix.one_mulVec, ← two_smul ℂ, smul_smul]
  norm_num

lemma e0_split (n : ℕ) : tensorV (e0 : Ket n) (e0 : Ket 1) = (e0 : Ket (n+1)) := by
  funext x
  simp only [tensorV, e0]
  have : x = (fun _ => false) ↔ (splitEquiv n 1 x).1 = (fun _ => false) ∧ (splitEquiv n 1 x).2 = (fun _ => false) := by
    rw [← (splitEquiv n 1).injective.eq_iff, Prod.ext_iff]
    exact Iff.rfl
  by_cases h1 : (splitEquiv n 1 x).1 = (fun _ => false) <;> by_cases h2 : (splitEquiv n 1 x).2 = (fun _ => false) <;>
    simp [this, h1, h2]

lemma ket_eta {N : ℕ} (φ : Ket N) (x : Fin N → Bool) : φ x = φ x := rfl

lemma ovl_conj {N : ℕ} {U : Mat N} (hU : IsClifford U) (a b : Ket N) :
    ovl (proj (U *ᵥ a)) (proj (U *ᵥ b)) = ovl (proj a) (proj b) := by
  rw [ovl_proj, ovl_proj, unitary_dot hU.1]

theorem lemma4 : ∀ (n : ℕ) (ψ : Ket n), IsUnitKet ψ →
    ∃ φ : Ket n, IsStabilizerState φ ∧ 3 / ((2 : ℝ) ^ n + 2) ≤ ovl (proj ψ) (proj φ) := by
  intro n
  induction n with
  | zero =>
    intro ψ hψ
    refine ⟨e0, e0_stab, ?_⟩
    have h1 : ovl (proj ψ) (proj (e0 : Ket 0)) = 1 := by
      rw [ovl_proj]
      have hu : ∀ x : Fin 0 → Bool, x = (fun _ => false) := fun x => Subsingleton.elim _ _
      have hs : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
        ext x; exact ⟨fun _ => by rw [Finset.mem_singleton]; exact hu x, fun _ => Finset.mem_univ _⟩
      unfold IsUnitKet at hψ
      rw [hs, Finset.sum_singleton] at hψ
      simp only [dotProduct, hs, Finset.sum_singleton, e0, if_true, mul_one, Pi.star_apply]
      rw [Complex.normSq_eq_norm_sq, norm_star, hψ]
    rw [h1]; norm_num
  | succ n ih =>
    intro ψ hψ
    have hψ1 : star ψ ⬝ᵥ ψ = 1 := dot_self_one ψ hψ
    set d : ℝ := 2^n with hd
    have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
    -- a Pauli with large expectation
    obtain ⟨W, hW0, hW⟩ : ∃ W : PauliWord (Fin (n+1)), W ≠ 0 ∧
        1 / (2 * d + 1) ≤ Complex.normSq (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) := by
      by_contra hcon
      push Not at hcon
      have hs := twirl_sum ψ ψ hψ1 hψ1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : PauliWord (Fin (n+1)))), pauliOp_zero, Matrix.one_mulVec, hψ1] at hs
      have hne : (Finset.univ.erase (0 : PauliWord (Fin (n+1)))).Nonempty := by
        refine ⟨fun _ => 1, Finset.mem_erase.mpr ⟨fun h => by simpa using congrFun h 0, Finset.mem_univ _⟩⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun W hW => hcon W (Finset.ne_of_mem_erase hW))
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul] at hlt
      have hcard : ((Finset.univ.card (α := PauliWord (Fin (n+1))) - 1 : ℕ) : ℝ) = (2*d)^2 - 1 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
        push_cast
        rw [hd, pow_succ, mul_comm, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [hcard] at hlt
      simp only [map_one, Fintype.card_fin] at hs
      rw [pow_succ, ← hd] at hs
      have : ((2*d)^2 - 1) * (1 / (2*d+1)) = 2*d - 1 := by field_simp; ring
      rw [this] at hlt
      linarith
    have hreal : star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) = ((star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)).re : ℂ) := by
      have : star (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)) = star ψ ⬝ᵥ (pauliOp W *ᵥ ψ) := by
        rw [← dot_conj, ← dot_herm _ (pauliOp_conjTranspose W)]
      exact (Complex.conj_eq_iff_re.mp this).symm
    set e := (star ψ ⬝ᵥ (pauliOp W *ᵥ ψ)).re with he
    have he2 : 1 / (2*d+1) ≤ e^2 := by
      rw [hreal, Complex.normSq_ofReal] at hW; rw [pow_two]; exact hW
    have hebig : 1 / (d + 1) ≤ |e| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg e)
      rw [sq_abs]
      refine le_trans ?_ he2
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
    -- choose the sign
    obtain ⟨g, hg, hge⟩ : ∃ g : Mat (n+1), HP g ∧ star ψ ⬝ᵥ (g *ᵥ ψ) = ((|e| : ℝ) : ℂ) := by
      rcases abs_cases e with ⟨h, _⟩ | ⟨h, _⟩
      · exact ⟨_, HP_word hW0, by rw [hreal, h]⟩
      · exact ⟨_, (HP_word hW0).neg, by rw [Matrix.neg_mulVec, dotProduct_neg, hreal, h]; push_cast; rfl⟩
    obtain ⟨U, hU, hUg⟩ := trans hg (Zl_HP (n := n))
    set χ := U *ᵥ ψ with hχ
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
    have hχ1 : star χ ⬝ᵥ χ = 1 := by rw [hχ, unitary_dot hU.1, hψ1]
    have hχZ : star χ ⬝ᵥ (Zl n *ᵥ χ) = ((|e| : ℝ) : ℂ) := by
      rw [← hUg, hχ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec, unitary_dot hU.1, hge]
    set v := contr (e0 : Ket 1) χ with hv
    have hv1 : star v ⬝ᵥ v = (((1 + |e|)/2 : ℝ) : ℂ) := by
      have h1 : star χ ⬝ᵥ (tensorQ (1 : Mat n) (proj (e0 : Ket 1)) *ᵥ χ) = star v ⬝ᵥ v := by
        have hP : tensorQ (1 : Mat n) (proj (e0 : Ket 1)) = tensorQ (1 : Mat n) (proj (e0 : Ket 1)) * tensorQ (1 : Mat n) (proj (e0 : Ket 1)) := by
          rw [tensorQ_mul, Matrix.one_mul, proj_idem _ e0_self]
        have hPh : (tensorQ (1 : Mat n) (proj (e0 : Ket 1)))ᴴ = tensorQ (1 : Mat n) (proj (e0 : Ket 1)) := by
          rw [tensorQ_conjTranspose, Matrix.conjTranspose_one, W12TM2.proj_herm]
        rw [hP, ← Matrix.mulVec_mulVec, dot_herm _ hPh, tensorQ_one_proj_mulVec, dot_tensorV, e0_self, mul_one]
      rw [← h1, projZl, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_add, hχ1, hχZ]
      push_cast; rw [smul_eq_mul]; ring
    set p : ℝ := (1 + |e|)/2 with hp
    have hp0 : 0 < p := by rw [hp]; positivity
    set v' : Ket n := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) • v with hv'
    have hv'1 : IsUnitKet v' := by
      have h1 : star v' ⬝ᵥ v' = 1 := by
        rw [hv', star_smul, smul_dotProduct, dotProduct_smul, hv1, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have : (Real.sqrt p)⁻¹ * ((Real.sqrt p)⁻¹ * p) = 1 := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp0.le, inv_mul_cancel₀ hp0.ne']
        rw [this]; norm_num
      have h2 := sumsq_dot v'
      rw [h1] at h2
      exact_mod_cast h2
    obtain ⟨φ0, hφ0, hov⟩ := ih v' hv'1
    refine ⟨star U *ᵥ tensorV φ0 e0, clifford_stab (clifford_star hU) (tensorV_stab hφ0 e0_stab), ?_⟩
    have h1 : ovl (proj ψ) (proj (star U *ᵥ tensorV φ0 (e0 : Ket 1))) = ovl (proj v) (proj φ0) := by
      rw [← ovl_conj hU, Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp hU.1, Matrix.one_mulVec, ← hχ,
        ovl_proj_comm, ovl_proj, ovl_proj_comm, ovl_proj]
      have hfix : tensorQ (1 : Mat n) (proj (e0 : Ket 1)) *ᵥ tensorV φ0 (e0 : Ket 1) = tensorV φ0 e0 := by
        rw [tensorQ_mulVec, Matrix.one_mulVec]
        congr 1
        unfold proj
        rw [Matrix.vecMulVec_mulVec, e0_self]; simp
      have hPh : (tensorQ (1 : Mat n) (proj (e0 : Ket 1)))ᴴ = tensorQ (1 : Mat n) (proj (e0 : Ket 1)) := by
          rw [tensorQ_conjTranspose, Matrix.conjTranspose_one, W12TM2.proj_herm]
      rw [← hfix, ← dot_herm _ hPh, tensorQ_one_proj_mulVec, dot_tensorV, e0_self, mul_one]
    have h2 : ovl (proj v') (proj φ0) = p⁻¹ * ovl (proj v) (proj φ0) := by
      rw [ovl_proj_comm, ovl_proj, ovl_proj_comm (v), ovl_proj, hv', dotProduct_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hp0.le]
    rw [h1]
    rw [h2, inv_mul_eq_div, le_div_iff₀ hp0] at hov
    refine le_trans ?_ hov
    have h3 : (d+2)/(2*(d+1)) ≤ p := by
      rw [hp]
      have : (d+2)/(2*(d+1)) = (1 + 1/(d+1))/2 := by field_simp; ring
      rw [this]; linarith
    have h4 : (3:ℝ) / (2^(n+1) + 2) = 3/(d+2) * ((d+2)/(2*(d+1))) := by
      rw [pow_succ, ← hd]; field_simp
    rw [h4]
    gcongr

end CL
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace CL
open W12TM2

variable {n : ℕ}

lemma HP_cliff {g : Mat n} (hg : HP g) : IsClifford g := by
  have hs : star g = g := by rw [Matrix.star_eq_conjTranspose, hg.herm]
  refine ⟨by rw [Matrix.mem_unitaryGroup_iff, hs, hg.sq], fun P hP => ?_⟩
  rw [hs]
  exact pauliGroup_mul (pauliGroup_mul hg.mem hP) hg.mem

lemma HP_conj_anti {g P : Mat n} (hg : HP g) (e : g * P = -(P * g)) : g * P * star g = -P := by
  have hs : star g = g := by rw [Matrix.star_eq_conjTranspose, hg.herm]
  rw [hs, e, Matrix.neg_mul, Matrix.mul_assoc, hg.sq, Matrix.mul_one]

lemma HP_conj_self {g : Mat n} (hg : HP g) : g * g * star g = g := by
  have hs : star g = g := by rw [Matrix.star_eq_conjTranspose, hg.herm]
  rw [hs, hg.sq, Matrix.one_mul]

def WY : PauliWord (Fin 1) := fun _ => 2
def Yl (n : ℕ) : Mat (n+1) := tensorQ (1 : Mat n) (pauliOp WY)
lemma Yl_HP : HP (Yl n) := HP_last _ (fun h => by simpa [WY] using congrFun h 0)

lemma one_anti (a b : Fin 4) (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a ≠ b) :
    tensorQ (1 : Mat n) (pauliOp (fun _ : Fin 1 => a)) * tensorQ 1 (pauliOp (fun _ : Fin 1 => b)) =
    -(tensorQ 1 (pauliOp (fun _ : Fin 1 => b)) * tensorQ 1 (pauliOp (fun _ : Fin 1 => a))) := by
  rw [tensorQ_mul, tensorQ_mul, pauliOp_sgn]
  simp only [Finset.univ_unique, Finset.prod_singleton, sgn_neg h1 h2 h3]
  rw [tensorQ_smul_right, neg_one_smul]

lemma ZX_anti : Zl n * Xl n = -(Xl n * Zl n) := one_anti 3 1 (by decide) (by decide) (by decide)
lemma ZY_anti : Zl n * Yl n = -(Yl n * Zl n) := one_anti 3 2 (by decide) (by decide) (by decide)
lemma YX_anti : Yl n * Xl n = -(Xl n * Yl n) := one_anti 2 1 (by decide) (by decide) (by decide)
lemma XZ_anti : Xl n * Zl n = -(Zl n * Xl n) := one_anti 1 3 (by decide) (by decide) (by decide)

lemma Y_eq : Yl n = Complex.I • (Xl n * Zl n) := by
  unfold Yl Xl Zl
  rw [tensorQ_mul, ← tensorQ_smul_right, Matrix.one_mul]
  congr 1
  ext x y
  rcases f1_cases x with rfl | rfl <;> rcases f1_cases y with rfl | rfl <;>
    simp [Matrix.mul_apply, sum_f1, pauliOp, tensorOp, WX, WY, WZ, x0, x1, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

/-- anticommuting pairs are Clifford equivalent to `(Z,X)` on the last qubit -/
lemma pair_trans {Z' X' : Mat (n+1)} (hZ : HP Z') (hX : HP X') (e : Z' * X' = -(X' * Z')) :
    ∃ U : Mat (n+1), IsClifford U ∧ U * Z' * star U = Zl n ∧ U * X' * star U = Xl n := by
  obtain ⟨U1, hU1, h1⟩ := trans hZ (Zl_HP (n := n))
  have hUU : star U1 * U1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU1.1
  set X2 := U1 * X' * star U1 with hX2
  have hmulc : ∀ A B : Mat (n+1), U1 * (A * B) * star U1 = (U1 * A * star U1) * (U1 * B * star U1) := by
    intro A B
    calc U1 * (A * B) * star U1 = U1 * A * (1 : Mat (n+1)) * B * star U1 := by simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← hUU]; simp only [Matrix.mul_assoc]
  have hanti : Zl n * X2 = -(X2 * Zl n) := by
    rw [← h1, hX2, ← hmulc, ← hmulc, e, Matrix.mul_neg, Matrix.neg_mul]
  have hanti' : X2 * Zl n = -(Zl n * X2) := by rw [hanti, neg_neg]
  have hX2h : X2ᴴ = X2 := by
    rw [hX2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.herm, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]
  have hX2P : HP X2 := HP_anti_ne (hU1.2 _ hX.mem) hX2h Zl_HP.sq hanti'
  rcases pauliGroup_comm hX2P.mem (Xl_HP (n := n)).mem with c | c
  · have c3 : X2 * Yl n = -(Yl n * X2) := by
      rw [Y_eq, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, c, Matrix.mul_assoc, hanti', Matrix.mul_neg, smul_neg, Matrix.mul_assoc]
    refine ⟨SW (Yl n) (Xl n) * (SW X2 (Yl n) * U1), cl_mul (SW_cliff Yl_HP Xl_HP YX_anti) (cl_mul (SW_cliff hX2P Yl_HP c3) hU1), ?_, ?_⟩
    · rw [conj_mul, conj_mul, h1, SW_neg hX2P Yl_HP c3 hanti ZY_anti, Matrix.mul_neg, Matrix.neg_mul,
        SW_neg Yl_HP Xl_HP YX_anti ZY_anti ZX_anti, neg_neg]
    · rw [conj_mul, conj_mul, ← hX2, SW_swap hX2P Yl_HP c3, SW_swap Yl_HP Xl_HP YX_anti]
  · refine ⟨Xl n * (SW X2 (Xl n) * U1), cl_mul (HP_cliff Xl_HP) (cl_mul (SW_cliff hX2P Xl_HP c) hU1), ?_, ?_⟩
    · rw [conj_mul, conj_mul, h1, SW_neg hX2P Xl_HP c hanti ZX_anti, Matrix.mul_neg, Matrix.neg_mul,
        HP_conj_anti Xl_HP XZ_anti, neg_neg]
    · rw [conj_mul, conj_mul, ← hX2, SW_swap hX2P Xl_HP c, HP_conj_self Xl_HP]

lemma tensorV_smul_left {m k : ℕ} (c : ℂ) (u : Ket m) (w : Ket k) : tensorV (c • u) w = c • tensorV u w := by
  funext x; simp [tensorV, mul_assoc]
lemma tensorV_smul_right {m k : ℕ} (c : ℂ) (u : Ket m) (w : Ket k) : tensorV u (c • w) = c • tensorV u w := by
  funext x; simp [tensorV]; ring
lemma tensorV_add_right {m k : ℕ} (u : Ket m) (w w' : Ket k) : tensorV u (w + w') = tensorV u w + tensorV u w' := by
  funext x; simp [tensorV]; ring

/-- every stabilizer state is a Clifford image of `|0…0⟩` -/
lemma stab_clifford : ∀ (n : ℕ) (φ : Ket n), IsStabilizerState φ → ∃ V : Mat n, IsClifford V ∧ ∃ c : ℂ, V *ᵥ φ = c • e0 := by
  intro n
  induction n with
  | zero =>
    intro φ _
    refine ⟨1, cl_one, φ (fun _ => false), ?_⟩
    rw [Matrix.one_mulVec]
    funext x
    have : x = fun _ => false := Subsingleton.elim _ _
    subst this
    simp [e0]
  | succ n ih =>
    intro φ hφ
    obtain ⟨S, hS, hc, hfix⟩ := stab_data hφ
    obtain ⟨g, hg, hg1⟩ : ∃ g ∈ S, g ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have : S ⊆ {1} := fun g hg => hcon g hg
      have h2 := Set.ncard_le_ncard this (Set.finite_singleton _)
      rw [hc, Set.ncard_singleton, Fintype.card_fin, pow_succ] at h2
      have : 1 ≤ 2^n := Nat.one_le_two_pow
      omega
    have hgP : HP g := HP_of (hS.1 hg) (hS.herm hg) hg1 (fun h => hS.2.2.2.2 (h ▸ hg))
    obtain ⟨U, hU, hUg⟩ := trans hgP (Zl_HP (n := n))
    have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
    have hfx : Zl n *ᵥ (U *ᵥ φ) = U *ᵥ φ := by
      rw [← hUg, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec, hfix g hg]
    have h1 := fixed_Zl hfx
    set v := contr (e0 : Ket 1) (U *ᵥ φ)
    have hvs : IsStabilizerState v := factor_stab (e0_stab : IsStabilizerState (e0 : Ket 1)) (h1 ▸ clifford_stab hU hφ)
    obtain ⟨V, hV, c, hc⟩ := ih v hvs
    refine ⟨tensorQ V 1 * U, cl_mul (tensor_cliff hV) hU, c, ?_⟩
    rw [← Matrix.mulVec_mulVec, h1, tensorQ_mulVec, hc, Matrix.one_mulVec, tensorV_smul_left, e0_split]

lemma Xb_flip {N : ℕ} {Xb : Mat N} (hh : Xbᴴ = Xb) (hs : Xb * Xb = 1) (a b : Ket N) :
    star (Xb *ᵥ a) ⬝ᵥ b = star a ⬝ᵥ (Xb *ᵥ b) := (dot_herm Xb hh a b).symm

/-- Bargmann invariant -/
noncomputable def Bg (ψ : Fin 3 → Ket n) : ℂ := (star (ψ 0) ⬝ᵥ ψ 1) * (star (ψ 1) ⬝ᵥ ψ 2) * (star (ψ 2) ⬝ᵥ ψ 0)

lemma proj_smul_unit {N : ℕ} (c : ℂ) (v : Ket N) (h : Complex.normSq c = 1) : proj (c • v) = proj v := by
  rw [proj_smul]
  have : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, h]; norm_num
  rw [this, one_smul]

/-- normal form of nearest-neighbour triples -/
lemma normal_form (ψ : Fin 3 → Ket (n+1)) (hψ : NNtrip ψ) :
    ∃ U : Mat (n+1), IsClifford U ∧ ∃ k : ℕ, (k = 1 ∧ (Bg ψ).im = 1/4 ∨ k = 3 ∧ (Bg ψ).im = -(1/4)) ∧
      proj (U *ᵥ ψ 0) = proj (tensorV (e0 : Ket n) (e0 : Ket 1)) ∧
      proj (U *ᵥ ψ 1) = proj (tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX 0)) ∧
      proj (U *ᵥ ψ 2) = proj (tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX k)) := by
  obtain ⟨G, hG, hfG, Xb, Zb, hfix, ⟨hXP, hXh, hXX⟩, hXG, ⟨hZP, hZh, hZZ⟩, hZG, hZX, hZ0, hX1, horth, hdec⟩ := logical ψ hψ
  have hu : ∀ a, star (ψ a) ⬝ᵥ ψ a = 1 := fun a => dot_self_one _ (hψ.1 a).1
  have hd : ∀ a, ψ a = (star (ψ 0) ⬝ᵥ ψ a) • ψ 0 + (star (Xb *ᵥ ψ 0) ⬝ᵥ ψ a) • (Xb *ᵥ ψ 0) := fun a => by
    rw [← hdec, avgP_fix hG hfG _ (hfix a)]
  have hXu : star (Xb *ᵥ ψ 0) ⬝ᵥ (Xb *ᵥ ψ 0) = 1 := by rw [herm_unit_dot hXh hXX, hu 0]
  set α := star (ψ 0) ⬝ᵥ ψ 1 with hα
  have hα' : star (Xb *ᵥ ψ 0) ⬝ᵥ ψ 1 = α := by rw [Xb_flip hXh hXX, hX1]
  set γ := star (ψ 0) ⬝ᵥ ψ 2 with hγ
  set δ := star (Xb *ᵥ ψ 0) ⬝ᵥ ψ 2 with hδ
  have h1 := hd 1
  rw [hα', ← hα] at h1
  have h2 := hd 2
  have nα : Complex.normSq α = 1/2 := by rw [hα, ← ovl_proj]; exact hψ.2 0 1 (by decide)
  have nγ : Complex.normSq γ = 1/2 := by rw [hγ, ← ovl_proj]; exact hψ.2 0 2 (by decide)
  have nδ : Complex.normSq δ = 1/2 := by
    have h3 := hu 2
    rw [h2, dot_comb _ _ (hu 0) hXu horth, ← hγ, ← hδ] at h3
    have h4 : ((Complex.normSq γ + Complex.normSq δ : ℝ) : ℂ) = 1 := by
      rw [← h3]; push_cast; rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; rfl
    have h5 : Complex.normSq γ + Complex.normSq δ = 1 := by exact_mod_cast h4
    linarith
  have h12 : star (ψ 1) ⬝ᵥ ψ 2 = star α * (γ + δ) := by
    conv_lhs => rw [h1, h2]
    rw [dot_comb _ _ (hu 0) hXu horth]; ring
  have n12 : Complex.normSq (γ + δ) = 1 := by
    have h3 : Complex.normSq (star (ψ 1) ⬝ᵥ ψ 2) = 1/2 := by rw [← ovl_proj]; exact hψ.2 1 2 (by decide)
    rw [h12, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, nα] at h3
    linarith
  have hγ0 : γ ≠ 0 := by intro h; rw [h] at nγ; simp at nγ
  set r := star γ * δ with hr
  have hrre : r.re = 0 := by
    rw [Complex.normSq_add, nγ, nδ] at n12
    have : (γ * (starRingEnd ℂ) δ).re = r.re := by
      rw [← Complex.conj_re, hr]; simp
    linarith
  have hrn : Complex.normSq r = 1/4 := by rw [hr, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, nγ, nδ]; norm_num
  have hBg : Bg ψ = 1/4 + r/2 := by
    have e20 : star (ψ 2) ⬝ᵥ ψ 0 = star γ := by rw [hγ, ← dot_conj]
    have a1 : α * star α = 1/2 := by rw [Complex.star_def, Complex.mul_conj, nα]; push_cast; rfl
    have g1 : γ * star γ = 1/2 := by rw [Complex.star_def, Complex.mul_conj, nγ]; push_cast; rfl
    unfold Bg
    rw [h12, e20, ← hα]
    linear_combination (γ + δ) * star γ * a1 + 1/2 * g1 + 1/2 * (sub_eq_zero.mpr hr : r - star γ * δ = 0)
  have hBim : (Bg ψ).im = r.im / 2 := by
    rw [hBg]
    simp [Complex.add_im, Complex.div_im]
  have hrim : r.im = 1/2 ∨ r.im = -(1/2) := by
    rw [Complex.normSq_apply, hrre] at hrn
    have : (r.im - 1/2) * (r.im + 1/2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hδγ : δ = γ * (2 * r) := by
    have g1 : γ * star γ = 1/2 := by rw [Complex.star_def, Complex.mul_conj, nγ]; push_cast; rfl
    rw [hr]; linear_combination (-2 * δ) * g1
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℕ, (k = 1 ∧ (Bg ψ).im = 1/4 ∨ k = 3 ∧ (Bg ψ).im = -(1/4)) ∧ 2 * r = Complex.I ^ k := by
    rcases hrim with h | h
    · refine ⟨1, Or.inl ⟨rfl, by rw [hBim, h]; norm_num⟩, ?_⟩
      apply Complex.ext <;> simp [hrre, h]
    · refine ⟨3, Or.inr ⟨rfl, by rw [hBim, h]; norm_num⟩, ?_⟩
      apply Complex.ext <;> simp [hrre, h, pow_succ]
  have hZHP : HP Zb := HP_anti_ne hZP hZh hXX hZX
  have hXHP : HP Xb := HP_anti_ne hXP hXh hZZ (by rw [hZX, neg_neg])
  obtain ⟨U1, hU1, hUZ, hUX⟩ := pair_trans hZHP hXHP hZX
  have hUU : star U1 * U1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU1.1
  have hfx : Zl n *ᵥ (U1 *ᵥ ψ 0) = U1 *ᵥ ψ 0 := by
    rw [← hUZ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec, hZ0]
  have hXc : Xl n *ᵥ (U1 *ᵥ ψ 0) = U1 *ᵥ (Xb *ᵥ ψ 0) := by
    rw [← hUX, Matrix.mulVec_mulVec, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hv1 := fixed_Zl hfx
  set v := contr (e0 : Ket 1) (U1 *ᵥ ψ 0)
  have hvs : IsStabilizerState v := factor_stab (e0_stab : IsStabilizerState (e0 : Ket 1)) (hv1 ▸ clifford_stab hU1 (hψ.1 0))
  obtain ⟨V, hV, c, hc⟩ := stab_clifford n v hvs
  have hcn : Complex.normSq c = 1 := by
    have h3 : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = 1 := by rw [unitary_dot hV.1, dot_self_one _ hvs.1]
    rw [hc, star_smul, smul_dotProduct, dotProduct_smul, dot_self_one _ (e0_stab : IsStabilizerState (e0 : Ket n)).1, smul_eq_mul, smul_eq_mul, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h3
    exact_mod_cast h3
  set U := tensorQ V 1 * U1 with hU
  have u0 : U *ᵥ ψ 0 = c • tensorV (e0 : Ket n) (e0 : Ket 1) := by
    rw [hU, ← Matrix.mulVec_mulVec, hv1, tensorQ_mulVec, hc, Matrix.one_mulVec, tensorV_smul_left]
  have uX : U *ᵥ (Xb *ᵥ ψ 0) = c • tensorV (e0 : Ket n) (pauliOp WX *ᵥ (e0 : Ket 1)) := by
    rw [hU, ← Matrix.mulVec_mulVec, ← hXc, hv1, Xl, tensorQ_mulVec, tensorQ_mulVec, Matrix.one_mulVec, hc, Matrix.one_mulVec, tensorV_smul_left]
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by simp)
  have gen : ∀ (β : ℂ) (j : ℕ), Complex.normSq β = 1/2 → 
      proj (β • (c • tensorV (e0 : Ket n) (e0 : Ket 1)) + (β * Complex.I^j) • (c • tensorV (e0 : Ket n) (pauliOp WX *ᵥ (e0 : Ket 1)))) =
        proj (tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX j)) := by
    intro β j hβ
    rw [← proj_smul_unit (β * c * ((Real.sqrt 2 : ℝ) : ℂ)) (tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX j)) (by
      rw [Complex.normSq_mul, Complex.normSq_mul, hβ, hcn, normSq_sqrt2]; norm_num)]
    congr 1
    have e1 : ∀ Y : Ket (n+1), (β * c * ((Real.sqrt 2 : ℝ) : ℂ)) • (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Y) = (β * c) • Y := by
      intro Y
      rw [smul_smul, mul_assoc, hs2, mul_one]
    rw [nbr, tensorV_smul_right, tensorV_add_right, tensorV_smul_right, e1, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2; ring
  refine ⟨U, cl_mul (tensor_cliff hV) hU1, k, hk, ?_, ?_, ?_⟩
  · rw [u0, proj_smul_unit c _ hcn]
  · rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, u0, uX, ← gen α 0 nα, pow_zero, mul_one]
  · rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, u0, uX, ← gen γ k nγ, ← hk2, ← hδγ]

lemma Bg_swap (ψ : Fin 3 → Ket n) : Bg ![ψ 0, ψ 2, ψ 1] = star (Bg ψ) := by
  unfold Bg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, star_mul']
  rw [← dot_conj, ← dot_conj, ← dot_conj]
  simp
  ring

lemma swap_NN {ψ : Fin 3 → Ket n} (h : NNtrip ψ) : NNtrip ![ψ 0, ψ 2, ψ 1] := by
  rw [← NNtrip_iff]
  exact ⟨h.1 0, h.1 2, h.1 1, h.2 0 2 (by decide), h.2 2 1 (by decide), h.2 0 1 (by decide)⟩

/-- single-qubit vector as function on Bool -/
def toK (w : Bool → ℂ) : Ket 1 := fun x => w (x 0)

lemma embed_eq (w : Bool → ℂ) [hz : NeZero (n+1)] :
    Uperm n * proj (tensorV (e0 : Ket n) (toK w)) * star (Uperm n) = embedFirst (proj w) := by
  have hz0 : (@OfNat.ofNat (Fin (n+1)) 0 (@Fin.instOfNat (n+1) hz 0)) = (⟨0, Nat.succ_pos n⟩ : Fin (n+1)) := by
    apply Fin.ext; simp
  rw [Uperm_conj]
  ext x y
  have hF : ∀ x : Fin (n+1) → Bool, (splitEquiv n 1 (Fp n x)) = (fun i => x i.succ, fun _ => x ⟨0, Nat.succ_pos n⟩) := by
    intro x
    rw [split_apply, Fp_apply]
    refine Prod.ext ?_ ?_
    · funext i; simp only [Function.comp]; congr 1
      apply Fin.ext; simp [piq, finAddFlip]
    · funext i; simp only [Function.comp]; congr 1
      apply Fin.ext; simp [piq, finAddFlip]
  have hall : ∀ x : Fin (n+1) → Bool, (∀ i : Fin (n+1), i ≠ 0 → x i = false) ↔ (fun i : Fin n => x i.succ) = fun _ => false := by
    intro x
    constructor
    · intro h; funext i; exact h _ (by rw [hz0]; exact fun h => by simpa using congrArg Fin.val h)
    · intro h i hi
      rw [hz0] at hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact congrFun h j
  have hL : (proj (tensorV (e0 : Ket n) (toK w))).submatrix (Fp n) (Fp n) x y =
      (if (fun i : Fin n => x i.succ) = (fun _ => false) then 1 else 0) * w (x ⟨0, Nat.succ_pos n⟩) * 
        star ((if (fun i : Fin n => y i.succ) = (fun _ => false) then 1 else 0) * w (y ⟨0, Nat.succ_pos n⟩)) := by
    simp only [Matrix.submatrix_apply, proj, Matrix.vecMulVec_apply, Pi.star_apply, tensorV, hF, e0, toK]
  rw [hL]
  by_cases H : (∀ i : Fin (n+1), i ≠ 0 → x i = false) ∧ (∀ i : Fin (n+1), i ≠ 0 → y i = false)
  · have hR : embedFirst (n := n+1) (proj w) x y = proj w (x 0) (y 0) := by
      unfold embedFirst; simp only [Matrix.of_apply]; rw [if_pos H]
    rw [hR, if_pos ((hall x).mp H.1), if_pos ((hall y).mp H.2), hz0]
    simp [proj, Matrix.vecMulVec_apply]
  · have hR : embedFirst (n := n+1) (proj w) x y = 0 := by
      unfold embedFirst; simp only [Matrix.of_apply]; rw [if_neg H]
    rw [hR]
    rw [not_and_or] at H
    rcases H with h | h
    · rw [if_neg (fun h' => h ((hall x).mpr h'))]; simp
    · rw [if_neg (fun h' => h ((hall y).mpr h'))]; simp

lemma toK0 : toK ket0 = e0 := by
  funext x
  rcases f1_cases x with rfl | rfl <;> simp [toK, ket0, e0, x0, x1, funext_iff]
lemma toKp : toK ketPlus = nbr (e0 : Ket 1) WX 0 := by
  funext x
  rcases f1_cases x with rfl | rfl
  · rw [nbr_x0]; simp [toK, ketPlus]
  · simp [toK, ketPlus, nbr, e0_x1, e1_x1]
lemma toKi : toK ketPlusI = nbr (e0 : Ket 1) WX 1 := by
  funext x
  rcases f1_cases x with rfl | rfl
  · rw [nbr_x0]; simp [toK, ketPlusI, x0]
  · simp [toK, ketPlusI, nbr, e0_x1, e1_x1, x1]; ring

lemma embedFirst_lin [NeZero n] (A B C : Matrix Bool Bool ℂ) :
    embedFirst (n := n) (A + B - C) = embedFirst A + embedFirst B - embedFirst C := by
  ext x y
  simp only [embedFirst, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma proj_mulVec {N : ℕ} (U : Mat N) (v : Ket N) : proj (U *ᵥ v) = U * proj v * star U := by
  unfold proj
  rw [Matrix.star_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_eq_conjTranspose]

lemma witness_eq (U : Mat (n+1)) [NeZero (n+1)] : witnessU U =
    proj (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX 0))) +
    proj (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) (nbr (e0 : Ket 1) WX 1))) -
    proj (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) (e0 : Ket 1))) := by
  rw [← toKp, ← toKi, ← toK0]
  simp only [proj_mulVec, embed_eq]
  unfold witnessU baseWitness1
  rw [embedFirst_lin, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]

lemma ovl_comm {N : ℕ} (A B : Mat N) : ovl A B = ovl B A := by unfold ovl; rw [Matrix.trace_mul_comm]
lemma ovl_lin {N : ℕ} (A B C D : Mat N) : ovl (A + B - C) D = ovl D A + ovl D B - ovl D C := by
  rw [ovl_comm]; simp [ovl, Matrix.mul_add, Matrix.mul_sub]

theorem lemma3 {N : ℕ} [hN : NeZero N] (ρ : Mat N) :
    TriangleDetected ρ ↔ ∃ U : Mat N, IsClifford U ∧ ovl (witnessU U) ρ < 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  constructor
  · rintro ⟨ψ₁, ψ₂, ψ₃, hT, hdet⟩
    have key : ∀ ψ : Fin 3 → Ket (n+1), NNtrip ψ → (Bg ψ).im = 1/4 →
        ovl ρ (proj (ψ 0)) > ovl ρ (proj (ψ 1)) + ovl ρ (proj (ψ 2)) →
        ∃ U : Mat (n+1), IsClifford U ∧ ovl (witnessU U) ρ < 0 := by
      intro ψ hψ hB hd
      obtain ⟨U, hU, k, hk, h0, h1, h2⟩ := normal_form ψ hψ
      have hk1 : k = 1 := by
        rcases hk with h | h
        · exact h.1
        · rw [h.2] at hB; norm_num at hB
      subst hk1
      have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
      have hRR : star (Uperm n) * Uperm n = 1 := Matrix.mem_unitaryGroup_iff'.mp Uperm_unitary
      have back : ∀ (a b : Ket (n+1)), proj (U *ᵥ a) = proj b → proj ((star U * star (Uperm n)) *ᵥ (Uperm n *ᵥ b)) = proj a := by
        intro a b h
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hRR, Matrix.mul_one, proj_mulVec, ← h, ← proj_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      refine ⟨star U * star (Uperm n), cl_mul (clifford_star hU) (clifford_star Uperm_clifford), ?_⟩
      rw [witness_eq, back _ _ h0, back _ _ h1, back _ _ h2, ovl_lin]
      linarith
    have hNN := (NNtrip_iff ψ₁ ψ₂ ψ₃).mp hT
    obtain ⟨_, _, k, hk, _⟩ := normal_form _ hNN
    rcases hk with ⟨_, h⟩ | ⟨_, h⟩
    · exact key _ hNN h hdet
    · refine key _ (swap_NN hNN) ?_ ?_
      · rw [Bg_swap, Complex.star_def, Complex.conj_im, h]; norm_num
      · change ovl ρ (proj ψ₁) > ovl ρ (proj ψ₃) + ovl ρ (proj ψ₂)
        linarith
  · rintro ⟨U, hU, hneg⟩
    rw [witness_eq, ovl_lin] at hneg
    have hs := single_nn 1 (Or.inl rfl)
    have hC := cl_mul hU (Uperm_clifford (n := n))
    have hst : ∀ w : Ket 1, IsStabilizerState w → IsStabilizerState (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) w)) := fun w hw =>
      clifford_stab hU (clifford_stab Uperm_clifford (tensorV_stab e0_stab hw))
    have hov : ∀ w w' : Ket 1, ovl (proj (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) w))) (proj (U *ᵥ (Uperm n *ᵥ tensorV (e0 : Ket n) w'))) = ovl (proj w) (proj w') := by
      intro w w'
      rw [ovl_conj hU, ovl_conj Uperm_clifford, ovl_proj, ovl_proj, dot_tensorV, dot_self_one _ (e0_stab : IsStabilizerState (e0 : Ket n)).1, one_mul]
    refine ⟨_, _, _, ⟨hst _ hs.1, hst _ hs.2.1, hst _ hs.2.2.1, ?_, ?_, ?_⟩, by linarith⟩
    · rw [hov]; exact hs.2.2.2.1
    · rw [hov]; exact hs.2.2.2.2.1
    · rw [hov]; exact hs.2.2.2.2.2

end CL
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped Kronecker ComplexOrder
open TriangleMagic QThermalClassical QThermalClassical.Supplement

namespace PA

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def pph (a b : Fin 4) : ℕ :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1 else 3

def pw (a b : Fin 4) : Fin 4 := 
  if a = 0 then b else if b = 0 then a else if a = b then 0 else
    if a ≠ 1 ∧ b ≠ 1 then 1 else if a ≠ 2 ∧ b ≠ 2 then 2 else 3

lemma pauli1_mul (a b : Fin 4) : pauli1 a * pauli1 b = (Complex.I ^ pph a b) • pauli1 (pw a b) := by
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pph, pw, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply, pow_succ])

lemma pauli1_herm (a : Fin 4) : (pauli1 a).conjTranspose = pauli1 a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.conjTranspose_apply])

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp fun q => M q * N q := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
  simp

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) : (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]

lemma pauliOp_mul (P P' : PauliWord Q) : pauliOp P * pauliOp P' =
    (Complex.I ^ (∑ q, pph (P q) (P' q))) • pauliOp (fun q => pw (P q) (P' q)) := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_mul]
  rw [tensorOp_smul, Finset.prod_pow_eq_pow_sum]

lemma pauliOp_one : pauliOp (fun _ : Q => (0 : Fin 4)) = 1 := by
  unfold pauliOp
  simp only [pauli1, if_true]
  exact tensorOp_one

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  rw [pauliOp_mul]
  have h1 : ∀ a, pph a a = 0 := by decide
  have h2 : ∀ a, pw a a = 0 := by decide
  simp [h1, h2, pauliOp_one]

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P).conjTranspose = pauliOp P := by
  ext a b
  simp only [pauliOp, tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  conv_rhs => rw [← pauli1_herm]
  rfl

lemma pauliOp_trace (P : PauliWord Q) (hP : P ≠ fun _ => 0) : (pauliOp P).trace = 0 := by
  unfold pauliOp
  rw [tensorOp_trace]
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hP
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  rw [pauli1_trace, if_neg hq]

lemma I_pow_mod (k : ℕ) : ∃ j : Fin 4, Complex.I ^ k = Complex.I ^ (j : ℕ) :=
  ⟨⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, (Complex.I_pow_eq_pow_mod k)⟩

lemma mem_pg (k : ℕ) (P : PauliWord Q) : (Complex.I ^ k) • pauliOp P ∈ pauliGroup Q := by
  obtain ⟨j, hj⟩ := I_pow_mod k
  exact ⟨j, P, by rw [hj]⟩

lemma pg_mul {g h : Op Q} (hg : g ∈ pauliGroup Q) (hh : h ∈ pauliGroup Q) : g * h ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  obtain ⟨k, P', rfl⟩ := hh
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul, smul_smul, smul_smul, ← pow_add, ← pow_add]
  exact mem_pg _ _

lemma pg_one : (1 : Op Q) ∈ pauliGroup Q := by
  have := mem_pg (Q := Q) 0 (fun _ => 0)
  simpa [pauliOp_one] using this

lemma pg_neg {g : Op Q} (hg : g ∈ pauliGroup Q) : -g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  have := mem_pg (Q := Q) (j + 2) P
  rw [pow_add, Complex.I_sq] at this
  simpa using this

lemma pg_smulI {g : Op Q} (hg : g ∈ pauliGroup Q) (k : ℕ) : (Complex.I^k) • g ∈ pauliGroup Q := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [smul_smul, ← pow_add]
  exact mem_pg _ P

lemma one_ne_neg_one : (1 : Op Q) ≠ -1 := by
  intro h
  have := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  simp at this
  norm_num at this

/-- square of an element -/
lemma pg_sq {g : Op Q} (hg : g ∈ pauliGroup Q) : (g * g = 1 ∧ g.conjTranspose = g) ∨ (g * g = -1 ∧ g.conjTranspose = -g) := by
  obtain ⟨j, P, rfl⟩ := hg
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliOp_sq, smul_smul, Matrix.conjTranspose_smul, pauliOp_herm]
  fin_cases j <;> simp [pow_succ]

lemma pg_trace {g : Op Q} (hg : g ∈ pauliGroup Q) (h1 : ∀ k : ℕ, g ≠ (Complex.I^k) • 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hg
  by_cases hP : P = fun _ => 0
  · subst hP
    rw [pauliOp_one] at h1
    exact absurd rfl (h1 j)
  · rw [Matrix.trace_smul, pauliOp_trace P hP, smul_zero]

/-- stabilizer group predicate (without cardinality) -/
structure IsSG (S : Set (Op Q)) : Prop where
  sub : S ⊆ pauliGroup Q
  one : (1 : Op Q) ∈ S
  mul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S
  comm : ∀ g ∈ S, ∀ h ∈ S, Commute g h
  neg : (-1 : Op Q) ∉ S

lemma IsSG.sq {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g * g = 1 := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.1
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.herm {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) : g.conjTranspose = g := by
  rcases pg_sq (h.sub hg) with h1 | h1
  · exact h1.2
  · exact absurd (h1.1 ▸ h.mul g hg g hg) h.neg

lemma IsSG.trace {S : Set (Op Q)} (h : IsSG S) {g : Op Q} (hg : g ∈ S) (h1 : g ≠ 1) : g.trace = 0 := by
  refine pg_trace (h.sub hg) fun k hk => ?_
  have h2 := h.sq hg
  obtain ⟨j, hj⟩ := I_pow_mod k
  rw [hj] at hk
  rw [hk, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at h2
  have hn := h.neg
  fin_cases j
  · simp at hk; exact h1 hk
  · simp at h2; exact one_ne_neg_one h2.symm
  · simp at hk; exact hn (hk ▸ hg)
  · simp [pow_succ] at h2; exact one_ne_neg_one h2.symm

lemma pg_finite : (pauliGroup Q).Finite := by
  refine (Set.finite_range (fun p : Fin 4 × PauliWord Q => (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2)).subset ?_
  rintro M ⟨j, P, rfl⟩
  exact ⟨(j, P), rfl⟩

lemma IsSG.finite {S : Set (Op Q)} (h : IsSG S) : S.Finite := pg_finite.subset h.sub

lemma proj_mul_proj {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : proj ψ * proj ψ = proj ψ := by
  unfold proj
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have : star ψ ⬝ᵥ ψ = 1 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast h
  rw [this, one_smul]

lemma proj_trace {ι : Type} [Fintype ι] (ψ : ι → ℂ) (h : ∑ a, ‖ψ a‖^2 = 1) : (proj ψ).trace = 1 := by
  unfold proj
  rw [Matrix.trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj']
  exact_mod_cast h

lemma proj_herm {ι : Type} (ψ : ι → ℂ) : (proj ψ).conjTranspose = proj ψ := by
  ext; simp [proj, Matrix.vecMulVec_apply, mul_comm]

/-- The projector on a stabilizer state is the normalised group sum. -/
lemma proj_eq_sum (ψ : (Q → Bool) → ℂ) (hψ : ∑ a, ‖ψ a‖^2 = 1) (S : Set (Op Q)) (hS : IsSG S)
    (hc : S.ncard = 2 ^ Fintype.card Q) (hst : ∀ g ∈ S, Matrix.mulVec g ψ = ψ) :
    proj ψ = ((2:ℂ) ^ Fintype.card Q)⁻¹ • ∑ g ∈ hS.finite.toFinset, g := by
  classical
  set T := hS.finite.toFinset with hT
  have hmem : ∀ g, g ∈ T ↔ g ∈ S := fun g => by simp [hT]
  have hcT : (T.card : ℂ) = (2:ℂ) ^ Fintype.card Q := by
    rw [hT, ← Set.ncard_eq_toFinset_card S hS.finite, hc]; push_cast; rfl
  have hne : ((2:ℂ) ^ Fintype.card Q) ≠ 0 := by positivity
  set c := ((2:ℂ) ^ Fintype.card Q)⁻¹ with hcdef
  have hcc : c * (2:ℂ) ^ Fintype.card Q = 1 := inv_mul_cancel₀ hne
  set Sg := ∑ g ∈ T, g with hSgd
  have hgS : ∀ g ∈ T, g * Sg = Sg := by
    intro g hg
    rw [hSgd, Finset.mul_sum]
    refine Finset.sum_bij' (fun x _ => g * x) (fun x _ => g * x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x hx; exact (hmem _).2 (hS.mul _ ((hmem _).1 hg) _ ((hmem _).1 hx))
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rw [← Matrix.mul_assoc, hS.sq ((hmem _).1 hg), Matrix.one_mul]
    · intro x _; rfl
  have hSS : Sg * Sg = ((2:ℂ) ^ Fintype.card Q) • Sg := by
    conv_lhs => rw [hSgd, Finset.sum_mul]
    rw [Finset.sum_congr rfl hgS, Finset.sum_const, ← hcT, Nat.cast_smul_eq_nsmul]
  set Pr := c • Sg with hPrd
  have hPP : Pr * Pr = Pr := by
    rw [hPrd, Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul c ((2:ℂ) ^ Fintype.card Q), hcc, one_smul]
  have hSh : Sg.conjTranspose = Sg := by
    rw [hSgd, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun g hg => hS.herm ((hmem _).1 hg)
  have hPh : Pr.conjTranspose = Pr := by
    rw [hPrd, Matrix.conjTranspose_smul, hSh]; simp [hcdef]
  have hPt : Pr.trace = 1 := by
    rw [hPrd, Matrix.trace_smul, hSgd, Matrix.trace_sum, Finset.sum_eq_single 1]
    · rw [Matrix.trace_one]; simp [hcdef, hne]
    · intro g hg h1; exact hS.trace ((hmem _).1 hg) h1
    · intro h; exact absurd ((hmem _).2 hS.one) h
  have hPψ : Pr.mulVec ψ = ψ := by
    rw [hPrd, Matrix.smul_mulVec, hSgd, Matrix.sum_mulVec, Finset.sum_congr rfl fun g hg => hst g ((hmem _).1 hg),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hcT, smul_smul, hcc, one_smul]
  have h1 : Pr * proj ψ = proj ψ := by
    unfold proj; rw [Matrix.mul_vecMulVec, hPψ]
  have h2 : proj ψ * Pr = proj ψ := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, proj_herm, hPh] at this
  have h3 : (Pr - proj ψ).conjTranspose * (Pr - proj ψ) = Pr - proj ψ := by
    rw [Matrix.conjTranspose_sub, proj_herm, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, h1, h2,
      proj_mul_proj ψ hψ]; abel
  have h4 : ((Pr - proj ψ).conjTranspose * (Pr - proj ψ)).trace = 0 := by
    rw [h3, Matrix.trace_sub, hPt, proj_trace ψ hψ, sub_self]
  have h5 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h4
  exact (sub_eq_zero.mp h5).symm

def pidx (p : Fin 4 × PauliWord Q) : Op Q := (Complex.I ^ (p.1 : ℕ)) • pauliOp p.2

lemma exists_gen {S : Set (Op Q)} (hS : IsSG S) (hc : S.ncard = 2 ^ Fintype.card Q) :
    ∀ j ≤ Fintype.card Q, ∃ w : Fin j → Fin 4 × PauliWord Q,
      ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S ∧
      2 ^ j ≤ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) : Set (Op Q)).ncard := by
  intro j
  let SM : Submonoid (Op Q) := { carrier := S, mul_mem' := fun ha hb => hS.mul _ ha _ hb, one_mem' := hS.one }
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      intro x hx
      have : x = 1 := hx
      rw [this]; exact hS.one
    · have : Set.range (pidx (Q := Q) ∘ (Fin.elim0 : Fin 0 → Fin 4 × PauliWord Q)) = ∅ := Set.range_eq_empty _
      rw [this, Submonoid.closure_empty]
      simp
  | succ j ih =>
    intro hj
    obtain ⟨w, hw1, hw2⟩ := ih (by omega)
    set H := (Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Op Q)) with hH
    have key : ∀ g ∈ S, ∃ p, pidx p = g := by
      intro g hg
      obtain ⟨j, P, rfl⟩ := hS.sub hg
      exact ⟨(j, P), rfl⟩
    have hsubS : ∀ p, pidx p ∈ S → ((Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) : Set (Op Q)) ⊆ S := by
      intro p hp
      change Submonoid.closure _ ≤ SM
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hp
      · simp only [Function.comp, Fin.cons_succ]
        exact hw1 (Submonoid.subset_closure ⟨i, rfl⟩)
    have hsubH : ∀ p, H ≤ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) := by
      intro p
      refine Submonoid.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, by simp⟩
    by_cases hHS : S ⊆ (H : Set (Op Q))
    · obtain ⟨p, hp⟩ := key 1 hS.one
      refine ⟨Fin.cons p w, hsubS p (hp ▸ hS.one), ?_⟩
      calc 2^(j+1) ≤ 2 ^ Fintype.card Q := Nat.pow_le_pow_right (by norm_num) hj
        _ = S.ncard := hc.symm
        _ ≤ _ := Set.ncard_le_ncard (hHS.trans (hsubH p)) (hS.finite.subset (hsubS p (hp ▸ hS.one)))
    · obtain ⟨g, hgS, hgH⟩ := Set.not_subset.mp hHS
      obtain ⟨p, hp⟩ := key g hgS
      have hpS : pidx p ∈ S := hp ▸ hgS
      refine ⟨Fin.cons p w, hsubS p hpS, ?_⟩
      have hHf : (H : Set (Op Q)).Finite := hS.finite.subset hw1
      have hgin : g ∈ Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) :=
        Submonoid.subset_closure ⟨0, by simp [hp]⟩
      have hinj : Function.Injective (fun x : Op Q => g * x) := by
        intro x y hxy
        have := congrArg (fun z => g * z) hxy
        simpa [← Matrix.mul_assoc, hS.sq hgS] using this
      have hun : (H : Set (Op Q)) ∪ (fun x => g * x) '' (H : Set (Op Q)) ⊆
          (Submonoid.closure (Set.range (pidx ∘ (Fin.cons p w : Fin (j+1) → _))) : Submonoid (Op Q)) := by
        refine Set.union_subset (hsubH p) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact Submonoid.mul_mem _ hgin (hsubH p hx)
      have hdis : Disjoint (H : Set (Op Q)) ((fun x => g * x) '' (H : Set (Op Q))) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨y, hy, rfl⟩
        apply hgH
        have : g = (g * y) * y := by rw [Matrix.mul_assoc, hS.sq (hw1 hy), Matrix.mul_one]
        rw [this]
        exact Submonoid.mul_mem _ hx hy
      have := Set.ncard_le_ncard hun (hS.finite.subset (hsubS p hpS))
      rw [Set.ncard_union_eq hdis hHf (hHf.image _), Set.ncard_image_of_injective _ hinj] at this
      rw [pow_succ]
      have hw2' : 2 ^ j ≤ (H : Set (Op Q)).ncard := hw2
      omega

lemma isSG_of_stab {S : Set (Op Q)} (h2 : S ⊆ pauliGroup Q) (h3 : (1 : Op Q) ∈ S) 
    (h4 : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) (h5 : ∀ g ∈ S, ∀ h ∈ S, Commute g h) (h6 : (-1 : Op Q) ∉ S) : IsSG S :=
  ⟨h2, h3, h4, h5, h6⟩

open Classical in
noncomputable def genProj (n : ℕ) (w : Fin n → Fin 4 × PauliWord (Fin n)) : Mat n :=
  ((2:ℂ) ^ n)⁻¹ • ∑ᶠ g ∈ ((Submonoid.closure (Set.range (pidx ∘ w)) : Submonoid (Mat n)) : Set (Mat n)), g

lemma stabProj_sub (n : ℕ) : stabProj n ⊆ Set.range (genProj n) := by
  rintro _ ⟨ψ, ⟨h1, S, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
  have hS := isSG_of_stab h2 h3 h4 h5 h6
  obtain ⟨w, hw1, hw2⟩ := exists_gen hS h7 n (by simp)
  have hcn : S.ncard = 2 ^ n := by rw [h7, Fintype.card_fin]
  rw [← hcn] at hw2
  have he := Set.eq_of_subset_of_ncard_le hw1 hw2 hS.finite
  have h9 := proj_eq_sum ψ h1 S hS h7 h8
  rw [Fintype.card_fin] at h9
  refine ⟨w, ?_⟩
  rw [h9, genProj, he, finsum_mem_eq_finite_toFinset_sum _ hS.finite]

lemma stabProj_finite (n : ℕ) : (stabProj n).Finite := (Set.finite_range _).subset (stabProj_sub n)

lemma stabProj_card (n : ℕ) (hn : 1 ≤ n) : (stabProj n).ncard ≤ 2 ^ (4 * n ^ 2) := by
  classical
  refine (Set.ncard_le_ncard (stabProj_sub n) (Set.finite_range _)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  have h4 : 4 = 2^2 := by norm_num
  calc (4 * 4^n)^n = 2^((2+2*n)*n) := by
        rw [pow_mul]; congr 1; rw [pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end PA
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace CT
open W12TM2 CL
open Classical
noncomputable section

variable {n : ℕ}

lemma unit_of_stab {φ : Ket n} (h : IsStabilizerState φ) : star φ ⬝ᵥ φ = 1 := dot_self_one _ h.1

lemma ovl_self {φ : Ket n} (h : IsStabilizerState φ) : ovl (proj φ) (proj φ) = 1 := by
  rw [ovl_proj, unit_of_stab h]; simp

/-- first part of the normal form -/
lemma span_form (ψ : Fin 3 → Ket n) (hψ : NNtrip ψ) :
    ∃ Xb ∈ pauliGroup (Fin n), star (ψ 0) ⬝ᵥ (Xb *ᵥ ψ 0) = 0 ∧ ∃ α γ : ℂ, Complex.normSq α = 1/2 ∧ Complex.normSq γ = 1/2 ∧
      ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ ψ 1 = α • (ψ 0 + Xb *ᵥ ψ 0) ∧ ψ 2 = γ • (ψ 0 + (Complex.I ^ k) • (Xb *ᵥ ψ 0)) := by
  obtain ⟨G, hG, hfG, Xb, Zb, hfix, ⟨hXP, hXh, hXX⟩, hXG, ⟨hZP, hZh, hZZ⟩, hZG, hZX, hZ0, hX1, horth, hdec⟩ := logical ψ hψ
  have hu : ∀ a, star (ψ a) ⬝ᵥ ψ a = 1 := fun a => dot_self_one _ (hψ.1 a).1
  have hd : ∀ a, ψ a = (star (ψ 0) ⬝ᵥ ψ a) • ψ 0 + (star (Xb *ᵥ ψ 0) ⬝ᵥ ψ a) • (Xb *ᵥ ψ 0) := fun a => by
    rw [← hdec, avgP_fix hG hfG _ (hfix a)]
  have hXu : star (Xb *ᵥ ψ 0) ⬝ᵥ (Xb *ᵥ ψ 0) = 1 := by rw [herm_unit_dot hXh hXX, hu 0]
  set α := star (ψ 0) ⬝ᵥ ψ 1 with hα
  have hα' : star (Xb *ᵥ ψ 0) ⬝ᵥ ψ 1 = α := by rw [Xb_flip hXh hXX, hX1]
  set γ := star (ψ 0) ⬝ᵥ ψ 2 with hγ
  set δ := star (Xb *ᵥ ψ 0) ⬝ᵥ ψ 2 with hδ
  have h1 := hd 1
  rw [hα', ← hα] at h1
  have h2 := hd 2
  have nα : Complex.normSq α = 1/2 := by rw [hα, ← ovl_proj]; exact hψ.2 0 1 (by decide)
  have nγ : Complex.normSq γ = 1/2 := by rw [hγ, ← ovl_proj]; exact hψ.2 0 2 (by decide)
  have nδ : Complex.normSq δ = 1/2 := by
    have h3 := hu 2
    rw [h2, dot_comb _ _ (hu 0) hXu horth, ← hγ, ← hδ] at h3
    have h4 : ((Complex.normSq γ + Complex.normSq δ : ℝ) : ℂ) = 1 := by
      rw [← h3]; push_cast; rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; rfl
    have h5 : Complex.normSq γ + Complex.normSq δ = 1 := by exact_mod_cast h4
    linarith
  have h12 : star (ψ 1) ⬝ᵥ ψ 2 = star α * (γ + δ) := by
    conv_lhs => rw [h1, h2]
    rw [dot_comb _ _ (hu 0) hXu horth]; ring
  have n12 : Complex.normSq (γ + δ) = 1 := by
    have h3 : Complex.normSq (star (ψ 1) ⬝ᵥ ψ 2) = 1/2 := by rw [← ovl_proj]; exact hψ.2 1 2 (by decide)
    rw [h12, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, nα] at h3
    linarith
  have hγ0 : γ ≠ 0 := by intro h; rw [h] at nγ; simp at nγ
  set r := star γ * δ with hr
  have hrre : r.re = 0 := by
    rw [Complex.normSq_add, nγ, nδ] at n12
    have : (γ * (starRingEnd ℂ) δ).re = r.re := by
      rw [← Complex.conj_re, hr]; simp
    linarith
  have hrn : Complex.normSq r = 1/4 := by rw [hr, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, nγ, nδ]; norm_num
  have hrim : r.im = 1/2 ∨ r.im = -(1/2) := by
    rw [Complex.normSq_apply, hrre] at hrn
    have : (r.im - 1/2) * (r.im + 1/2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hδγ : δ = γ * (2 * r) := by
    have g1 : γ * star γ = 1/2 := by rw [Complex.star_def, Complex.mul_conj, nγ]; push_cast; rfl
    rw [hr]; linear_combination (-2 * δ) * g1
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℕ, (k = 1 ∨ k = 3) ∧ 2 * r = Complex.I ^ k := by
    rcases hrim with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      apply Complex.ext <;> simp [hrre, h]
    · refine ⟨3, Or.inr rfl, ?_⟩
      apply Complex.ext <;> simp [hrre, h, pow_succ]
  refine ⟨Xb, hXP, horth, α, γ, nα, nγ, k, hk, ?_, ?_⟩
  · rw [smul_add]; exact h1
  · rw [smul_add, smul_smul, ← hk2, ← hδγ]; exact h2

/-! action of Paulis on `|0…0⟩` -/
lemma pauli_e0 (W : PauliWord (Fin n)) : ∃ (j : ℕ) (z : Fin n → Bool), pauliOp W *ᵥ (e0 : Ket n) = (Complex.I ^ j) • bvec z := by
  refine ⟨∑ q, (if W q = 2 then 1 else 0 : ℕ), fun q => decide (W q = 1 ∨ W q = 2), ?_⟩
  funext x
  have h1 : (pauliOp W *ᵥ (e0 : Ket n)) x = ∏ q, pauli1 (W q) (x q) false := by
    simp only [Matrix.mulVec, dotProduct, e0, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, pauliOp, tensorOp, Matrix.of_apply]
  have h2 : ∀ (a : Fin 4) (b : Bool), pauli1 a b false = Complex.I ^ (if a = 2 then 1 else 0 : ℕ) * (if b = decide (a = 1 ∨ a = 2) then 1 else 0) := by
    intro a b
    fin_cases a <;> cases b <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]
  rw [h1]
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.prod_ite_zero]
  simp [bvec, funext_iff]

/-- `(|0⟩ + i^k |x⟩)/√2` -/
def bb (x : Fin n → Bool) (k : ℕ) : Ket n := nbr (e0 : Ket n) (xw x) k

lemma bb_eq (x : Fin n → Bool) (k : ℕ) : bb x k = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ((e0 : Ket n) + (Complex.I ^ k) • bvec x) := by
  unfold bb nbr; rw [bvec_eq]

lemma e0_eq_bvec : (e0 : Ket n) = bvec (fun _ => false) := by
  funext x; simp [e0, bvec]

lemma bvec_dotE (ψ : Ket n) (z : Fin n → Bool) : star ψ ⬝ᵥ (bvec z : Ket n) = star (ψ z) := by
  simp [dotProduct, bvec]

lemma bvec_orth {x : Fin n → Bool} (hx : x ≠ fun _ => false) : star (e0 : Ket n) ⬝ᵥ (pauliOp (xw x) *ᵥ e0) = 0 := by
  rw [← bvec_eq, bvec_dotE]
  simp [e0, hx]

lemma bb_stab {x : Fin n → Bool} (hx : x ≠ fun _ => false) (k : ℕ) : IsStabilizerState (bb x k) := by
  obtain ⟨S, hS, hcS, hfS⟩ := stab_data (e0_stab : IsStabilizerState (e0 : Ket n))
  exact neighbor_stab _ S hS hS.finite hcS hfS e0_stab.1 _ (bvec_orth hx) k

lemma bb_mod (x : Fin n → Bool) (k : ℕ) : bb x k = bb x (k % 4) := by
  rw [bb_eq, bb_eq, ← I_pow_mod]

/-- matrix entries in the first column -/
lemma proj_bb_col {x y : Fin n → Bool} (hx : x ≠ fun _ => false) (hy : y ≠ fun _ => false) (k : ℕ) :
    proj (bb x k) y (fun _ => false) = if y = x then Complex.I ^ k / 2 else 0 := by
  have hx' : (fun _ => false) ≠ x := Ne.symm hx
  simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, bb_eq, Pi.smul_apply, Pi.add_apply, e0, bvec, if_neg hy, if_neg hx', if_true, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
  have := csq
  split_ifs
  · linear_combination (Complex.I ^ k) * this
  · simp

lemma proj_e0_col {y : Fin n → Bool} (hy : y ≠ fun _ => false) : proj (e0 : Ket n) y (fun _ => false) = 0 := by
  simp [proj, Matrix.vecMulVec_apply, e0, hy]

def tr (p : (Fin n → Bool) × Fin 4) : Finset (Mat n) := {proj e0, proj (bb p.1 p.2), proj (bb p.1 (p.2 + 1))}

lemma ovl_ne {A B : Mat n} (hA : ovl A A = 1) (h : ovl A B = 1/2) : A ≠ B := by
  rintro rfl; rw [hA] at h; norm_num at h

lemma tr_facts {x : Fin n → Bool} (hx : x ≠ fun _ => false) (k : ℕ) :
    ovl (proj (e0 : Ket n)) (proj (bb x k)) = 1/2 ∧ ovl (proj (bb x k)) (proj (bb x (k+1))) = 1/2 :=
  ⟨nbr_ovl_base (unit_of_stab e0_stab) (bvec_orth hx) k, nbr_ovl_pair (unit_of_stab e0_stab) (bvec_orth hx) k⟩

lemma tr_sum {x y : Fin n → Bool} (hx : x ≠ fun _ => false) (hy : y ≠ fun _ => false) (k : Fin 4) :
    ∑ A ∈ tr (x, k), A y (fun _ => false) = if y = x then Complex.I ^ (k:ℕ) * ((1 + Complex.I)/2) else 0 := by
  obtain ⟨h1, h3⟩ := tr_facts hx k
  obtain ⟨h2, _⟩ := tr_facts hx (k+1)
  have n1 := ovl_ne (ovl_self e0_stab) h1
  have n2 := ovl_ne (ovl_self e0_stab) h2
  have n3 := ovl_ne (ovl_self (bb_stab hx k)) h3
  unfold tr
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton,
    proj_e0_col hy, proj_bb_col hx hy, proj_bb_col hx hy]
  split_ifs
  · rw [pow_succ]; ring
  · simp

lemma I_pow_inj (k k' : Fin 4) (h : Complex.I ^ (k:ℕ) = Complex.I ^ (k':ℕ)) : k = k' := by
  fin_cases k <;> fin_cases k' <;> simp [pow_succ, Complex.ext_iff] at h ⊢ <;> norm_num at h

lemma tr_inj : Set.InjOn (tr (n := n)) {p | p.1 ≠ fun _ => false} := by
  rintro ⟨x, k⟩ hx ⟨x', k'⟩ hx' h
  have hx1 : x ≠ fun _ => false := hx
  have hx1' : x' ≠ fun _ => false := hx'
  have h1 := tr_sum hx1 hx1 k
  rw [h, tr_sum hx1' hx1 k', if_pos rfl] at h1
  have hne : (1 + Complex.I)/2 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  by_cases hxx : x = x'
  · subst hxx
    rw [if_pos rfl] at h1
    have := I_pow_inj _ _ (mul_right_cancel₀ hne h1)
    rw [this]
  · rw [if_neg hxx] at h1
    exact absurd h1.symm (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hne)

lemma tr_mem {p : (Fin n → Bool) × Fin 4} (hp : p.1 ≠ fun _ => false) : tr p ∈ nnTriples n ∧ proj (e0 : Ket n) ∈ tr p := by
  obtain ⟨h1, h3⟩ := tr_facts hp p.2
  obtain ⟨h2, _⟩ := tr_facts hp (p.2+1)
  have n1 := ovl_ne (ovl_self e0_stab) h1
  have n2 := ovl_ne (ovl_self e0_stab) h2
  have n3 := ovl_ne (ovl_self (bb_stab hp p.2)) h3
  refine ⟨⟨?_, ?_, ?_⟩, by simp [tr]⟩
  · unfold tr
    rw [Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_insert_of_notMem (by simp [n3]), Finset.card_singleton]
  · intro A hA
    simp only [tr, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact ⟨_, e0_stab, rfl⟩
    · exact ⟨_, bb_stab hp _, rfl⟩
    · exact ⟨_, bb_stab hp _, rfl⟩
  · intro A hA B hB hAB
    simp only [tr, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hAB
    · exact h1
    · exact h2
    · rw [ovl_comm]; exact h1
    · exact absurd rfl hAB
    · exact h3
    · rw [ovl_comm]; exact h2
    · rw [ovl_comm]; exact h3
    · exact absurd rfl hAB

lemma proj_smul_half (α : ℂ) (v : Ket n) (h : Complex.normSq α = 1/2) : proj (α • v) = proj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • v) := by
  rw [W12TM2.proj_smul, W12TM2.proj_smul]
  congr 1
  rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, h, normSq_c]

lemma tr_surj {t : Finset (Mat n)} (ht : t ∈ nnTriples n) (h0 : proj (e0 : Ket n) ∈ t) :
    ∃ p : (Fin n → Bool) × Fin 4, p.1 ≠ (fun _ => false) ∧ tr p = t := by
  obtain ⟨hc, hs, ho⟩ := ht
  have hc2 : (t.erase (proj e0)).card = 2 := by rw [Finset.card_erase_of_mem h0, hc]
  obtain ⟨B, C, hBC, he⟩ := Finset.card_eq_two.mp hc2
  have hB : B ∈ t.erase (proj e0) := by rw [he]; simp
  have hC : C ∈ t.erase (proj e0) := by rw [he]; simp
  rw [Finset.mem_erase] at hB hC
  obtain ⟨b, hb, rfl⟩ := hs hB.2
  obtain ⟨c, hc', rfl⟩ := hs hC.2
  have hNN : NNtrip ![(e0 : Ket n), b, c] := by
    rw [← NNtrip_iff]
    exact ⟨e0_stab, hb, hc', ho _ h0 _ hB.2 (Ne.symm hB.1), ho _ hB.2 _ hC.2 hBC, ho _ h0 _ hC.2 (Ne.symm hC.1)⟩
  obtain ⟨Xb, ⟨i, W, rfl⟩, horth, α, γ, nα, nγ, k, hk, e1, e2⟩ := span_form _ hNN
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at horth e1 e2
  obtain ⟨j, z, hz⟩ := pauli_e0 W
  have hX : ((Complex.I ^ (i:ℕ)) • pauliOp W) *ᵥ (e0 : Ket n) = (Complex.I ^ ((i:ℕ) + j)) • bvec z := by
    rw [Matrix.smul_mulVec, hz, smul_smul, pow_add]
  rw [hX] at horth e1 e2
  have hz0 : z ≠ fun _ => false := by
    rintro rfl
    rw [← e0_eq_bvec, dotProduct_smul, unit_of_stab e0_stab, smul_eq_mul, mul_one] at horth
    exact pow_ne_zero _ Complex.I_ne_zero horth
  have p1 : proj b = proj (bb z ((i:ℕ)+j)) := by rw [e1, proj_smul_half _ _ nα, bb_eq]
  have p2 : proj c = proj (bb z ((i:ℕ)+j+k)) := by
    rw [e2, proj_smul_half _ _ nγ, bb_eq, smul_smul, ← pow_add, add_comm k]
  have ht : t = {proj e0, proj b, proj c} := by rw [← Finset.insert_erase h0, he]
  rcases hk with rfl | rfl
  · refine ⟨(z, ⟨((i:ℕ)+j) % 4, Nat.mod_lt _ (by norm_num)⟩), hz0, ?_⟩
    have a1 : bb z (((i:ℕ)+j) % 4) = bb z ((i:ℕ)+j) := (bb_mod _ _).symm
    have a2 : bb z (((i:ℕ)+j) % 4 + 1) = bb z ((i:ℕ)+j+1) := by
      rw [bb_mod, bb_mod z ((i:ℕ)+j+1)]; congr 1; omega
    simp only [tr, a1, a2]
    rw [ht, p1, p2]
  · refine ⟨(z, ⟨((i:ℕ)+j+3) % 4, Nat.mod_lt _ (by norm_num)⟩), hz0, ?_⟩
    have a1 : bb z (((i:ℕ)+j+3) % 4) = bb z ((i:ℕ)+j+3) := (bb_mod _ _).symm
    have a2 : bb z (((i:ℕ)+j+3) % 4 + 1) = bb z ((i:ℕ)+j) := by
      rw [bb_mod, bb_mod z ((i:ℕ)+j)]; congr 1; omega
    simp only [tr, a1, a2]
    rw [ht, p1, p2, Finset.pair_comm]

lemma count_e0 : {t | t ∈ nnTriples n ∧ proj (e0 : Ket n) ∈ t}.ncard = 4 * (2^n - 1) := by
  have h : {t | t ∈ nnTriples n ∧ proj (e0 : Ket n) ∈ t} = tr '' {p | p.1 ≠ fun _ => false} := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, rfl⟩ := tr_surj h1 h2
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact tr_mem hp
  rw [h, Set.ncard_image_of_injOn tr_inj]
  have h2 : {p : (Fin n → Bool) × Fin 4 | p.1 ≠ fun _ => false} = ({fun _ => false}ᶜ : Set (Fin n → Bool)) ×ˢ (Set.univ : Set (Fin 4)) := by
    ext p; simp
  rw [h2, Set.ncard_prod, Set.ncard_compl, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [mul_comm]

/-! Clifford action -/
def fU (U : Mat n) (P : Mat n) : Mat n := U * P * star U

lemma fU_inv {U : Mat n} (hU : IsClifford U) (P : Mat n) : fU (star U) (fU U P) = P := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  unfold fU
  rw [star_star]
  calc star U * (U * P * star U) * U = (star U * U) * P * (star U * U) := by simp only [Matrix.mul_assoc]
    _ = P := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

lemma fU_inj {U : Mat n} (hU : IsClifford U) : Function.Injective (fU U) := fun a b h => by
  rw [← fU_inv hU a, h, fU_inv hU]

lemma fU_stab {U : Mat n} (hU : IsClifford U) {P : Mat n} (h : P ∈ stabProj n) : fU U P ∈ stabProj n := by
  obtain ⟨ψ, hψ, rfl⟩ := h
  exact ⟨U *ᵥ ψ, clifford_stab hU hψ, (proj_mulVec U ψ).symm⟩

lemma fU_ovl {U : Mat n} (hU : IsClifford U) (P R : Mat n) : ovl (fU U P) (fU U R) = ovl P R := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  unfold ovl fU
  have : U * P * star U * (U * R * star U) = U * (P * R) * star U := by
    calc _ = U * P * (star U * U) * R * star U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

lemma nn_finite : (nnTriples n).Finite := by
  refine (Finset.finite_toSet (PA.stabProj_finite n).toFinset.powerset).subset ?_
  rintro t ⟨_, h, _⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff]
  intro A hA
  simpa using h hA

lemma count_le {U : Mat n} (hU : IsClifford U) (A : Mat n) :
    {t | t ∈ nnTriples n ∧ A ∈ t}.ncard ≤ {t | t ∈ nnTriples n ∧ fU U A ∈ t}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun t => t.image (fU U)) ?_ ?_ (nn_finite.subset fun t ht => ht.1)
  · rintro t ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨by rw [Finset.card_image_of_injective _ (fU_inj hU), h1], ?_, ?_⟩, Finset.mem_image_of_mem _ h4⟩
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_image] at hB
      obtain ⟨B', hB', rfl⟩ := hB
      exact fU_stab hU (h2 hB')
    · intro B hB C hC hBC
      rw [Finset.mem_image] at hB hC
      obtain ⟨B', hB', rfl⟩ := hB
      obtain ⟨C', hC', rfl⟩ := hC
      rw [fU_ovl hU]
      exact h3 _ hB' _ hC' (fun h => hBC (by rw [h]))
  · intro t _ t' _ h
    exact Finset.image_injective (fU_inj hU) h

lemma count_all {A : Mat n} (hA : A ∈ stabProj n) : {t | t ∈ nnTriples n ∧ A ∈ t}.ncard = 4 * (2^n - 1) := by
  obtain ⟨φ, hφ, rfl⟩ := hA
  obtain ⟨V, hV, c, hc⟩ := stab_clifford n φ hφ
  have hcn : Complex.normSq c = 1 := by
    have h3 : star (V *ᵥ φ) ⬝ᵥ (V *ᵥ φ) = 1 := by rw [unitary_dot hV.1, unit_of_stab hφ]
    rw [hc, star_smul, smul_dotProduct, dotProduct_smul, unit_of_stab e0_stab, smul_eq_mul, smul_eq_mul, mul_one, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h3
    exact_mod_cast h3
  have h1 : fU V (proj φ) = proj e0 := by
    unfold fU; rw [← proj_mulVec, hc, proj_smul_unit _ _ hcn]
  refine le_antisymm ?_ ?_
  · refine (count_le hV _).trans ?_
    rw [h1, count_e0]
  · have := count_le (clifford_star hV) (proj (e0 : Ket n))
    rw [count_e0, ← h1, fU_inv hV] at this
    exact this

lemma triples_count (n : ℕ) : 3 * (nnTriples n).ncard = 4 * (2^n - 1) * (stabProj n).ncard := by
  set F := (PA.stabProj_finite n).toFinset with hF
  set T := (nn_finite (n := n)).toFinset with hT
  have hTc : (nnTriples n).ncard = T.card := Set.ncard_eq_toFinset_card _ _
  have hFc : (stabProj n).ncard = F.card := Set.ncard_eq_toFinset_card _ _
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := F) (fun t A => A ∈ t)
  have h1 : ∀ t ∈ T, (F.bipartiteAbove (fun (t : Finset (Mat n)) A => A ∈ t) t).card = 3 := by
    intro t ht
    have ht' : t ∈ nnTriples n := by simpa [hT] using ht
    rw [← ht'.1]
    congr 1
    ext A
    simp only [Finset.mem_bipartiteAbove]
    exact ⟨fun h => h.2, fun h => ⟨by simpa [hF] using ht'.2.1 h, h⟩⟩
  have h2 : ∀ A ∈ F, (T.bipartiteBelow (fun (t : Finset (Mat n)) A => A ∈ t) A).card = 4 * (2^n - 1) := by
    intro A hA
    have hA' : A ∈ stabProj n := by simpa [hF] using hA
    rw [← count_all hA', ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp [Finset.mem_bipartiteBelow, hT]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h
  rw [hTc, hFc]; linarith

end
end CT
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace CT
open W12TM2 CL
open Classical
noncomputable section

variable {n : ℕ}

def hpm (p : PauliWord (Fin n) × Bool) : Mat n := (if p.2 then (1:ℂ) else -1) • pauliOp p.1

lemma hpm_inj : Function.Injective (hpm (n := n)) := by
  rintro ⟨W, s⟩ ⟨V, s'⟩ h
  simp only [hpm] at h
  have hWV : W = V := by
    by_contra hne
    have h1 := congrArg (fun M => (M * pauliOp V).trace) h
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliOp_mul, if_neg hne, if_true, smul_eq_mul, mul_zero] at h1
    have h2 : (2:ℂ) ^ Fintype.card (Fin n) ≠ 0 := by positivity
    cases s'
    · simp at h1
    · simp at h1; exact pow_ne_zero n (two_ne_zero : (2:ℂ) ≠ 0) h1.symm
  subst hWV
  have : s = s' := by
    have h1 := congrArg (fun M => (M * pauliOp W).trace) h
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliOp_mul, if_true, smul_eq_mul] at h1
    have h2 : (2:ℂ) ^ Fintype.card (Fin n) ≠ 0 := by positivity
    have h3 := mul_right_cancel₀ h2 h1
    cases s <;> cases s' <;> simp at h3 ⊢ <;> norm_num at h3
  rw [this]

lemma HP_set : {g : Mat n | HP g} = hpm '' {p | p.1 ≠ 0} := by
  ext g
  constructor
  · rintro ⟨W, s, h1, hs, rfl⟩
    rcases hs with rfl | rfl
    · exact ⟨(W, true), h1, by simp [hpm]⟩
    · exact ⟨(W, false), h1, by simp [hpm]⟩
  · rintro ⟨⟨W, s⟩, h1, rfl⟩
    exact ⟨W, _, h1, by cases s <;> simp, rfl⟩

lemma HP_finite : {g : Mat n | HP g}.Finite := by rw [HP_set]; exact (Set.toFinite _).image _

lemma HP_card : {g : Mat n | HP g}.ncard = 2 * (4^n - 1) := by
  rw [HP_set, Set.ncard_image_of_injective _ hpm_inj]
  have h2 : {p : PauliWord (Fin n) × Bool | p.1 ≠ 0} = ({0}ᶜ : Set (PauliWord (Fin n))) ×ˢ (Set.univ : Set Bool) := by
    ext p; simp
  rw [h2, Set.ncard_prod, Set.ncard_compl, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [mul_comm]

lemma fix_iff (g : Mat n) {φ : Ket n} (hφ : IsStabilizerState φ) : g * proj φ = proj φ ↔ g *ᵥ φ = φ := by
  constructor
  · intro h
    have h1 := congrArg (fun M => M *ᵥ φ) h
    simp only [← Matrix.mulVec_mulVec] at h1
    have : proj φ *ᵥ φ = φ := by
      unfold proj; rw [Matrix.vecMulVec_mulVec, unit_of_stab hφ]; simp
    rwa [this] at h1
  · intro h; unfold proj; rw [Matrix.mul_vecMulVec, h]

lemma stab_card {P : Mat n} (hP : P ∈ stabProj n) : {g | HP g ∧ g * P = P}.ncard = 2^n - 1 := by
  obtain ⟨φ, hφ, rfl⟩ := hP
  obtain ⟨S, hS, hc, hfix⟩ := stab_data hφ
  have h : {g | HP g ∧ g * proj φ = proj φ} = S \ {1} := by
    ext g
    constructor
    · rintro ⟨h1, h2⟩
      rw [fix_iff g hφ] at h2
      have hφ0 : φ ≠ 0 := vec_ne_zero_of_sumsq hφ.1
      have hneg : g ≠ -1 := by
        rintro rfl
        have a1 := unit_of_stab hφ
        have a2 : star φ ⬝ᵥ ((-1 : Mat n) *ᵥ φ) = 1 := by rw [h2, a1]
        rw [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, a1] at a2
        norm_num at a2
      have h1' : g ≠ 1 := by
        rintro rfl
        obtain ⟨W, s, hW, hs, h3⟩ := h1
        have h4 := congrArg Matrix.trace h3
        rw [Matrix.trace_smul, trace_pauliOp_ne W hW, smul_zero, trace_one_Q] at h4
        exact absurd h4 (by positivity)
      refine ⟨?_, h1'⟩
      rcases max_comm φ S hS hS.finite hc hfix hφ.1 h1.mem h1.sq hneg
        (fun s hs => comm_of_common_fix (hS.1 hs) h1.mem hφ0 (hfix s hs) h2) with h3 | h3
      · exact h3
      · exfalso
        have h4 := hfix _ h3
        rw [Matrix.neg_mulVec, h2] at h4
        have a1 := unit_of_stab hφ
        have a2 : star φ ⬝ᵥ (-φ) = 1 := by rw [h4, a1]
        rw [dotProduct_neg, a1] at a2
        norm_num at a2
    · rintro ⟨h1, h2⟩
      refine ⟨HP_of (hS.1 h1) (hS.herm h1) h2 (fun h => hS.2.2.2.2 (h ▸ h1)), ?_⟩
      rw [fix_iff g hφ]; exact hfix g h1
  rw [h, Set.ncard_diff_singleton_of_mem hS.2.1, hc, Fintype.card_fin]

lemma fix_le {U : Mat n} (hU : IsClifford U) (g : Mat n) :
    {P | P ∈ stabProj n ∧ g * P = P}.ncard ≤ {P | P ∈ stabProj n ∧ fU U g * P = P}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (fU U) ?_ (fU_inj hU).injOn ((PA.stabProj_finite n).subset fun P h => h.1)
  rintro P ⟨h1, h2⟩
  refine ⟨fU_stab hU h1, ?_⟩
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  unfold fU
  calc U * g * star U * (U * P * star U) = U * g * (star U * U) * P * star U := by simp only [Matrix.mul_assoc]
    _ = U * (g * P) * star U := by rw [hUU]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by rw [h2]

lemma fix_Zl : {P | P ∈ stabProj (n+1) ∧ Zl n * P = P}.ncard = (stabProj n).ncard := by
  have h : {P | P ∈ stabProj (n+1) ∧ Zl n * P = P} = (fun R : Mat n => tensorQ R (proj (e0 : Ket 1))) '' stabProj n := by
    ext P
    constructor
    · rintro ⟨⟨χ, hχ, rfl⟩, h2⟩
      rw [fix_iff _ hχ] at h2
      have h3 := fixed_Zl h2
      rw [h3] at hχ
      refine ⟨proj (contr (e0 : Ket 1) χ), ⟨_, factor_stab e0_stab hχ, rfl⟩, ?_⟩
      simp only
      rw [← proj_tensorV, ← h3]
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      have hs := tensorV_stab hφ (e0_stab : IsStabilizerState (e0 : Ket 1))
      simp only
      rw [← proj_tensorV]
      refine ⟨⟨_, hs, rfl⟩, ?_⟩
      rw [fix_iff _ hs]
      unfold Zl
      rw [tensorQ_mulVec, Matrix.one_mulVec]
      congr 1
      have : WZ = zw (fun _ : Fin 1 => true) := by funext i; simp [WZ, zw]
      rw [this, pauliOp_zw_e0]
  rw [h, Set.ncard_image_of_injective]
  intro A B hAB
  ext a b
  have h1 := congrFun (congrFun hAB ((splitEquiv n 1).symm (a, x0))) ((splitEquiv n 1).symm (b, x0))
  simp only [tensorQ_apply] at h1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have h2 : proj (e0 : Ket 1) x0 x0 = 1 := by simp [proj, Matrix.vecMulVec_apply, e0_x0]
  rw [h2, mul_one, mul_one] at h1
  exact h1

lemma fix_all {g : Mat (n+1)} (hg : HP g) : {P | P ∈ stabProj (n+1) ∧ g * P = P}.ncard = (stabProj n).ncard := by
  obtain ⟨U, hU, h1⟩ := trans hg (Zl_HP (n := n))
  have h1' : fU U g = Zl n := h1
  refine le_antisymm ?_ ?_
  · have := fix_le hU g
    rwa [h1', fix_Zl] at this
  · have := fix_le (clifford_star hU) (Zl n)
    rwa [← h1', fU_inv hU, h1', fix_Zl] at this

lemma stab_rec (n : ℕ) : (stabProj (n+1)).ncard * (2^(n+1) - 1) = 2 * (4^(n+1) - 1) * (stabProj n).ncard := by
  set F := (PA.stabProj_finite (n+1)).toFinset with hF
  set H := (HP_finite (n := n+1)).toFinset with hH
  have hHc : H.card = 2 * (4^(n+1) - 1) := by rw [← HP_card, Set.ncard_eq_toFinset_card _ HP_finite]
  have hFc : (stabProj (n+1)).ncard = F.card := Set.ncard_eq_toFinset_card _ _
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := H) (fun P g => g * P = P)
  have h1 : ∀ P ∈ F, (H.bipartiteAbove (fun (P g : Mat (n+1)) => g * P = P) P).card = 2^(n+1) - 1 := by
    intro P hP
    have hP' : P ∈ stabProj (n+1) := by simpa [hF] using hP
    rw [← stab_card hP', ← Set.ncard_coe_finset]
    congr 1
    ext g
    simp [Finset.mem_bipartiteAbove, hH]
  have h2 : ∀ g ∈ H, (F.bipartiteBelow (fun (P g : Mat (n+1)) => g * P = P) g).card = (stabProj n).ncard := by
    intro g hg
    have hg' : HP g := by simpa [hH] using hg
    rw [← fix_all hg', ← Set.ncard_coe_finset]
    congr 1
    ext P
    simp [Finset.mem_bipartiteBelow, hF]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hHc] at h
  rw [hFc]; exact h

lemma stab_zero : (stabProj 0).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨1, ?_⟩
  have key : ∀ φ : Ket 0, IsStabilizerState φ → proj φ = 1 := by
    intro φ hφ
    have h1 := unit_of_stab hφ
    ext x y
    have hx : x = fun _ => false := Subsingleton.elim _ _
    have hy : y = fun _ => false := Subsingleton.elim _ _
    have hs : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
      ext x; exact ⟨fun _ => by rw [Finset.mem_singleton]; exact Subsingleton.elim _ _, fun _ => Finset.mem_univ _⟩
    simp only [dotProduct, hs, Finset.sum_singleton, Pi.star_apply] at h1
    rw [hx, hy, Matrix.one_apply_eq, proj, Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]
    exact h1
  ext P
  constructor
  · rintro ⟨φ, hφ, rfl⟩; exact key φ hφ
  · rintro rfl; exact ⟨e0, e0_stab, (key _ e0_stab).symm⟩

lemma stab_count : ∀ n : ℕ, (stabProj n).ncard = 2^n * ∏ i ∈ Finset.Icc 1 n, (2^i + 1) := by
  intro n
  induction n with
  | zero => rw [stab_zero]; simp
  | succ n ih =>
    have h := stab_rec n
    have hp : 2 ≤ 2^(n+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    have h4 : 4^(n+1) - 1 = (2^(n+1) - 1) * (2^(n+1) + 1) := by
      have : 4^(n+1) = 2^(n+1) * 2^(n+1) := by rw [← mul_pow]; norm_num
      rw [this]
      obtain ⟨m, hm⟩ : ∃ m, 2^(n+1) = m + 1 := ⟨2^(n+1) - 1, by omega⟩
      rw [hm]; simp only [Nat.add_sub_cancel]
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [h4, ih] at h
    have h5 : (2^(n+1) - 1) * (stabProj (n+1)).ncard = (2^(n+1) - 1) * (2 * (2^(n+1) + 1) * (2^n * ∏ i ∈ Finset.Icc 1 n, (2^i + 1))) := by
      rw [mul_comm, h]; ring
    have h6 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2^(n+1) - 1) h5
    rw [h6, Finset.prod_Icc_succ_top (by omega)]
    ring

theorem eqA9 :
    (∀ n : ℕ, 1 ≤ n →
      3 * (nnTriples n).ncard = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1)) ∧
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nnTriples n).ncard ≤ 2 ^ (C * n ^ 2) := by
  have h1 : ∀ n : ℕ, 3 * (nnTriples n).ncard = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1) := by
    intro n; rw [triples_count, stab_count]; ring
  refine ⟨fun n _ => h1 n, 6, fun n hn => ?_⟩
  have h2 : ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1) ≤ 2 ^ ((n+1) * n) := by
    calc _ ≤ ∏ i ∈ Finset.Icc 1 n, 2 ^ (n+1) := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have : 2^i ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hi).2
          have h3 : 1 ≤ 2^n := Nat.one_le_two_pow
          rw [pow_succ]; omega
      _ = _ := by rw [Finset.prod_const, Nat.card_Icc, ← pow_mul]; simp
  calc (nnTriples n).ncard ≤ 3 * (nnTriples n).ncard := by omega
    _ = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1) := h1 n
    _ ≤ 2^2 * 2 ^ n * 2 ^ n * 2 ^ ((n+1) * n) := by
        have h3 : 4 * (2^n - 1) ≤ 2^2 * 2^n := by
          have := Nat.sub_le (2^n) 1
          norm_num
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) h2
    _ = 2 ^ (2 + n + n + (n+1)*n) := by rw [pow_add, pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end
end CT
end

open scoped Kronecker ComplexOrder
open QThermalClassical.Supplement TriangleMagic

theorem solution :
    (∀ n : ℕ, 1 ≤ n →
      3 * (nnTriples n).ncard = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1)) ∧
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nnTriples n).ncard ≤ 2 ^ (C * n ^ 2) :=
  CT.eqA9
