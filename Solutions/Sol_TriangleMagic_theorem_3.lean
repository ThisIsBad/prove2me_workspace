import Mathlib
import Definitions.Def_TriangleMagic_Basic
import Definitions.Def_TriangleMagic_TriangleCriterion
import Definitions.Def_TriangleMagic_Protocol
import Definitions.Def_TriangleMagic_Channel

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
/- Proof of TriangleMagic.theorem_2, reproduced from the accepted public Prove2Me submission
93ebf982-b6f5-47c9-9ec7-94dfe23a0e2e by user wurtle (Apache 2.0), with two references to Theorem 1 replaced by local lemmas. -/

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

section Forward

lemma good_step {a b : Σ m, Mat m} (h : StabStep a b) (ha : Good a.2) : Good b.2 := by
  cases h with
  | ancilla ρ σ hσ => exact good_ancilla ha hσ
  | clifford ρ U hU => exact good_clifford hU ha
  | measure ρ P hP hH s => exact good_measure hP hH s ha
  | discard ρ => exact good_discard ha

lemma good_reach {a b : Σ m, Mat m} (h : StabReach a b) (ha : Good a.2) : Good b.2 := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact good_step hstep ih

lemma psd_trace_real {N : ℕ} {τ : Mat N} (hτ : τ.PosSemidef) : τ.trace = ((τ.trace.re : ℝ) : ℂ) := by
  obtain ⟨_, hi⟩ := Complex.nonneg_iff.mp hτ.trace_nonneg
  apply Complex.ext <;> simp [← hi]

lemma psd_trace_pos {N : ℕ} {τ : Mat N} (hτ : τ.PosSemidef) (h0 : τ ≠ 0) : 0 < τ.trace.re := by
  rcases eq_or_lt_of_le (Complex.nonneg_iff.mp hτ.trace_nonneg).1 with h | h
  · exfalso
    apply h0
    have htr : τ.trace = 0 := by rw [psd_trace_real hτ, ← h]; simp
    exact (hτ.trace_eq_zero_iff).mp htr
  · exact h

theorem forward {n : ℕ} (hn : 1 ≤ n) (ρ : Mat n) (hρ : IsDensity ρ) (hc : Convertible ρ) :
    TriangleDetected ρ := by
  by_contra hnd
  have hgood : Good ρ := by
    refine ⟨hρ.1, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hnd ⟨ψ₁, ψ₂, ψ₃, hT, hlt⟩
  obtain ⟨τ, hreach, hτ0, hτmagic⟩ := hc
  have hgτ : Good τ := good_reach hreach hgood
  have hpos := psd_trace_pos hgτ.1 hτ0
  set r := τ.trace.re with hr
  have hτ' : Good (((r⁻¹ : ℝ) : ℂ) • τ) := good_smul hgτ _ (inv_nonneg.mpr hpos.le)
  have hdens : IsDensity (((r⁻¹ : ℝ) : ℂ) • τ) := by
    refine ⟨hτ'.1, ?_⟩
    rw [Matrix.trace_smul, psd_trace_real hgτ.1, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']
    simp
  have hnd' : ¬ TriangleDetected (((r⁻¹ : ℝ) : ℂ) • τ) := by
    rintro ⟨ψ₁, ψ₂, ψ₃, hT, hgt⟩
    have := hτ'.2 ψ₁ ψ₂ ψ₃ hT
    linarith
  have hstab : (((r⁻¹ : ℝ) : ℂ) • τ) ∈ (STAB : Set (Mat 1)) := by
    by_contra hns
    exact hnd' (part2 _ hdens hns)
  apply hτmagic
  rw [psd_trace_real hgτ.1]
  convert hstab using 2
  push_cast
  rfl

end Forward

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

section TeleMain
variable {n : ℕ}

lemma ovl_proj_smul' {N : ℕ} (X : Mat N) (c : ℂ) (v : Ket N) :
    ovl X (proj (c • v)) = Complex.normSq c * ovl X (proj v) := by
  rw [proj_smul, show c * star c = ((Complex.normSq c : ℝ) : ℂ) by
    rw [Complex.star_def, Complex.mul_conj]]
  exact ovl_smul_right X _ _

/-- the teleportation identity. -/
lemma tele_vec (ψ0 : Ket n) (Xb Zb : Mat n) (Q : Mat n) (hZX : Zb * Xb = -(Xb * Zb)) (hZψ : Zb *ᵥ ψ0 = ψ0)
    (hQZ : Q * Zb = Zb * Q) (hQX : Q * Xb = Xb * Q)
    (hQ : ∀ v, Q *ᵥ v = (star ψ0 ⬝ᵥ v) • ψ0 + (star (Xb *ᵥ ψ0) ⬝ᵥ v) • (Xb *ᵥ ψ0))
    (e : Ket n) (φ : Ket 1) :
    Q *ᵥ contr (e0 : Ket 1) (pauliProjector (tensorQ Xb (pauliOp WX)) true *ᵥ
      (pauliProjector (tensorQ Zb (1 : Mat 1)) true *ᵥ tensorV e φ)) =
      ((1 / 2 : ℂ) * (star ψ0 ⬝ᵥ e)) • (φ x0 • ψ0 + φ x1 • (Xb *ᵥ ψ0)) := by
  have hPZ : ∀ v, pauliProjector Zb true *ᵥ v = (1 / 2 : ℂ) • (v + Zb *ᵥ v) := by
    intro v; unfold pauliProjector; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  have hQPZ : ∀ v, Q *ᵥ (pauliProjector Zb true *ᵥ v) = (star ψ0 ⬝ᵥ v) • ψ0 := by
    intro v
    have hc : Q * pauliProjector Zb true = pauliProjector Zb true * Q := by
      unfold pauliProjector
      simp only [if_true, one_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, hQZ]
    have hZXψ : Zb *ᵥ (Xb *ᵥ ψ0) = -(Xb *ᵥ ψ0) := by
      rw [Matrix.mulVec_mulVec, hZX, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hZψ]
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hQ, hPZ, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hZψ, hZXψ]
    module
  rw [pp_tensor_one, tensorQ_mulVec, Matrix.one_mulVec, pp_tensor_mulVec, contr_smul, contr_add, contr_e0,
    contr_e0, Xq_x0, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hQPZ]
  have hQXv : ∀ v, Q *ᵥ (Xb *ᵥ v) = Xb *ᵥ (Q *ᵥ v) := by
    intro v; rw [Matrix.mulVec_mulVec, hQX, ← Matrix.mulVec_mulVec]
  rw [hQXv, hQPZ, Matrix.mulVec_smul]
  module

end TeleMain

section Backward
variable {n : ℕ}

lemma reach_conjL {N : ℕ} (L : List (Mat N)) (hL : ∀ t ∈ L, t ∈ pauliGroup (Fin N) ∧ t.IsHermitian)
    (X : Mat N) : StabReach ⟨N, X⟩ ⟨N, conjL L X⟩ := by
  induction L with
  | nil => exact Relation.ReflTransGen.refl
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    exact Relation.ReflTransGen.tail (ih fun u hu => hL u (List.mem_cons_of_mem t hu))
      (StabStep.measure (conjL L X) t ht.1 ht.2 true)

lemma ptrace_psd {m k : ℕ} {R : Mat (m + k)} (hR : R.PosSemidef) : (ptraceRight R).PosSemidef := by
  rw [ptrace_eq_sum]
  exact Matrix.posSemidef_sum _ fun z _ => hR.mul_mul_conjTranspose_same _

lemma bvec_dot (ψ : Ket n) (z : Fin n → Bool) : star ψ ⬝ᵥ (bvec z : Ket n) = star (ψ z) := by
  simp [dotProduct, bvec]

end Backward

section Backward2
variable {n : ℕ}

noncomputable def stage4 (Q Xb Zb ρ : Mat n) : Mat (n + 1) :=
  pauliProjector (tensorQ Zb (1 : Mat 1)) true *
    (pauliProjector (tensorQ Xb (pauliOp WX)) true * tensorQ (Q * ρ * Q) (proj (e0 : Ket 1)) *
      pauliProjector (tensorQ Xb (pauliOp WX)) true) * pauliProjector (tensorQ Zb (1 : Mat 1)) true

noncomputable def teleOut (Q Xb Zb ρ : Mat n) : Mat 1 :=
  ptraceRight ((stage4 Q Xb Zb ρ).submatrix (Fsw n) (Fsw n))

lemma herm_tensor {m k : ℕ} {A : Mat m} {B : Mat k} (hA : Aᴴ = A) (hB : Bᴴ = B) : (tensorQ A B)ᴴ = tensorQ A B := by
  rw [tensorQ_conjTranspose, hA, hB]

lemma tele_ovl (ψ0 : Ket n) (hψ0 : ∑ x, ‖ψ0 x‖ ^ 2 = 1) (Xb Zb Q : Mat n) (hXh : Xbᴴ = Xb) (hZh : Zbᴴ = Zb)
    (hQh : Qᴴ = Q) (hZX : Zb * Xb = -(Xb * Zb)) (hZψ : Zb *ᵥ ψ0 = ψ0)
    (hQZ : Q * Zb = Zb * Q) (hQX : Q * Xb = Xb * Q)
    (hQ : ∀ v, Q *ᵥ v = (star ψ0 ⬝ᵥ v) • ψ0 + (star (Xb *ᵥ ψ0) ⬝ᵥ v) • (Xb *ᵥ ψ0)) (ρ : Mat n) (φ : Ket 1) :
    ovl (teleOut Q Xb Zb ρ) (proj φ) = (1 / 4) * ovl ρ (proj (φ x0 • ψ0 + φ x1 • (Xb *ᵥ ψ0))) := by
  have hP1h := pauliProjector_herm (P := tensorQ Xb (pauliOp WX))
    (herm_tensor hXh (pauliOp_conjTranspose WX)) true
  have hP2h := pauliProjector_herm (P := tensorQ Zb (1 : Mat 1)) (herm_tensor hZh Matrix.conjTranspose_one) true
  unfold teleOut
  rw [ovl_ptrace_proj]
  have hterm : ∀ z, ovl ((stage4 Q Xb Zb ρ).submatrix (Fsw n) (Fsw n)) (proj (tensorV φ (bvec z))) =
      Complex.normSq ((1 / 2 : ℂ) * star (ψ0 z)) * ovl ρ (proj (φ x0 • ψ0 + φ x1 • (Xb *ᵥ ψ0))) := by
    intro z
    rw [ovl_submatrix, tensorV_Fsw, stage4, ovl_conj_proj _ hP2h, ovl_conj_proj _ hP1h, ovl_tensorQ_proj_contr,
      ovl_conj_proj _ hQh, tele_vec ψ0 Xb Zb Q hZX hZψ hQZ hQX hQ, ovl_proj_smul', bvec_dot]
  rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.sum_mul]
  congr 1
  simp only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rw [← Finset.mul_sum]
  have : ∑ z, Complex.normSq (ψ0 z) = 1 := by
    rw [← hψ0]; refine Finset.sum_congr rfl fun z _ => ?_; rw [Complex.normSq_eq_norm_sq]
  rw [this]
  norm_num [Complex.normSq_div]

lemma tele_reach (ρ : Mat n) {G : Set (Mat n)} (hG : SG G) (hfG : G.Finite) {Xb Zb : Mat n}
    (hXP : Xb ∈ pauliGroup (Fin n)) (hXh : Xbᴴ = Xb) (hZP : Zb ∈ pauliGroup (Fin n)) (hZh : Zbᴴ = Zb) :
    StabReach ⟨n, ρ⟩ ⟨1, teleOut (avgP G hfG) Xb Zb ρ⟩ := by
  set L := hfG.toFinset.toList
  have hmem : ∀ t ∈ L, t ∈ G := fun t ht => (Set.Finite.mem_toFinset hfG).mp (Finset.mem_toList.mp ht)
  have hL : ∀ t ∈ L, t ∈ pauliGroup (Fin n) ∧ t.IsHermitian := fun t ht => ⟨hG.1 (hmem t ht), hG.herm (hmem t ht)⟩
  have hLc : ∀ t ∈ L, ∀ u ∈ L, t * u = u * t := fun t ht u hu => (hG.2.2.2.1 _ (hmem t ht) _ (hmem u hu)).eq
  have h1 : conjL L ρ = avgP G hfG * ρ * avgP G hfG := by rw [conjL_eq L hLc, prodL_eq_avgP hG hfG]
  have r1 := reach_conjL L hL ρ
  rw [h1] at r1
  have hP1 : tensorQ Xb (pauliOp WX) ∈ pauliGroup (Fin (n + 1)) := tensorQ_pauliGroup hXP (pauliOp_mem WX)
  have hP1h : (tensorQ Xb (pauliOp WX)).IsHermitian := herm_tensor hXh (pauliOp_conjTranspose WX)
  have hP2 : tensorQ Zb (1 : Mat 1) ∈ pauliGroup (Fin (n + 1)) := tensorQ_pauliGroup hZP one_mem_pauli
  have hP2h : (tensorQ Zb (1 : Mat 1)).IsHermitian := herm_tensor hZh Matrix.conjTranspose_one
  have he0 : proj (e0 : Ket 1) ∈ (STAB : Set (Mat 1)) := subset_convexHull ℝ _ ⟨e0, e0_stab, rfl⟩
  have r2 := Relation.ReflTransGen.tail r1 (StabStep.ancilla (avgP G hfG * ρ * avgP G hfG) (proj e0) he0)
  have r3 := Relation.ReflTransGen.tail r2 (StabStep.measure _ _ hP1 hP1h true)
  have r4 := Relation.ReflTransGen.tail r3 (StabStep.measure _ _ hP2 hP2h true)
  have r5 := Relation.ReflTransGen.tail r4 (StabStep.clifford _ (Uperm n) Uperm_clifford)
  rw [sigma_cast (Nat.add_comm n 1)] at r5
  have hc : cst n = Equiv.arrowCongr (finCongr (Nat.add_comm n 1)) (Equiv.refl Bool) := rfl
  rw [← hc, cast_conj] at r5
  exact Relation.ReflTransGen.tail r5 (StabStep.discard _)

end Backward2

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

section Backward4
variable {n : ℕ}

theorem backward (ρ : Mat n) (hρ : IsDensity ρ) (hdet : TriangleDetected ρ) : Convertible ρ := by
  obtain ⟨ψ1, ψ2, ψ3, hT, hgt⟩ := hdet
  have hψ : NNtrip ![ψ1, ψ2, ψ3] := (NNtrip_iff _ _ _).mp hT
  obtain ⟨G, hG, hfG, Xb, Zb, hfix, ⟨hXP, hXh, hXX⟩, hXG, ⟨hZP, hZh, hZZ⟩, hZG, hZX, hZψ, hXψ2, hXorth, hQdec⟩ :=
    logical _ hψ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hZψ hXψ2 hXorth hQdec
  set Q := avgP G hfG with hQdef
  have hQh : Qᴴ = Q := avgP_herm hG hfG
  have hQZ : Q * Zb = Zb * Q := avgP_comm' hfG Zb hZG
  have hQX : Q * Xb = Xb * Q := avgP_comm' hfG Xb hXG
  have hn1 : ∑ x, ‖ψ1 x‖ ^ 2 = 1 := (hψ.1 0).1
  have hform := tele_ovl ψ1 hn1 Xb Zb Q hXh hZh hQh hZX hZψ hQZ hQX hQdec ρ
  set τ := teleOut Q Xb Zb ρ with hτdef
  set u' := Xb *ᵥ ψ1 with hu'
  have hu1 : star ψ1 ⬝ᵥ ψ1 = 1 := dot_self_one _ hn1
  have hu'1 : star u' ⬝ᵥ u' = 1 := by rw [hu', herm_unit_dot hXh hXX, hu1]
  have hQψ : ∀ a, Q *ᵥ ![ψ1, ψ2, ψ3] a = ![ψ1, ψ2, ψ3] a := fun a => avgP_fix hG hfG _ (hfix a)
  -- ψ2
  set a2 := star ψ1 ⬝ᵥ ψ2 with ha2
  have hψ2 : ψ2 = a2 • ψ1 + a2 • u' := by
    have h : Q *ᵥ ψ2 = ψ2 := hQψ 1
    rw [hQdec] at h
    have e : star u' ⬝ᵥ ψ2 = a2 := by rw [hu', ← dot_herm Xb hXh, hXψ2]
    rw [e] at h; exact h.symm
  have ha2n : Complex.normSq a2 = 1 / 2 := by
    have : ovl (proj ψ1) (proj ψ2) = 1 / 2 := hψ.2 0 1 (by decide)
    rw [ovl_proj] at this; exact this
  -- ψ3
  set c3 := star ψ1 ⬝ᵥ ψ3 with hc3
  set d3 := star u' ⬝ᵥ ψ3 with hd3
  have hψ3 : ψ3 = c3 • ψ1 + d3 • u' := by
    have h : Q *ᵥ ψ3 = ψ3 := hQψ 2
    rw [hQdec] at h; exact h.symm
  have hc3n : Complex.normSq c3 = 1 / 2 := by
    have : ovl (proj ψ1) (proj ψ3) = 1 / 2 := hψ.2 0 2 (by decide)
    rw [ovl_proj] at this; exact this
  have hn3 : star c3 * c3 + star d3 * d3 = 1 := by
    have : star ψ3 ⬝ᵥ ψ3 = 1 := dot_self_one _ (hψ.1 2).1
    rw [hψ3, dot_comb ψ1 u' hu1 hu'1 hXorth] at this; exact this
  have hd3n : Complex.normSq d3 = 1 / 2 := by
    have e1 : (Complex.normSq c3 : ℂ) + Complex.normSq d3 = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; exact hn3
    have e2 : Complex.normSq c3 + Complex.normSq d3 = 1 := by exact_mod_cast e1
    linarith
  have hcd : Complex.normSq (c3 + d3) = 1 := by
    have : ovl (proj ψ2) (proj ψ3) = 1 / 2 := hψ.2 1 2 (by decide)
    rw [ovl_proj, hψ2, hψ3, dot_comb ψ1 u' hu1 hu'1 hXorth, ← mul_add, Complex.normSq_mul, Complex.star_def,
      Complex.normSq_conj, ha2n] at this
    linarith
  have hc0 : c3 ≠ 0 := by intro h; rw [h] at hc3n; simp at hc3n
  set r := d3 / c3 with hr
  have hrn : Complex.normSq r = 1 := by rw [hr, Complex.normSq_div, hc3n, hd3n]; norm_num
  have hrre : r.re = 0 := by
    have h1 : Complex.normSq (c3 + d3) = Complex.normSq c3 + Complex.normSq d3 + 2 * (star c3 * d3).re := by
      rw [Complex.normSq_add]; simp [Complex.mul_re]
    rw [hcd, hc3n, hd3n] at h1
    have h2 : (star c3 * d3).re = 0 := by linarith
    have h3 : d3 = r * c3 := by rw [hr, div_mul_cancel₀ _ hc0]
    rw [h3, show star c3 * (r * c3) = r * (star c3 * c3) by ring, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, hc3n] at h2
    simp [Complex.mul_re] at h2
    exact h2
  obtain ⟨k3, hk3, hrk⟩ : ∃ k3 : ℕ, (k3 = 1 ∨ k3 = 3) ∧ r = Complex.I ^ k3 := by
    rcases unit_of_im r hrn hrre with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
  have hd3r : d3 = Complex.I ^ k3 * c3 := by rw [← hrk, hr, div_mul_cancel₀ _ hc0]
  -- the three single-qubit values
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_; rw [Complex.ofReal_ne_zero]; positivity
  have hV1 : ∀ k : ℕ, nbr (e0 : Ket 1) WX k x0 • ψ1 + nbr (e0 : Ket 1) WX k x1 • u' =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ψ1 + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k) • u' := by
    intro k; rw [nbr_x0, nbr_x1]
  have hunit : ∀ k : ℕ, star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ψ1 + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k) • u') ⬝ᵥ
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ψ1 + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k) • u') = 1 := by
    intro k
    rw [dot_comb ψ1 u' hu1 hu'1 hXorth, star_mul']
    have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_inv, Complex.normSq_ofReal,
        Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
    have hI := I_pow_star_mul k
    linear_combination (1 + star (Complex.I ^ k) * Complex.I ^ k) * hs + (1 / 2) * hI
  have hproj2 : proj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ψ1 + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ 0) • u') = proj ψ2 := by
    refine proj_eq_of_full _ _ (hunit 0) (dot_self_one _ (hψ.1 1).1) ?_
    rw [hψ2, dot_comb ψ1 u' hu1 hu'1 hXorth, pow_zero, mul_one, ← add_mul, ← two_mul, Complex.normSq_mul,
      Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, ha2n, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hproj3 : proj (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ψ1 + (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k3) • u') = proj ψ3 := by
    refine proj_eq_of_full _ _ (hunit k3) (dot_self_one _ (hψ.1 2).1) ?_
    rw [hψ3, hd3r, dot_comb ψ1 u' hu1 hu'1 hXorth, star_mul', show star c3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
      star (Complex.I ^ k3) * star c3 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I ^ k3) =
      star c3 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + star (Complex.I ^ k3) * Complex.I ^ k3) by ring, I_pow_star_mul,
      Complex.normSq_mul, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hc3n, Complex.normSq_inv,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hval1 : ovl τ (proj (e0 : Ket 1)) = (1 / 4) * ovl ρ (proj ψ1) := by
    rw [hform]
    have h0 : (e0 : Ket 1) x0 = 1 := rfl
    have h1 : (e0 : Ket 1) x1 = 0 := by
      show (if x1 = (fun _ => false) then (1 : ℂ) else 0) = 0
      rw [if_neg]; intro h; have := congrFun h 0; simp [x1] at this
    rw [h0, h1, one_smul, zero_smul, add_zero]
  have hval2 : ovl τ (proj (nbr (e0 : Ket 1) WX 0)) = (1 / 4) * ovl ρ (proj ψ2) := by
    rw [hform, hV1, hproj2]
  have hval3 : ovl τ (proj (nbr (e0 : Ket 1) WX k3)) = (1 / 4) * ovl ρ (proj ψ3) := by
    rw [hform, hV1, hproj3]
  -- τ is positive semidefinite
  have hP1h := pauliProjector_herm (P := tensorQ Xb (pauliOp WX)) (herm_tensor hXh (pauliOp_conjTranspose WX)) true
  have hP2h := pauliProjector_herm (P := tensorQ Zb (1 : Mat 1)) (herm_tensor hZh Matrix.conjTranspose_one) true
  have hτpsd : τ.PosSemidef := by
    rw [hτdef, teleOut]
    refine ptrace_psd ((psd_conj_herm (psd_conj_herm (tensorQ_psd (psd_conj_herm hρ.1 Q hQh)
      (Matrix.posSemidef_vecMulVec_self_star _)) _ hP1h) _ hP2h).submatrix _)
  have hnn : ∀ v : Ket 1, 0 ≤ ovl τ (proj v) := fun v => ovl_proj_nonneg τ hτpsd v
  have hρ2 : 0 ≤ ovl ρ (proj ψ2) := ovl_proj_nonneg ρ hρ.1 ψ2
  have hρ3 : 0 ≤ ovl ρ (proj ψ3) := ovl_proj_nonneg ρ hρ.1 ψ3
  have hgt' : ovl τ (proj (e0 : Ket 1)) > ovl τ (proj (nbr (e0 : Ket 1) WX 0)) + ovl τ (proj (nbr (e0 : Ket 1) WX k3)) := by
    rw [hval1, hval2, hval3]; linarith
  have hτ0 : τ ≠ 0 := by
    intro h0
    have : ovl τ (proj (e0 : Ket 1)) = 0 := by rw [h0]; simp [ovl]
    linarith [hnn (nbr (e0 : Ket 1) WX 0), hnn (nbr (e0 : Ket 1) WX k3)]
  have hpos := psd_trace_pos hτpsd hτ0
  set rr := τ.trace.re with hrr
  have hdens : IsDensity (((rr⁻¹ : ℝ) : ℂ) • τ) := by
    refine ⟨hτpsd.smul (by exact_mod_cast (inv_nonneg.mpr hpos.le)), ?_⟩
    rw [Matrix.trace_smul, psd_trace_real hτpsd, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']
    simp
  have hdet' : TriangleDetected (((rr⁻¹ : ℝ) : ℂ) • τ) := by
    refine ⟨_, _, _, single_nn k3 hk3, ?_⟩
    have e : ∀ A : Mat 1, ovl (((rr⁻¹ : ℝ) : ℂ) • τ) A = rr⁻¹ * ovl τ A := by
      intro A; unfold ovl; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [e, e, e, ← mul_add]
    exact mul_lt_mul_of_pos_left hgt' (inv_pos.mpr hpos)
  have hns := part1 _ hdet'
  refine ⟨τ, tele_reach ρ hG hfG hXP hXh hZP hZh, hτ0, ?_⟩
  rw [psd_trace_real hτpsd]
  convert hns using 2
  push_cast
  rfl

end Backward4

end W12TM2


open TriangleMagic

/-- **Theorem 2** (arXiv:2512.16777v2, Theorem 2, p. 3). -/
theorem TriangleMagic.theorem_2 {n : ℕ} (hn : 1 ≤ n) (ρ : Mat n) (hρ : IsDensity ρ) :
    Convertible ρ ↔ TriangleDetected ρ :=
  ⟨W12TM2.forward hn ρ hρ, W12TM2.backward ρ hρ⟩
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
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace CH
open W12TM2

/-! permutations -/
def pm {a b : ℕ} (e : Fin a ≃ Fin b) (ρ : Mat a) : Mat b := ρ.submatrix (fun x => x ∘ e) (fun x => x ∘ e)

def UP {N : ℕ} (e : Fin N ≃ Fin N) : Mat N := fun x y => if y = x ∘ e then 1 else 0

lemma comp_inj {N : ℕ} (e : Fin N ≃ Fin N) : Function.Injective (fun x : Fin N → Bool => x ∘ e) := by
  intro x y h
  funext i
  have := congrFun h (e.symm i)
  simpa using this

lemma UP_conj {N : ℕ} (e : Fin N ≃ Fin N) (W : Mat N) : UP e * W * star (UP e) = pm e W := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, UP, pm, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (y ∘ e)]
  · rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma UP_cliff {N : ℕ} (e : Fin N ≃ Fin N) : IsClifford (UP e) := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    have := UP_conj e 1
    rw [Matrix.mul_one] at this
    rw [this]
    ext x y
    simp only [pm, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases h : x = y
    · simp [h]
    · rw [if_neg h, if_neg (fun h' => h (comp_inj e h'))]
  · rintro P ⟨j, W, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, UP_conj]
    refine ⟨j, W ∘ e.symm, ?_⟩
    congr 1
    ext x y
    simp only [pm, Matrix.submatrix_apply, pauliOp, tensorOp, Matrix.of_apply, Function.comp]
    rw [← Equiv.prod_comp e (fun q => pauli1 (W (e.symm q)) (x q) (y q))]
    simp only [Equiv.symm_apply_apply]

lemma perm_reach {a b : ℕ} (e : Fin a ≃ Fin b) (ρ : Mat a) : StabReach ⟨a, ρ⟩ ⟨b, pm e ρ⟩ := by
  have h : a = b := by simpa using Fintype.card_congr e
  subst h
  rw [← UP_conj]
  exact Relation.ReflTransGen.single (StabStep.clifford ρ _ (UP_cliff e))

/-! maximally entangled state -/
section Bell
variable {n : ℕ}

noncomputable def sn (n : ℕ) : ℂ := (((Real.sqrt (2^n))⁻¹ : ℝ) : ℂ)
lemma sn_sq : sn n * sn n = ((2:ℂ)^n)⁻¹ := by
  unfold sn
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
lemma sn_star : star (sn n) = sn n := by unfold sn; rw [Complex.star_def, Complex.conj_ofReal]

noncomputable def Phi (n : ℕ) : Ket (n+n) := fun x => if (splitEquiv n n x).1 = (splitEquiv n n x).2 then sn n else 0

lemma Phi_symm (a b : Fin n → Bool) : Phi n ((splitEquiv n n).symm (a, b)) = if a = b then sn n else 0 := by
  simp [Phi]

lemma sum_Phi (f : (Fin (n+n) → Bool) → ℂ) : ∑ p, Phi n p * f p = sn n * ∑ a, f ((splitEquiv n n).symm (a, a)) := by
  rw [sum_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Phi_symm, if_pos rfl]
  · intro b _ hb; rw [Phi_symm, if_neg (Ne.symm hb), zero_mul]
  · simp

lemma Phi_star (x) : star (Phi n x) = Phi n x := by
  unfold Phi; split_ifs
  · exact sn_star
  · simp

lemma Phi_unit : star (Phi n) ⬝ᵥ Phi n = 1 := by
  simp only [dotProduct, Pi.star_apply, Phi_star]
  rw [sum_Phi]
  simp only [Phi_symm, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_left_comm, sn_sq]; push_cast
  exact mul_inv_cancel₀ (by positivity)

lemma tens_Phi (A B : Mat n) (h : A * Bᵀ = 1) : tensorQ A B *ᵥ Phi n = Phi n := by
  funext x
  have : (tensorQ A B *ᵥ Phi n) x = ∑ p, Phi n p * tensorQ A B x p := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [this, sum_Phi]
  simp only [tensorQ_apply, Equiv.apply_symm_apply]
  have h2 : ∑ a, A (splitEquiv n n x).1 a * B (splitEquiv n n x).2 a = (A * Bᵀ) (splitEquiv n n x).1 (splitEquiv n n x).2 := by
    simp [Matrix.mul_apply]
  rw [h2, h, Matrix.one_apply, Phi]
  split_ifs <;> simp

lemma pauli1_T (a : Fin 4) : (pauli1 a)ᵀ = (Complex.I ^ (if a = 2 then 2 else 0 : ℕ)) • pauli1 a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ])

lemma pauliOp_T {Q : Type} [Fintype Q] [DecidableEq Q] (W : PauliWord Q) : ∃ k : ℕ, (pauliOp W)ᵀ = (Complex.I ^ k) • pauliOp W := by
  refine ⟨∑ q, (if W q = 2 then 2 else 0 : ℕ), ?_⟩
  unfold pauliOp
  rw [← Finset.prod_pow_eq_pow_sum, ← W12TM2.tensorOp_smul]
  have : (tensorOp fun q => pauli1 (W q))ᵀ = tensorOp fun q => (pauli1 (W q))ᵀ := by
    ext x y; simp [tensorOp]
  rw [this]
  congr 1; funext q; exact pauli1_T _

def bel (W : PauliWord (Fin n)) : Mat (n+n) := tensorQ (pauliOp W) (pauliOp W)ᵀ

lemma bel_Phi (W : PauliWord (Fin n)) : bel W *ᵥ Phi n = Phi n :=
  tens_Phi _ _ (by rw [Matrix.transpose_transpose, pauliOp_mul_self])

lemma bel_mul (W V : PauliWord (Fin n)) : ∃ U, bel W * bel V = bel U := by
  obtain ⟨j, U, h⟩ := pauliGroup_mul (pauliOp_mem W) (pauliOp_mem V)
  refine ⟨U, ?_⟩
  have h2 : pauliOp V * pauliOp W = star (Complex.I ^ (j:ℕ)) • pauliOp U := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, pauliOp_conjTranspose, pauliOp_conjTranspose, Matrix.conjTranspose_smul, pauliOp_conjTranspose] at this
  unfold bel
  rw [tensorQ_mul, ← Matrix.transpose_mul, h, h2, Matrix.transpose_smul, tensorQ_smul_left, tensorQ_smul_right, smul_smul, mul_comm, I_pow_star_mul, one_smul]

lemma bel_comm (W V : PauliWord (Fin n)) : bel W * bel V = bel V * bel W := by
  unfold bel
  rw [tensorQ_mul, tensorQ_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  rcases pauliGroup_comm (pauliOp_mem W) (pauliOp_mem V) with h | h
  · rw [h]
  · rw [h, Matrix.transpose_neg]
    ext x y; simp [tensorQ_apply]

lemma bel_inj : Function.Injective (bel (n := n)) := by
  intro W V h
  have h1 : bel W * bel V = 1 := by
    rw [h]; unfold bel
    rw [tensorQ_mul, ← Matrix.transpose_mul, pauliOp_mul_self, Matrix.transpose_one, tensorQ_one]
  unfold bel at h1
  rw [tensorQ_mul] at h1
  obtain ⟨c, hc1, hc2⟩ := kron_eq_one _ _ h1
  by_contra hne
  have ht := trace_pauliOp_mul W V
  rw [if_neg hne, hc1, Matrix.trace_smul, trace_one_Q, smul_eq_mul] at ht
  have hc : c = 0 := (mul_eq_zero.mp ht).resolve_right (by positivity)
  rw [hc, zero_smul] at hc1
  have h2 : pauliOp W * (pauliOp V * pauliOp V) = 0 := by rw [← Matrix.mul_assoc, hc1, Matrix.zero_mul]
  rw [pauliOp_mul_self, Matrix.mul_one] at h2
  exact pauliOp_ne_zero W h2

lemma bel_mem (W : PauliWord (Fin n)) : bel W ∈ pauliGroup (Fin (n+n)) := by
  unfold bel
  obtain ⟨k, hk⟩ := pauliOp_T W
  rw [hk]
  exact tensorQ_pauliGroup (pauliOp_mem _) (pauliGroup_smul_I (pauliOp_mem _) k)

lemma Phi_stab : IsStabilizerState (Phi n) := by
  refine ⟨?_, Set.range bel, ?_, ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := sumsq_dot (Phi n)
    rw [Phi_unit] at this
    exact_mod_cast this
  · rintro _ ⟨W, rfl⟩; exact bel_mem W
  · unfold bel; rw [pauliOp_zero, Matrix.transpose_one, tensorQ_one]
  · rintro _ ⟨W, rfl⟩ _ ⟨V, rfl⟩
    obtain ⟨U, h⟩ := bel_mul W V
    exact ⟨U, h.symm⟩
  · rintro _ ⟨W, rfl⟩ _ ⟨V, rfl⟩; exact bel_comm W V
  · rintro ⟨W, hW⟩
    have h := bel_Phi W
    rw [hW, Matrix.neg_mulVec, Matrix.one_mulVec] at h
    have h2 := Phi_unit (n := n)
    have h3 : star (Phi n) ⬝ᵥ (-Phi n) = 1 := by rw [h, h2]
    rw [dotProduct_neg, h2] at h3
    norm_num at h3
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ bel_inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← two_mul, pow_mul]
    norm_num
  · rintro _ ⟨W, rfl⟩; exact bel_Phi W

end Bell

lemma ptrace_apply {m k : ℕ} (A : Mat (m+k)) (x y : Fin m → Bool) :
    ptraceRight A x y = ∑ z, A ((splitEquiv m k).symm (x, z)) ((splitEquiv m k).symm (y, z)) := by
  simp [ptraceRight, WildeQIT.partialTraceRight, Matrix.reindex_apply]

lemma left_proj {m k : ℕ} (w : Ket k) (A : Mat (m+k)) (x : Fin m → Bool) (z : Fin k → Bool) (c : Fin (m+k) → Bool) :
    (tensorQ (1 : Mat m) (proj w) * A) ((splitEquiv m k).symm (x, z)) c =
      w z * ∑ p, star (w p) * A ((splitEquiv m k).symm (x, p)) c := by
  rw [Matrix.mul_apply, sum_split, Finset.sum_eq_single x]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq]
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_ne (Ne.symm hb), zero_mul, zero_mul]
  · simp

lemma right_proj {m k : ℕ} (w : Ket k) (A : Mat (m+k)) (y : Fin m → Bool) (z : Fin k → Bool) (r : Fin (m+k) → Bool) :
    (A * tensorQ (1 : Mat m) (proj w)) r ((splitEquiv m k).symm (y, z)) =
      star (w z) * ∑ q, w q * A r ((splitEquiv m k).symm (y, q)) := by
  rw [Matrix.mul_apply, sum_split, Finset.sum_eq_single y]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq]
    simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_ne hb, zero_mul, mul_zero]
  · simp

lemma sandwich {m k : ℕ} (w : Ket k) (hw : star w ⬝ᵥ w = 1) (R : Mat (m+k)) (x y : Fin m → Bool) :
    ptraceRight (tensorQ (1 : Mat m) (proj w) * R * tensorQ (1 : Mat m) (proj w)) x y =
      ∑ q, w q * ∑ p, star (w p) * R ((splitEquiv m k).symm (x, p)) ((splitEquiv m k).symm (y, q)) := by
  rw [ptrace_apply]
  simp only [right_proj, left_proj]
  have : ∀ z, star (w z) * ∑ q, w q * (w z * ∑ p, star (w p) * R ((splitEquiv m k).symm (x, p)) ((splitEquiv m k).symm (y, q))) =
      (star (w z) * w z) * ∑ q, w q * ∑ p, star (w p) * R ((splitEquiv m k).symm (x, p)) ((splitEquiv m k).symm (y, q)) := by
    intro z
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [this]
  rw [← Finset.sum_mul]
  have h1 : ∑ z, star (w z) * w z = 1 := hw
  rw [h1, one_mul]

/-! channel -/
section Chan
variable {n m : ℕ}

lemma chan_lin {C : Mat n → Mat m} (hC : IsChannel C) (X : Mat n) (b b' : Fin m → Bool) :
    C X b b' = ∑ a, ∑ a', X a a' * C (Matrix.single a a' 1) b b' := by
  obtain ⟨r, K, hK, _⟩ := hC
  have e : ∀ Y : Mat n, C Y b b' = ∑ i, ∑ a, ∑ a', K i b a * Y a a' * star (K i b' a') := by
    intro Y
    rw [hK, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  have e2 : ∀ a a', C (Matrix.single a a' 1) b b' = ∑ i, K i b a * star (K i b' a') := by
    intro a a'
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a']
      · simp
      · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
      · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [Matrix.single_apply, Ne.symm hc]
    · simp
  rw [e]
  simp only [e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma choi_apply (C : Mat n → Mat m) (a a' : Fin n → Bool) (b b' : Fin m → Bool) :
    choiState C ((splitEquiv n m).symm (a, b)) ((splitEquiv n m).symm (a', b')) = ((2:ℂ)^n)⁻¹ * C (Matrix.single a a' 1) b b' := by
  simp [choiState]

lemma choi_density {C : Mat n → Mat m} (hC : IsChannel C) : IsDensity (choiState C) := by
  obtain ⟨r, K, hK, hT⟩ := id hC
  set v : Fin r → Ket (n+m) := fun i x => sn n * K i (splitEquiv n m x).2 (splitEquiv n m x).1 with hv
  have hsum : choiState C = ∑ i, Matrix.vecMulVec (v i) (star (v i)) := by
    ext x y
    simp only [choiState, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, hv, star_mul', sn_star]
    rw [hK, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (K i * Matrix.single (splitEquiv n m x).1 (splitEquiv n m y).1 (1:ℂ) * (K i)ᴴ) (splitEquiv n m x).2 (splitEquiv n m y).2 =
        K i (splitEquiv n m x).2 (splitEquiv n m x).1 * star (K i (splitEquiv n m y).2 (splitEquiv n m y).1) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (splitEquiv n m y).1]
      · rw [Matrix.mul_single_apply_same]; simp
      · intro c _ hc
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
      · simp
    rw [this, ← sn_sq]; ring
  constructor
  · rw [hsum]
    exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _
  · have h1 : (choiState C).trace = ((2:ℂ)^n)⁻¹ * ∑ i, ((K i)ᴴ * K i).trace := by
      rw [hsum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, hv, star_mul', sn_star, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [sum_split, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Equiv.apply_symm_apply]
      rw [← sn_sq]; ring
    rw [h1, ← Matrix.trace_sum, hT, Matrix.trace_one]
    simp

lemma good_not_magic {τ : Mat 1} (hgτ : Good τ) : ¬ IsMagicOutput τ := by
  rintro ⟨hτ0, hτmagic⟩
  have hpos := psd_trace_pos hgτ.1 hτ0
  set r := τ.trace.re with hr
  have hτ' : Good (((r⁻¹ : ℝ) : ℂ) • τ) := good_smul hgτ _ (inv_nonneg.mpr hpos.le)
  have hdens : IsDensity (((r⁻¹ : ℝ) : ℂ) • τ) := by
    refine ⟨hτ'.1, ?_⟩
    rw [Matrix.trace_smul, psd_trace_real hgτ.1, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']
    simp
  apply hτmagic
  have hstab : (((r⁻¹ : ℝ) : ℂ) • τ) ∈ (STAB : Set (Mat 1)) := by
    by_contra hns
    obtain ⟨ψ₁, ψ₂, ψ₃, hT, hgt⟩ := part2 _ hdens hns
    have := hτ'.2 ψ₁ ψ₂ ψ₃ hT
    linarith
  rw [psd_trace_real hgτ.1]
  convert hstab using 2
  push_cast
  rfl

/-- rearrangement of the registers -/
def mid (α β γ : Type) : (α ⊕ β) ⊕ (α ⊕ γ) ≃ (β ⊕ γ) ⊕ (α ⊕ α) where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inr (Sum.inl a)) (fun b => Sum.inl (Sum.inl b)))
    (Sum.elim (fun a => Sum.inr (Sum.inr a)) (fun c => Sum.inl (Sum.inr c)))
  invFun := Sum.elim (Sum.elim (fun b => Sum.inl (Sum.inr b)) (fun c => Sum.inr (Sum.inr c)))
    (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun a => Sum.inr (Sum.inl a)))
  left_inv := by rintro ((a|b)|(a|c)) <;> rfl
  right_inv := by rintro ((a|b)|(a|c)) <;> rfl

def rg (n m k : ℕ) : Fin ((n+m)+(n+k)) ≃ Fin ((m+k)+(n+n)) :=
  ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans (mid (Fin n) (Fin m) (Fin k))).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)

lemma split_symm_addNat {n : ℕ} (p : (Fin n → Bool) × (Fin n → Bool)) (j : Fin n) :
    (splitEquiv n n).symm p (j.addNat n) = p.2 j := by
  have : j.addNat n = Fin.natAdd n j := by apply Fin.ext; simp [add_comm]
  rw [this, split_symm_natAdd]

lemma rg_comp {n m k : ℕ} (b : Fin m → Bool) (c : Fin k → Bool) (a a' : Fin n → Bool) :
    ((splitEquiv (m+k) (n+n)).symm ((splitEquiv m k).symm (b, c), (splitEquiv n n).symm (a, a'))) ∘ (rg n m k) =
      (splitEquiv (n+m) (n+k)).symm ((splitEquiv n m).symm (a, b), (splitEquiv n k).symm (a', c)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [rg, mid, split_symm_castAdd, split_symm_natAdd, split_symm_addNat]

lemma tele_out {n m k : ℕ} {C : Mat n → Mat m} (hC : IsChannel C) (σ : Mat (n+k)) :
    ptraceRight (tensorQ (1 : Mat (m+k)) (proj (Phi n)) * pm (rg n m k) (tensorQ (choiState C) σ) * tensorQ (1 : Mat (m+k)) (proj (Phi n))) =
      (((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹) • applyFirst C σ := by
  ext x y
  obtain ⟨⟨b, c⟩, rfl⟩ := (splitEquiv m k).symm.surjective x
  obtain ⟨⟨b', c'⟩, rfl⟩ := (splitEquiv m k).symm.surjective y
  rw [sandwich _ Phi_unit]
  simp only [Phi_star]
  rw [sum_Phi]
  simp only [sum_Phi, pm, Matrix.submatrix_apply, rg_comp, tensorQ_apply, Equiv.apply_symm_apply, choi_apply]
  rw [Matrix.smul_apply, applyFirst, Matrix.of_apply, chan_lin hC, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply, Matrix.of_apply, Finset.mul_sum, Finset.smul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [← sn_sq]; ring

lemma proj_reach {N k : ℕ} {φ : Ket k} (hφ : IsStabilizerState φ) (R : Mat (N+k)) :
    StabReach ⟨N+k, R⟩ ⟨N+k, tensorQ (1 : Mat N) (proj φ) * R * tensorQ (1 : Mat N) (proj φ)⟩ := by
  obtain ⟨T, hT, hcT, hfT⟩ := stab_data hφ
  have hp : proj φ = avgP T hT.finite := proj_eq_avgP φ T hT hT.finite hcT hfT hφ.1
  set L := (hT.finite.toFinset.toList).map (tensorQ (1 : Mat N)) with hL
  have hLm : ∀ t ∈ L, ∃ g ∈ T, t = tensorQ (1 : Mat N) g := by
    intro t ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
    exact ⟨g, (Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hg), rfl⟩
  have h1 : tensorQ (1 : Mat N) (proj φ) = prodL L := by
    rw [hp, ← prodL_eq_avgP hT, tensorQ_one_prodL]
  rw [h1, ← conjL_eq]
  · refine reach_conjL L (fun t ht => ?_) _
    obtain ⟨g, hg, rfl⟩ := hLm t ht
    refine ⟨tensorQ_pauliGroup one_mem_pauli (hT.1 hg), ?_⟩
    unfold Matrix.IsHermitian
    rw [tensorQ_conjTranspose, Matrix.conjTranspose_one, hT.herm hg]
  · intro t ht u hu
    obtain ⟨g, hg, rfl⟩ := hLm t ht
    obtain ⟨g', hg', rfl⟩ := hLm u hu
    rw [tensorQ_mul, tensorQ_mul, (hT.2.2.2.1 g hg g' hg').eq]

lemma choi_from_apply (C : Mat n → Mat m) (hC : IsChannel C) :
    pm finAddFlip (applyFirst (k := n) C (proj (Phi n))) = choiState C := by
  ext x y
  obtain ⟨⟨a, b⟩, rfl⟩ := (splitEquiv n m).symm.surjective x
  obtain ⟨⟨a', b'⟩, rfl⟩ := (splitEquiv n m).symm.surjective y
  have hf : ∀ (a : Fin n → Bool) (b : Fin m → Bool), (splitEquiv n m).symm (a, b) ∘ (finAddFlip : Fin (m+n) ≃ Fin (n+m)) = (splitEquiv m n).symm (b, a) := by
    intro a b
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [split_symm_castAdd, split_symm_natAdd]
  rw [choi_apply, pm, Matrix.submatrix_apply, hf, hf, applyFirst, Matrix.of_apply]
  simp only [Equiv.apply_symm_apply]
  have : (Matrix.of fun u v => proj (Phi n) ((splitEquiv n n).symm (u, a)) ((splitEquiv n n).symm (v, a'))) =
      ((2:ℂ)^n)⁻¹ • Matrix.single a a' 1 := by
    ext u v
    simp only [Matrix.of_apply, proj, Matrix.vecMulVec_apply, Pi.star_apply, Phi_star]
    rw [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ← sn_sq, Phi_symm, Phi_symm]
    by_cases h1 : u = a
    · subst h1
      by_cases h2 : v = a'
      · subst h2; simp
      · rw [if_neg h2]; simp; exact fun h => absurd h.symm h2
    · rw [if_neg h1]; simp; exact fun h => absurd h.symm h1
  rw [this]
  obtain ⟨r, K, hK, _⟩ := hC
  simp only [hK, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, Matrix.smul_apply, smul_eq_mul]

theorem cor1 (hn : 1 ≤ n) (hm : 1 ≤ m) (C : Mat n → Mat m) (hC : IsChannel C) :
    ChannelConvertible C ↔ TriangleDetected (choiState C) := by
  have hd := choi_density hC
  constructor
  · rintro ⟨k, σ, hσ, τ, hr, hm⟩
    by_contra hnd
    have hgood : Good (choiState C) := by
      refine ⟨hd.1, fun ψ₁ ψ₂ ψ₃ hT => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hnd ⟨ψ₁, ψ₂, ψ₃, hT, hlt⟩
    have r1 : StabReach ⟨n+m, choiState C⟩ ⟨m+k, (((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹) • applyFirst C σ⟩ := by
      rw [← tele_out hC]
      exact (Relation.ReflTransGen.single (StabStep.ancilla _ σ hσ)).trans
        ((perm_reach (rg n m k) _).trans ((proj_reach Phi_stab _).tail (StabStep.discard _)))
    have g1 : Good ((((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹) • applyFirst C σ) := good_reach r1 hgood
    have g2 := good_smul g1 (2^n * 2^n) (by positivity)
    have : (((2^n * 2^n : ℝ)) : ℂ) • ((((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹) • applyFirst C σ) = applyFirst C σ := by
      rw [smul_smul]
      have : (((2^n * 2^n : ℝ)) : ℂ) * (((2:ℂ)^n)⁻¹ * ((2:ℂ)^n)⁻¹) = 1 := by
        push_cast; field_simp
      rw [this, one_smul]
    rw [this] at g2
    exact good_not_magic (good_reach hr g2) hm
  · intro h
    obtain ⟨τ, hr, hm⟩ := (TriangleMagic.theorem_2 (by omega) _ hd).mpr h
    refine ⟨n, proj (Phi n), subset_convexHull ℝ _ ⟨Phi n, Phi_stab, rfl⟩, τ, ?_, hm⟩
    have r1 := perm_reach (finAddFlip : Fin (m+n) ≃ Fin (n+m)) (applyFirst (k := n) C (proj (Phi n)))
    rw [choi_from_apply C hC] at r1
    exact r1.trans hr

end Chan

end CH
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace T3
open W12TM2 CL CH

/-! parallel composition of protocols -/
def mid2 (α β γ : Type) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun b => Sum.inr b)) (fun c => Sum.inl (Sum.inr c))
  invFun := Sum.elim (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun c => Sum.inr c)) (fun b => Sum.inl (Sum.inr b))
  left_inv := by rintro ((a|b)|c) <;> rfl
  right_inv := by rintro ((a|c)|b) <;> rfl

def br (a b c : ℕ) : Fin ((a+b)+c) ≃ Fin ((a+c)+b) :=
  ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans (mid2 (Fin a) (Fin b) (Fin c))).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)

lemma br_comp {a b c : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) (z : Fin c → Bool) :
    ((splitEquiv (a+c) b).symm ((splitEquiv a c).symm (x, z), y)) ∘ (br a b c) =
      (splitEquiv (a+b) c).symm ((splitEquiv a b).symm (x, y), z) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [br, mid2, split_symm_castAdd, split_symm_natAdd]
  · simp [br, mid2, split_symm_castAdd, split_symm_natAdd]

lemma tq_symm {a b : ℕ} (A : Mat a) (B : Mat b) (x x' y y') :
    tensorQ A B ((splitEquiv a b).symm (x, y)) ((splitEquiv a b).symm (x', y')) = A x x' * B y y' := by
  rw [tensorQ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma pm_br {a b c : ℕ} (A : Mat a) (B : Mat b) (C : Mat c) :
    pm (br a b c) (tensorQ (tensorQ A B) C) = tensorQ (tensorQ A C) B := by
  ext x y
  obtain ⟨⟨x1, x2⟩, rfl⟩ := (splitEquiv (a+c) b).symm.surjective x
  obtain ⟨⟨x1, x3⟩, rfl⟩ := (splitEquiv a c).symm.surjective x1
  obtain ⟨⟨y1, y2⟩, rfl⟩ := (splitEquiv (a+c) b).symm.surjective y
  obtain ⟨⟨y1, y3⟩, rfl⟩ := (splitEquiv a c).symm.surjective y1
  simp only [pm, Matrix.submatrix_apply, br_comp, tq_symm]
  ring

lemma ptrace_spect {m k c : ℕ} (A : Mat (m+k)) (C : Mat c) :
    ptraceRight (pm (br m k c) (tensorQ A C)) = tensorQ (ptraceRight A) C := by
  ext x y
  obtain ⟨⟨x1, x2⟩, rfl⟩ := (splitEquiv m c).symm.surjective x
  obtain ⟨⟨y1, y2⟩, rfl⟩ := (splitEquiv m c).symm.surjective y
  rw [ptrace_apply]
  simp only [pm, Matrix.submatrix_apply, br_comp, tq_symm]
  rw [ptrace_apply, Finset.sum_mul]

lemma flip_comp {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    (splitEquiv b a).symm (y, x) ∘ (finAddFlip : Fin (a+b) ≃ Fin (b+a)) = (splitEquiv a b).symm (x, y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [split_symm_castAdd, split_symm_natAdd]

lemma pm_flip {a b : ℕ} (A : Mat a) (B : Mat b) : pm finAddFlip (tensorQ A B) = tensorQ B A := by
  ext x y
  obtain ⟨⟨x1, x2⟩, rfl⟩ := (splitEquiv b a).symm.surjective x
  obtain ⟨⟨y1, y2⟩, rfl⟩ := (splitEquiv b a).symm.surjective y
  simp only [pm, Matrix.submatrix_apply, flip_comp, tq_symm]
  ring

lemma step_left {s t : Σ m, Mat m} (h : StabStep s t) {c : ℕ} (C : Mat c) :
    StabReach ⟨s.1 + c, tensorQ s.2 C⟩ ⟨t.1 + c, tensorQ t.2 C⟩ := by
  cases h with
  | ancilla ρ σ hσ =>
    have h1 := perm_reach (br _ _ _) (tensorQ (tensorQ ρ C) σ)
    rw [pm_br] at h1
    exact (Relation.ReflTransGen.single (StabStep.ancilla _ σ hσ)).trans h1
  | clifford ρ U hU =>
    have := StabStep.clifford (tensorQ ρ C) _ (tensor_cliff (k := c) hU)
    rw [tensorQ_star, tensorQ_mul, tensorQ_mul, star_one, Matrix.one_mul, Matrix.mul_one] at this
    exact Relation.ReflTransGen.single this
  | measure ρ P hP hH s =>
    have h1 : pauliProjector (tensorQ P (1 : Mat c)) s = tensorQ (pauliProjector P s) 1 := by
      unfold pauliProjector
      rw [tensorQ_smul_left, tensorQ_add_left, tensorQ_smul_left, tensorQ_one]
    have := StabStep.measure (tensorQ ρ C) (tensorQ P 1) (tensorQ_pauliGroup hP one_mem_pauli)
      (by unfold Matrix.IsHermitian; rw [tensorQ_conjTranspose, hH.eq, Matrix.conjTranspose_one]) s
    rw [h1, tensorQ_mul, tensorQ_mul, Matrix.one_mul, Matrix.mul_one] at this
    exact Relation.ReflTransGen.single this
  | discard ρ =>
    have h1 := perm_reach (br _ _ _) (tensorQ ρ C)
    have h2 := StabStep.discard (pm (br _ _ _) (tensorQ ρ C))
    rw [ptrace_spect] at h2
    exact h1.tail h2

lemma reach_left {s t : Σ m, Mat m} (h : StabReach s t) {c : ℕ} (C : Mat c) :
    StabReach ⟨s.1 + c, tensorQ s.2 C⟩ ⟨t.1 + c, tensorQ t.2 C⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.trans (step_left h2 C)

lemma reach_right {s t : Σ m, Mat m} (h : StabReach s t) {c : ℕ} (C : Mat c) :
    StabReach ⟨c + s.1, tensorQ C s.2⟩ ⟨c + t.1, tensorQ C t.2⟩ := by
  have h1 := perm_reach finAddFlip (tensorQ C s.2)
  have h2 := perm_reach finAddFlip (tensorQ t.2 C)
  rw [pm_flip] at h1 h2
  exact h1.trans ((reach_left h C).trans h2)

lemma one_stab0 : (1 : Mat 0) ∈ (STAB : Set (Mat 0)) := by
  refine subset_convexHull ℝ _ ⟨e0, e0_stab, ?_⟩
  ext x y
  have hx : x = fun _ => false := Subsingleton.elim _ _
  have hy : y = fun _ => false := Subsingleton.elim _ _
  rw [hx, hy]; simp [e0, Matrix.vecMulVec_apply]

lemma pow_add_reach {m : ℕ} (ρ : Mat m) (N N' : ℕ) :
    StabReach (tensorPowSigma ρ (N + N')) ⟨(tensorPowSigma ρ N).1 + (tensorPowSigma ρ N').1, tensorQ (tensorPowSigma ρ N).2 (tensorPowSigma ρ N').2⟩ := by
  induction N' with
  | zero => exact Relation.ReflTransGen.single (StabStep.ancilla _ _ one_stab0)
  | succ N' ih =>
    have h1 := reach_left ih ρ
    refine h1.trans ?_
    have h2 := perm_reach (finCongr (Nat.add_assoc (tensorPowSigma ρ N).1 (tensorPowSigma ρ N').1 m)) (tensorQ (tensorQ (tensorPowSigma ρ N).2 (tensorPowSigma ρ N').2) ρ)
    have hm : pm (finCongr (Nat.add_assoc (tensorPowSigma ρ N).1 (tensorPowSigma ρ N').1 m)) (tensorQ (tensorQ (tensorPowSigma ρ N).2 (tensorPowSigma ρ N').2) ρ) =
        tensorQ (tensorPowSigma ρ N).2 (tensorQ (tensorPowSigma ρ N').2 ρ) := by
      ext x y
      simp only [pm, Matrix.submatrix_apply, tensorQ_apply, split_apply]
      rw [mul_assoc]
      have e1 : ∀ x : Fin ((tensorPowSigma ρ N).1 + ((tensorPowSigma ρ N').1 + m)) → Bool, (fun i => (x ∘ (finCongr (Nat.add_assoc (tensorPowSigma ρ N).1 (tensorPowSigma ρ N').1 m))) (Fin.natAdd ((tensorPowSigma ρ N).1 + (tensorPowSigma ρ N').1) i)) = fun i => x (Fin.natAdd (tensorPowSigma ρ N).1 (Fin.natAdd (tensorPowSigma ρ N').1 i)) := by
        intro x; funext i; simp only [Function.comp]; congr 1; apply Fin.ext; simp [Nat.add_assoc]
      rw [e1, e1]
      rfl
    rw [hm] at h2
    exact h2

lemma pow_one_reach {m : ℕ} (ρ : Mat m) : StabReach ⟨m, ρ⟩ (tensorPowSigma ρ 1) := by
  have h1 := (Relation.ReflTransGen.single (StabStep.ancilla ρ _ one_stab0)).trans (perm_reach finAddFlip _)
  rw [pm_flip] at h1
  exact h1

lemma pow_one_reach' {m : ℕ} (ρ : Mat m) : StabReach (tensorPowSigma ρ 1) ⟨m, ρ⟩ := by
  have h1 := perm_reach (finCongr (Nat.zero_add m)) (tensorQ (1 : Mat 0) ρ)
  have hm : pm (finCongr (Nat.zero_add m)) (tensorQ (1 : Mat 0) ρ) = ρ := by
    ext x y
    simp only [pm, Matrix.submatrix_apply, tensorQ_apply, split_apply]
    have h0 : ∀ a b : Fin 0 → Bool, (1 : Mat 0) a b = 1 := fun a b => by rw [Subsingleton.elim a b, Matrix.one_apply_eq]
    rw [h0, one_mul]
    have e1 : ∀ x : Fin m → Bool, (fun i => (x ∘ (finCongr (Nat.zero_add m))) (Fin.natAdd 0 i)) = x := by
      intro x; funext i; simp only [Function.comp]; congr 1; apply Fin.ext; simp
    rw [e1, e1]
  rw [hm] at h1
  exact h1

/-! positivity -/
lemma stab_psd {k : ℕ} {σ : Mat k} (h : σ ∈ (STAB : Set (Mat k))) : σ.PosSemidef := by
  have : (STAB : Set (Mat k)) ⊆ {σ | σ.PosSemidef} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨ψ, _, rfl⟩; exact Matrix.posSemidef_vecMulVec_self_star _
    · intro x hx y hy a b ha hb _
      exact (Matrix.PosSemidef.smul hx ha).add (Matrix.PosSemidef.smul hy hb)
  exact this h

lemma psd_reach {s t : Σ m, Mat m} (h : StabReach s t) (hs : s.2.PosSemidef) : t.2.PosSemidef := by
  induction h with
  | refl => exact hs
  | tail _ h2 ih =>
    cases h2 with
    | ancilla ρ σ hσ => exact tensorQ_psd ih (stab_psd hσ)
    | clifford ρ U hU =>
      have := ih.mul_mul_conjTranspose_same U
      rwa [← Matrix.star_eq_conjTranspose] at this
    | measure ρ P hP hH s => exact psd_conj_herm ih _ (pauliProjector_herm hH s)
    | discard ρ => exact ptrace_psd ih

lemma pow_psd {m : ℕ} {ρ : Mat m} (h : ρ.PosSemidef) (N : ℕ) : (tensorPowSigma ρ N).2.PosSemidef := by
  induction N with
  | zero => exact Matrix.PosSemidef.one
  | succ N ih => exact tensorQ_psd ih h

/-! reachable single-qubit operators -/
def RR (ρ : Mat 2) : Set (Mat 1) := {σ | ∃ N : ℕ, 1 ≤ N ∧ ∃ c : ℝ, 0 < c ∧ StabReach (tensorPowSigma ρ N) ⟨1, (c:ℂ) • σ⟩}

lemma RR_smul {ρ : Mat 2} {σ : Mat 1} (h : σ ∈ RR ρ) {a : ℝ} (ha : 0 < a) : (a:ℂ) • σ ∈ RR ρ := by
  obtain ⟨N, hN, c, hc, hr⟩ := h
  refine ⟨N, hN, c / a, div_pos hc ha, ?_⟩
  rw [smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ha.ne']
  exact hr

lemma RR_cliff {ρ : Mat 2} {σ : Mat 1} (h : σ ∈ RR ρ) {V : Mat 1} (hV : IsClifford V) : V * σ * star V ∈ RR ρ := by
  obtain ⟨N, hN, c, hc, hr⟩ := h
  refine ⟨N, hN, c, hc, hr.tail ?_⟩
  have := StabStep.clifford ((c:ℂ) • σ) V hV
  rwa [Matrix.mul_smul, Matrix.smul_mul] at this

/-- diagonal part of a two-qubit operator -/
def dg (K : Mat (1+1)) : Mat 1 := fun i j => K ((splitEquiv 1 1).symm (i, i)) ((splitEquiv 1 1).symm (j, j))

lemma ZZ_entry (i j i' j' : Fin 1 → Bool) : tensorQ (pauliOp WZ) (pauliOp WZ) ((splitEquiv 1 1).symm (i, j)) ((splitEquiv 1 1).symm (i', j')) =
    if i = i' ∧ j = j' then (if i = j then 1 else -1) else 0 := by
  rw [tq_symm]
  rcases f1_cases i with rfl | rfl <;> rcases f1_cases j with rfl | rfl <;> rcases f1_cases i' with rfl | rfl <;> rcases f1_cases j' with rfl | rfl <;>
    simp [pauliOp, tensorOp, WZ, pauli1, QAlgorithms.pauliZ, x0, x1, funext_iff]

lemma dg_reach (K : Mat (1+1)) : StabReach ⟨1+1, K⟩ ⟨1, ((1/2 : ℝ) : ℂ) • dg K⟩ := by
  set Z2 : Mat (1+1) := tensorQ (pauliOp WZ) (pauliOp WZ) with hZ2
  have hh : ∀ W : PauliWord (Fin 1), (pauliOp W).IsHermitian := fun W => pauliOp_conjTranspose W
  have s1 := StabStep.measure K Z2 (tensorQ_pauliGroup (pauliOp_mem _) (pauliOp_mem _))
    (by unfold Matrix.IsHermitian; rw [hZ2, tensorQ_conjTranspose, pauliOp_conjTranspose]) true
  set K1 := pauliProjector Z2 true * K * pauliProjector Z2 true with hK1
  have hplus : IsStabilizerState (nbr (e0 : Ket 1) WX 0) := nbr_stab1 0
  have s2 := proj_reach (N := 1) hplus K1
  have s3 := StabStep.discard (tensorQ (1 : Mat 1) (proj (nbr (e0 : Ket 1) WX 0)) * K1 * tensorQ (1 : Mat 1) (proj (nbr (e0 : Ket 1) WX 0)))
  have he : ptraceRight (tensorQ (1 : Mat 1) (proj (nbr (e0 : Ket 1) WX 0)) * K1 * tensorQ (1 : Mat 1) (proj (nbr (e0 : Ket 1) WX 0))) = ((1/2 : ℝ) : ℂ) • dg K := by
    have hPent : ∀ (i j : Fin 1 → Bool) (r), pauliProjector Z2 true ((splitEquiv 1 1).symm (i, j)) r = if i = j then (if (splitEquiv 1 1).symm (i, j) = r then 1 else 0) else 0 := by
      intro i j r
      obtain ⟨⟨i', j'⟩, rfl⟩ := (splitEquiv 1 1).symm.surjective r
      simp only [pauliProjector, if_true, one_smul, Matrix.smul_apply, Matrix.add_apply, hZ2, ZZ_entry, Matrix.one_apply, (splitEquiv 1 1).symm.injective.eq_iff, Prod.mk.injEq, smul_eq_mul]
      rcases f1_cases i with rfl | rfl <;> rcases f1_cases j with rfl | rfl <;> rcases f1_cases i' with rfl | rfl <;> rcases f1_cases j' with rfl | rfl <;>
        simp [x0_ne_x1, Ne.symm x0_ne_x1] <;> norm_num
    have hPent' : ∀ (i j : Fin 1 → Bool) (r), pauliProjector Z2 true r ((splitEquiv 1 1).symm (i, j)) = if i = j then (if (splitEquiv 1 1).symm (i, j) = r then 1 else 0) else 0 := by
      intro i j r
      obtain ⟨⟨i', j'⟩, rfl⟩ := (splitEquiv 1 1).symm.surjective r
      simp only [pauliProjector, if_true, one_smul, Matrix.smul_apply, Matrix.add_apply, hZ2, ZZ_entry, Matrix.one_apply, (splitEquiv 1 1).symm.injective.eq_iff, Prod.mk.injEq, smul_eq_mul]
      rcases f1_cases i with rfl | rfl <;> rcases f1_cases j with rfl | rfl <;> rcases f1_cases i' with rfl | rfl <;> rcases f1_cases j' with rfl | rfl <;>
        simp [x0_ne_x1, Ne.symm x0_ne_x1] <;> norm_num
    have hKe : ∀ i j i' j', K1 ((splitEquiv 1 1).symm (i, j)) ((splitEquiv 1 1).symm (i', j')) =
        if i = j ∧ i' = j' then K ((splitEquiv 1 1).symm (i, j)) ((splitEquiv 1 1).symm (i', j')) else 0 := by
      intro i j i' j'
      rw [hK1, Matrix.mul_apply]
      simp only [Matrix.mul_apply, hPent, hPent']
      by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [h1, h2]
    ext i i'
    rw [sandwich _ (dot_self_one _ hplus.1)]
    simp only [hKe]
    have hn : ∀ p : Fin 1 → Bool, nbr (e0 : Ket 1) WX 0 p = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro p
      rcases f1_cases p with rfl | rfl
      · exact nbr_x0 0
      · simp [nbr, e0_x1, e1_x1]
    simp only [hn]
    rw [Finset.sum_eq_single i', Finset.sum_eq_single i]
    · rw [if_pos ⟨rfl, rfl⟩, Matrix.smul_apply, dg, smul_eq_mul, ← mul_assoc, cstar_c]; norm_num
    · intro b _ hb; rw [if_neg (fun h => hb h.1.symm), mul_zero]
    · simp
    · intro b _ hb
      rw [Finset.sum_eq_zero, mul_zero]
      intro p _
      rw [if_neg (fun h => hb h.2.symm), mul_zero]
    · simp
  rw [he] at s3
  exact ((Relation.ReflTransGen.single s1).trans s2).tail s3

/-- entrywise product -/
def had (A B : Mat 1) : Mat 1 := fun i j => A i j * B i j

lemma RR_had {ρ : Mat 2} {σ σ' : Mat 1} (h : σ ∈ RR ρ) (h' : σ' ∈ RR ρ) : had σ σ' ∈ RR ρ := by
  obtain ⟨N, hN, c, hc, hr⟩ := h
  obtain ⟨N', hN', c', hc', hr'⟩ := h'
  refine ⟨N + N', by omega, 1/2 * (c * c'), by positivity, ?_⟩
  have h1 := (pow_add_reach ρ N N').trans ((reach_left hr _).trans (reach_right hr' _))
  have h2 := h1.trans (dg_reach _)
  have hm : ((1/2 : ℝ) : ℂ) • dg (tensorQ ((c:ℂ) • σ) ((c':ℂ) • σ')) = ((1/2 * (c * c') : ℝ) : ℂ) • had σ σ' := by
    ext i j
    simp only [Matrix.smul_apply, had, dg, tq_symm, smul_eq_mul]
    push_cast; ring
  rw [← hm]
  exact h2

end T3
end

section
set_option autoImplicit false
set_option linter.all false

namespace T3R

noncomputable def nx (x z : ℝ) : ℝ := z^2/(1+x^2)
noncomputable def nz (x z : ℝ) : ℝ := 2*x/(1+x^2)
def ee (x z : ℝ) : ℝ := x + z - 1
def DD (x z : ℝ) : ℝ := 1 - x^2 - z^2

lemma ee' (x z : ℝ) : ee (nx x z) (nz x z) = ee x z * ((1 + z - x)/(1+x^2)) := by
  unfold ee nx nz; have : (1+x^2) ≠ 0 := by positivity
  field_simp; ring
lemma DD' (x z : ℝ) : DD (nx x z) (nz x z) = DD x z * ((1 - x^2 + z^2)/(1+x^2)^2) := by
  unfold DD nx nz; have : (1+x^2) ≠ 0 := by positivity
  field_simp; ring

/-- the noise-to-magic ratio does not increase -/
lemma mono {x z μ : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (h1 : x ≤ 1) (hD : 0 ≤ DD x z) (h : DD x z ≤ μ * ee x z ^2) :
    DD (nx x z) (nz x z) ≤ μ * ee (nx x z) (nz x z)^2 := by
  rw [ee', DD', mul_pow, div_pow, ← mul_assoc]
  have hp : 0 < (1+x^2)^2 := by positivity
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hk : 1 - x^2 + z^2 ≤ (1+z-x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr h1)]
  calc DD x z * (1 - x^2+z^2) ≤ DD x z * (1+z-x)^2 := mul_le_mul_of_nonneg_left hk hD
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma mono_strict {x z μ : ℝ} (hx : 0 ≤ x) (hxz : x < z) (h1 : x < 1) (hD : 0 < DD x z) (h : DD x z ≤ μ * ee x z ^2) :
    DD (nx x z) (nz x z) < μ * ee (nx x z) (nz x z)^2 := by
  rw [ee', DD', mul_pow, div_pow, ← mul_assoc]
  have hp : 0 < (1+x^2)^2 := by positivity
  rw [mul_div_assoc', mul_div_assoc']
  refine div_lt_div_of_pos_right ?_ hp
  have hk : 1 - x^2 + z^2 < (1+z-x)^2 := by nlinarith [mul_pos (sub_pos.mpr hxz) (sub_pos.mpr h1)]
  calc DD x z * (1 - x^2+z^2) < DD x z * (1+z-x)^2 := mul_lt_mul_of_pos_left hk hD
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma ee_pos {x z : ℝ} (hxz : x ≤ z) (h : 0 < ee x z) : 0 < ee (nx x z) (nz x z) := by
  rw [ee']; refine mul_pos h (div_pos (by linarith) (by positivity))

lemma growth {x z m c : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hm : 0 ≤ m) (hc : c * (20 * (1+m)) ≤ 1) (he : 0 < ee x z) (hec : ee x z ≤ c)
    (h : DD x z ≤ m * ee x z ^2) : 3/2 * ee x z ≤ ee (nx x z) (nz x z) := by
  rw [ee', mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ he.le
  rw [le_div_iff₀ (by positivity)]
  set e := ee x z with hee
  have h2 : 2*x*z = 2*e + e^2 + DD x z := by rw [hee]; unfold ee DD; ring
  have hz : 1/2 ≤ z := by have : 0 < x + z - 1 := he; linarith
  have h3 : e * (20*(1+m)) ≤ 1 := (mul_le_mul_of_nonneg_right hec (by positivity)).trans hc
  have h4 : (1+m)*e^2 ≤ e/20 := by nlinarith
  have h5 : e ≤ 1/20 := by nlinarith [mul_nonneg he.le hm]
  have h6 : x ≤ 2*x*z := by nlinarith
  have h7 : x ≤ 0.103 := by nlinarith
  have h8 : 1 - x ≤ z := by have : 0 < x + z - 1 := he; linarith
  nlinarith

theorem purify (A : Set (ℝ × ℝ)) (hcl : IsClosed A) (hb : ∀ p ∈ A, 0 ≤ DD p.1 p.2) 
    (hsw : ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → (p.2, p.1) ∈ A)
    (hQ : ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → (nx p.1 p.2, nz p.1 p.2) ∈ A)
    (p0 : ℝ × ℝ) (h0 : p0 ∈ A) (hx0 : 0 ≤ p0.1) (hz0 : 0 ≤ p0.2) (he0 : 0 < ee p0.1 p0.2) :
    ∃ p ∈ A, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < ee p.1 p.2 ∧ DD p.1 p.2 = 0 := by
  by_contra hcon
  push Not at hcon
  -- sorted representative
  have hsort : ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → ∃ q ∈ A, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ ee q.1 q.2 = ee p.1 p.2 ∧ DD q.1 q.2 = DD p.1 p.2 := by
    intro p hp h1 h2
    rcases le_total p.1 p.2 with h | h
    · exact ⟨p, hp, h1, h, rfl, rfl⟩
    · exact ⟨_, hsw p hp h1 h2, h2, h, by simp only [ee]; ring, by simp only [DD]; ring⟩
  have hle1 : ∀ p ∈ A, p.1 ≤ 1 := fun p hp => by
    have := hb p hp; unfold DD at this; nlinarith [sq_nonneg p.2, sq_nonneg (p.1 - 1)]
  have hnn : ∀ x z : ℝ, 0 ≤ x → 0 ≤ nx x z ∧ 0 ≤ nz x z := fun x z hx => ⟨by unfold nx; positivity, by unfold nz; positivity⟩
  set e0 := ee p0.1 p0.2 with he0d
  set m := DD p0.1 p0.2 / e0^2 with hm
  have hm0 : 0 ≤ m := div_nonneg (hb _ h0) (sq_nonneg _)
  set c := min e0 (1/(20*(1+m))) with hc
  have hc0 : 0 < c := lt_min he0 (by positivity)
  have hcm : c * (20*(1+m)) ≤ 1 := by
    have : c ≤ 1/(20*(1+m)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  -- recovery
  have hrec : ∀ μ ≤ m, ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → 0 < ee p.1 p.2 → DD p.1 p.2 ≤ μ * ee p.1 p.2^2 →
      ∃ q ∈ A, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ c ≤ ee q.1 q.2 ∧ DD q.1 q.2 ≤ μ * ee q.1 q.2^2 := by
    intro μ hμ p hp h1 h2 he hD
    by_contra hno
    push Not at hno
    have key : ∀ n : ℕ, ∃ q ∈ A, 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (3/2)^n * ee p.1 p.2 ≤ ee q.1 q.2 ∧ DD q.1 q.2 ≤ μ * ee q.1 q.2^2 := by
      intro n
      induction n with
      | zero => exact ⟨p, hp, h1, h2, by simp, hD⟩
      | succ n ih =>
        obtain ⟨q, hq, q1, q2, q3, q4⟩ := ih
        obtain ⟨r, hr, r1, r2, r3, r4⟩ := hsort q hq q1 q2
        rw [← r3] at q3 q4; rw [← r4] at q4
        have hep : 0 < ee r.1 r.2 := lt_of_lt_of_le (by positivity) q3
        have hlt : ee r.1 r.2 < c := by
          by_contra hge
          exact absurd q4 (not_le.mpr (hno r hr r1 (r1.trans r2) (not_lt.mp hge)))
        have hD' : DD r.1 r.2 ≤ m * ee r.1 r.2^2 := q4.trans (mul_le_mul_of_nonneg_right hμ (sq_nonneg _))
        have hg := growth r1 r2 hm0 hcm hep hlt.le hD'
        refine ⟨_, hQ r hr r1 (r1.trans r2), (hnn r.1 r.2 r1).1, (hnn r.1 r.2 r1).2, ?_, mono r1 r2 (hle1 r hr) (hb r hr) q4⟩
        simp only
        rw [pow_succ]; nlinarith
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ee p.1 p.2) (by norm_num : (1:ℝ) < 3/2)
    obtain ⟨q, hq, q1, q2, q3, _⟩ := key n
    rw [div_lt_iff₀ he] at hn
    have : ee q.1 q.2 ≤ 1 := by
      have := hb q hq; unfold DD at this; unfold ee
      nlinarith [sq_nonneg (q.1 - q.2), sq_nonneg (q.1 + q.2 - 2)]
    linarith
  -- compact set
  set K : Set (ℝ × ℝ) := A ∩ {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ c ≤ ee p.1 p.2} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0:ℝ),(0:ℝ))) (b := ((1:ℝ),(1:ℝ)))) (hcl.inter ?_) ?_
    · have h3 : IsClosed {p : ℝ × ℝ | c ≤ ee p.1 p.2} := isClosed_le continuous_const (by unfold ee; fun_prop)
      exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const continuous_snd).inter h3)
    · rintro p ⟨hp, h1, h2, _⟩
      have := hb p hp; unfold DD at this
      refine ⟨⟨h1, h2⟩, ⟨hle1 p hp, ?_⟩⟩
      simp only
      nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1)]
  have hKn : K.Nonempty := ⟨p0, h0, hx0, hz0, min_le_left _ _⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => DD p.1 p.2 / ee p.1 p.2^2) K := by
    refine ContinuousOn.div (by unfold DD; fun_prop) (by unfold ee; fun_prop) ?_
    rintro p ⟨_, _, _, h⟩
    have : 0 < ee p.1 p.2 := lt_of_lt_of_le hc0 h
    positivity
  obtain ⟨s, hs, hmin⟩ := hKc.exists_isMinOn hKn hcont
  obtain ⟨hsA, s1, s2, s3⟩ := hs
  have hse : 0 < ee s.1 s.2 := lt_of_lt_of_le hc0 s3
  set μ := DD s.1 s.2 / ee s.1 s.2^2 with hμ
  have hμm : μ ≤ m := hmin ⟨h0, hx0, hz0, min_le_left _ _⟩
  -- strict improvement gives a contradiction
  have hfin : ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → 0 < ee p.1 p.2 → ¬ DD p.1 p.2 < μ * ee p.1 p.2^2 := by
    intro p hp h1 h2 he hlt
    set ν := DD p.1 p.2 / ee p.1 p.2^2 with hν
    have hν1 : ν < μ := by rw [hν, div_lt_iff₀ (by positivity)]; exact hlt
    obtain ⟨q, hq, q1, q2, q3, q4⟩ := hrec ν (hν1.le.trans hμm) p hp h1 h2 he (by rw [hν, div_mul_cancel₀ _ (by positivity)])
    have h5 : μ ≤ DD q.1 q.2 / ee q.1 q.2^2 := hmin ⟨hq, q1, q2, q3⟩
    have h6 : 0 < ee q.1 q.2 := lt_of_lt_of_le hc0 q3
    rw [le_div_iff₀ (by positivity)] at h5
    have : 0 < ee q.1 q.2^2 := by positivity
    nlinarith
  obtain ⟨r, hr, r1, r2, r3, r4⟩ := hsort s hsA s1 s2
  have hre : 0 < ee r.1 r.2 := by rw [r3]; exact hse
  have hrD : DD r.1 r.2 ≤ μ * ee r.1 r.2^2 := by rw [r3, r4, hμ, div_mul_cancel₀ _ (by positivity)]
  have hpos : ∀ p ∈ A, 0 ≤ p.1 → 0 ≤ p.2 → 0 < ee p.1 p.2 → 0 < DD p.1 p.2 := fun p hp h1 h2 h3 =>
    lt_of_le_of_ne (hb p hp) (Ne.symm (hcon p hp h1 h2 h3))
  have hrz : 0 ≤ r.2 := r1.trans r2
  have hx1 : ∀ p ∈ A, 0 ≤ p.1 → p.1 ≤ p.2 → 0 < ee p.1 p.2 → p.1 < 1 := by
    intro p hp h1 h2 h3
    have := hb p hp; unfold DD at this; unfold ee at h3
    nlinarith
  have hQr := hQ r hr r1 hrz
  have hQe := ee_pos r2 hre
  rcases lt_or_eq_of_le r2 with h | h
  · exact hfin _ hQr (hnn r.1 r.2 r1).1 (hnn r.1 r.2 r1).2 hQe (mono_strict r1 h (hx1 r hr r1 r2 hre) (hpos r hr r1 hrz hre) hrD)
  · have h5 := mono r1 r2 (hle1 r hr) (hb r hr) hrD
    set q : ℝ × ℝ := (nx r.1 r.2, nz r.1 r.2) with hq
    have hlt : q.1 < q.2 := by
      simp only [hq, nx, nz]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have : r.1 < 1 := hx1 r hr r1 r2 hre
      unfold ee at hre; rw [← h]; nlinarith
    have q1 : 0 ≤ q.1 := (hnn r.1 r.2 r1).1
    have q2 : 0 ≤ q.2 := (hnn r.1 r.2 r1).2
    exact hfin _ (hQ q hQr q1 q2) (hnn q.1 q.2 q1).1 (hnn q.1 q.2 q1).2 (ee_pos hlt.le hQe)
      (mono_strict q1 hlt (hx1 q hQr q1 hlt.le hQe) (hpos q hQr q1 q2 hQe) h5)

/-- a closed set of positive reals stable under products, inverses and `t ↦ (1-t)/(1+t)` on `(0,1)`,
containing some `t ∈ (0,1)`, is everything. -/
theorem all_pos (T : Set ℝ) (hcl : IsClosed T) (hmul : ∀ a ∈ T, ∀ b ∈ T, 0 < a → 0 < b → a * b ∈ T)
    (hinv : ∀ a ∈ T, 0 < a → a⁻¹ ∈ T) (hh : ∀ a ∈ T, 0 < a → a < 1 → (1 - a)/(1 + a) ∈ T)
    (t : ℝ) (ht : t ∈ T) (h0 : 0 < t) (h1 : t < 1) : ∀ r : ℝ, 0 < r → r ∈ T := by
  have hone : (1:ℝ) ∈ T := by
    have := hmul _ ht _ (hinv t ht h0) h0 (inv_pos.mpr h0)
    rwa [mul_inv_cancel₀ h0.ne'] at this
  let S : AddSubgroup ℝ :=
    { carrier := {s | Real.exp s ∈ T}
      zero_mem' := by simpa using hone
      add_mem' := fun {a b} ha hb => by
        show Real.exp (a+b) ∈ T
        rw [Real.exp_add]; exact hmul _ ha _ hb (Real.exp_pos _) (Real.exp_pos _)
      neg_mem' := fun {a} ha => by
        show Real.exp (-a) ∈ T
        rw [Real.exp_neg]; exact hinv _ ha (Real.exp_pos _) }
  have hSc : IsClosed (S : Set ℝ) := hcl.preimage Real.continuous_exp
  have hpw : ∀ n : ℕ, t^(n+1) ∈ T := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ ht (by positivity) h0
  have hd : Dense (S : Set ℝ) := by
    refine AddSubgroup.dense_of_not_isolated_zero S fun ε hε => ?_
    -- log ((1+a)/(1-a)) → 0 as a = t^(n+1) → 0
    have hlim : Filter.Tendsto (fun a : ℝ => Real.log ((1-a)/(1+a))⁻¹) (nhds 0) (nhds 0) := by
      have : ContinuousAt (fun a : ℝ => Real.log ((1-a)/(1+a))⁻¹) 0 := by
        refine ContinuousAt.log ?_ (by norm_num)
        refine ContinuousAt.inv₀ ?_ (by norm_num)
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have h2 := this.tendsto
      simpa using h2
    have hpow : Filter.Tendsto (fun n : ℕ => t^(n+1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := ((hlim.comp hpow).eventually (gt_mem_nhds hε)).exists
    simp only [Function.comp] at hn
    set a := t^(n+1) with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have hq : 0 < (1-a)/(1+a) := div_pos (by linarith) (by linarith)
    refine ⟨Real.log ((1-a)/(1+a))⁻¹, ?_, ?_, hn⟩
    · show Real.exp _ ∈ T
      rw [Real.exp_log (inv_pos.mpr hq)]
      exact hinv _ (hh a (hpw n) ha0 ha1) hq
    · refine Real.log_pos ?_
      rw [one_lt_inv₀ hq, div_lt_one (by linarith)]; linarith
  intro r hr
  have : Real.log r ∈ (S : Set ℝ) := by
    have := hSc.closure_eq ▸ hd (Real.log r)
    exact this
  have h3 : Real.exp (Real.log r) ∈ T := this
  rwa [Real.exp_log hr] at h3

end T3R
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace T3
open W12TM2 CL CH T3R

def mk (a b c d : ℂ) : Mat 1 := fun i j => if i 0 then (if j 0 then d else c) else (if j 0 then b else a)

lemma ext1 {A B : Mat 1} (h00 : A x0 x0 = B x0 x0) (h01 : A x0 x1 = B x0 x1) (h10 : A x1 x0 = B x1 x0) (h11 : A x1 x1 = B x1 x1) : A = B := by
  ext i j
  rcases f1_cases i with rfl | rfl <;> rcases f1_cases j with rfl | rfl <;> assumption

@[simp] lemma mk00 (a b c d) : mk a b c d x0 x0 = a := by simp [mk, x0]
@[simp] lemma mk01 (a b c d) : mk a b c d x0 x1 = b := by simp [mk, x0, x1]
@[simp] lemma mk10 (a b c d) : mk a b c d x1 x0 = c := by simp [mk, x0, x1]
@[simp] lemma mk11 (a b c d) : mk a b c d x1 x1 = d := by simp [mk, x1]

lemma had_mk (a b c d a' b' c' d') : had (mk a b c d) (mk a' b' c' d') = mk (a*a') (b*b') (c*c') (d*d') := by
  apply ext1 <;> simp [had]
lemma smul_mk (r a b c d : ℂ) : r • mk a b c d = mk (r*a) (r*b) (r*c) (r*d) := by
  apply ext1 <;> simp

lemma mul_mk (a b c d a' b' c' d') : mk a b c d * mk a' b' c' d' = mk (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  apply ext1 <;> simp [Matrix.mul_apply, sum_f1]

lemma star_mk (a b c d : ℂ) : star (mk a b c d) = mk (star a) (star c) (star b) (star d) := by
  apply ext1 <;> simp [Matrix.star_apply]

lemma X_mk : pauliOp WX = mk 0 1 1 0 := by
  apply ext1 <;> simp [pauliOp, tensorOp, WX, pauli1, QAlgorithms.pauliX, x0, x1]
lemma Z_mk : pauliOp WZ = mk 1 0 0 (-1) := by
  apply ext1 <;> simp [pauliOp, tensorOp, WZ, pauli1, QAlgorithms.pauliZ, x0, x1]
lemma Y_mk : pauliOp WY = mk 0 (-Complex.I) Complex.I 0 := by
  apply ext1 <;> simp [pauliOp, tensorOp, WY, pauli1, QAlgorithms.pauliY, x0, x1]

lemma HPx : HP (pauliOp WX) := HP_word (fun h => by simpa [WX] using congrFun h 0)
lemma HPy : HP (pauliOp WY) := HP_word (fun h => by simpa [WY] using congrFun h 0)
lemma HPz : HP (pauliOp WZ) := HP_word (fun h => by simpa [WZ] using congrFun h 0)

lemma negmk (a b c d : ℂ) : -(mk a b c d) = mk (-a) (-b) (-c) (-d) := by apply ext1 <;> simp

/-- Hadamard -/
noncomputable def Hd : Mat 1 := SW (pauliOp WX) (pauliOp WZ)
lemma Hd_cl : IsClifford Hd := SW_cliff HPx HPz (by rw [X_mk, Z_mk, mul_mk, mul_mk, negmk]; simp)
lemma Hd_conj (a b c d : ℂ) : Hd * mk a b c d * star Hd = (1/2:ℂ) • mk (a+b+c+d) (a-b+c-d) (a+b-c-d) (a-b-c+d) := by
  unfold Hd
  rw [SW_star HPx HPz, SW_conj, X_mk, Z_mk]
  have : mk 0 1 1 0 + mk 1 0 0 (-1) = mk 1 1 1 (-1) := by apply ext1 <;> simp
  rw [this, mul_mk, mul_mk]
  congr 1
  apply ext1 <;> simp <;> ring

/-- phase gate up to a global phase -/
noncomputable def Sd : Mat 1 := SW (pauliOp WX) (pauliOp WY) * pauliOp WX
lemma Sd_cl : IsClifford Sd := cl_mul (SW_cliff HPx HPy (by rw [X_mk, Y_mk, mul_mk, mul_mk, negmk]; simp)) (HP_cliff HPx)
lemma Sd_conj (a b c d : ℂ) : Sd * mk a b c d * star Sd = mk a (-Complex.I * b) (Complex.I * c) d := by
  unfold Sd
  rw [conj_mul, SW_star HPx HPy, SW_conj, X_mk, Y_mk, star_mk, mul_mk, mul_mk]
  have : mk 0 1 1 0 + mk 0 (-Complex.I) Complex.I 0 = mk 0 (1-Complex.I) (1+Complex.I) 0 := by
    apply ext1 <;> simp <;> ring
  rw [this, mul_mk, mul_mk, smul_mk]
  have hI := Complex.I_sq
  apply ext1 <;> simp
  · linear_combination (-a/2) * hI
  · linear_combination (b/2) * hI
  · linear_combination (c/2) * hI
  · linear_combination (-d/2) * hI

lemma X_conj (a b c d : ℂ) : pauliOp WX * mk a b c d * star (pauliOp WX) = mk d c b a := by
  rw [X_mk, star_mk, mul_mk, mul_mk]; simp

section cone
variable (ρ : Mat 2)

def CK : Set (Mat 1) := closure (RR ρ)

variable {ρ}

lemma CK_smul {σ : Mat 1} (h : σ ∈ CK ρ) {a : ℝ} (ha : 0 < a) : (a:ℂ) • σ ∈ CK ρ :=
  map_mem_closure (f := fun σ : Mat 1 => (a:ℂ) • σ) (by fun_prop) h fun _ h' => RR_smul h' ha

lemma CK_cliff {σ : Mat 1} (h : σ ∈ CK ρ) {V : Mat 1} (hV : IsClifford V) : V * σ * star V ∈ CK ρ :=
  map_mem_closure (f := fun σ : Mat 1 => V * σ * star V) (by fun_prop) h fun _ h' => RR_cliff h' hV

lemma CK_had {σ σ' : Mat 1} (h : σ ∈ CK ρ) (h' : σ' ∈ CK ρ) : had σ σ' ∈ CK ρ := by
  refine map_mem_closure₂ (f := had) ?_ h h' fun _ a _ b => RR_had a b
  refine continuous_matrix fun i j => ?_
  exact (Continuous.matrix_elem continuous_fst i j).mul (Continuous.matrix_elem continuous_snd i j)

lemma RR_psd (hρ : ρ.PosSemidef) {σ : Mat 1} (h : σ ∈ RR ρ) : σ.PosSemidef := by
  obtain ⟨N, _, c, hc, hr⟩ := h
  have h1 : ((c:ℂ) • σ).PosSemidef := psd_reach hr (pow_psd hρ N)
  have h2 : ((c⁻¹ : ℝ) : ℂ) • ((c:ℂ) • σ) = σ := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne']; simp
  rw [← h2]
  exact h1.smul (by exact_mod_cast (inv_pos.mpr hc).le)

/-- real part of a quadratic form is nonnegative on the closure -/
lemma CK_quad (hρ : ρ.PosSemidef) {σ : Mat 1} (h : σ ∈ CK ρ) (v : Ket 1) : 0 ≤ (star v ⬝ᵥ (σ *ᵥ v)).re := by
  have hc : IsClosed {σ : Mat 1 | 0 ≤ (star v ⬝ᵥ (σ *ᵥ v)).re} := by
    refine isClosed_le continuous_const (Complex.continuous_re.comp ?_)
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  refine closure_minimal ?_ hc h
  intro σ hσ
  exact (Complex.nonneg_iff.mp ((RR_psd hρ hσ).dotProduct_mulVec_nonneg v)).1

noncomputable def sm (x z : ℝ) : Mat 1 := mk ((1+z : ℝ)) (x : ℝ) (x : ℝ) ((1 - z : ℝ))

lemma sm_cont : Continuous fun p : ℝ × ℝ => sm p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  unfold sm mk
  split_ifs <;> fun_prop

/-- existence of a pure magic state in the closure -/
theorem pure_magic (hρ : ρ.PosSemidef) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) (he : 1 < x + z) (h : sm x z ∈ CK ρ) :
    ∃ x z : ℝ, 0 < x ∧ 0 < z ∧ x^2 + z^2 = 1 ∧ sm x z ∈ CK ρ := by
  set A : Set (ℝ × ℝ) := {p | sm p.1 p.2 ∈ CK ρ} with hA
  have hsw : ∀ p ∈ A, (p.2, p.1) ∈ A := by
    intro p hp
    have h1 := CK_cliff hp Hd_cl
    unfold sm at h1
    rw [Hd_conj] at h1
    have : (1/2:ℂ) • mk (((1+p.2:ℝ):ℂ) + (p.1:ℝ) + (p.1:ℝ) + ((1-p.2:ℝ):ℂ)) (((1+p.2:ℝ):ℂ) - (p.1:ℝ) + (p.1:ℝ) - ((1-p.2:ℝ):ℂ)) (((1+p.2:ℝ):ℂ) + (p.1:ℝ) - (p.1:ℝ) - ((1-p.2:ℝ):ℂ)) (((1+p.2:ℝ):ℂ) - (p.1:ℝ) - (p.1:ℝ) + ((1-p.2:ℝ):ℂ)) = sm p.2 p.1 := by
      rw [smul_mk]; unfold sm; congr 1 <;> (push_cast; ring)
    rw [this] at h1
    exact h1
  have hself : ∀ p ∈ A, (p.1^2/(1+p.2^2), 2*p.2/(1+p.2^2)) ∈ A := by
    intro p hp
    have h1 := CK_smul (CK_had hp hp) (a := (1+p.2^2)⁻¹) (by positivity)
    unfold sm at h1
    rw [had_mk, smul_mk] at h1
    have hne : (1 + p.2^2 : ℝ) ≠ 0 := by positivity
    have : mk ((((1+p.2^2)⁻¹ : ℝ):ℂ) * (((1+p.2:ℝ):ℂ) * ((1+p.2:ℝ):ℂ))) ((((1+p.2^2)⁻¹ : ℝ):ℂ) * ((p.1:ℝ) * (p.1:ℝ))) ((((1+p.2^2)⁻¹ : ℝ):ℂ) * ((p.1:ℝ) * (p.1:ℝ))) ((((1+p.2^2)⁻¹ : ℝ):ℂ) * (((1-p.2:ℝ):ℂ) * ((1-p.2:ℝ):ℂ))) = sm (p.1^2/(1+p.2^2)) (2*p.2/(1+p.2^2)) := by
      unfold sm
      congr 1
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; field_simp; ring
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; field_simp
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; field_simp
      · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; field_simp; ring
    rw [this] at h1
    exact h1
  have hball : ∀ p ∈ A, 0 ≤ p.2 → 0 ≤ DD p.1 p.2 := by
    intro p hp h0
    have h1 := CK_quad hρ hp (fun i => if i 0 then ((1+p.2 : ℝ):ℂ) else ((-p.1 : ℝ):ℂ))
    have e : (star (fun i : Fin 1 → Bool => if i 0 then ((1+p.2 : ℝ):ℂ) else ((-p.1 : ℝ):ℂ)) ⬝ᵥ (sm p.1 p.2 *ᵥ (fun i => if i 0 then ((1+p.2 : ℝ):ℂ) else ((-p.1 : ℝ):ℂ)))) = (((1+p.2) * DD p.1 p.2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, sum_f1, sm, mk00, mk01, mk10, mk11, Pi.star_apply]
      simp [x0, x1, DD]
      ring
    rw [e, Complex.ofReal_re] at h1
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  -- work with the nonnegative quadrant
  obtain ⟨p, hp, p1, p2, p3, p4⟩ := purify (A ∩ {p | 0 ≤ p.1 ∧ 0 ≤ p.2})
    ((isClosed_closure.preimage sm_cont).inter ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd)))
    (fun p hp => hball p hp.1 hp.2.2) (fun p hp h1 h2 => ⟨hsw p hp.1, h2, h1⟩)
    (fun p hp h1 h2 => ⟨hself _ (hsw p hp.1), by unfold nx nz; constructor <;> positivity⟩)
    (x, z) ⟨h, hx, hz⟩ hx hz (by unfold ee; linarith)
  unfold ee at p3; unfold DD at p4
  refine ⟨p.1, p.2, ?_, ?_, by linarith, hp.1⟩
  · refine lt_of_le_of_ne p1 fun h0 => ?_
    rw [← h0] at p3 p4; nlinarith
  · refine lt_of_le_of_ne p2 fun h0 => ?_
    rw [← h0] at p3 p4; nlinarith

/-- projector on `(1, ζ)` -/
noncomputable def pz (ζ : ℂ) : Mat 1 := mk 1 (star ζ) ζ (ζ * star ζ)

lemma pz_cont : Continuous pz := by
  refine continuous_matrix fun i j => ?_
  unfold pz mk
  split_ifs <;> fun_prop

lemma pz_mul {a b : ℂ} (ha : pz a ∈ CK ρ) (hb : pz b ∈ CK ρ) : pz (a*b) ∈ CK ρ := by
  have := CK_had ha hb
  unfold pz at this ⊢
  rw [had_mk] at this
  convert this using 2 <;> simp <;> ring

lemma pz_inv {a : ℂ} (h0 : a ≠ 0) (ha : pz a ∈ CK ρ) : pz a⁻¹ ∈ CK ρ := by
  have h1 := CK_cliff ha (HP_cliff HPx)
  unfold pz at h1
  rw [X_conj] at h1
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.mpr h0
  have h2 := CK_smul h1 (inv_pos.mpr hn)
  rw [smul_mk] at h2
  have hs : star a ≠ 0 := star_ne_zero.mpr h0
  have e : ((Complex.normSq a)⁻¹ : ℝ) = (a * star a)⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj]; push_cast; rfl
  unfold pz
  convert h2 using 2
  · rw [e]; field_simp
  · rw [e, star_inv₀]; field_simp
  · rw [e]; field_simp
  · rw [e, star_inv₀]; field_simp

lemma pz_S {a : ℂ} (ha : pz a ∈ CK ρ) : pz (Complex.I * a) ∈ CK ρ := by
  have h1 := CK_cliff ha Sd_cl
  unfold pz at h1 ⊢
  rw [Sd_conj] at h1
  convert h1 using 2
  · simp
  · simp only [star_mul', Complex.star_def, Complex.conj_I]
    linear_combination (-(a * (starRingEnd ℂ) a)) * Complex.I_sq

lemma pz_H {a : ℂ} (h0 : 1 + a ≠ 0) (ha : pz a ∈ CK ρ) : pz ((1-a)/(1+a)) ∈ CK ρ := by
  have h1 := CK_cliff ha Hd_cl
  unfold pz at h1
  rw [Hd_conj] at h1
  have hn : 0 < Complex.normSq (1+a) := Complex.normSq_pos.mpr h0
  have h2 := CK_smul h1 (a := 2 * (Complex.normSq (1+a))⁻¹) (by positivity)
  rw [smul_smul, smul_mk] at h2
  have hs : star (1+a) ≠ 0 := star_ne_zero.mpr h0
  have e : ((2 * (Complex.normSq (1+a))⁻¹ : ℝ) : ℂ) * (1/2) = ((1+a) * star (1+a))⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj]; push_cast; ring
  have hs' : 1 + star a ≠ 0 := by simpa using hs
  unfold pz
  rw [e] at h2
  convert h2 using 2
  · simp only [star_add, star_one]; field_simp; ring
  · simp only [star_add, star_one, star_sub, star_div₀]; field_simp; ring
  · simp only [star_add, star_one]; field_simp; ring
  · simp only [star_add, star_one, star_sub, star_div₀]; field_simp; ring

/-- all pure states are in the closure -/
theorem all_pure {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x^2 + z^2 = 1) (h : sm x z ∈ CK ρ)
    (φ : Ket 1) (hφ : IsUnitKet φ) : proj φ ∈ CK ρ := by
  have hz1 : 0 < 1 + z := by linarith
  -- the starting ratio
  have ht : pz ((x/(1+z) : ℝ)) ∈ CK ρ := by
    have h1 := CK_smul h (inv_pos.mpr hz1)
    unfold sm at h1
    rw [smul_mk] at h1
    unfold pz
    convert h1 using 2
    · rw [← Complex.ofReal_mul, inv_mul_cancel₀ hz1.ne']; simp
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1; field_simp
    · rw [← Complex.ofReal_mul]; congr 1; field_simp
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      field_simp; nlinarith
  have hreal : ∀ r : ℝ, 0 < r → pz (r : ℂ) ∈ CK ρ := by
    refine all_pos {r : ℝ | pz (r:ℂ) ∈ CK ρ} (isClosed_closure.preimage (pz_cont.comp Complex.continuous_ofReal)) ?_ ?_ ?_ (x/(1+z)) ht (div_pos hx hz1) ?_
    · intro a ha b hb _ _
      show pz ((a*b : ℝ) : ℂ) ∈ CK ρ
      rw [Complex.ofReal_mul]; exact pz_mul ha hb
    · intro a ha h0
      show pz ((a⁻¹ : ℝ) : ℂ) ∈ CK ρ
      rw [Complex.ofReal_inv]; exact pz_inv (by exact_mod_cast h0.ne') ha
    · intro a ha h0 _
      have := pz_H (by exact_mod_cast (by linarith : (1:ℝ) + a ≠ 0)) ha
      show pz (((1 - a)/(1+a) : ℝ) : ℂ) ∈ CK ρ
      push_cast; exact this
    · rw [div_lt_one hz1]; nlinarith
  -- unit phases
  have hunit : ∀ u : ℂ, Complex.normSq u = 1 → pz u ∈ CK ρ := by
    intro u hu
    have h1 : pz 1 ∈ CK ρ := by have := hreal 1 one_pos; simpa using this
    have hpos : ∀ v : ℂ, Complex.normSq v = 1 → 0 < v.im → pz v⁻¹ ∈ CK ρ := by
      intro v hv him
      rw [Complex.normSq_apply] at hv
      have hre : 0 < 1 + v.re := by nlinarith [mul_pos him him]
      set t : ℝ := v.im / (1 + v.re) with ht
      have h2 := pz_S (hreal t (div_pos him hre))
      have hne : 1 + Complex.I * (t:ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have h3 := pz_H hne h2
      have hv0 : v ≠ 0 := by rintro rfl; simp at him
      have : (1 - Complex.I * (t:ℂ)) / (1 + Complex.I * (t:ℂ)) = v⁻¹ := by
        rw [div_eq_iff hne, eq_inv_mul_iff_mul_eq₀ hv0]
        have hre' : (1 + v.re) ≠ 0 := hre.ne'
        have ht2 : t * (1 + v.re) = v.im := by rw [ht]; field_simp
        apply Complex.ext
        · simp; nlinarith
        · simp
          have : v.re * t = v.im - t := by linarith
          nlinarith
      rwa [this] at h3
    rcases lt_trichotomy u.im 0 with h | h | h
    · have := hpos u⁻¹ (by rw [map_inv₀, hu, inv_one]) (by rw [Complex.inv_im, hu]; linarith)
      rwa [inv_inv] at this
    · rw [Complex.normSq_apply, h] at hu
      have : (u.re - 1) * (u.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · have : u = 1 := by apply Complex.ext <;> simp [h]; linarith
        rw [this]; exact h1
      · have : u = Complex.I * (Complex.I * 1) := by apply Complex.ext <;> simp [h]; linarith
        rw [this]; exact pz_S (pz_S h1)
    · have h2 := hpos u hu h
      have hu0 : u ≠ 0 := by rintro rfl; simp at h
      have := pz_inv (inv_ne_zero hu0) h2
      rwa [inv_inv] at this
  have hall : ∀ ζ : ℂ, ζ ≠ 0 → pz ζ ∈ CK ρ := by
    intro ζ h0
    have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
    have h1 := pz_mul (hreal _ hn) (hunit (ζ / ‖ζ‖) (by rw [Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real, norm_norm, div_self hn.ne']; norm_num))
    have : (‖ζ‖ : ℂ) * (ζ / ‖ζ‖) = ζ := by
      have : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rwa [this] at h1
  have hall' : ∀ ζ : ℂ, pz ζ ∈ CK ρ := by
    intro ζ
    have hc : IsClosed {ζ : ℂ | pz ζ ∈ CK ρ} := isClosed_closure.preimage pz_cont
    have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
    exact closure_minimal (fun ζ hζ => hall ζ hζ) hc (hd ζ)
  -- general vector
  have key : ∀ ψ : Ket 1, ψ x0 ≠ 0 → proj ψ ∈ CK ρ := by
    intro ψ h0
    have hn : 0 < Complex.normSq (ψ x0) := Complex.normSq_pos.mpr h0
    have h1 := CK_smul (hall' (ψ x1 / ψ x0)) hn
    unfold pz at h1
    rw [smul_mk] at h1
    have hs : star (ψ x0) ≠ 0 := star_ne_zero.mpr h0
    convert h1 using 1
    have e : ((Complex.normSq (ψ x0) : ℝ) : ℂ) = ψ x0 * star (ψ x0) := by rw [Complex.star_def, Complex.mul_conj]
    apply ext1
    · simp only [mk00, proj, Matrix.vecMulVec_apply, Pi.star_apply]; rw [e, mul_one]
    · simp only [mk01, proj, Matrix.vecMulVec_apply, Pi.star_apply]; rw [e, star_div₀]; field_simp
    · simp only [mk10, proj, Matrix.vecMulVec_apply, Pi.star_apply]; rw [e]; field_simp
    · simp only [mk11, proj, Matrix.vecMulVec_apply, Pi.star_apply]; rw [e, star_div₀]; field_simp
  by_cases h0 : φ x0 = 0
  · have h1 : φ x1 ≠ 0 := by
      intro h1
      unfold IsUnitKet at hφ
      rw [sum_f1, h0, h1] at hφ
      simp at hφ
    have h2 := key (pauliOp WX *ᵥ φ) (by simp [Matrix.mulVec, dotProduct, sum_f1, X_mk, h1])
    have h3 := CK_cliff h2 (HP_cliff HPx)
    rw [← proj_mulVec, Matrix.mulVec_mulVec, pauliOp_mul_self, Matrix.one_mulVec] at h3
    exact h3
  · exact key φ h0

lemma PAtr (φ : Ket 1) (h : star φ ⬝ᵥ φ = 1) : (proj φ).trace = 1 := by
  unfold proj; rw [Matrix.trace_vecMulVec, dotProduct_comm]; exact h

/-- fidelity form -/
theorem distill (φ : Ket 1) (hφ : IsUnitKet φ) (h : proj φ ∈ CK ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ τ : Mat 1, StabReach (tensorPowSigma ρ N) ⟨1, τ⟩ ∧ τ ≠ 0 ∧
      1 - ε ≤ ovl τ (proj φ) / τ.trace.re := by
  have hφ1 : star φ ⬝ᵥ φ = 1 := dot_self_one φ hφ
  have htr : (proj φ).trace = 1 := PAtr φ hφ1
  have hself : ovl (proj φ) (proj φ) = 1 := by rw [ovl_proj, hφ1]; simp
  have hco : Continuous fun τ : Mat 1 => ovl τ (proj φ) := by
    unfold ovl
    exact Complex.continuous_re.comp (Continuous.matrix_trace (continuous_id.matrix_mul continuous_const))
  have hct : Continuous fun τ : Mat 1 => τ.trace.re := Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
  have hcf : ContinuousAt (fun τ : Mat 1 => ovl τ (proj φ) / τ.trace.re) (proj φ) := by
    refine ContinuousAt.div hco.continuousAt hct.continuousAt ?_
    rw [htr]; simp
  have hval : ovl (proj φ) (proj φ) / (proj φ).trace.re = 1 := by rw [hself, htr]; simp
  have hev1 : ∀ᶠ τ in nhds (proj φ), 1 - ε < ovl τ (proj φ) / τ.trace.re := by
    refine hcf.eventually (lt_mem_nhds ?_)
    show 1 - ε < ovl (proj φ) (proj φ) / (proj φ).trace.re
    rw [hval]; linarith
  have hev2 : ∀ᶠ τ in nhds (proj φ), 0 < τ.trace.re := by
    refine hct.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < (proj φ).trace.re
    rw [htr]; simp
  obtain ⟨σ, ⟨h1, h2⟩, N, hN, c, hc, hr⟩ := mem_closure_iff_nhds.mp h _ (hev1.and hev2)
  refine ⟨N, hN, _, hr, ?_, ?_⟩
  · intro h0
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rcases smul_eq_zero.mp h0 with h3 | h3
    · exact hc' h3
    · rw [h3] at h2; simp at h2
  · have e1 : ovl ((c:ℂ) • σ) (proj φ) = c * ovl σ (proj φ) := by
      unfold ovl; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have e2 : ((c:ℂ) • σ).trace.re = c * σ.trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [e1, e2, mul_div_mul_left _ _ hc.ne']
    exact h1.le

end cone
end T3
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace T3
open W12TM2 CL CH T3R

/-- four times the Pauli expectation values (register order `B`, `A`) -/
def cf (b a : Fin 4) : ℤ :=
  if a = 0 then (if b = 0 then 4 else 0)
  else if a = 1 then (if b = 0 then -1 else if b = 2 then -1 else 1)
  else if a = 2 then (if b = 2 then 1 else -1)
  else (if b = 0 then 2 else 0)

def pp (a : Fin 4) : Mat 1 := pauliOp (fun _ => a)
def P2 (b a : Fin 4) : Mat (1+1) := tensorQ (pp b) (pp a)

lemma P2_entry (c d : Fin 4) (b a b' a' : Fin 1 → Bool) :
    P2 c d ((splitEquiv 1 1).symm (b, a)) ((splitEquiv 1 1).symm (b', a')) = pp c b b' * pp d a a' := tq_symm _ _ _ _ _ _

noncomputable def rho : Mat (1+1) := (1/16 : ℂ) • ∑ b : Fin 4, ∑ a : Fin 4, ((cf b a : ℤ) : ℂ) • P2 b a

lemma pp0 : pp 0 = mk 1 0 0 1 := by
  apply ext1 <;> simp [pp, pauliOp, tensorOp, pauli1, Matrix.one_apply, x0, x1]
lemma pp1 : pp 1 = mk 0 1 1 0 := X_mk
lemma pp2 : pp 2 = mk 0 (-Complex.I) Complex.I 0 := Y_mk
lemma pp3 : pp 3 = mk 1 0 0 (-1) := Z_mk

noncomputable def EE (b a b' a' : Fin 1 → Bool) : ℂ :=
  mk (mk 3 0 0 3 b b') (mk Complex.I Complex.I 1 (-1) b b') (mk (-Complex.I) 1 (-Complex.I) (-1) b b') (mk 1 0 0 1 b b') a a'

lemma lin_entry {ι : Type} (c : ℂ) (f : Fin 4 → Fin 4 → ℂ) (M : Fin 4 → Fin 4 → Matrix ι ι ℂ) (x y : ι) :
    (c • ∑ b : Fin 4, ∑ a : Fin 4, f b a • M b a) x y = c * ∑ b : Fin 4, ∑ a : Fin 4, f b a * M b a x y := by
  simp [Matrix.sum_apply]

lemma rho_entry (b a b' a' : Fin 1 → Bool) : rho ((splitEquiv 1 1).symm (b, a)) ((splitEquiv 1 1).symm (b', a')) = (1/8) * EE b a b' a' := by
  refine (lin_entry _ _ _ _ _).trans ?_
  refine (congrArg (fun t => (1/16 : ℂ) * t) (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    congrArg (fun t => ((cf c d : ℤ) : ℂ) * t) (P2_entry c d b a b' a'))).trans ?_
  simp only [Fin.sum_univ_four, pp0, pp1, pp2, pp3, smul_eq_mul]
  have hI := Complex.I_sq
  rcases f1_cases b with rfl | rfl <;> rcases f1_cases a with rfl | rfl <;> rcases f1_cases b' with rfl | rfl <;> rcases f1_cases a' with rfl | rfl <;>
    simp [cf, EE] <;> ring_nf <;> simp [hI] <;> ring

lemma EE_conj (b a b' a') : star (EE b a b' a') = EE b' a' b a := by
  rcases f1_cases b with rfl | rfl <;> rcases f1_cases a with rfl | rfl <;> rcases f1_cases b' with rfl | rfl <;> rcases f1_cases a' with rfl | rfl <;>
    simp [EE]

/-- vectors of the Gram decomposition -/
noncomputable def v1 : Ket (1+1) := fun x => mk 3 0 (-Complex.I) (-Complex.I) (splitEquiv 1 1 x).2 (splitEquiv 1 1 x).1
noncomputable def v2 : Ket (1+1) := fun x => mk 0 3 1 (-1) (splitEquiv 1 1 x).2 (splitEquiv 1 1 x).1
noncomputable def v3 : Ket (1+1) := fun x => mk 0 0 1 0 (splitEquiv 1 1 x).2 (splitEquiv 1 1 x).1
noncomputable def v4 : Ket (1+1) := fun x => mk 0 0 0 1 (splitEquiv 1 1 x).2 (splitEquiv 1 1 x).1

lemma rho_gram : rho = ((1/24 : ℝ) : ℂ) • (Matrix.vecMulVec v1 (star v1) + Matrix.vecMulVec v2 (star v2) + Matrix.vecMulVec v3 (star v3) + Matrix.vecMulVec v4 (star v4)) := by
  ext x y
  obtain ⟨⟨b, a⟩, rfl⟩ := (splitEquiv 1 1).symm.surjective x
  obtain ⟨⟨b', a'⟩, rfl⟩ := (splitEquiv 1 1).symm.surjective y
  rw [rho_entry]
  have hI := Complex.I_sq
  simp only [-Nat.reduceAdd, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, v1, v2, v3, v4, Equiv.apply_symm_apply, smul_eq_mul]
  rcases f1_cases b with rfl | rfl <;> rcases f1_cases a with rfl | rfl <;> rcases f1_cases b' with rfl | rfl <;> rcases f1_cases a' with rfl | rfl <;>
    simp [EE] <;> norm_num <;> ring_nf <;> simp [hI] <;> norm_num

lemma rho_psd : rho.PosSemidef := by
  rw [rho_gram]
  refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 1/24))
  exact (((Matrix.posSemidef_vecMulVec_self_star _).add (Matrix.posSemidef_vecMulVec_self_star _)).add (Matrix.posSemidef_vecMulVec_self_star _)).add (Matrix.posSemidef_vecMulVec_self_star _)

lemma P2_word (b a : Fin 4) : P2 b a = pauliOp (joinW (fun _ : Fin 1 => b) (fun _ : Fin 1 => a)) := tensorQ_pauliOp _ _

lemma joinW_inj {b a b' a' : Fin 4} (h : joinW (fun _ : Fin 1 => b) (fun _ : Fin 1 => a) = joinW (fun _ : Fin 1 => b') (fun _ : Fin 1 => a')) : b = b' ∧ a = a' := by
  have h1 := congrFun h (Fin.castAdd 1 0)
  have h2 := congrFun h (Fin.natAdd 1 0)
  simp only [joinW, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr] at h1 h2
  exact ⟨h1, h2⟩

lemma tr_P2 (b a b' a' : Fin 4) : (P2 b a * P2 b' a').trace = if b = b' ∧ a = a' then 4 else 0 := by
  rw [P2_word, P2_word, trace_pauliOp_mul]
  by_cases h : b = b' ∧ a = a'
  · obtain ⟨rfl, rfl⟩ := h; simp; norm_num
  · rw [if_neg h, if_neg (fun h' => h (joinW_inj h'))]

lemma tr_rho (b a : Fin 4) : (rho * P2 b a).trace = ((cf b a : ℤ) : ℂ) / 4 := by
  unfold rho
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, tr_P2, smul_eq_mul]
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · simp; ring
  · intro c _ hc; simp [hc]
  · simp
  · intro c _ hc; simp [hc]
  · simp

lemma rho_density : IsDensity rho := by
  refine ⟨rho_psd, ?_⟩
  have h := tr_rho 0 0
  have : P2 0 0 = 1 := by
    rw [P2_word]
    have : joinW (fun _ : Fin 1 => (0 : Fin 4)) (fun _ : Fin 1 => (0 : Fin 4)) = 0 := by
      funext q; refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;> simp [joinW]
    rw [this, pauliOp_zero]
  rw [this, Matrix.mul_one] at h
  rw [h]; simp [cf]

/-! the combinatorial check -/
def pz' (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0
def sB (s : Bool) : ℕ := if s then 2 else 0
def noncom (a b : Fin 4) : Bool := decide (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b)
def com (b a b' a' : Fin 4) : Bool := (noncom b b') == (noncom a a')
def fz (b a : Fin 4) (k : ℕ) : ℤ := pz' k * cf b a
def phz (b a b' a' : Fin 4) : ℕ := ph b b' + ph a a'

lemma check : ∀ gb ga : Fin 4, (gb ≠ 0 ∨ ga ≠ 0) → ∀ xb xa : Fin 4, com gb ga xb xa = true → ∀ zb za : Fin 4, com gb ga zb za = true → com xb xa zb za = false →
    ∀ sg sx sz : Bool, ∀ e : Bool,
    0 ≤ 4 + fz gb ga (sB sg) + fz xb xa (sB sx) + fz (mw gb xb) (mw ga xa) (sB sg + sB sx + phz gb ga xb xa)
      + (if e then 1 else -1) * (fz (mw xb zb) (mw xa za) (1 + sB sx + sB sz + phz xb xa zb za)
        + fz (mw gb (mw xb zb)) (mw ga (mw xa za)) (sB sg + (1 + sB sx + sB sz + phz xb xa zb za) + phz gb ga (mw xb zb) (mw xa za)))
      - fz zb za (sB sz) - fz (mw gb zb) (mw ga za) (sB sg + sB sz + phz gb ga zb za) := by
  decide +kernel

end T3
end

section
set_option autoImplicit false
set_option linter.all false

open scoped Kronecker ComplexOrder
open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace T3
open W12TM2 CL CH T3R

lemma pp_mul (a b : Fin 4) : pp a * pp b = (Complex.I ^ (ph a b)) • pp (mw a b) := by
  unfold pp
  rw [pauliOp_mul_pauliOp, ← I_pow_mod]
  simp

lemma P2_mul (b a b' a' : Fin 4) : P2 b a * P2 b' a' = (Complex.I ^ (phz b a b' a')) • P2 (mw b b') (mw a a') := by
  unfold P2
  rw [tensorQ_mul, pp_mul, pp_mul, tensorQ_smul_left, tensorQ_smul_right, smul_smul, ← pow_add]; rfl

lemma rep_mul (b a b' a' : Fin 4) (k k' : ℕ) : ((Complex.I ^ k) • P2 b a) * ((Complex.I ^ k') • P2 b' a') =
    (Complex.I ^ (k + k' + phz b a b' a')) • P2 (mw b b') (mw a a') := by
  rw [smul_mul_smul_comm, P2_mul, smul_smul, ← pow_add, ← pow_add]

lemma pp_sgn (a b : Fin 4) : pp a * pp b = (if noncom a b then (-1:ℂ) else 1) • (pp b * pp a) := by
  unfold pp
  rw [pauliOp_sgn]
  congr 1
  simp only [Finset.univ_unique, Finset.prod_singleton, sgn, noncom]
  by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> by_cases h3 : a = b <;> simp [h1, h2, h3]

lemma P2_com (b a b' a' : Fin 4) : P2 b a * P2 b' a' = (if com b a b' a' then (1:ℂ) else -1) • (P2 b' a' * P2 b a) := by
  unfold P2
  rw [tensorQ_mul, tensorQ_mul, pp_sgn b b', pp_sgn a a', tensorQ_smul_left, tensorQ_smul_right, smul_smul]
  congr 1
  unfold com
  cases noncom b b' <;> cases noncom a a' <;> simp

lemma P2_ne (b a b' a' : Fin 4) : P2 b a * P2 b' a' ≠ 0 := by
  intro h
  have h1 : P2 b a * (P2 b' a' * P2 b' a') = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [P2_word b' a', pauliOp_mul_self, Matrix.mul_one, P2_word] at h1
  exact pauliOp_ne_zero _ h1

lemma com_of {b a b' a' : Fin 4} {s s' : ℕ} (h : ((Complex.I ^ s) • P2 b a) * ((Complex.I ^ s') • P2 b' a') = ((Complex.I ^ s') • P2 b' a') * ((Complex.I ^ s) • P2 b a)) :
    com b a b' a' = true := by
  by_contra hc
  rw [Bool.not_eq_true] at hc
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Complex.I ^ s')] at h
  have h1 := smul_right_injective _ (mul_ne_zero (pow_ne_zero s Complex.I_ne_zero) (pow_ne_zero s' Complex.I_ne_zero)) h
  have h2 := P2_com b a b' a'
  rw [hc, h1] at h2
  simp only [Bool.false_eq_true, if_false, neg_smul, one_smul] at h2
  have h3 : (2:ℂ) • (P2 b' a' * P2 b a) = 0 := by rw [two_smul]; nth_rw 1 [h2]; exact neg_add_cancel _
  exact P2_ne _ _ _ _ ((smul_eq_zero.mp h3).resolve_left (by norm_num))

lemma noncom_of {b a b' a' : Fin 4} {s s' : ℕ} (h : ((Complex.I ^ s) • P2 b a) * ((Complex.I ^ s') • P2 b' a') = -(((Complex.I ^ s') • P2 b' a') * ((Complex.I ^ s) • P2 b a))) :
    com b a b' a' = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Complex.I ^ s'), ← smul_neg] at h
  have h1 := smul_right_injective _ (mul_ne_zero (pow_ne_zero s Complex.I_ne_zero) (pow_ne_zero s' Complex.I_ne_zero)) h
  have h2 := P2_com b a b' a'
  rw [hc, h1] at h2
  simp only [if_true, one_smul] at h2
  have h3 : (2:ℂ) • (P2 b' a' * P2 b a) = 0 := by rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel _
  exact P2_ne _ _ _ _ ((smul_eq_zero.mp h3).resolve_left (by norm_num))

lemma HP_rep {g : Mat (1+1)} (h : HP g) : ∃ (b a : Fin 4) (s : Bool), (b ≠ 0 ∨ a ≠ 0) ∧ g = (Complex.I ^ sB s) • P2 b a := by
  obtain ⟨W, s, hW, hs, rfl⟩ := h
  have hjw : W = joinW (fun _ : Fin 1 => W (Fin.castAdd 1 0)) (fun _ : Fin 1 => W (Fin.natAdd 1 0)) := by
    conv_lhs => rw [joinW_split W]
    congr 1 <;> (funext i; rw [Subsingleton.elim i 0])
  have hne : W (Fin.castAdd 1 0) ≠ 0 ∨ W (Fin.natAdd 1 0) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hW
    rw [hjw, hc.1, hc.2]
    funext q; refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;> simp [joinW]
  rcases hs with rfl | rfl
  · exact ⟨_, _, false, hne, by rw [P2_word, ← hjw]; simp [sB]⟩
  · exact ⟨_, _, true, hne, by rw [P2_word, ← hjw]; simp [sB, Complex.I_sq]⟩

lemma ev (b a : Fin 4) (k : ℕ) : ovl rho ((Complex.I ^ k) • P2 b a) = (fz b a k : ℝ) / 4 := by
  unfold ovl
  rw [Matrix.mul_smul, Matrix.trace_smul, tr_rho, smul_eq_mul, W12TM2.I_pow_mod k]
  unfold fz pz'
  have h4 : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hc : ((cf b a : ℤ) : ℂ) / 4 = (((cf b a : ℝ) / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  interval_cases h : k % 4
  · simp
  · simp
  · rw [Complex.I_sq]; simp; ring
  · have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [this]; simp

lemma HP_conj {n : ℕ} {V g : Mat n} (hV : IsClifford V) (hg : HP g) : HP (V * g * star V) := by
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV.1
  have hVV' : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV.1
  obtain ⟨r, hr, e1, _⟩ := exists_anti2 hg hg
  have hmulc : ∀ A B : Mat n, V * (A * B) * star V = (V * A * star V) * (V * B * star V) := by
    intro A B
    calc V * (A * B) * star V = V * A * (1 : Mat n) * B * star V := by simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← hVV]; simp only [Matrix.mul_assoc]
  refine HP_anti_ne (h := V * r * star V) (hV.2 _ hg.mem) ?_ ?_ ?_
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hg.herm, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]
  · rw [← hmulc, hr.sq, Matrix.mul_one, hVV']
  · rw [← hmulc, ← hmulc, e1, Matrix.mul_neg, Matrix.neg_mul]

lemma nbr_mk (k : ℕ) : proj (nbr (e0 : Ket 1) WX k) = (1/2 : ℂ) • mk 1 (star (Complex.I ^ k)) (Complex.I ^ k) 1 := by
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1/2 := cstar_c
  have hv : ∀ x, nbr (e0 : Ket 1) WX k x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x 0 then Complex.I ^ k else 1) := by
    intro x
    rcases f1_cases x with rfl | rfl
    · rw [nbr_x0]; simp [x0]
    · simp [nbr, e0_x1, e1_x1, x1]
  have h2 := I_pow_star_mul k
  apply ext1 <;> simp only [proj, Matrix.vecMulVec_apply, Pi.star_apply, hv, Matrix.smul_apply, mk00, mk01, mk10, mk11, smul_eq_mul, star_mul'] <;> simp only [x0, x1, if_true, Bool.false_eq_true, if_false, star_one]
  · linear_combination h1
  · linear_combination (star (Complex.I ^ k)) * h1
  · linear_combination (Complex.I ^ k) * h1
  · linear_combination (Complex.I ^ k * star (Complex.I ^ k)) * h1 + (1/2) * h2

/-- code-space form of the witness -/
lemma witness_form (k : ℕ) (hk : k = 1 ∨ k = 3) :
    proj (nbr (e0 : Ket 1) WX 0) + proj (nbr (e0 : Ket 1) WX k) - proj (e0 : Ket 1) =
      (1/2 : ℂ) • (1 + pp 1 + (if k = 1 then (1:ℂ) else -1) • (Complex.I • (pp 1 * pp 3)) - pp 3) := by
  have h1 : (1 : Mat 1) = mk 1 0 0 1 := by apply ext1 <;> simp [Matrix.one_apply, x0_ne_x1, Ne.symm x0_ne_x1]
  have he : proj (e0 : Ket 1) = mk 1 0 0 0 := by
    apply ext1 <;> simp [proj, Matrix.vecMulVec_apply, e0_x0, e0_x1]
  have hI := Complex.I_sq
  rw [nbr_mk, nbr_mk, he, pp1, pp3, h1, mul_mk]
  rcases hk with rfl | rfl <;> apply ext1 <;> simp [pow_succ] <;> ring_nf <;> simp <;> ring

set_option maxHeartbeats 2000000 in
theorem not_detected : ¬ TriangleDetected rho := by
  rintro ⟨ψ₁, ψ₂, ψ₃, hT, hdet⟩
  obtain ⟨U, hU, k, hk, h0, h1, h2⟩ := normal_form (n := 1) _ ((NNtrip_iff ψ₁ ψ₂ ψ₃).mp hT)
  replace hk : k = 1 ∨ k = 3 := hk.imp And.left And.left
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU.1
  set V : Mat (1+1) := star U with hV
  have hVc : IsClifford V := clifford_star hU
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVc.1
  have hVV' : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hVc.1
  have back : ∀ (a b : Ket (1+1)), proj (U *ᵥ a) = proj b → proj a = V * proj b * star V := by
    intro a b h
    rw [← h, ← proj_mulVec, Matrix.mulVec_mulVec, hV, hUU, Matrix.one_mulVec]
  have hmulc : ∀ A B : Mat (1+1), V * (A * B) * star V = (V * A * star V) * (V * B * star V) := by
    intro A B
    calc V * (A * B) * star V = V * A * (1 : Mat (1+1)) * B * star V := by simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
      _ = _ := by rw [← hVV]; simp only [Matrix.mul_assoc]
  set G0 : Mat (1+1) := tensorQ (pp 3) 1 with hG0
  have hG0P : HP G0 := by
    refine ⟨joinW (fun _ => 3) 0, 1, ?_, Or.inl rfl, ?_⟩
    · intro h
      have := congrFun h (Fin.castAdd 1 0)
      simp only [joinW, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl] at this
      exact absurd this (by decide)
    · rw [one_smul, ← tensorQ_pauliOp, pauliOp_zero]; rfl
  have hX0 : tensorQ (1 : Mat 1) (pp 1) = Xl 1 := rfl
  have hZ0 : tensorQ (1 : Mat 1) (pp 3) = Zl 1 := rfl
  set g := V * G0 * star V with hg
  set X' := V * Xl 1 * star V with hX
  set Z' := V * Zl 1 * star V with hZ
  have cgX : g * X' = X' * g := by
    rw [hg, hX, ← hmulc, ← hmulc, hG0, ← hX0, tensorQ_mul, tensorQ_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have cgZ : g * Z' = Z' * g := by
    rw [hg, hZ, ← hmulc, ← hmulc, hG0, ← hZ0, tensorQ_mul, tensorQ_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have cXZ : X' * Z' = -(Z' * X') := by
    rw [hX, hZ, ← hmulc, ← hmulc, XZ_anti, Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨gb, ga, sg, hgne, eg⟩ := HP_rep (HP_conj hVc hG0P)
  obtain ⟨xb, xa, sx, _, ex⟩ := HP_rep (HP_conj hVc (Xl_HP (n := 1)))
  obtain ⟨zb, za, sz, _, ez⟩ := HP_rep (HP_conj hVc (Zl_HP (n := 1)))
  change g = _ at eg
  change X' = _ at ex
  change Z' = _ at ez
  set ε : ℂ := if k = 1 then 1 else -1 with hε
  have hW : proj ψ₂ + proj ψ₃ - proj ψ₁ = (1/4 : ℂ) • (1 + g + X' + g * X' + ε • (Complex.I • (X' * Z') + g * (Complex.I • (X' * Z'))) - Z' - g * Z') := by
    rw [back _ _ h0, back _ _ h1, back _ _ h2, proj_tensorV, proj_tensorV, proj_tensorV]
    have e1 : V * tensorQ (proj (e0 : Ket 1)) (proj (nbr (e0 : Ket 1) WX 0)) * star V + V * tensorQ (proj (e0 : Ket 1)) (proj (nbr (e0 : Ket 1) WX k)) * star V - V * tensorQ (proj (e0 : Ket 1)) (proj (e0 : Ket 1)) * star V =
        V * tensorQ (proj (e0 : Ket 1)) (proj (nbr (e0 : Ket 1) WX 0) + proj (nbr (e0 : Ket 1) WX k) - proj (e0 : Ket 1)) * star V := by
      rw [tensorQ_sub_right, tensorQ_add_right, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    rw [e1, witness_form k hk, projE0]
    have hA : tensorQ (1 : Mat 1) (1 + pp 1 + ε • (Complex.I • (pp 1 * pp 3)) - pp 3) = 1 + Xl 1 + ε • (Complex.I • (Xl 1 * Zl 1)) - Zl 1 := by
      rw [tensorQ_sub_right, tensorQ_add_right, tensorQ_add_right, tensorQ_smul_right, tensorQ_smul_right, tensorQ_one, hX0, hZ0]
      congr 4
      rw [← hX0, ← hZ0, tensorQ_mul, Matrix.one_mul]
    have hB : tensorQ (((1/2 : ℂ)) • (1 + pauliOp WZ)) (((1/2 : ℂ)) • (1 + pp 1 + ε • (Complex.I • (pp 1 * pp 3)) - pp 3)) =
        (1/4 : ℂ) • ((1 + G0) * (1 + Xl 1 + ε • (Complex.I • (Xl 1 * Zl 1)) - Zl 1)) := by
      rw [tensorQ_smul_left, tensorQ_smul_right, smul_smul, ← hA]
      have : (1 : Mat (1+1)) + G0 = tensorQ (1 + pauliOp WZ) 1 := by rw [tensorQ_add_left, tensorQ_one]; rfl
      rw [this, tensorQ_mul, Matrix.mul_one, Matrix.one_mul]; norm_num
    rw [hB, Matrix.mul_smul, Matrix.smul_mul, hmulc]
    refine congrArg (fun M : Mat (1+1) => (1/4 : ℂ) • M) ?_
    have c1 : V * (1 + G0) * star V = 1 + g := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV']
    have c2 : V * (1 + Xl 1 + ε • (Complex.I • (Xl 1 * Zl 1)) - Zl 1) * star V = 1 + X' + ε • (Complex.I • (X' * Z')) - Z' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV', Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hmulc]
    rw [c1, c2]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, smul_add]
    abel
  have hY : Complex.I • (X' * Z') = (Complex.I ^ (1 + sB sx + sB sz + phz xb xa zb za)) • P2 (mw xb zb) (mw xa za) := by
    rw [ex, ez, rep_mul, smul_smul, ← pow_succ']; congr 2; ring
  have h1P : (1 : Mat (1+1)) = (Complex.I ^ 0) • P2 0 0 := by
    have : P2 0 0 = 1 := by
      rw [P2_word]
      have : joinW (fun _ : Fin 1 => (0 : Fin 4)) (fun _ : Fin 1 => (0 : Fin 4)) = 0 := by
        funext q; refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;> simp [joinW]
      rw [this, pauliOp_zero]
    rw [this]; simp
  have ladd : ∀ A B : Mat (1+1), ovl rho (A + B) = ovl rho A + ovl rho B := fun A B => by simp [ovl, Matrix.mul_add]
  have lsub : ∀ A B : Mat (1+1), ovl rho (A - B) = ovl rho A - ovl rho B := fun A B => by simp [ovl, Matrix.mul_sub]
  have lsm : ∀ (r : ℝ) (A : Mat (1+1)), ovl rho ((r:ℂ) • A) = r * ovl rho A := fun r A => by
    unfold ovl; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hεr : ε = (((if k = 1 then 1 else -1 : ℤ) : ℝ) : ℂ) := by rw [hε]; split_ifs <;> simp
  have h14 : (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) := by push_cast; rfl
  have hfin : ovl rho (proj ψ₂ + proj ψ₃ - proj ψ₁) < 0 := by rw [lsub, ladd]; linarith
  rw [hW, h14, lsm, lsub, lsub, ladd, ladd, ladd, ladd, hεr, lsm, ladd, hY] at hfin
  rw [eg, ex, ez] at hfin
  rw [eg, ex] at cgX
  rw [eg, ez] at cgZ
  rw [h1P, rep_mul, rep_mul, rep_mul, ev, ev, ev, ev, ev, ev, ev, ev] at hfin
  rw [ex, ez] at cXZ
  have hck := check gb ga hgne xb xa (com_of cgX) zb za (com_of cgZ) (noncom_of cXZ) sg sx sz (decide (k = 1))
  have hck' : ((0:ℤ):ℝ) ≤ _ := Int.cast_le.mpr hck
  have h00 : (fz 0 0 0 : ℝ) = 4 := by simp [fz, pz', cf]
  rw [h00] at hfin
  simp only [decide_eq_true_eq] at hck'
  push_cast at hck' hfin
  linarith

/-! two copies give a magic state -/
noncomputable def ws : Ket (1+1) := pauliOp (joinW (fun _ : Fin 1 => (0 : Fin 4)) (fun _ : Fin 1 => (2 : Fin 4))) *ᵥ Phi 1

lemma ws_stab : IsStabilizerState ws := pauli_image_stab _ Phi_stab _

lemma ws_entry (p q : Fin 1 → Bool) : ws ((splitEquiv 1 1).symm (p, q)) = sn 1 * mk 0 (-Complex.I) Complex.I 0 q p := by
  unfold ws
  rw [← tensorQ_pauliOp]
  have h : (tensorQ (pp 0) (pp 2) *ᵥ Phi 1) ((splitEquiv 1 1).symm (p, q)) = ∑ r, Phi 1 r * tensorQ (pp 0) (pp 2) ((splitEquiv 1 1).symm (p, q)) r := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  refine h.trans ?_
  rw [sum_Phi]
  congr 1
  have h2 : ∀ a, tensorQ (pp 0) (pp 2) ((splitEquiv 1 1).symm (p, q)) ((splitEquiv 1 1).symm (a, a)) = pp 0 p a * pp 2 q a := fun a => tq_symm _ _ _ _ _ _
  rw [Finset.sum_congr rfl fun a _ => h2 a, sum_f1, pp0, pp2]
  rcases f1_cases p with rfl | rfl <;> rcases f1_cases q with rfl | rfl <;> simp

lemma base_reach : StabReach (tensorPowSigma rho 2) ⟨1, ((1/2 : ℝ) : ℂ) • dg (ptraceRight (tensorQ (1 : Mat (1+1)) (proj ws) * pm (rg 1 1 1) (tensorQ rho rho) * tensorQ (1 : Mat (1+1)) (proj ws)))⟩ := by
  have r1 : StabReach (tensorPowSigma rho 2) ⟨(1+1)+(1+1), tensorQ rho rho⟩ := reach_left (pow_one_reach' rho) rho
  exact r1.trans ((perm_reach (rg 1 1 1) _).trans (((proj_reach ws_stab _).tail (StabStep.discard _)).trans (dg_reach _)))

lemma base_val : dg (ptraceRight (tensorQ (1 : Mat (1+1)) (proj ws) * pm (rg 1 1 1) (tensorQ rho rho) * tensorQ (1 : Mat (1+1)) (proj ws))) =
    ((1/64 : ℝ) : ℂ) • mk 9 (-2*Complex.I) (2*Complex.I) 1 := by
  have hsn : sn 1 * sn 1 = 1/2 := by rw [sn_sq]; norm_num
  have hent : ∀ i i' : Fin 1 → Bool, dg (ptraceRight (tensorQ (1 : Mat (1+1)) (proj ws) * pm (rg 1 1 1) (tensorQ rho rho) * tensorQ (1 : Mat (1+1)) (proj ws))) i i' =
      ∑ q1, ∑ q2, (sn 1 * mk 0 (-Complex.I) Complex.I 0 q2 q1) * ∑ p1, ∑ p2, star (sn 1 * mk 0 (-Complex.I) Complex.I 0 p2 p1) * (((1/8) * EE p1 i q1 i') * ((1/8) * EE p2 i q2 i')) := by
    intro i i'
    unfold dg
    rw [sandwich _ (dot_self_one _ ws_stab.1), sum_split]
    refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
    rw [ws_entry, sum_split]
    congr 1
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    rw [ws_entry]
    congr 1
    simp only [pm, Matrix.submatrix_apply, rg_comp, tq_symm]
    rw [rho_entry, rho_entry]
  have hI := Complex.I_sq
  apply ext1 <;> rw [hent] <;> simp only [sum_f1, star_mul', sn_star, Matrix.smul_apply, mk00, mk01, mk10, mk11, EE, smul_eq_mul] <;> simp <;> ring_nf
  all_goals simp only [show sn 1 ^ 2 = 1/2 by rw [pow_two, hsn], hI]
  all_goals ring_nf
  all_goals try simp only [hI, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, hI]; ring, show Complex.I ^ 4 = 1 by rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, hI]; norm_num]
  all_goals ring_nf

lemma base_mem : sm (2/5) (4/5) ∈ CK rho := by
  have h1 : ((1/2 : ℝ) : ℂ) • (((1/64 : ℝ) : ℂ) • mk 9 (-2*Complex.I) (2*Complex.I) 1) ∈ RR rho := by
    refine ⟨2, by norm_num, 1, one_pos, ?_⟩
    rw [Complex.ofReal_one, one_smul, ← base_val]
    exact base_reach
  have h2 := RR_smul h1 (a := 128/5) (by norm_num)
  have h3 := RR_cliff h2 (clifford_star Sd_cl)
  have h4 : ((128/5 : ℝ) : ℂ) • (((1/2 : ℝ) : ℂ) • (((1/64 : ℝ) : ℂ) • mk 9 (-2*Complex.I) (2*Complex.I) 1)) = Sd * sm (2/5) (4/5) * star Sd := by
    unfold sm
    rw [Sd_conj, smul_mk, smul_mk, smul_mk]
    congr 1 <;> (push_cast; ring)
  have hSS : star Sd * Sd = 1 := Matrix.mem_unitaryGroup_iff'.mp Sd_cl.1
  have h5 : star Sd * (Sd * sm (2/5) (4/5) * star Sd) * star (star Sd) = sm (2/5) (4/5) := by
    rw [star_star]
    calc _ = (star Sd * Sd) * sm (2/5) (4/5) * (star Sd * Sd) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSS, Matrix.one_mul, Matrix.mul_one]
  rw [h4, h5] at h3
  exact subset_closure h3

theorem theorem3 : ∃ ρ : Mat 2, IsDensity ρ ∧ ¬ Convertible ρ ∧
      ∀ φ : Ket 1, IsUnitKet φ → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ τ : Mat 1, StabReach (tensorPowSigma ρ N) ⟨1, τ⟩ ∧ τ ≠ 0 ∧
          1 - ε ≤ ovl τ (proj φ) / τ.trace.re := by
  refine ⟨rho, rho_density, fun h => not_detected ((TriangleMagic.theorem_2 (by norm_num) _ rho_density).mp h), fun φ hφ ε hε => ?_⟩
  obtain ⟨x, z, hx, hz, hxz, hm⟩ := pure_magic rho_psd (2/5) (4/5) (by norm_num) (by norm_num) (by norm_num) base_mem
  exact distill φ hφ (all_pure hx hz hxz hm φ hφ) ε hε

end T3
end

open scoped Kronecker ComplexOrder
open QThermalClassical.Supplement TriangleMagic

theorem solution :
    ∃ ρ : Mat 2, IsDensity ρ ∧ ¬ Convertible ρ ∧
      ∀ φ : Ket 1, IsUnitKet φ → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, 1 ≤ N ∧ ∃ τ : Mat 1, StabReach (tensorPowSigma ρ N) ⟨1, τ⟩ ∧ τ ≠ 0 ∧
          1 - ε ≤ ovl τ (proj φ) / τ.trace.re :=
  T3.theorem3
