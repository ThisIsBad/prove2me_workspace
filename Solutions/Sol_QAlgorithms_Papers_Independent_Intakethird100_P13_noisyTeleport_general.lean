import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

set_option linter.all false

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

lemma tp0 : teleportationPauli 0 = 1 := rfl
lemma tp1 : teleportationPauli 1 = pauliX := rfl
lemma tp2 : teleportationPauli 2 = pauliY := rfl
lemma tp3 : teleportationPauli 3 = pauliZ := rfl

lemma f4 {motive : Fin 4 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) :
    ∀ k, motive k := by
  intro k; fin_cases k
  exacts [h0, h1, h2, h3]

lemma f3 {motive : Fin 3 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) :
    ∀ k, motive k := by
  intro k; fin_cases k
  exacts [h0, h1, h2]

@[simp] lemma lK_00 : labelKroneckerDelta 0 0 = 1 := if_pos rfl
@[simp] lemma lK_01 : labelKroneckerDelta 0 1 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_02 : labelKroneckerDelta 0 2 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_03 : labelKroneckerDelta 0 3 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_10 : labelKroneckerDelta 1 0 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_11 : labelKroneckerDelta 1 1 = 1 := if_pos rfl
@[simp] lemma lK_12 : labelKroneckerDelta 1 2 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_13 : labelKroneckerDelta 1 3 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_20 : labelKroneckerDelta 2 0 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_21 : labelKroneckerDelta 2 1 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_22 : labelKroneckerDelta 2 2 = 1 := if_pos rfl
@[simp] lemma lK_23 : labelKroneckerDelta 2 3 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_30 : labelKroneckerDelta 3 0 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_31 : labelKroneckerDelta 3 1 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_32 : labelKroneckerDelta 3 2 = 0 := if_neg (Fin.ne_of_val_ne (by norm_num))
@[simp] lemma lK_33 : labelKroneckerDelta 3 3 = 1 := if_pos rfl

/-- sign of Bell outcome `k` against Alice's Pauli `j` (including the transpose sign) -/
def sgE : Fin 4 → Fin 4 → ℝ :=
  ![![1,1,-1,1], ![1,1,1,-1], ![1,-1,-1,-1], ![1,-1,1,1]]
/-- Pauli commutation character -/
def sgC : Fin 4 → Fin 4 → ℝ :=
  ![![1,1,1,1], ![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]]

@[simp] lemma sgE_00 : sgE 0 0 = 1 := rfl
@[simp] lemma sgE_01 : sgE 0 1 = 1 := rfl
@[simp] lemma sgE_02 : sgE 0 2 = -1 := rfl
@[simp] lemma sgE_03 : sgE 0 3 = 1 := rfl
@[simp] lemma sgE_10 : sgE 1 0 = 1 := rfl
@[simp] lemma sgE_11 : sgE 1 1 = 1 := rfl
@[simp] lemma sgE_12 : sgE 1 2 = 1 := rfl
@[simp] lemma sgE_13 : sgE 1 3 = -1 := rfl
@[simp] lemma sgE_20 : sgE 2 0 = 1 := rfl
@[simp] lemma sgE_21 : sgE 2 1 = -1 := rfl
@[simp] lemma sgE_22 : sgE 2 2 = -1 := rfl
@[simp] lemma sgE_23 : sgE 2 3 = -1 := rfl
@[simp] lemma sgE_30 : sgE 3 0 = 1 := rfl
@[simp] lemma sgE_31 : sgE 3 1 = -1 := rfl
@[simp] lemma sgE_32 : sgE 3 2 = 1 := rfl
@[simp] lemma sgE_33 : sgE 3 3 = 1 := rfl
@[simp] lemma sgC_00 : sgC 0 0 = 1 := rfl
@[simp] lemma sgC_01 : sgC 0 1 = 1 := rfl
@[simp] lemma sgC_02 : sgC 0 2 = 1 := rfl
@[simp] lemma sgC_03 : sgC 0 3 = 1 := rfl
@[simp] lemma sgC_10 : sgC 1 0 = 1 := rfl
@[simp] lemma sgC_11 : sgC 1 1 = 1 := rfl
@[simp] lemma sgC_12 : sgC 1 2 = -1 := rfl
@[simp] lemma sgC_13 : sgC 1 3 = -1 := rfl
@[simp] lemma sgC_20 : sgC 2 0 = 1 := rfl
@[simp] lemma sgC_21 : sgC 2 1 = -1 := rfl
@[simp] lemma sgC_22 : sgC 2 2 = 1 := rfl
@[simp] lemma sgC_23 : sgC 2 3 = -1 := rfl
@[simp] lemma sgC_30 : sgC 3 0 = 1 := rfl
@[simp] lemma sgC_31 : sgC 3 1 = -1 := rfl
@[simp] lemma sgC_32 : sgC 3 2 = -1 := rfl
@[simp] lemma sgC_33 : sgC 3 3 = 1 := rfl
@[simp] lemma fs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
@[simp] lemma fs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
@[simp] lemma fs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl

lemma sC_eq (p : Fin 4 → Fin 4 → ℝ) (i : Fin 3) (j : Fin 4) :
    sCoordinate p i j = (1/4 : ℝ) * ∑ k, ∑ l, sgE k j * sgC i.succ l * p l k := by
  unfold sCoordinate
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  cases k using f4 <;> cases l using f4 <;> cases i using f3 <;> cases j using f4 <;>
    norm_num

def bobPart (tau : ResourceOp) (j : Fin 4) : QubitOp :=
  fun b b2 => ∑ a : Bool, ∑ a2 : Bool, teleportationPauli j a2 a * tau (a,b) (a2,b2)

lemma sq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1/2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma branch_eq (tau : ResourceOp) (k : Fin 4) (rho : QubitOp) :
    qubitBellBranch tau k rho =
      ∑ j, ((1/4 : ℂ) * sgE k j * (teleportationPauli j * rho).trace) • bobPart tau j := by
  ext b b2
  have h : qubitBellBranch tau k rho b b2 = (1/2 : ℂ) * ∑ c : Bool, ∑ a : Bool, ∑ d : Bool, ∑ a2 : Bool,
    conj (teleportationPauli k a c) * rho c d * tau (a,b) (a2,b2) * teleportationPauli k a2 d := by
    rw [← sq2]
    simp only [qubitBellBranch, teleportationBellAmplitude, Finset.mul_sum, map_mul, map_inv₀,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, bobPart, Fin.sum_univ_four, Fintype.sum_bool,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, smul_eq_mul, tp0, tp1, tp2, tp3]
  cases k using f4 <;>
  · simp [tp0, tp1, tp2, tp3, pauliX, pauliY, pauliZ, Matrix.one_apply]
    ring_nf
    try simp only [Complex.I_sq]
    try ring_nf

lemma conj_eq (l : Fin 4) (R : QubitOp) :
    teleportationPauli l * R * (teleportationPauli l)ᴴ =
      ∑ i, ((1/2 : ℂ) * sgC i l * (teleportationPauli i * R).trace) • teleportationPauli i := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four, Fintype.sum_bool,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, smul_eq_mul, tp0, tp1, tp2, tp3,
    Matrix.conjTranspose_apply]
  cases l using f4 <;> cases a <;> cases b <;>
  · simp [tp0, tp1, tp2, tp3, pauliX, pauliY, pauliZ, Matrix.one_apply]
    ring_nf
    try simp only [Complex.I_sq]
    try ring_nf

def cT (tau : ResourceOp) (j i : Fin 4) : ℂ :=
  (Matrix.kronecker (teleportationPauli j) (teleportationPauli i) * tau).trace

lemma cT_eq (tau : ResourceOp) (j i : Fin 4) :
    (teleportationPauli i * bobPart tau j).trace = cT tau j i := by
  simp only [cT, bobPart, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring

lemma tp_herm (i : Fin 4) : (teleportationPauli i)ᴴ = teleportationPauli i := by
  ext a b
  cases i using f4 <;> cases a <;> cases b <;>
    simp [tp0, tp1, tp2, tp3, pauliX, pauliY, pauliZ, Matrix.one_apply]

lemma cT_real (tau : ResourceOp) (h : tau.IsHermitian) (j : Fin 4) (i : Fin 3) :
    cT tau j i.succ = (augmentedMoment tau j i : ℂ) := by
  have : conj (cT tau j i.succ) = cT tau j i.succ := by
    unfold cT
    rw [starRingEnd_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, h.eq,
      Matrix.trace_mul_comm]
    congr 2
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_kronecker, tp_herm, tp_herm]
  exact (Complex.conj_eq_iff_re.mp this).symm

lemma noisy_expand (tau : ResourceOp) (p : Fin 4 → Fin 4 → ℝ) (rho : QubitOp) :
    noisyTeleport tau p rho = ∑ i, (∑ j, (1/2 : ℂ) * (teleportationPauli j * rho).trace * cT tau j i *
      ((1/4 : ℂ) * ∑ k, ∑ l, (sgE k j : ℂ) * (sgC i l : ℂ) * (p l k : ℂ))) • teleportationPauli i := by
  have h : ∀ k l, teleportationPauli l * qubitBellBranch tau k rho * (teleportationPauli l)ᴴ =
      ∑ i, (∑ j, (1/8 : ℂ) * sgE k j * sgC i l * (teleportationPauli j * rho).trace * cT tau j i) •
        teleportationPauli i := by
    intro k l
    rw [conj_eq, branch_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, cT_eq, smul_eq_mul]
    ring
  unfold noisyTeleport
  simp only [h]
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.mul_sum]
  have e1 : ∀ k : Fin 4, (∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ((p l k : ℂ) * ((1/8 : ℂ) * sgE k j * sgC i l *
      (teleportationPauli j * rho).trace * cT tau j i)) • teleportationPauli i) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ((p l k : ℂ) * ((1/8 : ℂ) * sgE k j * sgC i l *
      (teleportationPauli j * rho).trace * cT tau j i)) • teleportationPauli i := by
    intro k
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  congr 1
  ring

lemma gen_eq (tau : ResourceOp) (hH : tau.IsHermitian) (ht : tau.trace = 1)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    noisyTeleport tau p = QAlgorithms.QubitChannels.blochAffineMap
        (fun i => fCoordinate tau p i 0) (fun i j => fCoordinate tau p i j.succ) := by
  funext rho
  rw [noisy_expand, Fin.sum_univ_succ]
  have hc : ∀ (i : Fin 3) (j : Fin 4), (1/4 : ℂ) * ∑ k, ∑ l, (sgE k j : ℂ) * sgC i.succ l * p l k
      = (sCoordinate p i j : ℂ) := by
    intro i j; rw [sC_eq]; push_cast; rfl
  have hs : ∀ k, ∑ l, (p l k : ℂ) = 1 := fun k => by exact_mod_cast (hp k).2
  have h0 : ∀ j : Fin 4, (1/4 : ℂ) * ∑ k, ∑ l, (sgE k j : ℂ) * sgC 0 l * p l k
      = if j = 0 then 1 else 0 := by
    intro j
    have : ∀ k, ∑ l, (sgE k j : ℂ) * sgC 0 l * p l k = sgE k j := by
      intro k
      have h1 : ∀ l, sgC 0 l = 1 := by intro l; cases l using f4 <;> rfl
      simp only [h1, Complex.ofReal_one, mul_one]
      rw [← Finset.mul_sum, hs k, mul_one]
    simp only [this]
    cases j using f4 <;> norm_num [Fin.sum_univ_four] <;> exact Fin.ne_of_val_ne (by norm_num)
  have ht0 : cT tau 0 0 = 1 := by
    unfold cT; rw [tp0]; unfold Matrix.kronecker; rw [Matrix.one_kronecker_one, one_mul, ht]
  simp only [hc, h0, cT_real tau hH, tp0]
  simp only [QAlgorithms.QubitChannels.blochAffineMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsg : ∀ i : Fin 3, teleportationPauli i.succ = QAlgorithms.QubitChannels.sigma i := by
    intro i; cases i using f3 <;> rfl
  simp only [hsg, Fin.sum_univ_succ (n := 3), hsg, tp0, one_mul, ht0]
  simp only [fCoordinate, Complex.ofReal_mul, Fin.sum_univ_three]
  simp
  module

/-! ### Channel property -/

lemma isChannel_of_kraus {K : Type*} [Fintype K] (A : K → QubitOp) (h : ∑ j, (A j)ᴴ * A j = 1)
    (Φ : QubitMap) (hΦ : ∀ ρ, Φ ρ = ∑ j, A j * ρ * (A j)ᴴ) : IsChannel Φ := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun i => A (e i), ?_, fun ρ => ?_⟩
  · unfold IsKrausFamily
    rw [← h]
    exact Equiv.sum_comp e (fun j => (A j)ᴴ * A j)
  · rw [hΦ]
    unfold krausApply
    exact (Equiv.sum_comp e (fun j => A j * ρ * (A j)ᴴ)).symm

def brK (B : ResourceOp) (k : Fin 4) (m : Bool × Bool) : QubitOp :=
  fun b c => ∑ a : Bool, conj (teleportationBellAmplitude k c a) * conj (B m (a, b))

lemma branch_kraus (B : ResourceOp) (k : Fin 4) (ρ : QubitOp) :
    qubitBellBranch (Bᴴ * B) k ρ = ∑ m, brK B k m * ρ * (brK B k m)ᴴ := by
  ext b b2
  simp only [qubitBellBranch, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, brK,
    Fintype.sum_prod_type, Fintype.sum_bool, Complex.star_def, map_add, map_mul, Complex.conj_conj]
  ring

lemma bell_complete (c a d a2 : Bool) :
    ∑ k, teleportationBellAmplitude k c a * conj (teleportationBellAmplitude k d a2) =
      if c = d ∧ a = a2 then 1 else 0 := by
  have : ∀ k, teleportationBellAmplitude k c a * conj (teleportationBellAmplitude k d a2) =
      (1/2 : ℂ) * (teleportationPauli k a c * conj (teleportationPauli k a2 d)) := by
    intro k
    rw [← sq2]
    simp only [teleportationBellAmplitude, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  simp only [this, Fin.sum_univ_four, tp0, tp1, tp2, tp3]
  cases c <;> cases a <;> cases d <;> cases a2 <;>
    simp [pauliX, pauliY, pauliZ, Matrix.one_apply] <;> norm_num

lemma brK_norm (B : ResourceOp) (ht : (Bᴴ * B).trace = 1) :
    ∑ k, ∑ m, (brK B k m)ᴴ * brK B k m = 1 := by
  ext c d
  have h1 : (∑ k, ∑ m, (brK B k m)ᴴ * brK B k m) c d =
      ∑ m, ∑ b, ∑ a, ∑ a2, (∑ k, teleportationBellAmplitude k c a * conj (teleportationBellAmplitude k d a2)) *
        (B m (a, b) * conj (B m (a2, b))) := by
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, brK, Fin.sum_univ_four, Fintype.sum_bool,
      Complex.star_def, map_add, map_mul, Complex.conj_conj]
    ring
  rw [h1]
  simp only [bell_complete]
  have h2 : ∑ m, ∑ b, ∑ a, conj (B m (a, b)) * B m (a, b) = 1 := by
    rw [← ht]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Complex.star_def]
    ring
  by_cases hcd : c = d
  · subst hcd
    rw [Matrix.one_apply_eq]
    refine Eq.trans ?_ h2
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Fintype.sum_bool]
    ring
  · simp [hcd]

lemma tp_unitary (l : Fin 4) : (teleportationPauli l)ᴴ * teleportationPauli l = 1 := by
  ext a b
  cases l using f4 <;> cases a <;> cases b <;>
    simp [tp0, tp1, tp2, tp3, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply]

lemma psd_factor (A : ResourceOp) (hA : A.PosSemidef) : ∃ B : ResourceOp, A = Bᴴ * B := by
  open scoped MatrixOrder in
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg

lemma noisy_channel (tau : ResourceOp) (htau : IsDensityMatrix tau)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) : IsChannel (noisyTeleport tau p) := by
  obtain ⟨hP, ht⟩ := htau
  obtain ⟨B, rfl⟩ := psd_factor tau hP
  have hsq : ∀ k l, ((Real.sqrt (p l k) : ℝ) : ℂ) * ((Real.sqrt (p l k) : ℝ) : ℂ) = p l k := by
    intro k l
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ((hp k).1 l)]
  refine isChannel_of_kraus (K := Fin 4 × Fin 4 × (Bool × Bool))
    (fun x => ((Real.sqrt (p x.2.1 x.1) : ℝ) : ℂ) • (teleportationPauli x.2.1 * brK B x.1 x.2.2)) ?_ _ ?_
  · rw [← brK_norm B ht, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    have hs : ∑ l, (p l k : ℂ) = 1 := by exact_mod_cast (hp k).2
    rw [← one_smul ℂ (∑ m, (brK B k m)ᴴ * brK B k m), ← hs, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Complex.star_def, Complex.conj_ofReal, hsq]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (teleportationPauli l), tp_unitary, Matrix.one_mul]
  · intro ρ
    unfold noisyTeleport
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [branch_kraus, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Complex.star_def, Complex.conj_ofReal, hsq, Matrix.mul_assoc]

theorem solution (tau : ResourceOp) (htau : IsDensityMatrix tau)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    IsChannel (noisyTeleport tau p) ∧ noisyTeleport tau p =
      QAlgorithms.QubitChannels.blochAffineMap
        (fun i => fCoordinate tau p i 0)
        (fun i j => fCoordinate tau p i j.succ) :=
  ⟨noisy_channel tau htau p hp, gen_eq tau htau.1.isHermitian htau.2 p hp⟩

