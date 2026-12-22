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

/-! ### Pauli side -/

lemma bloch_diag (t : Fin 3 → ℝ) (m : Fin 3 → ℝ) (X : QubitOp) :
    QAlgorithms.QubitChannels.blochAffineMap t (Matrix.diagonal m) X =
      Matrix.of fun a b => match a, b with
        | false, false => (X.trace * (1 + t 2) + m 2 * (X false false - X true true)) / 2
        | true, true => (X.trace * (1 - t 2) - m 2 * (X false false - X true true)) / 2
        | false, true => (X.trace * (t 0 - Complex.I * t 1) + m 0 * (X false true + X true false)
            + m 1 * (X false true - X true false)) / 2
        | true, false => (X.trace * (t 0 + Complex.I * t 1) + m 0 * (X false true + X true false)
            - m 1 * (X false true - X true false)) / 2 := by
  ext a b
  simp only [QAlgorithms.QubitChannels.blochAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_three, QAlgorithms.QubitChannels.sigma]
  cases a <;> cases b <;>
  · simp [Matrix.trace, Matrix.mul_apply, pauliX, pauliY, pauliZ, Matrix.one_apply, Matrix.diagonal]
    ring_nf
    try simp only [Complex.I_sq]
    try ring_nf

lemma pauliMixture_eq (w : Fin 4 → ℝ) (hw : ∑ k, w k = 1) :
    pauliMixture w = QAlgorithms.QubitChannels.blochAffineMap 0
      (Matrix.diagonal ![w 0 + w 1 - w 2 - w 3, w 0 - w 1 + w 2 - w 3, w 0 - w 1 - w 2 + w 3]) := by
  funext X
  rw [bloch_diag]
  have h : (w 0 : ℂ) = 1 - w 1 - w 2 - w 3 := by
    rw [Fin.sum_univ_four] at hw
    have : w 0 = 1 - w 1 - w 2 - w 3 := by linarith
    rw [this]; push_cast; ring
  ext a b
  simp only [pauliMixture, Fin.sum_univ_four, tp0, tp1, tp2, tp3]
  cases a <;> cases b <;>
  · simp [Matrix.trace, Matrix.mul_apply, pauliX, pauliY, pauliZ, Matrix.one_apply, h]
    ring_nf
    try simp only [Complex.I_sq]
    try ring_nf

def TT (s1 s2 s3 : ℝ) : Prop :=
  0 ≤ 1 + s1 - s2 + s3 ∧ 0 ≤ 1 + s1 + s2 - s3 ∧ 0 ≤ 1 - s1 - s2 - s3 ∧ 0 ≤ 1 - s1 + s2 + s3

lemma pauli_of_TT {s1 s2 s3 : ℝ} (h : TT s1 s2 s3) :
    IsPauli (QAlgorithms.QubitChannels.blochAffineMap 0 (Matrix.diagonal ![s1, -s2, s3])) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨![(1 + s1 - s2 + s3)/4, (1 + s1 + s2 - s3)/4, (1 - s1 - s2 - s3)/4, (1 - s1 + s2 + s3)/4],
    ⟨?_, ?_⟩, ?_⟩
  · intro k; cases k using f4 <;> simp <;> linarith
  · simp [Fin.sum_univ_four]; ring
  · rw [pauliMixture_eq]
    · congr 2
      funext i; cases i using f3 <;> simp <;> ring
    · simp [Fin.sum_univ_four]; ring

lemma TT_of_mem {q : BlochCoordinates} (h : q ∈ pauliTetrahedron) : TT (q 0) (q 1) (q 2) := by
  have hc : Convex ℝ {q : BlochCoordinates | TT (q 0) (q 1) (q 2)} := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x0, x1, x2, x3⟩ := hx
    obtain ⟨y0, y1, y2, y3⟩ := hy
    have hb' : b = 1 - a := by linarith
    simp only [Set.mem_setOf_eq, TT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := add_nonneg (mul_nonneg ha x0) (mul_nonneg hb y0); subst hb'; linarith
    · have := add_nonneg (mul_nonneg ha x1) (mul_nonneg hb y1); subst hb'; linarith
    · have := add_nonneg (mul_nonneg ha x2) (mul_nonneg hb y2); subst hb'; linarith
    · have := add_nonneg (mul_nonneg ha x3) (mul_nonneg hb y3); subst hb'; linarith
  refine convexHull_min ?_ hc h
  rintro _ ⟨k, rfl⟩
  cases k using f4 <;> simp [bellVertex, TT] <;> norm_num

lemma TT_contract {s1 s2 s3 a : ℝ} (h : TT s1 s2 s3) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    TT (a * s1) (a * s2) (a ^ 2 * s3) := by
  obtain ⟨p0, p1, p2, p3⟩ := h
  have l3 : -1 ≤ s3 := by linarith
  have u3 : s3 ≤ 1 := by linarith
  have k1 : 0 ≤ (1 - a) * (1 - a * s3) := mul_nonneg (by linarith) (by nlinarith)
  have k2 : 0 ≤ (1 - a) * (1 + a * s3) := mul_nonneg (by linarith) (by nlinarith)
  have m0 := mul_nonneg h0 p0
  have m1 := mul_nonneg h0 p1
  have m2 := mul_nonneg h0 p2
  have m3 := mul_nonneg h0 p3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### Distances -/

lemma dd_trace_cfc_re {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = (M.charpoly.roots.map fun z => φ z.re).sum := by
  rw [hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma traceNorm_of_sq {I : Type*} [Fintype I] [DecidableEq I] (M N : Matrix I I ℂ) (hN : N.PosSemidef)
    (h : Mᴴ * M = N * N) : traceNorm M = N.trace.re := by
  unfold traceNorm
  rw [h]
  have hsa : IsSelfAdjoint N := hN.isHermitian
  have e : cfc Real.sqrt (N * N) = N := by
    have h1 : N * N = cfc (fun x : ℝ => x * x) N := by
      rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) N, cfc_id' ℝ N]
    rw [h1, ← cfc_comp' Real.sqrt (fun x : ℝ => x * x) N]
    conv_rhs => rw [← cfc_id' ℝ N]
    refine cfc_congr fun x hx => ?_
    have hx0 : 0 ≤ x := by
      rw [hN.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hN.eigenvalues_nonneg i
    exact Real.sqrt_mul_self hx0
  rw [e]

/-- `A ⊗ (c/2) Z` for positive `A` -/
lemma traceNorm_kron (A : QubitOp) (hA : A.PosSemidef) (c : ℝ) (M : ResourceOp)
    (hM : M = ((c / 2 : ℝ) : ℂ) • Matrix.kronecker A pauliZ) :
    traceNorm M = |c| * A.trace.re := by
  have hN : (((|c| / 2 : ℝ) : ℂ) • Matrix.kronecker A (1 : QubitOp)).PosSemidef := by
    refine Matrix.PosSemidef.smul (hA.kronecker Matrix.PosSemidef.one) ?_
    exact_mod_cast (by positivity : (0:ℝ) ≤ |c| / 2)
  have hZ : pauliZᴴ * pauliZ = 1 := by
    ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply, Matrix.one_apply]
  rw [traceNorm_of_sq M _ hN]
  · unfold Matrix.kronecker
    rw [Matrix.trace_smul, Matrix.trace_kronecker]
    simp
    ring
  · subst hM
    unfold Matrix.kronecker
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, hZ, hA.isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, smul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have := abs_mul_abs_self c
    linarith

lemma traceNorm_Z (c : ℝ) (M : QubitOp) (hM : M = ((c / 2 : ℝ) : ℂ) • pauliZ) :
    traceNorm M = |c| := by
  have hN : (((|c| / 2 : ℝ) : ℂ) • (1 : QubitOp)).PosSemidef := by
    refine Matrix.PosSemidef.smul Matrix.PosSemidef.one ?_
    exact_mod_cast (by positivity : (0:ℝ) ≤ |c| / 2)
  have hZ : pauliZᴴ * pauliZ = 1 := by
    ext a b; cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply, Matrix.one_apply]
  rw [traceNorm_of_sq M _ hN]
  · rw [Matrix.trace_smul]; simp
  · subst hM
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hZ, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have := abs_mul_abs_self c
    linarith

abbrev bM (t : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : QubitMap :=
  QAlgorithms.QubitChannels.blochAffineMap t M

lemma bM_sub (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (X : QubitOp) :
    bM ![0,0,c] M X - bM 0 M X = (X.trace * ((c / 2 : ℝ) : ℂ)) • pauliZ := by
  simp only [bM, QAlgorithms.QubitChannels.blochAffineMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_sub_add_right_eq_sub, ← smul_sub]
  simp only [Fin.sum_univ_three, QAlgorithms.QubitChannels.sigma]
  ext i j
  simp
  ring

lemma bM_smul_one (t : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (a : ℂ) :
    bM t M (a • 1) = a • (1 + ∑ j, (t j : ℂ) • QAlgorithms.QubitChannels.sigma j) := by
  have h : ∀ k, (QAlgorithms.QubitChannels.sigma k * (a • (1 : QubitOp))).trace = 0 := by
    intro k
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    cases k using f3 <;> simp [QAlgorithms.QubitChannels.sigma, pauliX, pauliY, pauliZ, Matrix.trace]
  simp only [bM, QAlgorithms.QubitChannels.blochAffineMap, LinearMap.coe_mk, AddHom.coe_mk, h]
  simp

lemma bM_sub_mixed (c : ℝ) (M M' : Matrix (Fin 3) (Fin 3) ℝ) (a : ℂ) :
    bM ![0,0,c] M (a • 1) - bM 0 M' (a • 1) = (a * c) • pauliZ := by
  rw [bM_smul_one, bM_smul_one, ← smul_sub, add_sub_add_left_eq_sub]
  ext i j
  simp [Fin.sum_univ_three, QAlgorithms.QubitChannels.sigma]
  try ring

def redA (ρ : ResourceOp) : QubitOp := fun r s => ∑ i : Bool, ρ (r, i) (s, i)

lemma redA_psd (ρ : ResourceOp) (h : ρ.PosSemidef) : (redA ρ).PosSemidef := by
  have : redA ρ = ρ.submatrix (fun r => (r, true)) (fun r => (r, true)) +
      ρ.submatrix (fun r => (r, false)) (fun r => (r, false)) := by
    ext r s; simp [redA]
  rw [this]
  exact (h.submatrix _).add (h.submatrix _)

lemma redA_trace (ρ : ResourceOp) : (redA ρ).trace = ρ.trace := by
  simp [redA, Matrix.trace, Fintype.sum_prod_type]

lemma half_dm : IsDensityMatrix ((1/2 : ℂ) • (1 : QubitOp)) := by
  refine ⟨Matrix.PosSemidef.one.smul ?_, ?_⟩
  · have : (0:ℝ) ≤ 1/2 := by norm_num
    have := Complex.zero_le_real.mpr this
    simpa using this
  · simp [Matrix.trace_smul]

lemma quarter_dm : IsDensityMatrix ((1/4 : ℂ) • (1 : ResourceOp)) := by
  refine ⟨Matrix.PosSemidef.one.smul ?_, ?_⟩
  · have : (0:ℝ) ≤ 1/4 := by norm_num
    have := Complex.zero_le_real.mpr this
    simpa using this
  · rw [Matrix.trace_smul, Matrix.trace_one]; simp

lemma traceDist_eq (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    channelTraceDistance (bM ![0,0,c] M) (bM 0 M) = |c| := by
  unfold channelTraceDistance
  have : {v | ∃ rho : QubitOp, IsDensityMatrix rho ∧ v = traceNorm (bM ![0,0,c] M rho - bM 0 M rho)} = {|c|} := by
    ext v
    constructor
    · rintro ⟨ρ, ⟨_, ht⟩, rfl⟩
      exact traceNorm_Z c _ (by rw [bM_sub, ht, one_mul])
    · rintro rfl
      exact ⟨_, half_dm, (traceNorm_Z c _ (by rw [bM_sub, half_dm.2, one_mul])).symm⟩
  rw [this, csSup_singleton]

lemma idT_sub (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ResourceOp) :
    idTensorSuperop (R := Bool) (bM ![0,0,c] M) ρ - idTensorSuperop (R := Bool) (bM 0 M) ρ =
      ((c / 2 : ℝ) : ℂ) • Matrix.kronecker (redA ρ) pauliZ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  have := congrFun (congrFun (bM_sub c M (Matrix.of fun i i' => ρ (r, i) (s, i'))) a) b
  refine this.trans ?_
  simp only [Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, redA, Matrix.trace,
    Matrix.diag, Matrix.of_apply, smul_eq_mul]
  ring

lemma diamDist_eq (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    channelDiamondDistance (bM ![0,0,c] M) (bM 0 M) = |c| := by
  unfold channelDiamondDistance
  have key : ∀ ρ : ResourceOp, IsDensityMatrix ρ →
      traceNorm (idTensorSuperop (R := Bool) (bM ![0,0,c] M) ρ -
        idTensorSuperop (R := Bool) (bM 0 M) ρ) = |c| := by
    rintro ρ ⟨hP, ht⟩
    rw [traceNorm_kron (redA ρ) (redA_psd ρ hP) c _ (idT_sub c M ρ), redA_trace, ht]; simp
  have : {v | ∃ rho : ResourceOp, IsDensityMatrix rho ∧
    v = traceNorm (idTensorSuperop (R := Bool) (bM ![0,0,c] M) rho -
      idTensorSuperop (R := Bool) (bM 0 M) rho)} = {|c|} := by
    ext v
    constructor
    · rintro ⟨ρ, h, rfl⟩
      exact key ρ h
    · rintro rfl
      exact ⟨_, quarter_dm, (key _ quarter_dm).symm⟩
  rw [this, csSup_singleton]

/-! ### Boundedness and lower bounds -/

lemma dd_spectral {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix I I ℂ) * Matrix.diagonal (fun s => (hA.eigenvalues s : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix I I ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl

lemma dd_trace_cfc_eig {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ A).trace).re = ∑ s, φ (hA.eigenvalues s) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace_diagonal]

lemma dd_traceNorm_le {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) :
    traceNorm M ≤ (Fintype.card I + ∑ i, ∑ j, ‖M i j‖ ^ 2) / 2 := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self M
  have hpos := (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  have h1 : traceNorm M = ∑ s, Real.sqrt (hA.eigenvalues s) := by
    unfold traceNorm; exact dd_trace_cfc_eig hA _
  have h2 : ∑ s, hA.eigenvalues s = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    have := congrArg Complex.re hA.trace_eq_sum_eigenvalues
    simp only [Complex.re_sum] at this
    simp at this
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, ← h2]
  have : ∀ s, Real.sqrt (hA.eigenvalues s) ≤ (1 + hA.eigenvalues s) / 2 := by
    intro s
    have := hpos s
    nlinarith [Real.sq_sqrt this, sq_nonneg (Real.sqrt (hA.eigenvalues s) - 1)]
  calc ∑ s, Real.sqrt (hA.eigenvalues s) ≤ ∑ s, (1 + hA.eigenvalues s) / 2 :=
        Finset.sum_le_sum fun s _ => this s
    _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; simp

lemma dd_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) (h : σ.PosSemidef)
    (ht : σ.trace = 1) (i j : ι) : ‖σ i j‖ ≤ 1 := by
  have hH := h.isHermitian
  have hev := h.eigenvalues_nonneg
  have hsum : ∑ s, hH.eigenvalues s = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [ht] at this
    have := congrArg Complex.re this
    simpa [Complex.re_sum] using this.symm
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := by simp [hU]
  have hrow : ∀ a s, ‖U a s‖ ≤ 1 := by
    intro a s
    have h1 : ∑ t, U a t * star (U a t) = 1 := by
      have := congrFun (congrFun hUU a) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have h2 : (U a s * star (U a s)).re ≤ 1 := by
      have := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at this
      rw [← this]
      refine Finset.single_le_sum (f := fun t => (U a t * star (U a t)).re) (fun t _ => ?_) (Finset.mem_univ s)
      simp [Complex.mul_re]; nlinarith [sq_nonneg (U a t).re, sq_nonneg (U a t).im]
    have h3 : (U a s * star (U a s)).re = ‖U a s‖ ^ 2 := by
      have := Complex.mul_conj (U a s)
      rw [show star (U a s) = (starRingEnd ℂ) (U a s) from rfl, this, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    nlinarith [norm_nonneg (U a s)]
  have e : σ i j = ∑ s, U i s * (hH.eigenvalues s : ℂ) * star (U j s) := by
    have := congrFun (congrFun (dd_spectral hH) i) j
    rw [this]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hU]
  rw [e]
  calc ‖∑ s, U i s * (hH.eigenvalues s : ℂ) * star (U j s)‖
      ≤ ∑ s, ‖U i s * (hH.eigenvalues s : ℂ) * star (U j s)‖ := norm_sum_le _ _
    _ ≤ ∑ s, hH.eigenvalues s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hev s)]
        have := hrow i s; have := hrow j s
        have := hev s
        have h0 := norm_nonneg (U i s); have h0' := norm_nonneg (U j s)
        calc ‖U i s‖ * hH.eigenvalues s * ‖U j s‖ ≤ 1 * hH.eigenvalues s * 1 := by gcongr
          _ = _ := by ring
    _ = 1 := hsum

lemma dd_lin_bound (Φ : QubitOp →ₗ[ℂ] QubitOp) :
    ∃ C : ℝ, ∀ B : QubitOp, (∀ k l, ‖B k l‖ ≤ 1) → ∀ i j, ‖Φ B i j‖ ≤ C := by
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖, fun B hB i j => ?_⟩
  have hdec : B = ∑ k, ∑ l, B k l • (Matrix.single k l (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ext a b
    simp [Matrix.single_apply]
  have h1 : Φ B = ∑ k, ∑ l, B k l • Φ (Matrix.single k l (1 : ℂ)) := by
    conv_lhs => rw [hdec]
    simp only [map_sum, map_smul]
  rw [h1]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ‖∑ k, ∑ l, B k l * Φ (Matrix.single k l 1) i j‖
      ≤ ∑ k, ∑ l, ‖B k l * Φ (Matrix.single k l 1) i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        have := hB k l
        have := norm_nonneg (Φ (Matrix.single k l 1) i j)
        nlinarith
    _ ≤ ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖Φ (Matrix.single k l (1:ℂ)) i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l 1) i j‖ := by
        refine Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖Φ (Matrix.single k l (1:ℂ)) i j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma bdd_common (t : Fin 3 → ℝ) (M M' : Matrix (Fin 3) (Fin 3) ℝ) :
    BddAbove {v | ∃ rho : QubitOp, IsDensityMatrix rho ∧ v = traceNorm (bM t M rho - bM 0 M' rho)} ∧
    BddAbove {v | ∃ rho : ResourceOp, IsDensityMatrix rho ∧
      v = traceNorm (idTensorSuperop (R := Bool) (bM t M) rho -
        idTensorSuperop (R := Bool) (bM 0 M') rho)} := by
  obtain ⟨C, hC⟩ := dd_lin_bound (QAlgorithms.QubitChannels.blochAffineMap t M -
    QAlgorithms.QubitChannels.blochAffineMap 0 M')
  constructor
  · refine ⟨(Fintype.card Bool + ∑ _i : Bool, ∑ _j : Bool, C ^ 2) / 2, ?_⟩
    rintro v ⟨ρ, ⟨hP, ht⟩, rfl⟩
    refine (dd_traceNorm_le _).trans ?_
    gcongr with i _ j _
    exact hC ρ (fun k l => dd_entry_le ρ hP ht _ _) i j
  · refine ⟨(Fintype.card (Bool × Bool) + ∑ _i : Bool × Bool, ∑ _j : Bool × Bool, C ^ 2) / 2, ?_⟩
    rintro v ⟨ρ, ⟨hP, ht⟩, rfl⟩
    refine (dd_traceNorm_le _).trans ?_
    gcongr with i _ j _
    exact hC (Matrix.of fun a a' => ρ (i.1, a) (j.1, a')) (fun k l => dd_entry_le ρ hP ht _ _) i.2 j.2

lemma traceDist_ge (c : ℝ) (M M' : Matrix (Fin 3) (Fin 3) ℝ) :
    |c| ≤ channelTraceDistance (bM ![0,0,c] M) (bM 0 M') := by
  unfold channelTraceDistance
  refine le_csSup (bdd_common _ M M').1 ⟨_, half_dm, (traceNorm_Z c _ ?_).symm⟩
  rw [bM_sub_mixed]; congr 1; push_cast; ring

lemma quarter_block (r s : Bool) : (Matrix.of fun i i' : Bool => ((1/4 : ℂ) • (1 : ResourceOp)) (r, i) (s, i')) =
    (if r = s then (1/4 : ℂ) else 0) • (1 : QubitOp) := by
  ext i i'
  cases r <;> cases s <;> cases i <;> cases i' <;> simp [Matrix.one_apply]

lemma diamDist_ge (c : ℝ) (M M' : Matrix (Fin 3) (Fin 3) ℝ) :
    |c| ≤ channelDiamondDistance (bM ![0,0,c] M) (bM 0 M') := by
  unfold channelDiamondDistance
  refine le_csSup (bdd_common _ M M').2 ⟨_, quarter_dm, ?_⟩
  rw [traceNorm_kron _ (redA_psd _ quarter_dm.1) c _ ?_, redA_trace, quarter_dm.2]
  · simp
  · ext ⟨r, a⟩ ⟨s, b⟩
    have h := congrFun (congrFun (bM_sub_mixed c M M' (if r = s then (1/4 : ℂ) else 0)) a) b
    rw [← quarter_block] at h
    refine h.trans ?_
    simp only [Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, redA, smul_eq_mul,
      Matrix.one_apply, Fintype.sum_bool, Prod.mk.injEq]
    cases r <;> cases s <;> simp <;> ring

/-! ### Nearest Pauli channel -/

lemma isPauli_bM {F : QubitMap} (h : IsPauli F) : ∃ M', F = bM 0 M' := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨_, pauliMixture_eq w hw.2⟩

lemma pauliDamping_eq (u : Bool) (eta : ℝ) (q : BlochCoordinates) :
    pauliDamping u eta q = bM ![0,0, if u then -eta else eta]
      (Matrix.diagonal (if u then ![Real.sqrt (1-eta) * q 0, Real.sqrt (1-eta) * q 1, -((1-eta) * q 2)]
        else ![Real.sqrt (1-eta) * q 0, -(Real.sqrt (1-eta) * q 1), (1-eta) * q 2])) := by
  funext X
  unfold pauliDamping blochAmplitudeDamping pauliPointChannel bM
  rw [bloch_diag, bloch_diag, bloch_diag]
  ext a b
  cases u <;> cases a <;> cases b <;>
  · simp [Matrix.trace, Matrix.mul_apply, pauliX]
    ring

lemma closestPauli_eq (u : Bool) (eta : ℝ) (q : BlochCoordinates) :
    closestPauli u eta q = bM 0
      (Matrix.diagonal (if u then ![Real.sqrt (1-eta) * q 0, Real.sqrt (1-eta) * q 1, -((1-eta) * q 2)]
        else ![Real.sqrt (1-eta) * q 0, -(Real.sqrt (1-eta) * q 1), (1-eta) * q 2])) := by
  unfold closestPauli pauliPointChannel closestPoint bM
  cases u
  · simp
  · refine congrArg (fun v : Fin 3 → ℝ =>
      ((QAlgorithms.QubitChannels.blochAffineMap 0 (Matrix.diagonal v)) : QubitMap)) ?_
    funext i
    cases i using f3
    · simp
    · simp
    · simp
      ring

lemma closest_isPauli (u : Bool) (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (q : BlochCoordinates) (hq : q ∈ pauliTetrahedron) : IsPauli (closestPauli u eta q) := by
  have h := TT_contract (TT_of_mem hq) (Real.sqrt_nonneg (1-eta))
    (Real.sqrt_le_one.mpr (by linarith))
  rw [Real.sq_sqrt (by linarith)] at h
  obtain ⟨a0, a1, a2, a3⟩ := h
  rw [closestPauli_eq]
  cases u
  · exact pauli_of_TT ⟨a0, a1, a2, a3⟩
  · have := pauli_of_TT (s1 := Real.sqrt (1-eta) * q 0) (s2 := -(Real.sqrt (1-eta) * q 1))
      (s3 := -((1-eta) * q 2)) ⟨by linarith, by linarith, by linarith, by linarith⟩
    simpa using this

lemma abs_sg (u : Bool) {eta : ℝ} (h0 : 0 ≤ eta) : |if u then -eta else eta| = eta := by
  cases u <;> simp [abs_of_nonneg h0]

/-! ### Coordinates of the protocol -/

lemma S_all (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    TT (sCoordinate p 0 1) (sCoordinate p 1 2) (sCoordinate p 2 3) ∧
    sCoordinate p 2 3 ≤ 1 - sCoordinate p 2 0 ∧ sCoordinate p 2 3 ≤ 1 + sCoordinate p 2 0 ∧
    -sCoordinate p 2 3 ≤ 1 - sCoordinate p 2 0 ∧ -sCoordinate p 2 3 ≤ 1 + sCoordinate p 2 0 := by
  have h0 := (hp 0).2; have h1 := (hp 1).2; have h2 := (hp 2).2; have h3 := (hp 3).2
  have q0 := (hp 0).1; have q1 := (hp 1).1; have q2 := (hp 2).1; have q3 := (hp 3).1
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  have a0 := q0 0; have a1 := q0 1; have a2 := q0 2; have a3 := q0 3
  have b0 := q1 0; have b1 := q1 1; have b2 := q1 2; have b3 := q1 3
  have c0 := q2 0; have c1 := q2 1; have c2 := q2 2; have c3 := q2 3
  have d0 := q3 0; have d1 := q3 1; have d2 := q3 2; have d3 := q3 3
  simp only [TT, sC_eq, Fin.sum_univ_four, fs0, fs1, fs2]
  simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma choi_eq (g m0 m1 m2 : ℝ) (r a s b : Bool) :
    normalizedQubitChoi (bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2])) (r,a) (s,b) =
      (1/4 : ℂ) * (if r = s then (if a = b then (if a = r then 1 + m2 else 1 - m2) + (if a then -g else g) else 0)
        else (if a = r ∧ b = s then m0 + m1 else if a = s ∧ b = r then m0 - m1 else 0)) := by
  have hb : ∀ x y : Bool × Bool, teleportationBellProjector 0 x y =
      (1/2 : ℂ) * ((1 : QubitOp) x.2 x.1 * (1 : QubitOp) y.2 y.1) := by
    intro x y
    rw [← sq2]
    simp only [teleportationBellProjector, teleportationBellAmplitude, tp0, map_mul, map_inv₀,
      Complex.conj_ofReal, Matrix.one_apply]
    split_ifs <;> simp
  show bM _ _ (Matrix.of fun i i' => teleportationBellProjector 0 (r, i) (s, i')) a b = _
  unfold bM
  rw [bloch_diag]
  simp only [hb]
  cases r <;> cases a <;> cases s <;> cases b <;>
    simp [Matrix.trace, Matrix.one_apply] <;> ring

lemma choi_herm (g m0 m1 m2 : ℝ) :
    (normalizedQubitChoi (bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2]))).IsHermitian := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [Matrix.conjTranspose_apply, choi_eq, choi_eq]
  cases r <;> cases a <;> cases s <;> cases b <;> simp

lemma choi_trace (g m0 m1 m2 : ℝ) :
    (normalizedQubitChoi (bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2]))).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_bool, choi_eq]
  simp
  ring

lemma choi_moment (g m0 m1 m2 : ℝ) (j : Fin 4) (i : Fin 3) :
    augmentedMoment (normalizedQubitChoi (bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2]))) j i =
      (![![0,0,g], ![m0,0,0], ![0,-m1,0], ![0,0,m2]] : Fin 4 → Fin 3 → ℝ) j i := by
  have h := cT_real _ (choi_herm g m0 m1 m2) j i
  apply Complex.ofReal_injective
  rw [← h]
  simp only [cT, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, Matrix.kronecker, Matrix.kroneckerMap_apply, choi_eq]
  cases j using f4 <;> cases i using f3 <;>
  · simp [teleportationPauli, QAlgorithms.QubitChannels.sigma, pauliX, pauliY, pauliZ, Matrix.one_apply]
    try ring_nf
    try simp only [Complex.I_sq]
    try ring_nf

lemma noisy_choi (g m0 m1 m2 : ℝ) (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    noisyTeleport (normalizedQubitChoi (bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2]))) p =
      bM ![0,0,g * sCoordinate p 2 0] (Matrix.diagonal
        ![m0 * sCoordinate p 0 1, -(m1 * sCoordinate p 1 2), m2 * sCoordinate p 2 3]) := by
  rw [gen_eq _ (choi_herm g m0 m1 m2) (choi_trace g m0 m1 m2) p hp]
  unfold bM
  congr 2
  · funext i
    cases i using f3 <;> simp [fCoordinate, choi_moment]
  · ext i j
    cases i using f3 <;> cases j using f3 <;> simp [fCoordinate, choi_moment]

lemma noisy_AD (g : ℝ) (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping g)) p =
      bM ![0,0,g * sCoordinate p 2 0] (Matrix.diagonal
        ![Real.sqrt (1-g) * sCoordinate p 0 1, -(Real.sqrt (1-g) * sCoordinate p 1 2),
          (1-g) * sCoordinate p 2 3]) :=
  noisy_choi g _ _ _ p hp


lemma bM_entry (g m0 m1 m2 g' n0 n1 n2 : ℝ)
    (h : bM ![0,0,g] (Matrix.diagonal ![m0,m1,m2]) = bM ![0,0,g'] (Matrix.diagonal ![n0,n1,n2])) :
    g = g' ∧ m2 = n2 := by
  unfold bM at h
  have a := congrFun (congrFun (congrFun h (1 : QubitOp)) false) false
  have b := congrFun (congrFun (congrFun h pauliZ) false) false
  rw [bloch_diag, bloch_diag] at a b
  simp [Matrix.trace, Matrix.one_apply, pauliZ] at a b
  constructor
  · exact_mod_cast a
  · exact_mod_cast b

def cl (w : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![w 0, w 1, w 2, w 3], ![w 1, w 0, w 3, w 2], ![w 2, w 3, w 0, w 1], ![w 3, w 2, w 1, w 0]]

lemma cl_law (w : Fin 4 → ℝ) (hw : FourOutcomeLaw w) : ClassicalTeleportationLaw (cl w) := by
  obtain ⟨h, hs⟩ := hw
  rw [Fin.sum_univ_four] at hs
  intro k
  constructor
  · intro l; cases k using f4 <;> cases l using f4 <;> simp [cl, h]
  · rw [Fin.sum_univ_four]
    cases k using f4 <;> simp [cl] <;> linarith

lemma cl_S (w : Fin 4 → ℝ) : sCoordinate (cl w) 2 0 = 0 ∧ sCoordinate (cl w) 0 1 = w 0 + w 1 - w 2 - w 3 ∧
    sCoordinate (cl w) 1 2 = -(w 0 - w 1 + w 2 - w 3) ∧ sCoordinate (cl w) 2 3 = w 0 - w 1 - w 2 + w 3 := by
  simp only [sC_eq, Fin.sum_univ_four, fs0, fs1, fs2]
  simp [cl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma AD_zero (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping 0)) p =
      bM 0 (Matrix.diagonal ![sCoordinate p 0 1, -sCoordinate p 1 2, sCoordinate p 2 3]) := by
  have : (![0,0,0] : Fin 3 → ℝ) = 0 := by funext i; cases i using f3 <;> rfl
  rw [noisy_AD 0 p hp]
  simp [this]

lemma sim_zero (E : QubitMap) :
    Simulable (normalizedQubitChoi (blochAmplitudeDamping 0)) E ↔ IsPauli E := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [AD_zero p hp]
    exact pauli_of_TT (S_all p hp).1
  · rintro ⟨w, hw, rfl⟩
    refine ⟨cl w, cl_law w hw, ?_⟩
    obtain ⟨-, a, b, c⟩ := cl_S w
    rw [AD_zero _ (cl_law w hw), a, b, c, neg_neg, pauliMixture_eq w hw.2]

lemma AD_one (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping 1)) p =
      axialReplacement (sCoordinate p 2 0) := by
  have h : (Matrix.diagonal ![0,0,0] : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    ext i j; cases i using f3 <;> cases j using f3 <;> simp [Matrix.diagonal]
  rw [noisy_AD 1 p hp]
  simp [axialReplacement, h]

def ax (z : ℝ) : Fin 4 → Fin 4 → ℝ := ![fun _ => (1+z)/2, fun _ => (1-z)/2, fun _ => 0, fun _ => 0]

lemma sim_one (E : QubitMap) :
    Simulable (normalizedQubitChoi (blochAmplitudeDamping 1)) E ↔
      ∃ z : ℝ, -1 ≤ z ∧ z ≤ 1 ∧ E = axialReplacement z := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨-, a, b, c, d⟩ := S_all p hp
    exact ⟨sCoordinate p 2 0, by linarith, by linarith, AD_one p hp⟩
  · rintro ⟨z, h0, h1, rfl⟩
    have hl : ClassicalTeleportationLaw (ax z) := by
      intro k
      constructor
      · intro l; cases l using f4 <;> simp [ax] <;> linarith
      · rw [Fin.sum_univ_four]; simp [ax]; ring
    refine ⟨ax z, hl, ?_⟩
    rw [AD_one _ hl]
    congr 1
    rw [sC_eq]
    simp only [Fin.sum_univ_four, fs2]
    simp [ax]
    ring


lemma f8 {motive : Fin 8 → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3)
    (h4 : motive 4) (h5 : motive 5) (h6 : motive 6) (h7 : motive 7) : ∀ k, motive k := by
  intro k; fin_cases k
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-- mixture of two deterministic relabellings -/
def mkp (b : ℝ) (L1 L0 : Fin 4 → Fin 4) : Fin 4 → Fin 4 → ℝ :=
  fun l k => b * (if L1 k = l then 1 else 0) + (1 - b) * (if L0 k = l then 1 else 0)

lemma mkp_law (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) (L1 L0 : Fin 4 → Fin 4) :
    ClassicalTeleportationLaw (mkp b L1 L0) := by
  intro k
  constructor
  · intro l
    have : 0 ≤ 1 - b := by linarith
    change 0 ≤ b * (if L1 k = l then (1:ℝ) else 0) + (1 - b) * (if L0 k = l then (1:ℝ) else 0)
    split_ifs <;> simp <;> linarith
  · simp only [mkp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp

lemma mkp_S (b : ℝ) (L1 L0 : Fin 4 → Fin 4) (i : Fin 3) (j : Fin 4) :
    sCoordinate (mkp b L1 L0) i j =
      (1/4 : ℝ) * ∑ k, sgE k j * (b * sgC i.succ (L1 k) + (1 - b) * sgC i.succ (L0 k)) := by
  rw [sC_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ l, sgE k j * sgC i.succ l * mkp b L1 L0 l k =
      (if L1 k = l then sgE k j * sgC i.succ l * b else 0) +
      (if L0 k = l then sgE k j * sgC i.succ l * (1 - b) else 0) := by
    intro l; unfold mkp; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma S_lin (a b : ℝ) (p p' : Fin 4 → Fin 4 → ℝ) (i : Fin 3) (j : Fin 4) :
    sCoordinate (fun l k => a * p l k + b * p' l k) i j = a * sCoordinate p i j + b * sCoordinate p' i j := by
  simp only [sC_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

def sgu (u : Bool) : ℝ := if u then -1 else 1

def Good (u : Bool) (b r : ℝ) : Set BlochCoordinates :=
  {q | ∃ p, ClassicalTeleportationLaw p ∧ sCoordinate p 2 0 = sgu u * (1 - b) ∧
    q 0 = r * sCoordinate p 0 1 ∧ q 1 = sgu u * (r * sCoordinate p 1 2) ∧
    q 2 = sgu u * (r ^ 2 * sCoordinate p 2 3)}

lemma good_convex (u : Bool) (b r : ℝ) : Convex ℝ (Good u b r) := by
  rintro x ⟨p, hp, p0, p1, p2, p3⟩ y ⟨p', hp', q0, q1, q2, q3⟩ s t hs ht hst
  refine ⟨fun l k => s * p l k + t * p' l k, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun l => add_nonneg (mul_nonneg hs ((hp k).1 l)) (mul_nonneg ht ((hp' k).1 l)), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hp k).2, (hp' k).2]
    linarith
  · rw [S_lin, p0, q0, ← add_mul, hst, one_mul]
  · rw [S_lin]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p1, q1]; ring
  · rw [S_lin]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p2, q2]; ring
  · rw [S_lin]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p3, q3]; ring

lemma region_good (u : Bool) (gamma eta b r : ℝ) (hb : b = 1 - eta / gamma)
    (hr : r = Real.sqrt ((1 - gamma) / (1 - eta))) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    attainableRegion gamma eta ⊆ Good u b r := by
  refine convexHull_min ?_ (good_convex u b r)
  rintro _ ⟨n, rfl⟩
  cases u
  · have hs : sgu false = 1 := rfl
    unfold Good
    simp only [hs, one_mul, Set.mem_setOf_eq]
    cases n using f8
    · exact ⟨mkp b ![1,0,3,2] ![0,0,3,3], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![0,1,2,3] ![0,0,3,3], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![1,0,3,2] ![3,0,3,0], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![3,2,1,0] ![3,0,3,0], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![3,2,1,0] ![3,3,0,0], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![2,3,0,1] ![3,3,0,0], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![0,1,2,3] ![0,3,0,3], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![2,3,0,1] ![0,3,0,3], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
  · have hs : sgu true = -1 := rfl
    unfold Good
    simp only [hs, Set.mem_setOf_eq]
    cases n using f8
    · exact ⟨mkp b ![0,1,2,3] ![1,1,2,2], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![1,0,3,2] ![1,1,2,2], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![0,1,2,3] ![2,1,2,1], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![2,3,0,1] ![2,1,2,1], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![2,3,0,1] ![2,2,1,1], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![3,2,1,0] ![2,2,1,1], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![1,0,3,2] ![1,2,1,2], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩
    · exact ⟨mkp b ![3,2,1,0] ![1,2,1,2], mkp_law b hb0 hb1 _ _, by simp [mkp_S, Fin.sum_univ_four]; ring, by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp), by (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, mkp_S, Fin.sum_univ_four, attainableVertices, ← hb, ← hr]; try ring_nf; try simp)⟩

lemma param {x a : ℝ} (h1 : x ≤ a) (h2 : -a ≤ x) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (2 * t - 1) * a := by
  rcases eq_or_lt_of_le (show 0 ≤ a by linarith) with h | h
  · exact ⟨0, le_refl _, zero_le_one, by subst h; linarith⟩
  · refine ⟨(x / a + 1) / 2, ?_, ?_, ?_⟩
    · have : -1 ≤ x / a := by rw [le_div_iff₀ h]; linarith
      linarith
    · have : x / a ≤ 1 := by rw [div_le_iff₀ h]; linarith
      linarith
    · field_simp
      ring

lemma region_mem (gamma eta b r x y z : ℝ) (hb : b = 1 - eta / gamma)
    (hr : r = Real.sqrt ((1 - gamma) / (1 - eta))) (h : TT x y z) (hz1 : z ≤ b) (hz2 : -b ≤ z) :
    (![r * x, r * y, r ^ 2 * z] : BlochCoordinates) ∈ attainableRegion gamma eta := by
  obtain ⟨t0, t1, t2, t3⟩ := h
  obtain ⟨t, a0, a1, ht⟩ := param hz1 hz2
  obtain ⟨al, b0, b1, hal⟩ := param (x := x + y) (a := 1 - z) (by linarith) (by linarith)
  obtain ⟨be, c0, c1, hbe⟩ := param (x := x - y) (a := 1 + z) (by linarith) (by linarith)
  have a1' : 0 ≤ 1 - t := by linarith
  have b1' : 0 ≤ 1 - al := by linarith
  have c1' : 0 ≤ 1 - be := by linarith
  let w : Fin 8 → ℝ := ![(1-t)*al*be, t*al*be, (1-t)*al*(1-be), t*al*(1-be), t*(1-al)*(1-be),
    (1-t)*(1-al)*(1-be), t*(1-al)*be, (1-t)*(1-al)*be]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ w i := by
    intro i _
    cases i using f8 <;> simp only [w] <;> simp <;> positivity
  have hw1 : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_eight]; ring
  have key := (convex_convexHull ℝ (Set.range (attainableVertices gamma eta))).sum_mem hw0 hw1
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hx : x = ((2 * al - 1) * (1 - z) + (2 * be - 1) * (1 + z)) / 2 := by linarith
  have hy : y = ((2 * al - 1) * (1 - z) - (2 * be - 1) * (1 + z)) / 2 := by linarith
  unfold attainableRegion
  convert key using 1
  funext i
  rw [hx, hy, ht]
  cases i using f3 <;>
  · simp [w, Fin.sum_univ_eight, attainableVertices, ← hb, ← hr]
    ring

lemma sqrt_facts {gamma eta : ℝ} (h1 : gamma < 1) (he : eta ≤ gamma) :
    Real.sqrt (1 - eta) * Real.sqrt ((1 - gamma) / (1 - eta)) = Real.sqrt (1 - gamma) ∧
    (1 - eta) * Real.sqrt ((1 - gamma) / (1 - eta)) ^ 2 = 1 - gamma := by
  have h : 0 < 1 - eta := by linarith
  constructor
  · rw [← Real.sqrt_mul h.le, mul_div_cancel₀ _ h.ne']
  · rw [Real.sq_sqrt (div_nonneg (by linarith) h.le), mul_div_cancel₀ _ h.ne']

/-- matching of the protocol with the Pauli-damping normal form -/
lemma match_eq (gamma eta : ℝ) (u : Bool) (q : BlochCoordinates) (h1 : gamma < 1) (he : eta ≤ gamma)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p)
    (hs : gamma * sCoordinate p 2 0 = sgu u * eta)
    (q0 : q 0 = Real.sqrt ((1 - gamma) / (1 - eta)) * sCoordinate p 0 1)
    (q1 : q 1 = sgu u * (Real.sqrt ((1 - gamma) / (1 - eta)) * sCoordinate p 1 2))
    (q2 : q 2 = sgu u * (Real.sqrt ((1 - gamma) / (1 - eta)) ^ 2 * sCoordinate p 2 3)) :
    noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping gamma)) p = pauliDamping u eta q := by
  obtain ⟨e1, e2⟩ := sqrt_facts h1 he
  rw [noisy_AD gamma p hp, pauliDamping_eq, hs, q0, q1, q2]
  have k0 : Real.sqrt (1 - eta) * (Real.sqrt ((1 - gamma) / (1 - eta)) * sCoordinate p 0 1) =
      Real.sqrt (1 - gamma) * sCoordinate p 0 1 := by rw [← mul_assoc, e1]
  have k1 : Real.sqrt (1 - eta) * (Real.sqrt ((1 - gamma) / (1 - eta)) * sCoordinate p 1 2) =
      Real.sqrt (1 - gamma) * sCoordinate p 1 2 := by rw [← mul_assoc, e1]
  have k2 : (1 - eta) * (Real.sqrt ((1 - gamma) / (1 - eta)) ^ 2 * sCoordinate p 2 3) =
      (1 - gamma) * sCoordinate p 2 3 := by rw [← mul_assoc, e2]
  cases u
  · simp only [sgu, Bool.false_eq_true, if_false, one_mul, k0, k1, k2]
  · simp only [sgu, if_true, neg_mul, one_mul, mul_neg, neg_neg, k0, k1, k2]

theorem solution :
    (∀ gamma : ℝ, 0 < gamma → gamma < 1 → ∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping gamma)) E ↔
        ∃ u : Bool, ∃ eta : ℝ, ∃ q : BlochCoordinates,
          0 ≤ eta ∧ eta ≤ gamma ∧ q ∈ attainableRegion gamma eta ∧
          E = pauliDamping u eta q)) ∧
    (∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping 0)) E ↔ IsPauli E)) ∧
    (∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping 1)) E ↔
        ∃ z : ℝ, -1 ≤ z ∧ z ≤ 1 ∧ E = axialReplacement z)) := by
  refine ⟨fun gamma h0 h1 E _ => ⟨?_, ?_⟩, fun E _ => sim_zero E, fun E _ => sim_one E⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨⟨t0, t1, t2, t3⟩, a, b, c, d⟩ := S_all p hp
    have main : ∀ u : Bool, 0 ≤ sgu u * sCoordinate p 2 0 → ∃ eta : ℝ, ∃ q : BlochCoordinates,
          0 ≤ eta ∧ eta ≤ gamma ∧ q ∈ attainableRegion gamma eta ∧
          noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping gamma)) p = pauliDamping u eta q := by
      intro u hu
      have hle : sgu u * sCoordinate p 2 0 ≤ 1 := by
        cases u <;> simp only [sgu, Bool.false_eq_true, if_false, if_true] <;> linarith
      have he : gamma * (sgu u * sCoordinate p 2 0) ≤ gamma := by nlinarith
      have hb : 1 - sgu u * sCoordinate p 2 0 = 1 - gamma * (sgu u * sCoordinate p 2 0) / gamma := by
        rw [mul_div_cancel_left₀ _ h0.ne']
      refine ⟨gamma * (sgu u * sCoordinate p 2 0), _, mul_nonneg h0.le hu, he,
        region_mem gamma _ _ _ (sCoordinate p 0 1) (sgu u * sCoordinate p 1 2)
          (sgu u * sCoordinate p 2 3) hb rfl ?_ ?_ ?_, ?_⟩
      · cases u <;> simp only [sgu, Bool.false_eq_true, if_false, if_true] <;>
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · cases u <;> simp only [sgu, Bool.false_eq_true, if_false, if_true] <;> linarith
      · cases u <;> simp only [sgu, Bool.false_eq_true, if_false, if_true] <;> linarith
      · refine match_eq gamma _ u _ h1 he p hp ?_ ?_ ?_ ?_
        · cases u <;> simp [sgu]
        · simp
        · simp; ring
        · simp; ring
    rcases le_total 0 (sCoordinate p 2 0) with h | h
    · exact ⟨false, main false (by simpa [sgu] using h)⟩
    · exact ⟨true, main true (by simpa [sgu] using h)⟩
  · rintro ⟨u, eta, q, e0, e1, hq, rfl⟩
    have hb1 : 1 - eta / gamma ≤ 1 := by
      have := div_nonneg e0 h0.le
      linarith
    have hb0 : 0 ≤ 1 - eta / gamma := by
      have := (div_le_one h0).mpr e1
      linarith
    obtain ⟨p, hp, s0, q0, q1, q2⟩ := region_good u gamma eta _ _ rfl rfl hb0 hb1 hq
    refine ⟨p, hp, match_eq gamma eta u q h1 e1 p hp ?_ q0 q1 q2⟩
    rw [s0]
    field_simp
    ring

