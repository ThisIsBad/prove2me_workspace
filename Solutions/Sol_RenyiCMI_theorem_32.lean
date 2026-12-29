import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.Def_RenyiCMI_Basic
import Definitions.Def_RenyiCMI_Core
import Definitions.Def_RenyiCMI_Optimized

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace RCMIH
open RenyiCMI
set_option linter.unusedSectionVars false

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_herm {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => ((f (hX.eigenvalues i) : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hX.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma cfc_mul_herm {X : Matrix n n ℂ} (hX : X.IsHermitian) (f g : ℝ → ℝ) :
    cfc f X * cfc g X = cfc (fun x => f x * g x) X := by
  rw [cfc_mul f g X (Set.Finite.continuousOn X.finite_real_spectrum f)
    (Set.Finite.continuousOn X.finite_real_spectrum g)]

lemma udv_apply (U V : Matrix n n ℂ) (d : n → ℂ) (i j : n) :
    (U * diagonal d * V) i j = ∑ k, U i k * d k * V k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.mul_diagonal]

/-- entrywise matrix derivative -/
def MHD {m : Type} (M : ℝ → Matrix m m ℂ) (M' : Matrix m m ℂ) (t : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t

lemma MHD.mul {m : Type} [Fintype m] {M N : ℝ → Matrix m m ℂ} {M' N' : Matrix m m ℂ} {t : ℝ}
    (hM : MHD M M' t) (hN : MHD N N' t) :
    MHD (fun s => M s * N s) (M' * N t + M t * N') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _ => (hM i k).mul (hN k j))

lemma MHD.const {m : Type} (C : Matrix m m ℂ) (t : ℝ) : MHD (fun _ => C) 0 t :=
  fun i j => hasDerivAt_const t (C i j)

lemma MHD.trace {m : Type} [Fintype m] {M : ℝ → Matrix m m ℂ} {M' : Matrix m m ℂ} {t : ℝ}
    (h : MHD M M' t) : HasDerivAt (fun s => (M s).trace) M'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum (fun i _ => h i i)

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t := by
  have C : HasFDerivAt Complex.re Complex.reCLM (f t) := Complex.reCLM.hasFDerivAt
  simpa using! (C.comp t h.hasFDerivAt).hasDerivAt

lemma MHD.congr_deriv {m : Type} {M : ℝ → Matrix m m ℂ} {M' M'' : Matrix m m ℂ} {t : ℝ}
    (h : MHD M M' t) (e : M' = M'') : MHD M M'' t := e ▸ h

/-- derivative of the generalized power in the exponent -/
lemma MHD_gpow {X : Matrix n n ℂ} (hX : X.PosSemidef) {e : ℝ → ℝ} {e' t : ℝ}
    (he : HasDerivAt e e' t) :
    MHD (fun s => gpow X (e s))
      (e' • cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (e t))) X) t := by
  intro i j
  simp only [gpow]
  simp only [cfc_herm hX.isHermitian, udv_apply, Matrix.smul_apply, Finset.smul_sum]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  have hk : 0 ≤ hX.isHermitian.eigenvalues k := hX.eigenvalues_nonneg k
  have hd : HasDerivAt (fun s : ℝ => (((if hX.isHermitian.eigenvalues k = 0 then 0
      else hX.isHermitian.eigenvalues k ^ (e s) : ℝ)) : ℂ))
      (((e' * (Real.log (hX.isHermitian.eigenvalues k) *
        (if hX.isHermitian.eigenvalues k = 0 then 0
          else hX.isHermitian.eigenvalues k ^ (e t)))) : ℝ) : ℂ) t := by
    by_cases h0 : hX.isHermitian.eigenvalues k = 0
    · simp only [h0, if_true, mul_zero, Complex.ofReal_zero]
      exact hasDerivAt_const t _
    · simp only [h0, if_false]
      have hpos : 0 < hX.isHermitian.eigenvalues k := lt_of_le_of_ne hk (Ne.symm h0)
      have h1 := ((Real.hasStrictDerivAt_const_rpow hpos (e t)).hasDerivAt.comp t he)
      have h2 := h1.ofReal_comp
      exact h2.congr_deriv (by push_cast; ring)
  have := (hd.const_mul ((hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ) i k)).mul_const
    ((star (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) k j)
  refine this.congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring



variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

lemma onAC_mul (M N : Matrix (A × C) (A × C) ℂ) : onAC B (M * N) = onAC B M * onAC B N := by
  ext x y
  simp only [onAC, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_zero]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    simp [h]
  · symm
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero
      (fun c _ => ?_)))
    by_cases h1 : x.2.1 = b
    · subst h1; simp [h]
    · simp [h1]

lemma onAC_conjTranspose (M : Matrix (A × C) (A × C) ℂ) : (onAC B M)ᴴ = onAC B Mᴴ := by
  ext x y
  simp only [onAC, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

lemma onAC_smul (c : ℝ) (M : Matrix (A × C) (A × C) ℂ) : onAC B (c • M) = c • onAC B M := by
  ext x y
  simp only [onAC, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma onAC_neg (M : Matrix (A × C) (A × C) ℂ) : onAC B (-M) = -onAC B M := by
  ext x y
  simp only [onAC, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma idT_mul (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type} [Fintype Y]
    (M N : Matrix Y Y ℂ) : idT Z (M * N) = idT Z M * idT Z N := by
  simp only [idT]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma idT_conjTranspose (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type}
    (M : Matrix Y Y ℂ) : (idT Z M)ᴴ = idT Z Mᴴ := by
  simp only [idT]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma idT_smul (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type} (c : ℝ)
    (M : Matrix Y Y ℂ) : idT Z (c • M) = c • idT Z M := by
  ext x y
  simp [idT, Matrix.kroneckerMap_apply]
  ring

lemma idT_neg (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type}
    (M : Matrix Y Y ℂ) : idT Z (-M) = -idT Z M := by
  ext x y
  simp [idT, Matrix.kroneckerMap_apply]

/-- support lemma -/
lemma proj_mul_of_supp {m : Type} [Fintype m] [DecidableEq m] (ρ M P : Matrix m m ℂ)
    (h : suppLE ρ M) (hP : P * M = M) : P * ρ = ρ := by
  ext i j
  have hm : ρ.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := h (LinearMap.mem_range_self _ _)
  obtain ⟨v, hv⟩ := hm
  simp only [Matrix.mulVecLin_apply] at hv
  have e1 : (P * ρ) *ᵥ (Pi.single j 1) = ρ *ᵥ (Pi.single j 1) := by
    rw [← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_mulVec, hP]
  have := congrFun e1 i
  simpa [Matrix.mulVec_single_one] using this

lemma mul_proj_of_herm {m : Type} [Fintype m] (ρ P : Matrix m m ℂ) (hρ : ρ.IsHermitian)
    (hPh : P.IsHermitian) (h : P * ρ = ρ) : ρ * P = ρ := by
  have := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hρ.eq, hPh.eq] at this
  exact this


section gp
variable {n : Type} [Fintype n] [DecidableEq n]

lemma gpow_herm (X : Matrix n n ℂ) (p : ℝ) : (gpow X p).IsHermitian :=
  (cfc_predicate _ _ : IsSelfAdjoint _)

lemma gpow_one_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) : gpow X 1 = X := by
  unfold gpow
  have : (fun x : ℝ => if x = 0 then 0 else x ^ (1:ℝ)) = fun x => x := by
    funext x; split_ifs with h <;> simp [h]
  rw [this, cfc_id' ℝ X (p := IsSelfAdjoint) hX]

lemma gpow_zero_mul {X : Matrix n n ℂ} (hX : X.IsHermitian) : gpow X 0 * X = X := by
  have h := cfc_mul_herm hX (fun x : ℝ => if x = 0 then 0 else x ^ (0:ℝ)) (fun x => x)
  rw [cfc_id' ℝ X (p := IsSelfAdjoint) hX] at h
  unfold gpow; rw [h]
  have : (fun x : ℝ => (if x = 0 then 0 else x ^ (0:ℝ)) * x) = fun x => x := by
    funext x; split_ifs with h <;> simp [h]
  rw [this, cfc_id' ℝ X (p := IsSelfAdjoint) hX]

lemma cfc_logg0 (X : Matrix n n ℂ) :
    cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (0:ℝ))) X = mlog X := by
  unfold mlog
  have : (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (0:ℝ))) = Real.log := by
    funext x; split_ifs with h <;> simp [h]
  rw [this]

lemma cfc_logg1 {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (1:ℝ))) X = mlog X * X := by
  have h := cfc_mul_herm hX Real.log (fun x => x)
  rw [cfc_id' ℝ X (p := IsSelfAdjoint) hX] at h
  unfold mlog; rw [h]
  have : (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (1:ℝ))) = fun x => Real.log x * x := by
    funext x; split_ifs with h <;> simp [h]
  rw [this]

end gp

lemma MHD_onAC {M : ℝ → Matrix (A × C) (A × C) ℂ} {M' : Matrix (A × C) (A × C) ℂ} {t : ℝ}
    (h : MHD M M' t) : MHD (fun s => onAC B (M s)) (onAC B M') t := by
  intro x y
  simp only [onAC, Matrix.of_apply]
  split_ifs
  · exact h _ _
  · exact hasDerivAt_const t _

lemma MHD_idT (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type} {M : ℝ → Matrix Y Y ℂ}
    {M' : Matrix Y Y ℂ} {t : ℝ} (h : MHD M M' t) : MHD (fun s => idT Z (M s)) (idT Z M') t := by
  intro x y
  simp only [idT, Matrix.kroneckerMap_apply]
  exact (h x.2 y.2).const_mul _

/-- derivative of a slot power -/
noncomputable def slotD (s : Slot) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (c p : ℝ) : Matrix (A × B × C) (A × B × C) ℂ :=
  match s with
  | .tau => onAC B (c • cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ p)) τ)
  | .omega => onC A B ((-c) • cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ (-p))) ω)
  | .theta => onBC A (c • cfc (fun x : ℝ => Real.log x * (if x = 0 then 0 else x ^ p)) θ)

noncomputable def Lsl (s : Slot) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  match s with
  | .tau => onAC B (mlog τ)
  | .omega => -(onC A B (mlog ω))
  | .theta => onBC A (mlog θ)

lemma MHD_slotPow (s : Slot) {τ : Matrix (A × C) (A × C) ℂ} {ω : Matrix C C ℂ}
    {θ : Matrix (B × C) (B × C) ℂ} (hτ : τ.PosSemidef) (hω : ω.PosSemidef) (hθ : θ.PosSemidef)
    {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    MHD (fun α => slotPow s τ ω θ (u α)) (slotD s τ ω θ u' (u t)) t := by
  cases s
  · exact MHD_onAC (MHD_gpow hτ hu)
  · exact MHD_idT A (MHD_idT B (MHD_gpow hω hu.neg))
  · exact MHD_idT A (MHD_gpow hθ hu)

lemma slotD_zero (s : Slot) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) (c : ℝ) :
    slotD s τ ω θ c 0 = c • Lsl s τ ω θ := by
  cases s
  · simp only [slotD, Lsl, cfc_logg0, onAC_smul]
  · simp only [slotD, Lsl, neg_zero, cfc_logg0, onC, neg_smul, idT_neg, idT_smul, smul_neg]
  · simp only [slotD, Lsl, cfc_logg0, onBC, idT_smul]

lemma slot_proj (s : Slot) {ρ : Matrix (A × B × C) (A × B × C) ℂ} {τ : Matrix (A × C) (A × C) ℂ}
    {ω : Matrix C C ℂ} {θ : Matrix (B × C) (B × C) ℂ} (hρ : ρ.IsHermitian) (hτ : τ.IsHermitian)
    (hω : ω.IsHermitian) (hθ : θ.IsHermitian) (hs : SuppCond ρ τ θ ω) :
    slotPow s τ ω θ 0 * ρ = ρ ∧ ρ * slotPow s τ ω θ 0 = ρ := by
  have key : ∀ P M : Matrix (A × B × C) (A × B × C) ℂ, suppLE ρ M → P * M = M → P.IsHermitian →
      P * ρ = ρ ∧ ρ * P = ρ := fun P M h1 h2 h3 =>
    ⟨proj_mul_of_supp ρ M P h1 h2, mul_proj_of_herm ρ P hρ h3 (proj_mul_of_supp ρ M P h1 h2)⟩
  cases s
  · refine key _ (onAC B τ) hs.1 ?_ ?_
    · show onAC B (gpow τ 0) * onAC B τ = onAC B τ
      rw [← onAC_mul, gpow_zero_mul hτ]
    · show (onAC B (gpow τ 0))ᴴ = onAC B (gpow τ 0)
      rw [onAC_conjTranspose, (gpow_herm τ 0).eq]
  · refine key _ (onC A B ω) hs.2.2 ?_ ?_
    · show onC A B (gpow ω (-0)) * onC A B ω = onC A B ω
      rw [neg_zero]; simp only [onC]; rw [← idT_mul, ← idT_mul, gpow_zero_mul hω]
    · show (onC A B (gpow ω (-0)))ᴴ = onC A B (gpow ω (-0))
      simp only [onC]; rw [idT_conjTranspose, idT_conjTranspose, (gpow_herm ω _).eq]
  · refine key _ (onBC A θ) hs.2.1 ?_ ?_
    · show onBC A (gpow θ 0) * onBC A θ = onBC A θ
      simp only [onBC]; rw [← idT_mul, gpow_zero_mul hθ]
    · show (onBC A (gpow θ 0))ᴴ = onBC A (gpow θ 0)
      simp only [onBC]; rw [idT_conjTranspose, (gpow_herm θ _).eq]

lemma MHD.five {m : Type} [Fintype m] {F1 F2 F3 : ℝ → Matrix m m ℂ} {D1 D2 D3 : Matrix m m ℂ}
    {t : ℝ} (h1 : MHD F1 D1 t) (h2 : MHD F2 D2 t) (h3 : MHD F3 D3 t) :
    MHD (fun s => F1 s * F2 s * F3 s * F2 s * F1 s)
      (D1 * F2 t * F3 t * F2 t * F1 t + F1 t * D2 * F3 t * F2 t * F1 t +
        F1 t * F2 t * D3 * F2 t * F1 t + F1 t * F2 t * F3 t * D2 * F1 t +
        F1 t * F2 t * F3 t * F2 t * D1) t := by
  refine ((((h1.mul h2).mul h3).mul h2).mul h1).congr_deriv ?_
  simp only [add_mul, mul_add, Matrix.mul_assoc]

lemma tr_right {m : Type} [Fintype m] (Y P : Matrix m m ℂ) (h : P * Y = Y) :
    (Y * P).trace = Y.trace := by
  rw [Matrix.trace_mul_comm, h]

lemma trace5 {m : Type} [Fintype m] (ρ P1 P2 P3 L1 L2 L3 : Matrix m m ℂ)
    (h1l : ρ * P1 = ρ) (h1r : P1 * ρ = ρ) (h2l : ρ * P2 = ρ) (h2r : P2 * ρ = ρ)
    (h3l : ρ * P3 = ρ) (h3r : P3 * ρ = ρ) :
    (ρ * (L1 * P2 * P3 * P2 * P1 + P1 * L2 * P3 * P2 * P1 + P1 * P2 * L3 * P2 * P1 +
      P1 * P2 * P3 * L2 * P1 + P1 * P2 * P3 * P2 * L1)).trace =
      2 * (ρ * L1).trace + 2 * (ρ * L2).trace + (ρ * L3).trace := by
  simp only [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, h1l, h2l, h3l]
  rw [tr_right _ P1 (by simp only [← Matrix.mul_assoc, h1r]),
    tr_right _ P2 (by simp only [← Matrix.mul_assoc, h2r]),
    tr_right _ P3 (by simp only [← Matrix.mul_assoc, h3r]),
    tr_right _ P2 (by simp only [← Matrix.mul_assoc, h2r])]
  rw [tr_right _ P1 (by simp only [← Matrix.mul_assoc, h1r]),
    tr_right _ P2 (by simp only [← Matrix.mul_assoc, h2r]),
    tr_right _ P3 (by simp only [← Matrix.mul_assoc, h3r])]
  rw [tr_right _ P1 (by simp only [← Matrix.mul_assoc, h1r]),
    tr_right _ P2 (by simp only [← Matrix.mul_assoc, h2r])]
  rw [tr_right _ P1 (by simp only [← Matrix.mul_assoc, h1r])]
  ring

lemma ereal_limit {Q : ℝ → ℝ} {d : ℝ} (hQ : HasDerivAt Q d 1) (h1 : Q 1 = 1) :
    Tendsto (fun α : ℝ => (((α - 1)⁻¹ : ℝ) : EReal) * elog (Q α)) (𝓝[≠] 1) (𝓝 (d : EReal)) := by
  have ht : Tendsto Q (𝓝 1) (𝓝 1) := by
    have := hQ.continuousAt.tendsto; rwa [h1] at this
  have hpos : ∀ᶠ α in 𝓝 (1:ℝ), 0 < Q α := ht.eventually (lt_mem_nhds zero_lt_one)
  have hlog : HasDerivAt (fun α => Real.log (Q α)) (d / Q 1) 1 := hQ.log (by rw [h1]; norm_num)
  rw [h1, div_one] at hlog
  have hs := hasDerivAt_iff_tendsto_slope.mp hlog
  have hc := (continuous_coe_real_ereal.tendsto d).comp hs
  refine hc.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hpos] with α hα
  simp only [Function.comp, slope_def_field, h1, Real.log_one, sub_zero, elog, if_pos hα]
  rw [← EReal.coe_mul]
  congr 1
  ring

lemma absorb {m : Type} [Fintype m] (Y ρ P : Matrix m m ℂ) (h : ρ * P = ρ) : Y * ρ * P = Y * ρ := by
  rw [Matrix.mul_assoc, h]

lemma Lsl_sum (o : RenyiCMI.Ordering) (τ : Matrix (A × C) (A × C) ℂ) (ω : Matrix C C ℂ)
    (θ : Matrix (B × C) (B × C) ℂ) :
    Lsl o.slots.1 τ ω θ + Lsl o.slots.2.1 τ ω θ + Lsl o.slots.2.2 τ ω θ =
      onAC B (mlog τ) - onC A B (mlog ω) + onBC A (mlog θ) := by
  cases o <;> simp only [RenyiCMI.Ordering.slots, Lsl] <;> abel

section t20h
variable {n : Type} [Fintype n] [DecidableEq n]

lemma trace_cfc_herm {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace = ∑ i, ((f (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_herm hX, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem (SetLike.coe_mem hX.eigenvectorUnitary), Matrix.one_mul,
    Matrix.trace_diagonal]

lemma trace_re_eq_sum {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    X.trace.re = ∑ i, hX.eigenvalues i := by
  have htr := trace_cfc_herm hX (fun x => x)
  rw [cfc_id' ℝ X (p := IsSelfAdjoint) hX] at htr
  rw [htr, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma eig_le_trace {X : Matrix n n ℂ} (hX : X.PosSemidef) (i : n) :
    hX.isHermitian.eigenvalues i ≤ X.trace.re := by
  rw [trace_re_eq_sum hX.isHermitian]
  exact Finset.single_le_sum (f := fun j => hX.isHermitian.eigenvalues j)
    (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma spec_sub_Icc {X : Matrix n n ℂ} (hX : X.PosSemidef) (R : ℝ) (hR : X.trace.re ≤ R) :
    spectrum ℝ X ⊆ Set.Icc 0 R := by
  rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact ⟨hX.eigenvalues_nonneg i, le_trans (eig_le_trace hX i) hR⟩

lemma gpow_psd {X : Matrix n n ℂ} (hX : X.PosSemidef) (p : ℝ) : (gpow X p).PosSemidef := by
  unfold gpow
  rw [cfc_herm hX.isHermitian]
  have hd : (diagonal (fun i => (((if hX.isHermitian.eigenvalues i = 0 then 0
      else hX.isHermitian.eigenvalues i ^ p : ℝ)) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have : (0:ℝ) ≤ (if hX.isHermitian.eigenvalues i = 0 then 0
        else hX.isHermitian.eigenvalues i ^ p) := by
      split_ifs
      · exact le_refl _
      · exact Real.rpow_nonneg (hX.eigenvalues_nonneg i) p
    exact_mod_cast this
  have := hd.conjTranspose_mul_mul_same (star (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ))
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at this

lemma gpow_zero_pd {X : Matrix n n ℂ} (hX : X.PosDef) : gpow X 0 = 1 := by
  unfold gpow
  rw [cfc_herm hX.isHermitian]
  have : (fun i => (((if hX.isHermitian.eigenvalues i = 0 then 0
      else hX.isHermitian.eigenvalues i ^ (0:ℝ) : ℝ)) : ℂ)) = fun _ => 1 := by
    funext i
    have := hX.eigenvalues_pos i
    rw [if_neg this.ne']; simp
  rw [this, Matrix.diagonal_one, Matrix.mul_one,
    Unitary.mul_star_self_of_mem (SetLike.coe_mem hX.isHermitian.eigenvectorUnitary)]

lemma spec_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) : ∀ x ∈ spectrum ℝ X, 0 ≤ x := by
  rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hX.eigenvalues_nonneg i

lemma gpow_half_sq {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    gpow X (1 / 2) * gpow X (1 / 2) = X := by
  unfold gpow
  rw [cfc_mul_herm hX.isHermitian]
  conv_rhs => rw [← cfc_id' ℝ X (p := IsSelfAdjoint) hX.isHermitian]
  refine cfc_congr (fun x hx => ?_)
  have h0 := spec_nonneg hX x hx
  split_ifs with h
  · simp [h]
  · rw [← Real.rpow_add (lt_of_le_of_ne h0 (Ne.symm h))]; norm_num

end t20h

lemma onAC_one : onAC B (1 : Matrix (A × C) (A × C) ℂ) = 1 := by
  ext x y
  simp only [onAC, Matrix.of_apply, Matrix.one_apply]
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  simp only [Prod.mk.injEq]
  by_cases hb : b = b' <;> simp [hb]

lemma idT_one (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type} [DecidableEq Y] :
    idT Z (1 : Matrix Y Y ℂ) = 1 := by
  simp only [idT, Matrix.one_kronecker_one]

lemma slotPow_zero_pd (s : Slot) {τ : Matrix (A × C) (A × C) ℂ} {ω : Matrix C C ℂ}
    {θ : Matrix (B × C) (B × C) ℂ} (hτ : τ.PosDef) (hω : ω.PosDef) (hθ : θ.PosDef) :
    slotPow s τ ω θ 0 = 1 := by
  cases s
  · show onAC B (gpow τ 0) = 1
    rw [gpow_zero_pd hτ, onAC_one]
  · show onC A B (gpow ω (-0)) = 1
    rw [neg_zero, gpow_zero_pd hω]; simp only [onC, idT_one]
  · show onBC A (gpow θ 0) = 1
    rw [gpow_zero_pd hθ]; simp only [onBC, idT_one]

lemma onAC_eq_sub (X : Matrix (A × C) (A × C) ℂ) :
    onAC B X = ((1 : Matrix B B ℂ) ⊗ₖ X).submatrix (fun x => (x.2.1, (x.1, x.2.2)))
      (fun x => (x.2.1, (x.1, x.2.2))) := by
  ext x y
  simp only [onAC, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

lemma slotPow_psd (s : Slot) {τ : Matrix (A × C) (A × C) ℂ} {ω : Matrix C C ℂ}
    {θ : Matrix (B × C) (B × C) ℂ} (hτ : τ.PosSemidef) (hω : ω.PosSemidef) (hθ : θ.PosSemidef)
    (t : ℝ) : (slotPow s τ ω θ t).PosSemidef := by
  cases s
  · show (onAC B (gpow τ t)).PosSemidef
    rw [onAC_eq_sub]
    exact (Matrix.PosSemidef.one.kronecker (gpow_psd hτ t)).submatrix _
  · show (onC A B (gpow ω (-t))).PosSemidef
    exact Matrix.PosSemidef.one.kronecker (Matrix.PosSemidef.one.kronecker (gpow_psd hω _))
  · show (onBC A (gpow θ t)).PosSemidef
    exact Matrix.PosSemidef.one.kronecker (gpow_psd hθ _)

/-! scalar estimates -/

lemma expE (y : ℝ) : Real.exp y - 1 - y ≤ y ^ 2 * Real.exp |y| := by
  rcases le_or_gt |y| 1 with h | h
  · have h1 := Real.abs_exp_sub_one_sub_id_le h
    have h2 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    calc Real.exp y - 1 - y ≤ |Real.exp y - 1 - y| := le_abs_self _
      _ ≤ y ^ 2 := h1
      _ ≤ y ^ 2 * Real.exp |y| := le_mul_of_one_le_right (sq_nonneg y) h2
  · rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h ⊢
      have : 1 ≤ y ^ 2 := by nlinarith
      nlinarith [Real.exp_pos y]
    · rw [abs_of_neg hy] at h ⊢
      have h3 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.le
      have h4 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg y)]

lemma bound16 (L : ℝ) (hL : L ≤ 1) : L ^ 2 * Real.exp L * Real.exp (|L| / 2) ≤ 16 := by
  rcases le_or_gt 0 L with h | h
  · rw [abs_of_nonneg h]
    have e1 : Real.exp L * Real.exp (L / 2) = Real.exp (3 * L / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (3 * L / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp 2 < 9 := by
      have h9 := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hL2 : L ^ 2 ≤ 1 := by nlinarith
    calc L ^ 2 * Real.exp L * Real.exp (L / 2) = L ^ 2 * Real.exp (3 * L / 2) := by
          rw [mul_assoc, e1]
      _ ≤ 1 * 9 := by
          apply mul_le_mul hL2 (by linarith) (Real.exp_pos _).le (by norm_num)
      _ ≤ 16 := by norm_num
  · rw [abs_of_neg h]
    set s := -L with hs
    have hs0 : 0 < s := by linarith
    have e1 : Real.exp L * Real.exp (s / 2) = Real.exp (-s / 2) := by
      rw [← Real.exp_add]; congr 1; rw [hs]; ring
    have h1 : s / 4 ≤ Real.exp (s / 4) := by have := Real.add_one_le_exp (s / 4); linarith
    have h2 : (s / 4) ^ 2 ≤ Real.exp (s / 2) := by
      have : Real.exp (s / 2) = Real.exp (s / 4) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
      rw [this]; exact pow_le_pow_left₀ (by linarith) h1 2
    have h3 : Real.exp (-s / 2) * Real.exp (s / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hL2 : L ^ 2 = s ^ 2 := by rw [hs]; ring
    calc L ^ 2 * Real.exp L * Real.exp (s / 2) = s ^ 2 * Real.exp (-s / 2) := by
          rw [mul_assoc, e1, hL2]
      _ ≤ 16 := by nlinarith [Real.exp_pos (-s/2), Real.exp_pos (s/2),
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-s/2)).le]

lemma scal (μ p : ℝ) (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) (hp : |p - 1| ≤ 1 / 2) :
    |(if μ = 0 then 0 else μ ^ p) - μ - (p - 1) * (μ * Real.log μ)| ≤ 16 * (p - 1) ^ 2 := by
  rcases eq_or_lt_of_le hμ0 with h0 | hpos
  · subst h0; simp; positivity
  · rw [if_neg hpos.ne']
    set h := p - 1 with hh
    have hp' : p = 1 + h := by rw [hh]; ring
    set L := Real.log μ with hLdef
    have hμ : μ = Real.exp L := (Real.exp_log hpos).symm
    have hL1 : L ≤ 1 := by
      rw [hLdef]; have := Real.log_le_sub_one_of_pos hpos; linarith
    have hpow : μ ^ p = Real.exp L * Real.exp (h * L) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← hLdef, hp']; congr 1; ring
    have key : μ ^ p - μ - h * (μ * L) = Real.exp L * (Real.exp (h * L) - 1 - h * L) := by
      rw [hpow]; rw [hμ]; ring
    rw [key]
    have hnn : 0 ≤ Real.exp (h * L) - 1 - h * L := by
      have := Real.add_one_le_exp (h * L); linarith
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos L).le hnn)]
    have hE := expE (h * L)
    have hb := bound16 L hL1
    have habs : |h * L| ≤ |L| / 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg L, abs_nonneg h]
    have hexp : Real.exp |h * L| ≤ Real.exp (|L| / 2) := Real.exp_le_exp.mpr habs
    calc Real.exp L * (Real.exp (h * L) - 1 - h * L)
        ≤ Real.exp L * ((h * L) ^ 2 * Real.exp |h * L|) :=
          mul_le_mul_of_nonneg_left hE (Real.exp_pos L).le
      _ ≤ Real.exp L * ((h * L) ^ 2 * Real.exp (|L| / 2)) := by gcongr
      _ = h ^ 2 * (L ^ 2 * Real.exp L * Real.exp (|L| / 2)) := by ring
      _ ≤ h ^ 2 * 16 := mul_le_mul_of_nonneg_left hb (sq_nonneg h)
      _ = 16 * h ^ 2 := by ring

lemma trace_bound {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (hT : M.trace.re ≤ 2) (p : ℝ) (hp : |p - 1| ≤ 1 / 2) :
    |(gpow M p).trace.re - M.trace.re -
      (p - 1) * (cfc (fun x : ℝ => x * Real.log x) M).trace.re| ≤
      Fintype.card n * (16 * (p - 1) ^ 2) := by
  have hH := hM.isHermitian
  have e1 := trace_cfc_herm hH (fun x : ℝ => if x = 0 then 0 else x ^ p)
  have e3 := trace_cfc_herm hH (fun x : ℝ => x * Real.log x)
  have e2 := trace_re_eq_sum hH
  unfold gpow
  rw [e1, e3, e2]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc |∑ i, ((if hH.eigenvalues i = 0 then 0 else hH.eigenvalues i ^ p) - hH.eigenvalues i -
        (p - 1) * (hH.eigenvalues i * Real.log (hH.eigenvalues i)))|
      ≤ ∑ i, |(if hH.eigenvalues i = 0 then 0 else hH.eigenvalues i ^ p) - hH.eigenvalues i -
        (p - 1) * (hH.eigenvalues i * Real.log (hH.eigenvalues i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : n, 16 * (p - 1) ^ 2 := Finset.sum_le_sum (fun i _ =>
        scal _ p (hM.eigenvalues_nonneg i) (le_trans (eig_le_trace hM i) hT) hp)
    _ = Fintype.card n * (16 * (p - 1) ^ 2) := by simp

lemma MHD.tendsto {m : Type} {M : ℝ → Matrix m m ℂ} {M' : Matrix m m ℂ} {t : ℝ}
    (h : MHD M M' t) : Tendsto M (𝓝 t) (𝓝 (M t)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (h i j).continuousAt.tendsto

section cont
open scoped Matrix.Norms.L2Operator

lemma tendsto_cfc_xlogx {n : Type} [Fintype n] [DecidableEq n] {M : ℝ → Matrix n n ℂ}
    {ρ : Matrix n n ℂ} {l : Filter ℝ}
    (hM : Tendsto M l (𝓝 ρ)) (hpsd : ∀ᶠ α in l, (M α).PosSemidef ∧ (M α).trace.re ≤ 2)
    (hρ : ρ.PosSemidef) (hρt : ρ.trace.re ≤ 2) :
    Tendsto (fun α => (cfc (fun x : ℝ => x * Real.log x) (M α)).trace.re) l
      (𝓝 ((cfc (fun x : ℝ => x * Real.log x) ρ).trace.re)) := by
  have h := hM.cfc (s := Set.Icc (0:ℝ) 2) isCompact_Icc (fun x : ℝ => x * Real.log x)
    (hpsd.mono fun α h => spec_sub_Icc h.1 2 h.2) (hpsd.mono fun α h => h.1.isHermitian)
    (spec_sub_Icc hρ 2 hρt) hρ.isHermitian Real.continuous_mul_log.continuousOn
  exact (Complex.continuous_re.tendsto _).comp ((continuous_id.matrix_trace.tendsto _).comp h)

end cont

section ptl
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

def Emb (p : P) : Matrix (P × Q) Q ℂ := Matrix.of fun x q => if x = (p, q) then 1 else 0

def EmbT (p : P) : Matrix Q (P × Q) ℂ := Matrix.of fun q x => if x = (p, q) then 1 else 0

lemma embT_eq (p : P) : EmbT (Q := Q) p = (Emb (Q := Q) p)ᴴ := by
  ext q x
  simp only [EmbT, Emb, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma Emb_mul_apply {R : Type} (p : P) (M : Matrix Q R ℂ) (x : P × Q) (r : R) :
    (Emb (Q := Q) p * M) x r = if x.1 = p then M x.2 r else 0 := by
  rw [Matrix.mul_apply]
  simp only [Emb, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single x.2]
    · simp [Prod.ext_iff, h]
    · intro b _ hb; simp only [Prod.ext_iff, h, true_and]; rw [if_neg (Ne.symm hb)]
    · simp
  · refine Finset.sum_eq_zero (fun z _ => ?_)
    rw [if_neg]; intro hx; exact h (by rw [hx])

lemma mul_EmbT_apply {R : Type} (M : Matrix R Q ℂ) (p : P) (r : R) (y : P × Q) :
    (M * EmbT (Q := Q) p) r y = if y.1 = p then M r y.2 else 0 := by
  rw [Matrix.mul_apply]
  simp only [EmbT, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single y.2]
    · simp [Prod.ext_iff, h]
    · intro b _ hb; simp only [Prod.ext_iff, h, true_and]; rw [if_neg (Ne.symm hb)]
    · simp
  · refine Finset.sum_eq_zero (fun z _ => ?_)
    rw [if_neg]; intro hx; exact h (by rw [hx])

lemma EmbT_mul_apply {R : Type} (p : P) (M : Matrix (P × Q) R ℂ) (q : Q) (r : R) :
    (EmbT (Q := Q) p * M) q r = M (p, q) r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p, q)]
  · simp [EmbT]
  · intro b _ hb; simp [EmbT, hb]
  · simp

lemma mul_Emb_apply {R : Type} (M : Matrix R (P × Q) ℂ) (p : P) (r : R) (q : Q) :
    (M * Emb (Q := Q) p) r q = M r (p, q) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (p, q)]
  · simp [Emb]
  · intro b _ hb; simp [Emb, hb]
  · simp

lemma ptl_eq_sum (X : Matrix (P × Q) (P × Q) ℂ) :
    WildeQIT.partialTraceLeft X =
      ∑ p, (EmbT (Q := Q) p * X : Matrix Q (P × Q) ℂ) * Emb (Q := Q) p := by
  ext q q'
  simp only [WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.sum_apply, mul_Emb_apply]
  exact Finset.sum_congr rfl fun p _ => (EmbT_mul_apply _ _ _ _).symm

lemma idT_eq_sum (Z : Matrix Q Q ℂ) :
    idT P Z = ∑ p, (Emb (Q := Q) p * Z : Matrix (P × Q) Q ℂ) * EmbT (Q := Q) p := by
  ext x y
  simp only [idT, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, mul_EmbT_apply,
    Emb_mul_apply]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single y.1]
  · simp [eq_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma ptl_psd {X : Matrix (P × Q) (P × Q) ℂ} (hX : X.PosSemidef) :
    (WildeQIT.partialTraceLeft X).PosSemidef := by
  rw [ptl_eq_sum]
  exact Matrix.posSemidef_sum _ (fun p _ => by rw [embT_eq]; exact hX.conjTranspose_mul_mul_same _)

lemma emb_inj (p : P) : Function.Injective (Emb (Q := Q) p).mulVec := by
  intro v w h
  funext q
  have := congrFun h (p, q)
  simpa [Matrix.mulVec, dotProduct, Emb, Matrix.of_apply] using this

lemma ptl_pd [Nonempty P] {X : Matrix (P × Q) (P × Q) ℂ} (hX : X.PosDef) :
    (WildeQIT.partialTraceLeft X).PosDef := by
  rw [ptl_eq_sum]
  obtain ⟨p0⟩ := ‹Nonempty P›
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  simp only [embT_eq]
  exact (hX.conjTranspose_mul_mul_same (emb_inj p0)).add_posSemidef
    (Matrix.posSemidef_sum _ (fun p _ => hX.posSemidef.conjTranspose_mul_mul_same _))

lemma trace_mul_idT (X : Matrix (P × Q) (P × Q) ℂ) (Z : Matrix Q Q ℂ) :
    (X * idT P Z).trace = (WildeQIT.partialTraceLeft X * Z).trace := by
  rw [idT_eq_sum, ptl_eq_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rfl

lemma trace_ptl (X : Matrix (P × Q) (P × Q) ℂ) :
    (WildeQIT.partialTraceLeft X).trace = X.trace := by
  have := trace_mul_idT X (1 : Matrix Q Q ℂ)
  rw [idT_one, Matrix.mul_one, Matrix.mul_one] at this
  exact this.symm

lemma MHD_ptl {M : ℝ → Matrix (P × Q) (P × Q) ℂ} {M' : Matrix (P × Q) (P × Q) ℂ} {t : ℝ}
    (h : MHD M M' t) :
    MHD (fun s => WildeQIT.partialTraceLeft (M s)) (WildeQIT.partialTraceLeft M') t := by
  intro i j
  simp only [WildeQIT.partialTraceLeft, Matrix.of_apply]
  exact HasDerivAt.fun_sum (fun p _ => h _ _)

end ptl

lemma trace_sub_equiv {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix n n ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

lemma reindex_onAC (Z : Matrix (A × C) (A × C) ℂ) :
    (onAC B Z).reindex (swapAB A B C) (swapAB A B C) = idT B Z := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, onAC, Matrix.of_apply, idT,
    Matrix.kroneckerMap_apply, Matrix.one_apply, swapAB, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp

lemma trace_mul_onAC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (Z : Matrix (A × C) (A × C) ℂ) :
    (ρ * onAC B Z).trace = (margAC ρ * Z).trace := by
  unfold margAC
  rw [← trace_mul_idT, ← reindex_onAC, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, trace_sub_equiv]

lemma trace_mul_onBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (Z : Matrix (B × C) (B × C) ℂ) :
    (ρ * onBC A Z).trace = (margBC ρ * Z).trace := trace_mul_idT ρ Z

lemma trace_mul_onC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (Z : Matrix C C ℂ) :
    (ρ * onC A B Z).trace = (margC ρ * Z).trace := by
  unfold onC margC
  rw [trace_mul_idT, trace_mul_idT]
  rfl

section ds
variable {m : Type} [Fintype m] [DecidableEq m]

lemma trace_ds {d e : m → ℂ} (W : Matrix m m ℂ) :
    (diagonal d * W * diagonal e * Wᴴ).trace = ∑ i, ∑ j, d i * e j * (W i j * star (W i j)) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]; ring

lemma trace_mul_cfc_re {Y Z : Matrix m m ℂ} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (f h : ℝ → ℝ) :
    (cfc f Y * cfc h Z).trace.re = ∑ i, ∑ j, f (hY.eigenvalues i) * h (hZ.eigenvalues j) *
      Complex.normSq (((star (hY.eigenvectorUnitary : Matrix m m ℂ)) *
        (hZ.eigenvectorUnitary : Matrix m m ℂ)) i j) := by
  rw [cfc_herm hY, cfc_herm hZ]
  set U := (hY.eigenvectorUnitary : Matrix m m ℂ)
  set V := (hZ.eigenvectorUnitary : Matrix m m ℂ)
  set Df := diagonal (fun i => ((f (hY.eigenvalues i) : ℝ) : ℂ))
  set Dh := diagonal (fun i => ((h (hZ.eigenvalues i) : ℝ) : ℂ))
  have e1 : (U * Df * star U * (V * Dh * star V)).trace =
      (Df * (star U * V) * Dh * (star U * V)ᴴ).trace := by
    rw [show U * Df * star U * (V * Dh * star V) = U * (Df * (star U * V) * Dh * star V) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm U]
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_star]
    simp only [Matrix.mul_assoc]
  rw [e1, trace_ds, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show star ((star U * V) i j) = (starRingEnd ℂ) ((star U * V) i j) from rfl, Complex.mul_conj]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

lemma ds_row {U V : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (hV : V ∈ Matrix.unitaryGroup m ℂ) (i : m) :
    ∑ j, Complex.normSq ((star U * V) i j) = 1 := by
  have h1 : (star U * V) * star (star U * V) = 1 := by
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V,
      Unitary.mul_star_self_of_mem hV, Matrix.one_mul, Unitary.star_mul_self_of_mem hU]
  have h2 := congrFun (congrFun h1 i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : (∑ j, ((Complex.normSq ((star U * V) i j) : ℝ) : ℂ)) = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.star_apply, ← Complex.mul_conj]; rfl
  exact_mod_cast h3

lemma ds_col {U V : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ)
    (hV : V ∈ Matrix.unitaryGroup m ℂ) (j : m) :
    ∑ i, Complex.normSq ((star U * V) i j) = 1 := by
  have h1 : star (star U * V) * (star U * V) = 1 := by
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      Unitary.mul_star_self_of_mem hU, Matrix.one_mul, Unitary.star_mul_self_of_mem hV]
  have h2 := congrFun (congrFun h1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : (∑ i, ((Complex.normSq ((star U * V) i j) : ℝ) : ℂ)) = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.star_apply, ← Complex.mul_conj, mul_comm]; rfl
  exact_mod_cast h3

end ds

lemma sc1 (y z α : ℝ) (hy : 0 ≤ y) (hz : 0 < z) (hα : 1 < α) :
    α * y ^ (1 / α) - (α - 1) * z ≤ y * z ^ (1 - α) := by
  set a := y ^ (1 / α) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hy _
  have hya : y = a ^ α := by
    rw [ha, ← Real.rpow_mul hy, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  have hb := one_add_mul_self_le_rpow_one_add (show (-1:ℝ) ≤ a / z - 1 by
    have : 0 ≤ a / z := div_nonneg ha0 hz.le
    linarith) hα.le
  rw [add_sub_cancel, Real.div_rpow ha0 hz.le] at hb
  have hzα : 0 < z ^ α := Real.rpow_pos_of_pos hz α
  have key : y * z ^ (1 - α) = z * (a ^ α / z ^ α) := by
    rw [hya, Real.rpow_sub hz, Real.rpow_one]; field_simp
  rw [key]
  have := mul_le_mul_of_nonneg_left hb hz.le
  have e : z * (1 + α * (a / z - 1)) = α * a - (α - 1) * z := by field_simp; ring
  linarith

lemma sc2 (y z α : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hα0 : 0 < α) (hα : α < 1) :
    y * (if z = 0 then 0 else z ^ (1 - α)) ≤ α * y ^ (1 / α) + (1 - α) * z := by
  have ha0 : 0 ≤ y ^ (1 / α) := Real.rpow_nonneg hy _
  split_ifs with h
  · rw [mul_zero]; nlinarith
  · have hya : y = (y ^ (1 / α)) ^ α := by
      rw [← Real.rpow_mul hy, one_div, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have := Real.geom_mean_le_arith_mean2_weighted hα0.le (by linarith : 0 ≤ 1 - α) ha0 hz
      (by ring)
    calc y * z ^ (1 - α) = (y ^ (1 / α)) ^ α * z ^ (1 - α) := by rw [← hya]
      _ ≤ α * y ^ (1 / α) + (1 - α) * z := this

lemma gfun_eq (y p : ℝ) (hy : 0 ≤ y) (hp : p ≠ 0) : (if y = 0 then 0 else y ^ p) = y ^ p := by
  split_ifs with h
  · rw [h, Real.zero_rpow hp]
  · rfl

section kin
variable {m : Type} [Fintype m] [DecidableEq m]

lemma key_ineq {Y σ : Matrix m m ℂ} (hY : Y.PosSemidef) (hσ : σ.PosDef) (hσt : σ.trace.re = 1)
    (α : ℝ) (hα : 0 < α) :
    (1 < α → α * (gpow Y (1 / α)).trace.re - (α - 1) ≤ (Y * gpow σ (1 - α)).trace.re) ∧
    (α < 1 → (Y * gpow σ (1 - α)).trace.re ≤ α * (gpow Y (1 / α)).trace.re + (1 - α)) := by
  have hYh := hY.isHermitian
  have hσh := hσ.isHermitian
  have hU := SetLike.coe_mem hYh.eigenvectorUnitary
  have hV := SetLike.coe_mem hσh.eigenvectorUnitary
  set w := fun i j => Complex.normSq (((star (hYh.eigenvectorUnitary : Matrix m m ℂ)) *
        (hσh.eigenvectorUnitary : Matrix m m ℂ)) i j) with hw
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i => ds_row hU hV i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j => ds_col hU hV j
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => Complex.normSq_nonneg _
  have hQ : (Y * gpow σ (1 - α)).trace.re = ∑ i, ∑ j, hYh.eigenvalues i *
      (if hσh.eigenvalues j = 0 then 0 else hσh.eigenvalues j ^ (1 - α)) * w i j := by
    have := trace_mul_cfc_re hYh hσh (fun x => x) (fun x : ℝ => if x = 0 then 0 else x ^ (1 - α))
    rw [cfc_id' ℝ Y (p := IsSelfAdjoint) hYh] at this
    exact this
  have hP : (gpow Y (1 / α)).trace.re = ∑ i, ∑ j, hYh.eigenvalues i ^ (1 / α) * w i j := by
    unfold gpow
    rw [trace_cfc_herm hYh, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hrow, mul_one, Complex.ofReal_re,
      gfun_eq _ _ (hY.eigenvalues_nonneg i) (by positivity)]
  have hS : (1:ℝ) = ∑ i, ∑ j, hσh.eigenvalues j * w i j := by
    rw [Finset.sum_comm, ← hσt, trace_re_eq_sum hσh]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum, hcol, mul_one]
  have e1 : ∑ i, ∑ j, (α * (hYh.eigenvalues i ^ (1 / α) * w i j) -
      (α - 1) * (hσh.eigenvalues j * w i j)) =
      α * (∑ i, ∑ j, hYh.eigenvalues i ^ (1 / α) * w i j) -
        (α - 1) * (∑ i, ∑ j, hσh.eigenvalues j * w i j) := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have e2 : ∑ i, ∑ j, (α * (hYh.eigenvalues i ^ (1 / α) * w i j) +
      (1 - α) * (hσh.eigenvalues j * w i j)) =
      α * (∑ i, ∑ j, hYh.eigenvalues i ^ (1 / α) * w i j) +
        (1 - α) * (∑ i, ∑ j, hσh.eigenvalues j * w i j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · intro h1
    have hsum : ∑ i, ∑ j, (α * (hYh.eigenvalues i ^ (1 / α) * w i j) -
        (α - 1) * (hσh.eigenvalues j * w i j)) ≤ ∑ i, ∑ j, hYh.eigenvalues i *
        (if hσh.eigenvalues j = 0 then 0 else hσh.eigenvalues j ^ (1 - α)) * w i j := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have hz := hσ.eigenvalues_pos j
      rw [if_neg hz.ne']
      have := sc1 _ _ α (hY.eigenvalues_nonneg i) hz h1
      nlinarith [hw0 i j]
    rw [e1, ← hS] at hsum
    rw [hQ, hP]; linarith
  · intro h1
    have hsum : ∑ i, ∑ j, hYh.eigenvalues i *
        (if hσh.eigenvalues j = 0 then 0 else hσh.eigenvalues j ^ (1 - α)) * w i j ≤
        ∑ i, ∑ j, (α * (hYh.eigenvalues i ^ (1 / α) * w i j) +
        (1 - α) * (hσh.eigenvalues j * w i j)) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have := sc2 _ _ α (hY.eigenvalues_nonneg i) (hσ.eigenvalues_pos j).le hα h1
      nlinarith [hw0 i j]
    rw [e2, ← hS] at hsum
    rw [hQ, hP]; linarith

lemma range_top_of_pd {M : Matrix m m ℂ} (hM : M.PosDef) : LinearMap.range M.mulVecLin = ⊤ :=
  LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hM.isUnit)

lemma suppLE_of_pd (X : Matrix m m ℂ) {M : Matrix m m ℂ} (hM : M.PosDef) : suppLE X M := by
  unfold suppLE; rw [range_top_of_pd hM]; exact le_top

end kin

lemma cyc5 {m : Type} [Fintype m] (R T O Θ : Matrix m m ℂ) :
    (R * (T * O * Θ * O * T)).trace = ((O * T * R * T * O) * Θ).trace := by
  rw [show R * (T * O * Θ * O * T) = (R * T * O * Θ * O) * T by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show T * (R * T * O * Θ * O) = (T * R * T * O * Θ) * O by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma Q_eq (ρ : Matrix (A × B × C) (A × B × C) ℂ) (τ : Matrix (A × C) (A × C) ℂ)
    (ω : Matrix C C ℂ) (σ : Matrix (B × C) (B × C) ℂ) (α : ℝ) :
    Qα .tau_omega_theta ρ τ ω σ α =
      (margBC (onC A B (gpow ω (-((1 - α) / 2))) * onAC B (gpow τ ((1 - α) / 2)) * gpow ρ α *
        onAC B (gpow τ ((1 - α) / 2)) * onC A B (gpow ω (-((1 - α) / 2)))) *
        gpow σ (1 - α)).trace.re := by
  unfold Qα
  rw [← trace_mul_onBC]
  show (gpow ρ α * (onAC B (gpow τ ((1 - α) / 2)) * onC A B (gpow ω (-((1 - α) / 2))) *
      onBC A (gpow σ (1 - α)) * onC A B (gpow ω (-((1 - α) / 2))) *
      onAC B (gpow τ ((1 - α) / 2)))).trace.re = _
  rw [cyc5]

lemma feas_pd [Nonempty A] {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosDef)
    {σ : Matrix (B × C) (B × C) ℂ} (hσ : σ.PosSemidef) (h : suppLE ρ (onBC A σ)) : σ.PosDef := by
  have h0 := h
  unfold suppLE at h0
  rw [range_top_of_pd hρ] at h0
  have h1 : LinearMap.range (onBC A σ).mulVecLin = ⊤ := top_le_iff.mp h0
  have h2 : IsUnit (onBC A σ) :=
    Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h1)
  have h3 : IsUnit σ.det := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp h2
    rw [onBC, idT, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul] at this
    exact (isUnit_pow_iff Fintype.card_ne_zero).mp this
  exact hσ.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr h3)

lemma onAC_pd {τ : Matrix (A × C) (A × C) ℂ} (hτ : τ.PosDef) : (onAC B τ).PosDef := by
  rw [onAC_eq_sub]
  refine (Matrix.PosDef.one.kronecker hτ).submatrix ?_
  intro x y h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact Prod.ext h2 (Prod.ext h1 h3)

section p8
variable {m : Type} [Fintype m] [DecidableEq m]

lemma ds_sum (w : m → m → ℝ) (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = 1)
    (u z : m → ℝ) (c1 c2 : ℝ) :
    ∑ i, ∑ j, (c1 * (u i * w i j) + c2 * (z j * w i j)) = c1 * ∑ i, u i + c2 * ∑ j, z j := by
  have h1 : ∑ i, ∑ j, u i * w i j = ∑ i, u i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hrow, mul_one]
  have h2 : ∑ i, ∑ j, z j * w i j = ∑ j, z j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.mul_sum, hcol, mul_one]
  rw [show ∑ i, ∑ j, (c1 * (u i * w i j) + c2 * (z j * w i j)) =
      c1 * ∑ i, ∑ j, u i * w i j + c2 * ∑ i, ∑ j, z j * w i j by
    simp only [Finset.sum_add_distrib, Finset.mul_sum], h1, h2]

lemma w_zero {Y σ : Matrix m m ℂ} (hY : Y.IsHermitian) (hσ : σ.IsHermitian) (hs : suppLE Y σ)
    (i j : m) (hi : hY.eigenvalues i ≠ 0) (hj : hσ.eigenvalues j = 0) :
    ((star (hY.eigenvectorUnitary : Matrix m m ℂ)) *
      (hσ.eigenvectorUnitary : Matrix m m ℂ)) i j = 0 := by
  set u : m → ℂ := ⇑(hY.eigenvectorBasis i) with hu_def
  set v : m → ℂ := ⇑(hσ.eigenvectorBasis j) with hv_def
  have hu : Y *ᵥ (((hY.eigenvalues i)⁻¹ : ℝ) • u) = u := by
    rw [Matrix.mulVec_smul, hY.mulVec_eigenvectorBasis, smul_smul, inv_mul_cancel₀ hi, one_smul]
  have hv : σ *ᵥ v = 0 := by
    rw [hσ.mulVec_eigenvectorBasis, hj, zero_smul]
  obtain ⟨w, hw⟩ := hs (LinearMap.mem_range.mpr ⟨_, hu⟩)
  simp only [Matrix.mulVecLin_apply] at hw
  have e : ((star (hY.eigenvectorUnitary : Matrix m m ℂ)) *
      (hσ.eigenvectorUnitary : Matrix m m ℂ)) i j = star u ⬝ᵥ v := by
    simp only [Matrix.mul_apply, Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply,
      dotProduct, Pi.star_apply, hu_def, hv_def]
  rw [e, ← hw, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hσ.eq, hv, dotProduct_zero]

lemma Q_sum {Y σ : Matrix m m ℂ} (hYh : Y.IsHermitian) (hσh : σ.IsHermitian) (p : ℝ) :
    (Y * gpow σ p).trace.re = ∑ i, ∑ j, hYh.eigenvalues i *
      (if hσh.eigenvalues j = 0 then 0 else hσh.eigenvalues j ^ p) *
      Complex.normSq (((star (hYh.eigenvectorUnitary : Matrix m m ℂ)) *
        (hσh.eigenvectorUnitary : Matrix m m ℂ)) i j) := by
  have := trace_mul_cfc_re hYh hσh (fun x => x) (fun x : ℝ => if x = 0 then 0 else x ^ p)
  rw [cfc_id' ℝ Y (p := IsSelfAdjoint) hYh] at this
  exact this

lemma T_sum {Y : Matrix m m ℂ} (hY : Y.PosSemidef) {α : ℝ} (hα : α ≠ 0) :
    (gpow Y (1 / α)).trace.re = ∑ i, hY.isHermitian.eigenvalues i ^ (1 / α) := by
  unfold gpow
  rw [trace_cfc_herm hY.isHermitian, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_re, gfun_eq _ _ (hY.eigenvalues_nonneg i) (one_div_ne_zero hα)]

lemma holder_ub {Y σ : Matrix m m ℂ} (hY : Y.PosSemidef) (hσ : σ.PosSemidef)
    (hσt : σ.trace.re = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Y * gpow σ (1 - α)).trace.re ≤ ((gpow Y (1 / α)).trace.re) ^ α := by
  have hYh := hY.isHermitian
  have hσh := hσ.isHermitian
  set w := fun i j => Complex.normSq (((star (hYh.eigenvectorUnitary : Matrix m m ℂ)) *
        (hσh.eigenvectorUnitary : Matrix m m ℂ)) i j) with hw
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i => ds_row (SetLike.coe_mem _) (SetLike.coe_mem _) i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j => ds_col (SetLike.coe_mem _) (SetLike.coe_mem _) j
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => Complex.normSq_nonneg _
  rw [Q_sum hYh hσh, T_sum hY hα0.ne']
  set y := hYh.eigenvalues
  set z := hσh.eigenvalues
  set T := ∑ i, y i ^ (1 / α) with hT
  have hy0 : ∀ i, 0 ≤ y i := hY.eigenvalues_nonneg
  have hS : (1:ℝ) = ∑ j, z j := by rw [← hσt, trace_re_eq_sum hσh]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hy0 i) (1 / α))
  rcases hT0.eq_or_lt with hTz | hTp
  · have hyz : ∀ i, y i = 0 := by
      intro i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Real.rpow_nonneg (hy0 i) (1 / α))).mp hTz.symm i (Finset.mem_univ _)
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hy0 i) (Ne.symm hne)) (1 / α)
      linarith
    rw [← hTz, Real.zero_rpow hα0.ne']
    apply le_of_eq
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [hyz i]; ring
  · set lam := (T ^ α)⁻¹ with hlam
    have hTa : 0 < T ^ α := Real.rpow_pos_of_pos hTp α
    have hlam0 : 0 < lam := inv_pos.mpr hTa
    have hl1 : lam ^ (1 / α) = T⁻¹ := by
      rw [hlam, Real.inv_rpow hTa.le, ← Real.rpow_mul hTp.le, mul_one_div_cancel hα0.ne',
        Real.rpow_one]
    set Q := ∑ i, ∑ j, y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j with hQ
    have hlQ : lam * Q ≤ 1 := by
      calc lam * Q = ∑ i, ∑ j, lam * (y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j) := by
            simp only [hQ, Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, (α * ((y i ^ (1 / α) * lam ^ (1 / α)) * w i j) +
              (1 - α) * (z j * w i j)) := by
            refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
            have h := sc2 (lam * y i) (z j) α (mul_nonneg hlam0.le (hy0 i))
              (hσ.eigenvalues_nonneg j) hα0 hα1
            rw [Real.mul_rpow hlam0.le (hy0 i)] at h
            have h2 := mul_le_mul_of_nonneg_right h (hw0 i j)
            calc lam * (y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j)
                = lam * y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j := by ring
              _ ≤ _ := h2
              _ = _ := by ring
        _ = α * ∑ i, y i ^ (1 / α) * lam ^ (1 / α) + (1 - α) * ∑ j, z j :=
            ds_sum w hrow hcol _ _ α (1 - α)
        _ = 1 := by
            rw [← hS, ← Finset.sum_mul, hl1, ← hT, mul_inv_cancel₀ hTp.ne']; ring
    calc Q = T ^ α * (lam * Q) := by rw [hlam, ← mul_assoc, mul_inv_cancel₀ hTa.ne', one_mul]
      _ ≤ T ^ α * 1 := mul_le_mul_of_nonneg_left hlQ hTa.le
      _ = T ^ α := mul_one _

lemma holder_lb {Y σ : Matrix m m ℂ} (hY : Y.PosSemidef) (hσ : σ.PosSemidef)
    (hσt : σ.trace.re = 1) {α : ℝ} (hα1 : 1 < α) (hs : suppLE Y σ) :
    ((gpow Y (1 / α)).trace.re) ^ α ≤ (Y * gpow σ (1 - α)).trace.re := by
  have hα0 : 0 < α := lt_trans one_pos hα1
  have hYh := hY.isHermitian
  have hσh := hσ.isHermitian
  set w := fun i j => Complex.normSq (((star (hYh.eigenvectorUnitary : Matrix m m ℂ)) *
        (hσh.eigenvectorUnitary : Matrix m m ℂ)) i j) with hw
  have hrow : ∀ i, ∑ j, w i j = 1 := fun i => ds_row (SetLike.coe_mem _) (SetLike.coe_mem _) i
  have hcol : ∀ j, ∑ i, w i j = 1 := fun j => ds_col (SetLike.coe_mem _) (SetLike.coe_mem _) j
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => Complex.normSq_nonneg _
  have hwz : ∀ i j, hYh.eigenvalues i ≠ 0 → hσh.eigenvalues j = 0 → w i j = 0 := by
    intro i j hi hj
    simp only [hw]
    rw [w_zero hYh hσh hs i j hi hj, map_zero]
  rw [Q_sum hYh hσh, T_sum hY hα0.ne']
  set y := hYh.eigenvalues
  set z := hσh.eigenvalues
  set T := ∑ i, y i ^ (1 / α) with hT
  have hy0 : ∀ i, 0 ≤ y i := hY.eigenvalues_nonneg
  have hz0 : ∀ j, 0 ≤ z j := hσ.eigenvalues_nonneg
  have hS : (1:ℝ) = ∑ j, z j := by rw [← hσt, trace_re_eq_sum hσh]
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hy0 i) (1 / α))
  have hg0 : ∀ j, 0 ≤ (if z j = 0 then 0 else z j ^ (1 - α)) := by
    intro j; split_ifs
    · exact le_refl _
    · exact Real.rpow_nonneg (hz0 j) _
  set Q := ∑ i, ∑ j, y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j with hQ
  rcases hT0.eq_or_lt with hTz | hTp
  · rw [← hTz, Real.zero_rpow hα0.ne']
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hy0 i) (hg0 j)) (hw0 i j)))
  · set lam := (T ^ α)⁻¹ with hlam
    have hTa : 0 < T ^ α := Real.rpow_pos_of_pos hTp α
    have hlam0 : 0 < lam := inv_pos.mpr hTa
    have hl1 : lam ^ (1 / α) = T⁻¹ := by
      rw [hlam, Real.inv_rpow hTa.le, ← Real.rpow_mul hTp.le, mul_one_div_cancel hα0.ne',
        Real.rpow_one]
    have hlQ : 1 ≤ lam * Q := by
      calc (1:ℝ) = α * ∑ i, y i ^ (1 / α) * lam ^ (1 / α) + (-(α - 1)) * ∑ j, z j := by
            rw [← hS, ← Finset.sum_mul, hl1, ← hT, mul_inv_cancel₀ hTp.ne']; ring
        _ = ∑ i, ∑ j, (α * ((y i ^ (1 / α) * lam ^ (1 / α)) * w i j) +
              (-(α - 1)) * (z j * w i j)) := (ds_sum w hrow hcol _ _ α (-(α - 1))).symm
        _ ≤ ∑ i, ∑ j, lam * (y i * (if z j = 0 then 0 else z j ^ (1 - α)) * w i j) := by
            refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
            rcases (hz0 j).eq_or_lt with hzj | hzj
            · rw [← hzj, if_pos rfl]
              by_cases hyi : y i = 0
              · rw [hyi, Real.zero_rpow (one_div_ne_zero hα0.ne')]; ring_nf; exact le_refl _
              · rw [hwz i j hyi hzj.symm]; ring_nf; exact le_refl _
            · have h := sc1 (lam * y i) (z j) α (mul_nonneg hlam0.le (hy0 i)) hzj hα1
              rw [Real.mul_rpow hlam0.le (hy0 i)] at h
              have h2 := mul_le_mul_of_nonneg_right h (hw0 i j)
              rw [if_neg hzj.ne']
              calc α * ((y i ^ (1 / α) * lam ^ (1 / α)) * w i j) + (-(α - 1)) * (z j * w i j)
                  = (α * (lam ^ (1 / α) * y i ^ (1 / α)) - (α - 1) * z j) * w i j := by ring
                _ ≤ lam * y i * z j ^ (1 - α) * w i j := h2
                _ = _ := by ring
        _ = lam * Q := by simp only [hQ, Finset.mul_sum]
    calc T ^ α = T ^ α * 1 := (mul_one _).symm
      _ ≤ T ^ α * (lam * Q) := mul_le_mul_of_nonneg_left hlQ hTa.le
      _ = Q := by rw [hlam, ← mul_assoc, mul_inv_cancel₀ hTa.ne', one_mul]

lemma upper_seq [Nonempty m] {Y : Matrix m m ℂ} (hY : Y.PosSemidef) {α : ℝ} (hα0 : 0 < α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Matrix m m ℂ, σ.PosDef ∧ σ.trace = 1 ∧
      (Y * gpow σ (1 - α)).trace.re =
        (∑ i, (if hY.isHermitian.eigenvalues i = 0 then ε
          else hY.isHermitian.eigenvalues i ^ (1 / α))) ^ (α - 1) *
        (gpow Y (1 / α)).trace.re := by
  have hYh := hY.isHermitian
  set y := hYh.eigenvalues
  set S := ∑ i, (if y i = 0 then ε else y i ^ (1 / α)) with hS
  have hterm : ∀ i, 0 < (if y i = 0 then ε else y i ^ (1 / α)) := by
    intro i; split_ifs with h
    · exact hε
    · exact Real.rpow_pos_of_pos (lt_of_le_of_ne (hY.eigenvalues_nonneg i) (Ne.symm h)) _
  have hSp : 0 < S := Finset.sum_pos (fun i _ => hterm i) Finset.univ_nonempty
  set h : ℝ → ℝ := fun x => (if x = 0 then ε else x ^ (1 / α)) / S with hh
  refine ⟨cfc h Y, ?_, ?_, ?_⟩
  · rw [cfc_herm hYh]
    have hd : (diagonal (fun i => ((h (y i) : ℝ) : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      have : 0 < h (y i) := div_pos (hterm i) hSp
      exact_mod_cast this
    have hinj : Function.Injective (star (hYh.eigenvectorUnitary : Matrix m m ℂ)).mulVec := by
      intro v w hvw
      have := congrArg (fun u => (hYh.eigenvectorUnitary : Matrix m m ℂ) *ᵥ u) hvw
      simp only [Matrix.mulVec_mulVec,
        Unitary.mul_star_self_of_mem (SetLike.coe_mem hYh.eigenvectorUnitary),
        Matrix.one_mulVec] at this
      exact this
    have := hd.conjTranspose_mul_mul_same hinj
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] at this
  · rw [trace_cfc_herm hYh, ← Complex.ofReal_sum]
    have : ∑ i, h (y i) = 1 := by
      simp only [hh]
      rw [← Finset.sum_div, div_self hSp.ne']
    rw [this, Complex.ofReal_one]
  · unfold gpow
    have hcomp : cfc ((fun x : ℝ => if x = 0 then 0 else x ^ (1 - α)) ∘ h) Y =
        cfc (fun x : ℝ => if x = 0 then 0 else x ^ (1 - α)) (cfc h Y) :=
      cfc_comp (fun x : ℝ => if x = 0 then 0 else x ^ (1 - α)) h Y hYh
        (Set.Finite.continuousOn ((Y.finite_real_spectrum).image _) _)
        (Set.Finite.continuousOn Y.finite_real_spectrum _)
    rw [← hcomp]
    rw [show Y * cfc ((fun x : ℝ => if x = 0 then 0 else x ^ (1 - α)) ∘ h) Y =
        cfc (fun x => x * ((fun x : ℝ => if x = 0 then 0 else x ^ (1 - α)) ∘ h) x) Y by
      rw [← cfc_mul_herm hYh, cfc_id' ℝ Y (p := IsSelfAdjoint) hYh]]
    rw [trace_cfc_herm hYh, Complex.re_sum, trace_cfc_herm hYh, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Complex.ofReal_re, Function.comp_apply, hh]
    by_cases hyi : hYh.eigenvalues i = 0
    · simp [hyi]
    · have hpos : 0 < hYh.eigenvalues i := lt_of_le_of_ne (hY.eigenvalues_nonneg i) (Ne.symm hyi)
      have hq : 0 < hYh.eigenvalues i ^ (1 / α) / S := div_pos (Real.rpow_pos_of_pos hpos _) hSp
      rw [if_neg hyi, if_neg hyi, if_neg hq.ne',
        Real.div_rpow (Real.rpow_nonneg hpos.le _) hSp.le, ← Real.rpow_mul hpos.le]
      have e1 : hYh.eigenvalues i ^ (1 / α) =
          hYh.eigenvalues i * hYh.eigenvalues i ^ (1 / α * (1 - α)) := by
        conv_lhs => rw [show (1 / α) = 1 + 1 / α * (1 - α) by field_simp; ring]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have e2 : S ^ (α - 1) = (S ^ (1 - α))⁻¹ := by
        rw [← Real.rpow_neg hSp.le]; ring_nf
      rw [e1, e2]
      have : 0 < S ^ (1 - α) := Real.rpow_pos_of_pos hSp _
      field_simp

end p8

lemma EmbT_mulVec' {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] (p : P)
    (v : P × Q → ℂ) : EmbT (Q := Q) p *ᵥ v = fun q => v (p, q) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, EmbT, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Emb_mulVec' {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] (p : P)
    (x : Q → ℂ) : Emb (Q := Q) p *ᵥ x = fun y => if y.1 = p then x y.2 else 0 := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Emb, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : y.1 = p
  · rw [if_pos h, Finset.sum_eq_single y.2]
    · rw [if_pos (by rw [← h])]
    · intro b _ hb; rw [if_neg]; intro e; exact hb (by rw [e])
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    rw [if_neg]; intro e; exact h (by rw [e])

lemma ptl_mulVec {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (ρ : Matrix (P × Q) (P × Q) ℂ) (x : Q → ℂ) :
    WildeQIT.partialTraceLeft ρ *ᵥ x =
      ∑ p, EmbT (Q := Q) p *ᵥ (ρ *ᵥ (Emb (Q := Q) p *ᵥ x)) := by
  funext q
  rw [Finset.sum_apply]
  simp only [EmbT_mulVec', Emb_mulVec']
  simp only [Matrix.mulVec, dotProduct, WildeQIT.partialTraceLeft, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma feas_supp {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    {ρ : Matrix (P × Q) (P × Q) ℂ} {σ : Matrix Q Q ℂ} (h : suppLE ρ (idT P σ)) :
    suppLE (WildeQIT.partialTraceLeft ρ) σ := by
  intro v hv
  obtain ⟨x, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply]
  rw [ptl_mulVec]
  refine Submodule.sum_mem _ (fun p _ => ?_)
  obtain ⟨w, hw⟩ := h (LinearMap.mem_range.mpr ⟨Emb (Q := Q) p *ᵥ x, rfl⟩)
  simp only [Matrix.mulVecLin_apply] at hw
  rw [← hw, EmbT_mulVec']
  refine LinearMap.mem_range.mpr ⟨fun q => w (p, q), ?_⟩
  funext q
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, idT, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [eq_comm, Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma Q_eq' (ρ : Matrix (A × B × C) (A × B × C) ℂ) (σ : Matrix (B × C) (B × C) ℂ) (α : ℝ) :
    Qα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α =
      (sigmaStarCore ρ α * gpow σ (1 - α)).trace.re := by
  rw [Q_eq]
  unfold sigmaStarCore
  rw [show -((1 - α) / 2) = (α - 1) / 2 by ring]

lemma sigma_psd {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosSemidef) (α : ℝ) :
    (sigmaStarCore ρ α).PosSemidef := by
  unfold sigmaStarCore margBC
  apply ptl_psd
  have hPω : (onC A B (gpow (margC ρ) ((α - 1) / 2))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [onC, idT_conjTranspose, idT_conjTranspose, (gpow_herm _ _).eq]
  have hPτ : (onAC B (gpow (margAC ρ) ((1 - α) / 2))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [onAC_conjTranspose, (gpow_herm _ _).eq]
  have := (gpow_psd hρ α).conjTranspose_mul_mul_same
    (onAC B (gpow (margAC ρ) ((1 - α) / 2)) * onC A B (gpow (margC ρ) ((α - 1) / 2)))
  rw [Matrix.conjTranspose_mul, hPω.eq, hPτ.eq] at this
  convert this using 1
  simp only [Matrix.mul_assoc]

theorem prop8 (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hcorr : α < 1 ∨ suppLE (sigmaStarCore ρ α) (margBC ρ)) :
    renyiCMI ρ α = (((α - 1)⁻¹ : ℝ) : EReal) *
      elog (((gpow (sigmaStarCore ρ α) (1 / α)).trace.re) ^ α) := by
  have hne : Nonempty (A × B × C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    simp [Matrix.trace] at this
  haveI : Nonempty (B × C) := ⟨hne.some.2⟩
  have hYpsd : (sigmaStarCore ρ α).PosSemidef := sigma_psd hρ.1 α
  set Y := sigmaStarCore ρ α with hYdef
  set T := (gpow Y (1 / α)).trace.re with hTdef
  have hTs : T = ∑ i, hYpsd.isHermitian.eigenvalues i ^ (1 / α) := T_sum hYpsd hα0.ne'
  have hT0 : 0 ≤ T := by
    rw [hTs]; exact Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hYpsd.eigenvalues_nonneg i) _)
  have hc : (α - 1) ≠ 0 := sub_ne_zero.mpr hα1
  apply le_antisymm
  · rcases hT0.eq_or_lt with hTz | hTp
    · obtain ⟨σ, hσpd, hσt, hσQ⟩ := upper_seq hYpsd hα0 one_pos
      refine (iInf_le (fun σ' : FeasBC ρ =>
        deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ'.1 α)
        ⟨σ, ⟨hσpd.posSemidef, hσt⟩, suppLE_of_pd _ (Matrix.PosDef.one.kronecker hσpd)⟩).trans
        (le_of_eq ?_)
      show (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α) = _
      rw [Q_eq', hσQ, ← hTdef, ← hTz, mul_zero, Real.zero_rpow hα0.ne']
    · set S : ℝ → ℝ := fun ε => ∑ i, (if hYpsd.isHermitian.eigenvalues i = 0 then ε
          else hYpsd.isHermitian.eigenvalues i ^ (1 / α)) with hSdef
      have hSpos : ∀ ε > 0, 0 < S ε := by
        intro ε hε
        refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
        split_ifs with h
        · exact hε
        · exact Real.rpow_pos_of_pos
            (lt_of_le_of_ne (hYpsd.eigenvalues_nonneg i) (Ne.symm h)) _
      have hb : ∀ ε ∈ Set.Ioi (0:ℝ), renyiCMI ρ α ≤
          ((Real.log (S ε) + (α - 1)⁻¹ * Real.log T : ℝ) : EReal) := by
        intro ε hε
        obtain ⟨σ, hσpd, hσt, hσQ⟩ := upper_seq hYpsd hα0 hε
        refine (iInf_le (fun σ' : FeasBC ρ =>
          deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ'.1 α)
          ⟨σ, ⟨hσpd.posSemidef, hσt⟩, suppLE_of_pd _ (Matrix.PosDef.one.kronecker hσpd)⟩).trans
          (le_of_eq ?_)
        show (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α) = _
        rw [Q_eq', hσQ, ← hTdef]
        have hS := hSpos ε hε
        have hpos : 0 < (S ε) ^ (α - 1) * T := mul_pos (Real.rpow_pos_of_pos hS _) hTp
        unfold elog
        rw [if_pos hpos, ← EReal.coe_mul, Real.log_mul (Real.rpow_pos_of_pos hS _).ne' hTp.ne',
          Real.log_rpow hS]
        congr 1
        field_simp
      have hlim : Tendsto (fun ε => ((Real.log (S ε) + (α - 1)⁻¹ * Real.log T : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 (((α - 1)⁻¹ * Real.log (T ^ α) : ℝ) : EReal)) := by
        have hS0 : Tendsto S (𝓝[>] 0) (𝓝 T) := by
          rw [hTs]
          have : (∑ i, hYpsd.isHermitian.eigenvalues i ^ (1 / α)) =
              ∑ i, (if hYpsd.isHermitian.eigenvalues i = 0 then 0
                else hYpsd.isHermitian.eigenvalues i ^ (1 / α)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [gfun_eq _ _ (hYpsd.eigenvalues_nonneg i) (one_div_ne_zero hα0.ne')]
          rw [this]
          refine tendsto_finset_sum _ (fun i _ => ?_)
          by_cases h : hYpsd.isHermitian.eigenvalues i = 0
          · simp only [h, if_true]
            exact tendsto_id.mono_left nhdsWithin_le_nhds
          · simp only [h, if_false]
            exact tendsto_const_nhds
        have hl := ((Real.continuousAt_log hTp.ne').tendsto.comp hS0).add_const
          ((α - 1)⁻¹ * Real.log T)
        have e : Real.log T + (α - 1)⁻¹ * Real.log T = (α - 1)⁻¹ * Real.log (T ^ α) := by
          rw [Real.log_rpow hTp]; field_simp; ring
        rw [e] at hl
        exact (continuous_coe_real_ereal.tendsto _).comp hl
      have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hb)
      have hTa : 0 < T ^ α := Real.rpow_pos_of_pos hTp α
      unfold elog
      rw [if_pos hTa, ← EReal.coe_mul]
      exact this
  · apply le_iInf
    rintro ⟨σ, hσd, hσs⟩
    show _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α)
    rw [Q_eq']
    have hσt : σ.trace.re = 1 := by rw [hσd.2]; simp
    have hσsupp : suppLE (margBC ρ) σ := feas_supp hσs
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hub := holder_ub hYpsd hσd.1 hσt hα0 hlt
      have hcn : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      by_cases hQp : 0 < (Y * gpow σ (1 - α)).trace.re
      · have hTa : 0 < T ^ α := lt_of_lt_of_le hQp hub
        unfold elog
        rw [if_pos hTa, if_pos hQp, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonpos_left (Real.log_le_log hQp hub) hcn.le
      · unfold elog
        rw [if_neg hQp, EReal.coe_mul_bot_of_neg hcn]; exact le_top
    · have hsY : suppLE Y (margBC ρ) := by
        rcases hcorr with h | h
        · exact absurd h (not_lt.mpr hgt.le)
        · exact h
      have hlb := holder_lb hYpsd hσd.1 hσt hgt (le_trans hsY hσsupp)
      have hcp : 0 < (α - 1)⁻¹ := inv_pos.mpr (by linarith)
      by_cases hTa : 0 < T ^ α
      · have hQp : 0 < (Y * gpow σ (1 - α)).trace.re := lt_of_lt_of_le hTa hlb
        unfold elog
        rw [if_pos hTa, if_pos hQp, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hTa hlb) hcp.le
      · unfold elog
        rw [if_neg hTa, EReal.coe_mul_bot_of_pos hcp]; exact bot_le

end RCMIH

namespace RCMID
open Polynomial
open RenyiCMI
set_option linter.unusedSectionVars false

lemma exists_interp (S : Finset ℝ) (f : ℝ → ℝ) : ∃ p : ℝ[X], ∀ x ∈ S, p.eval x = f x :=
  ⟨Lagrange.interpolate S id f, fun x hx => by
    simpa using Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx⟩

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

lemma cfc_eq_aeval {X : Matrix m m ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) (p : ℝ[X])
    (hp : ∀ x ∈ spectrum ℝ X, p.eval x = f x) : cfc f X = aeval X p := by
  rw [← cfc_polynomial p X hX]
  exact cfc_congr (fun x hx => (hp x hx).symm)

lemma pow_intertwine {X : Matrix m m ℂ} {X' : Matrix n n ℂ} (M : Matrix m n ℂ)
    (h : X * M = M * X') (k : ℕ) : X ^ k * M = M * X' ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

lemma cfc_intertwine {X : Matrix m m ℂ} {X' : Matrix n n ℂ} (hX : X.IsHermitian)
    (hX' : X'.IsHermitian) (M : Matrix m n ℂ) (h : X * M = M * X') (f : ℝ → ℝ) :
    cfc f X * M = M * cfc f X' := by
  obtain ⟨p, hp⟩ := exists_interp
    ((X.finite_real_spectrum.union X'.finite_real_spectrum).toFinset) f
  rw [cfc_eq_aeval hX f p (fun x hx => hp x (by simp [hx])),
    cfc_eq_aeval hX' f p (fun x hx => hp x (by simp [hx])), aeval_eq_sum_range,
    aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, pow_intertwine M h]

lemma cfc_transpose {X : Matrix m m ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f Xᵀ = (cfc f X)ᵀ := by
  have hXt : Xᵀ.IsHermitian := hX.transpose
  obtain ⟨p, hp⟩ := exists_interp
    ((X.finite_real_spectrum.union Xᵀ.finite_real_spectrum).toFinset) f
  rw [cfc_eq_aeval hX f p (fun x hx => hp x (by simp [hx])),
    cfc_eq_aeval hXt f p (fun x hx => hp x (by simp [hx])), aeval_eq_sum_range,
    aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

lemma pow_succ_conj (R : Matrix m n ℂ) (k : ℕ) :
    (R * Rᴴ) ^ (k + 1) = R * (Rᴴ * R) ^ k * Rᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

lemma trace_cfc_conj (R : Matrix m n ℂ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (cfc f (R * Rᴴ)).trace = (cfc f (Rᴴ * R)).trace := by
  have h1 : (R * Rᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self R
  have h2 : (Rᴴ * R).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self R
  obtain ⟨p, hp⟩ := exists_interp
    (((R * Rᴴ).finite_real_spectrum.union (Rᴴ * R).finite_real_spectrum).toFinset ∪ {0}) f
  rw [cfc_eq_aeval h1 f p (fun x hx => hp x (by simp [hx])),
    cfc_eq_aeval h2 f p (fun x hx => hp x (by simp [hx])), aeval_eq_sum_range,
    aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_sum, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h0 : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hp 0 (by simp), hf]
  rw [h0, zero_smul, zero_smul, Matrix.trace_zero, Matrix.trace_zero]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.trace_smul, Matrix.trace_smul, pow_succ_conj, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← pow_succ']

section four
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

lemma transp_gen {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (M : Matrix X Z ℂ) (f : ℝ → ℝ) (x : X) (z : Z) :
    (cfc f (M * Mᴴ) * M) x z = ∑ z', cfc f ((Mᴴ * M)ᵀ) z z' * M x z' := by
  rw [cfc_intertwine (Matrix.isHermitian_mul_conjTranspose_self M)
    (Matrix.isHermitian_conjTranspose_mul_self M) M (by rw [Matrix.mul_assoc]),
    cfc_transpose (Matrix.isHermitian_conjTranspose_mul_self M), Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun z' _ => ?_)
  rw [Matrix.transpose_apply, mul_comm]

def opABC (L : Matrix (A × B × C) (A × B × C) ℂ) (φ : A × B × C × D → ℂ) : A × B × C × D → ℂ :=
  fun i => ∑ x : A × B × C, L (i.1, i.2.1, i.2.2.1) x * φ (x.1, x.2.1, x.2.2, i.2.2.2)

def opD (R : Matrix D D ℂ) (φ : A × B × C × D → ℂ) : A × B × C × D → ℂ :=
  fun i => ∑ d, R i.2.2.2 d * φ (i.1, i.2.1, i.2.2.1, d)

def opAC (L : Matrix (A × C) (A × C) ℂ) (φ : A × B × C × D → ℂ) : A × B × C × D → ℂ :=
  fun i => ∑ y : A × C, L (i.1, i.2.2.1) y * φ (y.1, i.2.1, y.2, i.2.2.2)

def opBD (R : Matrix (B × D) (B × D) ℂ) (φ : A × B × C × D → ℂ) : A × B × C × D → ℂ :=
  fun i => ∑ z : B × D, R (i.2.1, i.2.2.2) z * φ (i.1, z.1, i.2.2.1, z.2)

def opC (L : Matrix C C ℂ) (φ : A × B × C × D → ℂ) : A × B × C × D → ℂ :=
  fun i => ∑ c, L i.2.2.1 c * φ (i.1, i.2.1, c, i.2.2.2)

def opBAD (R : Matrix (B × A × D) (B × A × D) ℂ) (φ : A × B × C × D → ℂ) :
    A × B × C × D → ℂ :=
  fun i => ∑ z : B × A × D, R (i.2.1, i.1, i.2.2.2) z * φ (z.2.1, z.1, i.2.2.1, z.2.2)

lemma opABC_mul (L1 L2 : Matrix (A × B × C) (A × B × C) ℂ) (φ : A × B × C × D → ℂ) :
    opABC (L1 * L2) φ = opABC L1 (opABC L2 φ) := by
  funext i
  simp only [opABC, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma opBAD_mul (L1 L2 : Matrix (B × A × D) (B × A × D) ℂ) (φ : A × B × C × D → ℂ) :
    opBAD (L1 * L2) φ = opBAD L1 (opBAD L2 φ) := by
  funext i
  simp only [opBAD, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma opABC_onAC (τ : Matrix (A × C) (A × C) ℂ) (φ : A × B × C × D → ℂ) :
    opABC (onAC B τ) φ = opAC τ φ := by
  funext i
  simp only [opABC, opAC, onAC, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  simp

lemma opBAD_onAC (τ : Matrix (B × D) (B × D) ℂ) (φ : A × B × C × D → ℂ) :
    opBAD (onAC A τ) φ = opBD τ φ := by
  funext i
  simp only [opBAD, opBD, onAC, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  simp

lemma opABC_onC (ω : Matrix C C ℂ) (φ : A × B × C × D → ℂ) :
    opABC (onC A B ω) φ = opC ω φ := by
  funext i
  simp only [opABC, opC, onC, idT, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  simp

lemma opBAD_onC (ω : Matrix D D ℂ) (φ : A × B × C × D → ℂ) :
    opBAD (onC B A ω) φ = opD ω φ := by
  funext i
  simp only [opBAD, opD, onC, idT, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  simp

lemma comm_AC_D (L : Matrix (A × C) (A × C) ℂ) (R : Matrix D D ℂ) (φ : A × B × C × D → ℂ) :
    opAC L (opD R φ) = opD R (opAC L φ) := by
  funext i
  simp only [opAC, opD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma comm_C_D (L : Matrix C C ℂ) (R : Matrix D D ℂ) (φ : A × B × C × D → ℂ) :
    opC L (opD R φ) = opD R (opC (B := B) L φ) := by
  funext i
  simp only [opC, opD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma comm_C_BD (L : Matrix C C ℂ) (R : Matrix (B × D) (B × D) ℂ) (φ : A × B × C × D → ℂ) :
    opC L (opBD R φ) = opBD R (opC L φ) := by
  funext i
  simp only [opC, opBD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

def M1 (ψ : A × B × C × D → ℂ) : Matrix (A × B × C) D ℂ :=
  Matrix.of fun x d => ψ (x.1, x.2.1, x.2.2, d)

def M2 (ψ : A × B × C × D → ℂ) : Matrix (A × C) (B × D) ℂ :=
  Matrix.of fun y z => ψ (y.1, z.1, y.2, z.2)

def M3 (ψ : A × B × C × D → ℂ) : Matrix C (B × A × D) ℂ :=
  Matrix.of fun c z => ψ (z.2.1, z.1, c, z.2.2)

def N3 (ψ : A × B × C × D → ℂ) : Matrix (B × A × D) C ℂ :=
  Matrix.of fun z c => ψ (z.2.1, z.1, c, z.2.2)

lemma psiABC_eq (ψ : A × B × C × D → ℂ) : psiABC ψ = M1 ψ * (M1 ψ)ᴴ := by
  ext x y
  simp [psiABC, M1, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma psiBAD_eq (ψ : A × B × C × D → ℂ) : psiBAD ψ = N3 ψ * (N3 ψ)ᴴ := by
  ext x y
  simp [psiBAD, N3, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma omegaD_eq (ψ : A × B × C × D → ℂ) : margC (psiBAD ψ) = ((M1 ψ)ᴴ * M1 ψ)ᵀ := by
  ext d d'
  simp only [margC, margBC, WildeQIT.partialTraceLeft, psiBAD, M1, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun c _ => ?_)))
  ring

lemma tauAC_eq (ψ : A × B × C × D → ℂ) : margAC (psiABC ψ) = M2 ψ * (M2 ψ)ᴴ := by
  ext y y'
  simp only [margAC, WildeQIT.partialTraceLeft, psiABC, M2, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rfl

lemma tauBD_eq (ψ : A × B × C × D → ℂ) : margAC (psiBAD ψ) = ((M2 ψ)ᴴ * M2 ψ)ᵀ := by
  ext z z'
  simp only [margAC, WildeQIT.partialTraceLeft, psiBAD, M2, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  simp only [swapAB, Equiv.coe_fn_symm_mk]
  ring

lemma omegaC_eq (ψ : A × B × C × D → ℂ) : margC (psiABC ψ) = M3 ψ * (M3 ψ)ᴴ := by
  ext c c'
  simp only [margC, margBC, WildeQIT.partialTraceLeft, psiABC, M3, Matrix.of_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

lemma psiBAD_eq' (ψ : A × B × C × D → ℂ) : psiBAD ψ = ((M3 ψ)ᴴ * M3 ψ)ᵀ := by
  ext z z'
  simp only [psiBAD, M3, Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

lemma T1 (ψ : A × B × C × D → ℂ) (f : ℝ → ℝ) :
    opABC (cfc f (psiABC ψ)) ψ = opD (cfc f (margC (psiBAD ψ))) ψ := by
  funext i
  have := transp_gen (M1 ψ) f (i.1, i.2.1, i.2.2.1) i.2.2.2
  rw [Matrix.mul_apply] at this
  rw [psiABC_eq, omegaD_eq]
  simp only [opABC, opD]
  simpa [M1] using this

lemma T2 (ψ : A × B × C × D → ℂ) (f : ℝ → ℝ) :
    opAC (cfc f (margAC (psiABC ψ))) ψ = opBD (cfc f (margAC (psiBAD ψ))) ψ := by
  funext i
  have := transp_gen (M2 ψ) f (i.1, i.2.2.1) (i.2.1, i.2.2.2)
  rw [Matrix.mul_apply] at this
  rw [tauAC_eq, tauBD_eq]
  simp only [opAC, opBD]
  simpa [M2] using this

lemma T3 (ψ : A × B × C × D → ℂ) (f : ℝ → ℝ) :
    opC (cfc f (margC (psiABC ψ))) ψ = opBAD (cfc f (psiBAD ψ)) ψ := by
  funext i
  have := transp_gen (M3 ψ) f i.2.2.1 (i.2.1, i.1, i.2.2.2)
  rw [Matrix.mul_apply] at this
  rw [omegaC_eq, psiBAD_eq']
  simp only [opC, opBAD]
  simp only [M3, Matrix.of_apply] at this
  exact this

end four

section dual
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

lemma gpow_herm' {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (p : ℝ) :
    (gpow X p)ᴴ = gpow X p := by
  unfold gpow
  exact (cfc_predicate (R := ℝ) (fun x : ℝ => if x = 0 then 0 else x ^ p) X : IsSelfAdjoint _)

lemma onAC_ct {P Q R : Type} [Fintype P] [Fintype R] [DecidableEq Q]
    (M : Matrix (P × R) (P × R) ℂ) : (onAC Q M)ᴴ = onAC Q Mᴴ := by
  ext x y
  simp only [onAC, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma onC_ct {P Q R : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (M : Matrix R R ℂ) : (onC P Q M)ᴴ = onC P Q Mᴴ := by
  simp only [onC, idT, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma cfc_mul_h {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (_hX : X.IsHermitian)
    (f g : ℝ → ℝ) :
    cfc f X * cfc g X = cfc (fun x => f x * g x) X := by
  rw [cfc_mul f g X (Set.Finite.continuousOn X.finite_real_spectrum f)
    (Set.Finite.continuousOn X.finite_real_spectrum g)]

lemma gpow_factor {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.PosSemidef)
    {α : ℝ} (hα : 0 < α) : gpow X α = gpow X ((α - 1) / 2) * X * gpow X ((α - 1) / 2) := by
  have hXh := hX.isHermitian
  unfold gpow
  rw [show cfc (fun x : ℝ => if x = 0 then 0 else x ^ ((α - 1) / 2)) X * X *
      cfc (fun x : ℝ => if x = 0 then 0 else x ^ ((α - 1) / 2)) X =
      cfc (fun x : ℝ => if x = 0 then 0 else x ^ ((α - 1) / 2)) X * cfc (fun x : ℝ => x) X *
      cfc (fun x : ℝ => if x = 0 then 0 else x ^ ((α - 1) / 2)) X by
    rw [cfc_id' ℝ X (p := IsSelfAdjoint) hXh], cfc_mul_h hXh, cfc_mul_h hXh]
  refine cfc_congr (fun x hx => ?_)
  have h0 : 0 ≤ x := by
    rw [hXh.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hX.eigenvalues_nonneg i
  by_cases h : x = 0
  · simp [h]
  · have hp : 0 < x := lt_of_le_of_ne h0 (Ne.symm h)
    simp only [if_neg h]
    have e : x ^ α = x ^ ((α - 1) / 2) * x ^ (1:ℝ) * x ^ ((α - 1) / 2) := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
    rw [e, Real.rpow_one]

lemma chain (ψ : A × B × C × D → ℂ) (α : ℝ) :
    opABC (onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2)) *
      onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2)) * gpow (psiABC ψ) ((α - 1) / 2)) ψ =
    opBAD (onC B A (gpow (margC (psiBAD ψ)) ((α - 1) / 2)) *
      onAC A (gpow (margAC (psiBAD ψ)) ((1 - α) / 2)) * gpow (psiBAD ψ) ((α - 1) / 2)) ψ := by
  rw [opABC_mul, opABC_mul, opABC_onC, opABC_onAC, opBAD_mul, opBAD_mul, opBAD_onC, opBAD_onAC]
  unfold gpow
  rw [T1, comm_AC_D, comm_C_D, T2, comm_C_BD, T3]

lemma sigma_eq_RR (ψ : A × B × C × D → ℂ) {α : ℝ} (hα : 0 < α) :
    sigmaStarCore (psiABC ψ) α =
      (Matrix.of fun (y : B × C) (z : A × D) =>
        opABC (onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2)) *
          onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2)) * gpow (psiABC ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2)) *
      (Matrix.of fun (y : B × C) (z : A × D) =>
        opABC (onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2)) *
          onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2)) * gpow (psiABC ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2))ᴴ := by
  set K1 := onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2))
  set K2 := onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2))
  set G := gpow (psiABC ψ) ((α - 1) / 2)
  have hpsd : (psiABC ψ).PosSemidef := by
    rw [psiABC_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hW : K1 * K2 * gpow (psiABC ψ) α * K2 * K1 =
      (K1 * K2 * G * M1 ψ) * (K1 * K2 * G * M1 ψ)ᴴ := by
    have h1 : K1ᴴ = K1 := by rw [onC_ct, gpow_herm']
    have h2 : K2ᴴ = K2 := by rw [onAC_ct, gpow_herm']
    have h3 : Gᴴ = G := gpow_herm' _ _
    calc K1 * K2 * gpow (psiABC ψ) α * K2 * K1 = K1 * K2 * (G * psiABC ψ * G) * K2 * K1 := by
          rw [gpow_factor hpsd hα]
      _ = K1 * K2 * (G * (M1 ψ * (M1 ψ)ᴴ) * G) * K2 * K1 := by rw [← psiABC_eq]
      _ = _ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            h1, h2, h3]
          simp only [Matrix.mul_assoc]
  have key : ∀ (x : A × B × C) (d : D), (K1 * K2 * G * M1 ψ) x d =
      opABC (K1 * K2 * G) ψ (x.1, x.2.1, x.2.2, d) := by
    intro x d; simp only [Matrix.mul_apply (M := K1 * K2 * G), M1, Matrix.of_apply, opABC]
  unfold sigmaStarCore
  rw [hW]
  ext y y'
  rw [margBC, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, key]

lemma sigma_eq_RR' (ψ : A × B × C × D → ℂ) {α : ℝ} (hα : 0 < α) :
    sigmaStarCore (psiBAD ψ) α =
      (Matrix.of fun (z : A × D) (y : B × C) =>
        opBAD (onC B A (gpow (margC (psiBAD ψ)) ((α - 1) / 2)) *
          onAC A (gpow (margAC (psiBAD ψ)) ((1 - α) / 2)) * gpow (psiBAD ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2)) *
      (Matrix.of fun (z : A × D) (y : B × C) =>
        opBAD (onC B A (gpow (margC (psiBAD ψ)) ((α - 1) / 2)) *
          onAC A (gpow (margAC (psiBAD ψ)) ((1 - α) / 2)) * gpow (psiBAD ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2))ᴴ := by
  set K1 := onC B A (gpow (margC (psiBAD ψ)) ((α - 1) / 2))
  set K2 := onAC A (gpow (margAC (psiBAD ψ)) ((1 - α) / 2))
  set G := gpow (psiBAD ψ) ((α - 1) / 2)
  have hpsd : (psiBAD ψ).PosSemidef := by
    rw [psiBAD_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hW : K1 * K2 * gpow (psiBAD ψ) α * K2 * K1 =
      (K1 * K2 * G * N3 ψ) * (K1 * K2 * G * N3 ψ)ᴴ := by
    have h1 : K1ᴴ = K1 := by rw [onC_ct, gpow_herm']
    have h2 : K2ᴴ = K2 := by rw [onAC_ct, gpow_herm']
    have h3 : Gᴴ = G := gpow_herm' _ _
    calc K1 * K2 * gpow (psiBAD ψ) α * K2 * K1 = K1 * K2 * (G * psiBAD ψ * G) * K2 * K1 := by
          rw [gpow_factor hpsd hα]
      _ = K1 * K2 * (G * (N3 ψ * (N3 ψ)ᴴ) * G) * K2 * K1 := by rw [← psiBAD_eq]
      _ = _ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            h1, h2, h3]
          simp only [Matrix.mul_assoc]
  have key : ∀ (z : B × A × D) (c : C), (K1 * K2 * G * N3 ψ) z c =
      opBAD (K1 * K2 * G) ψ (z.2.1, z.1, c, z.2.2) := by
    intro z c; simp only [Matrix.mul_apply (M := K1 * K2 * G), N3, Matrix.of_apply, opBAD]
  unfold sigmaStarCore
  rw [hW]
  ext z z'
  rw [margBC, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, key]

theorem dual_trace (ψ : A × B × C × D → ℂ) {α : ℝ} (hα : 0 < α) :
    (gpow (sigmaStarCore (psiABC ψ) α) (1 / α)).trace =
      (gpow (sigmaStarCore (psiBAD ψ) α) (1 / α)).trace := by
  rw [sigma_eq_RR ψ hα, sigma_eq_RR' ψ hα, ← chain]
  set R : Matrix (B × C) (A × D) ℂ := Matrix.of fun (y : B × C) (z : A × D) =>
        opABC (onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2)) *
          onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2)) * gpow (psiABC ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2) with hR
  have hRt : (Matrix.of fun (z : A × D) (y : B × C) =>
        opABC (onC A B (gpow (margC (psiABC ψ)) ((α - 1) / 2)) *
          onAC B (gpow (margAC (psiABC ψ)) ((1 - α) / 2)) * gpow (psiABC ψ) ((α - 1) / 2)) ψ
          (z.1, y.1, y.2, z.2)) = Rᵀ := by
    ext z y; rfl
  rw [hRt]
  have e : Rᵀ * (Rᵀ)ᴴ = (Rᴴ * R)ᵀ := by
    rw [Matrix.transpose_mul]; ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  unfold gpow
  rw [e, cfc_transpose (Matrix.isHermitian_conjTranspose_mul_self R), Matrix.trace_transpose,
    trace_cfc_conj R _ (by simp)]

end dual

end RCMID

open RenyiCMI

theorem solution {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ψ : A × B × C × D → ℂ) (hψ : IsUnitVec ψ) (α : ℝ) (hα : α ∈ Set.Ioo 0 1 ∪ Set.Ioi 1)
    (hcorr : α < 1 ∨ (suppLE (sigmaStarCore (psiABC ψ) α) (margBC (psiABC ψ)) ∧
      suppLE (sigmaStarCore (psiBAD ψ) α) (margBC (psiBAD ψ)))) :
    renyiCMI (psiABC ψ) α = renyiCMI (psiBAD ψ) α := by
  have hα0 : 0 < α := by
    rcases hα with h | h
    · exact h.1
    · exact lt_trans one_pos h
  have hα1 : α ≠ 1 := by
    rcases hα with h | h
    · exact h.2.ne
    · exact ne_of_gt h
  have hu : star ψ ⬝ᵥ ψ = 1 := hψ
  have htr1 : (psiABC ψ).trace = 1 := by
    rw [← hu]
    simp only [Matrix.trace, Matrix.diag, psiABC, Matrix.of_apply, dotProduct, Pi.star_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => mul_comm _ _))))
  have htr2 : (psiBAD ψ).trace = 1 := by
    rw [← hu]
    simp only [Matrix.trace, Matrix.diag, psiBAD, Matrix.of_apply, dotProduct, Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => mul_comm _ _))
  have hd1 : WildeQIT.IsDensityOperator (psiABC ψ) :=
    ⟨by rw [RCMID.psiABC_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _, htr1⟩
  have hd2 : WildeQIT.IsDensityOperator (psiBAD ψ) :=
    ⟨by rw [RCMID.psiBAD_eq]; exact Matrix.posSemidef_self_mul_conjTranspose _, htr2⟩
  rw [RCMIH.prop8 _ hd1 hα0 hα1 (hcorr.imp id And.left),
    RCMIH.prop8 _ hd2 hα0 hα1 (hcorr.imp id And.right), RCMID.dual_trace ψ hα0]
