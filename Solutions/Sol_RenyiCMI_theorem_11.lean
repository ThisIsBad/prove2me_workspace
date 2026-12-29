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

theorem thm9 (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω) (o : RenyiCMI.Ordering) :
    Tendsto (fun α => deltaα o ρ τ ω θ α) (𝓝[≠] 1)
      (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) := by
  have hρp := hρ.1
  have hτp := hτ.1
  have hθp := hθ.1
  have hωp := hω.1
  have hu1 : HasDerivAt (fun α : ℝ => (1 - α) / 2) (-1 / 2) 1 := by
    have := ((hasDerivAt_id' (1:ℝ)).const_sub 1).div_const 2
    simpa using this
  have hu3 : HasDerivAt (fun α : ℝ => 1 - α) (-1) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).const_sub 1
  have hF1 := MHD_slotPow o.slots.1 hτp hωp hθp hu1
  have hF2 := MHD_slotPow o.slots.2.1 hτp hωp hθp hu1
  have hF3 := MHD_slotPow o.slots.2.2 hτp hωp hθp hu3
  have hS := MHD.five hF1 hF2 hF3
  have hR := MHD_gpow hρp (hasDerivAt_id' (1:ℝ))
  have hT := hasDerivAt_re (hR.mul hS).trace
  have pr1 := slot_proj o.slots.1 hρp.isHermitian hτp.isHermitian hωp.isHermitian hθp.isHermitian hsupp
  have pr2 := slot_proj o.slots.2.1 hρp.isHermitian hτp.isHermitian hωp.isHermitian hθp.isHermitian hsupp
  have pr3 := slot_proj o.slots.2.2 hρp.isHermitian hτp.isHermitian hωp.isHermitian hθp.isHermitian hsupp
  simp only [sub_self, zero_div, slotD_zero, one_smul, cfc_logg1 hρp.isHermitian,
    gpow_one_eq hρp.isHermitian] at hT
  set P1 := slotPow o.slots.1 τ ω θ 0
  set P2 := slotPow o.slots.2.1 τ ω θ 0
  set P3 := slotPow o.slots.2.2 τ ω θ 0
  have e1 : mlog ρ * ρ * (P1 * P2 * P3 * P2 * P1) = mlog ρ * ρ := by
    simp only [← Matrix.mul_assoc, absorb _ _ _ pr1.2, absorb _ _ _ pr2.2, absorb _ _ _ pr3.2]
  rw [Matrix.trace_add, e1, trace5 ρ P1 P2 P3 _ _ _ pr1.2 pr1.1 pr2.2 pr2.1 pr3.2 pr3.1] at hT
  refine ereal_limit (Q := fun α => Qα o ρ τ ω θ α) ?_ ?_
  · refine hT.congr_deriv ?_
    have hsum := Lsl_sum o τ ω θ
    have e : (ρ * Lsl o.slots.1 τ ω θ).trace + (ρ * Lsl o.slots.2.1 τ ω θ).trace +
        (ρ * Lsl o.slots.2.2 τ ω θ).trace =
        (ρ * onAC B (mlog τ)).trace - (ρ * onC A B (mlog ω)).trace +
          (ρ * onBC A (mlog θ)).trace := by
      rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add, hsum]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
    have hc : (mlog ρ * ρ).trace = (ρ * mlog ρ).trace := Matrix.trace_mul_comm _ _
    have goal : (mlog ρ * ρ).trace + (2 * (ρ * ((-1 / 2 : ℝ) • Lsl o.slots.1 τ ω θ)).trace +
        2 * (ρ * ((-1 / 2 : ℝ) • Lsl o.slots.2.1 τ ω θ)).trace +
        (ρ * ((-1 : ℝ) • Lsl o.slots.2.2 τ ω θ)).trace) = (ρ * logOp ρ τ θ ω).trace := by
      simp only [Matrix.mul_smul, Matrix.trace_smul, logOp, Matrix.mul_add, Matrix.mul_sub,
        Matrix.trace_add, Matrix.trace_sub, Complex.real_smul]
      push_cast
      linear_combination (-1 : ℂ) * e + hc
    unfold delta
    rw [← goal]
  · show (gpow ρ 1 * sandwichOp o τ ω θ (1 - 1)).trace.re = 1
    rw [gpow_one_eq hρp.isHermitian, sub_self]
    simp only [sandwichOp, zero_div]
    change (ρ * (P1 * P2 * P3 * P2 * P1)).trace.re = 1
    simp only [← Matrix.mul_assoc, pr1.2, pr2.2, pr3.2]
    rw [hρ.2]; simp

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

theorem thm20 (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef)
    (o : RenyiCMI.Ordering) :
    Tendsto (fun α => deltaTα o ρ τ ω θ α) (𝓝[≠] 1) (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) := by
  have hρp := hρ.1
  have hτp := hτ.1
  have hθp := hθ.1
  have hωp := hω.1
  have hu1 : HasDerivAt (fun α : ℝ => (1 - α) / α / 2) (-1 / 2) 1 := by
    have h := (((hasDerivAt_id' (1:ℝ)).const_sub 1).div (hasDerivAt_id' (1:ℝ))
      (by norm_num)).div_const 2
    exact h.congr_deriv (by norm_num)
  have hu3 : HasDerivAt (fun α : ℝ => (1 - α) / α) (-1) 1 := by
    have h := ((hasDerivAt_id' (1:ℝ)).const_sub 1).div (hasDerivAt_id' (1:ℝ)) (by norm_num)
    exact h.congr_deriv (by norm_num)
  have hRR : gpow ρ (1 / 2) * gpow ρ (1 / 2) = ρ := gpow_half_sq hρp
  have hRh : (gpow ρ (1 / 2)).IsHermitian := gpow_herm ρ _
  have P1 := slotPow_zero_pd o.slots.1 hτpd hωpd hθpd
  have P2 := slotPow_zero_pd o.slots.2.1 hτpd hωpd hθpd
  have P3 := slotPow_zero_pd o.slots.2.2 hτpd hωpd hθpd
  have hF1 := MHD_slotPow o.slots.1 hτp hωp hθp hu1
  have hF2 := MHD_slotPow o.slots.2.1 hτp hωp hθp hu1
  have hF3 := MHD_slotPow o.slots.2.2 hτp hωp hθp hu3
  have hS := MHD.five hF1 hF2 hF3
  have hM := ((MHD.const (gpow ρ (1 / 2)) 1).mul hS).mul (MHD.const (gpow ρ (1 / 2)) 1)
  set Mf : ℝ → Matrix (A × B × C) (A × B × C) ℂ :=
    fun α => gpow ρ (1 / 2) * sandwichOp o τ ω θ ((1 - α) / α) * gpow ρ (1 / 2) with hMf
  set L := Lsl o.slots.1 τ ω θ + Lsl o.slots.2.1 τ ω θ + Lsl o.slots.2.2 τ ω θ with hL
  have hT : HasDerivAt (fun α => (Mf α).trace.re) (-(ρ * L).trace.re) 1 := by
    refine (hasDerivAt_re hM.trace).congr_deriv ?_
    simp only [sub_self, zero_div, slotD_zero, P1, P2, P3, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.trace_mul_cycle, hRR, ← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.mul_neg, hL]
    congr 3
    module
  have hM1 : Mf 1 = ρ := by
    simp only [hMf, sub_self, zero_div, sandwichOp, P1, P2, P3, Matrix.mul_one, hRR]
  have hT1 : (Mf 1).trace.re = 1 := by rw [hM1, hρ.2]; simp
  have hpsd : ∀ α, (Mf α).PosSemidef := by
    intro α
    have h3 := slotPow_psd o.slots.2.2 hτp hωp hθp ((1 - α) / α)
    have hF1h := (slotPow_psd o.slots.1 hτp hωp hθp ((1 - α) / α / 2)).isHermitian
    have hF2h := (slotPow_psd o.slots.2.1 hτp hωp hθp ((1 - α) / α / 2)).isHermitian
    have := h3.conjTranspose_mul_mul_same
      (slotPow o.slots.2.1 τ ω θ ((1 - α) / α / 2) * slotPow o.slots.1 τ ω θ ((1 - α) / α / 2) *
        gpow ρ (1 / 2))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF2h.eq, hF1h.eq, hRh.eq] at this
    convert this using 1
    simp only [hMf, sandwichOp, Matrix.mul_assoc]
  have hTc : Tendsto (fun α => (Mf α).trace.re) (𝓝 1) (𝓝 1) := by
    have := hT.continuousAt.tendsto; rwa [hT1] at this
  have hev : ∀ᶠ α in 𝓝 (1:ℝ), (Mf α).trace.re ≤ 2 :=
    hTc.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))
  have hev2 : ∀ᶠ α in 𝓝 (1:ℝ), |α - 1| ≤ 1 / 2 := by
    have : Metric.closedBall (1:ℝ) (1 / 2) ∈ 𝓝 1 := Metric.closedBall_mem_nhds 1 (by norm_num)
    filter_upwards [this] with α hα
    rwa [Metric.mem_closedBall, Real.dist_eq] at hα
  have hMt : Tendsto Mf (𝓝 1) (𝓝 ρ) := by
    have := hM.tendsto; rw [← hM1]; exact this
  have hG := tendsto_cfc_xlogx (l := 𝓝[≠] (1:ℝ)) (hMt.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun α h => ⟨hpsd α, h⟩)) hρp
    (by rw [hρ.2]; norm_num)
  have hTs := hasDerivAt_iff_tendsto_slope.mp hT
  set N : ℝ := (Fintype.card (A × B × C) : ℝ) with hN
  have hE : Tendsto (fun α => (α - 1)⁻¹ * ((gpow (Mf α) α).trace.re - (Mf α).trace.re -
      (α - 1) * (cfc (fun x : ℝ => x * Real.log x) (Mf α)).trace.re)) (𝓝[≠] 1) (𝓝 0) := by
    have hlim : Tendsto (fun α : ℝ => N * 16 * |α - 1|) (𝓝[≠] 1) (𝓝 0) := by
      have : Tendsto (fun α : ℝ => N * 16 * |α - 1|) (𝓝 1) (𝓝 (N * 16 * |1 - 1|)) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs))).tendsto 1
      simp only [sub_self, abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev,
      eventually_nhdsWithin_of_eventually_nhds hev2, self_mem_nhdsWithin] with α h1 h2 h3
    have hb := trace_bound (hpsd α) h1 α h2
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr h3
    have hpos : 0 < |α - 1| := abs_pos.mpr hne
    rw [inv_mul_le_iff₀ hpos]
    calc _ ≤ N * (16 * (α - 1) ^ 2) := hb
      _ = |α - 1| * (N * 16 * |α - 1|) := by rw [← sq_abs]; ring
  have hsum := (hTs.add hG).add hE
  have hQ1 : (gpow (Mf 1) 1).trace.re = 1 := by
    rw [hM1, gpow_one_eq hρp.isHermitian, hρ.2]; simp
  have hslope : Tendsto (slope (fun α => (gpow (Mf α) α).trace.re) 1) (𝓝[≠] 1)
      (𝓝 (-(ρ * L).trace.re + (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re + 0)) := by
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
    simp only [slope_def_field, hT1, hQ1]
    field_simp
    ring
  have hQ := hasDerivAt_iff_tendsto_slope.mpr hslope
  have hval : -(ρ * L).trace.re + (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re + 0 =
      delta ρ τ θ ω := by
    have hc := cfc_mul_herm hρp.isHermitian (fun x : ℝ => x) Real.log
    rw [cfc_id' ℝ ρ (p := IsSelfAdjoint) hρp.isHermitian] at hc
    rw [← hc, hL, Lsl_sum o τ ω θ]
    unfold delta logOp
    simp only [mlog, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re]
    ring
  rw [hval] at hQ
  exact ereal_limit hQ hQ1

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

theorem thm11 (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hpd : ρ.PosDef) :
    Tendsto (fun α => renyiCMI ρ α) (𝓝[≠] 1) (𝓝 ((cmi ρ : ℝ) : EReal)) := by
  have hρp := hρ.1
  have hne : Nonempty (A × B × C) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hρ.2
    simp [Matrix.trace] at this
  haveI : Nonempty A := ⟨hne.some.1⟩
  haveI : Nonempty B := ⟨hne.some.2.1⟩
  haveI : Nonempty C := ⟨hne.some.2.2⟩
  set τ := margAC ρ with hτdef
  set ω := margC ρ with hωdef
  set θ0 := margBC ρ with hθdef
  have hθpd : θ0.PosDef := ptl_pd hpd
  have hωpd : ω.PosDef := ptl_pd hθpd
  have hτpd : τ.PosDef := by
    apply ptl_pd
    rw [Matrix.reindex_apply]
    exact hpd.submatrix (swapAB A B C).symm.injective
  have hθt : θ0.trace = 1 := by rw [hθdef, margBC, trace_ptl, hρ.2]
  have hωt : ω.trace = 1 := by rw [hωdef, margC, trace_ptl]; exact hθt
  have hτt : τ.trace = 1 := by
    rw [hτdef, margAC, trace_ptl, Matrix.reindex_apply, trace_sub_equiv, hρ.2]
  have hθd : WildeQIT.IsDensityOperator θ0 := ⟨hθpd.posSemidef, hθt⟩
  have hωd : WildeQIT.IsDensityOperator ω := ⟨hωpd.posSemidef, hωt⟩
  have hτd : WildeQIT.IsDensityOperator τ := ⟨hτpd.posSemidef, hτt⟩
  have honBC : (onBC A θ0).PosDef := Matrix.PosDef.one.kronecker hθpd
  have honC : (onC A B ω).PosDef :=
    Matrix.PosDef.one.kronecker (Matrix.PosDef.one.kronecker hωpd)
  have honAC : (onAC B τ).PosDef := onAC_pd hτpd
  -- the value
  have hcmi : delta ρ τ θ0 ω = cmi ρ := by
    unfold delta logOp cmi vnEntropy
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, trace_mul_onAC, trace_mul_onBC, trace_mul_onC]
    ring
  -- upper bound
  have hsupp : SuppCond ρ τ θ0 ω :=
    ⟨suppLE_of_pd _ honAC, suppLE_of_pd _ honBC, suppLE_of_pd _ honC⟩
  have hup := thm9 ρ hρ τ hτd θ0 hθd ω hωd hsupp .tau_omega_theta
  rw [hcmi] at hup
  have hle_up : ∀ α, renyiCMI ρ α ≤ deltaα .tau_omega_theta ρ τ ω θ0 α := fun α =>
    iInf_le (fun σ : FeasBC ρ => deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ.1 α)
      ⟨θ0, hθd, suppLE_of_pd _ honBC⟩
  -- lower bound machinery
  have hu1 : HasDerivAt (fun α : ℝ => (1 - α) / 2) (-1 / 2) 1 := by
    have := ((hasDerivAt_id' (1:ℝ)).const_sub 1).div_const 2
    exact this.congr_deriv (by norm_num)
  have hF1 := MHD_slotPow .omega hτd.1 hωd.1 hθd.1 hu1
  have hF2 := MHD_slotPow .tau hτd.1 hωd.1 hθd.1 hu1
  have hF3 := MHD_gpow hρp (hasDerivAt_id' (1:ℝ))
  have hW := MHD.five hF1 hF2 hF3
  have hYm := MHD_ptl hW
  set Yf : ℝ → Matrix (B × C) (B × C) ℂ := fun α => margBC
    (onC A B (gpow ω (-((1 - α) / 2))) * onAC B (gpow τ ((1 - α) / 2)) * gpow ρ α *
      onAC B (gpow τ ((1 - α) / 2)) * onC A B (gpow ω (-((1 - α) / 2)))) with hYdef
  set Tp : ℝ := (ρ * mlog ρ).trace.re + (ω * mlog ω).trace.re - (τ * mlog τ).trace.re with hTp
  have P1 := slotPow_zero_pd .omega hτpd hωpd hθpd
  have P2 := slotPow_zero_pd .tau hτpd hωpd hθpd
  have hT : HasDerivAt (fun α => (Yf α).trace.re) Tp 1 := by
    refine (hasDerivAt_re hYm.trace).congr_deriv ?_
    simp only [sub_self, zero_div, slotD_zero, P1, P2, one_smul, cfc_logg1 hρp.isHermitian,
      gpow_one_eq hρp.isHermitian, Matrix.one_mul, Matrix.mul_one]
    rw [trace_ptl]
    simp only [Lsl, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, smul_neg, Complex.add_re, Complex.neg_re,
      Complex.smul_re, smul_eq_mul]
    rw [Matrix.trace_mul_comm (onC A B (mlog ω)) ρ, Matrix.trace_mul_comm (onAC B (mlog τ)) ρ,
      Matrix.trace_mul_comm (mlog ρ) ρ, trace_mul_onC, trace_mul_onAC, hTp]
    ring
  have hY1 : Yf 1 = θ0 := by
    simp only [hYdef]
    rw [sub_self, zero_div, neg_zero, gpow_zero_pd hωpd, gpow_zero_pd hτpd,
      gpow_one_eq hρp.isHermitian, onAC_one]
    simp only [onC, idT_one, Matrix.one_mul, Matrix.mul_one]
    exact hθdef.symm
  have hT1 : (Yf 1).trace.re = 1 := by rw [hY1, hθt]; simp
  have hYpsd : ∀ α, (Yf α).PosSemidef := by
    intro α
    apply ptl_psd
    have hPω : (onC A B (gpow ω (-((1 - α) / 2)))).IsHermitian :=
      (slotPow_psd .omega hτd.1 hωd.1 hθd.1 ((1 - α) / 2)).isHermitian
    have hPτ : (onAC B (gpow τ ((1 - α) / 2))).IsHermitian :=
      (slotPow_psd .tau hτd.1 hωd.1 hθd.1 ((1 - α) / 2)).isHermitian
    have := (gpow_psd hρp α).conjTranspose_mul_mul_same
      (onAC B (gpow τ ((1 - α) / 2)) * onC A B (gpow ω (-((1 - α) / 2))))
    rw [Matrix.conjTranspose_mul, hPω.eq, hPτ.eq] at this
    convert this using 1
    simp only [Matrix.mul_assoc]
  have hTc : Tendsto (fun α => (Yf α).trace.re) (𝓝 1) (𝓝 1) := by
    have := hT.continuousAt.tendsto; rwa [hT1] at this
  have hev : ∀ᶠ α in 𝓝 (1:ℝ), (Yf α).trace.re ≤ 2 :=
    hTc.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))
  have hev2 : ∀ᶠ α in 𝓝 (1:ℝ), |α - 1| ≤ 1 / 3 := by
    have : Metric.closedBall (1:ℝ) (1 / 3) ∈ 𝓝 1 := Metric.closedBall_mem_nhds 1 (by norm_num)
    filter_upwards [this] with α hα
    rwa [Metric.mem_closedBall, Real.dist_eq] at hα
  have hYt : Tendsto Yf (𝓝 1) (𝓝 θ0) := by
    have := hYm.tendsto; rw [← hY1]; exact this
  have hG := tendsto_cfc_xlogx (l := 𝓝[≠] (1:ℝ)) (hYt.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun α h => ⟨hYpsd α, h⟩)) hθd.1
    (by rw [hθt]; norm_num)
  have hTs := hasDerivAt_iff_tendsto_slope.mp hT
  set N : ℝ := (Fintype.card (B × C) : ℝ) with hN
  set F : ℝ → ℝ := fun α => (gpow (Yf α) (1 / α)).trace.re with hFdef
  set G : ℝ → ℝ := fun α => (cfc (fun x : ℝ => x * Real.log x) (Yf α)).trace.re with hGdef
  have hE : Tendsto (fun α => (α - 1)⁻¹ * (F α - (Yf α).trace.re - (1 / α - 1) * G α))
      (𝓝[≠] 1) (𝓝 0) := by
    have hlim : Tendsto (fun α : ℝ => N * 36 * |α - 1|) (𝓝[≠] 1) (𝓝 0) := by
      have : Tendsto (fun α : ℝ => N * 36 * |α - 1|) (𝓝 1) (𝓝 (N * 36 * |1 - 1|)) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs))).tendsto 1
      simp only [sub_self, abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev,
      eventually_nhdsWithin_of_eventually_nhds hev2, self_mem_nhdsWithin] with α h1 h2 h3
    have hα1 : 2 / 3 ≤ α := by have := abs_le.mp h2; linarith
    have hα2 : α ≤ 4 / 3 := by have := abs_le.mp h2; linarith
    have hα0 : 0 < α := by linarith
    have hp : |1 / α - 1| ≤ 1 / 2 := by
      rw [abs_le]; constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hα0]; nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hα0]; nlinarith
    have hb := trace_bound (hYpsd α) h1 (1 / α) hp
    have hsq : (1 / α - 1) ^ 2 ≤ 9 / 4 * (α - 1) ^ 2 := by
      have e : 1 / α - 1 = (1 - α) / α := by field_simp
      rw [e, div_pow, div_le_iff₀ (by positivity)]
      have h49 : 0 ≤ α ^ 2 - 4 / 9 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (α - 1)) h49]
    have hN0 : 0 ≤ N := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr h3
    have hpos : 0 < |α - 1| := abs_pos.mpr hne
    rw [inv_mul_le_iff₀ hpos]
    calc _ ≤ N * (16 * (1 / α - 1) ^ 2) := hb
      _ ≤ N * (16 * (9 / 4 * (α - 1) ^ 2)) := by gcongr
      _ = |α - 1| * (N * 36 * |α - 1|) := by rw [← sq_abs]; ring
  set g : ℝ → ℝ := fun α => α * F α + 1 - α with hgdef
  have hF1' : F 1 = 1 := by
    simp only [hFdef]; rw [hY1, div_one, gpow_one_eq hθd.1.isHermitian, hθt]; simp
  have hg1 : g 1 = 1 := by simp only [hgdef, hF1']; ring
  have hid : Tendsto (fun α : ℝ => α) (𝓝[≠] 1) (𝓝 1) :=
    (continuous_id.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hsum := ((hid.mul hTs).sub hG).add (hid.mul hE)
  have hgs : Tendsto (slope g 1) (𝓝[≠] 1)
      (𝓝 (1 * Tp - (cfc (fun x : ℝ => x * Real.log x) θ0).trace.re + 1 * 0)) := by
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hev2]
      with α hα h2
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα
    have hα0 : α ≠ 0 := by have := abs_le.mp h2; intro h; rw [h] at this; linarith
    simp only [slope_def_field, hgdef, hF1', hT1]
    field_simp
    ring
  have hval : 1 * Tp - (cfc (fun x : ℝ => x * Real.log x) θ0).trace.re + 1 * 0 = cmi ρ := by
    have hc := cfc_mul_herm hθd.1.isHermitian (fun x : ℝ => x) Real.log
    rw [cfc_id' ℝ θ0 (p := IsSelfAdjoint) hθd.1.isHermitian] at hc
    rw [← hc, hTp]
    unfold cmi vnEntropy
    simp only [mlog]
    ring
  rw [hval] at hgs
  have hg := hasDerivAt_iff_tendsto_slope.mpr hgs
  have hlow := ereal_limit hg hg1
  have hgc : Tendsto g (𝓝 1) (𝓝 1) := by
    have := hg.continuousAt.tendsto; rwa [hg1] at this
  have hgpos : ∀ᶠ α in 𝓝 (1:ℝ), 0 < g α := hgc.eventually (lt_mem_nhds zero_lt_one)
  have hle_low : ∀ᶠ α in 𝓝[≠] (1:ℝ), (((α - 1)⁻¹ : ℝ) : EReal) * elog (g α) ≤ renyiCMI ρ α := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev2,
      eventually_nhdsWithin_of_eventually_nhds hgpos, self_mem_nhdsWithin] with α h2 h4 h3
    have hα0 : 0 < α := by have := abs_le.mp h2; linarith
    apply le_iInf
    rintro ⟨σ, hσd, hσs⟩
    have hσpd := feas_pd hpd hσd.1 hσs
    have hk := key_ineq (hYpsd α) hσpd (by rw [hσd.2]; simp) α hα0
    show _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) * elog (Qα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ α)
    rw [Q_eq]
    set Q := (Yf α * gpow σ (1 - α)).trace.re with hQdef
    change _ ≤ (((α - 1)⁻¹ : ℝ) : EReal) * elog Q
    rcases lt_or_gt_of_ne h3 with hlt | hgt
    · have hc : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hQg : Q ≤ g α := by
        have := hk.2 hlt; simp only [hgdef, hFdef]; linarith
      by_cases hQp : 0 < Q
      · unfold elog
        rw [if_pos h4, if_pos hQp, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonpos_left (Real.log_le_log hQp hQg) hc.le
      · unfold elog
        rw [if_neg hQp, EReal.coe_mul_bot_of_neg hc]; exact le_top
    · have hc : 0 < (α - 1)⁻¹ := inv_pos.mpr (by linarith)
      have hQg : g α ≤ Q := by
        have := hk.1 hgt; simp only [hgdef, hFdef]; linarith
      have hQp : 0 < Q := lt_of_lt_of_le h4 hQg
      unfold elog
      rw [if_pos h4, if_pos hQp, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h4 hQg) hc.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup hle_low
    (Eventually.of_forall hle_up)

end RCMIH

open RenyiCMI

theorem solution {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hpd : ρ.PosDef) :
    Tendsto (fun α => renyiCMI ρ α) (𝓝[≠] 1) (𝓝 ((cmi ρ : ℝ) : EReal)) :=
  RCMIH.thm11 ρ hρ hpd
