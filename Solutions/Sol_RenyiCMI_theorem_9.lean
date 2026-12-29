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

end RCMIH

open RenyiCMI

theorem solution {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hsupp : SuppCond ρ τ θ ω) :
    ∀ o : RenyiCMI.Ordering, Tendsto (fun α => deltaα o ρ τ ω θ α) (𝓝[≠] 1)
      (𝓝 ((delta ρ τ θ ω : ℝ) : EReal)) :=
  fun o => RCMIH.thm9 ρ hρ τ hτ θ hθ ω hω hsupp o
