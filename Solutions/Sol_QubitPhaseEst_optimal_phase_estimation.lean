import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsSeed
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_infidCost
import Definitions.Def_QubitPhaseEst_sgSeed
import Definitions.Def_QubitPhaseEst_optValue
import Definitions.Def_QubitPhaseEst_IsStandardBasis
import Definitions.Def_QubitPhaseEst_phaseShift

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- product operator -/
def TT {N : ℕ} (f : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qb N) (Qb N) ℂ :=
  fun x y => ∏ j, f j (x j) (y j)

lemma TT_one {N : ℕ} : TT (1 : Fin N → Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  unfold TT
  by_cases h : x = y
  · subst h; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply_ne hj])

lemma TT_mul {N : ℕ} (f g : Fin N → Matrix (Fin 2) (Fin 2) ℂ) : TT (f * g) = TT f * TT g := by
  ext x y
  simp only [TT, Matrix.mul_apply, Pi.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

/-- hom -/
def TTh (N : ℕ) : (Fin N → Matrix (Fin 2) (Fin 2) ℂ) →* Matrix (Qb N) (Qb N) ℂ where
  toFun := TT
  map_one' := TT_one
  map_mul' := TT_mul

lemma siteOp_eq {N : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k A = TT (Pi.mulSingle k A) := by
  ext x y
  unfold siteOp TT
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Matrix.of_apply, Pi.mulSingle_eq_same]
  have h1 : ∏ j ∈ Finset.univ.erase k, (Pi.mulSingle k A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) j (x j) (y j)
      = ∏ j ∈ Finset.univ.erase k, (if x j = y j then (1:ℂ) else 0) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply]
  rw [h1]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro j hj
    rw [if_pos (h j (Finset.ne_of_mem_erase hj))]
  · push Not at h
    obtain ⟨l, hl, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩) (by rw [if_neg hne]), mul_zero]

lemma siteOp_mul {N : ℕ} (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k A * siteOp k B = siteOp k (A * B) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, ← TT_mul, Pi.mulSingle_mul]

lemma siteOp_one {N : ℕ} (k : Fin N) : siteOp k (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [siteOp_eq, Pi.mulSingle_one, TT_one]

lemma siteOp_comm {N : ℕ} {k l : Fin N} (h : k ≠ l) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k A * siteOp l B = siteOp l B * siteOp k A := by
  rw [siteOp_eq, siteOp_eq, ← TT_mul, ← TT_mul]
  exact congrArg TT (Pi.mulSingle_commute (f := fun _ : Fin N => Matrix (Fin 2) (Fin 2) ℂ) h A B).eq

lemma siteOp_add {N : ℕ} (k : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (A + B) = siteOp k A + siteOp k B := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma siteOp_smul {N : ℕ} (k : Fin N) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (c • A) = c • siteOp k A := by
  ext x y; simp only [siteOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

lemma siteOp_ct {N : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp k A)ᴴ = siteOp k Aᴴ := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.conjTranspose_apply]
  have : (∀ l, l ≠ k → y l = x l) ↔ (∀ l, l ≠ k → x l = y l) :=
    ⟨fun h l hl => (h l hl).symm, fun h l hl => (h l hl).symm⟩
  by_cases h : ∀ l, l ≠ k → x l = y l
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]; simp

/-- site hom -/
def siteHom {N : ℕ} (k : Fin N) : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Qb N) (Qb N) ℂ :=
  AlgHom.ofLinearMap
    { toFun := siteOp k, map_add' := siteOp_add k, map_smul' := siteOp_smul k }
    (siteOp_one k) (fun A B => (siteOp_mul k A B).symm)

/-- total operator -/
def SS (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qb N) (Qb N) ℂ := ∑ k, siteOp k A

lemma SS_sub (N : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) : SS N (A - B) = SS N A - SS N B := by
  unfold SS; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => map_sub (siteHom k) A B

lemma SS_smul (N : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : SS N (c • A) = c • SS N A := by
  unfold SS; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => siteOp_smul k c A

lemma SS_ct (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : (SS N A)ᴴ = SS N Aᴴ := by
  unfold SS; rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => siteOp_ct k A

lemma SS_comm (N : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    SS N A * SS N B - SS N B * SS N A = SS N (A * B - B * A) := by
  rw [SS_sub]
  unfold SS
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => siteOp i B * siteOp j A),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [siteOp_mul, siteOp_mul]
  · intro l _ hl
    rw [siteOp_comm (Ne.symm hl), sub_self]
  · simp

lemma totalJz_eq (N : ℕ) : totalJz N = SS N ((1/2 : ℂ) • BBPSSW.Distill.pauli .z) := by
  rw [SS_smul]; unfold totalJz SS; rw [Finset.smul_sum]

lemma totalJplus_eq (N : ℕ) : totalJplus N = SS N sigmaPlus := rfl

lemma Jz_herm (N : ℕ) : (totalJz N)ᴴ = totalJz N := by
  rw [totalJz_eq, SS_ct]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [BBPSSW.Distill.pauli]

lemma comm_pm (N : ℕ) : totalJplus N * (totalJplus N)ᴴ = (totalJplus N)ᴴ * totalJplus N + (2:ℂ) • totalJz N := by
  rw [← sub_eq_iff_eq_add', totalJplus_eq, SS_ct, SS_comm, totalJz_eq, ← SS_smul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [BBPSSW.Distill.pauli, sigmaPlus, Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma comm_zp (N : ℕ) : totalJz N * totalJplus N = totalJplus N * totalJz N + totalJplus N := by
  rw [← sub_eq_iff_eq_add', totalJplus_eq, totalJz_eq, SS_comm]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [BBPSSW.Distill.pauli, sigmaPlus, Matrix.mul_apply]
  norm_num

lemma comm_zm (N : ℕ) : totalJz N * (totalJplus N)ᴴ = (totalJplus N)ᴴ * totalJz N - (totalJplus N)ᴴ := by
  have h := congrArg Matrix.conjTranspose (comm_zp N)
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Jz_herm] at h
  rw [h]; abel

/-! exponentials -/

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma exp_hasSum {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X

lemma siteHom_exp {N : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp k (NormedSpace.exp A) = NormedSpace.exp (siteOp k A) := by
  have hc : Continuous (siteHom (N := N) k) := (siteHom (N := N) k).toLinearMap.continuous_of_finiteDimensional
  exact NormedSpace.map_exp (siteHom (N := N) k) hc A
end

lemma _root_.HasSum.mul_right_matrix {l m n : Type*} [Fintype m] {f : ℕ → Matrix l m ℂ} {a : Matrix l m ℂ}
    (h : HasSum f a) (B : Matrix m n ℂ) : HasSum (fun k => f k * B) (a * B) := by
  have hc : Continuous (fun M : Matrix l m ℂ => M * B) := continuous_id.matrix_mul continuous_const
  exact h.map (⟨⟨fun M : Matrix l m ℂ => M * B, Matrix.zero_mul B⟩, fun M M' => Matrix.add_mul M M' B⟩ : Matrix l m ℂ →+ Matrix l n ℂ) hc

lemma _root_.HasSum.mul_left_matrix {l m n : Type*} [Fintype m] {f : ℕ → Matrix m n ℂ} {a : Matrix m n ℂ}
    (h : HasSum f a) (B : Matrix l m ℂ) : HasSum (fun k => B * f k) (B * a) := by
  have hc : Continuous (fun M : Matrix m n ℂ => B * M) := continuous_const.matrix_mul continuous_id
  exact h.map (⟨⟨fun M : Matrix m n ℂ => B * M, Matrix.mul_zero B⟩, fun M M' => Matrix.mul_add B M M'⟩ : Matrix m n ℂ →+ Matrix l n ℂ) hc

lemma exp_intertwine {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (x : Matrix n n ℂ) (B : Matrix m n ℂ) (h : X * B = B * x) :
    NormedSpace.exp X * B = B * NormedSpace.exp x := by
  have hp : ∀ k : ℕ, X ^ k * B = B * x ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']
  have h1 := (exp_hasSum X).mul_right_matrix B
  have h2 := (exp_hasSum x).mul_left_matrix B
  refine h1.unique ?_
  convert h2 using 2 with k
  rw [Matrix.smul_mul, Matrix.mul_smul, hp]

lemma tensorPow_exp (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ShadowTomography.UpperBound.tensorPow (NormedSpace.exp A) N = NormedSpace.exp (SS N A) := by
  have h1 : ShadowTomography.UpperBound.tensorPow (NormedSpace.exp A) N
      = TTh N (fun _ => NormedSpace.exp A) := rfl
  have h2 := congrArg (TTh N) (Finset.noncommProd_mulSingle (fun _ : Fin N => NormedSpace.exp A))
  rw [h1]
  refine h2.symm.trans ?_
  refine (Finset.map_noncommProd _ _ _ (TTh N)).trans ?_
  unfold SS
  rw [Matrix.exp_sum_of_commute]
  · refine Finset.noncommProd_congr rfl ?_ _
    intro k _
    rw [← siteHom_exp, siteOp_eq]; rfl
  · intro k _ l _ hkl
    exact siteOp_comm hkl A A

end QubitPhaseEst

namespace QubitPhaseEst

noncomputable def jy1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / (2 * Complex.I)) • (sigmaPlus - sigmaPlusᴴ)

noncomputable def totalJy (N : ℕ) : Matrix (Qb N) (Qb N) ℂ :=
  (1 / (2 * Complex.I)) • (totalJplus N - (totalJplus N)ᴴ)

lemma totalJy_eq (N : ℕ) : totalJy N = SS N jy1 := by
  unfold totalJy jy1
  rw [SS_smul, SS_sub, ← SS_ct, totalJplus_eq]

lemma exp_z (ψ : ℝ) : NormedSpace.exp ((-(ψ : ℂ) * Complex.I) • ((1/2 : ℂ) • BBPSSW.Distill.pauli .z)) =
    Matrix.diagonal ![Complex.exp (-((ψ/2 : ℝ) : ℂ) * Complex.I), Complex.exp (((ψ/2 : ℝ) : ℂ) * Complex.I)] := by
  have : (-(ψ : ℂ) * Complex.I) • ((1/2 : ℂ) • BBPSSW.Distill.pauli .z) =
      Matrix.diagonal ![-((ψ/2 : ℝ) : ℂ) * Complex.I, ((ψ/2 : ℝ) : ℂ) * Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [BBPSSW.Distill.pauli] <;> ring
  rw [this, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> rfl

lemma exp_y (θ : ℝ) : NormedSpace.exp ((((-θ : ℝ) : ℂ) * Complex.I) • jy1) =
    !![((Real.cos (θ/2) : ℝ) : ℂ), -((Real.sin (θ/2) : ℝ) : ℂ); ((Real.sin (θ/2) : ℝ) : ℂ), ((Real.cos (θ/2) : ℝ) : ℂ)] := by
  set V : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
  set V' : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, -Complex.I/2; 1/2, Complex.I/2]
  have hVV : V * V' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, V', Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have h := exp_intertwine ((((-θ : ℝ) : ℂ) * Complex.I) • jy1)
    (Matrix.diagonal ![-((θ/2 : ℝ) : ℂ) * Complex.I, ((θ/2 : ℝ) : ℂ) * Complex.I]) V (by
      have hI : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, jy1, sigmaPlus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
        simp [Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf)
  have h2 := congrArg (· * V') h
  simp only [Matrix.mul_assoc, hVV, Matrix.mul_one] at h2
  rw [h2, Matrix.exp_diagonal]
  have e1 : (NormedSpace.exp ![-((θ/2 : ℝ) : ℂ) * Complex.I, ((θ/2 : ℝ) : ℂ) * Complex.I] : Fin 2 → ℂ) =
      ![((Real.cos (θ/2) : ℝ) : ℂ) - ((Real.sin (θ/2) : ℝ) : ℂ) * Complex.I,
        ((Real.cos (θ/2) : ℝ) : ℂ) + ((Real.sin (θ/2) : ℝ) : ℂ) * Complex.I] := by
    ext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_cos, Complex.ofReal_sin]
    fin_cases i
    · show Complex.exp (-((θ/2 : ℝ) : ℂ) * Complex.I) = Complex.cos _ - Complex.sin _ * _
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    · show Complex.exp (((θ/2 : ℝ) : ℂ) * Complex.I) = Complex.cos _ + Complex.sin _ * _
      rw [Complex.exp_mul_I]
  rw [e1]
  generalize ((Real.cos (θ/2) : ℝ) : ℂ) = c
  generalize ((Real.sin (θ/2) : ℝ) : ℂ) = s
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [V, V', Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

noncomputable def u1 (θ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-(ψ : ℂ) * Complex.I) • ((1/2 : ℂ) • BBPSSW.Distill.pauli .z)) *
    NormedSpace.exp ((((-θ : ℝ) : ℂ) * Complex.I) • jy1)

lemma bloch_decomp (r θ ψ : ℝ) : blochState (blochVec r θ ψ) =
    u1 θ ψ * Matrix.diagonal ![(rPlus r : ℂ), (rMinus r : ℂ)] * (u1 θ ψ)ᴴ := by
  unfold u1
  rw [exp_z, exp_y]
  have hc : Real.cos θ = Real.cos (θ/2) ^ 2 - Real.sin (θ/2) ^ 2 := by
    rw [← Real.cos_two_mul']; congr 1; ring
  have hs : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hc' : Real.cos ψ = Real.cos (ψ/2) ^ 2 - Real.sin (ψ/2) ^ 2 := by
    rw [← Real.cos_two_mul']; congr 1; ring
  have hs' : Real.sin ψ = 2 * Real.sin (ψ/2) * Real.cos (ψ/2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have e1 : Complex.exp (-((ψ/2 : ℝ) : ℂ) * Complex.I) = ((Real.cos (ψ/2) : ℝ) : ℂ) - ((Real.sin (ψ/2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have e2 : Complex.exp (((ψ/2 : ℝ) : ℂ) * Complex.I) = ((Real.cos (ψ/2) : ℝ) : ℂ) + ((Real.sin (ψ/2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [e1, e2]
  have h1 := Real.sin_sq_add_cos_sq (θ/2)
  have h2 := Real.sin_sq_add_cos_sq (ψ/2)
  unfold blochState blochVec rPlus rMinus
  rw [hc, hs, hc', hs']
  generalize Real.cos (θ/2) = c at *
  generalize Real.sin (θ/2) = s at *
  generalize Real.cos (ψ/2) = c' at *
  generalize Real.sin (ψ/2) = s' at *
  have h1C : (s : ℂ)^2 + (c : ℂ)^2 = 1 := by exact_mod_cast h1
  have h2C : (s' : ℂ)^2 + (c' : ℂ)^2 = 1 := by exact_mod_cast h2
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [BBPSSW.Distill.pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, Matrix.diagonal_apply]
  · linear_combination (-((c:ℂ)^2*(1+r)/2 + (s:ℂ)^2*(1-r)/2)) * h2C - (1/2) * h1C + (s':ℂ)^2 * ((c:ℂ)^2*(1+r)/2 + (s:ℂ)^2*(1-r)/2) * hI
  · linear_combination (-(r:ℂ) * s * c * s'^2) * hI
  · linear_combination (-(r:ℂ) * s * c * s'^2) * hI
  · linear_combination (-((s:ℂ)^2*(1+r)/2 + (c:ℂ)^2*(1-r)/2)) * h2C - (1/2) * h1C + (s':ℂ)^2 * ((s:ℂ)^2*(1+r)/2 + (c:ℂ)^2*(1-r)/2) * hI

lemma tensorPow_mul {N : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ShadowTomography.UpperBound.tensorPow (A * B) N =
      ShadowTomography.UpperBound.tensorPow A N * ShadowTomography.UpperBound.tensorPow B N :=
  TT_mul (fun _ => A) (fun _ => B)

lemma tensorPow_ct {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ShadowTomography.UpperBound.tensorPow Aᴴ N = (ShadowTomography.UpperBound.tensorPow A N)ᴴ := by
  ext x y
  simp [ShadowTomography.UpperBound.tensorPow, Matrix.conjTranspose_apply]

noncomputable def qD (N : ℕ) (q : ℝ) : Matrix (Qb N) (Qb N) ℂ :=
  Matrix.diagonal fun x => ((q ^ mz x : ℝ) : ℂ)

lemma tensorPow_diag (N : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ShadowTomography.UpperBound.tensorPow (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) N =
      (((a * b) ^ ((N : ℝ) / 2) : ℝ) : ℂ) • qD N (a / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hq : 0 < a / b := div_pos ha hb
  have h0 : (a * b) ^ (1/2 : ℝ) * (a / b) ^ (1/2 : ℝ) = a := by
    rw [← Real.mul_rpow hab.le hq.le, show a * b * (a / b) = a ^ 2 by field_simp, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha.le]
  have h1 : (a * b) ^ (1/2 : ℝ) * (a / b) ^ (-1/2 : ℝ) = b := by
    rw [show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hq.le, ← Real.inv_rpow hq.le,
      ← Real.mul_rpow hab.le (inv_pos.mpr hq).le, show a * b * (a / b)⁻¹ = b ^ 2 by field_simp, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hb.le]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [ShadowTomography.UpperBound.tensorPow, Matrix.diagonal_apply_eq, qD, Matrix.smul_apply, smul_eq_mul]
    rw [mz, Real.rpow_sum_of_pos hq, show (N : ℝ) / 2 = ∑ _j : Fin N, (1/2 : ℝ) by simp [div_eq_mul_inv],
      Real.rpow_sum_of_pos hab, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize x j = i
    fin_cases i
    · simp only [Fin.zero_eta, if_true]; rw [h0]; rfl
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]; rw [h1]; rfl
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    simp only [ShadowTomography.UpperBound.tensorPow, qD, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Matrix.diagonal_apply_ne _ hj])

noncomputable def UU (N : ℕ) (θ ψ : ℝ) : Matrix (Qb N) (Qb N) ℂ :=
  NormedSpace.exp ((-(ψ : ℂ) * Complex.I) • totalJz N) *
    NormedSpace.exp ((((-θ : ℝ) : ℂ) * Complex.I) • totalJy N)

lemma R_decomp (N : ℕ) (r θ ψ : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N =
      (((rPlus r * rMinus r) ^ ((N : ℝ) / 2) : ℝ) : ℂ) •
        (UU N θ ψ * qD N (rPlus r / rMinus r) * (UU N θ ψ)ᴴ) := by
  have hU : ShadowTomography.UpperBound.tensorPow (u1 θ ψ) N = UU N θ ψ := by
    unfold u1 UU
    rw [tensorPow_mul, tensorPow_exp, tensorPow_exp, SS_smul N _ ((1/2 : ℂ) • BBPSSW.Distill.pauli .z), SS_smul N _ jy1,
      ← totalJz_eq, ← totalJy_eq]
  rw [bloch_decomp, tensorPow_mul, tensorPow_mul, tensorPow_ct, hU,
    tensorPow_diag N _ _ (by unfold rPlus; linarith) (by unfold rMinus; linarith)]
  rw [Matrix.mul_smul, Matrix.smul_mul]

end QubitPhaseEst

namespace QubitPhaseEst

lemma ip_adj {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma ip_orth {n : Type*} [Fintype n] (A : Matrix n n ℂ) (hA : Aᴴ = A) (a b : ℝ) (u v : n → ℂ)
    (hu : A *ᵥ u = (a : ℂ) • u) (hv : A *ᵥ v = (b : ℂ) • v) (hne : a ≠ b) : star u ⬝ᵥ v = 0 := by
  have h := ip_adj A u v
  rw [hA, hu, hv, star_smul, smul_dotProduct, dotProduct_smul] at h
  have h2 : ((a : ℂ) - (b : ℂ)) * (star u ⬝ᵥ v) = 0 := by
    have : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    rw [this, smul_eq_mul, smul_eq_mul] at h
    rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hne
  · exact h3

lemma lc_sq (n i : ℕ) (h : i ≤ n) : ladderCoeff n (i+1) ^ 2 = ((i : ℝ) + 1) * ((n : ℝ) - i) := by
  have h' : (i : ℝ) ≤ n := by exact_mod_cast h
  have e : ((n : ℝ) / 2) * ((n : ℝ) / 2 + 1) - spinM n (i+1) * (spinM n (i+1) + 1) = ((i : ℝ) + 1) * ((n : ℝ) - i) := by
    unfold spinM; push_cast; ring
  unfold ladderCoeff
  rw [e, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]

lemma lc_pos (n i : ℕ) (h : i < n) : 0 < ladderCoeff n (i+1) := by
  have h' : (i : ℝ) < n := by exact_mod_cast h
  have h1 := lc_sq n i h.le
  have h2 : 0 ≤ ladderCoeff n (i+1) := Real.sqrt_nonneg _
  have h3 : 0 < ((i : ℝ) + 1) * ((n : ℝ) - i) := mul_pos (by positivity) (by linarith)
  rcases h2.eq_or_lt with h4 | h4
  · rw [← h1, ← h4] at h3; norm_num at h3
  · exact h4

/-- the lowering ladder -/
noncomputable def lad {N : ℕ} (n : ℕ) (v : Qb N → ℂ) : ℕ → (Qb N → ℂ)
  | 0 => v
  | i+1 => ((ladderCoeff n (i+1) : ℂ)⁻¹) • ((totalJplus N)ᴴ *ᵥ lad n v i)

lemma lad_z {N : ℕ} (n : ℕ) (v : Qb N → ℂ) (hz : totalJz N *ᵥ v = (((n : ℝ) / 2 : ℝ) : ℂ) • v) :
    ∀ i, totalJz N *ᵥ lad n v i = ((spinM n i : ℝ) : ℂ) • lad n v i := by
  intro i
  induction i with
  | zero => simpa [lad, spinM] using hz
  | succ i ih =>
    simp only [lad]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, comm_zm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, smul_comm (((spinM n (i+1) : ℝ) : ℂ))]
    congr 1
    have : ((spinM n (i+1) : ℝ) : ℂ) = ((spinM n i : ℝ) : ℂ) - 1 := by unfold spinM; push_cast; ring
    rw [this, sub_smul, one_smul]

lemma lad_step {N : ℕ} (n : ℕ) (v : Qb N → ℂ) (hz : totalJz N *ᵥ v = (((n : ℝ) / 2 : ℝ) : ℂ) • v) (i : ℕ)
    (hi : i < n)
    (h : (totalJplus N)ᴴ *ᵥ (totalJplus N *ᵥ lad n v i) = (((i : ℝ) * ((n : ℝ) - i + 1) : ℝ) : ℂ) • lad n v i) :
    totalJplus N *ᵥ lad n v (i+1) = ((ladderCoeff n (i+1) : ℝ) : ℂ) • lad n v i := by
  have hc := lc_pos n i hi
  have hcC : ((ladderCoeff n (i+1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [lad]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, comm_pm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h,
    Matrix.smul_mulVec, lad_z n v hz, smul_smul, ← add_smul, smul_smul]
  congr 1
  have h1 := lc_sq n i hi.le
  have h2 : ((ladderCoeff n (i+1) : ℝ) : ℂ) ^ 2 = ((i : ℂ) + 1) * ((n : ℂ) - i) := by exact_mod_cast h1
  rw [inv_mul_eq_iff_eq_mul₀ hcC, ← pow_two, h2]
  unfold spinM; push_cast; ring

lemma lad_mp {N : ℕ} (n : ℕ) (v : Qb N → ℂ) (hz : totalJz N *ᵥ v = (((n : ℝ) / 2 : ℝ) : ℂ) • v)
    (hp : totalJplus N *ᵥ v = 0) : ∀ i ≤ n,
    (totalJplus N)ᴴ *ᵥ (totalJplus N *ᵥ lad n v i) = (((i : ℝ) * ((n : ℝ) - i + 1) : ℝ) : ℂ) • lad n v i := by
  intro i
  induction i with
  | zero => intro _; simp [lad, hp]
  | succ i ih =>
    intro hi
    have hi' : i < n := hi
    have hc := lc_pos n i hi'
    have hcC : ((ladderCoeff n (i+1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [lad_step n v hz i hi' (ih hi'.le), Matrix.mulVec_smul]
    simp only [lad]
    rw [smul_smul]
    congr 1
    have h2 : ((ladderCoeff n (i+1) : ℝ) : ℂ) ^ 2 = ((i : ℂ) + 1) * ((n : ℂ) - i) := by exact_mod_cast lc_sq n i hi'.le
    rw [eq_mul_inv_iff_mul_eq₀ hcC, ← pow_two, h2]
    push_cast; ring

lemma lad_p {N : ℕ} (n : ℕ) (v : Qb N → ℂ) (hz : totalJz N *ᵥ v = (((n : ℝ) / 2 : ℝ) : ℂ) • v)
    (hp : totalJplus N *ᵥ v = 0) (i : ℕ) (hi : i < n) :
    totalJplus N *ᵥ lad n v (i+1) = ((ladderCoeff n (i+1) : ℝ) : ℂ) • lad n v i :=
  lad_step n v hz i hi (lad_mp n v hz hp i hi.le)

lemma lad_ip {N : ℕ} (n : ℕ) (v w : Qb N → ℂ) 
    (hz' : totalJz N *ᵥ w = (((n : ℝ) / 2 : ℝ) : ℂ) • w)
    (hp' : totalJplus N *ᵥ w = 0) : ∀ i ≤ n, star (lad n v i) ⬝ᵥ lad n w i = star v ⬝ᵥ w := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hi' : i < n := hi
    have hcC : ((ladderCoeff n (i+1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (lc_pos n i hi').ne'
    have e : lad n v (i+1) = ((ladderCoeff n (i+1) : ℂ)⁻¹) • ((totalJplus N)ᴴ *ᵥ lad n v i) := rfl
    rw [e, star_smul, smul_dotProduct, ip_adj, Matrix.conjTranspose_conjTranspose, lad_p n w hz' hp' i hi',
      dotProduct_smul, ih hi'.le, smul_smul]
    have : star ((ladderCoeff n (i+1) : ℂ)⁻¹) = (ladderCoeff n (i+1) : ℂ)⁻¹ := by
      rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _
    rw [this, inv_mul_cancel₀ hcC, one_smul]

/-- Casimir -/
noncomputable def Cas (N : ℕ) : Matrix (Qb N) (Qb N) ℂ :=
  (totalJplus N)ᴴ * totalJplus N + totalJz N * totalJz N + totalJz N

lemma Cas_herm (N : ℕ) : (Cas N)ᴴ = Cas N := by
  unfold Cas
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Jz_herm]

lemma lad_cas {N : ℕ} (n : ℕ) (v : Qb N → ℂ) (hz : totalJz N *ᵥ v = (((n : ℝ) / 2 : ℝ) : ℂ) • v)
    (hp : totalJplus N *ᵥ v = 0) (i : ℕ) (hi : i ≤ n) :
    Cas N *ᵥ lad n v i = (((n : ℝ) / 2 * ((n : ℝ) / 2 + 1) : ℝ) : ℂ) • lad n v i := by
  unfold Cas
  rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lad_mp n v hz hp i hi,
    lad_z n v hz, Matrix.mulVec_smul, lad_z n v hz, smul_smul, ← add_smul, ← add_smul]
  congr 1
  unfold spinM; push_cast; ring

/-! weights -/

/-- number of ones -/
def ones {N : ℕ} (x : Qb N) : ℕ := (Finset.univ.filter (fun k => x k ≠ 0)).card

lemma mz_ones {N : ℕ} (x : Qb N) : mz x = (N : ℝ) / 2 - (ones x : ℝ) := by
  unfold mz ones
  have : ∀ k, (if x k = 0 then (1 / 2 : ℝ) else -1 / 2) = 1 / 2 - (if x k ≠ 0 then 1 else 0) := by
    intro k; by_cases h : x k = 0 <;> simp [h] <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_boole]
  simp [div_eq_mul_inv]

lemma totalJz_diag (N : ℕ) : totalJz N = Matrix.diagonal fun x => ((mz x : ℝ) : ℂ) := by
  ext x y
  unfold totalJz
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst h
    rw [Matrix.diagonal_apply_eq, mz, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [siteOp, Matrix.smul_apply, Matrix.of_apply]
    generalize x k = i
    fin_cases i <;> simp [BBPSSW.Distill.pauli]; norm_num
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [siteOp, Matrix.smul_apply, Matrix.of_apply]
    split_ifs with h1
    · have : x k ≠ y k := by
        intro h2; apply h; ext l; by_cases hl : l = k
        · subst hl; rw [h2]
        · rw [h1 l hl]
      generalize x k = i at *
      generalize y k = j at *
      fin_cases i <;> fin_cases j <;> simp_all [BBPSSW.Distill.pauli]
    · simp

lemma Jplus_supp {N : ℕ} (y x : Qb N) (h : totalJplus N y x ≠ 0) : ones x = ones y + 1 := by
  have h1 := congrFun (congrFun (comm_zp N) y) x
  rw [totalJz_diag, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  have h2 : ((mz y : ℝ) : ℂ) - ((mz x : ℝ) : ℂ) - 1 = 0 := by
    have : (((mz y : ℝ) : ℂ) - ((mz x : ℝ) : ℂ) - 1) * totalJplus N y x = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_right h
  have h3 : mz y - mz x - 1 = 0 := by exact_mod_cast h2
  rw [mz_ones, mz_ones] at h3
  have : (ones x : ℝ) = ones y + 1 := by linarith
  exact_mod_cast this

lemma card_ones (N k : ℕ) : Fintype.card {x : Qb N // ones x = k} = N.choose k := by
  have h := Fintype.card_finset_len (α := Fin N) k
  rw [Fintype.card_fin] at h
  rw [← h]
  refine Fintype.card_congr (Equiv.subtypeEquiv
    { toFun := fun x => Finset.univ.filter (fun k => x k ≠ 0)
      invFun := fun s j => if j ∈ s then 1 else 0
      left_inv := ?_
      right_inv := ?_ } ?_)
  · intro x; ext j
    by_cases h : x j = 0
    · simp [h]
    · have : x j = 1 := by generalize x j = i at *; fin_cases i <;> simp_all
      simp [this]
  · intro s; ext j; simp
  · intro x; rfl

lemma card_ones' (N k : ℕ) : N.choose k - Fintype.card {x : Qb N // ones x + 1 = k} = mult N k := by
  unfold mult
  split_ifs with h
  · subst h; simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have : Fintype.card {x : Qb N // ones x + 1 = m.succ} = Fintype.card {x : Qb N // ones x = m} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
    rw [this, card_ones]; rfl

lemma sum_supp {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (F : α → ℂ) (h : ∀ x, ¬ p x → F x = 0) :
    ∑ x, F x = ∑ x : {x // p x}, F x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) F, Finset.sum_filter_of_ne]
  intro x _ hx
  by_contra h'
  exact hx (h x h')

lemma exists_hw (N k : ℕ) : ∃ v : Fin (mult N k) → Qb N → ℂ,
    (∀ α β, star (v α) ⬝ᵥ v β = if α = β then 1 else 0) ∧ (∀ α, totalJplus N *ᵥ v α = 0) ∧
    ∀ α, totalJz N *ᵥ v α = (((N : ℝ) / 2 - k : ℝ) : ℂ) • v α := by
  classical
  let M : Matrix {x : Qb N // ones x + 1 = k} {x : Qb N // ones x = k} ℂ := fun y x => totalJplus N y x
  let L : EuclideanSpace ℂ {x : Qb N // ones x = k} →ₗ[ℂ] ({x : Qb N // ones x + 1 = k} → ℂ) :=
    M.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ ({x : Qb N // ones x = k} → ℂ)).toLinearMap
  have hd : mult N k ≤ Module.finrank ℂ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card {x : Qb N // ones x + 1 = k} := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card]
    rw [finrank_euclideanSpace, card_ones] at h1
    rw [← card_ones']; omega
  let B := stdOrthonormalBasis ℂ (LinearMap.ker L)
  let e : Fin (mult N k) → Fin (Module.finrank ℂ (LinearMap.ker L)) := Fin.castLE hd
  let v : Fin (mult N k) → Qb N → ℂ := fun α x =>
    if h : ones x = k then ((B (e α) : EuclideanSpace ℂ {x : Qb N // ones x = k})) ⟨x, h⟩ else 0
  have hv0 : ∀ α x, ones x ≠ k → v α x = 0 := fun α x h => dif_neg h
  have hv1 : ∀ α (x : {x : Qb N // ones x = k}), v α x = ((B (e α) : EuclideanSpace ℂ {x : Qb N // ones x = k})) x :=
    fun α x => dif_pos x.2
  refine ⟨v, ?_, ?_, ?_⟩
  · intro α β
    have h1 := orthonormal_iff_ite.mp B.orthonormal (e α) (e β)
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    have h2 : (e α = e β) ↔ α = β := (Fin.castLE_injective hd).eq_iff
    simp only [h2] at h1
    rw [← h1]
    unfold dotProduct
    rw [sum_supp (fun x => ones x = k) _ (fun x hx => by rw [hv0 β x hx, mul_zero])]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply, hv1, hv1]
    simp [mul_comm]
  · intro α
    ext y
    show ∑ x, totalJplus N y x * v α x = 0
    rw [sum_supp (fun x => ones x = k) _ (fun x hx => by rw [hv0 α x hx, mul_zero])]
    by_cases hy : ones y + 1 = k
    · have h1 : L (B (e α)) = 0 := (B (e α)).2
      have h2 := congrFun h1 ⟨y, hy⟩
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hv1]; rfl
    · refine Finset.sum_eq_zero fun x _ => ?_
      have : totalJplus N y x = 0 := by
        by_contra h
        exact hy ((Jplus_supp y x h).symm.trans x.2)
      rw [this, zero_mul]
  · intro α
    ext x
    rw [totalJz_diag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hx : ones x = k
    · rw [mz_ones, hx]
    · rw [hv0 α x hx]; simp

theorem exists_basis (N : ℕ) : ∃ b : SpinIdx N → Qb N → ℂ, IsStandardBasis b := by
  choose v h1 h2 h3 using exists_hw N
  have hk : ∀ k : Fin (N / 2 + 1), 2 * (k : ℕ) ≤ N := fun k => by have := k.2; omega
  have hz : ∀ (k : Fin (N / 2 + 1)) α, totalJz N *ᵥ v k α = ((((N - 2 * (k : ℕ) : ℕ) : ℝ) / 2 : ℝ) : ℂ) • v k α := by
    intro k α
    rw [h3, Nat.cast_sub (hk k)]; congr 2; push_cast; ring
  refine ⟨fun s => lad (N - 2 * (s.1 : ℕ)) (v s.1 s.2.2) s.2.1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, i, α⟩ ⟨k', i', α'⟩
    dsimp only
    by_cases hkk : k = k'
    · subst hkk
      by_cases hii : i = i'
      · subst hii
        rw [lad_ip _ _ _ (hz k α') (h2 k α') i (by omega), h1]
        by_cases hα : α = α' <;> simp [hα]
      · rw [if_neg (by intro h; simp at h; exact hii h.1)]
        refine ip_orth (totalJz N) (Jz_herm N) _ _ _ _ (lad_z _ _ (hz k α) i) (lad_z _ _ (hz k α') i') ?_
        unfold spinM
        intro h
        apply hii; ext
        have : (i : ℝ) = (i' : ℝ) := by linarith
        exact_mod_cast this
    · rw [if_neg (by intro h; exact hkk (congrArg Sigma.fst h))]
      refine ip_orth (Cas N) (Cas_herm N) _ _ _ _ (lad_cas _ _ (hz k α) (h2 k α) i (by omega))
        (lad_cas _ _ (hz k' α') (h2 k' α') i' (by omega)) ?_
      intro h
      have h4 : (((N - 2 * (k : ℕ) : ℕ) : ℝ) - ((N - 2 * (k' : ℕ) : ℕ) : ℝ)) *
        (((N - 2 * (k : ℕ) : ℕ) : ℝ) + ((N - 2 * (k' : ℕ) : ℕ) : ℝ) + 2) = 0 := by nlinarith
      have h5 : (((N - 2 * (k : ℕ) : ℕ) : ℝ) + ((N - 2 * (k' : ℕ) : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      have h6 := (mul_eq_zero.mp h4).resolve_right h5
      have h7 : N - 2 * (k : ℕ) = N - 2 * (k' : ℕ) := by exact_mod_cast sub_eq_zero.mp h6
      have := hk k; have := hk k'
      apply hkk; ext; omega
  · rintro ⟨k, i, α⟩
    exact lad_z _ _ (hz k α) i
  · intro k α i
    exact lad_p _ _ (hz k α) (h2 k α) i i.2
  · intro k α
    exact h2 k α

end QubitPhaseEst

namespace QubitPhaseEst

lemma mult_succ (N K : ℕ) (h : K + 1 ≤ N / 2) : mult N (K+1) + N.choose K = N.choose (K+1) := by
  have h1 : N.choose K ≤ N.choose (K+1) := Nat.choose_le_succ_of_lt_half_left (by omega)
  unfold mult
  rw [if_neg (Nat.succ_ne_zero K), Nat.add_sub_cancel]; omega

lemma abel_sum (N : ℕ) : ∀ K, K ≤ N / 2 →
    ∑ k ∈ Finset.range (K+1), (N - 2 * k + 1) * mult N k =
      (N - 2 * K + 1) * N.choose K + 2 * ∑ k ∈ Finset.range K, N.choose k := by
  intro K
  induction K with
  | zero => intro _; simp [mult]
  | succ K ih =>
    intro h
    rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ (fun k => N.choose k) K, ← mult_succ N K h]
    obtain ⟨d, hd⟩ : ∃ d, N = 2 * K + 2 + d := ⟨N - (2 * K + 2), by omega⟩
    have e1 : N - 2 * K + 1 = d + 3 := by omega
    have e2 : N - 2 * (K+1) + 1 = d + 1 := by omega
    rw [e1, e2]; ring

lemma sum_even (K : ℕ) : (2 * K).choose K + 2 * ∑ k ∈ Finset.range K, (2 * K).choose k = 4 ^ K := by
  rw [← Nat.sum_range_choose_halfway K, Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ]
  rw [Finset.sum_add_distrib]
  have h1 := Finset.sum_range_succ' (fun k => (2 * K).choose k) K
  have h2 := Finset.sum_range_succ (fun k => (2 * K).choose k) K
  simp only [Nat.choose_zero_right, Nat.succ_eq_add_one] at *
  omega

lemma card_SpinIdx (N : ℕ) : Fintype.card (SpinIdx N) = 2 ^ N := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => (N - 2 * k + 1) * mult N k) (N / 2 + 1), abel_sum N _ le_rfl]
  rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left K (by norm_num), Nat.sub_self, zero_add, one_mul, sum_even, pow_mul]; norm_num
  · have e : (2 * K + 1) / 2 = K := by omega
    have e2 : 2 * K + 1 - 2 * K + 1 = 2 := by omega
    have h := Nat.sum_range_choose_halfway K
    rw [Finset.sum_range_succ] at h
    rw [e, e2, pow_succ, pow_mul]
    norm_num
    omega

/-- block columns -/
def WW {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) :
    Matrix (Qb N) (Fin (N - 2 * (k : ℕ) + 1)) ℂ := fun x i => b ⟨k, (i, α)⟩ x

lemma braket_eq {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (A : Matrix (Qb N) (Qb N) ℂ) (k k' : Fin (N / 2 + 1))
    (α : Fin (mult N k)) (α' : Fin (mult N k')) (i : Fin (N - 2 * (k : ℕ) + 1)) (i' : Fin (N - 2 * (k' : ℕ) + 1)) :
    braket (b ⟨k', (i', α')⟩) A (b ⟨k, (i, α)⟩) = ((WW b k' α')ᴴ * (A * WW b k α)) i' i := rfl

lemma W_same {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (k : Fin (N / 2 + 1))
    (α : Fin (mult N k)) : (WW b k α)ᴴ * WW b k α = 1 := by
  ext i j
  refine (hb.orthonormal ⟨k, (i, α)⟩ ⟨k, (j, α)⟩).trans ?_
  rw [Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

lemma W_ne {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (k k' : Fin (N / 2 + 1))
    (α : Fin (mult N k)) (α' : Fin (mult N k')) (h : ¬ (k = k' ∧ (α : ℕ) = (α' : ℕ))) :
    (WW b k α)ᴴ * WW b k' α' = 0 := by
  ext i j
  refine (hb.orthonormal ⟨k, (i, α)⟩ ⟨k', (j, α')⟩).trans ?_
  rw [if_neg]; rfl
  intro h1
  apply h
  have h2 : k = k' := congrArg Sigma.fst h1
  subst h2
  simp at h1
  exact ⟨rfl, by rw [h1.2]⟩

lemma complete_entry {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (x y : Qb N) :
    ∑ s, b s x * star (b s y) = if x = y then 1 else 0 := by
  let B : Matrix (Qb N) (SpinIdx N) ℂ := fun x s => b s x
  have h1 : Bᴴ * B = 1 := by
    ext s t
    rw [Matrix.one_apply]
    exact hb.orthonormal s t
  have hc : Fintype.card (SpinIdx N) = Fintype.card (Qb N) := by
    rw [card_SpinIdx]; simp
  have h2 : B * Bᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc).mp h1
  have h3 := congrFun (congrFun h2 x) y
  rw [Matrix.one_apply] at h3
  exact h3

lemma W_complete {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) :
    ∑ k, ∑ α, WW b k α * (WW b k α)ᴴ = 1 := by
  ext x y
  rw [Matrix.one_apply, ← complete_entry hb x y, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- block operators -/
def IsBl {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (A : Matrix (Qb N) (Qb N) ℂ)
    (B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  ∀ k α, A * WW b k α = WW b k α * B (N - 2 * (k : ℕ))

lemma sum_W {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b)
    (F : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (F' : ∀ k : Fin (N / 2 + 1), Fin (mult N k) → Matrix (Fin (N - 2 * (k : ℕ) + 1)) (Fin (N - 2 * (k : ℕ) + 1)) ℂ) (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) :
    (∑ k', ∑ α', WW b k' α' * F' k' α' * (WW b k' α')ᴴ) * WW b k α = WW b k α * F' k α := by
  rw [Matrix.sum_mul, Finset.sum_eq_single k, Matrix.sum_mul, Finset.sum_eq_single α]
  · rw [Matrix.mul_assoc, W_same hb, Matrix.mul_one]
  · intro α' _ h
    rw [Matrix.mul_assoc, W_ne hb, Matrix.mul_zero]
    intro h1; exact h (Fin.ext h1.2)
  · simp
  · intro k' _ h
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun α' _ => ?_
    rw [Matrix.mul_assoc, W_ne hb, Matrix.mul_zero]
    intro h1; exact h h1.1
  · simp

lemma IsBl.ct {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) {A : Matrix (Qb N) (Qb N) ℂ}
    {B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) : IsBl b Aᴴ (fun n => (B n)ᴴ) := by
  intro k α
  have h1 : Aᴴ = ∑ k', ∑ α', WW b k' α' * (B (N - 2 * (k' : ℕ)))ᴴ * (WW b k' α')ᴴ := by
    calc Aᴴ = (∑ k', ∑ α', WW b k' α' * (WW b k' α')ᴴ) * Aᴴ := by rw [W_complete hb, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h k' α', Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1]
  exact sum_W hb B (fun k' _ => (B (N - 2 * (k' : ℕ)))ᴴ) k α

lemma IsBl.mul {N : ℕ} {b : SpinIdx N → Qb N → ℂ} {A A' : Matrix (Qb N) (Qb N) ℂ}
    {B B' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) (h' : IsBl b A' B') :
    IsBl b (A * A') (fun n => B n * B' n) := by
  intro k α
  rw [Matrix.mul_assoc, h' k α, ← Matrix.mul_assoc, h k α, Matrix.mul_assoc]

lemma IsBl.smul {N : ℕ} {b : SpinIdx N → Qb N → ℂ} {A : Matrix (Qb N) (Qb N) ℂ}
    {B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) (c : ℂ) :
    IsBl b (c • A) (fun n => c • B n) := by
  intro k α
  rw [Matrix.smul_mul, h k α, Matrix.mul_smul]

lemma IsBl.sub {N : ℕ} {b : SpinIdx N → Qb N → ℂ} {A A' : Matrix (Qb N) (Qb N) ℂ}
    {B B' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) (h' : IsBl b A' B') :
    IsBl b (A - A') (fun n => B n - B' n) := by
  intro k α
  rw [Matrix.sub_mul, h' k α, h k α, Matrix.mul_sub]

lemma IsBl.exp {N : ℕ} {b : SpinIdx N → Qb N → ℂ} {A : Matrix (Qb N) (Qb N) ℂ}
    {B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) :
    IsBl b (NormedSpace.exp A) (fun n => NormedSpace.exp (B n)) :=
  fun k α => exp_intertwine _ _ _ (h k α)

lemma bl_Jz {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) : IsBl b (totalJz N) spinJz := by
  intro k α
  ext x i
  unfold spinJz
  rw [Matrix.mul_diagonal]
  refine (congrFun (hb.eigen ⟨k, (i, α)⟩) x).trans ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma bl_Jp {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) : IsBl b (totalJplus N) spinJplus := by
  intro k α
  ext x i
  rw [Matrix.mul_apply (M := WW b k α)]
  induction i using Fin.cases with
  | zero =>
    refine (congrFun (hb.highest k α) x).trans ?_
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [spinJplus]
  | succ i =>
    refine (congrFun (hb.ladder k α i) x).trans ?_
    rw [Finset.sum_eq_single i.castSucc]
    · simp [spinJplus, WW, spinTop, mul_comm]
    · intro j _ hj
      have : ¬ ((j : ℕ) = (i : ℕ)) := fun h => hj (Fin.ext h)
      simp [spinJplus, this]
    · simp

lemma supp_b {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (s : SpinIdx N) (x : Qb N)
    (h : b s x ≠ 0) : mz x = SpinIdx.weight s := by
  have h1 := congrFun (hb.eigen s) x
  rw [totalJz_diag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
  exact_mod_cast mul_right_cancel₀ h h1

lemma bl_qD {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (q : ℝ) :
    IsBl b (qD N q) (fun n => Matrix.diagonal fun l : Fin (n+1) => ((q ^ spinM n l : ℝ) : ℂ)) := by
  intro k α
  ext x i
  unfold qD
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : b ⟨k, (i, α)⟩ x = 0
  · have : WW b k α x i = 0 := h
    rw [this]; simp
  · rw [supp_b hb _ x h, mul_comm]; rfl

noncomputable def RT (θ ψ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := spinRotZ n ψ * spinRotY n (-θ)

noncomputable def RB (N : ℕ) (r θ ψ : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (((rPlus r * rMinus r) ^ ((N : ℝ) / 2) : ℝ) : ℂ) • (RT θ ψ n *
    Matrix.diagonal (fun l : Fin (n + 1) => (((rPlus r / rMinus r) ^ spinM n l : ℝ) : ℂ)) * (RT θ ψ n)ᴴ)

lemma bl_UU {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (θ ψ : ℝ) : IsBl b (UU N θ ψ) (RT θ ψ) :=
  (((bl_Jz hb).smul _).exp).mul ((((bl_Jp hb).sub (IsBl.ct hb (bl_Jp hb))).smul _).smul _).exp

lemma bl_R {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ ψ : ℝ) :
    IsBl b (ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N) (RB N r θ ψ) := by
  rw [R_decomp N r θ ψ h0 h1]
  exact (((bl_UU hb θ ψ).mul (bl_qD hb _)).mul (IsBl.ct hb (bl_UU hb θ ψ))).smul _

lemma bl_el {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) {A : Matrix (Qb N) (Qb N) ℂ}
    {B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) (k : Fin (N / 2 + 1)) (α : Fin (mult N k))
    (i' i : Fin (N - 2 * (k : ℕ) + 1)) :
    braket (b ⟨k, (i', α)⟩) A (b ⟨k, (i, α)⟩) = B (N - 2 * (k : ℕ)) i' i := by
  rw [braket_eq, h k α, ← Matrix.mul_assoc, W_same hb, Matrix.one_mul]

lemma bl_off {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) {A : Matrix (Qb N) (Qb N) ℂ}
    {B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : IsBl b A B) (s' s : SpinIdx N)
    (hs : ¬ (s'.1 = s.1 ∧ (s'.2.2 : ℕ) = (s.2.2 : ℕ))) : braket (b s') A (b s) = 0 := by
  obtain ⟨k', i', α'⟩ := s'
  obtain ⟨k, i, α⟩ := s
  rw [braket_eq, h k α, ← Matrix.mul_assoc, W_ne hb _ _ _ _ hs, Matrix.zero_mul]; rfl

theorem eq_11_14' (N : ℕ) :
    (∃ b : SpinIdx N → Qb N → ℂ, IsStandardBasis b) ∧
    ∀ r θ ψ : ℝ, 0 ≤ r → r < 1 → ∀ b : SpinIdx N → Qb N → ℂ, IsStandardBasis b →
      let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
      (∀ (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) (i' i : Fin (N - 2 * (k : ℕ) + 1)),
        let T := spinRotZ (N - 2 * (k : ℕ)) ψ * spinRotY (N - 2 * (k : ℕ)) (-θ)
        braket (b ⟨k, (i', α)⟩) R (b ⟨k, (i, α)⟩) =
          (((rPlus r * rMinus r) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
            (T * Matrix.diagonal (fun l : Fin (N - 2 * (k : ℕ) + 1) =>
              (((rPlus r / rMinus r) ^ spinM (N - 2 * (k : ℕ)) l : ℝ) : ℂ)) * Tᴴ) i' i) ∧
      (∀ s' s : SpinIdx N, ¬ (s'.1 = s.1 ∧ (s'.2.2 : ℕ) = (s.2.2 : ℕ)) →
        braket (b s') R (b s) = 0) := by
  refine ⟨exists_basis N, ?_⟩
  intro r θ ψ h0 h1 b hb
  exact ⟨fun k α i' i => bl_el hb (bl_R hb h0 h1 θ ψ) k α i' i, fun s' s hs => bl_off hb (bl_R hb h0 h1 θ ψ) s' s hs⟩

end QubitPhaseEst

namespace QubitPhaseEst

lemma mz_eq {N : ℕ} (x : Qb N) :
    mz x = (N : ℝ) / 2 - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℝ) := by
  unfold mz
  have : ∀ k, (if x k = 0 then (1 / 2 : ℝ) else -1 / 2) = 1 / 2 - (if x k ≠ 0 then 1 else 0) := by
    intro k; by_cases h : x k = 0 <;> simp [h] <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_boole]
  simp [div_eq_mul_inv]

lemma mz_sub_int {N : ℕ} (x y : Qb N) : ∃ n : ℤ, mz x - mz y = n := by
  refine ⟨((Finset.univ.filter (fun k => y k ≠ 0)).card : ℤ) - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℤ), ?_⟩
  rw [mz_eq x, mz_eq y]; push_cast; ring

/-- G -/
noncomputable def G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (s : ℝ) : ℂ :=
  ∑ x, ∑ y, R x y * ξ y x * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)

lemma phase_conj_entry {N : ℕ} (φ : ℝ) (M : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    (phaseShift N φ * M * (phaseShift N φ)ᴴ) x y =
      Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) * M x y *
        Complex.exp ((φ : ℂ) * (mz y : ℂ) * Complex.I) := by
  have h : phaseShift N φ = Matrix.diagonal fun x => Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) := rfl
  rw [h, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  congr 1
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma trace_phase {N : ℕ} (a b : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (phaseShift N a * R * (phaseShift N a)ᴴ * (phaseShift N b * ξ * (phaseShift N b)ᴴ))
      = G R ξ (b - a) := by
  unfold G
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [phase_conj_entry, phase_conj_entry]
  have : Complex.exp (((((b - a) * (mz x - mz y) : ℝ)) : ℂ) * Complex.I) =
    Complex.exp (-((a : ℂ) * (mz x : ℂ)) * Complex.I) * Complex.exp ((a : ℂ) * (mz y : ℂ) * Complex.I) *
      Complex.exp (-((b : ℂ) * (mz y : ℂ)) * Complex.I) * Complex.exp ((b : ℂ) * (mz x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [this]; ring


lemma phaseShift_zero (N : ℕ) : phaseShift N 0 = 1 := by
  unfold phaseShift; simp [Matrix.diagonal_one]

lemma trace_RUξU {N : ℕ} (s : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ) = G R ξ s := by
  have := trace_phase 0 s R ξ
  rw [phaseShift_zero] at this
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_zero] at this
  rw [← this]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma G_periodic {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Function.Periodic (G R ξ) (2 * Real.pi) := by
  intro s
  unfold G
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨n, hn⟩ := mz_sub_int x y
  congr 1
  have : (((s + 2 * Real.pi) * (mz x - mz y) : ℝ) : ℂ) * Complex.I =
      (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) + (n * (2 * Real.pi * Complex.I)) := by
    have hnC : (mz x : ℂ) - (mz y : ℂ) = n := by exact_mod_cast hn
    push_cast
    linear_combination (2 * (Real.pi:ℂ) * Complex.I) * hnC
  rw [this, Complex.exp_add]
  have h2 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I n
    rw [← this]
  rw [h2, mul_one]

theorem eq_5 {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re := by
  set F : ℝ → ℝ := fun s => C (-s) * (G R ξ s).re with hF
  have hFper : Function.Periodic F (2 * Real.pi) := by
    intro s
    simp only [hF]
    rw [G_periodic R ξ s]
    congr 1
    have := hper (-(s + 2 * Real.pi))
    rw [← this]; congr 1; ring
  have h1 : ∀ φ : ℝ, (∫ φ' in (0 : ℝ)..(2 * Real.pi),
      C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re) = ∫ s in (0 : ℝ)..(2 * Real.pi), F s := by
    intro φ
    have : ∀ φ' : ℝ, C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re = F (φ' - φ) := by
      intro φ'
      rw [trace_phase]; simp only [hF]; congr 2; ring
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_right F φ]
    have := hFper.intervalIntegral_add_eq (-φ) 0
    simp only [zero_add] at this
    rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, zero_sub, this]
  unfold avgCost
  simp_rw [h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : ∀ s, C (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re = F s := by
    intro s; rw [trace_RUξU]
  simp_rw [this]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


lemma intExp (t : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (((t : ℂ) * Complex.I) * (s : ℂ)) =
      if t = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hc : ((t : ℂ) * Complex.I) ≠ 0 := by
      simp [ht]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (((t : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I t]; congr 1; push_cast; ring
    rw [this]; simp [ht]

lemma cosExp (n : ℤ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (Real.cos s : ℂ) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) =
      if n = 1 ∨ n = -1 then (Real.pi : ℂ) else 0 := by
  have h : ∀ s : ℝ, (Real.cos s : ℂ) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) =
      (1/2 : ℂ) * (Complex.exp ((((n + 1 : ℤ) : ℂ) * Complex.I) * (s : ℂ)) +
        Complex.exp ((((n - 1 : ℤ) : ℂ) * Complex.I) * (s : ℂ))) := by
    intro s
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 : Complex.exp (((n + 1 : ℤ) : ℂ) * Complex.I * (s : ℂ)) =
        Complex.exp (↑s * Complex.I) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((n - 1 : ℤ) : ℂ) * Complex.I * (s : ℂ)) =
        Complex.exp (-(↑s) * Complex.I) * Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add, intExp, intExp]
  · by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h2 : n = -1
      · subst h2; simp
      · have a1 : n + 1 ≠ 0 := by omega
        have a2 : n - 1 ≠ 0 := by omega
        simp [h1, h2, a1, a2]
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma cosK {N : ℕ} (x y : Qb N) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), (Real.cos s : ℂ) * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)
      = if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0 := by
  obtain ⟨n, hn⟩ := mz_sub_int x y
  have : ∀ s : ℝ, (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) = ((n : ℂ) * Complex.I) * (s : ℂ) := by
    intro s; rw [hn]; push_cast; ring
  simp_rw [this]
  rw [cosExp, hn]
  have e1 : ((n : ℝ) = 1) ↔ n = 1 := by norm_cast
  have e2 : ((n : ℝ) = -1) ↔ n = -1 := by
    constructor
    · intro h; exact_mod_cast h
    · intro h; subst h; simp
  simp only [e1, e2]

lemma alg10 {N : ℕ} (T : Qb N → Qb N → ℂ) (hT : ∀ x y, T y x = (starRingEnd ℂ) (T x y)) :
    1 / (2 * Real.pi) * (∑ x, ∑ y, T x y * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0)).re
      = (∑ x, ∑ y, if mz y = mz x + 1 then T y x else 0).re := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsplit : (∑ x, ∑ y, T x y * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0))
      = (Real.pi : ℂ) * ((∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) +
          (∑ x, ∑ y, if mz x - mz y = -1 then T x y else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a : mz x - mz y = 1
    · have : ¬ (mz x - mz y = -1) := by intro h; linarith
      rw [if_pos (Or.inl a), if_pos a, if_neg this]; ring
    · by_cases b : mz x - mz y = -1
      · rw [if_pos (Or.inr b), if_neg a, if_pos b]; ring
      · rw [if_neg (by tauto), if_neg a, if_neg b]; ring
  have hS : (∑ x, ∑ y, if mz y = mz x + 1 then T y x else 0) = (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : mz y = mz x + 1
    · rw [if_pos h, if_pos (by linarith)]
    · rw [if_neg h, if_neg (by intro h'; apply h; linarith)]
  have hA2 : (∑ x, ∑ y, if mz x - mz y = -1 then T x y else 0) =
      (starRingEnd ℂ) (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) := by
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : mz x - mz y = -1
    · rw [if_pos h, if_pos (by linarith), hT]
    · rw [if_neg h, if_neg (by intro h'; apply h; linarith)]; simp
  rw [hsplit, hS, hA2]
  set A := (∑ x, ∑ y, if mz x - mz y = 1 then T x y else 0) with hA
  have : ((Real.pi : ℂ) * (A + (starRingEnd ℂ) A)).re = 2 * Real.pi * A.re := by
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]; ring
  rw [this]; field_simp


theorem eq_10 {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hR : R.IsHermitian) (hξ : ξ.IsHermitian) :
    avgCost Real.cos R ξ = (∑ x, ∑ y, if mz y = mz x + 1 then ξ x y * R y x else 0).re := by
  rw [eq_5 Real.cos Real.continuous_cos (fun φ => Real.cos_add_two_pi φ) R ξ]
  let f : Qb N → Qb N → ℝ → ℂ := fun x y s =>
    (R x y * ξ y x) * ((Real.cos s : ℂ) * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I))
  have hfc : ∀ x y, Continuous (f x y) := by intro x y; simp only [f]; fun_prop
  have hint : ∀ x y, IntervalIntegrable (f x y) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun x y => (hfc x y).intervalIntegrable _ _
  have h1 : ∀ s : ℝ, Real.cos (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re
      = (∑ x, ∑ y, f x y s).re := by
    intro s
    rw [trace_RUξU, Real.cos_neg]
    unfold G
    rw [← Complex.re_ofReal_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [f]; ring
  simp_rw [h1]
  have hI1 : ∀ x, IntervalIntegrable (fun s => ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) := by
    intro x
    exact (continuous_finset_sum _ (fun y _ => hfc x y)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s => ∑ x, ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_finset_sum _ (fun x _ => continuous_finset_sum _ (fun y _ => hfc x y))).intervalIntegrable _ _
  have h2 : (∫ s in (0 : ℝ)..(2 * Real.pi), (∑ x, ∑ y, f x y s).re)
      = (∑ x, ∑ y, (R x y * ξ y x) * (if (mz x - mz y = 1 ∨ mz x - mz y = -1) then (Real.pi : ℂ) else 0)).re := by
    have := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (f := fun s : ℝ => ∑ x, ∑ y, f x y s) hI2
    simp only [RCLike.re_to_complex] at this
    rw [this]
    congr 1
    rw [intervalIntegral.integral_finsetSum (fun x _ => hI1 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun y _ => hint x y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [f]
    rw [intervalIntegral.integral_const_mul, cosK]
  rw [h2]
  have hT : ∀ x y : Qb N, (fun x y => R x y * ξ y x) y x = (starRingEnd ℂ) ((fun x y => R x y * ξ y x) x y) := by
    intro x y
    simp only [map_mul]
    have e1 : (starRingEnd ℂ) (R x y) = R y x := by
      have := hR.apply y x
      simpa using this
    have e2 : (starRingEnd ℂ) (ξ y x) = ξ x y := by
      have := hξ.apply x y
      simpa using this
    rw [e1, e2]
  have := alg10 (fun x y => R x y * ξ y x) hT
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_comm]

end QubitPhaseEst

namespace QubitPhaseEst

lemma bloch_herm (n : Fin 3 → ℝ) : (blochState n)ᴴ = blochState n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochState, BBPSSW.Distill.pauli, Matrix.conjTranspose_apply, Complex.ext_iff] <;> ring

lemma R_herm (N : ℕ) (n : Fin 3 → ℝ) : (ShadowTomography.UpperBound.tensorPow (blochState n) N).IsHermitian := by
  rw [Matrix.IsHermitian, ← tensorPow_ct, bloch_herm]

lemma trace_basis {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (A M : Matrix (Qb N) (Qb N) ℂ) :
    (A * M).trace = ∑ s, ∑ t, braket (b s) A (b t) * braket (b t) M (b s) := by
  let B : Matrix (Qb N) (SpinIdx N) ℂ := fun x s => b s x
  have h2 : B * Bᴴ = 1 := by
    ext x y; rw [Matrix.one_apply, ← complete_entry hb x y]; rfl
  have h3 : ((Bᴴ * (A * B)) * (Bᴴ * (M * B))).trace = (A * M).trace := by
    calc ((Bᴴ * (A * B)) * (Bᴴ * (M * B))).trace = (Bᴴ * (A * (B * Bᴴ) * M * B)).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * M * (B * Bᴴ)).trace := by
          rw [h2, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, h2]
      _ = _ := by rw [h2, Matrix.mul_one]
  rw [← h3]; rfl

/-- raising part -/
noncomputable def upM {N : ℕ} (R : Matrix (Qb N) (Qb N) ℂ) : Matrix (Qb N) (Qb N) ℂ :=
  fun y x => if mz y = mz x + 1 then R y x else 0

lemma braket_sum {N : ℕ} (u v : Qb N → ℂ) (A : Matrix (Qb N) (Qb N) ℂ) :
    braket u A v = ∑ y, ∑ x, star (u y) * (A y x * v x) := by
  unfold braket dotProduct Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]; rfl

lemma up_el {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (R : Matrix (Qb N) (Qb N) ℂ) (t s : SpinIdx N) :
    braket (b t) (upM R) (b s) = if SpinIdx.weight t = SpinIdx.weight s + 1 then braket (b t) R (b s) else 0 := by
  rw [braket_sum, braket_sum]
  have h : ∀ y x, star (b t y) * (upM R y x * b s x) =
      if SpinIdx.weight t = SpinIdx.weight s + 1 then star (b t y) * (R y x * b s x) else 0 := by
    intro y x
    by_cases h1 : b t y = 0
    · rw [h1]; simp
    by_cases h2 : b s x = 0
    · rw [h2]; simp
    rw [← supp_b hb t y h1, ← supp_b hb s x h2]
    unfold upM
    split_ifs <;> simp
  simp_rw [h]
  split_ifs <;> simp

lemma eq15_core {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (R ξ : Matrix (Qb N) (Qb N) ℂ)
    (hR : R.IsHermitian) (hξ : ξ.IsHermitian) (B : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hB : IsBl b R B) :
    avgCost Real.cos R ξ =
      (∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
        braket (b (spinTop k α i)) R (b (spinBot k α i))).re := by
  rw [eq_10 R ξ hR hξ]
  congr 1
  have h1 : (∑ x, ∑ y, if mz y = mz x + 1 then ξ x y * R y x else 0) = (ξ * upM R).trace := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold upM
    split_ifs <;> simp
  rw [h1, trace_basis hb, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have key : ∀ (i : Fin (N - 2 * (k : ℕ) + 1)) (t : SpinIdx N),
      braket (b t) (upM R) (b ⟨k, (i, α)⟩) ≠ 0 → ∃ j : Fin (N - 2 * (k : ℕ) + 1), (j : ℕ) + 1 = i ∧ t = ⟨k, (j, α)⟩ := by
    intro i t ht
    rw [up_el hb] at ht
    split_ifs at ht with hw
    · by_contra hc
      apply ht
      apply bl_off hb hB
      rintro ⟨e1, e2⟩
      obtain ⟨k', j, α'⟩ := t
      obtain rfl : k' = k := e1
      obtain rfl : α' = α := Fin.ext e2
      apply hc
      refine ⟨j, ?_, rfl⟩
      simp only [SpinIdx.weight, spinM] at hw
      have : (j : ℝ) + 1 = i := by linarith
      exact_mod_cast this
    · exact absurd rfl ht
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (spinTop k α i)]
    · show braket (b (spinBot k α i)) ξ _ * braket _ (upM R) (b (spinBot k α i)) = _
      rw [up_el hb, if_pos]
      simp only [SpinIdx.weight, spinM, spinTop, spinBot, Fin.val_castSucc, Fin.val_succ]
      push_cast; ring
    · intro t _ ht
      by_contra hc
      obtain ⟨j, hj, rfl⟩ := key _ t (right_ne_zero_of_mul hc)
      apply ht
      have : j = i.castSucc := by ext; simpa using hj
      rw [this]; rfl
    · simp
  · intro t _
    by_contra hc
    obtain ⟨j, hj, rfl⟩ := key _ t (right_ne_zero_of_mul hc)
    simp at hj

theorem eq_15' {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : ξ.IsHermitian) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    avgCost Real.cos R ξ =
      (∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
        braket (b (spinTop k α i)) R (b (spinBot k α i))).re :=
  eq15_core hb _ ξ (R_herm N _) hξ _ (bl_R hb hr0 hr1 θ ψ)

end QubitPhaseEst

namespace QubitPhaseEst

lemma seed_int {N : ℕ} (ξ : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (phaseShift N φ * ξ * (phaseShift N φ)ᴴ) x y =
      if mz x = mz y then ξ x y else 0 := by
  obtain ⟨n, hn⟩ := mz_sub_int y x
  have hnC : (mz y : ℂ) - (mz x : ℂ) = n := by exact_mod_cast hn
  have h : ∀ φ : ℝ, (phaseShift N φ * ξ * (phaseShift N φ)ᴴ) x y =
      ξ x y * Complex.exp (((n : ℂ) * Complex.I) * (φ : ℂ)) := by
    intro φ
    rw [phase_conj_entry, ← hnC, mul_right_comm, ← Complex.exp_add, mul_comm]
    congr 2; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intExp]
  have e : n = 0 ↔ mz x = mz y := by
    constructor
    · intro h0; rw [h0] at hn; push_cast at hn; linarith
    · intro h0; rw [h0, sub_self] at hn; exact_mod_cast hn.symm
  by_cases h0 : mz x = mz y
  · rw [if_pos h0, if_pos (e.mpr h0)]; push_cast; field_simp
  · rw [if_neg h0, if_neg (fun h1 => h0 (e.mp h1))]; simp

theorem isSeed_iff' {N : ℕ} (ξ : Matrix (Qb N) (Qb N) ℂ) :
    IsSeed ξ ↔ ξ.PosSemidef ∧ ∀ x y : Qb N, mz x = mz y → ξ x y = if x = y then 1 else 0 := by
  unfold IsSeed
  refine and_congr_right fun _ => ?_
  simp_rw [seed_int, Matrix.one_apply]
  constructor
  · intro h x y hxy
    have := h x y
    rwa [if_pos hxy] at this
  · intro h x y
    by_cases hxy : mz x = mz y
    · rw [if_pos hxy]; exact h x y hxy
    · rw [if_neg hxy, if_neg (fun h1 => hxy (by rw [h1]))]

end QubitPhaseEst

namespace QubitPhaseEst

lemma seed_diag {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) {ξ : Matrix (Qb N) (Qb N) ℂ}
    (hξ : IsSeed ξ) (s : SpinIdx N) : braket (b s) ξ (b s) = 1 := by
  have h := ((isSeed_iff' ξ).mp hξ).2
  have h0 := hb.orthonormal s s
  rw [if_pos rfl] at h0
  rw [braket_sum, ← h0]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [h y y rfl, if_pos rfl, one_mul]; rfl
  · intro x _ hx
    by_cases h1 : b s y = 0
    · rw [h1]; simp
    by_cases h2 : b s x = 0
    · rw [h2]; simp
    rw [h y x (by rw [supp_b hb s y h1, supp_b hb s x h2]), if_neg (Ne.symm hx)]; simp
  · simp

lemma psd_le_one {n : Type*} [Fintype n] {ξ : Matrix n n ℂ} (hξ : ξ.PosSemidef) (u v : n → ℂ)
    (hu : braket u ξ u = 1) (hv : braket v ξ v = 1) : ‖braket u ξ v‖ ≤ 1 := by
  set z := braket u ξ v with hz
  have hvu : braket v ξ u = star z := by
    rw [hz]
    unfold braket
    rw [Matrix.star_dotProduct, Matrix.star_mulVec, hξ.isHermitian.eq, Matrix.dotProduct_mulVec]
  by_contra hc
  push Not at hc
  have hz0 : (‖z‖ : ℂ) ≠ 0 := by
    have : ‖z‖ ≠ 0 := by linarith
    exact_mod_cast this
  let c : ℂ := z / ‖z‖
  have h := hξ.dotProduct_mulVec_nonneg (c • u - v)
  have e : star (c • u - v) ⬝ᵥ (ξ *ᵥ (c • u - v)) =
      star c * c * braket u ξ u - star c * braket u ξ v - c * braket v ξ u + braket v ξ v := by
    unfold braket
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  have hcc : star c * z = ‖z‖ := by
    have h1 : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    show (starRingEnd ℂ) (z / ‖z‖) * z = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, h1]; field_simp
  have hcc' : c * star z = ‖z‖ := by
    have := congrArg star hcc
    rw [star_mul', star_star] at this
    rw [this]; exact Complex.conj_ofReal _
  have hc1 : star c * c = 1 := by
    show star c * (z / ‖z‖) = 1
    rw [mul_div_assoc', hcc, div_self hz0]
  rw [e, hu, hv, hvu, ← hz, hcc, hcc', hc1, Complex.nonneg_iff] at h
  have h1 := h.1
  simp at h1
  linarith

theorem eq_16' {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    avgCost Real.cos R ξ ≤
        ‖∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ∧
      ‖∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ≤
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ∧
      ∑ k, ∑ α, ∑ i, ‖braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ≤
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_15' hr0 hr1 b hb ξ hξ.1.isHermitian]
    exact Complex.re_le_norm _
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    exact norm_sum_le _ _
  · refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (psd_le_one hξ.1 _ _ (seed_diag hb hξ _) (seed_diag hb hξ _))

end QubitPhaseEst

namespace QubitPhaseEst

lemma exists_comp {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (R : Matrix (Qb N) (Qb N) ℂ) : ∃ γ, IsCompensating b R γ := by
  classical
  let a : ∀ k : Fin (N / 2 + 1), Fin (mult N k) → ℕ → ℂ := fun k α j =>
    if h : j < N - 2 * (k : ℕ) then braket (b (spinTop k α ⟨j, h⟩)) R (b (spinBot k α ⟨j, h⟩)) else 0
  refine ⟨fun s => -∑ j ∈ Finset.range (s.2.1 : ℕ), Complex.arg (a s.1 s.2.2 j), ?_⟩
  intro k α i
  have ha : a k α i = braket (b (spinTop k α i)) R (b (spinBot k α i)) := dif_pos i.2
  rw [← ha]
  have h1 : ((-∑ j ∈ Finset.range ((spinBot k α i).2.1 : ℕ), Complex.arg (a (spinBot k α i).1 (spinBot k α i).2.2 j) : ℝ) : ℂ) -
      ((-∑ j ∈ Finset.range ((spinTop k α i).2.1 : ℕ), Complex.arg (a (spinTop k α i).1 (spinTop k α i).2.2 j) : ℝ) : ℂ)
      = -(Complex.arg (a k α i) : ℂ) := by
    show ((-∑ j ∈ Finset.range ((i : ℕ) + 1), Complex.arg (a k α j) : ℝ) : ℂ) -
      ((-∑ j ∈ Finset.range (i : ℕ), Complex.arg (a k α j) : ℝ) : ℂ) = _
    rw [Finset.sum_range_succ]; push_cast; ring
  rw [h1]
  have h2 := Complex.norm_mul_exp_arg_mul_I (a k α i)
  calc Complex.exp (-(Complex.arg (a k α i) : ℂ) * Complex.I) * a k α i
      = Complex.exp (-(Complex.arg (a k α i) : ℂ) * Complex.I) * (‖a k α i‖ * Complex.exp (Complex.arg (a k α i) * Complex.I)) := by rw [h2]
    _ = ‖a k α i‖ * (Complex.exp (-(Complex.arg (a k α i) : ℂ) * Complex.I) * Complex.exp (Complex.arg (a k α i) * Complex.I)) := by ring
    _ = _ := by rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

noncomputable def ph {N : ℕ} (γ : SpinIdx N → ℝ) (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) :
    Fin (N - 2 * (k : ℕ) + 1) → ℂ := fun i => Complex.exp ((γ ⟨k, (i, α)⟩ : ℂ) * Complex.I)

lemma sgV {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ) (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) :
    sgVector b γ k α = WW b k α *ᵥ ph γ k α := by
  ext x
  unfold sgVector Matrix.mulVec dotProduct
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma sgS {N : ℕ} (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ) :
    sgSeed b γ = ∑ k, ∑ α, WW b k α * Matrix.vecMulVec (ph γ k α) (star (ph γ k α)) * (WW b k α)ᴴ := by
  unfold sgSeed
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
  rw [sgV, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma sg_el {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (γ : SpinIdx N → ℝ) (k : Fin (N / 2 + 1))
    (α : Fin (mult N k)) (i' i : Fin (N - 2 * (k : ℕ) + 1)) :
    braket (b ⟨k, (i', α)⟩) (sgSeed b γ) (b ⟨k, (i, α)⟩) = ph γ k α i' * star (ph γ k α i) := by
  rw [braket_eq, sgS, sum_W hb (fun _ => 0) (fun k α => Matrix.vecMulVec (ph γ k α) (star (ph γ k α))),
    ← Matrix.mul_assoc, W_same hb, Matrix.one_mul]
  rfl

lemma ph_star {N : ℕ} (γ : SpinIdx N → ℝ) (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) (i' i : Fin (N - 2 * (k : ℕ) + 1)) :
    ph γ k α i' * star (ph γ k α i) = Complex.exp (((γ ⟨k, (i', α)⟩ : ℂ) - (γ ⟨k, (i, α)⟩ : ℂ)) * Complex.I) := by
  unfold ph
  have : star (Complex.exp ((γ ⟨k, (i, α)⟩ : ℂ) * Complex.I)) = Complex.exp (-(γ ⟨k, (i, α)⟩ : ℂ) * Complex.I) := by
    show (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]; congr 1; simp
  rw [this, ← Complex.exp_add]; congr 1; ring

lemma sg_seed {N : ℕ} {b : SpinIdx N → Qb N → ℂ} (hb : IsStandardBasis b) (γ : SpinIdx N → ℝ) : IsSeed (sgSeed b γ) := by
  rw [isSeed_iff']
  constructor
  · unfold sgSeed
    exact Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_sum _ fun α _ => Matrix.posSemidef_vecMulVec_self_star _
  · intro x y hxy
    rw [← complete_entry hb x y, Fintype.sum_sigma]
    unfold sgSeed
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.vecMulVec_apply, Pi.star_apply, sgV]
    unfold Matrix.mulVec dotProduct
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h1 : ph γ k α i * star (ph γ k α i) = 1 := by rw [ph_star, sub_self, zero_mul, Complex.exp_zero]
      show b ⟨k, (i, α)⟩ x * ph γ k α i * star (b ⟨k, (i, α)⟩ y * ph γ k α i) = _
      rw [star_mul']
      linear_combination (b ⟨k, (i, α)⟩ x * star (b ⟨k, (i, α)⟩ y)) * h1
    · intro j _ hj
      show b ⟨k, (i, α)⟩ x * ph γ k α i * star (b ⟨k, (j, α)⟩ y * ph γ k α j) = _
      by_cases h1 : b ⟨k, (i, α)⟩ x = 0
      · rw [h1]; simp
      by_cases h2 : b ⟨k, (j, α)⟩ y = 0
      · rw [h2]; simp
      exfalso
      have h3 := supp_b hb _ x h1
      have h4 := supp_b hb _ y h2
      rw [h3, h4] at hxy
      simp only [SpinIdx.weight, spinM] at hxy
      have : (j : ℝ) = i := by linarith
      exact hj (Fin.ext (by exact_mod_cast this))
    · simp

theorem eq_17_20' {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    (∃ γ, IsCompensating b R γ) ∧
    ∀ γ, IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧
      avgCost Real.cos R (sgSeed b γ) =
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ := by
  intro R
  refine ⟨exists_comp b R, fun γ hγ => ⟨sg_seed hb γ, ?_⟩⟩
  rw [eq_15' hr0 hr1 b hb _ (sg_seed hb γ).1.isHermitian]
  rw [← Complex.ofReal_re (∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖)]
  congr 1
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← hγ k α i]
  congr 1
  exact (sg_el hb γ k α i.succ i.castSucc).trans (ph_star γ k α i.succ i.castSucc)

end QubitPhaseEst

namespace QubitPhaseEst

def sgn (n : ℕ) : Fin (n + 1) → ℂ := fun i => (-1) ^ (i : ℕ)

lemma sgn_sq (n : ℕ) (i : Fin (n + 1)) : sgn n i * sgn n i = 1 := by
  unfold sgn; rw [← mul_pow]; simp

lemma sgn_star (n : ℕ) (i : Fin (n + 1)) : star (sgn n i) = sgn n i := by
  unfold sgn; simp

lemma sgn_norm (n : ℕ) (i : Fin (n + 1)) : ‖sgn n i‖ = 1 := by
  unfold sgn; simp

lemma sgn_Jp (n : ℕ) (p q : Fin (n + 1)) : sgn n p * spinJplus n p q = - (spinJplus n p q * sgn n q) := by
  unfold sgn spinJplus
  rw [Matrix.of_apply]
  split_ifs with h
  · rw [← h, pow_succ]; ring
  · simp

lemma rotY_neg (n : ℕ) (θ : ℝ) (p q : Fin (n + 1)) :
    spinRotY n (-θ) p q = sgn n p * sgn n q * spinRotY n θ p q := by
  have h := exp_intertwine ((((-θ : ℝ) : ℂ) * Complex.I) • spinJy n) (((θ : ℂ) * Complex.I) • spinJy n)
    (Matrix.diagonal (sgn n)) (by
      ext p q
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have h1 := sgn_Jp n p q
      have h2 := congrArg star (sgn_Jp n q p)
      rw [star_neg, star_mul', star_mul', sgn_star, sgn_star] at h2
      simp only [spinJy, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      push_cast
      linear_combination (-(θ : ℂ) * Complex.I * (1 / (2 * Complex.I))) * h1 - (-(θ : ℂ) * Complex.I * (1 / (2 * Complex.I))) * h2)
  have h1 := congrFun (congrFun h p) q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have h2 := sgn_sq n q
  unfold spinRotY
  linear_combination sgn n q * h1 - (NormedSpace.exp ((((-θ : ℝ) : ℂ) * Complex.I) • spinJy n) p q) * h2

lemma rotZ_diag (n : ℕ) (ψ : ℝ) : ∃ z : Fin (n + 1) → ℂ, (∀ i, ‖z i‖ = 1) ∧ spinRotZ n ψ = Matrix.diagonal z := by
  refine ⟨fun i => Complex.exp (((-(ψ * spinM n i) : ℝ) : ℂ) * Complex.I), fun i => Complex.norm_exp_ofReal_mul_I _, ?_⟩
  unfold spinRotZ spinJz
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  congr 1; push_cast; ring

lemma RB_norm (N : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ ψ : ℝ) (n : ℕ) (p q : Fin (n + 1)) :
    ‖RB N r θ ψ n p q‖ = (rPlus r * rMinus r) ^ ((N : ℝ) / 2) *
      ‖∑ l : Fin (n + 1), (((rPlus r / rMinus r) ^ spinM n l : ℝ) : ℂ) * spinRotY n θ p l * star (spinRotY n θ q l)‖ := by
  obtain ⟨z, hz, hZ⟩ := rotZ_diag n ψ
  have hc : 0 ≤ (rPlus r * rMinus r) ^ ((N : ℝ) / 2) :=
    Real.rpow_nonneg (mul_nonneg (by unfold rPlus; linarith) (by unfold rMinus; linarith)) _
  have hT : ∀ p l, RT θ ψ n p l = z p * sgn n p * sgn n l * spinRotY n θ p l := by
    intro p l
    unfold RT
    rw [hZ, Matrix.diagonal_mul, rotY_neg]; ring
  have : RB N r θ ψ n p q = (((rPlus r * rMinus r) ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((z p * sgn n p * star (z q * sgn n q)) *
      ∑ l : Fin (n + 1), (((rPlus r / rMinus r) ^ spinM n l : ℝ) : ℂ) * spinRotY n θ p l * star (spinRotY n θ q l)) := by
    unfold RB
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum (s := Finset.univ) (a := z p * sgn n p * _)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, hT, hT]
    simp only [star_mul', sgn_star]
    linear_combination (z p * sgn n p * spinRotY n θ p l * (((rPlus r / rMinus r) ^ spinM n l : ℝ) : ℂ) * star (z q) * sgn n q * star (spinRotY n θ q l)) * sgn_sq n l
  rw [this, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_mul, hz, hz, sgn_norm, sgn_norm, Complex.norm_real,
    Real.norm_of_nonneg hc]
  ring

theorem eq_21' {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ = optValue N r θ := by
  intro R
  unfold optValue
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ (α : Fin (mult N k)) (i : Fin (N - 2 * (k : ℕ))), ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ =
      (rPlus r * rMinus r) ^ ((N : ℝ) / 2) * ‖∑ l : Fin (N - 2 * (k : ℕ) + 1),
        (((rPlus r / rMinus r) ^ spinM (N - 2 * (k : ℕ)) l : ℝ) : ℂ) *
          spinRotY (N - 2 * (k : ℕ)) θ i.castSucc l *
          star (spinRotY (N - 2 * (k : ℕ)) θ i.succ l)‖ := by
    intro α i
    rw [← RB_norm N hr0 hr1 θ ψ]
    exact congrArg norm (bl_el hb (bl_R hb hr0 hr1 θ ψ) k α i.castSucc i.succ)
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_assoc]

end QubitPhaseEst

section
open scoped MatrixOrder

lemma cfc_sqrt_eq {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : 0 ≤ A) :
    cfc Real.sqrt A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]

lemma fid2 (σ1 σ2 : Matrix (Fin 2) (Fin 2) ℂ) (h1 : σ1.PosSemidef) (h2 : σ2.PosSemidef) :
    QAlgorithms.rootFidelity σ1 σ2 ^ 2 =
      (σ1 * σ2).trace.re + 2 * Real.sqrt (σ1.det.re * σ2.det.re) := by
  unfold QAlgorithms.rootFidelity
  have hA0 : 0 ≤ CFC.sqrt σ1 := CFC.sqrt_nonneg σ1
  have hAA : CFC.sqrt σ1 * CFC.sqrt σ1 = σ1 := CFC.sqrt_mul_sqrt_self σ1 h1.nonneg
  rw [cfc_sqrt_eq σ1 h1.nonneg]
  set A := CFC.sqrt σ1 with hA
  have hM0 : 0 ≤ A * σ2 * A := by
    have := (Matrix.nonneg_iff_posSemidef.mp hA0)
    have h := h2.mul_mul_conjTranspose_same A
    rw [this.isHermitian.eq] at h
    exact h.nonneg
  rw [cfc_sqrt_eq _ hM0]
  set S := CFC.sqrt (A * σ2 * A) with hS
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = A * σ2 * A := CFC.sqrt_mul_sqrt_self _ hM0
  have hSp := Matrix.nonneg_iff_posSemidef.mp hS0
  have htr : 0 ≤ S.trace := hSp.trace_nonneg
  have hdS : 0 ≤ S.det := hSp.det_nonneg
  have hd1 : 0 ≤ σ1.det := h1.det_nonneg
  have hd2 : 0 ≤ σ2.det := h2.det_nonneg
  have hMtr : 0 ≤ (A * σ2 * A).trace := (Matrix.nonneg_iff_posSemidef.mp hM0).trace_nonneg
  rw [Complex.nonneg_iff] at htr hdS hd1 hd2 hMtr
  have hid : S.trace ^ 2 = (S * S).trace + 2 * S.det := by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdet : S.det ^ 2 = σ1.det * σ2.det := by
    have : (S * S).det = (A * σ2 * A).det := by rw [hSS]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at this
    rw [sq, this]
    have hA2 : A.det * A.det = σ1.det := by rw [← Matrix.det_mul, hAA]
    rw [← hA2]; ring
  have hMt : (A * σ2 * A).trace = (σ1 * σ2).trace := by
    rw [Matrix.trace_mul_cycle, hAA]
  have e1 := congrArg Complex.re hid
  have e2 := congrArg Complex.re hdet
  rw [hSS, hMt] at e1
  simp only [pow_two, Complex.mul_re, Complex.add_re] at e1 e2
  rw [← hMt] at e1
  have hst : S.trace.im = 0 := htr.2.symm
  have hsd : S.det.im = 0 := hdS.2.symm
  have h1d : σ1.det.im = 0 := hd1.2.symm
  have h2d : σ2.det.im = 0 := hd2.2.symm
  rw [hst] at e1
  rw [hsd, h1d, h2d] at e2
  have hsq : S.det.re = Real.sqrt (σ1.det.re * σ2.det.re) := by
    have : σ1.det.re * σ2.det.re = S.det.re ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq hdS.1]
  rw [hsq.symm]
  simp at e1
  rw [hMt] at e1
  nlinarith

end

namespace QubitPhaseEst

lemma quad_nonneg (a1 a2 b1 b2 n0 n1 n2 : ℝ) (h : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 < 1) :
    0 ≤ a1 * ((1 + n2) / 2 * a1 + (n0 / 2 * b1 - -n1 / 2 * b2)) +
        a2 * ((1 + n2) / 2 * a2 + (n0 / 2 * b2 + -n1 / 2 * b1)) +
      (b1 * (n0 / 2 * a1 - n1 / 2 * a2 + (1 - n2) / 2 * b1) +
        b2 * (n0 / 2 * a2 + n1 / 2 * a1 + (1 - n2) / 2 * b2)) := by
  set s := a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 with hs
  set w0 := 2 * (a1 * b1 + a2 * b2)
  set w1 := 2 * (a1 * b2 - a2 * b1)
  set w2 := a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2
  have hww : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = s ^ 2 := by simp only [w0, w1, w2, hs]; ring
  have hs0 : 0 ≤ s := by positivity
  have hcs : (n0 * w0 + n1 * w1 + n2 * w2) ^ 2 ≤ (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) := by
    nlinarith [sq_nonneg (n0 * w1 - n1 * w0), sq_nonneg (n0 * w2 - n2 * w0), sq_nonneg (n1 * w2 - n2 * w1)]
  have h2 : (n0 * w0 + n1 * w1 + n2 * w2) ^ 2 ≤ s ^ 2 := by
    rw [hww] at hcs
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  have h3 := (abs_le.mp (abs_le_of_sq_le_sq h2 hs0)).1
  have : a1 * ((1 + n2) / 2 * a1 + (n0 / 2 * b1 - -n1 / 2 * b2)) +
        a2 * ((1 + n2) / 2 * a2 + (n0 / 2 * b2 + -n1 / 2 * b1)) +
      (b1 * (n0 / 2 * a1 - n1 / 2 * a2 + (1 - n2) / 2 * b1) +
        b2 * (n0 / 2 * a2 + n1 / 2 * a1 + (1 - n2) / 2 * b2)) = (s + (n0 * w0 + n1 * w1 + n2 * w2)) / 2 := by
    simp only [w0, w1, w2, hs]; ring
  rw [this]; linarith

lemma bloch_entries (n : Fin 3 → ℝ) : blochState n =
    !![((1 + n 2 : ℝ) : ℂ) / 2, ((n 0 : ℂ) - (n 1 : ℂ) * Complex.I) / 2;
       ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) / 2, ((1 - n 2 : ℝ) : ℂ) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochState, BBPSSW.Distill.pauli] <;> ring

lemma bloch_psd (n : Fin 3 → ℝ) (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) : (blochState n).PosSemidef := by
  have hH : (blochState n).IsHermitian := by
    rw [Matrix.IsHermitian, bloch_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.ext_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [bloch_entries, Complex.nonneg_iff]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.star_apply]
  constructor
  · simp [Complex.add_re, Complex.mul_re, Complex.div_re]
    exact quad_nonneg _ _ _ _ _ _ _ h
  · simp [Complex.add_im, Complex.mul_im]
    ring


lemma conj_shift (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    oneQubitShift φ * ρ * (oneQubitShift φ)ᴴ =
      !![ρ 0 0, ρ 0 1 * Complex.exp (-(φ : ℂ) * Complex.I);
         ρ 1 0 * Complex.exp ((φ : ℂ) * Complex.I), ρ 1 1] := by
  set E := Complex.exp ((φ : ℂ) / 2 * Complex.I) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have f1 : Complex.exp (-((φ : ℂ) / 2 * Complex.I)) = E⁻¹ := by rw [hE, ← Complex.exp_neg]
  have f2 : (starRingEnd ℂ) E = E⁻¹ := by
    rw [hE, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [Complex.conj_ofReal, map_div₀, map_ofNat]
  have f3 : (starRingEnd ℂ) E⁻¹ = E := by rw [map_inv₀, f2, inv_inv]
  have f4 : Complex.exp (-(φ : ℂ) * Complex.I) = E⁻¹ * E⁻¹ := by
    rw [hE, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have f5 : Complex.exp ((φ : ℂ) * Complex.I) = E * E := by
    rw [hE, ← Complex.exp_add]; congr 1; ring
  have f4' : Complex.exp (-((φ : ℂ) * Complex.I)) = E⁻¹ * E⁻¹ := by rw [← f4]; congr 1; ring
  have g1 : Complex.exp (-((φ : ℂ) / 2) * Complex.I) = E⁻¹ := by rw [← f1]; congr 1; ring
  unfold oneQubitShift
  rw [Matrix.diagonal_conjTranspose]
  rw [← hE, g1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, f1, f2, f3, f4, f4', f5, hE0] <;> field_simp


lemma exp_neg_mul_re (φ : ℝ) : (Complex.exp (-(φ : ℂ) * Complex.I)).re = Real.cos φ := by
  have : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma exp_neg_mul_im (φ : ℝ) : (Complex.exp (-(φ : ℂ) * Complex.I)).im = -Real.sin φ := by
  have : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma exp_neg2_re (φ : ℝ) : (Complex.exp (-((φ : ℂ) * Complex.I))).re = Real.cos φ := by
  rw [← neg_mul]; exact exp_neg_mul_re φ

lemma exp_neg2_im (φ : ℝ) : (Complex.exp (-((φ : ℂ) * Complex.I))).im = -Real.sin φ := by
  rw [← neg_mul]; exact exp_neg_mul_im φ

lemma tr_lemma (n : Fin 3 → ℝ) (φ : ℝ) :
    (((oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ) * blochState n).trace).re =
      ((1 + n 2) ^ 2 + (1 - n 2) ^ 2) / 4 + (n 0 ^ 2 + n 1 ^ 2) / 2 * Real.cos φ := by
  rw [conj_shift, bloch_entries]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, exp_neg2_re, exp_neg2_im, Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

lemma det_lemma (n : Fin 3 → ℝ) (φ : ℝ) :
    (oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ).det.re = (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 ∧
    (blochState n).det.re = (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 := by
  constructor
  · rw [conj_shift, bloch_entries]
    simp [Matrix.det_fin_two, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, exp_neg2_re, exp_neg2_im]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · rw [bloch_entries]
    simp [Matrix.det_fin_two]
    ring


lemma infid_eq (n : Fin 3 → ℝ) (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) (φ : ℝ) :
    infidCost (blochState n) φ = (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - Real.cos φ) := by
  unfold infidCost
  have hρ := bloch_psd n h
  have h1 : (oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ).PosSemidef :=
    hρ.mul_mul_conjTranspose_same (oneQubitShift φ)
  rw [fid2 _ _ h1 hρ, tr_lemma, (det_lemma n φ).1, (det_lemma n φ).2]
  have : (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 * ((1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4) =
      ((1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]
  ring


lemma trace_tensorPow_bloch (n : Fin 3 → ℝ) (N : ℕ) :
    (ShadowTomography.UpperBound.tensorPow (blochState n) N).trace = 1 := by
  unfold Matrix.trace Matrix.diag ShadowTomography.UpperBound.tensorPow
  have h : ∑ i : Fin 2, blochState n i i = 1 := by
    simp [Fin.sum_univ_two, blochState, BBPSSW.Distill.pauli]; ring
  have := Finset.prod_univ_sum (fun (_ : Fin N) => (Finset.univ : Finset (Fin 2))) (fun k i => blochState n i i)
  simp only [Fintype.piFinset_univ] at this
  rw [← this]
  simp [h]


lemma G_cont {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Continuous (G R ξ) := by
  unfold G
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  fun_prop

lemma M_cont {N : ℕ} (ξ : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    Continuous fun s : ℝ => (phaseShift N s * ξ * (phaseShift N s)ᴴ) x y := by
  simp_rw [phase_conj_entry]
  fun_prop

lemma int_sum2 {N : ℕ} (f : Qb N → Qb N → ℝ → ℂ) (hf : ∀ x y, Continuous (f x y)) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), ∑ x, ∑ y, f x y s = ∑ x, ∑ y, ∫ s in (0 : ℝ)..(2 * Real.pi), f x y s := by
  have hI1 : ∀ x, IntervalIntegrable (fun s => ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) := fun x =>
    (continuous_finset_sum _ (fun y _ => hf x y)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun x _ => hI1 x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun y _ => (hf x y).intervalIntegrable _ _)]

lemma int_G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ s in (0 : ℝ)..(2 * Real.pi), G R ξ s = R.trace := by
  have hG : ∀ s : ℝ, G R ξ s = ∑ x, ∑ y, R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x := by
    intro s
    rw [← trace_RUξU]
    have : R * phaseShift N s * ξ * (phaseShift N s)ᴴ = R * (phaseShift N s * ξ * (phaseShift N s)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    generalize phaseShift N s * ξ * (phaseShift N s)ᴴ = M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hint : ∀ x y : Qb N, IntervalIntegrable (fun s : ℝ => R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x)
      MeasureTheory.volume 0 (2 * Real.pi) := fun x y =>
    (continuous_const.mul (M_cont ξ y x)).intervalIntegrable _ _
  simp_rw [hG]
  rw [int_sum2 (fun x y s => R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x)
    (fun x y => continuous_const.mul (M_cont ξ y x))]
  rw [Finset.mul_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  have : ∀ y, (1 / (2 * (Real.pi : ℂ))) * ∫ s in (0 : ℝ)..(2 * Real.pi), R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x
      = R x y * (1 : Matrix (Qb N) (Qb N) ℂ) y x := by
    intro y
    rw [intervalIntegral.integral_const_mul, ← hξ.2 y x]; ring
  simp_rw [this]
  simp [Matrix.one_apply]

lemma avg_const {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) (hR : R.trace = 1) :
    (1 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi), (G R ξ s).re = 1 := by
  have h := int_G R ξ hξ
  rw [hR] at h
  have := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (f := G R ξ) ((G_cont R ξ).intervalIntegrable _ _)
  simp only [RCLike.re_to_complex] at this
  rw [this]
  have h2 := congrArg Complex.re h
  have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul] at h2
  simpa using h2

lemma cost_cos {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) (hR : R.trace = 1) (a : ℝ) :
    avgCost (fun φ => a * (1 - Real.cos φ)) R ξ = a * (1 - avgCost Real.cos R ξ) := by
  have hc := avg_const R ξ hξ hR
  rw [eq_5 (fun φ => a * (1 - Real.cos φ)) (by fun_prop)
      (fun φ => by simp [Real.cos_add_two_pi]) R ξ,
    eq_5 Real.cos Real.continuous_cos (fun φ => Real.cos_add_two_pi φ) R ξ]
  simp_rw [trace_RUξU]
  have hcont : Continuous fun s => (G R ξ s).re := Complex.continuous_re.comp (G_cont R ξ)
  have e : ∀ s : ℝ, a * (1 - Real.cos (-s)) * (G R ξ s).re =
      a * (G R ξ s).re - a * (Real.cos (-s) * (G R ξ s).re) := by intro s; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((hcont.const_mul a).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination a * hc


theorem costs_through_cosine {N : ℕ} (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1)
    (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    avgCost vCost (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) ∧
      avgCost (infidCost (blochState n)) (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) := by
  have hR := trace_tensorPow_bloch n N
  constructor
  · have : vCost = fun φ => 2 * (1 - Real.cos φ) := by
      funext φ
      unfold vCost
      have h2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have h3 := Real.sin_sq_add_cos_sq (φ / 2)
        have h4 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
          rw [← Real.cos_two_mul]; congr 1; ring
        nlinarith
      rw [h2]; ring
    rw [this]
    exact cost_cos _ ξ hξ hR 2
  · have : infidCost (blochState n) = fun φ => (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - Real.cos φ) := by
      funext φ; exact infid_eq n hn φ
    rw [this]
    exact cost_cos _ ξ hξ hR _

end QubitPhaseEst

namespace QubitPhaseEst

lemma bloch_len {r : ℝ} (θ ψ : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    blochVec r θ ψ 0 ^ 2 + blochVec r θ ψ 1 ^ 2 + blochVec r θ ψ 2 ^ 2 < 1 := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq ψ
  have : blochVec r θ ψ 0 ^ 2 + blochVec r θ ψ 1 ^ 2 + blochVec r θ ψ 2 ^ 2 = r ^ 2 := by
    show (r * Real.sin θ * Real.cos ψ) ^ 2 + (r * Real.sin θ * Real.sin ψ) ^ 2 + (r * Real.cos θ) ^ 2 = _
    linear_combination (r ^ 2 * Real.sin θ ^ 2) * h2 + r ^ 2 * h1
  rw [this]; nlinarith

theorem goal' {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let ρ := blochState (blochVec r θ ψ)
    let R := ShadowTomography.UpperBound.tensorPow ρ N
    (∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ → avgCost Real.cos R ξ ≤ optValue N r θ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧ avgCost Real.cos R (sgSeed b γ) = optValue N r θ) ∧
    (∃ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b ∧ IsCompensating b R γ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      ∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ →
        avgCost vCost R (sgSeed b γ) ≤ avgCost vCost R ξ ∧
        avgCost (infidCost ρ) R (sgSeed b γ) ≤ avgCost (infidCost ρ) R ξ) := by
  intro ρ R
  obtain ⟨b0, hb0⟩ := exists_basis N
  have h1 : ∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ → avgCost Real.cos R ξ ≤ optValue N r θ := by
    intro ξ hξ
    obtain ⟨a1, a2, a3⟩ := eq_16' (θ := θ) (ψ := ψ) hr0 hr1 b0 hb0 ξ hξ
    exact (a1.trans (a2.trans a3)).trans_eq (eq_21' hr0 hr1 b0 hb0)
  have h2 : ∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧ avgCost Real.cos R (sgSeed b γ) = optValue N r θ := by
    intro b γ hb hγ
    obtain ⟨a1, a2⟩ := (eq_17_20' (θ := θ) (ψ := ψ) hr0 hr1 b hb).2 γ hγ
    exact ⟨a1, a2.trans (eq_21' hr0 hr1 b hb)⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_comp b0 R
    exact ⟨b0, γ, hb0, hγ⟩
  · intro b γ hb hγ ξ hξ
    obtain ⟨a1, a2⟩ := h2 b γ hb hγ
    have a3 := h1 ξ hξ
    have hn := bloch_len θ ψ hr0 hr1
    obtain ⟨c1, c2⟩ := costs_through_cosine (blochVec r θ ψ) hn _ a1
    obtain ⟨d1, d2⟩ := costs_through_cosine (blochVec r θ ψ) hn ξ hξ
    have hle : avgCost Real.cos R ξ ≤ avgCost Real.cos R (sgSeed b γ) := by rw [a2]; exact a3
    constructor
    · refine c1.trans_le (le_trans ?_ d1.symm.le)
      exact mul_le_mul_of_nonneg_left (by linarith [hle]) (by norm_num)
    · refine c2.trans_le (le_trans ?_ d2.symm.le)
      exact mul_le_mul_of_nonneg_left (by linarith [hle]) (by positivity)

end QubitPhaseEst

open QubitPhaseEst

theorem solution {N : ℕ} (hN : 1 ≤ N) {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let ρ := blochState (blochVec r θ ψ)
    let R := ShadowTomography.UpperBound.tensorPow ρ N
    (∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ → avgCost Real.cos R ξ ≤ optValue N r θ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧ avgCost Real.cos R (sgSeed b γ) = optValue N r θ) ∧
    (∃ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b ∧ IsCompensating b R γ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      ∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ →
        avgCost vCost R (sgSeed b γ) ≤ avgCost vCost R ξ ∧
        avgCost (infidCost ρ) R (sgSeed b γ) ≤ avgCost (infidCost ρ) R ξ) :=
  QubitPhaseEst.goal' hr0 hr1
