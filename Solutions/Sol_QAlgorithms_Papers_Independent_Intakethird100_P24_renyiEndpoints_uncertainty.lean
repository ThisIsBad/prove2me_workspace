import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P24

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace UncAux
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def rt (P : Matrix I I ℂ) : Matrix I I ℂ := cfc Real.sqrt P

lemma rt_psd (P : Matrix I I ℂ) : (rt P).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact cfc_nonneg (fun x _ => Real.sqrt_nonneg x)

lemma psd_spec {P : Matrix I I ℂ} (hP : P.PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ P) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hP) hx

lemma rt_sq {P : Matrix I I ℂ} (hP : P.PosSemidef) : rt P * rt P = P := by
  have h : IsSelfAdjoint P := hP.1
  unfold rt
  rw [← cfc_mul Real.sqrt Real.sqrt P (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← cfc_id' ℝ P]
  exact cfc_congr (fun x hx => Real.mul_self_sqrt (psd_spec hP hx))

lemma rt_unique {P S : Matrix I I ℂ} (hS : S.PosSemidef) (h : S * S = P) : rt P = S := by
  have hs : IsSelfAdjoint S := hS.1
  subst h
  unfold rt
  have h1 : S * S = cfc (fun x : ℝ => x * x) S := by
    rw [cfc_mul (fun x : ℝ => x) (fun x => x) S (by fun_prop) (by fun_prop), cfc_id' ℝ S]
  rw [h1, ← cfc_comp' Real.sqrt (fun x : ℝ => x * x) S (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← cfc_id' ℝ S]
  exact cfc_congr (fun x hx => Real.sqrt_mul_self (psd_spec hS hx))

/-- pseudo inverse of the square root -/
lemma pinv {P : Matrix I I ℂ} (hP : P.PosSemidef) : ∃ G : Matrix I I ℂ, G.PosSemidef ∧
    G * P = rt P ∧ rt P * G = G * rt P ∧ rt P * G * rt P = rt P := by
  have h : IsSelfAdjoint P := hP.1
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ P) := fun f =>
    (Matrix.finite_real_spectrum (A := P)).continuousOn f
  refine ⟨cfc (fun x : ℝ => (Real.sqrt x)⁻¹) P, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))
  · have : cfc (fun x : ℝ => (Real.sqrt x)⁻¹) P * P
        = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) P * cfc (fun x : ℝ => x) P := by rw [cfc_id' ℝ P]
    rw [this, ← cfc_mul _ _ P (hc _) (hc _)]
    refine cfc_congr (fun x hx => ?_)
    have hx0 := psd_spec hP hx
    show (√x)⁻¹ * x = √x
    rcases hx0.eq_or_lt with rfl | hp
    · simp
    · have := Real.sqrt_pos.mpr hp
      field_simp
      exact (Real.sq_sqrt hx0).symm
  · unfold rt
    rw [← cfc_mul _ _ P (hc _) (hc _), ← cfc_mul _ _ P (hc _) (hc _)]
    exact cfc_congr (fun x _ => mul_comm _ _)
  · unfold rt
    rw [← cfc_mul _ _ P (hc _) (hc _), ← cfc_mul _ _ P (hc _) (hc _)]
    refine cfc_congr (fun x _ => ?_)
    show √x * (√x)⁻¹ * √x = √x
    rcases eq_or_ne (√x) 0 with h0 | h0
    · simp [h0]
    · field_simp

lemma supp_mul {X : Matrix I J ℂ} {G : Matrix I I ℂ} 
    (h1 : rt (X * Xᴴ) * G = G * rt (X * Xᴴ)) (h2 : rt (X * Xᴴ) * G * rt (X * Xᴴ) = rt (X * Xᴴ)) :
    rt (X * Xᴴ) * G * X = X := by
  set S := rt (X * Xᴴ) with hS
  have hsq : S * S = X * Xᴴ := rt_sq (Matrix.posSemidef_self_mul_conjTranspose X)
  have h3 : ((1 - S * G) * X) * ((1 - S * G) * X)ᴴ = 0 := by
    have : (1 - S * G) * S = 0 := by rw [sub_mul, h2, one_mul, sub_self]
    rw [Matrix.conjTranspose_mul]
    calc (1 - S * G) * X * (Xᴴ * (1 - S * G)ᴴ) = (1 - S * G) * (X * Xᴴ) * (1 - S * G)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ((1 - S * G) * S) * S * (1 - S * G)ᴴ := by rw [← hsq]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [this]; simp
  have h4 := Matrix.self_mul_conjTranspose_eq_zero.mp h3
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h4
  exact h4.symm

lemma trace_swap (X : Matrix I J ℂ) : (rt (Xᴴ * X)).trace = (rt (X * Xᴴ)).trace := by
  have hB := Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨G, hG, g1, g2, g3⟩ := pinv hB
  have hEX := supp_mul g2 g3
  set S := rt (X * Xᴴ) with hS
  have hSq : S * S = X * Xᴴ := rt_sq hB
  have : rt (Xᴴ * X) = Xᴴ * G * X := by
    apply rt_unique (hG.conjTranspose_mul_mul_same X)
    calc Xᴴ * G * X * (Xᴴ * G * X) = Xᴴ * (G * (X * Xᴴ)) * (G * X) := by simp only [Matrix.mul_assoc]
      _ = Xᴴ * (S * G * X) := by rw [g1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEX]
  rw [this, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, g1]

lemma psd_tr {P : Matrix I I ℂ} (hP : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.le_def.mp hP.trace_nonneg).1

lemma tr_le (X : Matrix I I ℂ) : X.trace.re ≤ (rt (X * Xᴴ)).trace.re := by
  have hB := Matrix.posSemidef_self_mul_conjTranspose X
  obtain ⟨G, hG, g1, g2, g3⟩ := pinv hB
  have hEX := supp_mul g2 g3
  have hSp := rt_psd (X * Xᴴ)
  set S := rt (X * Xᴴ) with hS
  have h0 := psd_tr (hG.conjTranspose_mul_mul_same (S - X))
  have hSh : Sᴴ = S := hSp.1
  have hGh : Gᴴ = G := hG.1
  have e1 : (S - X)ᴴ * G * (S - X) = S * G * S - S * G * X - (S * G * X)ᴴ + Xᴴ * G * X := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh, hGh]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have e2 : (Xᴴ * G * X).trace = S.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, g1]
  rw [e1, g3, hEX, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, e2,
    Matrix.trace_conjTranspose] at h0
  simp at h0
  linarith

lemma rt_mono {A B : Matrix I I ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) :
    (rt B - rt A).PosSemidef := by
  have hA' : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hAB : A ≤ B := h
  have hB' : 0 ≤ B := hA'.trans hAB
  have h1 := CFC.sqrt_le_sqrt A B hAB
  rw [CFC.sqrt_eq_real_sqrt A, CFC.sqrt_eq_real_sqrt B, cfcₙ_eq_cfc, cfcₙ_eq_cfc] at h1
  exact Matrix.le_iff.mp h1

lemma trace_mono {A B : Matrix I I ℂ} (hA : A.PosSemidef) (h : (B - A).PosSemidef) :
    (rt A).trace.re ≤ (rt B).trace.re := by
  have := psd_tr (rt_mono hA h)
  rw [Matrix.trace_sub] at this
  simp only [Complex.sub_re] at this
  linarith

lemma uhl_easy (K L : Matrix I J ℂ) :
    (Kᴴ * L).trace.re ≤ (rt (rt (K * Kᴴ) * (L * Lᴴ) * rt (K * Kᴴ))).trace.re := by
  refine (tr_le _).trans (le_of_eq ?_)
  have hS := rt_psd (K * Kᴴ)
  have hsq := rt_sq (Matrix.posSemidef_self_mul_conjTranspose K)
  set S := rt (K * Kᴴ)
  have hSh : Sᴴ = S := hS.1
  have e1 : Kᴴ * L * (Kᴴ * L)ᴴ = (Lᴴ * K)ᴴ * (Lᴴ * K) := by simp
  have e2 : S * (L * Lᴴ) * S = (S * L) * (S * L)ᴴ := by
    rw [Matrix.conjTranspose_mul, hSh]; simp only [Matrix.mul_assoc]
  rw [e1, trace_swap (Lᴴ * K), e2, ← trace_swap (S * L)]
  congr 3
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc K, ← hsq]
  simp only [Matrix.mul_assoc]

lemma uhl_hard {τ : Matrix I I ℂ} (hτ : τ.PosSemidef) (K : Matrix I J ℂ) :
    ∃ L : Matrix I J ℂ, (τ - L * Lᴴ).PosSemidef ∧
      (Lᴴ * K).trace.re = (rt (rt τ * (K * Kᴴ) * rt τ)).trace.re := by
  have hT := rt_psd τ
  have hTq := rt_sq hτ
  set T := rt τ
  have hTh : Tᴴ = T := hT.1
  have e2 : T * (K * Kᴴ) * T = (T * K) * (T * K)ᴴ := by
    rw [Matrix.conjTranspose_mul, hTh]; simp only [Matrix.mul_assoc]
  have hB := Matrix.posSemidef_self_mul_conjTranspose (T * K)
  obtain ⟨G, hG, g1, g2, g3⟩ := pinv hB
  have hSp := rt_psd (T * K * (T * K)ᴴ)
  rw [e2]
  set Y := T * K
  set S := rt (Y * Yᴴ) with hS
  have hSh : Sᴴ = S := hSp.1
  have hGh : Gᴴ = G := hG.1
  refine ⟨T * (G * Y), ?_, ?_⟩
  · have hE : (1 - S * G).PosSemidef := by
      have : 1 - S * G = (1 - S * G) * (1 - S * G)ᴴ := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hSh, hGh, Matrix.conjTranspose_one, ← g2]
        have : S * G * (S * G) = S * G := by rw [← Matrix.mul_assoc, g3]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, this]; simp
      rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
    have : τ - T * (G * Y) * (T * (G * Y))ᴴ = T * (1 - S * G) * Tᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh, hGh]
      have : T * (G * Y) * (Yᴴ * G * T) = T * ((G * (Y * Yᴴ)) * G) * T := by
        simp only [Matrix.mul_assoc]
      rw [this, g1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTq]
    rw [this]; exact hE.mul_mul_conjTranspose_same T
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hTh, hGh]
    have : Yᴴ * G * T * K = Yᴴ * (G * Y) := by simp only [Y, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, g1]

lemma fid_ge {τ S : Matrix I I ℂ} (hτ : τ.PosSemidef) (hS : S.PosSemidef) (L : Matrix I J ℂ)
    (hL : (τ - L * Lᴴ).PosSemidef) :
    (rt (Lᴴ * S * L)).trace.re ≤ (rt (rt τ * S * rt τ)).trace.re := by
  have hT := rt_psd τ
  have hTq := rt_sq hτ
  have hq := rt_psd S
  have hqq := rt_sq hS
  set T := rt τ
  set q := rt S
  have hTh : Tᴴ = T := hT.1
  have hqh : qᴴ = q := hq.1
  have e1 : Lᴴ * S * L = (q * L)ᴴ * (q * L) := by
    rw [Matrix.conjTranspose_mul, hqh, ← hqq]; simp only [Matrix.mul_assoc]
  have e2 : T * S * T = (q * T)ᴴ * (q * T) := by
    rw [Matrix.conjTranspose_mul, hqh, hTh, ← hqq]; simp only [Matrix.mul_assoc]
  rw [e1, e2, trace_swap, trace_swap]
  refine trace_mono (Matrix.posSemidef_self_mul_conjTranspose _) ?_
  have : q * T * (q * T)ᴴ - q * L * (q * L)ᴴ = q * (τ - L * Lᴴ) * qᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hqh, hTh, ← hTq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [this]; exact hL.mul_mul_conjTranspose_same q

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace UncAux
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma re_smul (t : ℝ) (A : Matrix I I ℂ) : ((t : ℂ) • A).trace.re = t * A.trace.re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma smul_psd {t : ℝ} (ht : 0 ≤ t) {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    ((t : ℂ) • A).PosSemidef := hA.smul (by exact_mod_cast ht)

lemma posDef_of_sub {R : Matrix I I ℂ} {δ : ℝ} (hδ : 0 < δ) (h : (R - (δ : ℂ) • 1).PosSemidef) :
    R.PosDef := by
  have h1 : ((δ : ℂ) • (1 : Matrix I I ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast hδ)
  have := h1.add_posSemidef h
  simpa using this

lemma inv_bound {R : Matrix I I ℂ} {δ : ℝ} (hδ : 0 < δ) (h : (R - (δ : ℂ) • 1).PosSemidef) :
    (1 - (δ : ℂ) • R⁻¹).PosSemidef := by
  have hR := posDef_of_sub hδ h
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hRi : R⁻¹ᴴ = R⁻¹ := hR.inv.1
  have h2 : (R * (R - (δ : ℂ) • 1)).PosSemidef := by
    have : R * (R - (δ : ℂ) • 1) = (R - (δ : ℂ) • 1) * (R - (δ : ℂ) • 1)ᴴ
        + (δ : ℂ) • (R - (δ : ℂ) • 1) := by
      rw [h.1]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub]
      abel
    rw [this]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).add (smul_psd hδ.le h)
  have h3 := h2.mul_mul_conjTranspose_same R⁻¹
  rw [hRi] at h3
  have : R⁻¹ * (R * (R - (δ : ℂ) • 1)) * R⁻¹ = 1 - (δ : ℂ) • R⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hu, Matrix.one_mul, Matrix.sub_mul,
      Matrix.mul_nonsing_inv R hu, Matrix.smul_mul, Matrix.one_mul]
  rwa [this] at h3

/-- conj by hermitian D, trace form -/
lemma tr_conj {D X : Matrix I I ℂ} (hD : Dᴴ = D) (hX : X.PosSemidef) : 0 ≤ (D * D * X).trace.re := by
  have := psd_tr (hX.conjTranspose_mul_mul_same D)
  rw [hD, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm] at this
  exact this

lemma klein {R S : Matrix I I ℂ} {δ : ℝ} (hδ : 0 < δ) (h : (R - (δ : ℂ) • 1).PosSemidef)
    (hS : S.PosSemidef) :
    (R⁻¹ * (S * S - R * R)).trace.re / 2 + R.trace.re - S.trace.re ≤
      1 / (2 * δ ^ 3) * ((S * S - R * R) * (S * S - R * R)).trace.re := by
  have hR := posDef_of_sub hδ h
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
  have hRh : Rᴴ = R := hR.1
  have hSh : Sᴴ = S := hS.1
  set D := S - R with hD
  set Q := S * S - R * R with hQ
  have hDh : Dᴴ = D := by rw [hD, Matrix.conjTranspose_sub, hSh, hRh]
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh, hRh]
  -- step a
  have a1 : (D * Q).trace.re = (D * D * S).trace.re + (D * D * (R - (δ : ℂ) • 1)).trace.re
      + δ * (D * D).trace.re := by
    have : D * Q = D * D * S + D * R * D := by
      have : Q = D * S + R * D := by
        rw [hQ, hD]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [this, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    have e : (D * R * D).trace = (D * D * R).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [this, Matrix.trace_add, e, Matrix.mul_sub (D * D) R, Matrix.trace_sub (D * D * R), Matrix.mul_smul, Matrix.mul_one]
    simp only [Complex.add_re, Complex.sub_re, re_smul]
    ring
  have a2 := tr_conj hDh hS
  have a3 := tr_conj hDh h
  have a4 : 0 ≤ δ ^ 2 * (D * D).trace.re - 2 * δ * (D * Q).trace.re + (Q * Q).trace.re := by
    have := psd_tr (Matrix.posSemidef_self_mul_conjTranspose ((δ : ℂ) • D - Q))
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hDh, hQh] at this
    have e : ((δ : ℂ) • D - Q) * (star (δ : ℂ) • D - Q) = ((δ ^ 2 : ℝ) : ℂ) • (D * D)
        - (δ : ℂ) • (D * Q) - (δ : ℂ) • (Q * D) + Q * Q := by
      have : star (δ : ℂ) = (δ : ℂ) := Complex.conj_ofReal δ
      rw [this]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
      push_cast
      rw [pow_two]; abel
    rw [e] at this
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re, re_smul] at this
    rw [Matrix.trace_mul_comm Q D] at this
    linarith
  -- step b
  have b1 := tr_conj hDh (inv_bound hδ h)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub, Complex.sub_re, re_smul] at b1
  -- step c
  have c1 : (D * D * R⁻¹).trace = (R⁻¹ * Q).trace - S.trace - S.trace + R.trace + R.trace := by
    have : D * D = Q - R * S - S * R + R * R + R * R := by
      rw [hQ, hD]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [this, Matrix.trace_mul_comm]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hu, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (R⁻¹ * S) R, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv R hu, Matrix.one_mul, Matrix.nonsing_inv_mul R hu, Matrix.one_mul]
  have c2 := congrArg Complex.re c1
  simp only [Complex.add_re, Complex.sub_re] at c2
  set dd := (D * D).trace.re
  set qq := (Q * Q).trace.re
  set x := (D * D * R⁻¹).trace.re
  have k1 : δ ^ 2 * dd ≤ qq := by nlinarith
  have k2 : x ≤ dd / δ := by rw [le_div_iff₀ hδ]; linarith
  have k3 : dd ≤ qq / δ ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have k4 : dd / δ ≤ qq / δ ^ 2 / δ := by gcongr
  have k5 : 1 / (2 * δ ^ 3) * qq = (qq / δ ^ 2 / δ) / 2 := by field_simp
  rw [k5]; linarith

lemma le_one_of_density {M : Matrix I I ℂ} (hM : Mᴴ = M)
    (h : ∀ σ : Matrix I I ℂ, σ.PosSemidef → σ.trace = 1 → (σ * M).trace.re ≤ 1) :
    (1 - M).PosSemidef := by
  have hH : (1 - M).IsHermitian := by
    show (1 - M)ᴴ = 1 - M
    rw [Matrix.conjTranspose_sub, hM, Matrix.conjTranspose_one]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun v => ?_)
  have him : (star v ⬝ᵥ (1 - M) *ᵥ v).im = 0 := hH.im_star_dotProduct_mulVec_self v
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < (star v ⬝ᵥ v) := Matrix.dotProduct_star_self_pos_iff.mpr hv
  have hn' := Complex.pos_iff.mp hn
  set n := (star v ⬝ᵥ v).re with hndef
  have hnc : star v ⬝ᵥ v = (n : ℂ) := Complex.ext rfl (by simpa using hn'.2.symm)
  have h1 := h (((n⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v))
    (smul_psd (inv_nonneg.mpr hn'.1.le) (Matrix.posSemidef_vecMulVec_self_star v)) (by
      rw [Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct_comm, hnc, smul_eq_mul]
      have : n ≠ 0 := hn'.1.ne'
      exact_mod_cast inv_mul_cancel₀ this)
  rw [Matrix.smul_mul, re_smul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    ← Matrix.dotProduct_mulVec] at h1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, hnc, Complex.ofReal_re]
  have := mul_le_mul_of_nonneg_left h1 hn'.1.le
  rw [← mul_assoc, mul_inv_cancel₀ hn'.1.ne'] at this
  linarith

lemma schur {W : Matrix I I ℂ} (hW : W.PosDef) (A : Matrix J I ℂ)
    (h : (1 - A * W⁻¹ * Aᴴ).PosSemidef) : (W - Aᴴ * A).PosSemidef := by
  have := hW.isUnit.invertible
  have := invertibleOne (α := Matrix J J ℂ)
  have h1 := (Matrix.PosDef.fromBlocks₁₁ (A := W) Aᴴ (1 : Matrix J J ℂ) hW).mpr (by simpa using h)
  have := (Matrix.PosDef.fromBlocks₂₂ (D := (1 : Matrix J J ℂ)) W Aᴴ Matrix.PosDef.one).mp h1
  simpa using this

lemma isClosed_psd : IsClosed {A : Matrix I I ℂ | A.PosSemidef} := by
  have : {A : Matrix I I ℂ | A.PosSemidef} =
      {A | Aᴴ = A} ∩ ⋂ x : I → ℂ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · apply isClosed_iInter; intro x
    let _ := Complex.orderClosedTopology
    exact isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

lemma density_entry {A : Matrix I I ℂ} (h : A.PosSemidef) (ht : A.trace = 1) (i j : I) :
    ‖A i j‖ ≤ 1 := by
  have h0 : ∀ k, 0 ≤ (A k k).re ∧ (A k k).im = 0 := by
    intro k
    have a := h.diag_nonneg (i := k)
    rw [Complex.nonneg_iff] at a
    exact ⟨a.1, a.2.symm⟩
  have dg : ∀ k, (A k k).re ≤ 1 := by
    intro k
    have : ∑ i, (A i i).re = 1 := by
      have := congrArg Complex.re ht
      simpa [Matrix.trace] using this
    rw [← this]
    exact Finset.single_le_sum (f := fun i => (A i i).re) (fun i _ => (h0 i).1) (Finset.mem_univ k)
  have hd := (h.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hji : A j i = star (A i j) := (h.isHermitian.apply j i).symm
  rw [hji, Complex.nonneg_iff] at hd
  obtain ⟨hi0, hii⟩ := h0 i
  obtain ⟨hj0, hjj⟩ := h0 j
  have hi1 := dg i
  have hj1 := dg j
  have hre := hd.1
  simp only [Complex.sub_re, Complex.mul_re, hii, hjj, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at hre
  have hns : Complex.normSq (A i j) ≤ 1 := by
    rw [Complex.normSq_apply]
    nlinarith [mul_le_mul hi1 hj1 hj0 zero_le_one]
  have := Complex.normSq_eq_norm_sq (A i j)
  nlinarith [norm_nonneg (A i j)]

lemma isCompact_density : IsCompact {A : Matrix I I ℂ | A.PosSemidef ∧ A.trace = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : I => Set.univ.pi fun _ : I =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_psd.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, forall_const, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact density_entry hA.1 hA.2 i j

lemma density_nonempty [Nonempty I] : {A : Matrix I I ℂ | A.PosSemidef ∧ A.trace = 1}.Nonempty := by
  refine ⟨((((Fintype.card I : ℝ)⁻¹ : ℝ)) : ℂ) • 1, smul_psd (by positivity) Matrix.PosSemidef.one, ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  exact inv_mul_cancel₀ this

lemma cont_rt {X : Type*} [TopologicalSpace X] {t : Set X} {a : X → Matrix I I ℂ}
    (ha : ContinuousOn a t) (h : ∀ x ∈ t, (a x).PosSemidef) :
    ContinuousOn (fun x => (rt (a x)).trace.re) t := by
  have h1 : ContinuousOn (fun x => cfc Real.sqrt (a x)) t :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) Real.sqrt Filter.univ_mem ha
      (fun x hx => (h x hx).1) Real.continuous_sqrt.continuousOn
  exact Complex.continuous_re.comp_continuousOn
    ((Continuous.matrix_trace continuous_id).comp_continuousOn h1)

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace UncAux
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Abstract optimality step. `F` additive & homogeneous positive map, perturbed by `δ²`. -/
lemma optimal {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (F : Matrix C C ℂ →ₗ[ℂ] Matrix I I ℂ) (hF : ∀ σ, σ.PosSemidef → (F σ).PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ0 : Matrix C C ℂ, σ0.PosSemidef ∧ σ0.trace = 1 ∧ ∃ R : Matrix I I ℂ,
      (R - (δ : ℂ) • 1).PosSemidef ∧ R.trace.re ≤ (rt (F σ0)).trace.re + δ * Fintype.card I ∧
      ∀ σ : Matrix C C ℂ, σ.PosSemidef → σ.trace = 1 → (R⁻¹ * F σ).trace.re ≤ R.trace.re := by
  have hd : ((((δ ^ 2 : ℝ)) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef :=
    smul_psd (by positivity) Matrix.PosSemidef.one
  let a : Matrix C C ℂ → Matrix I I ℂ := fun σ => F σ + ((δ ^ 2 : ℝ) : ℂ) • 1
  have hca : Continuous a := (LinearMap.continuous_of_finiteDimensional F).add continuous_const
  obtain ⟨σ0, hσ0, hmax⟩ := (isCompact_density (I := C)).exists_isMaxOn density_nonempty
    (cont_rt hca.continuousOn (fun σ hσ => (hF σ hσ.1).add hd))
  have hP : (a σ0).PosSemidef := (hF σ0 hσ0.1).add hd
  have hR1 : (rt (a σ0) - (δ : ℂ) • 1).PosSemidef := by
    have h1 : rt (((δ ^ 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)) = (δ : ℂ) • 1 := by
      apply rt_unique (smul_psd hδ.le Matrix.PosSemidef.one)
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]; push_cast; rw [pow_two]
    rw [← h1]
    refine rt_mono hd ?_
    show (F σ0 + _ - _).PosSemidef
    rw [add_sub_cancel_right]; exact hF σ0 hσ0.1
  refine ⟨σ0, hσ0.1, hσ0.2, rt (a σ0), hR1, ?_, ?_⟩
  · have hS := rt_psd (F σ0)
    have hSq := rt_sq (hF σ0 hσ0.1)
    set S := rt (F σ0)
    have hS1 : (S + (δ : ℂ) • 1).PosSemidef := hS.add (smul_psd hδ.le Matrix.PosSemidef.one)
    have h2 := rt_unique hS1 rfl
    have h3 := trace_mono (A := a σ0) (B := (S + (δ : ℂ) • 1) * (S + (δ : ℂ) • 1)) hP (by
      have : (S + (δ : ℂ) • 1) * (S + (δ : ℂ) • 1) - a σ0 = ((2 * δ : ℝ) : ℂ) • S := by
        show _ - (F σ0 + ((δ ^ 2 : ℝ) : ℂ) • 1) = _
        rw [← hSq]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_add, smul_smul]
        push_cast
        rw [two_mul, add_smul, pow_two]; abel
      rw [this]; exact smul_psd (by positivity) hS)
    rw [h2, Matrix.trace_add, Complex.add_re, re_smul, Matrix.trace_one] at h3
    simpa using h3
  · intro σ hσ hσ1
    set R := rt (a σ0) with hRdef
    have hRR : R * R = a σ0 := rt_sq hP
    have hRpd := posDef_of_sub hδ hR1
    have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hRpd.isUnit
    set Δ := F σ - F σ0 with hΔ
    set K := 1 / (2 * δ ^ 3) * (Δ * Δ).trace.re with hK
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 → (R⁻¹ * Δ).trace.re / 2 ≤ t * K := by
      intro t ht0 ht1
      have hst : (((1 - t : ℝ) : ℂ) • σ0 + (t : ℂ) • σ).PosSemidef :=
        (smul_psd (by linarith) hσ0.1).add (smul_psd ht0.le hσ)
      have hst1 : (((1 - t : ℝ) : ℂ) • σ0 + (t : ℂ) • σ).trace = 1 := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hσ0.2, hσ1]
        push_cast; simp
      have hm := hmax (show _ ∈ {A : Matrix C C ℂ | A.PosSemidef ∧ A.trace = 1} from ⟨hst, hst1⟩)
      have hm' : (rt (a (((1 - t : ℝ) : ℂ) • σ0 + (t : ℂ) • σ))).trace.re ≤ R.trace.re := hm
      set σt := ((1 - t : ℝ) : ℂ) • σ0 + (t : ℂ) • σ
      have hSS := rt_sq ((hF σt hst).add hd)
      have hk := klein hδ hR1 (rt_psd (a σt))
      have e : rt (a σt) * rt (a σt) - R * R = (t : ℂ) • Δ := by
        rw [hRR]
        rw [show rt (a σt) * rt (a σt) = a σt from hSS]
        show F σt + _ - (F σ0 + _) = _
        rw [add_sub_add_right_eq_sub, map_add, map_smul, map_smul, hΔ, smul_sub]
        push_cast; rw [sub_smul, one_smul]; abel
      rw [e, Matrix.mul_smul, re_smul, Matrix.smul_mul, Matrix.mul_smul, re_smul, re_smul] at hk
      have : t * ((R⁻¹ * Δ).trace.re / 2) ≤ t * (t * K) := by rw [hK]; linarith
      exact le_of_mul_le_mul_left this ht0
    have h0 : (R⁻¹ * Δ).trace.re / 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      set x := (R⁻¹ * Δ).trace.re / 2
      have h1 := key 1 one_pos le_rfl
      have hKp : 0 < K := by linarith
      have h2 := key (x / (2 * K)) (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      have : x / (2 * K) * K = x / 2 := by field_simp
      rw [this] at h2; linarith
    have h1 : (R⁻¹ * F σ0).trace.re ≤ R.trace.re := by
      have : F σ0 = R * R - ((δ ^ 2 : ℝ) : ℂ) • 1 := by
        rw [hRR]; show _ = F σ0 + _ - _; rw [add_sub_cancel_right]
      rw [this, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hu, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, re_smul]
      have := psd_tr hRpd.inv.posSemidef
      nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) this]
    rw [hΔ, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h0
    linarith

/-- regrouping -/
def regroup {Z C E : Type*} (L : Matrix (Z × C) E ℂ) : Matrix C (Z × E) ℂ :=
  fun c ze => L (ze.1, c) ze.2

def blk {Z C E : Type*} (L : Matrix (Z × C) E ℂ) (z : Z) : Matrix C E ℂ := fun c e => L (z, c) e

variable {Z C E : Type*} [Fintype Z] [DecidableEq Z] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E]

lemma regroup_blk (L : Matrix (Z × C) E ℂ) (X : Matrix E E ℂ) :
    regroup L * ((1 : Matrix Z Z ℂ) ⊗ₖ X) * (regroup L)ᴴ = ∑ z, blk L z * X * (blk L z)ᴴ := by
  ext c c'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, regroup, blk,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
      one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma kron_blk (L : Matrix (Z × C) E ℂ) (σ : Matrix C C ℂ) :
    Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L = ∑ z, (blk L z)ᴴ * σ * blk L z := by
  ext c c'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, blk,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
      one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma regroup_trace (L : Matrix (Z × C) E ℂ) (σ : Matrix C C ℂ) (X : Matrix E E ℂ) :
    (σ * (regroup L * ((1 : Matrix Z Z ℂ) ⊗ₖ X) * (regroup L)ᴴ)).trace
      = (X * (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace := by
  rw [regroup_blk, kron_blk, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

/-- strong duality for the max-entropy SDP, up to `η`. -/
lemma dual [Nonempty C] [Nonempty E] (L : Matrix (Z × C) E ℂ) {s : ℝ} 
    (h : ∀ σ : Matrix C C ℂ, σ.PosSemidef → σ.trace = 1 →
      (rt (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace.re ^ 2 ≤ s) {η : ℝ} (hη : 0 < η) :
    ∃ Y : Matrix E E ℂ, Y.PosDef ∧ Y.trace.re ≤ s + η ∧
      ((1 : Matrix Z Z ℂ) ⊗ₖ Y - (regroup L)ᴴ * regroup L).PosSemidef := by
  let F : Matrix C C ℂ →ₗ[ℂ] Matrix E E ℂ :=
    { toFun := fun σ => Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L
      map_add' := fun a b => by
        rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun t a => by
        rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hF : ∀ σ, σ.PosSemidef → (F σ).PosSemidef := fun σ hσ =>
    (Matrix.PosSemidef.one.kronecker hσ).conjTranspose_mul_mul_same L
  have hs : 0 ≤ s := by
    obtain ⟨σ, h1, h2⟩ := density_nonempty (I := C)
    exact (sq_nonneg _).trans (h σ h1 h2)
  set n : ℝ := ((Fintype.card E : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set q := √s with hq
  have hqq : q * q = s := Real.mul_self_sqrt hs
  have hq0 : 0 ≤ q := Real.sqrt_nonneg s
  set A := 2 * q * n + n ^ 2 + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * A ≤ η :=
    ⟨min 1 (η / A), by positivity, min_le_left _ _, by
      have := min_le_right 1 (η / A)
      calc _ ≤ η / A * A := by gcongr
        _ = η := by field_simp⟩
  obtain ⟨σ0, h1, h2, R, hR, hRt, hopt⟩ := optimal F hF hδ
  have hRpd := posDef_of_sub hδ hR
  set f := R.trace.re with hf
  have hf0 : 0 < f := (Complex.pos_iff.mp hRpd.trace_pos).1
  have hfq : f ≤ q + δ * n := by
    refine hRt.trans ?_
    gcongr
    exact Real.le_sqrt_of_sq_le (h σ0 h1 h2)
  have hYpd : ((f : ℂ) • R).PosDef := hRpd.smul (by exact_mod_cast hf0)
  refine ⟨(f : ℂ) • R, hYpd, ?_, ?_⟩
  · rw [re_smul, ← hf]
    have : f * f ≤ (q + δ * n) * (q + δ * n) := by gcongr
    have h3 : δ * δ * n ^ 2 ≤ δ * n ^ 2 := by
      have : δ * δ ≤ δ := by nlinarith
      gcongr
    nlinarith
  · refine schur (Matrix.PosDef.one.kronecker hYpd) (regroup L) ?_
    rw [Matrix.inv_kronecker, inv_one]
    have hYi : (((f : ℂ) • R)⁻¹).PosSemidef := hYpd.inv.posSemidef
    refine le_one_of_density
      ((Matrix.PosSemidef.one.kronecker hYi).mul_mul_conjTranspose_same (regroup L)).1 ?_
    intro σ hσ hσ1
    rw [regroup_trace]
    have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hRpd.isUnit
    have : ((f : ℂ) • R)⁻¹ = ((f⁻¹ : ℝ) : ℂ) • R⁻¹ := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul R hu]
      have : ((f⁻¹ : ℝ) : ℂ) * (f : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hf0.ne'
      rw [this, one_smul]
    rw [this, Matrix.smul_mul, re_smul]
    have := hopt σ hσ hσ1
    rw [inv_mul_le_iff₀ hf0, mul_one]
    exact this

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

namespace UncAux

variable {A B C D F R X Z : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

lemma sum_rev {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z := by
  calc _ = ∑ x, ∑ z, ∑ y, f x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- dilation of a measurement with operators `V z` -/
def KK (V : Z → Matrix A A ℂ) (G : Matrix A (D × F) ℂ) : Matrix (Z × D) (Z × (A × F)) ℂ :=
  fun p q => if p.1 = q.1 then (V p.1 * G) q.2.1 (p.2, q.2.2) else 0

def slice (L : Matrix (Z × D) (Z × (A × F)) ℂ) (z : Z) : Matrix A (D × F) ℂ :=
  fun a q => L (z, q.1) (z, (a, q.2))

def phi (V : Z → Matrix A A ℂ) (L : Matrix (Z × D) (Z × (A × F)) ℂ) : Matrix A (D × F) ℂ :=
  ∑ z, V z * slice L z

def swp (G : Matrix A (C × (B × R)) ℂ) : Matrix A (B × (C × R)) ℂ :=
  fun a q => G a (q.2.1, (q.1, q.2.2))

lemma KK_tr (V : Z → Matrix A A ℂ) (hV : ∀ z, (V z)ᴴ = V z) (L : Matrix (Z × D) (Z × (A × F)) ℂ)
    (G : Matrix A (D × F) ℂ) : (Lᴴ * KK V G).trace = ((phi V L)ᴴ * G).trace := by
  have h1 : (Lᴴ * KK V G).trace = ∑ z, ((slice L z)ᴴ * (V z * G)).trace := by
    simp only [Matrix.trace, Matrix.diag, KK, slice, Matrix.mul_apply (M := Lᴴ), 
      Matrix.mul_apply (N := V _ * G), Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    exact sum_rev _
  rw [h1, phi, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.conjTranspose_mul, hV, Matrix.mul_assoc]

lemma phi_KK (V : Z → Matrix A A ℂ) (hV1 : ∑ z, V z * V z = 1)
    (G : Matrix A (D × F) ℂ) : phi V (KK V G) = G := by
  have : ∀ z, slice (KK V G) z = V z * G := by
    intro z; ext a q; simp [slice, KK]
  simp only [phi, this, ← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, hV1, Matrix.one_mul]

lemma KK_self (V : Z → Matrix A A ℂ) (G : Matrix A (D × F) ℂ) (p q : Z × D) :
    (KK V G * (KK V G)ᴴ) p q = if p.1 = q.1 then
      ∑ a, ∑ f, (V p.1 * G) a (p.2, f) * star ((V p.1 * G) a (q.2, f)) else 0 := by
  rw [Matrix.mul_apply]
  simp only [KK, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h, Ne.symm h]

lemma psd_contr {Q : Matrix A A ℂ} (hQ : Q.PosSemidef) {Y : Matrix (A × B) (A × B) ℂ}
    (hY : Y.PosSemidef) :
    (Matrix.of fun b b' : B => ∑ a, ∑ a', Q a a' * Y (a, b) (a', b')).PosSemidef := by
  have h1 := (hQ.submatrix (Prod.fst : A × B → A)).hadamard hY
  have h2 := h1.conjTranspose_mul_mul_same (Matrix.of fun (p : A × B) (b : B) => if p.2 = b then (1:ℂ) else 0)
  refine (congrArg Matrix.PosSemidef ?_).mpr h2
  ext b b'
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.hadamard_apply,
    Matrix.submatrix_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]

lemma psd_block {M : X → Matrix B B ℂ} (hM : ∀ x, (M x).PosSemidef) :
    (Matrix.of fun p q : X × B => if p.1 = q.1 then M p.1 p.2 q.2 else 0).PosSemidef := by
  have : (Matrix.of fun p q : X × B => if p.1 = q.1 then M p.1 p.2 q.2 else 0)
      = ∑ x, (Matrix.of fun (p : X × B) (b : B) => if p = (x, b) then (1:ℂ) else 0) * M x *
        (Matrix.of fun (p : X × B) (b : B) => if p = (x, b) then (1:ℂ) else 0)ᴴ := by
    ext ⟨x, b⟩ ⟨x', b'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    split_ifs with h
    · rw [h]
    · simp [h]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun x _ => (hM x).mul_mul_conjTranspose_same _)

/-- transposed reduced operator -/
def redB (Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b b' => ∑ z, ∑ r, ∑ a, Y (z, (a, (b, r))) (z, (a, (b', r)))

lemma redB_trace (Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ) :
    (redB Y).trace = Y.trace := by
  simp only [Matrix.trace, Matrix.diag, redB, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  exact sum_rev _

def TT (U : Z → Matrix A A ℂ) (a : A) (r : R) : Matrix (Z × (Z × (A × (B × R)))) B ℂ :=
  Matrix.of fun p b => if p.2.1 = p.1 then if p.2.2.2 = (b, r) then U p.1 a p.2.2.1 else 0 else 0

lemma TT1 (W : Matrix A A ℂ) (V : Z → Matrix A A ℂ) (L : Matrix (Z × C) (Z × (A × (B × R))) ℂ) (a : A) (r : R) 
    (c : C) (b : B) :
    (regroup L * TT (B := B) (fun z => W * V z) a r) c b = (W * phi V L) a (c, (b, r)) := by
  have : W * phi V L = ∑ z, (W * V z) * slice L z := by
    rw [phi, Matrix.mul_sum]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.sum_apply]
  simp only [Matrix.mul_apply (M := regroup L), TT, regroup, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq,
     ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
     Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.mul_apply (M := W * V z)]
  exact Finset.sum_congr rfl (fun a' _ => mul_comm _ _)

lemma TT2 (U : Z → Matrix A A ℂ) (Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ) (a : A) (r : R)
    (b b' : B) :
    ((TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y) * TT (B := B) U a r) b b' =
      ∑ z, ∑ a1, ∑ a2, star (U z a a1) * U z a a2 * Y (z, (a1, (b, r))) (z, (a2, (b', r))) := by
  simp only [Matrix.mul_apply, TT, Matrix.of_apply, Fintype.sum_prod_type, Prod.mk.injEq,
     Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, apply_ite star, star_zero,
     ite_and, mul_ite, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
     Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a2 _ => ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a1 _ => by ring)

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Kronecker

namespace UncAux

variable {A B C D F R X Z : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

lemma core1 (U : Z → Matrix A A ℂ) (c : ℝ)
    (hc : ∀ z, ((c : ℂ) • 1 - (U z)ᴴ * U z).PosSemidef)
    {Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ} (hY : Y.PosSemidef) :
    ((c : ℂ) • redB Y - ∑ a : A, ∑ r : R, (TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y) * TT (B := B) U a r).PosSemidef := by
  have : (c : ℂ) • redB Y - ∑ a : A, ∑ r : R, (TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y) * TT (B := B) U a r
      = ∑ z, ∑ r, (Matrix.of fun b b' : B => ∑ a, ∑ a', ((c : ℂ) • 1 - (U z)ᴴ * U z) a a' *
        (Y.submatrix (fun p : A × B => (z, (p.1, (p.2, r)))) (fun p : A × B => (z, (p.1, (p.2, r)))))
          (a, b) (a', b')) := by
    ext b b'
    simp only [Matrix.sub_apply, Matrix.sum_apply, TT2, Matrix.smul_apply, redB, Matrix.of_apply,
      Matrix.submatrix_apply, sub_mul, Finset.sum_sub_distrib, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    · simp only [Finset.mul_sum]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      calc _ = ∑ a, ∑ z, ∑ r, ∑ a1, ∑ a2, star (U z a a1) * U z a a2 *
              Y (z, (a1, (b, r))) (z, (a2, (b', r))) := 
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z, ∑ a, ∑ r, ∑ a1, ∑ a2, star (U z a a1) * U z a a2 *
              Y (z, (a1, (b, r))) (z, (a2, (b', r))) := Finset.sum_comm
        _ = ∑ z, ∑ r, ∑ a, ∑ a1, ∑ a2, star (U z a a1) * U z a a2 *
              Y (z, (a1, (b, r))) (z, (a2, (b', r))) := 
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
  rw [this]
  exact Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_sum _ fun r _ =>
    psd_contr (hc z) (hY.submatrix _)

lemma core2 (U : Z → Matrix A A ℂ) (c : ℝ)
    (hc : ∀ z, ((c : ℂ) • 1 - (U z)ᴴ * U z).PosSemidef)
    {Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ} (hY : Y.PosSemidef)
    (Q : Matrix C (Z × (Z × (A × (B × R)))) ℂ)
    (h : ((1 : Matrix Z Z ℂ) ⊗ₖ Y - Qᴴ * Q).PosSemidef) :
    ((c : ℂ) • redB Y - ∑ a : A, ∑ r : R, (Q * TT (B := B) U a r)ᴴ * (Q * TT (B := B) U a r)).PosSemidef := by
  have h1 := core1 U c hc hY
  have h2 : (∑ a : A, ∑ r : R, (TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y - Qᴴ * Q) * TT (B := B) U a r).PosSemidef :=
    Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_sum _ fun r _ =>
      h.conjTranspose_mul_mul_same _
  have := h1.add h2
  convert this using 1
  have e : ∀ (a : A) (r : R), (TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y - Qᴴ * Q) * TT (B := B) U a r
      = (TT (B := B) U a r)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ Y) * TT (B := B) U a r
        - (Q * TT (B := B) U a r)ᴴ * (Q * TT (B := B) U a r) := by
    intro a r
    rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
  simp only [e, Finset.sum_sub_distrib]
  abel

lemma core (W : X → Matrix A A ℂ) (V : Z → Matrix A A ℂ) (L : Matrix (Z × C) (Z × (A × (B × R))) ℂ)
    (c : ℝ) (hc : ∀ x z, ((c : ℂ) • 1 - (W x * V z)ᴴ * (W x * V z)).PosSemidef)
    {Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ} (hY : Y.PosSemidef)
    (h : ((1 : Matrix Z Z ℂ) ⊗ₖ Y - (regroup L)ᴴ * regroup L).PosSemidef) :
    ((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ (redB Y)ᵀ) -
      KK W (swp (phi V L)) * (KK W (swp (phi V L)))ᴴ).PosSemidef := by
  have h1 := fun x => (core2 (fun z => W x * V z) c (hc x) hY (regroup L) h).transpose
  have h2 := psd_block h1
  convert h2 using 1
  ext ⟨x, b⟩ ⟨x', b'⟩
  have e : ∀ a c r, (W x * swp (phi V L)) a (b, (c, r)) = (W x * phi V L) a (c, (b, r)) := by
    intro a c r; simp only [Matrix.mul_apply, swp]
  have e' : ∀ a c r, (W x * swp (phi V L)) a (b', (c, r)) = (W x * phi V L) a (c, (b', r)) := by
    intro a c r; simp only [Matrix.mul_apply, swp]
  rw [Matrix.sub_apply, KK_self]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  split_ifs with hx
  · rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, e, e',
      Matrix.mul_apply (M := (regroup L * _)ᴴ), Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by
      show _ = star ((regroup L * TT (B := B) (fun z => W x * V z) a r) c b') *
        (regroup L * TT (B := B) (fun z => W x * V z) a r) c b
      rw [TT1, TT1, mul_comm]
  · simp

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Kronecker

namespace UncAux
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P24
open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy conditionalMaxEntropyValue
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended purifiedDistance generalizedFidelity squaredFidelity)
open QAlgorithms.Papers.Independent.Dependency50.P35 (measured spectralPower)

variable {A B C D F R X Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

lemma sp_half (M : Matrix A A ℂ) : spectralPower M (1/2 : ℝ) = rt M := by
  unfold spectralPower rt
  rw [if_neg (by norm_num)]
  congr 1
  funext x
  split_ifs with h
  · simp [h]
  · rw [Real.sqrt_eq_rpow]

lemma measured_eq (M : X → Matrix A A ℂ) (rho : Matrix (A × D) (A × D) ℂ) (G : Matrix A (D × F) ℂ)
    (hG : ∀ a d a' d', rho (a, d) (a', d') = ∑ f, G a (d, f) * star (G a' (d', f))) :
    measured M rho = KK (fun x => rt (M x)) G * (KK (fun x => rt (M x)) G)ᴴ := by
  ext ⟨x, d⟩ ⟨x', d'⟩
  rw [KK_self]
  unfold measured
  simp only []
  split_ifs with h
  · rw [sp_half]
    set K : Matrix (A × D) (A × D) ℂ := Matrix.kronecker (rt (M x)) (1 : Matrix D D ℂ) with hK
    have hKh : Kᴴ = K := ((rt_psd (M x)).kronecker Matrix.PosSemidef.one).1
    set H : Matrix (A × D) F ℂ := Matrix.of fun p f => G p.1 (p.2, f) with hH
    have h1 : rho = H * Hᴴ := by
      ext ⟨a, d⟩ ⟨a', d'⟩
      rw [hG, Matrix.mul_apply]; rfl
    have h2 : K * rho * K = (K * H) * (K * H)ᴴ := by
      rw [Matrix.conjTranspose_mul, hKh, h1]; simp only [Matrix.mul_assoc]
    have h3 : ∀ a d f, (K * H) (a, d) f = (rt (M x) * G) a (d, f) := by
      intro a d f
      simp [hK, hH, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.one_apply]
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, h3]
  · rfl

lemma overlap_bound [Nonempty X] [Nonempty Z] (M : X → Matrix A A ℂ) (N : Z → Matrix A A ℂ) (x : X) (z : Z) :
    ((squaredOverlap M N : ℂ) • 1 - (rt (M x) * rt (N z))ᴴ * (rt (M x) * rt (N z))).PosSemidef := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := rt (M x) * rt (N z))
  have h2 : specNorm (rt (M x) * rt (N z)) ^ 2 ≤ squaredOverlap M N :=
    Finset.le_sup' (fun xz : X × Z => specNorm (cfc Real.sqrt (M xz.1) * cfc Real.sqrt (N xz.2)) ^ 2)
      (Finset.mem_univ (x, z))
  have h3 := (smul_psd (sub_nonneg.mpr h2) (Matrix.PosSemidef.one (n := A))).add (Matrix.le_iff.mp h1)
  convert h3 using 1
  rw [Algebra.algebraMap_eq_smul_one]
  have : (specNorm (rt (M x) * rt (N z)) ^ 2) • (1 : Matrix A A ℂ)
      = ((specNorm (rt (M x) * rt (N z)) ^ 2 : ℝ) : ℂ) • 1 := by
    ext i j; simp [Matrix.smul_apply]
  have h4 : (‖rt (M x) * rt (N z)‖ ^ 2) • (1 : Matrix A A ℂ)
      = ((specNorm (rt (M x) * rt (N z)) ^ 2 : ℝ) : ℂ) • 1 := this
  rw [h4, Complex.ofReal_sub, sub_smul, Matrix.star_eq_conjTranspose]
  abel

lemma povm_rt {M : X → Matrix A A ℂ} (hM : IsPOVM M) : ∑ x, rt (M x) * rt (M x) = 1 := by
  rw [← hM.2]; exact Finset.sum_congr rfl fun x _ => rt_sq (hM.1 x)

lemma overlap_pos [Nonempty A] [Nonempty X] [Nonempty Z] {M : X → Matrix A A ℂ} {N : Z → Matrix A A ℂ}
    (hM : IsPOVM M) (hN : IsPOVM N) : 0 < squaredOverlap M N := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ x z, rt (M x) * rt (N z) = 0 := by
    intro x z
    have h1 := overlap_bound M N x z
    have h2 : (-((rt (M x) * rt (N z))ᴴ * (rt (M x) * rt (N z)))).PosSemidef := by
      have := h1.add (smul_psd (neg_nonneg.mpr hcon) (Matrix.PosSemidef.one (n := A)))
      convert this using 1
      push_cast; rw [neg_smul]; abel
    have h3 := psd_tr h2
    have h4 := (Matrix.posSemidef_conjTranspose_mul_self (rt (M x) * rt (N z)))
    have h5 := psd_tr h4
    rw [Matrix.trace_neg, Complex.neg_re] at h3
    have h6 : ((rt (M x) * rt (N z))ᴴ * (rt (M x) * rt (N z))).trace = 0 :=
      Complex.ext (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.mp h4.trace_nonneg).2.symm
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h6
  have : (1 : Matrix A A ℂ) = 0 := by
    calc (1 : Matrix A A ℂ) = (∑ x, rt (M x) * rt (M x)) * (∑ z, rt (N z) * rt (N z)) := by
          rw [povm_rt hM, povm_rt hN, one_mul]
      _ = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rt (M x)) (rt (N z)), h0, Matrix.zero_mul, Matrix.mul_zero]
  exact one_ne_zero this

lemma redB_psd {Y : Matrix (Z × (A × (B × R))) (Z × (A × (B × R))) ℂ} (hY : Y.PosSemidef) :
    (redB Y).PosSemidef := by
  have : redB Y = ∑ z, ∑ r, ∑ a, Y.submatrix (fun b : B => (z, (a, (b, r)))) (fun b : B => (z, (a, (b, r)))) := by
    ext b b'; simp [redB, Matrix.sum_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ fun z _ => Matrix.posSemidef_sum _ fun r _ =>
    Matrix.posSemidef_sum _ fun a _ => hY.submatrix _

lemma hmin_ge [Nonempty A] [Nonempty X] [Nonempty Z] [Nonempty B] [Nonempty C] [Nonempty R]
    {M : X → Matrix A A ℂ} {N : Z → Matrix A A ℂ} (hM : IsPOVM M) (hN : IsPOVM N)
    (L : Matrix (Z × C) (Z × (A × (B × R))) ℂ) {s : ℝ} (hs0 : 0 ≤ s)
    (h : ∀ σ : Matrix C C ℂ, σ.PosSemidef → σ.trace = 1 →
      (rt (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace.re ^ 2 ≤ s) {η : ℝ} (hη : 0 < η) :
    ((incompatibilityBits M N - Real.logb 2 (s + η) : ℝ) : EReal) ≤
      conditionalMinEntropy (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)) *
        (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)))ᴴ) := by
  obtain ⟨Y, hY, hYt, hYL⟩ := dual L h hη
  have hc := overlap_pos hM hN
  have hco := core (fun x => rt (M x)) (fun z => rt (N z)) L (squaredOverlap M N)
    (overlap_bound M N) hY.posSemidef hYL
  set c := squaredOverlap M N with hcdef
  have ht := Complex.pos_iff.mp hY.trace_pos
  set t := Y.trace.re with htdef
  have htc : Y.trace = (t : ℂ) := Complex.ext rfl (by simpa using ht.2.symm)
  have ht0 : 0 < t := ht.1
  refine le_trans ?_ (le_sSup ⟨-Real.logb 2 (c * t), rfl, ((t⁻¹ : ℝ) : ℂ) • (redB Y)ᵀ, ⟨?_, ?_⟩, ?_⟩)
  · rw [EReal.coe_le_coe_iff]
    unfold incompatibilityBits
    rw [← hcdef, Real.logb_mul hc.ne' ht0.ne']
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) ht0 hYt
    linarith
  · exact smul_psd (by positivity) (redB_psd hY.posSemidef).transpose
  · rw [Matrix.trace_smul, Matrix.trace_transpose, redB_trace, htc, smul_eq_mul]
    exact_mod_cast inv_mul_cancel₀ ht0.ne'
  · have e : Real.rpow 2 (- -Real.logb 2 (c * t)) = c * t := by
      rw [neg_neg]; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [e]
    convert hco using 2
    show _ • ((1 : Matrix X X ℂ) ⊗ₖ (((t⁻¹ : ℝ) : ℂ) • (redB Y)ᵀ)) = _
    rw [Matrix.kronecker_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Kronecker

namespace UncAux
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P24
open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy conditionalMaxEntropyValue
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended purifiedDistance generalizedFidelity squaredFidelity)
open QAlgorithms.Papers.Independent.Dependency50.P35 (measured spectralPower)

variable {A B C D F R X Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

lemma rt_zero : rt (0 : Matrix A A ℂ) = 0 := rt_unique Matrix.PosSemidef.zero (by simp)

lemma fid_bdd (τ : Matrix (Z × C) (Z × C) ℂ) (hτ : τ.PosSemidef) :
    BddAbove {f | ∃ sigma : Matrix C C ℂ, IsDensityMatrix sigma ∧
      f = squaredFidelity τ (Matrix.kronecker (1 : Matrix Z Z ℂ) sigma)} := by
  have hc : ContinuousOn (fun σ : Matrix C C ℂ =>
      (rt (rt τ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * rt τ)).trace.re ^ 2) {σ | σ.PosSemidef ∧ σ.trace = 1} := by
    refine ContinuousOn.pow (cont_rt ?_ ?_) 2
    · have : Continuous fun σ : Matrix C C ℂ => (1 : Matrix Z Z ℂ) ⊗ₖ σ :=
        continuous_matrix fun i j => continuous_const.mul (continuous_id.matrix_elem i.2 j.2)
      exact ((continuous_const.matrix_mul this).matrix_mul continuous_const).continuousOn
    · intro σ hσ
      have := (Matrix.PosSemidef.one (n := Z) (R := ℂ)).kronecker hσ.1
      have h2 := this.mul_mul_conjTranspose_same (rt τ)
      rwa [(rt_psd τ).1] at h2
  obtain ⟨b, hb⟩ := isCompact_density.bddAbove_image hc
  refine ⟨b, ?_⟩
  rintro f ⟨σ, hσ, rfl⟩
  exact hb ⟨σ, hσ, rfl⟩

lemma fid_pos [Nonempty C] {τ : Matrix (Z × C) (Z × C) ℂ} (hτ : τ.PosSemidef) (h0 : τ ≠ 0) :
    0 < sSup {f | ∃ sigma : Matrix C C ℂ, IsDensityMatrix sigma ∧
      f = squaredFidelity τ (Matrix.kronecker (1 : Matrix Z Z ℂ) sigma)} := by
  have hn : (Fintype.card C : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set r : ℝ := ((Fintype.card C : ℕ) : ℝ)⁻¹ with hr
  have hr0 : 0 < r := by rw [hr]; have := Fintype.card_pos (α := C); positivity
  set σ : Matrix C C ℂ := (r : ℂ) • 1 with hσ
  have hσd : IsDensityMatrix σ := by
    refine ⟨smul_psd hr0.le Matrix.PosSemidef.one, ?_⟩
    rw [hσ, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hr]
    push_cast
    exact inv_mul_cancel₀ hn
  refine lt_of_lt_of_le ?_ (le_csSup (fid_bdd τ hτ) ⟨σ, hσd, rfl⟩)
  have hP : rt τ * Matrix.kronecker (1 : Matrix Z Z ℂ) σ * rt τ = (r : ℂ) • τ := by
    have : Matrix.kronecker (1 : Matrix Z Z ℂ) σ = (r : ℂ) • 1 := by
      rw [hσ]
      show (1 : Matrix Z Z ℂ) ⊗ₖ _ = _
      rw [Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, rt_sq hτ]
  show 0 < (rt (rt τ * _ * rt τ)).trace.re ^ 2
  rw [hP]
  refine pow_pos (lt_of_le_of_ne (psd_tr (rt_psd _)) ?_) 2
  intro h1
  have h2 := rt_psd ((r : ℂ) • τ)
  have h3 : (rt ((r : ℂ) • τ)).trace = 0 :=
    Complex.ext h1.symm (Complex.nonneg_iff.mp h2.trace_nonneg).2.symm
  have h4 := h2.trace_eq_zero_iff.mp h3
  have h5 := rt_sq (smul_psd hr0.le hτ)
  rw [h4, Matrix.mul_zero] at h5
  rcases smul_eq_zero.mp h5.symm with h6 | h6
  · exact hr0.ne' (by exact_mod_cast h6)
  · exact h0 h6

lemma unsm [Nonempty A] [Nonempty X] [Nonempty Z] [Nonempty B] [Nonempty C] [Nonempty R]
    {M : X → Matrix A A ℂ} {N : Z → Matrix A A ℂ} (hM : IsPOVM M) (hN : IsPOVM N)
    {τ : Matrix (Z × C) (Z × C) ℂ} (hτ : τ.PosSemidef)
    (L : Matrix (Z × C) (Z × (A × (B × R))) ℂ) (hL : (τ - L * Lᴴ).PosSemidef) :
    (incompatibilityBits M N : EReal) - conditionalMaxEntropy τ ≤
      conditionalMinEntropy (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)) *
        (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)))ᴴ) := by
  have hge := fun (s : ℝ) (hs0 : 0 ≤ s) h (η : ℝ) (hη : 0 < η) =>
    hmin_ge hM hN L (s := s) hs0 h hη
  set H := conditionalMinEntropy (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)) *
        (KK (fun x => rt (M x)) (swp (phi (fun z => rt (N z)) L)))ᴴ) with hH
  set q := incompatibilityBits M N with hq
  have hF0 : ∀ σ : Matrix C C ℂ, σ.PosSemidef → 
      0 ≤ (rt (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace.re ∧
      (rt (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace.re ≤
        (rt (rt τ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * rt τ)).trace.re := fun σ hσ =>
    ⟨psd_tr (rt_psd _), fid_ge hτ (Matrix.PosSemidef.one.kronecker hσ) L hL⟩
  by_cases h0 : τ = 0
  · have h1 := hge 0 le_rfl (by
      intro σ hσ _
      obtain ⟨h1, h2⟩ := hF0 σ hσ
      rw [h0, rt_zero, Matrix.mul_zero, rt_zero, Matrix.trace_zero, Complex.zero_re] at h2
      have : (rt (Lᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ σ) * L)).trace.re = 0 := le_antisymm h2 h1
      rw [this]; norm_num)
    have : H = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro y
      have h2 := h1 ((2:ℝ) ^ (q - (y + 1))) (by positivity)
      rw [zero_add, Real.logb_rpow (by norm_num) (by norm_num)] at h2
      refine lt_of_lt_of_le ?_ h2
      rw [EReal.coe_lt_coe_iff]; linarith
    rw [this]; exact le_top
  · have hsp := fid_pos hτ h0
    have hbd := fid_bdd τ hτ
    unfold conditionalMaxEntropy conditionalMaxEntropyValue
    rw [if_neg h0]
    set s := sSup {f | ∃ sigma : Matrix C C ℂ, IsDensityMatrix sigma ∧
      f = squaredFidelity τ (Matrix.kronecker (1 : Matrix Z Z ℂ) sigma)} with hs
    have h1 := hge s hsp.le (by
      intro σ hσ hσ1
      obtain ⟨h1, h2⟩ := hF0 σ hσ
      refine le_trans (pow_le_pow_left₀ h1 h2 2) (le_csSup hbd ⟨σ, ⟨hσ, hσ1⟩, rfl⟩))
    rw [← EReal.coe_sub]
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
    rw [EReal.coe_lt_coe_iff] at hr2
    have h3 : s < (2:ℝ) ^ (q - r) := by
      rw [← Real.logb_lt_iff_lt_rpow (by norm_num) hsp]; linarith
    have h4 := h1 ((2:ℝ) ^ (q - r) - s) (by linarith)
    rw [add_sub_cancel, Real.logb_rpow (by norm_num) (by norm_num), sub_sub_cancel] at h4
    exact absurd h4 (not_le.mpr hr1)

lemma KK_norm (V : Z → Matrix A A ℂ) (hV : ∀ z, (V z)ᴴ = V z) (hV1 : ∑ z, V z * V z = 1)
    (G H : Matrix A (D × F) ℂ) : ((KK V G)ᴴ * KK V H).trace = (Gᴴ * H).trace := by
  rw [KK_tr V hV, phi_KK V hV1]

lemma swp_tr (G H : Matrix A (C × (B × R)) ℂ) : ((swp G)ᴴ * swp H).trace = (Gᴴ * H).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, swp,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma phi_norm (V : Z → Matrix A A ℂ) (hV : ∀ z, (V z)ᴴ = V z) (hV1 : ∑ z, V z * V z = 1)
    (L : Matrix (Z × D) (Z × (A × F)) ℂ) :
    ((phi V L)ᴴ * phi V L).trace.re ≤ (Lᴴ * L).trace.re := by
  have h1 := KK_tr V hV L (phi V L)
  have h2 := KK_norm V hV hV1 (phi V L) (phi V L)
  have h3 := psd_tr (Matrix.posSemidef_conjTranspose_mul_self (L - KK V (phi V L)))
  have h4 : ((KK V (phi V L))ᴴ * L).trace.re = (Lᴴ * KK V (phi V L)).trace.re := by
    have : (KK V (phi V L))ᴴ * L = (Lᴴ * KK V (phi V L))ᴴ := by simp
    rw [this, Matrix.trace_conjTranspose]; simp
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, h2] at h3
  simp only [Complex.sub_re] at h3
  rw [h4, h1] at h3
  linarith

/-- key smoothing transfer -/
lemma transfer [Nonempty A] [Nonempty X] [Nonempty Z] [Nonempty B] [Nonempty C] [Nonempty R]
    {M : X → Matrix A A ℂ} {N : Z → Matrix A A ℂ} (hM : IsPOVM M) (hN : IsPOVM N)
    (G : Matrix A (C × (B × R)) ℂ) (hG : (Gᴴ * G).trace.re ≤ 1)
    {τ : Matrix (Z × C) (Z × C) ℂ} (hτ : IsSubnormalized τ) :
    ∃ τ' : Matrix (X × B) (X × B) ℂ, IsSubnormalized τ' ∧
      purifiedDistance τ' (KK (fun x => rt (M x)) (swp G) * (KK (fun x => rt (M x)) (swp G))ᴴ) ≤
        purifiedDistance τ (KK (fun z => rt (N z)) G * (KK (fun z => rt (N z)) G)ᴴ) ∧
      (incompatibilityBits M N : EReal) - conditionalMaxEntropy τ ≤ conditionalMinEntropy τ' := by
  have hWh : ∀ x, (rt (M x))ᴴ = rt (M x) := fun x => (rt_psd _).1
  have hVh : ∀ x, (rt (N x))ᴴ = rt (N x) := fun x => (rt_psd _).1
  have hW1 := povm_rt hM
  have hV1 := povm_rt hN
  set W := fun x => rt (M x) with hW
  set V := fun z => rt (N z) with hV
  set K := KK V G with hK
  obtain ⟨L, hL, hLt⟩ := uhl_hard hτ.1 K
  have hun := unsm hM hN hτ.1 L hL
  set P := KK W (swp (phi V L)) with hP
  set Q := KK W (swp G) with hQ
  have tP : (P * Pᴴ).trace.re = ((phi V L)ᴴ * phi V L).trace.re := by
    rw [Matrix.trace_mul_comm, hP, KK_norm W hWh hW1, swp_tr]
  have tQ : (Q * Qᴴ).trace.re = (Gᴴ * G).trace.re := by
    rw [Matrix.trace_mul_comm, hQ, KK_norm W hWh hW1, swp_tr]
  have tK : (K * Kᴴ).trace.re = (Gᴴ * G).trace.re := by
    rw [Matrix.trace_mul_comm, hK, KK_norm V hVh hV1]
  have tL : (Lᴴ * L).trace.re ≤ τ.trace.re := by
    have := psd_tr hL
    rw [Matrix.trace_sub, Matrix.trace_mul_comm] at this
    simp only [Complex.sub_re] at this; linarith
  have tPτ : (P * Pᴴ).trace.re ≤ τ.trace.re := by
    rw [tP]; exact (phi_norm V hVh hV1 L).trans tL
  have hfid : rootFidelity τ (K * Kᴴ) ≤ rootFidelity (P * Pᴴ) (Q * Qᴴ) := by
    have h1 := uhl_easy P Q
    have h2 : (Pᴴ * Q).trace = (Lᴴ * K).trace := by
      rw [hP, hQ, KK_norm W hWh hW1, swp_tr, hK, KK_tr V hVh]
    rw [h2, hLt] at h1
    exact h1
  refine ⟨P * Pᴴ, ⟨Matrix.posSemidef_self_mul_conjTranspose P, tPτ.trans hτ.2⟩, ?_, hun⟩
  unfold purifiedDistance generalizedFidelity
  have hf0 : 0 ≤ rootFidelity τ (K * Kᴴ) := psd_tr (rt_psd _)
  have hsq : Real.sqrt ((1 - τ.trace.re) * (1 - (K * Kᴴ).trace.re)) ≤
      Real.sqrt ((1 - (P * Pᴴ).trace.re) * (1 - (Q * Qᴴ).trace.re)) := by
    apply Real.sqrt_le_sqrt
    rw [tK, tQ]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  apply Real.sqrt_le_sqrt
  have h0 := Real.sqrt_nonneg ((1 - τ.trace.re) * (1 - (K * Kᴴ).trace.re))
  gcongr

lemma sub_swap (q : ℝ) (a b : EReal) (h : (q : EReal) - a ≤ b) : (q : EReal) - b ≤ a := by
  induction a with
  | bot => 
    have : (q : EReal) - ⊥ = ⊤ := by simp
    rw [this, top_le_iff] at h
    rw [h]; simp
  | top => exact le_top
  | coe a =>
    induction b with
    | bot => 
      rw [← EReal.coe_sub, le_bot_iff] at h
      exact absurd h (EReal.coe_ne_bot _)
    | top => simp
    | coe b =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h ⊢
      linarith

end UncAux
end

section
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MatrixOrder Kronecker

open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy conditionalMaxEntropyValue
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended purifiedDistance generalizedFidelity squaredFidelity)
open QAlgorithms.Papers.Independent.Dependency50.P35 (measured spectralPower)


open UncAux QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P24

namespace UncAux
lemma diag_eq {A X F : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    [Fintype F] [DecidableEq F] {M : X → Matrix A A ℂ} (hM : IsPOVM M) (rho : Matrix A A ℂ)
    (G : Matrix A (Unit × F) ℂ) (hG : G * Gᴴ = rho) :
    KK (fun x => rt (M x)) G * (KK (fun x => rt (M x)) G)ᴴ =
      Matrix.diagonal (fun x : X × Unit => (effectProb (M x.1) rho : ℂ)) := by
  ext ⟨x, u⟩ ⟨x', u'⟩
  rw [KK_self, Matrix.diagonal_apply]
  by_cases h : x = x'
  · subst h
    simp only [if_true]
    have h1 : ((rt (M x) * G) * (rt (M x) * G)ᴴ).trace = (M x * rho).trace := by
      have hWh : (rt (M x))ᴴ = rt (M x) := (rt_psd _).1
      rw [Matrix.conjTranspose_mul, hWh, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc G,
        hG, Matrix.mul_assoc, rt_sq (hM.1 x), Matrix.trace_mul_comm]
    have h2 := (Matrix.posSemidef_self_mul_conjTranspose (rt (M x) * G)).trace_nonneg
    have h3 : ((M x * rho).trace.re : ℂ) = (M x * rho).trace := by
      rw [h1] at h2
      exact Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp h2).2)
    unfold effectProb
    rw [h3, ← h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := rt (M x) * G),
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      and_true, if_true]
  · simp [h]
end UncAux
end

open scoped BigOperators ComplexConjugate Matrix ComplexOrder

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P24

open QAlgorithms.Papers.Independent.Information100.P67
  (IsSubnormalized conditionalMinEntropy conditionalMaxEntropy
   smoothConditionalMinEntropy smoothConditionalMaxEntropyExtended)

open QAlgorithms.Papers.Independent.Dependency50.P35 (measured)

open UncAux

theorem solution
    {A X Z : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (rho : Matrix A A ℂ) (hrho : IsSubnormalized rho)
    (M : X → Matrix A A ℂ) (N : Z → Matrix A A ℂ)
    (hM : IsPOVM M) (hN : IsPOVM N) :
    let rhoX : Matrix (X × Unit) (X × Unit) ℂ :=
      Matrix.diagonal (fun x => (effectProb (M x.1) rho : ℂ))
    let rhoZ : Matrix (Z × Unit) (Z × Unit) ℂ :=
      Matrix.diagonal (fun z => (effectProb (N z.1) rho : ℂ))
    conditionalMinEntropy rhoX ≥
      (incompatibilityBits M N : EReal) - conditionalMaxEntropy rhoZ := by
  intro rhoX rhoZ
  let G : Matrix A (Unit × (Unit × A)) ℂ := fun a q => rt rho a q.2.2
  have hrr : rt rho * (rt rho)ᴴ = rho := by rw [(rt_psd rho).1, rt_sq hrho.1]
  have hG : G * Gᴴ = rho := by
    conv_rhs => rw [← hrr]
    ext a a'
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Fintype.sum_prod_type, Fintype.sum_unique]
    rfl
  have hG' : swp G * (swp G)ᴴ = rho := hG
  have hZ := diag_eq hN rho G hG
  have hX := diag_eq hM rho (swp G) hG'
  have h := unsm hM hN (Matrix.posSemidef_self_mul_conjTranspose (KK (fun z => rt (N z)) G))
    (KK (fun z => rt (N z)) G) (by rw [sub_self]; exact Matrix.PosSemidef.zero)
  rw [phi_KK _ (povm_rt hN), hZ, hX] at h
  exact h

end
