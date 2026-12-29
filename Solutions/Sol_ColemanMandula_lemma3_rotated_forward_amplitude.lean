import Definitions.Def_ColemanMandula_Scattering

open Matrix
open scoped Kronecker

namespace Gb12Aux3
open ColemanMandula

set_option backward.isDefEq.respectTransparency false in
lemma exp_cont (X : Matrix (Fin 4) (Fin 4) ℝ) : Continuous (fun θ : ℝ => lorentzExp X θ) := by
  unfold lorentzExp
  open scoped Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

set_option backward.isDefEq.respectTransparency false in
lemma semiconj_exp (C A B : Matrix (Fin 4) (Fin 4) ℝ) (h : SemiconjBy C A B) :
    SemiconjBy C (NormedSpace.exp A) (NormedSpace.exp B) := by
  open scoped Norms.Operator in
  exact h.exp_right

lemma exp_fix (X : Matrix (Fin 4) (Fin 4) ℝ) (w : FourVec) (hw : X *ᵥ w = 0) (θ : ℝ) :
    lorentzExp X θ *ᵥ w = w := by
  set C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i _ => w i with hC
  have hXC : X * C = 0 := by
    ext i j
    have := congrFun hw i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp [hC, Matrix.mul_apply, this]
  have hs : SemiconjBy C 0 (θ • X) := by
    unfold SemiconjBy
    rw [Matrix.mul_zero, Matrix.smul_mul, hXC, smul_zero]
  have h2 := semiconj_exp C 0 (θ • X) hs
  unfold SemiconjBy at h2
  rw [NormedSpace.exp_zero, Matrix.mul_one] at h2
  funext i
  have := congrFun (congrFun h2 i) 0
  simp only [hC, Matrix.mul_apply, Matrix.of_apply] at this
  simp only [mulVec, dotProduct, lorentzExp]
  exact this.symm

lemma eta_mul_eta : eta * eta = 1 := by
  unfold eta
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

lemma eta_transpose : etaᵀ = eta := by
  unfold eta; exact diagonal_transpose _

lemma eta_inv : eta⁻¹ = eta := Matrix.inv_eq_left_inv eta_mul_eta

lemma eta_isUnit : IsUnit eta := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  have := congrArg Matrix.det eta_mul_eta
  rw [det_mul, det_one] at this
  refine isUnit_iff_ne_zero.mpr ?_
  intro h0; rw [h0, zero_mul] at this; exact zero_ne_one this

lemma exp_lorentz (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsLorentzGen X) (θ : ℝ) :
    (lorentzExp X θ)ᵀ * eta * lorentzExp X θ = eta := by
  unfold lorentzExp
  set A := θ • X with hA
  have hXt : Xᵀ = eta * (-X) * eta := by
    have h1 : Xᵀ * eta = -(eta * X) := eq_neg_of_add_eq_zero_left hX
    calc Xᵀ = Xᵀ * eta * eta := by rw [Matrix.mul_assoc, eta_mul_eta, Matrix.mul_one]
      _ = eta * (-X) * eta := by rw [h1, Matrix.mul_neg, Matrix.neg_mul]
  have hAt : Aᵀ = eta * (-A) * eta⁻¹ := by
    rw [eta_inv, hA, transpose_smul, hXt]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]
  rw [← Matrix.exp_transpose, hAt, Matrix.exp_conj _ _ eta_isUnit, Matrix.exp_neg, eta_inv]
  have hu : IsUnit (NormedSpace.exp A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)
  calc eta * (NormedSpace.exp A)⁻¹ * eta * eta * NormedSpace.exp A
      = eta * ((NormedSpace.exp A)⁻¹ * (eta * eta) * NormedSpace.exp A) := by
        simp only [Matrix.mul_assoc]
    _ = eta := by rw [eta_mul_eta, Matrix.mul_one, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

lemma mdot_eq (x y : FourVec) : mdot x y = x ⬝ᵥ (eta *ᵥ y) := by
  simp [mdot, eta, dotProduct, Fin.sum_univ_four, mulVec_diagonal]
  ring

lemma mdot_preserve (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h : Λᵀ * eta * Λ = eta) (x y : FourVec) :
    mdot (Λ *ᵥ x) (Λ *ᵥ y) = mdot x y := by
  rw [mdot_eq, mdot_eq, ← vecMul_transpose Λ x, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, h]



lemma lorentz_one : IsLorentz (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨by simp, by simp, by simp⟩

lemma lexp_zero (X : Matrix (Fin 4) (Fin 4) ℝ) : lorentzExp X 0 = 1 := by
  unfold lorentzExp; rw [zero_smul, NormedSpace.exp_zero]

lemma det_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h : Λᵀ * eta * Λ = eta) : Λ.det ^ 2 = 1 := by
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose] at h1
  have hη : eta.det ≠ 0 := by
    have := congrArg Matrix.det eta_mul_eta
    rw [det_mul, det_one] at this
    intro h0; rw [h0, zero_mul] at this; exact zero_ne_one this
  have : (Λ.det ^ 2 - 1) * eta.det = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h2 | h2
  · linarith
  · exact absurd h2 hη

lemma eventually_lorentz (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsLorentzGen X) :
    ∀ᶠ θ in nhds (0 : ℝ), IsLorentz (lorentzExp X θ) := by
  have hc := exp_cont X
  have hdet : ContinuousAt (fun θ => (lorentzExp X θ).det) 0 := (hc.matrix_det).continuousAt
  have h00 : ContinuousAt (fun θ => lorentzExp X θ 0 0) 0 := (hc.matrix_elem 0 0).continuousAt
  have e1 : ∀ᶠ θ in nhds (0 : ℝ), 0 < (lorentzExp X θ).det :=
    hdet.eventually (lt_mem_nhds (by show 0 < (lorentzExp X 0).det; rw [lexp_zero]; simp))
  have e2 : ∀ᶠ θ in nhds (0 : ℝ), 0 < lorentzExp X θ 0 0 :=
    h00.eventually (lt_mem_nhds (by show 0 < lorentzExp X 0 0 0; rw [lexp_zero]; simp))
  filter_upwards [e1, e2] with θ h1 h2
  refine ⟨exp_lorentz X hX θ, ?_, h2⟩
  have := det_sq _ (exp_lorentz X hX θ)
  nlinarith

lemma kron_contAt {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2] {f : ℝ → Matrix ι1 ι1 ℂ}
    {g : ℝ → Matrix ι2 ι2 ℂ} {x : ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun θ => f θ ⊗ₖ g θ) x := by
  have hc : Continuous (fun z : Matrix ι1 ι1 ℂ × Matrix ι2 ι2 ℂ => z.1 ⊗ₖ z.2) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [kroneckerMap_apply]
    exact (continuous_fst.matrix_elem a.1 b.1).mul (continuous_snd.matrix_elem a.2 b.2)
  exact hc.continuousAt.comp (hf.prodMk hg)

end Gb12Aux3

open ColemanMandula Gb12Aux3 in
theorem solution (D : ScatteringData) (hana : D.ElasticAnalytic)
    (hscat : D.ScatteringOccurs) (k l : D.Shell) (p q : FourVec) (hpq : D.GoodPair k l p q)
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsLorentzGen X) (hXP : X *ᵥ (p + q) = 0) :
    ∃ θ₀ > 0, ∀ θ ∈ Set.Icc 0 θ₀, ∀ v : Fin (D.mult k) × Fin (D.mult l) → ℂ, v ≠ 0 →
      star ((D.wigner k (lorentzExp X θ) p ⊗ₖ D.wigner l (lorentzExp X θ) q) *ᵥ v) ⬝ᵥ
        (D.T k l k l p q (lorentzExp X θ *ᵥ p) (lorentzExp X θ *ᵥ q) *ᵥ v) ≠ 0 := by
  obtain ⟨hp, hq, hnull, hthr⟩ := hpq
  have hΛc : Continuous (lorentzExp X) := exp_cont X
  have hΛ0 : lorentzExp X 0 = 1 := lexp_zero X
  have hfix : ∀ θ, lorentzExp X θ *ᵥ p + lorentzExp X θ *ᵥ q = p + q := fun θ => by
    rw [← mulVec_add]; exact exp_fix X _ hXP θ
  have hsub' : ∀ θ, p + q - lorentzExp X θ *ᵥ p = lorentzExp X θ *ᵥ q := fun θ => by
    rw [← hfix θ]; abel
  have hLor := eventually_lorentz X hX
  have hpθ : ∀ᶠ θ in nhds (0 : ℝ), lorentzExp X θ *ᵥ p ∈ massShell (D.mass k) := by
    have hc : ContinuousAt (fun θ => (lorentzExp X θ *ᵥ p) 0) 0 :=
      ((continuous_apply 0).comp (hΛc.matrix_mulVec continuous_const)).continuousAt
    have h0 : 0 < (lorentzExp X 0 *ᵥ p) 0 := by rw [hΛ0, one_mulVec]; exact hp.2
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with θ hθ
    exact ⟨by rw [mdot_preserve _ (exp_lorentz X hX θ)]; exact hp.1, hθ⟩
  have hqθ : ∀ᶠ θ in nhds (0 : ℝ), lorentzExp X θ *ᵥ q ∈ massShell (D.mass l) := by
    have hc : ContinuousAt (fun θ => (lorentzExp X θ *ᵥ q) 0) 0 :=
      ((continuous_apply 0).comp (hΛc.matrix_mulVec continuous_const)).continuousAt
    have h0 : 0 < (lorentzExp X 0 *ᵥ q) 0 := by rw [hΛ0, one_mulVec]; exact hq.2
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with θ hθ
    exact ⟨by rw [mdot_preserve _ (exp_lorentz X hX θ)]; exact hq.1, hθ⟩
  obtain ⟨U, _hUo, hsub, F, hF, hFT⟩ := hana k l
  have hreg : ∀ θ, lorentzExp X θ *ᵥ p ∈ massShell (D.mass k) →
      lorentzExp X θ *ᵥ q ∈ massShell (D.mass l) →
      (p, q, lorentzExp X θ *ᵥ p) ∈ D.elasticRegion k l := fun θ h1 h2 =>
    ⟨hp, hq, h1, by show p + q - lorentzExp X θ *ᵥ p ∈ _; rw [hsub' θ]; exact h2, hthr⟩
  have hTeq : ∀ᶠ θ in nhds (0 : ℝ),
      F (p, q, lorentzExp X θ *ᵥ p) = D.T k l k l p q (lorentzExp X θ *ᵥ p) (lorentzExp X θ *ᵥ q) := by
    filter_upwards [hpθ, hqθ] with θ h1 h2
    have := hFT _ (hreg θ h1 h2)
    simp only [hsub' θ] at this
    exact this.symm
  have hMc : ContinuousAt
      (fun θ => D.T k l k l p q (lorentzExp X θ *ᵥ p) (lorentzExp X θ *ᵥ q)) 0 := by
    have hF0 : AnalyticAt ℝ F (p, q, lorentzExp X 0 *ᵥ p) := by
      apply hF _ (hsub _)
      rw [hΛ0, one_mulVec]
      exact hreg 0 (by rw [hΛ0, one_mulVec]; exact hp) (by rw [hΛ0, one_mulVec]; exact hq) |>
        fun h => by rwa [hΛ0, one_mulVec] at h
    have : ContinuousAt (fun θ => F (p, q, lorentzExp X θ *ᵥ p)) 0 :=
      hF0.continuousAt.comp (f := fun θ => (p, q, lorentzExp X θ *ᵥ p))
        (Continuous.continuousAt (continuous_const.prodMk (continuous_const.prodMk
          (hΛc.matrix_mulVec continuous_const))))
    exact this.congr hTeq
  have hW : ∀ (k : D.Shell) (p : FourVec), p ∈ massShell (D.mass k) →
      ContinuousAt (fun θ => D.wigner k (lorentzExp X θ) p) 0 := by
    intro k p hp
    have hcw := D.wigner_continuous k (lorentzExp X 0, p) ⟨by rw [hΛ0]; exact lorentz_one, hp⟩
    have ht : Filter.Tendsto (fun θ => (lorentzExp X θ, p)) (nhds 0)
        (nhdsWithin (lorentzExp X 0, p) ({Λ | IsLorentz Λ} ×ˢ massShell (D.mass k))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hΛc.prodMk continuous_const).tendsto 0, ?_⟩
      filter_upwards [hLor] with θ h
      exact ⟨h, hp⟩
    exact hcw.tendsto.comp ht
  have hAc := kron_contAt (hW k p hp) (hW l q hq)
  set ι := Fin (D.mult k) × Fin (D.mult l)
  let A : ℝ → Matrix ι ι ℂ := fun θ =>
    D.wigner k (lorentzExp X θ) p ⊗ₖ D.wigner l (lorentzExp X θ) q
  let M : ℝ → Matrix ι ι ℂ := fun θ =>
    D.T k l k l p q (lorentzExp X θ *ᵥ p) (lorentzExp X θ *ᵥ q)
  let Φ : Matrix ι ι ℂ × Matrix ι ι ℂ × (ι → ℂ) → ℂ := fun z =>
    star (z.1 *ᵥ z.2.2) ⬝ᵥ (z.2.1 *ᵥ z.2.2)
  have hΦ : Continuous Φ := by
    apply Continuous.dotProduct
    · exact (continuous_fst.matrix_mulVec (continuous_snd.comp continuous_snd)).star
    · exact (continuous_fst.comp continuous_snd).matrix_mulVec (continuous_snd.comp continuous_snd)
  let G : ℝ → (ι → ℂ) → ℂ := fun θ v => Φ (A θ, M θ, v)
  have hGc : ∀ v, ContinuousAt (fun z : ℝ × (ι → ℂ) => G z.1 z.2) (0, v) := by
    intro v
    have h1 : ContinuousAt (fun z : ℝ × (ι → ℂ) => A z.1) (0, v) :=
      ContinuousAt.comp_of_eq (g := A) (f := Prod.fst) hAc continuousAt_fst rfl
    have h2 : ContinuousAt (fun z : ℝ × (ι → ℂ) => M z.1) (0, v) :=
      ContinuousAt.comp_of_eq (g := M) (f := Prod.fst) hMc continuousAt_fst rfl
    have : ContinuousAt (fun z : ℝ × (ι → ℂ) => (A z.1, M z.1, z.2)) (0, v) :=
      h1.prodMk (h2.prodMk continuousAt_snd)
    exact hΦ.continuousAt.comp (f := fun z : ℝ × (ι → ℂ) => (A z.1, M z.1, z.2)) this
  have hG0 : ∀ v : ι → ℂ, v ≠ 0 → G 0 v ≠ 0 := by
    intro v hv
    simp only [G, Φ, A, M, hΛ0, one_mulVec, D.wigner_one k p hp, D.wigner_one l q hq,
      one_kronecker_one]
    exact hscat k l p q hp hq hnull v hv
  have hK : IsCompact (Metric.sphere (0 : ι → ℂ) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ θ in nhds (0 : ℝ), ∀ v ∈ Metric.sphere (0 : ι → ℂ) 1, G θ v ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by
      intro h; rw [h] at hv; simp at hv
    exact (hGc v).eventually_ne (hG0 v hv0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, fun θ hθ v hv => ?_⟩
  have hθε : dist θ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]; linarith [hθ.2]
  intro h0
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hvn), inv_mul_cancel₀ hvn.ne']
  apply hball hθε _ hu
  simp only [G, Φ, A, M, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  rw [h0]; simp
