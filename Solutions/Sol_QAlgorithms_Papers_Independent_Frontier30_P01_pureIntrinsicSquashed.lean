import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P01

open scoped Matrix ComplexConjugate ComplexOrder Pointwise

namespace Fa11H

open QAlgorithms Matrix

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Gen
variable {R E F : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

theorem kraus_out {κ : Type*} [Fintype κ] (K : κ → Matrix F E ℂ)
    (ψ : EuclideanSpace ℂ (R × E)) (p q : R × F) :
    idTensorSuperop (krausApply K) (pureDensity ψ) p q =
      ∑ c, (∑ k, K c p.2 k * ψ (p.1, k)) * conj (∑ k, K c q.2 k * ψ (q.1, k)) := by
  simp only [idTensorSuperop, krausApply, pureDensity, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, RCLike.star_def]
  ring

theorem isChannel_of_kraus {κ : Type*} [Fintype κ] (K : κ → Matrix F E ℂ)
    (hK : ∑ c, (K c)ᴴ * K c = 1) : IsChannel (krausApply K) := by
  classical
  let eqv := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun i => K (eqv.symm i), ?_, fun ρ => ?_⟩
  · unfold IsKrausFamily
    rw [← hK]
    exact Equiv.sum_comp eqv.symm (fun c => (K c)ᴴ * K c)
  · unfold krausApply
    exact (Equiv.sum_comp eqv.symm (fun c => K c * ρ * (K c)ᴴ)).symm

theorem ext_of_channel {Λ : Superop E F} (hΛ : IsChannel Λ) (ψ : EuclideanSpace ℂ (R × E))
    (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (idTensorSuperop Λ (pureDensity ψ)) ∧
      traceRight (idTensorSuperop Λ (pureDensity ψ)) = traceRight (pureDensity ψ) := by
  obtain ⟨m, K, hK, hΛK⟩ := hΛ
  have hΛ' : Λ = krausApply K := funext hΛK
  subst hΛ'
  have hK0 : ∑ j, (K j)ᴴ * K j = 1 := hK
  have hK' : ∀ k' k : E, ∑ c, ∑ g, conj (K c g k') * K c g k = if k' = k then 1 else 0 := by
    intro k' k
    have := congrFun (congrFun hK0 k') k
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply] using this
  have hT : traceRight (idTensorSuperop (krausApply K) (pureDensity ψ)) =
      traceRight (pureDensity ψ) := by
    ext x y
    simp only [traceRight, Matrix.of_apply, kraus_out]
    have hexp : ∀ g c, (∑ k, K c g k * ψ (x, k)) * conj (∑ k, K c g k * ψ (y, k)) =
        ∑ k, ∑ k', ψ (x, k) * conj (ψ (y, k')) * (conj (K c g k') * K c g k) := by
      intro g c
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
      simp only [map_mul]; ring
    simp only [hexp]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, c]; rw [Finset.sum_comm]
    conv_lhs => enter [2, c, 2, k]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hK', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true, pureDensity, Matrix.of_apply]
  refine ⟨⟨?_, ?_⟩, hT⟩
  · have hS : idTensorSuperop (krausApply K) (pureDensity ψ) =
        ∑ c, pureDensity (WithLp.toLp 2 (fun p : R × F => ∑ k, K c p.2 k * ψ (p.1, k)) :
          EuclideanSpace ℂ (R × F)) := by
      ext p q
      rw [kraus_out]
      simp [Matrix.sum_apply, pureDensity]
    rw [hS]
    exact Matrix.posSemidef_sum _ fun c _ => pureDensity_posSemidef _
  · have h1 : (idTensorSuperop (krausApply K) (pureDensity ψ)).trace =
        (traceRight (idTensorSuperop (krausApply K) (pureDensity ψ))).trace := by
      simp [Matrix.trace, traceRight, Fintype.sum_prod_type]
    rw [h1, hT]
    have h2 : (traceRight (pureDensity ψ)).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Matrix.trace, traceRight, pureDensity, Fintype.sum_prod_type, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [h2, hψ]; simp

end Gen

section Pinv
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conj_mul_conj (U : Matrix n n ℂ) (hU : star U * U = 1) (d₁ d₂ : n → ℂ) :
    U * diagonal d₁ * star U * (U * diagonal d₂ * star U) =
      U * diagonal (fun i => d₁ i * d₂ i) * star U := by
  calc U * diagonal d₁ * star U * (U * diagonal d₂ * star U)
      = U * diagonal d₁ * (star U * U) * diagonal d₂ * star U := by simp only [mul_assoc]
    _ = U * diagonal (fun i => d₁ i * d₂ i) * star U := by
        rw [hU, mul_one, mul_assoc U (diagonal d₁), diagonal_mul_diagonal]

theorem pinv_of_spec (A U : Matrix n n ℂ) (hU : star U * U = 1) (l : n → ℝ)
    (hA : A = U * diagonal (fun i => (l i : ℂ)) * star U) :
    ∃ P : Matrix n n ℂ, Pᴴ = P ∧ A * P * A = A ∧ P * A * P = P := by
  subst hA
  have hd1 : ∀ i, (l i : ℂ) * (((l i)⁻¹ : ℝ) : ℂ) * (l i : ℂ) = (l i : ℂ) := by
    intro i
    by_cases h : l i = 0
    · simp [h]
    · have h' : (l i : ℂ) ≠ 0 := by exact_mod_cast h
      rw [Complex.ofReal_inv]; field_simp
  have hd2 : ∀ i, (((l i)⁻¹ : ℝ) : ℂ) * (l i : ℂ) * (((l i)⁻¹ : ℝ) : ℂ) =
      (((l i)⁻¹ : ℝ) : ℂ) := by
    intro i
    by_cases h : l i = 0
    · simp [h]
    · have h' : (l i : ℂ) ≠ 0 := by exact_mod_cast h
      rw [Complex.ofReal_inv]; field_simp
  refine ⟨U * diagonal (fun i => (((l i)⁻¹ : ℝ) : ℂ)) * star U, ?_, ?_, ?_⟩
  · have hd : star (fun i => (((l i)⁻¹ : ℝ) : ℂ)) = fun i => (((l i)⁻¹ : ℝ) : ℂ) := by
      funext i; simp
    rw [← Matrix.star_eq_conjTranspose]
    simp only [star_mul, star_star, Matrix.star_eq_conjTranspose (diagonal _),
      Matrix.diagonal_conjTranspose, hd, mul_assoc]
  · rw [conj_mul_conj U hU, conj_mul_conj U hU]
    simp only [hd1]
  · rw [conj_mul_conj U hU, conj_mul_conj U hU]
    simp only [hd2]

theorem exists_pinv {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∃ P : Matrix n n ℂ, Pᴴ = P ∧ A * P * A = A ∧ P * A * P = P := by
  refine pinv_of_spec A (hA.eigenvectorUnitary : Matrix n n ℂ)
    (Unitary.coe_star_mul_self _) hA.eigenvalues ?_
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem pinv_absorb {A P : Matrix n n ℂ} (h1 : A * P * A = A) {m : Type*} [Fintype m]
    (Y : Matrix n m ℂ) (hY : Y * Yᴴ = A) : A * P * Y = Y := by
  have hV : (Y - A * P * Y) * (Y - A * P * Y)ᴴ = 0 := by
    have : Y - A * P * Y = (1 - A * P) * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
    rw [this, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (1 - A * P) Y, hY,
      Matrix.sub_mul, Matrix.one_mul, h1, sub_self, Matrix.zero_mul]
  have := Matrix.self_mul_conjTranspose_eq_zero.mp hV
  exact (sub_eq_zero.mp this).symm

theorem spec_entry {A : Matrix n n ℂ} (hA : A.IsHermitian) (i j : n) :
    A i j = ∑ m, (hA.eigenvectorUnitary : Matrix n n ℂ) i m * (hA.eigenvalues m : ℂ) *
      conj ((hA.eigenvectorUnitary : Matrix n n ℂ) j m) := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply]
  simp

end Pinv

section Uhl
variable {R E F : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

theorem channel_of_ext (ψ : EuclideanSpace ℂ (R × E)) (g0 : F)
    (S : Matrix (R × F) (R × F) ℂ) (hS : S.PosSemidef)
    (hT : traceRight S = traceRight (pureDensity ψ)) :
    ∃ Λ : Superop E F, IsChannel Λ ∧ idTensorSuperop Λ (pureDensity ψ) = S := by
  obtain ⟨M, hMe⟩ : ∃ M : Matrix R E ℂ, ∀ x k, M x k = ψ (x, k) :=
    ⟨Matrix.of fun x k => ψ (x, k), fun _ _ => rfl⟩
  have hρ : M * Mᴴ = traceRight (pureDensity ψ) := by
    ext x y; simp [hMe, Matrix.mul_apply, traceRight, pureDensity]
  obtain ⟨W, hSW⟩ : ∃ W : Matrix R ((R × F) × F) ℂ, ∀ x g y g',
      S (x, g) (y, g') = ∑ m, W x (m, g) * conj (W y (m, g')) := by
    have hSH : S.IsHermitian := hS.isHermitian
    have hμ : ∀ i, 0 ≤ hSH.eigenvalues i := fun i => hS.eigenvalues_nonneg i
    have hspec := spec_entry hSH
    refine ⟨Matrix.of fun x c => (hSH.eigenvectorUnitary : Matrix _ _ ℂ) (x, c.2) c.1 *
      (Real.sqrt (hSH.eigenvalues c.1) : ℂ), fun x g y g' => ?_⟩
    rw [hspec]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.of_apply, map_mul, Complex.conj_ofReal]
    have : (Real.sqrt (hSH.eigenvalues m) : ℂ) * (Real.sqrt (hSH.eigenvalues m) : ℂ) =
        (hSH.eigenvalues m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ m)]
    rw [← this]; ring
  have hWW : W * Wᴴ = M * Mᴴ := by
    rw [hρ, ← hT]
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [traceRight, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hSW]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Matrix.conjTranspose_apply]
  obtain ⟨Pp, hPpH, h1, h2⟩ := exists_pinv (isHermitian_mul_conjTranspose_self M)
  have hPW : M * Mᴴ * Pp * W = W := pinv_absorb h1 W hWW
  have hPM : M * Mᴴ * Pp * M = M := pinv_absorb h1 M rfl
  obtain ⟨G, hMG, hGG⟩ : ∃ G : Matrix E ((R × F) × F) ℂ, M * G = W ∧ G * Gᴴ = Mᴴ * Pp * M := by
    refine ⟨Mᴴ * Pp * W, ?_, ?_⟩
    · simp only [← Matrix.mul_assoc]; exact hPW
    · calc Mᴴ * Pp * W * (Mᴴ * Pp * W)ᴴ = Mᴴ * (Pp * (W * Wᴴ) * Pp) * M := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPpH,
              Matrix.mul_assoc]
        _ = Mᴴ * Pp * M := by rw [hWW, h2]
  obtain ⟨Q, hQ1, hQQ, hMQ⟩ : ∃ Q : Matrix E E ℂ,
      Mᴴ * Pp * M + Q = 1 ∧ Q * Qᴴ = Q ∧ M * Q = 0 := by
    have hPH : (Mᴴ * Pp * M)ᴴ = Mᴴ * Pp * M := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPpH,
        Matrix.mul_assoc]
    have hPP : Mᴴ * Pp * M * (Mᴴ * Pp * M) = Mᴴ * Pp * M := by
      calc Mᴴ * Pp * M * (Mᴴ * Pp * M) = Mᴴ * (Pp * (M * Mᴴ) * Pp) * M := by
            simp only [Matrix.mul_assoc]
        _ = Mᴴ * Pp * M := by rw [h2]
    refine ⟨1 - Mᴴ * Pp * M, by abel, ?_, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hPP]
      abel
    · rw [Matrix.mul_sub, Matrix.mul_one]
      have : M * (Mᴴ * Pp * M) = M * Mᴴ * Pp * M := by simp only [Matrix.mul_assoc]
      rw [this, hPM, sub_self]
  obtain ⟨K, hKl, hKr⟩ : ∃ K : ((R × F) ⊕ E) → Matrix F E ℂ,
      (∀ m g k, K (Sum.inl m) g k = G k (m, g)) ∧
      (∀ l g k, K (Sum.inr l) g k = if g = g0 then Q k l else 0) :=
    ⟨fun c => Sum.elim (fun m => Matrix.of fun g k => G k (m, g))
      (fun l => Matrix.of fun g k => if g = g0 then Q k l else 0) c,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hK : ∑ c, (K c)ᴴ * K c = 1 := by
    ext k k'
    rw [Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    have e1 : ∑ m : R × F, ((K (Sum.inl m))ᴴ * K (Sum.inl m)) k k' =
        (Mᴴ * Pp * M) k' k := by
      calc ∑ m : R × F, ((K (Sum.inl m))ᴴ * K (Sum.inl m)) k k'
          = ∑ m : R × F, ∑ g : F, G k' (m, g) * conj (G k (m, g)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [hKl, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
            refine Finset.sum_congr rfl fun g _ => ?_
            ring
        _ = ∑ c, G k' c * conj (G k c) :=
            (Fintype.sum_prod_type (fun c => G k' c * conj (G k c))).symm
        _ = (G * Gᴴ) k' k := by simp [Matrix.mul_apply]
        _ = (Mᴴ * Pp * M) k' k := by rw [hGG]
    have e2 : ∑ l : E, ((K (Sum.inr l))ᴴ * K (Sum.inr l)) k k' = Q k' k := by
      calc ∑ l : E, ((K (Sum.inr l))ᴴ * K (Sum.inr l)) k k'
          = ∑ l : E, Q k' l * conj (Q k l) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [hKr, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_eq_single g0 (fun g _ hg => by simp [hg]) (by simp)]
            simp [mul_comm]
        _ = (Q * Qᴴ) k' k := by simp [Matrix.mul_apply]
        _ = Q k' k := by rw [hQQ]
    rw [e1, e2, ← Matrix.add_apply, hQ1]
    rcases eq_or_ne k k' with h | h
    · subst h; simp
    · simp [Matrix.one_apply, h, h.symm]
  have hout : idTensorSuperop (krausApply K) (pureDensity ψ) = S := by
    ext ⟨x, g⟩ ⟨y, g'⟩
    rw [kraus_out, Fintype.sum_sum_type]
    dsimp only
    have hA : ∀ m g x, ∑ k, K (Sum.inl m) g k * ψ (x, k) = W x (m, g) := by
      intro m g x
      rw [← hMG]
      simp only [hKl, Matrix.mul_apply, hMe]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hB : ∀ l g x, ∑ k, K (Sum.inr l) g k * ψ (x, k) = 0 := by
      intro l g x
      have := congrFun (congrFun hMQ x) l
      simp only [Matrix.mul_apply, hMe, Matrix.zero_apply] at this
      simp only [hKr]
      by_cases hg : g = g0
      · subst hg
        simpa [mul_comm] using this
      · simp [hg]
    simp only [hA, hB, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hSW]
  exact ⟨krausApply K, isChannel_of_kraus K hK, hout⟩

end Uhl

end

end Fa11H

open QAlgorithms QAlgorithms.Papers.Independent QAlgorithms.Papers.Independent.Frontier30.P01

theorem solution {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (psi : EuclideanSpace ℂ ((Fin a × Fin b) × Fin e)) (hpsi : ‖psi‖ = 1) :
    2 * Dependency50.P19.squashed (traceRight (pureDensity psi)) =
      intrinsic (pureDensity psi) := by
  unfold Dependency50.P19.squashed intrinsic intrinsicValues
  have hset : {x : ℝ | ∃ e' : ℕ, 0 < e' ∧
      ∃ S : Matrix ((Fin a × Fin b) × Fin e') ((Fin a × Fin b) × Fin e') ℂ,
        IsDensityMatrix S ∧ traceRight S = traceRight (pureDensity psi) ∧
          x = Dependency50.P19.conditionalMutual S / 2} =
      (1/2 : ℝ) • {x | ∃ f : ℕ, 0 < f ∧ ∃ channel : Superop (Fin e) (Fin f),
        IsChannel channel ∧ x = Dependency50.P19.conditionalMutual
          (idTensorSuperop (R := Fin a × Fin b) channel (pureDensity psi))} := by
    ext x
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨e', he', S, hSd, hSt, rfl⟩
      obtain ⟨Λ, hΛ, hout⟩ := Fa11H.channel_of_ext psi ⟨0, he'⟩ S hSd.1 hSt
      refine ⟨Dependency50.P19.conditionalMutual S, ⟨e', he', Λ, hΛ, by rw [hout]⟩, ?_⟩
      simp [smul_eq_mul]; ring
    · rintro ⟨y, ⟨f, hf, Λ, hΛ, rfl⟩, rfl⟩
      obtain ⟨hd, ht⟩ := Fa11H.ext_of_channel hΛ psi hpsi
      exact ⟨f, hf, _, hd, ht, by simp [smul_eq_mul]; ring⟩
  rw [hset, Real.sInf_smul_of_nonneg (by norm_num)]
  simp [smul_eq_mul]
