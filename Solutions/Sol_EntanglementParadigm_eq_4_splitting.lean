import Definitions.Def_EntanglementParadigm_IsSideInformation
import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Intakenext100.P75 (conditionedLastCMIBits discardReference)
open QAlgorithms.Papers.Independent.Dependency50.P19 (conditionalMutual)
open scoped Matrix ComplexConjugate ComplexOrder

namespace Fb1Aux

lemma vn_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m m ℂ) (e : n ≃ m) :
    vnEntropy (X.submatrix e e) = vnEntropy X := by
  unfold vnEntropy
  congr 1
  by_cases hX : IsSelfAdjoint X
  · let φ : Matrix m m ℂ →⋆ₐ[ℂ] Matrix n n ℂ :=
      { (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom with
        map_star' := fun M => by
          simp [Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_submatrix] }
    have hφX : ∀ M, φ M = M.submatrix e e := by
      intro M
      rfl
    have hφ : Continuous φ := by
      have : (φ : Matrix m m ℂ → Matrix n n ℂ) = fun M => M.submatrix e e := funext hφX
      rw [this]
      exact continuous_id.matrix_submatrix _ _
    have hXs : IsSelfAdjoint (X.submatrix e e) := by
      rw [← hφX]; exact hX.map φ
    have h := StarAlgHom.map_cfc φ (fun x : ℝ => x * Real.logb 2 x) X
      ((Matrix.finite_real_spectrum (A := X)).continuousOn _) hφ hX (by rw [hφX]; exact hXs)
    rw [hφX, hφX] at h
    rw [← h]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact congrArg Complex.re (Equiv.sum_comp e (fun i => (cfc (fun x : ℝ => x * Real.logb 2 x) X) i i))
  · have hX' : ¬ IsSelfAdjoint (X.submatrix e e) := by
      intro h; apply hX
      have h2 : (X.submatrix e e).submatrix e.symm e.symm = X := by
        ext i j; simp
      rw [← h2]
      rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose] at h ⊢
      rw [Matrix.conjTranspose_submatrix, h]
    rw [cfc_apply_of_not_predicate _ hX, cfc_apply_of_not_predicate _ hX']
    simp

section pinv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def pinv (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc (fun x : ℝ => x⁻¹) ρ

lemma pinv_herm (ρ : Matrix ι ι ℂ) : (pinv ρ)ᴴ = pinv ρ := by
  have : IsSelfAdjoint (pinv ρ) := cfc_predicate _ _
  exact this

lemma mul_pinv_mul {ρ : Matrix ι ι ℂ} (hρ : IsSelfAdjoint ρ) : ρ * pinv ρ * ρ = ρ := by
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ ρ) := fun f =>
    (Matrix.finite_real_spectrum (A := ρ)).continuousOn f
  have h1 : cfc (fun x : ℝ => x * x⁻¹ * x) ρ = ρ := by
    have : (fun x : ℝ => x * x⁻¹ * x) = fun x => x := by
      funext x; by_cases hx : x = 0 <;> simp [hx]
    rw [this, cfc_id' ℝ ρ]
  rw [cfc_mul (fun x : ℝ => x * x⁻¹) (fun x => x) ρ (hc _) (hc _),
    cfc_mul (fun x : ℝ => x) (fun x => x⁻¹) ρ (hc _) (hc _), cfc_id' ℝ ρ] at h1
  exact h1

lemma pinv_mul_pinv {ρ : Matrix ι ι ℂ} (hρ : IsSelfAdjoint ρ) : pinv ρ * ρ * pinv ρ = pinv ρ := by
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ ρ) := fun f =>
    (Matrix.finite_real_spectrum (A := ρ)).continuousOn f
  have h1 : cfc (fun x : ℝ => x⁻¹ * x * x⁻¹) ρ = pinv ρ := by
    have : (fun x : ℝ => x⁻¹ * x * x⁻¹) = fun x => x⁻¹ := by
      funext x; by_cases hx : x = 0 <;> simp [hx]
    rw [this]; rfl
  rw [cfc_mul (fun x : ℝ => x⁻¹ * x) (fun x => x⁻¹) ρ (hc _) (hc _),
    cfc_mul (fun x : ℝ => x⁻¹) (fun x => x) ρ (hc _) (hc _), cfc_id' ℝ ρ] at h1
  exact h1

lemma proj_mul {κ : Type*} [Fintype κ] {ρ : Matrix ι ι ℂ} (hρ : IsSelfAdjoint ρ)
    (Y : Matrix ι κ ℂ) (hY : Y * Yᴴ = ρ) : ρ * pinv ρ * Y = Y := by
  set Z : Matrix ι κ ℂ := (1 - ρ * pinv ρ) * Y with hZ
  have h0 : (1 - ρ * pinv ρ) * ρ = 0 := by
    rw [sub_mul, one_mul, mul_pinv_mul hρ, sub_self]
  have hZZ : Z * Zᴴ = 0 := by
    rw [hZ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY,
      ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have hZ0 : Z = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp hZZ
  rw [hZ, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hZ0
  exact hZ0.symm

end pinv

lemma isChannel_of_kraus {K ι κ : Type*} [Fintype K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (E : K → Matrix κ ι ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1) : IsChannel (krausApply E) := by
  refine ⟨Fintype.card K, fun i => E ((Fintype.equivFin K).symm i), ?_, ?_⟩
  · unfold IsKrausFamily
    rw [← hE]
    exact Equiv.sum_comp (Fintype.equivFin K).symm (fun j => (E j)ᴴ * E j)
  · intro ρ
    unfold krausApply
    exact (Equiv.sum_comp (Fintype.equivFin K).symm (fun j => E j * ρ * (E j)ᴴ)).symm

lemma trace_pureDensity {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (pureDensity v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma kraus_block {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (u w : ι → ℂ) (k k' : κ) :
    (K * Matrix.of (fun i i' => u i * conj (w i')) * Kᴴ) k k' =
      (∑ i, K k i * u i) * conj (∑ i, K k' i * w i) := by
  rw [map_sum, Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, map_mul,
    Finset.sum_mul, Complex.star_def]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

lemma trace_traceRight {α β : Type*} [Fintype α] [Fintype β] (M : Matrix (α × β) (α × β) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [Matrix.trace, traceRight, Fintype.sum_prod_type]

lemma trace_marginalAB {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
    (M : Mat (B × (R × (A × C)))) : (EntanglementParadigm.marginalAB M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, EntanglementParadigm.marginalAB, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

lemma cmi_eq {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (τ : Mat (B × (A × C))) :
    conditionedLastCMIBits τ =
      conditionalMutual (τ.submatrix (fun x : (A × B) × C => (x.1.2, (x.1.1, x.2)))
        (fun x : (A × B) × C => (x.1.2, (x.1.1, x.2)))) := by
  unfold conditionedLastCMIBits conditionalMutual QAlgorithms.Papers.Independent.Claimed50.P12.cmi
  set τ' := τ.submatrix (fun x : (A × B) × C => (x.1.2, (x.1.1, x.2)))
        (fun x : (A × B) × C => (x.1.2, (x.1.1, x.2))) with hτ'
  set X := τ.submatrix (fun x : A × (C × B) => (x.2.2, (x.1, x.2.1)))
      (fun x : A × (C × B) => (x.2.2, (x.1, x.2.1))) with hX
  let h : A × (C × B) ≃ (A × B) × C :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e4 : X = τ'.submatrix h h := by ext i j; rfl
  have e2 : traceLeft X = (Matrix.of fun (i j : B × C) => ∑ a, τ' ((a, i.1), i.2) ((a, j.1), j.2)).submatrix
      (Equiv.prodComm C B) (Equiv.prodComm C B) := by
    ext i j; simp [traceLeft, hX, hτ']
  have e3 : traceRight (traceLeft X) = traceLeft τ' := by
    ext i j
    simp only [traceRight, traceLeft, hX, hτ', Matrix.of_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have e1 : QAlgorithms.Papers.Independent.Dependency50.P21.marginalAB X =
      Matrix.of fun (i j : A × C) => ∑ b, τ' ((i.1, b), i.2) ((j.1, b), j.2) := by
    ext i j; rfl
  rw [e3, e2, e1, e4, vn_reindex, vn_reindex]
  rfl


lemma sum_ite_zero {n : ℕ} (a b : ℂ) :
    ∑ k : Fin (n + 1), star (if k = 0 then a else 0) * (if k = 0 then b else 0) = star a * b := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma forward {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ρ : Mat (A × B)) (Ψ : EuclideanSpace ℂ ((A × B) × E))
    (hpur : traceRight (pureDensity Ψ) = ρ) (r c : ℕ)
    (w : EuclideanSpace ℂ (B × (Fin (r + 1) × (A × Fin (c + 1)))))
    (hmarg : EntanglementParadigm.marginalAB (pureDensity w) = ρ) :
    ∃ e : ℕ, 0 < e ∧ ∃ L : Superop E (Fin e), IsChannel L ∧
      conditionedLastCMIBits (discardReference (pureDensity w)) / 2 =
        conditionalMutual (idTensorSuperop L (pureDensity Ψ)) / 2 := by
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (A × B) E ℂ, M = Matrix.of fun x ε => Ψ (x, ε) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix (A × B) (Fin (r + 1) × Fin (c + 1)) ℂ,
      N = Matrix.of fun x q => w (x.2, (q.1, (x.1, q.2))) := ⟨_, rfl⟩
  have hM : M * Mᴴ = ρ := by
    rw [← hpur]; ext x y
    rw [Matrix.mul_apply]
    simp [hMdef, Matrix.conjTranspose_apply, traceRight, pureDensity]
  have hN : N * Nᴴ = ρ := by
    rw [← hmarg]; ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [hNdef, Matrix.conjTranspose_apply, EntanglementParadigm.marginalAB, pureDensity]
  have hρ : IsSelfAdjoint ρ := by
    rw [← hM, IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hPh : (pinv ρ)ᴴ = pinv ρ := pinv_herm ρ
  have hPP : pinv ρ * ρ * pinv ρ = pinv ρ := pinv_mul_pinv hρ
  obtain ⟨G, hGdef⟩ : ∃ G : Matrix E (Fin (r + 1) × Fin (c + 1)) ℂ, G = Mᴴ * pinv ρ * N :=
    ⟨_, rfl⟩
  have hMG : M * G = N := by
    rw [hGdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM]
    exact proj_mul hρ N hN
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix E E ℂ, Q = G * Gᴴ := ⟨_, rfl⟩
  have hQ : Q = Mᴴ * pinv ρ * M := by
    rw [hQdef, hGdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hPh]
    calc Mᴴ * pinv ρ * N * (Nᴴ * (pinv ρ * M)) = Mᴴ * (pinv ρ * (N * Nᴴ) * pinv ρ) * M := by
          simp only [Matrix.mul_assoc]
      _ = Mᴴ * pinv ρ * M := by rw [hN, hPP, Matrix.mul_assoc]
  have hMQ : M * Q = M := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM]
    exact proj_mul hρ M hM
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc Mᴴ * pinv ρ * M * (Mᴴ * pinv ρ * M) = Mᴴ * (pinv ρ * (M * Mᴴ) * pinv ρ) * M := by
          simp only [Matrix.mul_assoc]
      _ = Mᴴ * pinv ρ * M := by rw [hM, hPP, Matrix.mul_assoc]
  have hQh : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h1Q : (1 - Q) * (1 - Q)ᴴ = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, mul_sub, sub_mul, sub_mul, hQQ]
    simp
  let K : Fin (r + 1) ⊕ E → Matrix (Fin (c + 1)) E ℂ :=
    Sum.elim (fun j => Matrix.of fun k ε => G ε (j, k))
      (fun i => Matrix.of fun k ε => if k = 0 then (1 - Q) ε i else 0)
  have hK : ∑ s, (K s)ᴴ * K s = 1 := by
    rw [Fintype.sum_sum_type]
    ext ε ε'
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      K, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, sum_ite_zero]
    have h1 : ∑ j : Fin (r + 1), ∑ k : Fin (c + 1), star (G ε (j, k)) * G ε' (j, k) = Q ε' ε := by
      rw [hQdef, Matrix.mul_apply, Fintype.sum_prod_type]
      simp [Matrix.conjTranspose_apply, mul_comm]
    have h2 : ∑ i : E, star ((1 - Q) ε i) * (1 - Q) ε' i = (1 - Q) ε' ε := by
      conv_rhs => rw [← h1Q]
      rw [Matrix.mul_apply]
      simp [Matrix.conjTranspose_apply, mul_comm]
    rw [h1, h2, Matrix.sub_apply, add_sub_cancel, Matrix.one_apply, Matrix.one_apply]
    by_cases h : ε = ε'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hinl : ∀ (j : Fin (r + 1)) (k : Fin (c + 1)) (x : A × B),
      ∑ ε, K (Sum.inl j) k ε * Ψ (x, ε) = w (x.2, (j, (x.1, k))) := by
    intro j k x
    have := congrFun (congrFun hMG x) (j, k)
    simp only [Matrix.mul_apply, hNdef, hMdef, Matrix.of_apply] at this
    simp only [K, Sum.elim_inl, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun ε _ => mul_comm _ _
  have hinr : ∀ (i : E) (k : Fin (c + 1)) (x : A × B),
      ∑ ε, K (Sum.inr i) k ε * Ψ (x, ε) = 0 := by
    intro i k x
    have h0 : M * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hMQ, sub_self]
    have := congrFun (congrFun h0 x) i
    simp only [Matrix.mul_apply, hMdef, Matrix.of_apply, Matrix.zero_apply] at this
    simp only [K, Sum.elim_inr, Matrix.of_apply]
    by_cases hk : k = 0
    · simp only [hk, if_true]
      rw [← this]
      exact Finset.sum_congr rfl fun ε _ => mul_comm _ _
    · simp [hk]
  refine ⟨c + 1, Nat.succ_pos c, krausApply K, isChannel_of_kraus K hK, ?_⟩
  have hout : idTensorSuperop (krausApply K) (pureDensity Ψ) =
      (discardReference (pureDensity w)).submatrix
        (fun x : (A × B) × Fin (c + 1) => (x.1.2, (x.1.1, x.2)))
        (fun x : (A × B) × Fin (c + 1) => (x.1.2, (x.1.1, x.2))) := by
    ext p q
    have hb : (Matrix.of fun i i' => pureDensity Ψ (p.1, i) (q.1, i')) =
        Matrix.of fun i i' => (fun ε => Ψ (p.1, ε)) i * conj ((fun ε => Ψ (q.1, ε)) i') := rfl
    simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
    rw [hb]
    simp only [kraus_block, Fintype.sum_sum_type, hinl, hinr, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    simp [discardReference, pureDensity]
  rw [hout, ← cmi_eq]

lemma backward {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ρ : Mat (A × B)) (Ψ : EuclideanSpace ℂ ((A × B) × E)) (hΨ : ‖Ψ‖ = 1)
    (hpur : traceRight (pureDensity Ψ) = ρ) (r c : ℕ)
    (K : Fin (r + 1) → Matrix (Fin (c + 1)) E ℂ) (hK : ∑ j, (K j)ᴴ * K j = 1) :
    ∃ r' c' : ℕ, ∃ ψ : Mat (B × (Fin (r' + 1) × (A × Fin (c' + 1)))),
        EntanglementParadigm.IsSideInformation ρ ψ ∧
        conditionalMutual (idTensorSuperop (krausApply K) (pureDensity Ψ)) / 2 =
          conditionedLastCMIBits (discardReference ψ) / 2 := by
  let v : EuclideanSpace ℂ (B × (Fin (r + 1) × (A × Fin (c + 1)))) :=
    WithLp.toLp 2 (fun y => ∑ ε, K y.2.1 y.2.2.2 ε * Ψ ((y.2.2.1, y.1), ε))
  have hv : ∀ y, v y = ∑ ε, K y.2.1 y.2.2.2 ε * Ψ ((y.2.2.1, y.1), ε) := fun y => rfl
  obtain ⟨Kb, hKbdef⟩ : ∃ Kb : Matrix (Fin (r + 1) × Fin (c + 1)) E ℂ,
      Kb = Matrix.of fun q ε => K q.1 q.2 ε := ⟨_, rfl⟩
  have hKb : Kbᴴ * Kb = 1 := by
    rw [← hK]; ext ε ε'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [hKbdef, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
  have hmarg : EntanglementParadigm.marginalAB (pureDensity v) = ρ := by
    rw [← hpur]; ext x y
    calc EntanglementParadigm.marginalAB (pureDensity v) x y
        = ∑ q : Fin (r + 1) × Fin (c + 1),
            (Kb * Matrix.of (fun i i' => Ψ (x, i) * conj (Ψ (y, i'))) * Kbᴴ) q q := by
          rw [Fintype.sum_prod_type]
          simp only [kraus_block]
          simp [EntanglementParadigm.marginalAB, pureDensity, hv, hKbdef]
      _ = (Kb * Matrix.of (fun i i' => Ψ (x, i) * conj (Ψ (y, i'))) * Kbᴴ).trace := rfl
      _ = (Kbᴴ * Kb * Matrix.of (fun i i' => Ψ (x, i) * conj (Ψ (y, i')))).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = traceRight (pureDensity Ψ) x y := by
          rw [hKb, Matrix.one_mul]
          simp [Matrix.trace, traceRight, pureDensity]
  have hv1 : ‖v‖ = 1 := by
    have ht : (pureDensity v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := trace_pureDensity v
    have ht2 : (pureDensity v).trace = 1 := by
      rw [← trace_marginalAB, hmarg, ← hpur, trace_traceRight, trace_pureDensity, hΨ]
      simp
    have h2 : ‖v‖ ^ 2 = 1 := by
      rw [ht] at ht2; exact_mod_cast ht2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  refine ⟨r, c, pureDensity v, ⟨⟨v, hv1, rfl⟩, hmarg⟩, ?_⟩
  have hout : (discardReference (pureDensity v)).submatrix
        (fun x : (A × B) × Fin (c + 1) => (x.1.2, (x.1.1, x.2)))
        (fun x : (A × B) × Fin (c + 1) => (x.1.2, (x.1.1, x.2))) =
      idTensorSuperop (krausApply K) (pureDensity Ψ) := by
    ext p q
    have hb : (Matrix.of fun i i' => pureDensity Ψ (p.1, i) (q.1, i')) =
        Matrix.of fun i i' => (fun ε => Ψ (p.1, ε)) i * conj ((fun ε => Ψ (q.1, ε)) i') := rfl
    simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
    rw [hb]
    simp only [kraus_block]
    simp [discardReference, pureDensity, hv]
  rw [cmi_eq, hout]

end Fb1Aux

open EntanglementParadigm in
theorem solution {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (ρ : Mat (A × B)) (Ψ : EuclideanSpace ℂ ((A × B) × E)) (hΨ : ‖Ψ‖ = 1)
    (hpur : traceRight (pureDensity Ψ) = ρ) :
    {x : ℝ | ∃ r c : ℕ, ∃ ψ : Mat (B × (Fin (r + 1) × (A × Fin (c + 1)))),
        IsSideInformation ρ ψ ∧ x = conditionedLastCMIBits (discardReference ψ) / 2} =
      {x : ℝ | ∃ e : ℕ, 0 < e ∧ ∃ L : Superop E (Fin e), IsChannel L ∧
        x = conditionalMutual (idTensorSuperop L (pureDensity Ψ)) / 2} := by
  ext x
  constructor
  · rintro ⟨r, c, ψ, ⟨⟨w, hw1, rfl⟩, hmarg⟩, rfl⟩
    obtain ⟨e, he, L, hL, heq⟩ := Fb1Aux.forward ρ Ψ hpur r c w hmarg
    exact ⟨e, he, L, hL, heq⟩
  · rintro ⟨e, he, L, ⟨m, K, hK, hL⟩, rfl⟩
    unfold IsKrausFamily at hK
    have hE : Nonempty E := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : Ψ = 0 := by
        ext p; exact (IsEmpty.false p.2).elim
      rw [this, norm_zero] at hΨ
      exact zero_ne_one hΨ
    have hm : m ≠ 0 := by
      rintro rfl
      obtain ⟨ε⟩ := hE
      have := congrFun (congrFun hK ε) ε
      simp at this
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
    have hLK : L = krausApply K := funext hL
    subst hLK
    exact Fb1Aux.backward ρ Ψ hΨ hpur r c K hK
