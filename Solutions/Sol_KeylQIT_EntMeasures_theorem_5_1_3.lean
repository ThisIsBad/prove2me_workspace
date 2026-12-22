import Mathlib
import Definitions.Def_DHRUniq_BipartiteFunctional
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_KeylQIT_EntMeasures_Axioms
import Definitions.Def_KeylQIT_EntMeasures_EDEC

open scoped Kronecker Matrix ComplexOrder MatrixOrder
open Filter Topology
open KeylQIT.EntMeasures

namespace KE
open WildeQIT WildeQIT.EntManip

lemma tr_conj {m n : Type} [Fintype m] [Fintype n] (K : Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    (K * ρ * Kᴴ).trace = (Kᴴ * K * ρ).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

lemma dens_kraus {m n ι : Type} [Fintype m] [Fintype n] [DecidableEq n] [Fintype ι]
    (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) {ρ : Matrix n n ℂ}
    (hρ : IsDensityOperator ρ) : IsDensityOperator (∑ i, K i * ρ * (K i)ᴴ) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_sum]
  simp_rw [tr_conj]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul, hρ.2]

lemma kr_complete {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (F : ι → Matrix a' a ℂ) (G : ∀ i, κ i → Matrix b' b ℂ) (hF : ∑ i, (F i)ᴴ * F i = 1)
    (hG : ∀ i, ∑ j, (G i j)ᴴ * G i j = 1) :
    ∑ i, ∑ j, (F i ⊗ₖ G i j)ᴴ * (F i ⊗ₖ G i j) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have : ∀ i, ∑ j, ((F i)ᴴ * F i) ⊗ₖ ((G i j)ᴴ * G i j) = ((F i)ᴴ * F i) ⊗ₖ (1 : Matrix b b ℂ) := by
    intro i
    rw [← hG i]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  simp_rw [this]
  rw [← Matrix.one_kronecker_one, ← hF]
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kr_complete' {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] {ι : Type} [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (F : ι → Matrix b' b ℂ) (G : ∀ i, κ i → Matrix a' a ℂ) (hF : ∑ i, (F i)ᴴ * F i = 1)
    (hG : ∀ i, ∑ j, (G i j)ᴴ * G i j = 1) :
    ∑ i, ∑ j, (G i j ⊗ₖ F i)ᴴ * (G i j ⊗ₖ F i) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  have : ∀ i, ∑ j, ((G i j)ᴴ * G i j) ⊗ₖ ((F i)ᴴ * F i) = (1 : Matrix a a ℂ) ⊗ₖ ((F i)ᴴ * F i) := by
    intro i
    rw [← hG i]
    ext p q
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  simp_rw [this]
  rw [← Matrix.one_kronecker_one, ← hF]
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma locc_fin {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : IsLOCC Λ) : Finite a ∧ Finite b ∧ Finite a' ∧ Finite b' := by
  induction h with
  | oneWayAB h => exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  | oneWayBA h => exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  | comp _ _ h1 h2 => exact ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩

lemma locc_dens {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : IsLOCC Λ) : ∀ [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
      (ρ : Matrix (a × b) (a × b) ℂ), IsDensityOperator ρ → IsDensityOperator (Λ ρ) := by
  induction h with
  | @oneWayAB a b a' b' i1 _ i2 _ i3 i4 Λ h =>
    intro j1 j2 j3 j4 ρ hρ
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    rw [hΛ]
    have := dens_kraus (ι := Σ p : X × κ, (G p.1).ι) (fun q => F q.1.1 q.1.2 ⊗ₖ (G q.1.1).K q.2)
      (by
        rw [Fintype.sum_sigma]
        exact kr_complete (fun p : X × κ => F p.1 p.2) (fun p => (G p.1).K)
          (by rw [Fintype.sum_prod_type]; exact hF) (fun p => (G p.1).complete)) hρ
    rwa [Fintype.sum_sigma, Fintype.sum_prod_type] at this
  | @oneWayBA a b a' b' i1 _ i2 _ i3 i4 Λ h =>
    intro j1 j2 j3 j4 ρ hρ
    obtain rfl := Subsingleton.elim i1 j1
    obtain rfl := Subsingleton.elim i2 j2
    obtain rfl := Subsingleton.elim i3 j3
    obtain rfl := Subsingleton.elim i4 j4
    obtain ⟨X, _, κ, _, F, G, hF, hΛ⟩ := h
    rw [hΛ]
    have := dens_kraus (ι := Σ p : X × κ, (G p.1).ι) (fun q => (G q.1.1).K q.2 ⊗ₖ F q.1.1 q.1.2)
      (by
        rw [Fintype.sum_sigma]
        exact kr_complete' (fun p : X × κ => F p.1 p.2) (fun p => (G p.1).K)
          (by rw [Fintype.sum_prod_type]; exact hF) (fun p => (G p.1).complete)) hρ
    rwa [Fintype.sum_sigma, Fintype.sum_prod_type] at this
  | @comp a b a' b' a'' b'' Λ₁ Λ₂ h₁ h₂ ih1 ih2 =>
    intro j1 j2 j3 j4 ρ hρ
    haveI := (locc_fin h₁).2.2.1
    haveI := (locc_fin h₁).2.2.2
    letI := Fintype.ofFinite a'
    letI := Fintype.ofFinite b'
    exact ih2 _ (ih1 ρ hρ)

/-! ### local isometries -/

noncomputable def prodMap {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (C : QChannel a a') (D : QChannel b b')
    (ρ : Matrix (a × b) (a × b) ℂ) : Matrix (a' × b') (a' × b') ℂ :=
  ∑ k, ∑ l, (C.K k ⊗ₖ D.K l) * ρ * (C.K k ⊗ₖ D.K l)ᴴ

lemma prodMap_locc {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (C : QChannel a a') (D : QChannel b b') : IsLOCC (prodMap C D) :=
  .oneWayAB ⟨Unit, inferInstance, C.ι, inferInstance, fun _ => C.K, fun _ => D,
    by simpa using C.complete, by intro ρ; simp [prodMap]⟩

noncomputable def emb {a a' : Type} [DecidableEq a'] (f : a → a') : Matrix a' a ℂ :=
  Matrix.of fun x' x => if f x = x' then 1 else 0

lemma emb_iso {a a' : Type} [Fintype a'] [DecidableEq a] [DecidableEq a'] {f : a → a'}
    (hf : Function.Injective f) : (emb f)ᴴ * emb f = 1 := by
  ext x y
  simp only [emb, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have : f x ≠ f y := fun e => h (hf e)
    simp [h, this, Ne.symm this]

def isoChan {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] (A : Matrix a' a ℂ)
    (h : Aᴴ * A = 1) : QChannel a a' where
  ι := Unit
  K := fun _ => A
  complete := by simpa using h

noncomputable def prj {a a' : Type} [Fintype a] [DecidableEq a'] (A : Matrix a' a ℂ) :
    Matrix a' a' ℂ := 1 - A * Aᴴ

noncomputable def ket {a a' : Type} [DecidableEq a] [DecidableEq a'] (a0 : a) (j : a') :
    Matrix a a' ℂ := Matrix.single a0 j 1

lemma prj_mul {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) : prj A * A = 0 := by
  unfold prj
  rw [Matrix.sub_mul, Matrix.mul_assoc, h]; simp

lemma prj_herm {a a' : Type} [Fintype a] [DecidableEq a'] (A : Matrix a' a ℂ) :
    (prj A)ᴴ = prj A := by
  simp [prj, Matrix.conjTranspose_mul]

lemma prj_prj {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) : prj A * prj A = prj A := by
  have h1 : prj A * prj A = prj A * 1 - prj A * (A * Aᴴ) := by
    rw [← Matrix.mul_sub]; rfl
  rw [h1, ← Matrix.mul_assoc, prj_mul h]; simp

lemma ket_ket {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (a0 : a) : ∑ j : a', (ket a0 j)ᴴ * ket a0 j = 1 := by
  ext x y
  simp [ket, Matrix.conjTranspose_single, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply,
    ite_and]

noncomputable def kp {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (A : Matrix a' a ℂ) (a0 : a) (j : a') : Matrix a a' ℂ := ket a0 j * prj A

lemma kp_mul {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    {A : Matrix a' a ℂ} (h : Aᴴ * A = 1) (a0 : a) (j : a') : kp A a0 j * A = 0 := by
  unfold kp
  rw [Matrix.mul_assoc, prj_mul h, Matrix.mul_zero]

noncomputable def revChan {a a' : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    (A : Matrix a' a ℂ) (h : Aᴴ * A = 1) (a0 : a) : QChannel a' a where
  ι := Option a'
  K := fun o => o.elim Aᴴ (fun j => kp A a0 j)
  complete := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    have h1 : ∀ j : a', (kp A a0 j)ᴴ * (kp A a0 j) =
        prj A * ((ket a0 j)ᴴ * ket a0 j) * prj A := by
      intro j
      unfold kp
      rw [Matrix.conjTranspose_mul, prj_herm]
      simp only [Matrix.mul_assoc]
    simp_rw [h1]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ket_ket, Matrix.mul_one, prj_prj h]
    simp [prj]

lemma locc_iso {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ, IsLOCC T ∧
      ∀ ρ, T ρ = (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ :=
  ⟨_, prodMap_locc (isoChan A hA) (isoChan B hB), fun ρ => by
    change ∑ _k : Unit, ∑ _l : Unit, (A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ = _
    simp⟩

lemma locc_rev {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] [DecidableEq a'] [DecidableEq b']
    [Nonempty a] [Nonempty b] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    ∃ T : Matrix (a' × b') (a' × b') ℂ → Matrix (a × b) (a × b) ℂ, IsLOCC T ∧
      ∀ ρ, T ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) = ρ := by
  obtain ⟨a0⟩ := ‹Nonempty a›
  obtain ⟨b0⟩ := ‹Nonempty b›
  refine ⟨_, prodMap_locc (revChan A hA a0) (revChan B hB b0), fun ρ => ?_⟩
  have key : ∀ (k : Option a') (l : Option b'),
      ((revChan A hA a0).K k ⊗ₖ (revChan B hB b0).K l) * ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) *
        ((revChan A hA a0).K k ⊗ₖ (revChan B hB b0).K l)ᴴ =
      if k = none ∧ l = none then ρ else 0 := by
    intro k l
    have e : ∀ X : Matrix (a × b) (a' × b') ℂ, X * ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) * Xᴴ =
        (X * (A ⊗ₖ B)) * ρ * (X * (A ⊗ₖ B))ᴴ := by
      intro X; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_kronecker_mul]
    rcases k with _ | k <;> rcases l with _ | l <;>
      simp [revChan, hA, hB, kp_mul hA, kp_mul hB]
  unfold prodMap
  have : ∀ (k : (revChan A hA a0).ι) (l : (revChan B hB b0).ι), _ := key
  simp_rw [this]
  change ∑ k : Option a', ∑ l : Option b', _ = _
  simp [Fintype.sum_option]

lemma traceNorm_iso {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (J : Matrix m n ℂ) (hJ : Jᴴ * J = 1) (X : Matrix n n ℂ) :
    traceNorm (J * X * Jᴴ) = traceNorm X := by
  unfold traceNorm
  have h1 : (J * X * Jᴴ)ᴴ * (J * X * Jᴴ) = J * (Xᴴ * X) * Jᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have hp : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have h2 : CFC.sqrt (J * (Xᴴ * X) * Jᴴ) = J * CFC.sqrt (Xᴴ * X) * Jᴴ := by
    apply CFC.sqrt_unique
    · have : J * CFC.sqrt (Xᴴ * X) * Jᴴ * (J * CFC.sqrt (Xᴴ * X) * Jᴴ) =
          J * (CFC.sqrt (Xᴴ * X) * CFC.sqrt (Xᴴ * X)) * Jᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
      rw [this, CFC.sqrt_mul_sqrt_self _ hp]
    · exact ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).mul_mul_conjTranspose_same J).nonneg
  rw [h1, h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

lemma kron_iso {a b a' b' : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

end KE
namespace KE
open WildeQIT WildeQIT.EntManip

lemma tpow_dens {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : Matrix (a × b) (a × b) ℂ} (hρ : IsDensityOperator ρ) (N : ℕ) :
    IsDensityOperator (DHRUniq.tensorPowMat ρ N) := by
  constructor
  · obtain ⟨B, hB⟩ : ∃ B : Matrix (a × b) (a × b) ℂ, ρ = Bᴴ * B := by
      refine ⟨CFC.sqrt ρ, ?_⟩
      have h1 : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1
      rw [h1, CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg]
    let P : Matrix (Fin N → a × b) ((Fin N → a) × (Fin N → b)) ℂ :=
      Matrix.of fun k z => ∏ i, B (k i) (z.1 i, z.2 i)
    have : DHRUniq.tensorPowMat ρ N = Pᴴ * P := by
      ext z w
      simp only [DHRUniq.tensorPowMat, Matrix.of_apply, Matrix.mul_apply, P,
        Matrix.conjTranspose_apply, star_prod, ← Finset.prod_mul_distrib]
      rw [hB]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have h1 : ∑ z : a × b, ρ z z = 1 := hρ.2
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, DHRUniq.tensorPowMat, Matrix.of_apply]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ => a) (fun _ => b)).sum_comp]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Prod.mk.eta]
    have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (a × b)))
      (fun _ z => ρ z z)
    rw [Fintype.piFinset_univ] at this
    rw [← this, h1]; simp

lemma E_invM {E : DHRUniq.BipartiteFunctional} (hE2 : AxiomE2 E) {a b a' b' : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [Fintype b'] [DecidableEq a'] [DecidableEq b']
    [Nonempty a] [Nonempty b] (A : Matrix a' a ℂ) (B : Matrix b' b ℂ)
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) {ρ : Matrix (a × b) (a × b) ℂ}
    (hρ : IsDensityOperator ρ) :
    IsDensityOperator ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) ∧ E ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) = E ρ := by
  obtain ⟨T, hT, hTe⟩ := locc_iso A B hA hB
  obtain ⟨R, hR, hRe⟩ := locc_rev A B hA hB
  have hd : IsDensityOperator ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) := by
    rw [← hTe]; exact locc_dens hT ρ hρ
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · rw [← hTe]; exact hE2 T hT ρ hρ
  · have := hE2 R hR _ hd
    rwa [hRe] at this

lemma pure_dens {ι : Type} [Fintype ι] {ψ : ι → ℂ} (h : DHRUniq.IsUnitVec ψ) :
    IsDensityOperator (ObliviousRSP.pureState ψ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  unfold ObliviousRSP.pureState
  rw [Matrix.trace_vecMulVec, dotProduct]
  have : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  rw [← this]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma logb_nat_nonneg (d : ℕ) : 0 ≤ Real.logb 2 (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

end KE

open KE in
theorem solution (E : DHRUniq.BipartiteFunctional)
    (hE0 : AxiomE0 E) (hE1 : AxiomE1 E) (hE2 : AxiomE2 E) (hE4 : AxiomE4 E) (hE5b : AxiomE5b E)
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ED ρ ≤ ((E ρ : ℝ) : EReal) ∧ ((E ρ : ℝ) : EReal) ≤ EC ρ := by
  have hpow : ∀ N : ℕ, 1 ≤ N → E (DHRUniq.tensorPowMat ρ N) = N * E ρ := by
    intro N hN
    rw [← hE5b ρ hρ N hN]
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hinvN : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  constructor
  · refine iSup₂_le fun d hd => ?_
    obtain ⟨T, Ω, hT, hΩ, hlim⟩ := hd
    have hx := hE4 (fun N => Fin (d N)) (fun N => T N (DHRUniq.tensorPowMat ρ N))
      (fun N => ObliviousRSP.pureState (Ω N)) (fun N => locc_dens (hT N) _ (tpow_dens hρ N))
      (fun N => pure_dens (hΩ N).1) hlim
    set x : ℕ → ℝ := fun N => (E (T N (DHRUniq.tensorPowMat ρ N)) -
      E (ObliviousRSP.pureState (Ω N))) / (1 + Real.logb 2 (Fintype.card (Fin (d N)))) with hxd
    have hax : Tendsto (fun N => |x N|) atTop (𝓝 0) := by simpa using hx.abs
    have hy : Tendsto (fun N : ℕ => (E ρ + |x N| * (N : ℝ)⁻¹) / (1 - |x N|)) atTop (𝓝 (E ρ)) := by
      have h1 := ((tendsto_const_nhds (x := E ρ)).add (hax.mul hinvN)).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub hax) (by norm_num)
      have e : (E ρ + 0 * 0) / (1 - 0) = E ρ := by simp
      rw [e] at h1
      exact h1
    have hy' := (EReal.tendsto_coe.mpr hy).limsup_eq
    rw [← hy']
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hax.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop 1] with N h1 h2
    rw [EReal.coe_le_coe_iff]
    have hL := logb_nat_nonneg (d N)
    set L := Real.logb 2 (d N : ℝ) with hLd
    have hOm : E (ObliviousRSP.pureState (Ω N)) = L := by
      have := (hE1.2 (Ω N) _ (hΩ N) (pure_dens (hΩ N).1)).2
      simpa using this
    have hTm : E (T N (DHRUniq.tensorPowMat ρ N)) ≤ N * E ρ := by
      rw [← hpow N h2]; exact hE2 _ (hT N) _ (tpow_dens hρ N)
    have hxe : x N * (1 + L) = E (T N (DHRUniq.tensorPowMat ρ N)) - L := by
      have : 1 + L ≠ 0 := by positivity
      simp only [hxd, hOm, Fintype.card_fin]
      rw [← hLd]
      exact div_mul_cancel₀ _ this
    have hN : (0:ℝ) < N := by exact_mod_cast h2
    have h3 : -(|x N| * (1 + L)) ≤ x N * (1 + L) := by
      have := neg_abs_le (x N)
      nlinarith
    have h4 : L * (1 - |x N|) ≤ N * E ρ + |x N| := by nlinarith
    rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_le_iff₀ hN]
    have : (E ρ + |x N| * (N:ℝ)⁻¹) * N = N * E ρ + |x N| := by field_simp
    rw [this]; exact h4
  · refine le_iInf₂ fun d hd => ?_
    obtain ⟨T, Ω, hT, hΩ, hlim⟩ := hd
    have hne : Nonempty (a × b) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hρ.2
      simp [Matrix.trace] at this
    obtain ⟨a0, b0⟩ := hne
    haveI : Nonempty a := ⟨a0⟩
    haveI : Nonempty b := ⟨b0⟩
    have hf : ∀ N : ℕ, Function.Injective
        (fun x : Fin N → a => ((x, fun _ => b0) : (Fin N → a) × (Fin N → b))) :=
      fun N x y h => (Prod.mk.inj h).1
    have hg : ∀ N : ℕ, Function.Injective
        (fun y : Fin N → b => ((fun _ => a0, y) : (Fin N → a) × (Fin N → b))) :=
      fun N x y h => (Prod.mk.inj h).2
    have hσ := fun N => E_invM hE2 _ _ (emb_iso (hf N)) (emb_iso (hg N)) (tpow_dens hρ N)
    have hτd := fun N => locc_dens (hT N) _ (pure_dens (hΩ N).1)
    have hτ := fun N => E_invM hE2 _ _ (emb_iso (hf N)) (emb_iso (hg N)) (hτd N)
    have hx := hE4 (fun N => (Fin N → a) × (Fin N → b)) _ _ (fun N => (hσ N).1)
      (fun N => (hτ N).1) (by
        refine hlim.congr fun N => ?_
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_iso _
          (kron_iso _ _ (emb_iso (hf N)) (emb_iso (hg N)))])
    simp_rw [(hσ _).2, (hτ _).2] at hx
    set x : ℕ → ℝ := fun N => (E (DHRUniq.tensorPowMat ρ N) -
      E (T N (ObliviousRSP.pureState (Ω N)))) /
        (1 + Real.logb 2 (Fintype.card ((Fin N → a) × (Fin N → b)))) with hxd
    have hax : Tendsto (fun N => |x N|) atTop (𝓝 0) := by simpa using hx.abs
    set D : ℝ := Real.logb 2 ((Fintype.card a * Fintype.card b : ℕ) : ℝ) with hD
    have hD0 : 0 ≤ D := logb_nat_nonneg _
    have hy : Tendsto (fun N : ℕ => E ρ - |x N| * ((N : ℝ)⁻¹ + D)) atTop (𝓝 (E ρ)) := by
      have h1 := (tendsto_const_nhds (x := E ρ)).sub (hax.mul (hinvN.add_const D))
      simpa using h1
    have hy' := (EReal.tendsto_coe.mpr hy).liminf_eq
    rw [← hy']
    refine Filter.liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop 1] with N h2
    rw [EReal.coe_le_coe_iff]
    set L := Real.logb 2 (d N : ℝ) with hLd
    have hOm : E (ObliviousRSP.pureState (Ω N)) = L := by
      have := (hE1.2 (Ω N) _ (hΩ N) (pure_dens (hΩ N).1)).2
      simpa using this
    have hTm : E (T N (ObliviousRSP.pureState (Ω N))) ≤ L := by
      rw [← hOm]; exact hE2 _ (hT N) _ (pure_dens (hΩ N).1)
    have hcard : Real.logb 2 (Fintype.card ((Fin N → a) × (Fin N → b))) = N * D := by
      rw [hD, ← Real.logb_pow]
      congr 1
      simp [Fintype.card_prod, mul_pow]
    have hN : (0:ℝ) < N := by exact_mod_cast h2
    have hpos : 0 < 1 + N * D := by positivity
    have hxe : x N * (1 + N * D) = N * E ρ - E (T N (ObliviousRSP.pureState (Ω N))) := by
      simp only [hxd, hcard, hpow N h2]
      field_simp
    have h3 : x N * (1 + N * D) ≤ |x N| * (1 + N * D) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpos.le
    rw [le_div_iff₀ hN]
    have : (E ρ - |x N| * ((N:ℝ)⁻¹ + D)) * N = N * E ρ - |x N| * (1 + N * D) := by field_simp
    rw [this]; linarith
