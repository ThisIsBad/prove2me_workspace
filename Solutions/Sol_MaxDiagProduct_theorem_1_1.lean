import Mathlib
import Definitions.Def_MaxDiagProduct_diagProd
import Theorems.Thm_MaxDiagProduct_lemma_2_1
import Theorems.Thm_MaxDiagProduct_proposition_2_3
import Theorems.Thm_MaxDiagProduct_lemma_3_1
import Definitions.Def_MaxDiagProduct_Balanced
import Theorems.Thm_MaxDiagProduct_proposition_5_1
import Definitions.Def_MaxDiagProduct_HasForm
import Definitions.Def_MaxDiagProduct_DirectSums
import Definitions.Def_MaxDiagProduct_MarginProducts
import Definitions.Def_GlobalSinkhorn_rowNormalize
import Definitions.Def_GlobalSinkhorn_colNormalize

open Matrix

namespace Ga10

theorem exists_proj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ P * P = P ∧ P * M = M ∧ P.trace ≤ M.rank := by
  classical
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℝ (Set.range M.col)).map e.toLinearMap
  have hK : Module.finrank ℝ K = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact LinearEquiv.finrank_map_eq e _
  let ob := stdOrthonormalBasis ℝ K
  let U : Matrix (Fin n) (Fin (Module.finrank ℝ K)) ℝ :=
    Matrix.of fun i α => ((ob α : K) : EuclideanSpace ℝ (Fin n)) i
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = ∑ i, x i * y i := by
    intro x y
    simp [PiLp.inner_apply, mul_comm]
  have hUU : Uᵀ * U = 1 := by
    ext α β
    have h := orthonormal_iff_ite.mp ob.orthonormal α β
    rw [Submodule.coe_inner, hinner] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    rfl
  have hPM : U * Uᵀ * M = M := by
    ext i j
    have hv : e (M.col j) ∈ K := Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
    have hs := ob.sum_repr' ⟨e (M.col j), hv⟩
    have hs2 := congrArg (fun x : K => ((x : EuclideanSpace ℝ (Fin n)) i)) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at hs2
    have key : ∀ α, inner ℝ ((ob α : K) : EuclideanSpace ℝ (Fin n)) (e (M.col j))
        = ∑ l, U l α * M l j := by
      intro α; rw [hinner]; rfl
    simp only [key] at hs2
    have hs3 : ∑ α, (∑ l, U l α * M l j) * U i α = M i j := by
      rw [show M i j = (e (M.col j)) i from rfl, ← hs2]
      simp [U, mul_comm]
    rw [← hs3]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun l _ => by ring
  refine ⟨U * Uᵀ, ?_, ?_, hPM, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUU, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, hUU, Matrix.trace_one, Fintype.card_fin, hK]

end Ga10

namespace Ga10

theorem frob_identity {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ) (hPt : Pᵀ = P) (hPP : P * P = P)
    (hPM : P * M = M) :
    ∑ i, ∑ j, (M i j - P i j) ^ 2 = ∑ i, ∑ j, M i j ^ 2 - 2 * M.trace + P.trace := by
  have h1 : ∑ i, ∑ j, M i j * P i j = M.trace := by
    have : (P * M).trace = ∑ i, ∑ j, M i j * P i j := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have : P j i = P i j := by
        conv_lhs => rw [← hPt]
        rfl
      rw [this, mul_comm]
    rw [← this, hPM]
  have h2 : ∑ i, ∑ j, P i j ^ 2 = P.trace := by
    have : (P * P).trace = ∑ i, ∑ j, P i j ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have : P j i = P i j := by
        conv_lhs => rw [← hPt]
        rfl
      rw [this, sq]
    rw [← this, hPP]
  have : ∀ i j, (M i j - P i j) ^ 2 = M i j ^ 2 - 2 * (M i j * P i j) + P i j ^ 2 := by
    intro i j; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]

theorem two_trace_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    2 * M.trace ≤ ∑ i, ∑ j, M i j ^ 2 + M.rank := by
  obtain ⟨P, hPt, hPP, hPM, htr⟩ := exists_proj M
  have h := frob_identity M P hPt hPP hPM
  have h0 : 0 ≤ ∑ i, ∑ j, (M i j - P i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem sym_idem_of_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∑ i, ∑ j, M i j ^ 2 + M.rank ≤ 2 * M.trace) : Mᵀ = M ∧ M * M = M := by
  obtain ⟨P, hPt, hPP, hPM, htr⟩ := exists_proj M
  have hid := frob_identity M P hPt hPP hPM
  have h0 : ∑ i, ∑ j, (M i j - P i j) ^ 2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    linarith
  have hMP : M = P := by
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (M i j - P i j))).mp h0 i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg (M i j - P i j))).mp h1 j (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linarith
  subst hMP
  exact ⟨hPt, hPP⟩

end Ga10

open Matrix Finset

namespace Ga10

section
variable {ι β : Type*} [Fintype ι] [DecidableEq β]

/-- size of the fiber of `f` over `b` -/
def fib (f : ι → β) (b : β) : ℕ := (univ.filter (fun l => f l = b)).card

noncomputable def avgOf (f : ι → β) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if f i = f j then 1 / (fib f (f i) : ℝ) else 0

def IsBal (q : ℕ) (f : ι → β) : Prop := ∀ i, fib f (f i) = q ∨ fib f (f i) = q + 1

theorem avgOf_apply (f : ι → β) (i j : ι) :
    avgOf f i j = if f i = f j then 1 / (fib f (f i) : ℝ) else 0 := rfl

theorem fib_pos (f : ι → β) (i : ι) : 0 < fib f (f i) := by
  unfold fib
  exact Finset.card_pos.mpr ⟨i, by simp⟩

theorem count_lemma {q : ℕ} (f : ι → β) (hf : IsBal q f) :
    Fintype.card ι = q * (univ.image f).card +
      Fintype.card {b : ↥(univ.image f) // fib f b = q + 1} := by
  classical
  have h1 : Fintype.card ι = ∑ b ∈ univ.image f, fib f b := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
  rw [h1, ← Finset.sum_coe_sort]
  have h2 : ∀ b : ↥(univ.image f), fib f b = q + if fib f b = q + 1 then 1 else 0 := by
    intro b
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2
    have := hf i
    rw [hi] at this
    rcases this with h | h <;> simp [h]
  rw [Finset.sum_congr rfl (fun b _ => h2 b), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, Fintype.card_subtype, Finset.card_filter,
    Nat.mul_comm]

end

theorem transfer {ι ι' β γ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq β] [DecidableEq γ]
    {q : ℕ} (f : ι → β) (g : ι' → γ) (hf : IsBal q f) (hg : IsBal q g)
    (hcard : Fintype.card ι = Fintype.card ι')
    (himg : (univ.image f).card = (univ.image g).card) :
    ∃ τ : ι ≃ ι', ∀ i j, avgOf f i j = avgOf g (τ i) (τ j) := by
  classical
  set F := univ.image f with hF
  set G := univ.image g with hG
  let pF : ↥F → Prop := fun b => fib f b = q + 1
  let pG : ↥G → Prop := fun c => fib g c = q + 1
  have cf := count_lemma f hf
  have cg := count_lemma g hg
  have c1 : Fintype.card {b // pF b} = Fintype.card {c // pG c} := by
    have : q * F.card + Fintype.card {b // pF b} = q * G.card + Fintype.card {c // pG c} := by
      rw [← cf, ← cg, hcard]
    rw [himg] at this
    omega
  have c0 : Fintype.card {b // ¬ pF b} = Fintype.card {c // ¬ pG c} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1, Fintype.card_coe,
      Fintype.card_coe, himg]
  let e1 := Fintype.equivOfCardEq c1
  let e0 := Fintype.equivOfCardEq c0
  let E : ↥F ≃ ↥G := (Equiv.sumCompl pF).symm.trans ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl pG))
  have hE : ∀ b : ↥F, fib g (E b) = fib f b := by
    intro b
    have hbF : ∀ b : ↥F, fib f b = q ∨ fib f b = q + 1 := by
      intro b
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2
      have := hf i; rw [hi] at this; exact this
    have hbG : ∀ c : ↥G, fib g c = q ∨ fib g c = q + 1 := by
      intro c
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp c.2
      have := hg i; rw [hi] at this; exact this
    by_cases h : pF b
    · have : E b = (e1 ⟨b, h⟩ : ↥G) := by
        simp only [E, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.sumCompl_apply_inl]
      rw [this]
      have h2 := (e1 ⟨b, h⟩).2
      simp only [pG, pF] at h2 h
      rw [h2, h]
    · have : E b = (e0 ⟨b, h⟩ : ↥G) := by
        simp only [E, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCongr_apply,
          Sum.map_inr, Equiv.sumCompl_apply_inr]
      rw [this]
      have h2 := (e0 ⟨b, h⟩).2
      simp only [pG, pF] at h2 h
      rcases hbG (e0 ⟨b, h⟩) with h3 | h3
      · rcases hbF b with h4 | h4
        · rw [h3, h4]
        · exact absurd h4 h
      · exact absurd h3 h2
  let f' : ι → ↥G := fun i => E ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let g' : ι' → ↥G := fun j => ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
  have hfib : ∀ c : ↥G, Fintype.card {a // f' a = c} = Fintype.card {b // g' b = c} := by
    intro c
    have h1 : Fintype.card {a // f' a = c} = fib f (E.symm c) := by
      rw [Fintype.card_subtype]
      unfold fib
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f']
      constructor
      · intro h; rw [← h]; simp
      · intro h
        rw [← Equiv.eq_symm_apply]
        exact Subtype.ext h
    have h2 : Fintype.card {b // g' b = c} = fib g c := by
      rw [Fintype.card_subtype]
      unfold fib
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g']
      constructor
      · intro h; rw [← h]
      · intro h; exact Subtype.ext h
    rw [h1, h2, ← hE (E.symm c), Equiv.apply_symm_apply]
  let τ : ι ≃ ι' := Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hfib c))
  have hτ : ∀ i, g' (τ i) = f' i := fun i => Equiv.ofFiberEquiv_map _ i
  refine ⟨τ, fun i j => ?_⟩
  have key : f i = f j ↔ g (τ i) = g (τ j) := by
    constructor
    · intro h
      have : g' (τ i) = g' (τ j) := by
        rw [hτ, hτ]
        simp only [f', h]
      exact congrArg Subtype.val this
    · intro h
      have : g' (τ i) = g' (τ j) := Subtype.ext h
      rw [hτ, hτ] at this
      have := E.injective this
      exact congrArg Subtype.val this
  have hsz : fib g (g (τ i)) = fib f (f i) := by
    have : (g (τ i)) = ((E ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : ↥G) : γ) := by
      have := hτ i
      exact congrArg Subtype.val this
    rw [this, hE]
  rw [avgOf_apply, avgOf_apply, hsz]
  by_cases h : f i = f j
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

section
variable {ι β : Type*} [Fintype ι] [DecidableEq β]

theorem sum_inv_fib (f : ι → β) :
    ∑ i, (1 : ℝ) / (fib f (f i) : ℝ) = ((univ.image f).card : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ.image f) (g := f)
    (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
  have h1 : ∀ x ∈ univ.filter (fun x => f x = b), (1 : ℝ) / (fib f (f x) : ℝ) = 1 / (fib f b : ℝ) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have : (fib f b : ℝ) ≠ 0 := by
    rw [← hi]; exact_mod_cast (fib_pos f i).ne'
  unfold fib at this ⊢
  field_simp
  simp

theorem prod_inv_fib {q : ℕ} (f : ι → β) (hf : IsBal q f) :
    ∏ i, (1 : ℝ) / (fib f (f i) : ℝ) =
      (((q : ℝ) ^ (q * ((univ.image f).card - Fintype.card {b : ↥(univ.image f) // fib f b = q + 1}))))⁻¹ *
      (((q + 1 : ℕ) : ℝ) ^ ((q + 1) * Fintype.card {b : ↥(univ.image f) // fib f b = q + 1}))⁻¹ := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (t := univ.image f) (g := f)
    (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))]
  have h1 : ∀ b ∈ univ.image f, ∏ x ∈ univ.filter (fun x => f x = b), (1 : ℝ) / (fib f (f x) : ℝ)
      = ((fib f b : ℝ) ^ fib f b)⁻¹ := by
    intro b _
    have h1 : ∀ x ∈ univ.filter (fun x => f x = b), (1 : ℝ) / (fib f (f x) : ℝ) = 1 / (fib f b : ℝ) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, one_div, inv_pow]
    rfl
  rw [Finset.prod_congr rfl h1, ← Finset.prod_coe_sort]
  let pF : ↥(univ.image f) → Prop := fun b => fib f b = q + 1
  have h2 : ∀ b : ↥(univ.image f), ((fib f b : ℝ) ^ fib f b)⁻¹ =
      if pF b then ((((q + 1 : ℕ) : ℝ)) ^ (q + 1))⁻¹ else (((q : ℝ)) ^ q)⁻¹ := by
    intro b
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2
    have := hf i
    rw [hi] at this
    by_cases h : pF b
    · rw [if_pos h]; simp only [pF] at h; rw [h]
    · rw [if_neg h]; simp only [pF] at h
      rcases this with h' | h'
      · rw [h']
      · exact absurd h' h
  rw [Finset.prod_congr rfl (fun b _ => h2 b), Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have c1 : (univ.filter pF).card = Fintype.card {b // pF b} := (Fintype.card_subtype pF).symm
  have c2 : (univ.filter (fun b => ¬ pF b)).card =
      (univ.image f).card - Fintype.card {b // pF b} := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [c1, c2, mul_comm, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow]

theorem avgOf_transpose (f : ι → β) : (avgOf f)ᵀ = avgOf f := by
  ext i j
  rw [Matrix.transpose_apply, avgOf_apply, avgOf_apply]
  by_cases h : f j = f i
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem fib_comp_equiv {ι' : Type*} [Fintype ι'] (f : ι → β) (E : ι ≃ ι') (b : β) :
    fib (f ∘ E.symm) b = fib f b := by
  unfold fib
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv E.symm _ _ (fun x => by simp)

theorem avgOf_reindex {ι' : Type*} [Fintype ι'] (f : ι → β) (E : ι ≃ ι') :
    Matrix.reindex E E (avgOf f) = avgOf (f ∘ E.symm) := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, avgOf_apply, avgOf_apply, fib_comp_equiv]
  rfl

theorem isBal_comp_equiv {ι' : Type*} [Fintype ι'] {q : ℕ} (f : ι → β) (E : ι ≃ ι')
    (hf : IsBal q f) : IsBal q (f ∘ E.symm) := by
  intro a
  rw [fib_comp_equiv]
  exact hf _

theorem image_comp_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι] (f : ι → β) (E : ι ≃ ι') :
    (univ.image (f ∘ E.symm)).card = (univ.image f).card := by
  rw [← Finset.image_image, Finset.image_univ_equiv]

end

theorem rank_avgOf {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) :
    (avgOf f).rank = (univ.image f).card := by
  classical
  apply le_antisymm
  · let U : Matrix (Fin n) ↥(univ.image f) ℝ := Matrix.of fun i b => if f i = b then 1 else 0
    let V : Matrix ↥(univ.image f) (Fin n) ℝ :=
      Matrix.of fun b j => if f j = b then 1 / (fib f b : ℝ) else 0
    have hUV : avgOf f = U * V := by
      ext i j
      rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩]
      · simp only [U, V, Matrix.of_apply, avgOf_apply, if_true, one_mul]
        by_cases h : f i = f j
        · rw [if_pos h, if_pos h.symm, h]
        · rw [if_neg h, if_neg (Ne.symm h)]
      · intro b hb
        simp only [U, Matrix.of_apply]
        rw [if_neg, zero_mul]
        intro h; exact hb (Subtype.ext h.symm)
    rw [hUV]
    calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ Fintype.card ↥(univ.image f) := Matrix.rank_le_card_width U
      _ = (univ.image f).card := Fintype.card_coe _
  · have h := two_trace_le (avgOf f)
    have htr : (avgOf f).trace = ((univ.image f).card : ℝ) := by
      rw [← sum_inv_fib f]
      simp [Matrix.trace, avgOf_apply]
    have hsq : ∑ i, ∑ j, avgOf f i j ^ 2 = ((univ.image f).card : ℝ) := by
      rw [← sum_inv_fib f]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∀ j, avgOf f i j ^ 2 = if f j = f i then (1 / (fib f (f i) : ℝ)) ^ 2 else 0 := by
        intro j
        rw [avgOf_apply]
        by_cases h : f i = f j
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
      have hp : (fib f (f i) : ℝ) ≠ 0 := by exact_mod_cast (fib_pos f i).ne'
      unfold fib at hp ⊢
      field_simp
    rw [htr, hsq] at h
    have : ((univ.image f).card : ℝ) ≤ ((avgOf f).rank : ℝ) := by linarith
    exact_mod_cast this

end Ga10

open Matrix Finset

namespace Ga10
open MaxDiagProduct

theorem q_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ n / k :=
  (Nat.one_le_div_iff (by omega)).mpr hkn

theorem balancedD_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < balancedD n k := by
  have hq := q_pos hk hkn
  unfold balancedD
  apply mul_pos <;> apply inv_pos.mpr <;> apply pow_pos <;> exact_mod_cast (by omega)

theorem log_balancedD (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log (balancedD n k) = lam (n / k) * k + n * bet (n / k) := by
  have hq := q_pos hk hkn
  have hs : n % k < k := Nat.mod_lt _ (by omega)
  have hn : (n : ℝ) = ((n / k : ℕ) : ℝ) * k + ((n % k : ℕ) : ℝ) := by
    have := Nat.div_add_mod n k
    rw [mul_comm] at this
    exact_mod_cast this.symm
  have hq0 : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < ((n / k : ℕ) : ℝ) + 1 := by linarith
  unfold balancedD bet
  unfold lam
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv, Real.log_pow,
    Real.log_pow, Real.log_div hq1.ne' hq0.ne', hn]
  push_cast
  rw [Nat.cast_sub hs.le]
  field_simp
  ring

theorem fillPsi_inv_nat (m : ℕ) (hm : 1 ≤ m) : fillPsi (1 / (m : ℝ)) = 0 := by
  unfold fillPsi fillR fillT
  rw [one_div_one_div, Nat.floor_natCast]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp
  ring

theorem fillPsi_special (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (hx : x = 1 / (q : ℝ) ∨ x = 1 / ((q : ℝ) + 1)) :
    fillPsi x = 0 := by
  rcases hx with h | h
  · rw [h]; exact fillPsi_inv_nat q hq
  · rw [h, show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring]
    exact fillPsi_inv_nat (q + 1) (by omega)

theorem lam_pos (q : ℕ) (hq : 1 ≤ q) : 0 < lam q := by
  unfold lam
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [lt_div_iff₀ hq0]
  linarith

theorem diag_pos_of_prod_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hnn : ∀ i j, 0 ≤ A i j)
    (h : 0 < diagProd A 1) : ∀ j, 0 < A j j := by
  intro j
  rcases (hnn j j).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have : diagProd A 1 = 0 := by
      unfold diagProd
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using h1.symm)
    linarith

/-- the stochastic bound for row-stochastic matrices and the identity permutation -/
theorem ineq_row1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (hrank : A.rank ≤ k) :
    diagProd A 1 ≤ balancedD n k := by
  have hD := balancedD_pos n k hk hkn
  have hnn := (Matrix.mem_rowStochastic_iff_sum.mp hA).1
  by_cases h0 : ∃ j, A j j = 0
  · obtain ⟨j, hj⟩ := h0
    have : diagProd A 1 = 0 := by
      unfold diagProd
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)
    linarith
  push Not at h0
  have hdiag : ∀ j, 0 < A j j := fun j => lt_of_le_of_ne (hnn j j) (h0 j).symm
  obtain ⟨C, hC, hCr, hcap, hdC⟩ := lemma_2_1 A hA hdiag
  have hsum := proposition_2_3 C hC (hCr.trans hrank) hcap
  have hCnn := (Matrix.mem_colStochastic_iff_sum.mp hC).1
  have hCcol := (Matrix.mem_colStochastic_iff_sum.mp hC).2
  have hdA : 0 < diagProd A 1 := by
    unfold diagProd
    exact Finset.prod_pos fun j _ => by simpa using hdiag j
  have hCpos := diag_pos_of_prod_pos C hCnn (lt_of_lt_of_le hdA hdC)
  have hCle : ∀ j, C j j ≤ 1 := by
    intro j
    rw [← hCcol j]
    exact Finset.single_le_sum (fun i _ => hCnn i j) (Finset.mem_univ j)
  have hq := q_pos hk hkn
  have hlog : Real.log (diagProd C 1) ≤ Real.log (balancedD n k) := by
    rw [log_balancedD n k hk hkn]
    unfold diagProd
    rw [Real.log_prod (fun j _ => by simpa using (hCpos j).ne')]
    have h1 : ∀ j ∈ (univ : Finset (Fin n)), Real.log (C j ((1 : Equiv.Perm (Fin n)) j))
        ≤ lam (n / k) * fillH (C j j) + bet (n / k) := by
      intro j _
      simpa using (lemma_3_1 (n / k) hq (C j j) (hCpos j) (hCle j)).1
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : lam (n / k) * ∑ j, fillH (C j j) ≤ lam (n / k) * k :=
      mul_le_mul_of_nonneg_left hsum (lam_pos _ hq).le
    linarith
  have hdC' : diagProd C 1 ≤ balancedD n k :=
    (Real.log_le_log_iff (lt_of_lt_of_le hdA hdC) hD).mp hlog
  linarith

theorem struct_lemma {n q k : ℕ} (hq : 1 ≤ q) (A : Matrix (Fin n) (Fin n) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j)
    (hsym : Aᵀ = A) (hidem : A * A = A) (hpos : ∀ j, 0 < A j j)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = A j j) (hcol : ∀ j, ∑ i, A i j = 1)
    (hval : ∀ j, A j j = 1 / (q : ℝ) ∨ A j j = 1 / ((q : ℝ) + 1)) (htr : ∑ j, A j j = k) :
    ∃ f : Fin n → Finset (Fin n), IsBal q f ∧ (univ.image f).card = k ∧ A = avgOf f := by
  classical
  have hsymm : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hsym j) i
    rw [Matrix.transpose_apply] at this
    exact this
  have htrans : ∀ i j l, 0 < A i j → 0 < A j l → 0 < A i l := by
    intro i j l h1 h2
    have : (A * A) i l = A i l := by rw [hidem]
    rw [← this, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (Finset.single_le_sum (f := fun m => A i m * A m l)
        (fun m _ => mul_nonneg (hnn i m) (hnn m l)) (mem_univ j))
  let f : Fin n → Finset (Fin n) := fun j => univ.filter (fun l => 0 < A l j)
  have hkey : ∀ l j, f l = f j ↔ 0 < A l j := by
    intro l j
    constructor
    · intro h
      have : l ∈ f l := by simp [f, hpos l]
      rw [h] at this
      simpa [f] using this
    · intro h
      ext m
      simp only [f, mem_filter, mem_univ, true_and]
      constructor
      · intro hm; exact htrans m l j hm h
      · intro hm; exact htrans m j l hm (by rw [hsymm]; exact h)
  have hfib : ∀ j, fib f (f j) = (f j).card := by
    intro j
    unfold fib
    congr 1
    ext l
    rw [mem_filter, hkey l j]
    simp [f]
  have hval2 : ∀ l j, A l j = if 0 < A l j then A j j else 0 := by
    intro l j
    rcases h01 l j with h | h
    · rw [h]; simp
    · rw [if_pos (by rw [h]; exact hpos j)]; exact h
  have hcard : ∀ j, ((f j).card : ℝ) * A j j = 1 := by
    intro j
    rw [← hcol j]
    rw [Finset.sum_congr rfl (fun l _ => hval2 l j), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
  have hc0 : ∀ j, ((f j).card : ℝ) ≠ 0 := by
    intro j h; have := hcard j; rw [h, zero_mul] at this; exact zero_ne_one this
  have hAjj : ∀ j, A j j = 1 / ((f j).card : ℝ) := by
    intro j; have := hcard j
    rw [eq_div_iff (hc0 j), mul_comm]; exact this
  have hAeq : A = avgOf f := by
    ext l j
    rw [avgOf_apply]
    by_cases h : f l = f j
    · rw [if_pos h, hfib, h, ← hAjj j]
      have := (hkey l j).mp h
      rcases h01 l j with h' | h'
      · linarith
      · exact h'
    · rw [if_neg h]
      rcases h01 l j with h' | h'
      · exact h'
      · exfalso; exact h ((hkey l j).mpr (by rw [h']; exact hpos j))
  refine ⟨f, ?_, ?_, hAeq⟩
  · intro j
    rw [hfib]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rcases hval j with h | h
    · left
      rw [hAjj j] at h
      have : ((f j).card : ℝ) = q := by
        have := congrArg (fun x : ℝ => x⁻¹) h
        simpa using this
      exact_mod_cast this
    · right
      rw [hAjj j] at h
      have : ((f j).card : ℝ) = q + 1 := by
        have := congrArg (fun x : ℝ => x⁻¹) h
        simpa using this
      exact_mod_cast this
  · have h1 := sum_inv_fib f
    have h2 : ∑ i, (1 : ℝ) / (fib f (f i) : ℝ) = ∑ j, A j j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hfib, hAjj]
    rw [h2, htr] at h1
    exact_mod_cast h1.symm

end Ga10

open Matrix Finset

namespace Ga10
open MaxDiagProduct

theorem eq_row1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) (hrank : A.rank ≤ k)
    (heq : diagProd A 1 = balancedD n k) :
    ∃ f : Fin n → Finset (Fin n), IsBal (n / k) f ∧ (univ.image f).card = k ∧ A = avgOf f := by
  classical
  have hD := balancedD_pos n k hk hkn
  have hd : 0 < diagProd A 1 := heq ▸ hD
  have hnn := (mem_rowStochastic_iff_sum.mp hA).1
  have hrow := (mem_rowStochastic_iff_sum.mp hA).2
  have hdiag := diag_pos_of_prod_pos A hnn hd
  have hq := q_pos hk hkn
  have hlog0 : Real.log (balancedD n k / diagProd A 1) = 0 := by
    rw [heq, div_self hD.ne', Real.log_one]
  have hn0 : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hp0ex : ∀ j : Fin n, ∃ i, ∀ i', A i' j ≤ A i j := fun j => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ (fun i => A i j) hn0
    exact ⟨i, fun i' => hi i' (mem_univ _)⟩
  choose p0 hp0 using hp0ex
  have hpeak0 : IsPeakChoice A p0 := fun j i => hp0 j i
  obtain ⟨hid0, hg1, hg2, hg3, hg4, -⟩ :=
    proposition_5_1 hk hkn A hA hd hrank p0 hpeak0 _ _ rfl rfl
  have hg1z : ∑ j, Real.log (A (p0 j) j / A j j) = 0 := by linarith
  have hcolmax : ∀ j, A (p0 j) j = A j j := by
    intro j
    have hx1 : ∀ j, 1 ≤ A (p0 j) j / A j j := fun j => (one_le_div (hdiag j)).mpr (hp0 j j)
    have hterm : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ Real.log (A (p0 j) j / A j j) :=
      fun j _ => Real.log_nonneg (hx1 j)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hg1z j (mem_univ _)
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · linarith [hx1 j]
    · rw [div_eq_one_iff_eq (hdiag j).ne'] at h; exact h
    · linarith [hx1 j]
  have hpeakid : IsPeakChoice A id := fun j i => by
    have := hp0 j i
    rw [hcolmax j] at this
    exact this
  have hBid : A = peakMatrix A id := by ext i j; rfl
  obtain ⟨hid, -, hg2', hg3', hg4', -, -, -, -, -⟩ :=
    proposition_5_1 hk hkn A hA hd hrank id hpeakid A (GlobalSinkhorn.colNormalize A) hBid rfl
  have hg1id : ∑ j, Real.log (A (id j) j / A j j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [id, div_self (hdiag j).ne', Real.log_one]
  have hG2 : ∑ j, Real.log (∑ i, A i j) = 0 := by linarith
  have hG3 : ∑ j, gap (n / k) (GlobalSinkhorn.colNormalize A j j) = 0 := by linarith
  -- column sums are one
  have hγpos : ∀ j, 0 < ∑ i, A i j := fun j =>
    lt_of_lt_of_le (hdiag j) (Finset.single_le_sum (fun i _ => hnn i j) (mem_univ j))
  have hγsum : ∑ j, ∑ i, A i j = n := by
    rw [Finset.sum_comm]
    simp [hrow]
  have hcol : ∀ j, ∑ i, A i j = 1 := by
    by_contra hne
    push Not at hne
    obtain ⟨j0, hj0⟩ := hne
    have hlt : ∑ j, Real.log (∑ i, A i j) < ∑ j, ((∑ i, A i j) - 1) :=
      Finset.sum_lt_sum (fun j _ => Real.log_le_sub_one_of_pos (hγpos j))
        ⟨j0, mem_univ _, Real.log_lt_sub_one_of_pos (hγpos j0) hj0⟩
    rw [Finset.sum_sub_distrib, hγsum] at hlt
    simp at hlt
    linarith
  have hCA : GlobalSinkhorn.colNormalize A = A := by
    ext i j
    simp [GlobalSinkhorn.colNormalize, hcol j]
  rw [hCA] at hG3
  have hle1 : ∀ j, A j j ≤ 1 := by
    intro j; rw [← hcol j]
    exact Finset.single_le_sum (fun i _ => hnn i j) (mem_univ j)
  have hgapnn : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ gap (n / k) (A j j) := by
    intro j _
    have := (lemma_3_1 (n / k) hq (A j j) (hdiag j) (hle1 j)).1
    unfold gap; linarith
  have hgap0 : ∀ j, gap (n / k) (A j j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg hgapnn).mp hG3 j (mem_univ _)
  have hval : ∀ j, A j j = 1 / ((n / k : ℕ) : ℝ) ∨ A j j = 1 / (((n / k : ℕ) : ℝ) + 1) := by
    intro j
    apply (lemma_3_1 (n / k) hq (A j j) (hdiag j) (hle1 j)).2.mp
    have := hgap0 j
    unfold gap at this; linarith
  have hpsi : ∀ j, fillH (A j j) = A j j := by
    intro j
    unfold fillH
    rw [fillPsi_special (n / k) hq _ (hval j), add_zero]
  -- trace equals k
  have htr : ∑ j, A j j = k := by
    have h1 : Real.log (diagProd A 1) = ∑ j, Real.log (A j j) := by
      unfold diagProd
      rw [Real.log_prod (fun j _ => by simpa using (hdiag j).ne')]
      simp
    have h2 : ∀ j, Real.log (A j j) = lam (n / k) * A j j + bet (n / k) := by
      intro j
      have := hgap0 j
      unfold gap at this
      rw [hpsi j] at this
      linarith
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heq,
      log_balancedD n k hk hkn] at h1
    have hl := lam_pos (n / k) hq
    have : lam (n / k) * (∑ j, A j j - k) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  -- Frobenius norm
  have hcolsq : ∀ j, ∑ i, A i j ^ 2 ≤ A j j := by
    intro j
    calc ∑ i, A i j ^ 2 ≤ ∑ i, A i j * A j j := Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hpeakid j i) (hnn i j)
      _ = A j j := by rw [← Finset.sum_mul, hcol j, one_mul]
  have hS : ∑ i, ∑ j, A i j ^ 2 = ∑ j, ∑ i, A i j ^ 2 := Finset.sum_comm
  have hSle : ∑ j, ∑ i, A i j ^ 2 ≤ k := by
    rw [← htr]; exact Finset.sum_le_sum fun j _ => hcolsq j
  have htrA : A.trace = k := by rw [← htr]; rfl
  have h2t := two_trace_le A
  rw [htrA, hS] at h2t
  have hrk : (A.rank : ℝ) ≤ k := by exact_mod_cast hrank
  obtain ⟨hsym, hidem⟩ := sym_idem_of_le A (by rw [hS, htrA]; linarith)
  have hcoleq : ∀ j, ∑ i, A i j ^ 2 = A j j := by
    have hsum0 : ∑ j, (A j j - ∑ i, A i j ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, htr]; linarith
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hcolsq j))).mp hsum0 j
      (mem_univ _)
    linarith
  have h01 : ∀ i j, A i j = 0 ∨ A i j = A j j := by
    intro i j
    have hsum0 : ∑ i, A i j * (A j j - A i j) = 0 := by
      have : ∑ i, A i j * (A j j - A i j) = (∑ i, A i j) * A j j - ∑ i, A i j ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hcol j, one_mul, hcoleq j, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hnn i j) (sub_nonneg.mpr (show A i j ≤ A j j from hpeakid j i)))).mp hsum0 i
      (mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  have hval' : ∀ j, A j j = 1 / ((n / k : ℕ) : ℝ) ∨ A j j = 1 / (((n / k : ℕ) : ℝ) + 1) := hval
  exact struct_lemma hq A hnn hsym hidem hdiag h01 hcol hval' htr

end Ga10

open Matrix Finset

namespace Ga10
open MaxDiagProduct

theorem form_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (τ σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    ((τ.permMatrix ℝ)ᵀ * J * τ.permMatrix ℝ * σ.permMatrix ℝ) i j
      = J (τ.symm i) (τ.symm (σ.symm j)) := by
  rw [Matrix.transpose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id]
  rfl

theorem hasForm_iff {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasForm J σ A ↔ ∃ τ : Equiv.Perm (Fin n), ∀ i j, A i j = J (τ i) (τ (σ.symm j)) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.symm, fun i j => ?_⟩
    rw [hτ, form_apply]
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.symm, ?_⟩
    ext i j
    rw [hτ, form_apply, Equiv.symm_symm]

theorem hasForm_submatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasForm J σ A ↔ HasForm J 1 (A.submatrix id σ) := by
  have h1 : ∀ x, (Equiv.symm (1 : Equiv.Perm (Fin n))) x = x := fun x => rfl
  rw [hasForm_iff, hasForm_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, fun i j => ?_⟩
    rw [Matrix.submatrix_apply, hτ, h1]
    simp
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, fun i j => ?_⟩
    have := hτ i (σ.symm j)
    rw [Matrix.submatrix_apply, h1] at this
    simpa using this

theorem hasForm_transpose {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : Jᵀ = J)
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    HasForm J σ A ↔ HasForm J σ.symm Aᵀ := by
  have hJs : ∀ a b, J a b = J b a := fun a b => by
    have := congrFun (congrFun hJ b) a
    rw [Matrix.transpose_apply] at this
    exact this
  rw [hasForm_iff, hasForm_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨σ.symm.trans τ, fun i j => ?_⟩
    rw [Matrix.transpose_apply, hτ, hJs]
    simp
  · rintro ⟨τ, hτ⟩
    refine ⟨σ.trans τ, fun i j => ?_⟩
    have := hτ j i
    rw [Matrix.transpose_apply] at this
    rw [this, hJs]
    simp

theorem diag_avgOf {n k : ℕ} {β : Type*} [DecidableEq β]
    (g : Fin n → β) (hg : IsBal (n / k) g) (hgk : (univ.image g).card = k) :
    ∏ a, avgOf g a a = balancedD n k := by
  have h1 : ∏ a, avgOf g a a = ∏ a, (1 : ℝ) / (fib g (g a) : ℝ) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [avgOf_apply, if_pos rfl]
  rw [h1, prod_inv_fib g hg, hgk]
  have hc := count_lemma g hg
  rw [hgk, Fintype.card_fin] at hc
  have hdm := Nat.div_add_mod n k
  have hcs : Fintype.card {b : ↥(univ.image g) // fib g b = n / k + 1} = n % k := by
    rw [Nat.mul_comm] at hdm
    omega
  rw [hcs]
  rfl

theorem main_row1 {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {β : Type*} [DecidableEq β]
    (g : Fin n → β) (hg : IsBal (n / k) g) (hgk : (univ.image g).card = k)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ Matrix.rowStochastic ℝ (Fin n))
    (hrank : A.rank ≤ k) :
    diagProd A 1 ≤ balancedD n k ∧ (diagProd A 1 = balancedD n k ↔ HasForm (avgOf g) 1 A) := by
  classical
  refine ⟨ineq_row1 hk hkn A hA hrank, ?_⟩
  constructor
  · intro heq
    obtain ⟨f, hf, hfk, hAf⟩ := eq_row1 hk hkn A hA hrank heq
    obtain ⟨τ, hτ⟩ := transfer f g hf hg rfl (hfk.trans hgk.symm)
    rw [hasForm_iff]
    refine ⟨τ, fun i j => ?_⟩
    subst hAf
    rw [hτ]
    rfl
  · intro hform
    rw [hasForm_iff] at hform
    obtain ⟨τ, hτ⟩ := hform
    rw [← diag_avgOf g hg hgk]
    unfold diagProd
    have : ∏ i, A i ((1 : Equiv.Perm (Fin n)) i) = ∏ i, avgOf g (τ i) (τ i) :=
      Finset.prod_congr rfl (fun i _ => by rw [hτ]; rfl)
    rw [this, Equiv.prod_comp τ (fun a => avgOf g a a)]

theorem main_row {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {β : Type*} [DecidableEq β] (g : Fin n → β)
    (hg : IsBal (n / k) g) (hgk : (univ.image g).card = k)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ Matrix.rowStochastic ℝ (Fin n))
    (hrank : A.rank ≤ k) (σ : Equiv.Perm (Fin n)) :
    diagProd A σ ≤ balancedD n k ∧ (diagProd A σ = balancedD n k ↔ HasForm (avgOf g) σ A) := by
  classical
  have hA's : A.submatrix id σ ∈ Matrix.rowStochastic ℝ (Fin n) := by
    rw [mem_rowStochastic_iff_sum] at hA ⊢
    refine ⟨fun i j => hA.1 i (σ j), fun i => ?_⟩
    rw [← hA.2 i]
    exact Equiv.sum_comp σ (fun j => A i j)
  have hr' : (A.submatrix id σ).rank ≤ k := by
    rw [show A.submatrix id σ = A.submatrix (Equiv.refl (Fin n)) σ from rfl,
      Matrix.rank_submatrix]
    exact hrank
  rw [show diagProd A σ = diagProd (A.submatrix id σ) 1 from rfl, hasForm_submatrix]
  exact main_row1 hk hkn g hg hgk _ hA's hr'

theorem main_gen {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {β : Type*} [DecidableEq β] (g : Fin n → β)
    (hg : IsBal (n / k) g) (hgk : (univ.image g).card = k)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n))
    (hrank : A.rank ≤ k) (σ : Equiv.Perm (Fin n)) :
    diagProd A σ ≤ balancedD n k ∧ (diagProd A σ = balancedD n k ↔ HasForm (avgOf g) σ A) := by
  rcases hA with hA | hA
  · exact main_row hk hkn g hg hgk A hA hrank σ
  · have hAt : Aᵀ ∈ Matrix.rowStochastic ℝ (Fin n) := by
      rw [mem_rowStochastic_iff_sum]; rw [mem_colStochastic_iff_sum] at hA
      exact ⟨fun i j => hA.1 j i, fun i => hA.2 i⟩
    have hrt : Aᵀ.rank ≤ k := by rw [Matrix.rank_transpose]; exact hrank
    have hd : diagProd A σ = diagProd Aᵀ σ.symm := by
      unfold diagProd
      rw [← Equiv.prod_comp σ (fun j => Aᵀ j (σ.symm j))]
      simp
    rw [hd, hasForm_transpose (avgOf g) (avgOf_transpose g)]
    exact main_row hk hkn g hg hgk Aᵀ hAt hrt σ.symm

end Ga10

open Matrix Finset

namespace Ga10
open MaxDiagProduct

theorem fib_sigma_fst {k : ℕ} (ρ : Fin k → ℕ) (c : Fin k) :
    fib (Sigma.fst : (Σ i, Fin (ρ i)) → Fin k) c = ρ c := by
  unfold fib
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem blockDiag_avg {k : ℕ} (ρ : Fin k → ℕ) :
    Matrix.blockDiagonal' (fun i => avgBlock (ρ i)) =
      avgOf (Sigma.fst : (Σ i, Fin (ρ i)) → Fin k) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.blockDiagonal'_apply, avgOf_apply, fib_sigma_fst]
  by_cases h : a = b
  · subst h; simp [avgBlock]
  · simp [h]

theorem avgDirectSum_eq {k : ℕ} (ρ : Fin k → ℕ) :
    avgDirectSum ρ = avgOf ((Sigma.fst : (Σ i, Fin (ρ i)) → Fin k) ∘ finSigmaFinEquiv.symm) := by
  unfold avgDirectSum; rw [blockDiag_avg, avgOf_reindex]

theorem castSize_eq {m n : ℕ} (h : m = n) {β : Type*} [DecidableEq β] (f : Fin m → β) :
    castSize h (avgOf f) = avgOf (f ∘ (finCongr h).symm) := by
  unfold castSize; rw [avgOf_reindex]

theorem fib_sum_inl {ι ι' β γ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq β] [DecidableEq γ]
    (f : ι → β) (g : ι' → γ) (b : β) : fib (Sum.map f g) (Sum.inl b) = fib f b := by
  unfold fib
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp

theorem fib_sum_inr {ι ι' β γ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq β] [DecidableEq γ]
    (f : ι → β) (g : ι' → γ) (c : γ) : fib (Sum.map f g) (Sum.inr c) = fib g c := by
  unfold fib
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp

theorem fromBlocks_avg {ι ι' β γ : Type*} [Fintype ι] [Fintype ι'] [DecidableEq β] [DecidableEq γ]
    (f : ι → β) (g : ι' → γ) :
    Matrix.fromBlocks (avgOf f) 0 0 (avgOf g) = avgOf (Sum.map f g) := by
  ext (a | a) (b | b)
  · simp [avgOf_apply, fib_sum_inl]
  · simp [avgOf_apply]
  · simp [avgOf_apply]
  · simp [avgOf_apply, fib_sum_inr]

theorem directSum_avg {a b : ℕ} {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : Fin a → β) (g : Fin b → γ) :
    directSum (avgOf f) (avgOf g) = avgOf (Sum.map f g ∘ finSumFinEquiv.symm) := by
  unfold directSum; rw [fromBlocks_avg, avgOf_reindex]

theorem one_avg {m : ℕ} : (1 : Matrix (Fin m) (Fin m) ℝ) = avgOf (id : Fin m → Fin m) := by
  ext i j
  rw [avgOf_apply, Matrix.one_apply]
  have : fib (id : Fin m → Fin m) (id i) = 1 := by
    unfold fib
    rw [Finset.card_eq_one]
    exact ⟨i, by ext l; simp⟩
  rw [this]
  simp

theorem avgBlock_avg (t : ℕ) : avgBlock t = avgOf (fun _ : Fin t => ()) := by
  ext i j
  rw [avgOf_apply]
  have : fib (fun _ : Fin t => ()) () = t := by
    unfold fib; simp
  simp [avgBlock, this]

/-- `J_{n,k}` as an averaging matrix -/
theorem balancedJ_avg (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ g : Fin n → Fin k, IsBal (n / k) g ∧ (univ.image g).card = k ∧ balancedJ n k hk = avgOf g := by
  classical
  let g0 : (Σ i, Fin (balancedParts n k i)) → Fin k := Sigma.fst
  refine ⟨(g0 ∘ finSigmaFinEquiv.symm) ∘ (finCongr (sum_balancedParts n k hk)).symm, ?_, ?_, ?_⟩
  · apply isBal_comp_equiv
    apply isBal_comp_equiv
    intro x
    rw [fib_sigma_fst]
    unfold balancedParts
    split_ifs <;> simp
  · rw [image_comp_equiv, image_comp_equiv]
    have : univ.image g0 = univ := by
      apply Finset.eq_univ_of_forall
      intro c
      have hq := q_pos hk hkn
      have : 0 < balancedParts n k c := by
        unfold balancedParts; split_ifs <;> omega
      exact Finset.mem_image.mpr ⟨⟨c, ⟨0, this⟩⟩, mem_univ _, rfl⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  · unfold balancedJ
    rw [avgDirectSum_eq, castSize_eq]

end Ga10

open Matrix Finset

namespace Ga10
open MaxDiagProduct

theorem rowNorm_facts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ i, 0 < ∑ j, A i j) :
    GlobalSinkhorn.rowNormalize A ∈ Matrix.rowStochastic ℝ (Fin n) ∧
      (GlobalSinkhorn.rowNormalize A).rank = A.rank ∧
      ∀ σ : Equiv.Perm (Fin n), diagProd A σ = rowSumProd A * diagProd (GlobalSinkhorn.rowNormalize A) σ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (hA i j) (hpos i).le, fun i => ?_⟩
    simp only [GlobalSinkhorn.rowNormalize]
    rw [← Finset.sum_div, div_self (hpos i).ne']
  · have h : GlobalSinkhorn.rowNormalize A = Matrix.diagonal (fun i => (∑ j, A i j)⁻¹) * A := by
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [GlobalSinkhorn.rowNormalize]
      rw [div_eq_inv_mul]
    rw [h]
    apply Matrix.rank_mul_eq_right_of_isUnit_det
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hpos i).ne'
  · intro σ
    unfold diagProd rowSumProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [GlobalSinkhorn.rowNormalize]
    field_simp [(hpos i).ne']

theorem colNorm_facts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ j, 0 < ∑ i, A i j) :
    GlobalSinkhorn.colNormalize A ∈ Matrix.colStochastic ℝ (Fin n) ∧
      (GlobalSinkhorn.colNormalize A).rank = A.rank ∧
      ∀ σ : Equiv.Perm (Fin n), diagProd A σ = colSumProd A * diagProd (GlobalSinkhorn.colNormalize A) σ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_colStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (hA i j) (hpos j).le, fun j => ?_⟩
    simp only [GlobalSinkhorn.colNormalize]
    rw [← Finset.sum_div, div_self (hpos j).ne']
  · have h : GlobalSinkhorn.colNormalize A = A * Matrix.diagonal (fun j => (∑ i, A i j)⁻¹) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [GlobalSinkhorn.colNormalize]
      rw [div_eq_mul_inv]
    rw [h]
    apply Matrix.rank_mul_eq_left_of_isUnit_det
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hpos i).ne'
  · intro σ
    unfold diagProd colSumProd
    rw [← Equiv.prod_comp σ (fun j => ∑ i, A i j), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [GlobalSinkhorn.colNormalize]
    field_simp [(hpos (σ i)).ne']

end Ga10

open Ga10 in
theorem solution {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrank : A.rank ≤ k) :
    -- Part 1: the stochastic bound, its equality cases, and the rank of the extremal matrices
    ((A ∈ Matrix.rowStochastic ℝ (Fin n) ∨ A ∈ Matrix.colStochastic ℝ (Fin n)) →
      MaxDiagProduct.diagProd A σ ≤ MaxDiagProduct.balancedD n k ∧
      (MaxDiagProduct.diagProd A σ = MaxDiagProduct.balancedD n k ↔ MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ A)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ M → M.rank = k) ∧
    -- Part 2: the homogeneous bound (1.6)
    MaxDiagProduct.diagProd A σ ≤ MaxDiagProduct.balancedD n k * min (MaxDiagProduct.rowSumProd A) (MaxDiagProduct.colSumProd A) ∧
    -- a zero row or a zero column gives equality
    (((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) →
      MaxDiagProduct.diagProd A σ = MaxDiagProduct.balancedD n k * min (MaxDiagProduct.rowSumProd A) (MaxDiagProduct.colSumProd A)) ∧
    -- equality cases when every row sum and every column sum is positive
    ((∀ i, 0 < ∑ j, A i j) → (∀ j, 0 < ∑ i, A i j) →
      (MaxDiagProduct.rowSumProd A < MaxDiagProduct.colSumProd A →
        (MaxDiagProduct.diagProd A σ = MaxDiagProduct.balancedD n k * min (MaxDiagProduct.rowSumProd A) (MaxDiagProduct.colSumProd A) ↔
          MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A))) ∧
      (MaxDiagProduct.colSumProd A < MaxDiagProduct.rowSumProd A →
        (MaxDiagProduct.diagProd A σ = MaxDiagProduct.balancedD n k * min (MaxDiagProduct.rowSumProd A) (MaxDiagProduct.colSumProd A) ↔
          MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A))) ∧
      (MaxDiagProduct.rowSumProd A = MaxDiagProduct.colSumProd A →
        (MaxDiagProduct.diagProd A σ = MaxDiagProduct.balancedD n k * min (MaxDiagProduct.rowSumProd A) (MaxDiagProduct.colSumProd A) ↔
          MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A) ∧
          MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A)) ∧
        (MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A) ↔
          MaxDiagProduct.HasForm (MaxDiagProduct.balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A)))) := by
  open MaxDiagProduct in
  obtain ⟨g, hg, hgk, hJ⟩ := balancedJ_avg n k hk hkn
  have P1 : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (B ∈ Matrix.rowStochastic ℝ (Fin n) ∨ B ∈ Matrix.colStochastic ℝ (Fin n)) → B.rank ≤ k →
      diagProd B σ ≤ balancedD n k ∧ (diagProd B σ = balancedD n k ↔ HasForm (balancedJ n k hk) σ B) := by
    intro B hB hBr
    rw [hJ]
    exact main_gen hk hkn g hg hgk B hB hBr σ
  have hD := balancedD_pos n k hk hkn
  have hR0 : 0 ≤ rowSumProd A := Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  have hC0 : 0 ≤ colSumProd A := Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun i _ => hA i j
  -- zero row / zero column
  have hzero : ((∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)) →
      diagProd A σ = 0 ∧ min (rowSumProd A) (colSumProd A) = 0 := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · refine ⟨Finset.prod_eq_zero (Finset.mem_univ i) (hi _), ?_⟩
      have : rowSumProd A = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [this]; exact min_eq_left hC0
    · refine ⟨Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) (by simp [hj]), ?_⟩
      have : colSumProd A = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [this]; exact min_eq_right hR0
  have hzrow : ∀ i, ¬ (0 < ∑ j, A i j) → ∀ j, A i j = 0 := by
    intro i hi j
    have h0 : ∑ j, A i j = 0 := le_antisymm (not_lt.mp hi) (Finset.sum_nonneg fun j _ => hA i j)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hA i j)).mp h0 j (Finset.mem_univ _)
  have hzcol : ∀ j, ¬ (0 < ∑ i, A i j) → ∀ i, A i j = 0 := by
    intro j hj i
    have h0 : ∑ i, A i j = 0 := le_antisymm (not_lt.mp hj) (Finset.sum_nonneg fun i _ => hA i j)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA i j)).mp h0 i (Finset.mem_univ _)
  refine ⟨fun hst => P1 A hst hrank, ?_, ?_, ?_, ?_⟩
  · intro M hM
    rw [hJ, hasForm_iff] at hM
    obtain ⟨τ, hτ⟩ := hM
    have : M = (avgOf g).submatrix τ (σ.symm.trans τ) := by
      ext i j; rw [hτ]; rfl
    rw [this, Matrix.rank_submatrix, rank_avgOf, hgk]
  · by_cases hr : ∀ i, 0 < ∑ j, A i j
    · by_cases hc : ∀ j, 0 < ∑ i, A i j
      · obtain ⟨hr1, hr2, hr3⟩ := rowNorm_facts A hA hr
        obtain ⟨hc1, hc2, hc3⟩ := colNorm_facts A hA hc
        have e1 := (P1 _ (Or.inl hr1) (hr2 ▸ hrank)).1
        have e2 := (P1 _ (Or.inr hc1) (hc2 ▸ hrank)).1
        rw [mul_min_of_nonneg _ _ hD.le]
        refine le_min ?_ ?_
        · rw [hr3 σ, mul_comm (balancedD n k)]
          exact mul_le_mul_of_nonneg_left e1 hR0
        · rw [hc3 σ, mul_comm (balancedD n k)]
          exact mul_le_mul_of_nonneg_left e2 hC0
      · push Not at hc
        obtain ⟨j, hj⟩ := hc
        obtain ⟨h1, h2⟩ := hzero (Or.inr ⟨j, hzcol j (not_lt.mpr hj)⟩)
        rw [h1, h2, mul_zero]
    · push Not at hr
      obtain ⟨i, hi⟩ := hr
      obtain ⟨h1, h2⟩ := hzero (Or.inl ⟨i, hzrow i (not_lt.mpr hi)⟩)
      rw [h1, h2, mul_zero]
  · intro h
    obtain ⟨h1, h2⟩ := hzero h
    rw [h1, h2, mul_zero]
  · intro hr hc
    obtain ⟨hr1, hr2, hr3⟩ := rowNorm_facts A hA hr
    obtain ⟨hc1, hc2, hc3⟩ := colNorm_facts A hA hc
    have e1 := (P1 _ (Or.inl hr1) (hr2 ▸ hrank)).2
    have e2 := (P1 _ (Or.inr hc1) (hc2 ▸ hrank)).2
    have hRpos : 0 < rowSumProd A := Finset.prod_pos fun i _ => hr i
    have hCpos : 0 < colSumProd A := Finset.prod_pos fun j _ => hc j
    have kr : diagProd A σ = balancedD n k * rowSumProd A ↔
        diagProd (GlobalSinkhorn.rowNormalize A) σ = balancedD n k := by
      rw [hr3 σ, mul_comm (balancedD n k)]
      exact mul_right_inj' hRpos.ne'
    have kc : diagProd A σ = balancedD n k * colSumProd A ↔
        diagProd (GlobalSinkhorn.colNormalize A) σ = balancedD n k := by
      rw [hc3 σ, mul_comm (balancedD n k)]
      exact mul_right_inj' hCpos.ne'
    refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => ?_⟩
    · rw [min_eq_left hlt.le, kr, e1]
    · rw [min_eq_right hlt.le, kc, e2]
    · have k1 : diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.rowNormalize A) := by
        rw [min_eq_left heq.le, kr, e1]
      have k2 : diagProd A σ = balancedD n k * min (rowSumProd A) (colSumProd A) ↔
          HasForm (balancedJ n k hk) σ (GlobalSinkhorn.colNormalize A) := by
        rw [min_eq_right heq.ge, kc, e2]
      refine ⟨⟨fun h => ⟨k1.mp h, k2.mp h⟩, fun h => k1.mpr h.1⟩, k1.symm.trans k2⟩
