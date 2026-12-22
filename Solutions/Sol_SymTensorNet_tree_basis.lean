import Mathlib
import Definitions.Def_SymTensorNet_StructuralTensor

open Matrix
open SymTensorNet
universe u v w z
open scoped Kronecker

namespace CoreSTN

set_option linter.unusedSectionVars false

/-! ### Schur's lemma -/

theorem schur_ne {G : Type*} [Group G] {m n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (σ : G →* Matrix.unitaryGroup (Fin n) ℂ) (hρ : IsIrrep ρ) (hσ : IsIrrep σ)
    (hne : ¬ RepEquiv ρ σ) (M : Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ g, (ρ g : Matrix (Fin m) (Fin m) ℂ) * M = M * (σ g : Matrix (Fin n) (Fin n) ℂ)) :
    M = 0 := by
  by_contra hM
  apply hne
  have hk := hσ.2 (LinearMap.ker (Matrix.toLin' M)) (by
    intro g v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← h g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  have hr := hρ.2 (LinearMap.range (Matrix.toLin' M)) (by
    rintro g v ⟨w, rfl⟩
    refine ⟨(σ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ w, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h g])
  have hM' : Matrix.toLin' M ≠ 0 := fun h0 => hM (by simpa using h0)
  have hk' : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    rcases hk with hk | hk
    · exact hk
    · exact absurd (LinearMap.ker_eq_top.mp hk) hM'
  have hr' : LinearMap.range (Matrix.toLin' M) = ⊤ := by
    rcases hr with hr | hr
    · exact absurd (LinearMap.range_eq_bot.mp hr) hM'
    · exact hr
  let e := LinearEquiv.ofBijective (Matrix.toLin' M)
    ⟨LinearMap.ker_eq_bot.mp hk', LinearMap.range_eq_top.mp hr'⟩
  have he : (e : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) = Matrix.toLin' M := by ext; rfl
  refine ⟨M, LinearMap.toMatrix' (e.symm : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)), ?_, ?_, h⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← he, Matrix.toLin'_one]
    ext; simp
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← he, Matrix.toLin'_one]
    ext; simp

theorem schur_eq {G : Type*} [Group G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (hρ : IsIrrep ρ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hcomm : ∀ g, (ρ g : Matrix (Fin d) (Fin d) ℂ) * H = H * (ρ g : Matrix (Fin d) (Fin d) ℂ)) :
    ∃ μ : ℂ, H = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hd := hρ.1
  have : Nontrivial (Fin d → ℂ) := ⟨⟨0, Function.update 0 ⟨0, hd⟩ 1, by
    intro h0
    have := congrFun h0 ⟨0, hd⟩
    simp at this⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' H)
  obtain ⟨v0, hv0⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  have hinv : ∀ (g : G), ∀ v ∈ Module.End.eigenspace (Matrix.toLin' H) μ,
      (ρ g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' H) μ := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hcomm g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have hE : Module.End.eigenspace (Matrix.toLin' H) μ = ⊤ := by
    rcases hρ.2 (Module.End.eigenspace (Matrix.toLin' H) μ) hinv with h1 | h1
    · exfalso
      have := Module.End.mem_eigenspace_iff.mpr hv0.apply_eq_smul
      rw [h1] at this
      exact hv0.2 (by simpa using this)
    · exact h1
  ext i j
  have hj := (Module.End.mem_eigenspace_iff).mp (hE ▸ Submodule.mem_top :
    Pi.single j (1:ℂ) ∈ Module.End.eigenspace (Matrix.toLin' H) μ)
  have := congrFun hj i
  simp [Pi.single_apply, Matrix.one_apply] at this ⊢
  rw [this]

/-! ### Coupled bases -/

/-- A coupled basis of the representation `U`. -/
structure CB {G : Type*} [Group G] (C : IrrepCatalogue G) {I L : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] (U : G → Matrix I I ℂ) (out : L → C.Charge)
    (W : (l : L) → Matrix I (Fin (C.dim (out l))) ℂ) : Prop where
  int : ∀ l g, U g * W l = W l * (C.rep (out l) g : Matrix (Fin (C.dim (out l))) (Fin (C.dim (out l))) ℂ)
  iso : ∀ l, (W l)ᴴ * W l = 1
  orth : ∀ l l', l ≠ l' → (W l)ᴴ * W l' = 0
  comp : ∑ l, W l * (W l)ᴴ = 1

/-- Casted block. -/
def Wc {G : Type*} [Group G] {C : IrrepCatalogue G} {I L : Type*} {out : L → C.Charge}
    (W : (l : L) → Matrix I (Fin (C.dim (out l))) ℂ) (c : C.Charge) (l : {l : L // out l = c}) :
    Matrix I (Fin (C.dim c)) ℂ :=
  Matrix.of fun i o => W l.1 i (Fin.cast (congrArg C.dim l.2.symm) o)

section
variable {G : Type*} [Group G] {C : IrrepCatalogue G} {I L : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] {U : G → Matrix I I ℂ} {out : L → C.Charge}
    {W : (l : L) → Matrix I (Fin (C.dim (out l))) ℂ}

theorem CB.adj (h : CB C U out W) (l : L) (g : G) :
    (W l)ᴴ * U g = (C.rep (out l) g : Matrix (Fin (C.dim (out l))) (Fin (C.dim (out l))) ℂ) * (W l)ᴴ := by
  calc (W l)ᴴ * U g = (W l)ᴴ * (U g * ∑ l', W l' * (W l')ᴴ) := by rw [h.comp, Matrix.mul_one]
    _ = ∑ l', ((W l)ᴴ * W l') * ((C.rep (out l') g : Matrix (Fin (C.dim (out l'))) (Fin (C.dim (out l'))) ℂ) * (W l')ᴴ) := by
        rw [Matrix.mul_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [← Matrix.mul_assoc (U g), h.int l' g]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Finset.sum_eq_single l]
        · rw [h.iso, Matrix.one_mul]
        · intro l' _ hl
          rw [h.orth l l' (Ne.symm hl), Matrix.zero_mul]
        · simp

theorem CB.wc_int (h : CB C U out W) (c : C.Charge) (l : {l : L // out l = c}) (g : G) :
    U g * Wc W c l = Wc W c l * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) := by
  obtain ⟨l, rfl⟩ := l
  exact h.int l g

theorem CB.wc_orth (h : CB C U out W) (c : C.Charge) (l l' : {l : L // out l = c}) :
    (Wc W c l)ᴴ * Wc W c l' = if l = l' then 1 else 0 := by
  split_ifs with hl
  · subst hl
    obtain ⟨l, rfl⟩ := l
    exact h.iso l
  · obtain ⟨l, rfl⟩ := l
    obtain ⟨l', hl'⟩ := l'
    have h1 := h.orth l l' (fun e => hl (Subtype.ext e))
    ext i j
    have := congrFun (congrFun h1 i) (Fin.cast (congrArg C.dim hl'.symm) j)
    exact this

theorem CB.span (h : CB C U out W) (c : C.Charge) (X : Matrix I (Fin (C.dim c)) ℂ)
    (hX : ∀ g, U g * X = X * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)) :
    ∃ lam : {l : L // out l = c} → ℂ, X = ∑ l, lam l • Wc W c l := by
  have h1 : ∀ l : {l : L // out l = c}, ∃ μ : ℂ, (Wc W c l)ᴴ * X = μ • (1 : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) := by
    rintro ⟨l, rfl⟩
    refine schur_eq (C.rep (out l)) (C.irrep _) _ fun g => ?_
    change _ * ((W l)ᴴ * X) = ((W l)ᴴ * X) * _
    rw [Matrix.mul_assoc, ← hX g, ← Matrix.mul_assoc, ← h.adj, Matrix.mul_assoc]
  have h2 : ∀ l, out l ≠ c → (W l)ᴴ * X = 0 := by
    intro l hl
    refine schur_ne (C.rep (out l)) (C.rep c) (C.irrep _) (C.irrep _) (C.inequiv _ _ hl) _ fun g => ?_
    rw [Matrix.mul_assoc, ← hX g, ← Matrix.mul_assoc, ← h.adj, Matrix.mul_assoc]
  choose lam hlam using h1
  refine ⟨lam, ?_⟩
  calc X = ∑ l, W l * ((W l)ᴴ * X) := by
        simp only [← Matrix.mul_assoc]
        rw [← Matrix.sum_mul, h.comp, Matrix.one_mul]
    _ = ∑ l ∈ Finset.univ.filter (fun l => out l = c), W l * ((W l)ᴴ * X) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with hl
        · rfl
        · rw [h2 l hl, Matrix.mul_zero]
    _ = ∑ l : {l : L // out l = c}, W l.1 * ((W l.1)ᴴ * X) :=
        Finset.sum_subtype _ (by simp) (fun l => W l * ((W l)ᴴ * X))
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have : W l.1 * ((W l.1)ᴴ * X) = Wc W c l * ((Wc W c l)ᴴ * X) := by
          obtain ⟨l, rfl⟩ := l
          rfl
        rw [this, hlam l, Matrix.mul_smul, Matrix.mul_one]

theorem CB.coeff (h : CB C U out W) (c : C.Charge) (lam : {l : L // out l = c} → ℂ)
    (l : {l : L // out l = c}) :
    (Wc W c l)ᴴ * (∑ l', lam l' • Wc W c l') = lam l • (1 : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) := by
  rw [Matrix.mul_sum, Finset.sum_eq_single l]
  · rw [Matrix.mul_smul, h.wc_orth, if_pos rfl]
  · intro l' _ hl
    rw [Matrix.mul_smul, h.wc_orth, if_neg (Ne.symm hl), smul_zero]
  · simp

theorem CB.existsUnique (h : CB C U out W) (c : C.Charge) (X : Matrix I (Fin (C.dim c)) ℂ)
    (hX : ∀ g, U g * X = X * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)) :
    ∃! lam : {l : L // out l = c} → ℂ, X = ∑ l, lam l • Wc W c l := by
  obtain ⟨lam, hl⟩ := h.span c X hX
  refine ⟨lam, hl, ?_⟩
  intro lam' hl'
  funext l
  have h1 := h.coeff c lam l
  have h2 := h.coeff c lam' l
  rw [← hl] at h1
  rw [← hl'] at h2
  have := congrFun (congrFun (h1.symm.trans h2) ⟨0, (C.irrep c).1⟩) ⟨0, (C.irrep c).1⟩
  simpa using this.symm

theorem CB.relabel {L' : Type*} [Fintype L'] (h : CB C U out W) (e : L' ≃ L) :
    CB C U (fun l => out (e l)) (fun l => W (e l)) where
  int l g := h.int _ g
  iso l := h.iso _
  orth l l' hl := h.orth _ _ (fun hh => hl (e.injective hh))
  comp := by rw [← h.comp]; exact Equiv.sum_comp e (fun l => W l * (W l)ᴴ)

end

theorem cb_leaf {G : Type*} [Group G] (C : IrrepCatalogue G) (a : C.Charge) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (U : G → Matrix κ κ ℂ) (B : Matrix κ (Fin (C.dim a)) ℂ)
    (h1 : Bᴴ * B = 1) (h2 : B * Bᴴ = 1)
    (h3 : ∀ g, U g * B = B * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)) :
    CB C U (fun _ : PUnit.{v+1} => a) (fun _ => B) where
  int _ g := h3 g
  iso _ := h1
  orth l l' h := absurd (Subsingleton.elim l l') h
  comp := by simpa using h2

theorem cb_unit {G : Type u} [Group G] (F : FusionData.{u, v} G) :
    CB F.toIrrepCatalogue (fun _ : G => (1 : Matrix Unit Unit ℂ)) (fun _ : PUnit.{v+1} => F.unit)
      (fun _ => Matrix.of fun _ _ => 1) := by
  have hs : Subsingleton (Fin (F.dim F.unit)) := by rw [F.dim_unit]; infer_instance
  have hc : (Fintype.card (Fin (F.dim F.unit)) : ℂ) = 1 := by rw [Fintype.card_fin, F.dim_unit]; simp
  refine cb_leaf _ _ _ _ ?_ ?_ ?_
  · ext i j
    rw [Subsingleton.elim i j]
    simp [Matrix.mul_apply]
  · ext i j
    simp [Matrix.mul_apply, F.dim_unit]
  · intro g
    rw [F.rep_unit, Matrix.one_mul, Matrix.mul_one]

theorem cb_fuse {G : Type u} [Group G] (F : FusionData.{u, v} G) {I₁ I₂ L₁ L₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {U₁ : G → Matrix I₁ I₁ ℂ} {U₂ : G → Matrix I₂ I₂ ℂ} {o₁ : L₁ → F.Charge} {o₂ : L₂ → F.Charge}
    {W₁ : (l : L₁) → Matrix I₁ (Fin (F.dim (o₁ l))) ℂ} {W₂ : (l : L₂) → Matrix I₂ (Fin (F.dim (o₂ l))) ℂ}
    (h₁ : CB F.toIrrepCatalogue U₁ o₁ W₁) (h₂ : CB F.toIrrepCatalogue U₂ o₂ W₂) :
    CB F.toIrrepCatalogue (fun g => U₁ g ⊗ₖ U₂ g)
      (fun l : (Σ (l₁ : L₁) (l₂ : L₂), F.Chan (o₁ l₁) (o₂ l₂)) => F.out l.2.2)
      (fun l => (W₁ l.1 ⊗ₖ W₂ l.2.1) * F.iso l.2.2) where
  int := by
    rintro ⟨l₁, l₂, κ⟩ g
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h₁.int, h₂.int, Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, F.iso_intertwine, Matrix.mul_assoc]
  iso := by
    rintro ⟨l₁, l₂, κ⟩
    dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (F.iso κ), ← Matrix.mul_kronecker_mul, h₁.iso, h₂.iso,
      Matrix.one_kronecker_one, Matrix.one_mul, F.iso_isometry]
  orth := by
    rintro ⟨l₁, l₂, κ⟩ ⟨l₁', l₂', κ'⟩ hne
    dsimp only
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (F.iso κ'), ← Matrix.mul_kronecker_mul]
    by_cases e1 : l₁ = l₁'
    · subst e1
      by_cases e2 : l₂ = l₂'
      · subst e2
        have e3 : κ ≠ κ' := by rintro rfl; exact hne rfl
        rw [h₁.iso, h₂.iso, Matrix.one_kronecker_one, Matrix.one_mul, F.iso_orthogonal _ _ e3]
      · rw [h₂.orth _ _ e2, Matrix.kronecker_zero, Matrix.zero_mul, Matrix.mul_zero]
    · rw [h₁.orth _ _ e1, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  comp := by
    rw [Fintype.sum_sigma]
    have : ∀ l₁ : L₁, ∑ y : (Σ l₂ : L₂, F.Chan (o₁ l₁) (o₂ l₂)),
        ((W₁ l₁ ⊗ₖ W₂ y.1) * F.iso y.2) * ((W₁ l₁ ⊗ₖ W₂ y.1) * F.iso y.2)ᴴ
        = (W₁ l₁ * (W₁ l₁)ᴴ) ⊗ₖ (1 : Matrix I₂ I₂ ℂ) := by
      intro l₁
      rw [Fintype.sum_sigma, ← h₂.comp]
      have h3 : ∀ l₂ : L₂, ∑ κ : F.Chan (o₁ l₁) (o₂ l₂),
          ((W₁ l₁ ⊗ₖ W₂ l₂) * F.iso κ) * ((W₁ l₁ ⊗ₖ W₂ l₂) * F.iso κ)ᴴ
          = (W₁ l₁ * (W₁ l₁)ᴴ) ⊗ₖ (W₂ l₂ * (W₂ l₂)ᴴ) := by
        intro l₂
        calc _ = ∑ κ : F.Chan (o₁ l₁) (o₂ l₂),
              (W₁ l₁ ⊗ₖ W₂ l₂) * ((F.iso κ * (F.iso κ)ᴴ) * (W₁ l₁ ⊗ₖ W₂ l₂)ᴴ) := by
                refine Finset.sum_congr rfl fun κ _ => ?_
                rw [Matrix.conjTranspose_mul]
                simp only [Matrix.mul_assoc]
          _ = _ := by
                rw [← Matrix.mul_sum, ← Matrix.sum_mul, F.iso_complete, Matrix.one_mul,
                  Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      dsimp only
      simp only [h3]
      ext ⟨i, i'⟩ ⟨j, j'⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    dsimp only at this ⊢
    simp only [this]
    rw [← Matrix.one_kronecker_one, ← h₁.comp]
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-! ### Orthogonal bases of invariant tensors -/

/-- `Q` is an orthogonal basis, with common square norm `d`, of the invariants of `U`. -/
structure IB {G : Type*} {N L : Type*} [Fintype N] [Fintype L] [DecidableEq L]
    (U : G → Matrix N N ℂ) (d : ℕ) (Q : L → N → ℂ) : Prop where
  pos : 0 < d
  inv : ∀ l g, U g *ᵥ Q l = Q l
  orth : ∀ l l', ∑ n, star (Q l n) * Q l' n = if l = l' then (d : ℂ) else 0
  span : ∀ X : N → ℂ, (∀ g, U g *ᵥ X = X) → ∃ c : L → ℂ, ∀ n, X n = ∑ l, c l * Q l n

section
variable {G : Type*} {N L : Type*} [Fintype N] [Fintype L] [DecidableEq L]
    {U : G → Matrix N N ℂ} {d : ℕ} {Q : L → N → ℂ}

theorem IB.ne (h : IB U d Q) : (d : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'

theorem IB.coeff (h : IB U d Q) (c : L → ℂ) (l : L) :
    ∑ n, star (Q l n) * (∑ l', c l' * Q l' n) = c l * d := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ l', ∑ n, star (Q l n) * (c l' * Q l' n) = c l' * (if l = l' then (d : ℂ) else 0) := by
    intro l'
    rw [← h.orth l l', Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [Finset.sum_congr rfl fun l' _ => this l']
  simp

theorem IB.inv_comb (h : IB U d Q) (c : L → ℂ) (g : G) :
    U g *ᵥ (fun n => ∑ l, c l * Q l n) = fun n => ∑ l, c l * Q l n := by
  have : (fun n => ∑ l, c l * Q l n) = ∑ l, c l • Q l := by
    ext n; simp [Finset.sum_apply]
  rw [this, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mulVec_smul, h.inv]

theorem IB.uniq (h : IB U d Q) (c c' : L → ℂ)
    (hc : ∀ n, ∑ l, c l * Q l n = ∑ l, c' l * Q l n) : c = c' := by
  funext l
  have h1 := h.coeff c l
  simp only [hc] at h1
  rw [h.coeff c' l] at h1
  exact (mul_right_cancel₀ h.ne h1).symm

theorem IB.existsUnique (h : IB U d Q) (X : N → ℂ) (hX : ∀ g, U g *ᵥ X = X) :
    ∃! c : L → ℂ, ∀ n, X n = ∑ l, c l * Q l n := by
  obtain ⟨c, hc⟩ := h.span X hX
  exact ⟨c, hc, fun c' hc' => h.uniq _ _ fun n => (hc' n).symm.trans (hc n)⟩

theorem IB.reindex {N' : Type*} [Fintype N'] (h : IB U d Q) (e : N' ≃ N) (U' : G → Matrix N' N' ℂ)
    (Q' : L → N' → ℂ) (hU : ∀ g i j, U' g i j = U g (e i) (e j)) (hQ : ∀ l i, Q' l i = Q l (e i)) :
    IB U' d Q' where
  pos := h.pos
  inv l g := by
    ext i
    have h1 := congrFun (h.inv l g) (e i)
    rw [hQ, ← h1]
    simp only [Matrix.mulVec, dotProduct, hU, hQ]
    exact Equiv.sum_comp e (fun j => U g (e i) j * Q l j)
  orth l l' := by
    rw [← h.orth l l', ← Equiv.sum_comp e]
    simp only [hQ]
  span X hX := by
    obtain ⟨c, hc⟩ := h.span (fun n => X (e.symm n)) (by
      intro g
      ext n
      have := congrFun (hX g) (e.symm n)
      rw [← this]
      simp only [Matrix.mulVec, dotProduct, hU, Equiv.apply_symm_apply]
      rw [← Equiv.sum_comp e]
      simp)
    refine ⟨c, fun i => ?_⟩
    have := hc (e i)
    simpa [hQ] using this

/-- The change of basis between two such bases. -/
noncomputable def Fmat {L' : Type*} (d : ℕ) (Q : L → N → ℂ) (Q' : L' → N → ℂ) : Matrix L L' ℂ :=
  Matrix.of fun l l' => (∑ n, star (Q l n) * Q' l' n) / d

theorem Fmat_star {L' : Type*} (d : ℕ) (Q : L → N → ℂ) (Q' : L' → N → ℂ) :
    (Fmat d Q Q')ᴴ = Fmat d Q' Q := by
  ext l' l
  simp [Fmat, Matrix.conjTranspose_apply, mul_comm]

variable {L' : Type*} [Fintype L'] [DecidableEq L'] {Q' : L' → N → ℂ}

theorem IB.fmove (h : IB U d Q) (h' : IB U d Q') (l' : L') (n : N) :
    Q' l' n = ∑ l, Fmat d Q Q' l l' * Q l n := by
  obtain ⟨c, hc⟩ := h.span (Q' l') (h'.inv l')
  rw [hc n]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have h1 := h.coeff c l
  simp only [← hc] at h1
  simp only [Fmat, Matrix.of_apply, h1]
  rw [mul_div_cancel_right₀ _ h.ne]

theorem IB.fmove_unit (h : IB U d Q) (h' : IB U d Q') :
    (Fmat d Q Q')ᴴ * Fmat d Q Q' = 1 := by
  rw [Fmat_star]
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∑ n, star (Q' i n) * Q' j n = ∑ l, Fmat d Q' Q i l * Fmat d Q Q' l j * d := by
    simp only [h.fmove h' j, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : Fmat d Q' Q i l * d = ∑ n, star (Q' i n) * Q l n := by
      simp only [Fmat, Matrix.of_apply]
      rw [div_mul_cancel₀ _ h.ne]
    rw [mul_right_comm, this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h'.orth, ← Finset.sum_mul] at h1
  have h2 := h.ne
  rw [Matrix.one_apply]
  split_ifs at h1 ⊢ with hij
  · exact mul_right_cancel₀ h2 (by rw [← h1, one_mul])
  · exact mul_right_cancel₀ h2 (by rw [← h1, zero_mul])

theorem IB.fmove_unit' (h : IB U d Q) (h' : IB U d Q') :
    Fmat d Q Q' * (Fmat d Q Q')ᴴ = 1 := by
  have := h'.fmove_unit h
  rwa [Fmat_star] at this ⊢

theorem IB.fmove_coeff (h : IB U d Q) (h' : IB U d Q') (P : L → ℂ) (P' : L' → ℂ)
    (hP : ∀ n, ∑ l, P l * Q l n = ∑ l, P' l * Q' l n) (l' : L') :
    P' l' = ∑ l, star (Fmat d Q Q' l l') * P l := by
  have h1 := h'.coeff P' l'
  simp only [← hP] at h1
  refine mul_right_cancel₀ h.ne (h1.symm.trans ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : star (Fmat d Q Q' l l') = Fmat d Q' Q l' l := by
    rw [← Fmat_star d Q Q']; rfl
  have : Fmat d Q' Q l' l * d = ∑ n, star (Q' l' n) * Q l n := by
    simp only [Fmat, Matrix.of_apply]
    rw [div_mul_cancel₀ _ h.ne]
  rw [h2, mul_right_comm, this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by ring

end

theorem kron_mulVec {I κ : Type*} [Fintype I] [Fintype κ] (A : Matrix I I ℂ) (B : Matrix κ κ ℂ)
    (X : Matrix I κ ℂ) (p : I × κ) :
    ((A ⊗ₖ B) *ᵥ (fun q : I × κ => X q.1 q.2)) p = (A * X * Bᵀ) p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem CB.toIB {G : Type*} [Group G] {C : IrrepCatalogue G} {I L : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] {U : G → Matrix I I ℂ} {out : L → C.Charge}
    {W : (l : L) → Matrix I (Fin (C.dim (out l))) ℂ} (h : CB C U out W) (c : C.Charge)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (V : G → Matrix κ κ ℂ) (R : Matrix (Fin (C.dim c)) κ ℂ)
    (h1 : R * Rᴴ = 1) (h2 : Rᴴ * R = 1)
    (hR : ∀ g, R * (V g)ᵀ = (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)ᴴ * R) :
    IB (fun g => U g ⊗ₖ V g) (C.dim c)
      (fun (l : {l : L // out l = c}) (p : I × κ) => (Wc W c l * R) p.1 p.2) where
  pos := (C.irrep c).1
  inv l g := by
    ext p
    have hu : (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) *
        (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (C.rep c g).2
    rw [kron_mulVec, ← Matrix.mul_assoc, h.wc_int, Matrix.mul_assoc, Matrix.mul_assoc, hR,
      ← Matrix.mul_assoc _ _ R, hu, Matrix.one_mul]
  orth l l' := by
    have e1 : ∑ p : I × κ, star ((Wc W c l * R) p.1 p.2) * (Wc W c l' * R) p.1 p.2
        = Matrix.trace ((Wc W c l * R)ᴴ * (Wc W c l' * R)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply (M := (Wc W c l * R)ᴴ)]
      rfl
    rw [e1, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ R, h.wc_orth]
    split_ifs with hl
    · rw [Matrix.one_mul, Matrix.trace_mul_comm, h1]; simp
    · simp
  span X hX := by
    let Xm : Matrix I κ ℂ := Matrix.of fun i k => X (i, k)
    have hXm : ∀ g, U g * Xm * (V g)ᵀ = Xm := by
      intro g
      ext i k
      have := congrFun (hX g) (i, k)
      rw [← kron_mulVec (U g) (V g) Xm (i, k)]
      exact this
    have hY : ∀ g, U g * (Xm * Rᴴ) = (Xm * Rᴴ) * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) := by
      intro g
      have hu : (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)ᴴ *
          (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (C.rep c g).2
      have hV : (V g)ᵀ * (Rᴴ * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)) = Rᴴ := by
        calc _ = Rᴴ * R * (V g)ᵀ * (Rᴴ * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)) := by
              rw [h2, Matrix.one_mul]
          _ = Rᴴ * ((C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ)ᴴ * ((R * Rᴴ) *
                (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ))) := by
              rw [Matrix.mul_assoc Rᴴ, hR]; simp only [Matrix.mul_assoc]
          _ = Rᴴ := by rw [h1, Matrix.one_mul, hu, Matrix.mul_one]
      calc U g * (Xm * Rᴴ) = U g * Xm * ((V g)ᵀ * (Rᴴ * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ))) := by
            rw [hV, Matrix.mul_assoc]
        _ = (U g * Xm * (V g)ᵀ) * Rᴴ * (C.rep c g : Matrix (Fin (C.dim c)) (Fin (C.dim c)) ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hXm]
    obtain ⟨lam, hl⟩ := h.span c _ hY
    refine ⟨lam, ?_⟩
    rintro ⟨i, k⟩
    have : Xm = ∑ l, lam l • (Wc W c l * R) := by
      calc Xm = (Xm * Rᴴ) * R := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
        _ = _ := by rw [hl, Matrix.sum_mul]; simp only [Matrix.smul_mul]
    have h3 := congrFun (congrFun this i) k
    rw [Matrix.sum_apply] at h3
    exact h3

/-! ### From blocks to symmetric tensors -/

section
variable {G : Type*} [Group G] (C : IrrepCatalogue G) {S : Type*} [Fintype S] [DecidableEq S]
    (dir : S → Dir)

/-- The action on a block of leg charges `a`. -/
def UB (a : S → C.Charge) (g : G) :
    Matrix ((s : S) → Fin (C.dim (a s))) ((s : S) → Fin (C.dim (a s))) ℂ :=
  Matrix.of fun m n => ∏ s, legRep C (dir s) (a s) g (m s) (n s)

variable {Deg : S → Type*} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)]
    (chg : (s : S) → Deg s → C.Charge)

theorem block_sum (T : ((s : S) → LegIdx C chg s) → ℂ) (g : G) (α : (s : S) → Deg s)
    (m : (s : S) → Fin (C.dim (chg s (α s)))) :
    ∑ j : (s : S) → LegIdx C chg s, (∏ s, legMatrix C dir chg s g ⟨α s, m s⟩ (j s)) * T j
      = (UB C dir (fun s => chg s (α s)) g *ᵥ (fun n => T (fun s => ⟨α s, n s⟩))) m := by
  symm
  refine Fintype.sum_of_injective
    (fun (n : (s : S) → Fin (C.dim (chg s (α s)))) (s : S) => (⟨α s, n s⟩ : LegIdx C chg s)) ?_ _ _ ?_ ?_
  · intro n n' h
    funext s
    have := congrFun h s
    simpa using this
  · intro j hj
    have : ∃ s, α s ≠ (j s).1 := by
      by_contra hcon
      push_neg at hcon
      apply hj
      obtain ⟨β, n, rfl⟩ : ∃ (β : (s : S) → Deg s) (n : (s : S) → Fin (C.dim (chg s (β s)))),
        j = fun s => ⟨β s, n s⟩ := ⟨fun s => (j s).1, fun s => (j s).2, rfl⟩
      obtain rfl : α = β := funext hcon
      exact ⟨n, rfl⟩
    obtain ⟨s, hs⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ s), zero_mul]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ hs
  · intro n
    simp only [UB, Matrix.of_apply, legMatrix, Matrix.blockDiagonal'_apply_eq]

theorem sym_iff (T : ((s : S) → LegIdx C chg s) → ℂ) :
    IsSymmetric C dir chg T ↔ ∀ (α : (s : S) → Deg s) (g : G),
      UB C dir (fun s => chg s (α s)) g *ᵥ (fun n => T (fun s => ⟨α s, n s⟩))
        = fun n => T (fun s => ⟨α s, n s⟩) := by
  constructor
  · intro h α g
    ext m
    rw [← block_sum, h g]
  · intro h g i
    have := congrFun (h (fun s => (i s).1) g) (fun s => (i s).2)
    rw [← block_sum] at this
    exact this

theorem synth_main {Lb : ((s : S) → Deg s) → Type*} [∀ α, Fintype (Lb α)] [∀ α, DecidableEq (Lb α)]
    (Q : (α : (s : S) → Deg s) → Lb α → ((s : S) → Fin (C.dim (chg s (α s)))) → ℂ)
    (d : ((s : S) → Deg s) → ℕ) (h : ∀ α, IB (UB C dir (fun s => chg s (α s))) (d α) (Q α)) :
    (∀ P : (α : (s : S) → Deg s) → Lb α → ℂ, IsSymmetric C dir chg
      (fun i => ∑ l : Lb (fun s => (i s).1), P (fun s => (i s).1) l * Q (fun s => (i s).1) l (fun s => (i s).2))) ∧
    (∀ T, IsSymmetric C dir chg T → ∃! P : (α : (s : S) → Deg s) → Lb α → ℂ,
      (fun i => ∑ l : Lb (fun s => (i s).1), P (fun s => (i s).1) l * Q (fun s => (i s).1) l (fun s => (i s).2)) = T) := by
  constructor
  · intro P
    rw [sym_iff]
    intro α g
    exact (h α).inv_comb (P α) g
  · intro T hT
    rw [sym_iff] at hT
    have h1 := fun α => (h α).existsUnique _ (hT α)
    choose P hP hP' using h1
    refine ⟨P, ?_, ?_⟩
    · funext i
      exact (hP (fun s => (i s).1) (fun s => (i s).2)).symm
    · intro P' hP1
      funext α
      refine hP' α (P' α) fun n => ?_
      rw [← hP1]

end

/-! ### Fusion trees -/

section
variable {S : Type w}

/-- Nested index set of a tree. -/
def IT (ι : S → Type) : SymTensorNet.Tree S → Type
  | .leaf s => ι s
  | .unit => Unit
  | .node t₁ t₂ => IT ι t₁ × IT ι t₂

instance instFintypeIT (ι : S → Type) [∀ s, Fintype (ι s)] : (t : SymTensorNet.Tree S) → Fintype (IT ι t)
  | .leaf s => inferInstanceAs (Fintype (ι s))
  | .unit => inferInstanceAs (Fintype Unit)
  | .node t₁ t₂ =>
    letI := instFintypeIT ι t₁
    letI := instFintypeIT ι t₂
    inferInstanceAs (Fintype (IT ι t₁ × IT ι t₂))

instance instDecEqIT (ι : S → Type) [∀ s, DecidableEq (ι s)] : (t : SymTensorNet.Tree S) → DecidableEq (IT ι t)
  | .leaf s => inferInstanceAs (DecidableEq (ι s))
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .node t₁ t₂ =>
    letI := instDecEqIT ι t₁
    letI := instDecEqIT ι t₂
    inferInstanceAs (DecidableEq (IT ι t₁ × IT ι t₂))

/-- Restriction of a multi-index to a tree. -/
def restr {ι : S → Type} (m : (s : S) → ι s) : (t : SymTensorNet.Tree S) → IT ι t
  | .leaf s => m s
  | .unit => ()
  | .node t₁ t₂ => (restr m t₁, restr m t₂)

/-- Group action on the nested index set. -/
def UT {G : Type*} {ι : S → Type} (U : (s : S) → G → Matrix (ι s) (ι s) ℂ) :
    (t : SymTensorNet.Tree S) → G → Matrix (IT ι t) (IT ι t) ℂ
  | .leaf s, g => U s g
  | .unit, _ => (1 : Matrix Unit Unit ℂ)
  | .node t₁ t₂, g => UT U t₁ g ⊗ₖ UT U t₂ g

/-- SymTensorNet.Tree amplitudes on the nested index set. -/
def WT {G : Type u} [Group G] (F : FusionData.{u, v} G) {ι : S → Type} (x : S → F.Charge)
    (B : (s : S) → Fin (F.dim (x s)) → ι s → ℂ) :
    (t : SymTensorNet.Tree S) → (ℓ : Lab F x t) → Matrix (IT ι t) (Fin (F.dim (top F x t ℓ))) ℂ
  | .leaf s, _ => (Matrix.of (B s))ᵀ
  | .unit, _ => Matrix.of fun _ _ => 1
  | .node t₁ t₂, ℓ => (WT F x B t₁ ℓ.1 ⊗ₖ WT F x B t₂ ℓ.2.1) * F.iso ℓ.2.2

theorem cb_tree {G : Type u} [Group G] (F : FusionData.{u, v} G) {ι : S → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] (x : S → F.Charge)
    (B : (s : S) → Fin (F.dim (x s)) → ι s → ℂ) (U : (s : S) → G → Matrix (ι s) (ι s) ℂ)
    (h1 : ∀ s, ((Matrix.of (B s))ᵀ)ᴴ * (Matrix.of (B s))ᵀ = 1)
    (h2 : ∀ s, (Matrix.of (B s))ᵀ * ((Matrix.of (B s))ᵀ)ᴴ = 1)
    (h3 : ∀ s g, U s g * (Matrix.of (B s))ᵀ = (Matrix.of (B s))ᵀ *
      (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ)) :
    ∀ t : SymTensorNet.Tree S, CB F.toIrrepCatalogue (UT U t) (top F x t) (WT F x B t)
  | .leaf s => cb_leaf F.toIrrepCatalogue (x s) (U s) _ (h1 s) (h2 s) (h3 s)
  | .unit => cb_unit F
  | .node t₁ t₂ => cb_fuse F (cb_tree F x B U h1 h2 h3 t₁) (cb_tree F x B U h1 h2 h3 t₂)

theorem kmul_apply {I₁ I₂ κ₁ κ₂ O : Type*} [Fintype κ₁] [Fintype κ₂] (A : Matrix I₁ κ₁ ℂ)
    (B : Matrix I₂ κ₂ ℂ) (M : Matrix (κ₁ × κ₂) O ℂ) (j : I₁ × I₂) (o : O) :
    ((A ⊗ₖ B) * M) j o = ∑ o₁, ∑ o₂, A j.1 o₁ * B j.2 o₂ * M (o₁, o₂) o := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem treeAmp_eq {G : Type u} [Group G] (F : FusionData.{u, v} G) {ι : S → Type}
    (x : S → F.Charge) (B : (s : S) → Fin (F.dim (x s)) → ι s → ℂ) (m : (s : S) → ι s) :
    ∀ (t : SymTensorNet.Tree S) (ℓ : Lab F x t) (o : Fin (F.dim (top F x t ℓ))),
      treeAmp F x B t ℓ m o = WT F x B t ℓ (restr m t) o
  | .leaf s, _, o => rfl
  | .unit, _, _ => rfl
  | .node t₁ t₂, ℓ, o => by
    change ∑ o₁, ∑ o₂, treeAmp F x B t₁ ℓ.1 m o₁ * treeAmp F x B t₂ ℓ.2.1 m o₂ * F.iso ℓ.2.2 (o₁, o₂) o
      = ((WT F x B t₁ ℓ.1 ⊗ₖ WT F x B t₂ ℓ.2.1) * F.iso ℓ.2.2) (restr m t₁, restr m t₂) o
    refine Eq.trans ?_ (kmul_apply _ _ _ _ _).symm
    refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (treeAmp_eq F x B m t₁ ℓ.1 o₁)
      (treeAmp_eq F x B m t₂ ℓ.2.1 o₂)) rfl

theorem UT_restr {G : Type*} {ι : S → Type} (U : (s : S) → G → Matrix (ι s) (ι s) ℂ) (g : G)
    (m n : (s : S) → ι s) : ∀ t : SymTensorNet.Tree S,
      UT U t g (restr m t) (restr n t) = (t.leaves.map fun s => U s g (m s) (n s)).prod
  | .leaf s => by simp [UT, restr, SymTensorNet.Tree.leaves]
  | .unit => by
    change (1 : Matrix Unit Unit ℂ) () () = ([] : List ℂ).prod
    simp
  | .node t₁ t₂ => by
    simp only [SymTensorNet.Tree.leaves, List.map_append, List.prod_append]
    rw [← UT_restr U g m n t₁, ← UT_restr U g m n t₂]
    rfl

theorem restr_congr {ι : S → Type} {m m' : (s : S) → ι s} :
    ∀ t : SymTensorNet.Tree S, (∀ s ∈ t.leaves, m s = m' s) → restr m t = restr m' t
  | .leaf s, h => h s (by simp [SymTensorNet.Tree.leaves])
  | .unit, _ => rfl
  | .node t₁ t₂, h => Prod.ext
      (restr_congr t₁ fun s hs => h s (by simp [SymTensorNet.Tree.leaves, hs]))
      (restr_congr t₂ fun s hs => h s (by simp [SymTensorNet.Tree.leaves, hs]))

theorem restr_inj {ι : S → Type} {m m' : (s : S) → ι s} :
    ∀ t : SymTensorNet.Tree S, restr m t = restr m' t → ∀ s ∈ t.leaves, m s = m' s
  | .leaf s, h, s', hs => by
    simp only [SymTensorNet.Tree.leaves, List.mem_singleton] at hs
    subst hs; exact h
  | .unit, _, s', hs => by simp [SymTensorNet.Tree.leaves] at hs
  | .node t₁ t₂, h, s, hs => by
    have h' := Prod.ext_iff.mp h
    rcases List.mem_append.mp hs with hs | hs
    · exact restr_inj t₁ h'.1 s hs
    · exact restr_inj t₂ h'.2 s hs

theorem restr_surj [DecidableEq S] {ι : S → Type} (m₀ : (s : S) → ι s) :
    ∀ t : SymTensorNet.Tree S, t.leaves.Nodup → ∀ j : IT ι t, ∃ m : (s : S) → ι s, restr m t = j
  | .leaf s, _, j => ⟨Function.update m₀ s j, Function.update_self s j m₀⟩
  | .unit, _, _ => ⟨m₀, rfl⟩
  | .node t₁ t₂, h, j => by
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h
    obtain ⟨m₁, h₁⟩ := restr_surj m₀ t₁ n1 j.1
    obtain ⟨m₂, h₂⟩ := restr_surj m₀ t₂ n2 j.2
    refine ⟨fun s => if s ∈ t₁.leaves then m₁ s else m₂ s, Prod.ext ?_ ?_⟩
    · rw [← h₁]
      exact restr_congr t₁ fun s hs => if_pos hs
    · rw [← h₂]
      exact restr_congr t₂ fun s hs => if_neg fun hs' => n3 s hs' s hs rfl

/-- Multi-indices over all legs are the nested indices of a tree on all legs. -/
theorem restr_bij [DecidableEq S] {ι : S → Type} (m₀ : (s : S) → ι s) (t : SymTensorNet.Tree S)
    (h : t.leaves.Nodup) (hall : ∀ s, s ∈ t.leaves) :
    Function.Bijective (fun m : (s : S) → ι s => restr m t) :=
  ⟨fun _ _ hm => funext fun s => restr_inj t hm s (hall s), fun j => restr_surj m₀ t h j⟩

theorem restr_bij' [DecidableEq S] {ι : S → Type} (m₀ : (s : S) → ι s) (t : SymTensorNet.Tree S) (r : S)
    (h : IsValidTree t r) :
    Function.Bijective (fun m : (s : S) → ι s => (restr m t, m r)) := by
  constructor
  · intro m m' hm
    have h' := Prod.ext_iff.mp hm
    funext s
    by_cases hs : s = r
    · subst hs; exact h'.2
    · exact restr_inj t h'.1 s ((h.2 s).mpr hs)
  · rintro ⟨j, k⟩
    obtain ⟨m, hm⟩ := restr_surj m₀ t h.1 j
    refine ⟨Function.update m r k, Prod.ext ?_ (Function.update_self r k m)⟩
    dsimp only
    rw [← hm]
    exact restr_congr t fun s hs => Function.update_of_ne ((h.2 s).mp hs) k m

theorem prod_leaves [Fintype S] [DecidableEq S] (t : SymTensorNet.Tree S) (h : t.leaves.Nodup)
    (hall : ∀ s, s ∈ t.leaves) (f : S → ℂ) : (t.leaves.map f).prod = ∏ s, f s := by
  rw [← List.prod_toFinset f h]
  congr 1
  ext s; simp [hall]

theorem prod_leaves' [Fintype S] [DecidableEq S] (t : SymTensorNet.Tree S) (r : S) (h : IsValidTree t r)
    (f : S → ℂ) : (t.leaves.map f).prod * f r = ∏ s, f s := by
  rw [← List.prod_toFinset f h.1, ← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ r)]
  congr 2
  ext s; simp [h.2]

end

/-! ### Legs and roots -/

theorem conj_star {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : (A.map star)ᵀ = Aᴴ := rfl

theorem leg_ok {G : Type u} [Group G] {C : IrrepCatalogue.{u, v} G} (K : ConjData C) (d : Dir)
    (a : C.Charge) :
    ((legMap K d a)ᵀ)ᴴ * (legMap K d a)ᵀ = 1 ∧ (legMap K d a)ᵀ * ((legMap K d a)ᵀ)ᴴ = 1 ∧
    ∀ g, legRep C d a g * (legMap K d a)ᵀ = (legMap K d a)ᵀ *
      (C.rep (dirCharge K d a) g : Matrix (Fin (C.dim (dirCharge K d a))) (Fin (C.dim (dirCharge K d a))) ℂ) := by
  cases d with
  | out =>
    refine ⟨?_, ?_, fun g => ?_⟩
    · change ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ)ᴴ * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ = 1
      simp
    · change (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ * ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ)ᴴ = 1
      simp
    · change (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ
        = (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)
      simp
  | inc =>
    have hJ := K.J_unitary a
    refine ⟨?_, ?_, fun g => ?_⟩
    · change ((K.J a)ᴴ)ᴴ * (K.J a)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]; exact hJ.1
    · change (K.J a)ᴴ * ((K.J a)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]; exact hJ.2
    · change (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star * (K.J a)ᴴ
        = (K.J a)ᴴ * (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)
      calc _ = ((K.J a)ᴴ * K.J a) * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star * (K.J a)ᴴ := by
            rw [hJ.2, Matrix.one_mul]
        _ = (K.J a)ᴴ * (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ) * (K.J a * (K.J a)ᴴ) := by
            rw [Matrix.mul_assoc _ (K.J a), K.J_intertwine]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hJ.1, Matrix.mul_one]

theorem root_ok {G : Type u} [Group G] {C : IrrepCatalogue.{u, v} G} (K : ConjData C) (d : Dir)
    (a : C.Charge) :
    rootMap K d a * (rootMap K d a)ᴴ = 1 ∧ (rootMap K d a)ᴴ * rootMap K d a = 1 ∧
    ∀ g, rootMap K d a * (legRep C d a g)ᵀ =
      (C.rep (rootCharge K d a) g : Matrix (Fin (C.dim (rootCharge K d a))) (Fin (C.dim (rootCharge K d a))) ℂ)ᴴ
        * rootMap K d a := by
  cases d with
  | inc =>
    refine ⟨?_, ?_, fun g => ?_⟩
    · change (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ = 1
      simp
    · change (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) = 1
      simp
    · change (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ
        = (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ * (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)
      simp
  | out =>
    have hJ := K.J_unitary a
    refine ⟨hJ.1, hJ.2, fun g => ?_⟩
    change K.J a * (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ
      = (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)ᴴ * K.J a
    have hu : ((C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star) *
        (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ = 1 := by
      have h1 : (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) *
        (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (C.rep a g).2
      have h2 := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at h2
      exact h2
    have hv : (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)ᴴ *
        (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (C.rep (K.conj a) g).2
    calc _ = ((C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)ᴴ *
          (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)) * K.J a *
          (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ := by rw [hv, Matrix.one_mul]
      _ = (C.rep (K.conj a) g : Matrix (Fin (C.dim (K.conj a))) (Fin (C.dim (K.conj a))) ℂ)ᴴ * K.J a *
          (((C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ).map star) *
          (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)ᵀ) := by
            rw [Matrix.mul_assoc _ _ (K.J a), ← K.J_intertwine]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]

/-- The structural tensors form an orthogonal basis of the invariants. -/
theorem structQ_IB {G : Type u} [Group G] (F : FusionData.{u, v} G) (K : ConjData F.toIrrepCatalogue)
    {S : Type w} [Fintype S] [DecidableEq S] (dir : S → Dir) (τ : SymTensorNet.Tree S) (r : S)
    (hτ : IsValidTree τ r) (a : S → F.Charge) :
    IB (UB F.toIrrepCatalogue dir a) (F.dim (rootCharge K (dir r) (a r))) (structQ F K dir τ r a) := by
  have hcb := cb_tree F (leafCharge F K dir a) (ι := fun s => Fin (F.dim (a s)))
    (fun s => legMap K (dir s) (a s)) (fun s g => legRep F.toIrrepCatalogue (dir s) (a s) g)
    (fun s => (leg_ok K (dir s) (a s)).1) (fun s => (leg_ok K (dir s) (a s)).2.1)
    (fun s => (leg_ok K (dir s) (a s)).2.2) τ
  obtain ⟨r1, r2, r3⟩ := root_ok K (dir r) (a r)
  have hib := hcb.toIB (rootCharge K (dir r) (a r))
    (fun g => legRep F.toIrrepCatalogue (dir r) (a r) g) (rootMap K (dir r) (a r)) r1 r2 r3
  refine hib.reindex (Equiv.ofBijective _ (restr_bij' (fun s => ⟨0, (F.irrep (a s)).1⟩) τ r hτ)) _ _ ?_ ?_
  · intro g m n
    change ∏ s, legRep F.toIrrepCatalogue (dir s) (a s) g (m s) (n s) =
      UT _ τ g (restr m τ) (restr n τ) * legRep F.toIrrepCatalogue (dir r) (a r) g (m r) (n r)
    rw [UT_restr]
    exact (prod_leaves' τ r hτ (fun s => legRep F.toIrrepCatalogue (dir s) (a s) g (m s) (n s))).symm
  · intro l m
    change structQ F K dir τ r a l m = (Wc _ _ l * rootMap K (dir r) (a r)) (restr m τ) (m r)
    rw [structQ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o _ => ?_
    exact congrArg (· * rootMap K (dir r) (a r) o (m r))
      (treeAmp_eq F (leafCharge F K dir a) (fun s => legMap K (dir s) (a s)) m τ l.1 _)

end CoreSTN

theorem solution {G : Type u} [Group G] (F : FusionData.{u, v} G) {S : Type w} [Fintype S] [DecidableEq S] (x : S → F.Charge) (τ : SymTensorNet.Tree S) (hnd : τ.leaves.Nodup) (hall : ∀ s, s ∈ τ.leaves) : (∀ (g : G) (ℓ : Lab F x τ) (m : (s : S) → Fin (F.dim (x s))) (o : Fin (F.dim (top F x τ ℓ))), ∑ n : (s : S) → Fin (F.dim (x s)), (∏ s, (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ) (m s) (n s)) * treeW F x τ ℓ n o = ∑ o' : Fin (F.dim (top F x τ ℓ)), treeW F x τ ℓ m o' * (F.rep (top F x τ ℓ) g : Matrix (Fin (F.dim (top F x τ ℓ))) (Fin (F.dim (top F x τ ℓ))) ℂ) o' o) ∧ (∀ (ℓ ℓ' : Lab F x τ) (o : Fin (F.dim (top F x τ ℓ))) (o' : Fin (F.dim (top F x τ ℓ'))), ∑ m : (s : S) → Fin (F.dim (x s)), star (treeW F x τ ℓ m o) * treeW F x τ ℓ' m o' = if ℓ = ℓ' ∧ (o : ℕ) = (o' : ℕ) then 1 else 0) ∧ (∀ m m' : (s : S) → Fin (F.dim (x s)), ∑ ℓ : Lab F x τ, ∑ o : Fin (F.dim (top F x τ ℓ)), treeW F x τ ℓ m o * star (treeW F x τ ℓ m' o) = if m = m' then 1 else 0) ∧ (∀ (c : F.Charge) (X : ((s : S) → Fin (F.dim (x s))) → Fin (F.dim c) → ℂ), (∀ (g : G) (m : (s : S) → Fin (F.dim (x s))) (o : Fin (F.dim c)), ∑ n : (s : S) → Fin (F.dim (x s)), (∏ s, (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ) (m s) (n s)) * X n o = ∑ o' : Fin (F.dim c), X m o' * (F.rep c g : Matrix (Fin (F.dim c)) (Fin (F.dim c)) ℂ) o' o) → ∃! lam : {ℓ : Lab F x τ // top F x τ ℓ = c} → ℂ, ∀ (m : (s : S) → Fin (F.dim (x s))) (o : Fin (F.dim c)), X m o = ∑ ℓ : {ℓ : Lab F x τ // top F x τ ℓ = c}, lam ℓ * treeW F x τ ℓ.1 m (Fin.cast (congrArg F.dim ℓ.2.symm) o)) ∧ (∀ (K : ConjData F.toIrrepCatalogue) (dir : S → Dir) (r : S) (τ' : SymTensorNet.Tree S), IsValidTree τ' r → ∀ a : S → F.Charge, (∀ (ℓ : AdmLab F K dir τ' r a) (g : G) (m : (s : S) → Fin (F.dim (a s))), ∑ n : (s : S) → Fin (F.dim (a s)), (∏ s, legRep F.toIrrepCatalogue (dir s) (a s) g (m s) (n s)) * structQ F K dir τ' r a ℓ n = structQ F K dir τ' r a ℓ m) ∧ (∀ X : ((s : S) → Fin (F.dim (a s))) → ℂ, (∀ (g : G) (m : (s : S) → Fin (F.dim (a s))), ∑ n : (s : S) → Fin (F.dim (a s)), (∏ s, legRep F.toIrrepCatalogue (dir s) (a s) g (m s) (n s)) * X n = X m) → ∃! lam : AdmLab F K dir τ' r a → ℂ, ∀ m : (s : S) → Fin (F.dim (a s)), X m = ∑ ℓ : AdmLab F K dir τ' r a, lam ℓ * structQ F K dir τ' r a ℓ m)) := by
  have hcb := CoreSTN.cb_tree F x (ι := fun s => Fin (F.dim (x s)))
    (fun _ o n => if o = n then 1 else 0)
    (fun s g => (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ))
    (fun s => by
      have : (Matrix.of fun (o n : Fin (F.dim (x s))) => if o = n then (1:ℂ) else 0) = 1 := rfl
      rw [this]; simp)
    (fun s => by
      have : (Matrix.of fun (o n : Fin (F.dim (x s))) => if o = n then (1:ℂ) else 0) = 1 := rfl
      rw [this]; simp)
    (fun s g => by
      have : (Matrix.of fun (o n : Fin (F.dim (x s))) => if o = n then (1:ℂ) else 0) = 1 := rfl
      rw [this]; simp) τ
  have hbij := CoreSTN.restr_bij (ι := fun s => Fin (F.dim (x s)))
    (fun s => ⟨0, (F.irrep (x s)).1⟩) τ hnd hall
  let e := Equiv.ofBijective _ hbij
  have hW : ∀ (ℓ : Lab F x τ) (m : (s : S) → Fin (F.dim (x s))) (o : Fin (F.dim (top F x τ ℓ))),
      treeW F x τ ℓ m o = CoreSTN.WT F x (fun _ o n => if o = n then 1 else 0) τ ℓ (e m) o :=
    fun ℓ m o => CoreSTN.treeAmp_eq F x _ m τ ℓ o
  have hU : ∀ (g : G) (m n : (s : S) → Fin (F.dim (x s))),
      (∏ s, (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ) (m s) (n s)) =
      CoreSTN.UT (fun s g => (F.rep (x s) g : Matrix (Fin (F.dim (x s))) (Fin (F.dim (x s))) ℂ)) τ g
        (e m) (e n) := by
    intro g m n
    refine Eq.trans ?_ (CoreSTN.UT_restr _ g m n τ).symm
    exact (CoreSTN.prod_leaves τ hnd hall _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g ℓ m o
    have h := congrFun (congrFun (hcb.int ℓ g) (e m)) o
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e] at h
    simp only [hU, hW]
    exact h
  · intro ℓ ℓ' o o'
    simp only [hW]
    rw [Equiv.sum_comp e (fun j => star (CoreSTN.WT F x _ τ ℓ j o) * CoreSTN.WT F x _ τ ℓ' j o')]
    by_cases hl : ℓ = ℓ'
    · subst hl
      have h := congrFun (congrFun (hcb.iso ℓ) o) o'
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [true_and, ← Fin.ext_iff]
      exact h
    · have h := congrFun (congrFun (hcb.orth ℓ ℓ' hl) o) o'
      rw [Matrix.mul_apply] at h
      rw [if_neg (fun h' => hl h'.1)]
      exact h
  · intro m m'
    have h := congrFun (congrFun hcb.comp (e m)) (e m')
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, e.injective.eq_iff] at h
    simp only [hW]
    exact h
  · intro c X hX
    have h := hcb.existsUnique c (Matrix.of fun j o => X (e.symm j) o) (by
      intro g
      ext j o
      have h1 := hX g (e.symm j) o
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      simp only [hU, Equiv.apply_symm_apply] at h1
      simp only [Matrix.of_apply, Equiv.symm_apply_apply]
      exact h1)
    have key : ∀ lam : {ℓ : Lab F x τ // top F x τ ℓ = c} → ℂ,
        ((Matrix.of fun j o => X (e.symm j) o) = ∑ l, lam l • CoreSTN.Wc
          (CoreSTN.WT F x (fun _ o n => if o = n then 1 else 0) τ) c l) ↔
        ∀ (m : (s : S) → Fin (F.dim (x s))) (o : Fin (F.dim c)), X m o =
          ∑ ℓ : {ℓ : Lab F x τ // top F x τ ℓ = c}, lam ℓ * treeW F x τ ℓ.1 m
            (Fin.cast (congrArg F.dim ℓ.2.symm) o) := by
      intro lam
      constructor
      · intro h m o
        have h1 := congrFun (congrFun h (e m)) o
        rw [Matrix.sum_apply, Matrix.of_apply, Equiv.symm_apply_apply] at h1
        simp only [hW]
        exact h1
      · intro h
        ext j o
        have h1 := h (e.symm j) o
        simp only [hW, Equiv.apply_symm_apply] at h1
        rw [Matrix.sum_apply]
        exact h1
    obtain ⟨lam, h1, h2⟩ := h
    exact ⟨lam, (key lam).mp h1, fun lam' h' => h2 lam' ((key lam').mpr h')⟩
  · intro K dir r τ' hτ' a
    have hib := CoreSTN.structQ_IB F K dir τ' r hτ' a
    exact ⟨fun ℓ g m => congrFun (hib.inv ℓ g) m,
      fun X hX => hib.existsUnique X (fun g => funext fun m => hX g m)⟩
