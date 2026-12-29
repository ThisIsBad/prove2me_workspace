import Mathlib
import Definitions.Def_ClusterDecomp_Supplement_Gn
import Definitions.Def_ClusterDecomp_Supplement_LemmaB1

open Finset

section
open Finset Matrix

namespace Fb8

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sort_asc (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    M.charpoly.roots.sort (· ≤ ·) = List.ofFn (fun j => hM.eigenvalues₀ (Fin.rev j)) := by
  apply List.Perm.eq_of_sortedLE
  · exact (Multiset.pairwise_sort _ _).sortedLE
  · exact Monotone.sortedLE_ofFn fun a b hab => hM.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab)
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hM.roots_charpoly_eq_eigenvalues₀,
      ← Fin.univ_val_map]
    have : (fun j => hM.eigenvalues₀ (Fin.rev j)) =
        hM.eigenvalues₀ ∘ (Fin.revPerm : Equiv.Perm (Fin (Fintype.card V))) := rfl
    rw [this, ← Multiset.map_map hM.eigenvalues₀ (⇑Fin.revPerm), Multiset.map_univ_val_equiv]
    simp [RCLike.ofReal_real_eq_id]

lemma getD_asc (M : Matrix V V ℝ) (hM : M.IsHermitian) (k : ℕ) (hk : k < Fintype.card V) :
    (M.charpoly.roots.sort (· ≤ ·)).getD k 0 = hM.eigenvalues₀ (Fin.rev ⟨k, hk⟩) := by
  rw [sort_asc M hM]
  simp [List.getD_eq_getElem?_getD, hk]

lemma c23_expand (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (f : V → ℝ) (k : V) :
    ∑ i, (∑ j, hA.eigenvectorBasis i j * f j) * hA.eigenvectorBasis i k = f k := by
  have h := hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 f)
  have h2 := congrArg (fun x => x k) h
  simp only at h2
  rw [← h2]
  simp [PiLp.inner_apply, mul_comm]

lemma c23_quad (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (g : V → ℝ) :
    g ⬝ᵥ (A *ᵥ g) = ∑ i, hA.eigenvalues i * (∑ j, hA.eigenvectorBasis i j * g j) ^ 2 ∧
    ∑ k, g k ^ 2 = ∑ i, (∑ j, hA.eigenvectorBasis i j * g j) ^ 2 := by
  set c : V → ℝ := fun i => ∑ j, hA.eigenvectorBasis i j * g j with hc
  have hg : ∀ k, g k = ∑ i, c i * hA.eigenvectorBasis i k := fun k => (c23_expand A hA g k).symm
  have hmul : ∀ k, (A *ᵥ g) k = ∑ i, c i * hA.eigenvalues i * hA.eigenvectorBasis i k := by
    intro k
    have : ∀ i, (A *ᵥ ⇑(hA.eigenvectorBasis i)) k = hA.eigenvalues i * hA.eigenvectorBasis i k :=
      fun i => by rw [hA.mulVec_eigenvectorBasis i]; rfl
    simp only [mulVec, dotProduct] at this ⊢
    simp_rw [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← this i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · simp only [dotProduct, hmul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, hc]
    simp only
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · have : ∀ k, g k ^ 2 = ∑ i, c i * hA.eigenvectorBasis i k * g k := by
      intro k; rw [sq]; nth_rewrite 1 [hg k]
      rw [Finset.sum_mul]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, hc]; simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

lemma eb_dot (A : Matrix V V ℝ) (hA : A.IsHermitian) (i j : V) :
    (⇑(hA.eigenvectorBasis i) : V → ℝ) ⬝ᵥ (⇑(hA.eigenvectorBasis j) : V → ℝ) =
      if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [← h]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The ascending eigen-system. -/
noncomputable def ascE (V : Type*) [Fintype V] : Fin (Fintype.card V) ≃ V :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

lemma eig_asc (A : Matrix V V ℝ) (hA : A.IsHermitian) (j : Fin (Fintype.card V)) :
    hA.eigenvalues (ascE V (Fin.rev j)) = hA.eigenvalues₀ (Fin.rev j) := by
  unfold Matrix.IsHermitian.eigenvalues ascE
  simp

lemma sum_asc (F : V → ℝ) :
    ∑ v, F v = ∑ j : Fin (Fintype.card V), F (ascE V (Fin.rev j)) := by
  exact (Equiv.sum_comp ((Fin.revPerm).trans (ascE V)) F).symm

lemma dot_pos_of_ne {g : V → ℝ} (hg : g ≠ 0) : 0 < g ⬝ᵥ g := by
  have h1 : 0 ≤ g ⬝ᵥ g := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases h1.lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hg

/-- Courant–Fischer, the upper bound. -/
lemma asc_le_of_test (M : Matrix V V ℝ) (hM : M.IsHermitian) (k : ℕ) (hk1 : 1 ≤ k)
    (hkN : k ≤ Fintype.card V) (g : Fin k → V → ℝ) (μ : ℝ)
    (hne : ∀ a : Fin k → ℝ, a ≠ 0 → (∑ i, a i • g i) ≠ 0)
    (hR : ∀ a : Fin k → ℝ, (∑ i, a i • g i) ⬝ᵥ (M *ᵥ (∑ i, a i • g i)) ≤
        μ * ((∑ i, a i • g i) ⬝ᵥ (∑ i, a i • g i))) :
    hM.eigenvalues₀ (Fin.rev ⟨k - 1, by omega⟩) ≤ μ := by
  set N := Fintype.card V
  let w : Fin N → V → ℝ := fun j => ⇑(hM.eigenvectorBasis (ascE V (Fin.rev j)))
  let Q : Matrix (Fin k) (Fin k) ℝ := fun r i =>
    if hr : (r : ℕ) < k - 1 then w ⟨r, by omega⟩ ⬝ᵥ g i else 0
  have hdet : Q.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, by omega⟩
    intro j
    simp [Q]
  obtain ⟨a, ha, hQa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set h := ∑ i, a i • g i with hh
  have hne' := hne a ha
  have horth : ∀ j : Fin N, (j : ℕ) < k - 1 → w j ⬝ᵥ h = 0 := by
    intro j hj
    have := congrFun hQa ⟨j, by omega⟩
    simp only [Q, mulVec, dotProduct, dif_pos hj, Pi.zero_apply, Fin.eta] at this
    rw [hh]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  obtain ⟨hq1, hq2⟩ := c23_quad M hM h
  have hcoef : ∀ v, (∑ j, hM.eigenvectorBasis v j * h j) =
      (⇑(hM.eigenvectorBasis v) : V → ℝ) ⬝ᵥ h := fun v => rfl
  have hlow : hM.eigenvalues₀ (Fin.rev ⟨k - 1, by omega⟩) * (h ⬝ᵥ h) ≤ h ⬝ᵥ (M *ᵥ h) := by
    have e1 : h ⬝ᵥ h = ∑ k, h k ^ 2 := by simp [dotProduct, sq]
    rw [e1, hq1, hq2, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hev : hM.eigenvalues v = hM.eigenvalues₀ ((ascE V).symm v) := rfl
    by_cases hj : ((Fin.rev ((ascE V).symm v)) : ℕ) < k - 1
    · have := horth _ hj
      simp only [w, Fin.rev_rev, Equiv.apply_symm_apply] at this
      rw [hcoef, this]; simp
    · rw [hev]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply hM.eigenvalues₀_antitone
      rw [Fin.le_def, Fin.val_rev]
      simp only [Fin.val_rev, Fin.val_mk] at hj ⊢
      have := ((ascE V).symm v).isLt
      have hN : N = Fintype.card V := rfl
      omega
  have hpos := dot_pos_of_ne hne'
  have := hR a
  rw [← hh] at this
  have h3 : hM.eigenvalues₀ (Fin.rev ⟨k - 1, by omega⟩) * (h ⬝ᵥ h) ≤ μ * (h ⬝ᵥ h) :=
    le_trans hlow this
  exact le_of_mul_le_mul_right h3 hpos

/-- The lower bound for the second smallest eigenvalue. -/
lemma le_asc1_of (M : Matrix V V ℝ) (hM : M.IsHermitian) (hN : 2 ≤ Fintype.card V)
    (u : V → ℝ) (μ : ℝ)
    (hR : ∀ g : V → ℝ, u ⬝ᵥ g = 0 → μ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (M *ᵥ g)) :
    μ ≤ hM.eigenvalues₀ (Fin.rev ⟨1, by omega⟩) := by
  set N := Fintype.card V
  set j0 : Fin N := ⟨0, by omega⟩
  set j1 : Fin N := ⟨1, by omega⟩
  set i0 := ascE V (Fin.rev j0)
  set i1 := ascE V (Fin.rev j1)
  have hi : i0 ≠ i1 := by
    intro h
    have := (ascE V).injective h
    have := congrArg Fin.val (Fin.rev_injective this)
    simp [j0, j1] at this
  set w0 : V → ℝ := ⇑(hM.eigenvectorBasis i0)
  set w1 : V → ℝ := ⇑(hM.eigenvectorBasis i1)
  set m0 := hM.eigenvalues₀ (Fin.rev j0)
  set m1 := hM.eigenvalues₀ (Fin.rev j1)
  have hm01 : m0 ≤ m1 := by
    apply hM.eigenvalues₀_antitone
    rw [Fin.rev_le_rev]; simp [j0, j1]
  have hMw0 : M *ᵥ w0 = m0 • w0 := by
    rw [hM.mulVec_eigenvectorBasis i0, eig_asc]
  have hMw1 : M *ᵥ w1 = m1 • w1 := by
    rw [hM.mulVec_eigenvectorBasis i1, eig_asc]
  have d00 : w0 ⬝ᵥ w0 = 1 := by rw [eb_dot M hM]; simp
  have d11 : w1 ⬝ᵥ w1 = 1 := by rw [eb_dot M hM]; simp
  have d01 : w0 ⬝ᵥ w1 = 0 := by rw [eb_dot M hM]; simp [hi]
  have d10 : w1 ⬝ᵥ w0 = 0 := by rw [eb_dot M hM]; simp [Ne.symm hi]
  -- quadratic forms of combinations
  have quad : ∀ a b : ℝ, (a • w0 + b • w1) ⬝ᵥ (M *ᵥ (a • w0 + b • w1)) =
      a ^ 2 * m0 + b ^ 2 * m1 := by
    intro a b
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hMw0, hMw1]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      d00, d11, d01, d10]
    ring
  have nrm : ∀ a b : ℝ, (a • w0 + b • w1) ⬝ᵥ (a • w0 + b • w1) = a ^ 2 + b ^ 2 := by
    intro a b
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      d00, d11, d01, d10]
    ring
  set s0 := u ⬝ᵥ w0
  set s1 := u ⬝ᵥ w1
  by_cases hs0 : s0 = 0
  · have := hR w0 hs0
    have e : w0 = (1 : ℝ) • w0 + (0 : ℝ) • w1 := by simp
    rw [e, quad, nrm] at this
    nlinarith
  · have hc : u ⬝ᵥ (s1 • w0 + (-s0) • w1) = 0 := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp only [s0, s1]; ring
    have := hR _ hc
    rw [quad, nrm] at this
    have hpos : 0 < s0 ^ 2 := by positivity
    nlinarith [sq_nonneg s1]

lemma eig_nonneg (M : Matrix V V ℝ) (hM : M.IsHermitian) (hpsd : ∀ g : V → ℝ, 0 ≤ g ⬝ᵥ (M *ᵥ g))
    (j : Fin (Fintype.card V)) : 0 ≤ hM.eigenvalues₀ j := by
  have hj : j = Fin.rev (Fin.rev j) := by simp
  set i := ascE V (Fin.rev (Fin.rev j))
  have h1 := hpsd (⇑(hM.eigenvectorBasis i))
  rw [hM.mulVec_eigenvectorBasis i, dotProduct_smul, eb_dot M hM, if_pos rfl, eig_asc,
    ← hj] at h1
  simpa using h1

end Fb8

end

section
open Finset Matrix
open ClusterDecomp ClusterDecomp.Supplement

namespace Fb8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- doubled Dirichlet energy -/
noncomputable def En (G : WGraph V) (f : V → ℝ) : ℝ := ∑ u, ∑ v, G.w u v * (f u - f v) ^ 2

/-- weighted squared norm -/
noncomputable def Nm (G : WGraph V) (f : V → ℝ) : ℝ := ∑ u, G.deg u * f u ^ 2

omit [DecidableEq V] in
lemma deg_nonneg (G : WGraph V) (v : V) : 0 ≤ G.deg v :=
  Finset.sum_nonneg fun u _ => G.nonneg v u

omit [DecidableEq V] in
lemma En_nonneg (G : WGraph V) (f : V → ℝ) : 0 ≤ En G f :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (G.nonneg u v) (sq_nonneg _)

omit [DecidableEq V] in
lemma Nm_nonneg (G : WGraph V) (f : V → ℝ) : 0 ≤ Nm G f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (deg_nonneg G u) (sq_nonneg _)

omit [DecidableEq V] in
lemma sum_w_left (G : WGraph V) (f : V → ℝ) :
    ∑ u, ∑ v, G.w u v * f u ^ 2 = Nm G f := by
  unfold Nm WGraph.deg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]

omit [DecidableEq V] in
lemma sum_w_right (G : WGraph V) (f : V → ℝ) :
    ∑ u, ∑ v, G.w u v * f v ^ 2 = Nm G f := by
  rw [Finset.sum_comm]
  unfold Nm WGraph.deg
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [G.symm]

omit [DecidableEq V] in
lemma En_eq (G : WGraph V) (f : V → ℝ) :
    En G f = 2 * Nm G f - 2 * ∑ u, ∑ v, G.w u v * f u * f v := by
  have h1 : En G f = ∑ u, ∑ v, (G.w u v * f u ^ 2 + G.w u v * f v ^ 2 -
      2 * (G.w u v * f u * f v)) := by
    unfold En
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_w_left, sum_w_right]
  ring

lemma normLap_herm (G : WGraph V) : (normLap G).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v => ?_
  simp only [normLap, star_trivial]
  rw [G.symm v u, mul_comm (Real.sqrt (G.deg v))]
  by_cases h : u = v
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma quad_eq (G : WGraph V) (hG : G.PosDeg) (f : V → ℝ) :
    (fun v => Real.sqrt (G.deg v) * f v) ⬝ᵥ (normLap G *ᵥ (fun v => Real.sqrt (G.deg v) * f v)) =
      En G f / 2 := by
  have key : ∀ u v, (Real.sqrt (G.deg u) * f u) * (normLap G u v * (Real.sqrt (G.deg v) * f v)) =
      (if u = v then G.deg u * f u ^ 2 else 0) - G.w u v * f u * f v := by
    intro u v
    have hu := Real.sqrt_pos.mpr (hG u)
    have hv := Real.sqrt_pos.mpr (hG v)
    have hu2 := Real.mul_self_sqrt (le_of_lt (hG u))
    have t1 : (Real.sqrt (G.deg u) * f u) *
        (G.w u v / (Real.sqrt (G.deg u) * Real.sqrt (G.deg v)) * (Real.sqrt (G.deg v) * f v)) =
        G.w u v * f u * f v := by
      field_simp
    have t2 : (Real.sqrt (G.deg u) * f u) * ((if u = v then (1 : ℝ) else 0) *
        (Real.sqrt (G.deg v) * f v)) = if u = v then G.deg u * f u ^ 2 else 0 := by
      split_ifs with h
      · subst h
        rw [show Real.sqrt (G.deg u) * f u * (1 * (Real.sqrt (G.deg u) * f u)) =
          (Real.sqrt (G.deg u) * Real.sqrt (G.deg u)) * f u ^ 2 by ring, hu2]
      · ring
    unfold normLap
    rw [sub_mul, mul_sub, t1, t2]
  simp only [dotProduct, mulVec, Finset.mul_sum, key, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [En_eq]; unfold Nm; ring

omit [DecidableEq V] in
lemma norm_eq (G : WGraph V) (f : V → ℝ) :
    (fun v => Real.sqrt (G.deg v) * f v) ⬝ᵥ (fun v => Real.sqrt (G.deg v) * f v) = Nm G f := by
  unfold Nm
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := Real.mul_self_sqrt (deg_nonneg G v)
  rw [show Real.sqrt (G.deg v) * f v * (Real.sqrt (G.deg v) * f v) =
    (Real.sqrt (G.deg v) * Real.sqrt (G.deg v)) * f v ^ 2 by ring, this]

lemma lam_eq (G : WGraph V) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    lam G k = (normLap_herm G).eigenvalues₀ (Fin.rev ⟨k - 1, by omega⟩) := by
  unfold lam lapSpectrum
  exact getD_asc _ _ (k - 1) (by omega)

lemma sqrt_mul_div (G : WGraph V) (hG : G.PosDeg) (g : V → ℝ) :
    g = fun v => Real.sqrt (G.deg v) * (g v / Real.sqrt (G.deg v)) := by
  funext v
  have := (Real.sqrt_pos.mpr (hG v)).ne'
  field_simp

lemma lam_two_ge (G : WGraph V) (hG : G.PosDeg) (hN : 2 ≤ Fintype.card V) (μ : ℝ)
    (h : ∀ f : V → ℝ, ∑ v, G.deg v * f v = 0 → 2 * μ * Nm G f ≤ En G f) : μ ≤ lam G 2 := by
  rw [lam_eq G 2 (by norm_num) hN]
  apply le_asc1_of _ _ hN (fun v => Real.sqrt (G.deg v)) μ
  intro g hg
  have hgf := sqrt_mul_div G hG g
  set f : V → ℝ := fun v => g v / Real.sqrt (G.deg v) with hf
  have hsum : ∑ v, G.deg v * f v = 0 := by
    rw [← hg]
    simp only [dotProduct, f]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 := Real.mul_self_sqrt (le_of_lt (hG v))
    have hpos := (Real.sqrt_pos.mpr (hG v)).ne'
    have e : G.deg v * (g v / Real.sqrt (G.deg v)) =
        (Real.sqrt (G.deg v) * Real.sqrt (G.deg v)) * g v / Real.sqrt (G.deg v) := by
      rw [h1]; ring
    rw [e]; field_simp
  have := h f hsum
  rw [hgf, quad_eq G hG f, norm_eq G f]
  linarith

lemma lam_le_test (G : WGraph V) (hG : G.PosDeg) (k : ℕ) (hk1 : 1 ≤ k)
    (hkN : k ≤ Fintype.card V) (F : Fin k → V → ℝ) (μ : ℝ)
    (hne : ∀ a : Fin k → ℝ, a ≠ 0 → ∑ i, a i • F i ≠ 0)
    (hR : ∀ a : Fin k → ℝ, En G (∑ i, a i • F i) ≤ 2 * μ * Nm G (∑ i, a i • F i)) :
    lam G k ≤ μ := by
  rw [lam_eq G k hk1 hkN]
  have hcomb : ∀ a : Fin k → ℝ, (∑ i, a i • fun v => Real.sqrt (G.deg v) * F i v) =
      fun v => Real.sqrt (G.deg v) * (∑ i, a i • F i) v := by
    intro a
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  apply asc_le_of_test _ _ k hk1 hkN (fun i v => Real.sqrt (G.deg v) * F i v) μ
  · intro a ha hzero
    apply hne a ha
    rw [hcomb a] at hzero
    funext v
    have := congrFun hzero v
    have hpos := (Real.sqrt_pos.mpr (hG v)).ne'
    simp only [Pi.zero_apply] at this ⊢
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hpos
    · exact h
  · intro a
    rw [hcomb a, quad_eq G hG, norm_eq G]
    have := hR a
    linarith

lemma lam_nonneg (G : WGraph V) (hG : G.PosDeg) (k : ℕ) (hk1 : 1 ≤ k)
    (hkN : k ≤ Fintype.card V) : 0 ≤ lam G k := by
  rw [lam_eq G k hk1 hkN]
  apply eig_nonneg
  intro g
  rw [sqrt_mul_div G hG g, quad_eq G hG]
  have := En_nonneg G (fun v => g v / Real.sqrt (G.deg v))
  linarith

lemma lam_congr {W : Type*} [Fintype W] [DecidableEq W] (G : WGraph V) (G' : WGraph W)
    (e : V ≃ W) (h : ∀ u v, G'.w (e u) (e v) = G.w u v) (k : ℕ) : lam G' k = lam G k := by
  have hdeg : ∀ u, G'.deg (e u) = G.deg u := by
    intro u
    unfold WGraph.deg
    rw [← Equiv.sum_comp e]
    simp [h]
  have hL : normLap G = Matrix.reindex e.symm e.symm (normLap G') := by
    ext u v
    simp [normLap, Matrix.reindex_apply, h, hdeg]
  unfold lam lapSpectrum
  rw [hL, Matrix.charpoly_reindex]

end Fb8

end

section
open Finset Matrix
open ClusterDecomp ClusterDecomp.Supplement

namespace Fb8

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- doubled total variation -/
noncomputable def A1 (G : WGraph V) (h : V → ℝ) : ℝ := ∑ u, ∑ v, G.w u v * |h u - h v|

lemma A1_ind (G : WGraph V) (S : Finset V) :
    A1 G (fun v => if v ∈ S then 1 else 0) = 2 * G.cut S Sᶜ := by
  unfold A1
  rw [← Finset.sum_add_sum_compl S]
  have e1 : ∀ u ∈ S, (∑ v, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)|) =
      ∑ v ∈ Sᶜ, G.w u v := by
    intro u hu
    rw [← Finset.sum_add_sum_compl S]
    have a1 : ∑ v ∈ S, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)| = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [hu, hv]
    have a2 : ∑ v ∈ Sᶜ, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)| =
        ∑ v ∈ Sᶜ, G.w u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_compl] at hv
      simp [hu, hv]
    rw [a1, a2, zero_add]
  have e2 : ∀ u ∈ Sᶜ, (∑ v, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)|) =
      ∑ v ∈ S, G.w u v := by
    intro u hu
    rw [Finset.mem_compl] at hu
    rw [← Finset.sum_add_sum_compl S]
    have a1 : ∑ v ∈ S, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)| =
        ∑ v ∈ S, G.w u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [hu, hv]
    have a2 : ∑ v ∈ Sᶜ, G.w u v * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)| = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_compl] at hv
      simp [hu, hv]
    rw [a1, a2, add_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  unfold WGraph.cut cutCap
  rw [Finset.sum_comm (s := Sᶜ) (t := S)]
  have : ∑ y ∈ S, ∑ x ∈ Sᶜ, G.w x y = ∑ y ∈ S, ∑ x ∈ Sᶜ, G.w y x := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => G.symm _ _
  rw [this]; ring

omit [DecidableEq V] in
lemma vol_mono (G : WGraph V) {S T : Finset V} (h : S ⊆ T) : G.vol S ≤ G.vol T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun v _ _ => deg_nonneg G v

lemma coarea (G : WGraph V) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ : ∀ S : Finset V, G.vol S ≤ G.vol univ / 2 → φ * G.vol S ≤ G.cut S Sᶜ) :
    ∀ n : ℕ, ∀ h : V → ℝ, (univ.filter fun v => 0 < h v).card = n → (∀ v, 0 ≤ h v) →
      G.vol (univ.filter fun v => 0 < h v) ≤ G.vol univ / 2 →
      2 * φ * ∑ v, G.deg v * h v ≤ A1 G h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h hn h0 hvol
  set S := univ.filter fun v => 0 < h v with hSdef
  have hz : ∀ v, v ∉ S → h v = 0 := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact le_antisymm hv (h0 v)
  have hA1nn : 0 ≤ A1 G h :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (G.nonneg u v) (abs_nonneg _)
  rcases S.eq_empty_or_nonempty with hS | hS
  · have : ∀ v, h v = 0 := fun v => hz v (by rw [hS]; simp)
    simp only [this, mul_zero, Finset.sum_const_zero]
    exact hA1nn
  obtain ⟨u0, hu0S, hmin⟩ := S.exists_min_image h hS
  set μ := h u0 with hμdef
  have hμ : 0 < μ := by
    have := hu0S; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  set h' : V → ℝ := fun v => h v - μ * (if v ∈ S then 1 else 0) with hh'
  have h'0 : ∀ v, 0 ≤ h' v := by
    intro v
    by_cases hv : v ∈ S
    · simp only [h', if_pos hv, mul_one, sub_nonneg]; exact hmin v hv
    · simp only [h', if_neg hv, mul_zero, sub_zero]; exact h0 v
  set S' := univ.filter fun v => 0 < h' v with hS'def
  have hsub : S' ⊆ S := by
    intro v hv
    by_contra hvS
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, h', if_neg hvS, mul_zero,
      sub_zero] at hv
    rw [hz v hvS] at hv
    exact lt_irrefl _ hv
  have hu0 : u0 ∉ S' := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, h', if_pos hu0S, mul_one, not_lt]
    simp [μ]
  have hlt : S'.card < n := by
    rw [← hn]
    exact Finset.card_lt_card ⟨hsub, fun h2 => hu0 (h2 hu0S)⟩
  have hvol' : G.vol S' ≤ G.vol univ / 2 := le_trans (vol_mono G hsub) hvol
  have ih' := ih S'.card hlt h' rfl h'0 hvol'
  -- pointwise decomposition
  have hpt : ∀ u v, |h u - h v| =
      μ * |(if u ∈ S then (1:ℝ) else 0) - (if v ∈ S then 1 else 0)| + |h' u - h' v| := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [h', if_pos hu, if_pos hv, sub_self, abs_zero, mul_zero, zero_add, mul_one]
      congr 1; ring
    · have hu' := hmin u hu
      have e1 : h v = 0 := hz v hv
      have e2 : h' u = h u - μ := by simp [h', hu]
      have e3 : h' v = 0 := by simp [h', hv, e1]
      rw [e2, e3, e1, if_pos hu, if_neg hv]
      rw [abs_of_nonneg (show (0:ℝ) ≤ h u - 0 by linarith),
        abs_of_nonneg (show (0:ℝ) ≤ h u - μ - 0 by linarith)]
      have : |(1:ℝ) - 0| = 1 := by norm_num
      rw [this]; ring
    · have hv' := hmin v hv
      have e1 : h u = 0 := hz u hu
      have e2 : h' v = h v - μ := by simp [h', hv]
      have e3 : h' u = 0 := by simp [h', hu, e1]
      rw [e2, e3, e1, if_pos hv, if_neg hu]
      rw [abs_of_nonpos (show (0:ℝ) - h v ≤ 0 by linarith),
        abs_of_nonpos (show (0:ℝ) - (h v - μ) ≤ 0 by linarith)]
      have : |(0:ℝ) - 1| = 1 := by norm_num
      rw [this]; ring
    · simp only [h', if_neg hu, if_neg hv, mul_zero, sub_zero, hz u hu, hz v hv, sub_self,
        abs_zero, add_zero]
  have hA1 : A1 G h = μ * A1 G (fun v => if v ∈ S then 1 else 0) + A1 G h' := by
    unfold A1
    simp only [hpt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have hsum : ∑ v, G.deg v * h v = μ * G.vol S + ∑ v, G.deg v * h' v := by
    have : ∀ v, G.deg v * h v = μ * (if v ∈ S then G.deg v else 0) + G.deg v * h' v := by
      intro v
      simp only [h']
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  rw [hA1, hsum, A1_ind]
  have hc := hφ S hvol
  nlinarith

omit [DecidableEq V] in
lemma cs2 (w a b : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) :
    (∑ u, ∑ v, w u v * a u v * b u v) ^ 2 ≤
      (∑ u, ∑ v, w u v * a u v ^ 2) * (∑ u, ∑ v, w u v * b u v ^ 2) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
    (fun p => Real.sqrt (w p.1 p.2) * a p.1 p.2) (fun p => Real.sqrt (w p.1 p.2) * b p.1 p.2)
  have e1 : ∀ p : V × V, Real.sqrt (w p.1 p.2) * a p.1 p.2 * (Real.sqrt (w p.1 p.2) * b p.1 p.2) =
      w p.1 p.2 * a p.1 p.2 * b p.1 p.2 := by
    intro p
    have := Real.mul_self_sqrt (hw p.1 p.2)
    rw [show Real.sqrt (w p.1 p.2) * a p.1 p.2 * (Real.sqrt (w p.1 p.2) * b p.1 p.2) =
      (Real.sqrt (w p.1 p.2) * Real.sqrt (w p.1 p.2)) * a p.1 p.2 * b p.1 p.2 by ring, this]
  have e2 : ∀ (p : V × V) (c : V → V → ℝ), (Real.sqrt (w p.1 p.2) * c p.1 p.2) ^ 2 =
      w p.1 p.2 * c p.1 p.2 ^ 2 := by
    intro p c
    rw [mul_pow, Real.sq_sqrt (hw p.1 p.2)]
  simp only [e1, e2] at key
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  exact key

lemma cheeger_pos (G : WGraph V) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ : ∀ S : Finset V, G.vol S ≤ G.vol univ / 2 → φ * G.vol S ≤ G.cut S Sᶜ)
    (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v)
    (hvol : G.vol (univ.filter fun v => 0 < h v) ≤ G.vol univ / 2) :
    φ ^ 2 * Nm G h ≤ En G h := by
  have hfil : (univ.filter fun v => 0 < h v ^ 2) = univ.filter fun v => 0 < h v := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      rcases (h0 v).lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at hv; simp at hv
    · intro hv; positivity
  have hc := coarea G φ hφ0 hφ _ (fun v => h v ^ 2) rfl (fun v => sq_nonneg _) (by
    show G.vol (univ.filter fun v => 0 < h v ^ 2) ≤ G.vol univ / 2
    rw [hfil]; exact hvol)
  have hA : A1 G (fun v => h v ^ 2) =
      ∑ u, ∑ v, G.w u v * |h u - h v| * (h u + h v) := by
    unfold A1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show h u ^ 2 - h v ^ 2 = (h u - h v) * (h u + h v) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (h0 u) (h0 v))]
    ring
  have hcs := cs2 G.w (fun u v => |h u - h v|) (fun u v => h u + h v) G.nonneg
  simp only [sq_abs] at hcs
  have hB : ∑ u, ∑ v, G.w u v * (h u + h v) ^ 2 ≤ 4 * Nm G h := by
    have : ∀ u v, G.w u v * (h u + h v) ^ 2 ≤ 2 * (G.w u v * h u ^ 2) + 2 * (G.w u v * h v ^ 2) := by
      intro u v
      have := G.nonneg u v
      have : (h u + h v) ^ 2 ≤ 2 * h u ^ 2 + 2 * h v ^ 2 := by nlinarith [sq_nonneg (h u - h v)]
      nlinarith
    calc _ ≤ ∑ u, ∑ v, (2 * (G.w u v * h u ^ 2) + 2 * (G.w u v * h v ^ 2)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => this u v
      _ = 2 * Nm G h + 2 * Nm G h := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_w_left, sum_w_right]
      _ = 4 * Nm G h := by ring
  have hNm : ∑ v, G.deg v * h v ^ 2 = Nm G h := rfl
  rw [hNm, hA] at hc
  have hEn : ∑ u, ∑ v, G.w u v * (h u - h v) ^ 2 = En G h := rfl
  rw [hEn] at hcs
  have hNm0 := Nm_nonneg G h
  have hEn0 := En_nonneg G h
  have h2 : (2 * φ * Nm G h) ^ 2 ≤ En G h * (4 * Nm G h) := by
    have hl : 0 ≤ 2 * φ * Nm G h := by positivity
    calc (2 * φ * Nm G h) ^ 2 ≤ (∑ u, ∑ v, G.w u v * |h u - h v| * (h u + h v)) ^ 2 :=
          pow_le_pow_left₀ hl hc 2
      _ ≤ _ := hcs
      _ ≤ En G h * (4 * Nm G h) := mul_le_mul_of_nonneg_left hB hEn0
  rcases hNm0.lt_or_eq with hp | hp
  · have : φ ^ 2 * Nm G h * (4 * Nm G h) ≤ En G h * (4 * Nm G h) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [← hp]; simpa using hEn0

lemma max_sq_le (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 + (max (-a) 0 - max (-b) 0) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith

lemma max_sq_eq (a : ℝ) : max a 0 ^ 2 + max (-a) 0 ^ 2 = a ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_left (by linarith)]; ring
  · rw [max_eq_left ha, max_eq_right (by linarith)]; ring

lemma vol_split (G : WGraph V) (p : V → Prop) [DecidablePred p] :
    G.vol (univ.filter p) + G.vol (univ.filter fun v => ¬ p v) = G.vol univ := by
  unfold WGraph.vol
  exact Finset.sum_filter_add_sum_filter_not _ _ _

lemma cheeger (G : WGraph V) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ : ∀ S : Finset V, G.vol S ≤ G.vol univ / 2 → φ * G.vol S ≤ G.cut S Sᶜ)
    (f : V → ℝ) (hf : ∑ v, G.deg v * f v = 0) : φ ^ 2 * Nm G f ≤ En G f := by
  have hvol0 : 0 ≤ G.vol univ := Finset.sum_nonneg fun v _ => deg_nonneg G v
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Nm, En]
  -- the weighted median
  set T := univ.filter fun v => G.vol univ / 2 ≤ G.vol (univ.filter fun x => f x ≤ f v) with hT
  have hTne : T.Nonempty := by
    obtain ⟨vm, -, hvm⟩ := (univ : Finset V).exists_max_image f univ_nonempty
    refine ⟨vm, ?_⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (univ.filter fun x => f x ≤ f vm) = univ := by
      ext x; simp [hvm x (Finset.mem_univ x)]
    rw [this]; linarith
  obtain ⟨u1, hu1T, hu1min⟩ := T.exists_min_image f hTne
  set c := f u1 with hc
  have hu1T' := hu1T
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu1T'
  have hup : G.vol (univ.filter fun v => c < f v) ≤ G.vol univ / 2 := by
    have := vol_split G (fun v => f v ≤ c)
    have e : (univ.filter fun v => ¬ f v ≤ c) = univ.filter fun v => c < f v := by
      ext v; simp
    rw [e] at this
    linarith
  have hlo : G.vol (univ.filter fun v => f v < c) ≤ G.vol univ / 2 := by
    by_contra hcon
    push Not at hcon
    have hne : (univ.filter fun v => f v < c).Nonempty := by
      rcases (univ.filter fun v => f v < c).eq_empty_or_nonempty with h | h
      · rw [h] at hcon
        have : G.vol ∅ = 0 := by simp [WGraph.vol]
        linarith
      · exact h
    obtain ⟨u2, hu2, hu2max⟩ := (univ.filter fun v => f v < c).exists_max_image f hne
    have hu2' : f u2 < c := by simpa using hu2
    have heq : (univ.filter fun x => f x ≤ f u2) = univ.filter fun v => f v < c := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; linarith
      · intro hx; exact hu2max x (by simpa using hx)
    have hu2T : u2 ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; linarith
    have := hu1min u2 hu2T
    linarith
  set g : V → ℝ := fun v => f v - c
  set hp : V → ℝ := fun v => max (g v) 0
  set hm : V → ℝ := fun v => max (-g v) 0
  have hp0 : ∀ v, 0 ≤ hp v := fun v => le_max_right _ _
  have hm0 : ∀ v, 0 ≤ hm v := fun v => le_max_right _ _
  have hpf : (univ.filter fun v => 0 < hp v) = univ.filter fun v => c < f v := by
    ext v; simp [hp, g]
  have hmf : (univ.filter fun v => 0 < hm v) = univ.filter fun v => f v < c := by
    ext v; simp [hm, g]
  have c1 := cheeger_pos G φ hφ0 hφ hp hp0 (by rw [hpf]; exact hup)
  have c2 := cheeger_pos G φ hφ0 hφ hm hm0 (by rw [hmf]; exact hlo)
  have hNg : Nm G hp + Nm G hm = Nm G g := by
    unfold Nm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_add, max_sq_eq]
  have hEg : En G hp + En G hm ≤ En G g := by
    unfold En
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max_sq_le _ _) (G.nonneg u v)
  have hEf : En G g = En G f := by
    unfold En
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [g]; ring_nf
  have hNf : Nm G f ≤ Nm G g := by
    have : Nm G g = Nm G f - 2 * c * ∑ v, G.deg v * f v + c ^ 2 * G.vol univ := by
      unfold Nm WGraph.vol
      simp only [g, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [this, hf]
    nlinarith [sq_nonneg c]
  have hφ2 : 0 ≤ φ ^ 2 := sq_nonneg _
  calc φ ^ 2 * Nm G f ≤ φ ^ 2 * Nm G g := mul_le_mul_of_nonneg_left hNf hφ2
    _ = φ ^ 2 * Nm G hp + φ ^ 2 * Nm G hm := by rw [← hNg]; ring
    _ ≤ En G hp + En G hm := add_le_add c1 c2
    _ ≤ En G g := hEg
    _ = En G f := hEf

lemma lam2_cheeger (G : WGraph V) (hG : G.PosDeg) (hN : 2 ≤ Fintype.card V) (φ : ℝ) (hφ0 : 0 ≤ φ)
    (hφ : ∀ S : Finset V, G.vol S ≤ G.vol univ / 2 → φ * G.vol S ≤ G.cut S Sᶜ) :
    φ ^ 2 / 2 ≤ lam G 2 := by
  apply lam_two_ge G hG hN
  intro f hf
  have := cheeger G φ hφ0 hφ f hf
  linarith

end Fb8

end

section
open Finset
open ClusterDecomp ClusterDecomp.Supplement

namespace Fb8

open Classical

variable {n : ℕ}

def HAdj (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) :
    (Fin n ⊕ Fin (Nat.sqrt n)) → (Fin n ⊕ Fin (Nat.sqrt n)) → Prop
  | .inl a, .inl b => X.Adj a b
  | .inr i, .inl a => a = x i
  | .inl a, .inr i => a = x i
  | .inr _, .inr _ => False

lemma HAdj_symm (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (u v) :
    HAdj X x u v → HAdj X x v u := by
  rcases u with a | i <;> rcases v with b | j <;> simp [HAdj, X.adj_comm]

noncomputable def H (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) :
    WGraph (Fin n ⊕ Fin (Nat.sqrt n)) where
  w u v := if HAdj X x u v then 1 else 0
  symm u v := by
    by_cases h : HAdj X x u v
    · rw [if_pos h, if_pos (HAdj_symm X x u v h)]
    · have h' : ¬ HAdj X x v u := fun h' => h (HAdj_symm X x v u h')
      rw [if_neg h, if_neg h']
  nonneg u v := by split_ifs <;> norm_num

lemma Hw_ll (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (a b : Fin n) :
    (H X x).w (Sum.inl a) (Sum.inl b) = if X.Adj a b then 1 else 0 := rfl

lemma Hw_lr (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (a : Fin n)
    (i : Fin (Nat.sqrt n)) : (H X x).w (Sum.inl a) (Sum.inr i) = if a = x i then 1 else 0 := by
  show (if HAdj X x (Sum.inl a) (Sum.inr i) then (1:ℝ) else 0) = _
  by_cases hb : a = x i <;> simp [HAdj, hb]

lemma Hw_rl (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (i : Fin (Nat.sqrt n))
    (b : Fin n) : (H X x).w (Sum.inr i) (Sum.inl b) = if b = x i then 1 else 0 := by
  show (if HAdj X x (Sum.inr i) (Sum.inl b) then (1:ℝ) else 0) = _
  by_cases hb : b = x i <;> simp [HAdj, hb]

lemma Hw_rr (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (i j : Fin (Nat.sqrt n)) :
    (H X x).w (Sum.inr i) (Sum.inr j) = 0 := if_neg (by simp [HAdj])

noncomputable def e1 (n : ℕ) : (Fin n ⊕ Fin (Nat.sqrt n)) ≃ ↥(P1 n) :=
  Equiv.ofBijective (fun u => ⟨Sum.inl u, by simp [P1]⟩)
    ⟨fun a b hab => by simpa using congrArg Subtype.val hab,
     fun ⟨v, hv⟩ => by
       simp only [P1, Finset.mem_map, Finset.mem_univ, true_and,
         Function.Embedding.inl_apply] at hv
       obtain ⟨u, rfl⟩ := hv
       exact ⟨u, rfl⟩⟩

noncomputable def e2 (n : ℕ) : (Fin n ⊕ Fin (Nat.sqrt n)) ≃ ↥(P2 n) :=
  Equiv.ofBijective (fun u => ⟨Sum.inr u, by simp [P2]⟩)
    ⟨fun a b hab => by simpa using congrArg Subtype.val hab,
     fun ⟨v, hv⟩ => by
       simp only [P2, Finset.mem_map, Finset.mem_univ, true_and,
         Function.Embedding.inr_apply] at hv
       obtain ⟨u, rfl⟩ := hv
       exact ⟨u, rfl⟩⟩

lemma H1_w (X : SimpleGraph (Fin n)) (x y : Fin (Nat.sqrt n) → Fin n) (u v) :
    (induced (Gn X x y) (P1 n)).w (e1 n u) (e1 n v) = (H X x).w u v := by
  rcases u with a | i <;> rcases v with b | j <;> rfl

lemma H2_w (X : SimpleGraph (Fin n)) (x y : Fin (Nat.sqrt n) → Fin n) (u v) :
    (induced (Gn X x y) (P2 n)).w (e2 n u) (e2 n v) = (H X y).w u v := by
  rcases u with a | i <;> rcases v with b | j <;> rfl

lemma deg_congr {V W : Type*} [Fintype V] [Fintype W] (G : WGraph V) (G' : WGraph W)
    (e : V ≃ W) (h : ∀ u v, G'.w (e u) (e v) = G.w u v) (u : V) : G'.deg (e u) = G.deg u := by
  unfold WGraph.deg
  rw [← Equiv.sum_comp e]
  simp [h]

lemma sum_adj (X : SimpleGraph (Fin n)) (d : ℕ) (hX : IsDRegular X d) (a : Fin n) :
    ∑ b, (if X.Adj a b then (1:ℝ) else 0) = d := by
  have h1 : ((univ.filter fun b => X.Adj a b) : Set (Fin n)) = X.neighborSet a := by
    ext b; simp [SimpleGraph.mem_neighborSet]
  have h2 := hX a
  rw [← h1, Set.ncard_coe_finset] at h2
  rw [Finset.sum_boole, h2]

lemma degH_inl (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (d : ℕ)
    (hX : IsDRegular X d) (a : Fin n) :
    (H X x).deg (Sum.inl a) = d + ∑ i, (if a = x i then (1:ℝ) else 0) := by
  unfold WGraph.deg
  rw [Fintype.sum_sum_type]
  simp only [Hw_lr]
  congr 1
  exact sum_adj X d hX a

lemma degH_inr (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (i : Fin (Nat.sqrt n)) :
    (H X x).deg (Sum.inr i) = 1 := by
  have h1 : ∀ b, (H X x).w (Sum.inr i) (Sum.inl b) = if b = x i then 1 else 0 :=
    fun b => Hw_rl X x i b
  have h2 : ∀ j, (H X x).w (Sum.inr i) (Sum.inr j) = 0 := fun j => Hw_rr X x i j
  unfold WGraph.deg
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma H_posdeg (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (d : ℕ) (hd : 1 ≤ d)
    (hX : IsDRegular X d) : (H X x).PosDeg := by
  intro u
  rcases u with a | i
  · rw [degH_inl X x d hX a]
    have : 0 ≤ ∑ i, (if a = x i then (1:ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · rw [degH_inr]; norm_num

lemma eb_eq (X : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (edgeBoundary X A : ℝ) = ∑ a ∈ A, ∑ b ∈ Aᶜ, if X.Adj a b then (1:ℝ) else 0 := by
  unfold edgeBoundary
  have : {p : Fin n × Fin n | p.1 ∈ A ∧ p.2 ∉ A ∧ X.Adj p.1 p.2} =
      ↑((A ×ˢ Aᶜ).filter fun p => X.Adj p.1 p.2) := by
    ext p; simp [and_assoc]
  rw [this, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

lemma cStar_le1 (d : ℕ) (h : ℝ) : cStar d h ≤ 1 / ((d : ℝ) + 3) := min_le_left _ _
lemma cStar_le2 (d : ℕ) (h : ℝ) : cStar d h ≤ h * d / (2 * ((d : ℝ) + 3)) := min_le_right _ _

lemma cStar_pos (d : ℕ) (h : ℝ) (hh : 0 < h) (hd : 1 ≤ d) : 0 < cStar d h := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply lt_min
  · positivity
  · have : 0 < h * d := by positivity
    positivity

lemma two_sqrt_le (hn : 2 ≤ n) : 2 * Nat.sqrt n ≤ n := by
  have h1 := Nat.sqrt_le n
  rcases Nat.lt_or_ge (Nat.sqrt n) 2 with h | h
  · omega
  · nlinarith

section cond

variable (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n)

/-- the `X`-part of a vertex set -/
noncomputable def SA (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : Finset (Fin n) :=
  univ.filter fun a => Sum.inl a ∈ S

/-- the `T`-part of a vertex set -/
noncomputable def SB (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : Finset (Fin (Nat.sqrt n)) :=
  univ.filter fun i => Sum.inr i ∈ S

noncomputable def bet (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : ℝ :=
  ∑ i ∈ SB S, if x i ∈ SA S then (0:ℝ) else 1

noncomputable def eX (A : Finset (Fin n)) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ Aᶜ, if X.Adj a b then (1:ℝ) else 0

lemma S_eq (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : S = (SA S).disjSum (SB S) := by
  ext u; rcases u with a | i <;> simp [SA, SB]

lemma Sc_eq (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : Sᶜ = (SA S)ᶜ.disjSum (SB S)ᶜ := by
  ext u; rcases u with a | i <;> simp [SA, SB]

lemma r_nonneg (a : Fin n) : 0 ≤ ∑ i, if a = x i then (1:ℝ) else 0 :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma bet_nonneg (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) : 0 ≤ bet x S :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma volH (d : ℕ) (hX : IsDRegular X d) (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) :
    (H X x).vol S = ∑ a ∈ SA S, ((d : ℝ) + ∑ i, if a = x i then (1:ℝ) else 0) + (SB S).card := by
  unfold WGraph.vol
  conv_lhs => rw [S_eq S]
  rw [Finset.sum_disjSum]
  simp only [degH_inl X x d hX, degH_inr X x, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma volH_univ (d : ℕ) (hX : IsDRegular X d) :
    (H X x).vol univ = d * n + 2 * (Nat.sqrt n : ℝ) := by
  unfold WGraph.vol
  rw [Fintype.sum_sum_type]
  simp only [degH_inl X x d hX, degH_inr X x, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma volH_ge (d : ℕ) (hX : IsDRegular X d) (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) :
    (d : ℝ) * (SA S).card ≤ (H X x).vol S := by
  rw [volH X x d hX S, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have : 0 ≤ ∑ a ∈ SA S, ∑ i, if a = x i then (1:ℝ) else 0 :=
    Finset.sum_nonneg fun a _ => r_nonneg x a
  have : (0:ℝ) ≤ (SB S).card := Nat.cast_nonneg _
  linarith

lemma volH_le (d : ℕ) (hX : IsDRegular X d) (hx : Function.Injective x)
    (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) :
    (H X x).vol S ≤ (d + 2) * (SA S).card + bet x S := by
  have hrA : ∑ a ∈ SA S, (∑ i, if a = x i then (1:ℝ) else 0) =
      ∑ i, if x i ∈ SA S then (1:ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq']
  have hxA : ∑ i, (if x i ∈ SA S then (1:ℝ) else 0) ≤ (SA S).card := by
    rw [Finset.sum_boole]
    have := Finset.card_le_card_of_injOn (s := univ.filter fun i => x i ∈ SA S) (t := SA S) x
      (by intro i hi; simpa using hi) hx.injOn
    exact_mod_cast this
  have hBcard : ((SB S).card : ℝ) ≤ (SA S).card + bet x S := by
    have e : ((SB S).card : ℝ) = ∑ i ∈ SB S, (if x i ∈ SA S then (1:ℝ) else 0) + bet x S := by
      unfold bet
      rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    have h2 : ∑ i ∈ SB S, (if x i ∈ SA S then (1:ℝ) else 0) ≤
        ∑ i, (if x i ∈ SA S then (1:ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => by split_ifs <;> norm_num)
    linarith
  rw [volH X x d hX S, Finset.sum_add_distrib, hrA, Finset.sum_const, nsmul_eq_mul]
  linarith

lemma cutH_ge (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) :
    eX X (SA S) + bet x S ≤ (H X x).cut S Sᶜ := by
  unfold WGraph.cut cutCap
  rw [Sc_eq S, S_eq S, Finset.sum_disjSum]
  simp only [Finset.sum_disjSum]
  rw [← S_eq S]
  have t1 : ∀ a, 0 ≤ ∑ j ∈ (SB S)ᶜ, (H X x).w (Sum.inl a) (Sum.inr j) :=
    fun a => Finset.sum_nonneg fun j _ => (H X x).nonneg _ _
  have t2 : ∀ i, 0 ≤ ∑ j ∈ (SB S)ᶜ, (H X x).w (Sum.inr i) (Sum.inr j) :=
    fun i => Finset.sum_nonneg fun j _ => (H X x).nonneg _ _
  have t5 : ∀ i, ∑ b ∈ (SA S)ᶜ, (H X x).w (Sum.inr i) (Sum.inl b) =
      if x i ∈ SA S then 0 else 1 := by
    intro i
    simp only [Hw_rl]
    rw [Finset.sum_ite_eq']
    by_cases hi : x i ∈ SA S <;> simp [hi]
  have s1 : eX X (SA S) ≤ ∑ a ∈ SA S, (∑ b ∈ (SA S)ᶜ, (H X x).w (Sum.inl a) (Sum.inl b) +
      ∑ j ∈ (SB S)ᶜ, (H X x).w (Sum.inl a) (Sum.inr j)) := by
    unfold eX
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Hw_ll]
    linarith [t1 a]
  have s2 : bet x S ≤ ∑ i ∈ SB S, (∑ b ∈ (SA S)ᶜ, (H X x).w (Sum.inr i) (Sum.inl b) +
      ∑ j ∈ (SB S)ᶜ, (H X x).w (Sum.inr i) (Sum.inr j)) := by
    unfold bet
    refine Finset.sum_le_sum fun i _ => ?_
    rw [t5]
    linarith [t2 i]
  linarith

end cond

lemma arith_case2 (h d n m volS e A c : ℝ) (hh0 : 0 < h) (hch : c ≤ h / 2)
    (hv0 : 0 ≤ volS) (hS : volS ≤ (d * n + 2 * m) / 2) (hge : d * A ≤ volS)
    (hE : h * d * (n - A) ≤ e) (h6 : 6 * m ≤ d * n) : c * volS ≤ e := by
  have k1 : c * volS ≤ h / 2 * volS := mul_le_mul_of_nonneg_right hch hv0
  have k1' : h / 2 * volS ≤ h / 2 * ((d * n + 2 * m) / 2) :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  have k2 : h * (d * A) ≤ h * ((d * n + 2 * m) / 2) :=
    mul_le_mul_of_nonneg_left (le_trans hge hS) hh0.le
  have k3 := mul_nonneg hh0.le (sub_nonneg.mpr h6)
  linarith

lemma arith_case1 (h d A β c volS e : ℝ) (hd : 3 ≤ d) (hc0 : 0 ≤ c)
    (hc1' : c * (d + 3) ≤ 1) (hc2' : c * (2 * (d + 3)) ≤ h * d) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hvol : volS ≤ (d + 2) * A + β) (hE : h * d * A ≤ e) : c * volS ≤ e + β := by
  have q1 : c * (d + 2) ≤ h * d := by
    have : c * (d + 2) ≤ c * (2 * (d + 3)) := mul_le_mul_of_nonneg_left (by linarith) hc0
    linarith
  have q2 : c ≤ 1 := by
    have : c ≤ c * (d + 3) := le_mul_of_one_le_right hc0 (by linarith)
    linarith
  have k1 : c * (d + 2) * A ≤ h * d * A := mul_le_mul_of_nonneg_right q1 hA
  have k2 : c * β ≤ 1 * β := mul_le_mul_of_nonneg_right q2 hβ
  have k3 : c * volS ≤ c * ((d + 2) * A + β) := mul_le_mul_of_nonneg_left hvol hc0
  linarith

lemma cStar_facts (d : ℕ) (h : ℝ) (hd : 3 ≤ d) (hh0 : 0 < h) :
    cStar d h * (d + 3) ≤ 1 ∧ cStar d h * (2 * (d + 3)) ≤ h * d ∧ cStar d h ≤ h / 2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc1 := cStar_le1 d h
  have hc2 := cStar_le2 d h
  have hd3 : (0:ℝ) < d + 3 := by linarith
  have hc1' : cStar d h * (d + 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hc1 hd3.le
    rwa [div_mul_cancel₀ _ hd3.ne'] at this
  have hc2' : cStar d h * (2 * (d + 3)) ≤ h * d := by
    have := mul_le_mul_of_nonneg_right hc2 (by linarith : (0:ℝ) ≤ 2 * (d + 3))
    rwa [div_mul_cancel₀ _ (by linarith : (2 * ((d:ℝ) + 3)) ≠ 0)] at this
  refine ⟨hc1', hc2', ?_⟩
  have : h * d ≤ h * (d + 3) := mul_le_mul_of_nonneg_left (by linarith) hh0.le
  have h4 : cStar d h * (2 * (d + 3)) ≤ h / 2 * (2 * (d + 3)) := by linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

lemma H_cond (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (d : ℕ) (h : ℝ)
    (hd : 3 ≤ d) (hh0 : 0 < h)
    (hX : IsDRegular X d) (hE : Expands21 X d h) (hx : Function.Injective x) (hn : 2 ≤ n)
    (S : Finset (Fin n ⊕ Fin (Nat.sqrt n))) (hS : (H X x).vol S ≤ (H X x).vol univ / 2) :
    cStar d h * (H X x).vol S ≤ (H X x).cut S Sᶜ := by
  have hcut := cutH_ge X x S
  have hE' := hE (SA S)
  have heb : (edgeBoundary X (SA S) : ℝ) = eX X (SA S) := eb_eq X (SA S)
  obtain ⟨hc1', hc2', hch⟩ := cStar_facts d h hd hh0
  have hc0 : 0 < cStar d h := cStar_pos d h hh0 (by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hAn : (SA S).card ≤ n := by
    have := Finset.card_le_univ (SA S)
    rwa [Fintype.card_fin] at this
  rcases Nat.lt_or_ge n (2 * (SA S).card) with hcase | hcase
  · have hmin : min (SA S).card (n - (SA S).card) = n - (SA S).card := by omega
    rw [hmin, Nat.cast_sub hAn, heb] at hE'
    have h6 : (6 : ℝ) * (Nat.sqrt n : ℝ) ≤ d * n := by
      have := two_sqrt_le hn
      have h' : (2 : ℝ) * (Nat.sqrt n : ℝ) ≤ n := by exact_mod_cast this
      have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    rw [volH_univ X x d hX] at hS
    have hv0 : 0 ≤ (H X x).vol S := Finset.sum_nonneg fun v _ => deg_nonneg _ v
    have := arith_case2 h d n (Nat.sqrt n) ((H X x).vol S) (eX X (SA S)) (SA S).card
      (cStar d h) hh0 hch hv0 hS (volH_ge X x d hX S) hE' h6
    linarith [bet_nonneg x S]
  · have hmin : min (SA S).card (n - (SA S).card) = (SA S).card := by omega
    rw [hmin, heb] at hE'
    have := arith_case1 h d (SA S).card (bet x S) (cStar d h) ((H X x).vol S) (eX X (SA S))
      hd' hc0.le hc1' hc2' (Nat.cast_nonneg _) (bet_nonneg x S) (volH_le X x d hX hx S) hE'
    linarith

lemma H_lam2 (X : SimpleGraph (Fin n)) (x : Fin (Nat.sqrt n) → Fin n) (d : ℕ) (h : ℝ)
    (hd : 3 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hX : IsDRegular X d) (hE : Expands21 X d h) (hx : Function.Injective x) (hn : 2 ≤ n) :
    cStar d h ^ 2 / 2 ≤ lam (H X x) 2 := by
  apply lam2_cheeger (H X x) (H_posdeg X x d (by omega) hX)
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · exact (cStar_pos d h hh0 (by omega)).le
  · intro S hS
    exact H_cond X x d h hd hh0 hX hE hx hn S hS

end Fb8

end

section
open Finset
open ClusterDecomp ClusterDecomp.Supplement

namespace Fb8

open Classical

variable {n : ℕ} (X : SimpleGraph (Fin n)) (x y : Fin (Nat.sqrt n) → Fin n)

lemma Gw_11 (a b : Fin n) : (Gn X x y).w (.inl (.inl a)) (.inl (.inl b)) =
    if X.Adj a b then 1 else 0 := rfl
lemma Gw_12 (a : Fin n) (i : Fin (Nat.sqrt n)) :
    (Gn X x y).w (.inl (.inl a)) (.inl (.inr i)) = if a = x i then 1 else 0 := by
  show (if GnAdj X x y _ _ then (1:ℝ) else 0) = _
  by_cases hb : a = x i <;> simp [GnAdj, hb]
lemma Gw_13 (a b : Fin n) : (Gn X x y).w (.inl (.inl a)) (.inr (.inl b)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_14 (a : Fin n) (j : Fin (Nat.sqrt n)) : (Gn X x y).w (.inl (.inl a)) (.inr (.inr j)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_21 (i : Fin (Nat.sqrt n)) (a : Fin n) :
    (Gn X x y).w (.inl (.inr i)) (.inl (.inl a)) = if a = x i then 1 else 0 := by
  show (if GnAdj X x y _ _ then (1:ℝ) else 0) = _
  by_cases hb : a = x i <;> simp [GnAdj, hb]
lemma Gw_22 (i i' : Fin (Nat.sqrt n)) : (Gn X x y).w (.inl (.inr i)) (.inl (.inr i')) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_23 (i : Fin (Nat.sqrt n)) (b : Fin n) : (Gn X x y).w (.inl (.inr i)) (.inr (.inl b)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_24 (i j : Fin (Nat.sqrt n)) : (Gn X x y).w (.inl (.inr i)) (.inr (.inr j)) = 1 :=
  if_pos (by simp [GnAdj])
lemma Gw_31 (b a : Fin n) : (Gn X x y).w (.inr (.inl b)) (.inl (.inl a)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_32 (b : Fin n) (i : Fin (Nat.sqrt n)) : (Gn X x y).w (.inr (.inl b)) (.inl (.inr i)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_33 (a b : Fin n) : (Gn X x y).w (.inr (.inl a)) (.inr (.inl b)) =
    if X.Adj a b then 1 else 0 := rfl
lemma Gw_34 (b : Fin n) (j : Fin (Nat.sqrt n)) :
    (Gn X x y).w (.inr (.inl b)) (.inr (.inr j)) = if b = y j then 1 else 0 := by
  show (if GnAdj X x y _ _ then (1:ℝ) else 0) = _
  by_cases hb : b = y j <;> simp [GnAdj, hb]
lemma Gw_41 (j : Fin (Nat.sqrt n)) (a : Fin n) : (Gn X x y).w (.inr (.inr j)) (.inl (.inl a)) = 0 :=
  if_neg (by simp [GnAdj])
lemma Gw_42 (j i : Fin (Nat.sqrt n)) : (Gn X x y).w (.inr (.inr j)) (.inl (.inr i)) = 1 :=
  if_pos (by simp [GnAdj])
lemma Gw_43 (j : Fin (Nat.sqrt n)) (b : Fin n) :
    (Gn X x y).w (.inr (.inr j)) (.inr (.inl b)) = if b = y j then 1 else 0 := by
  show (if GnAdj X x y _ _ then (1:ℝ) else 0) = _
  by_cases hb : b = y j <;> simp [GnAdj, hb]
lemma Gw_44 (j j' : Fin (Nat.sqrt n)) : (Gn X x y).w (.inr (.inr j)) (.inr (.inr j')) = 0 :=
  if_neg (by simp [GnAdj])

lemma blk (z : Fin (Nat.sqrt n) → Fin n) (c : ℝ) :
    ∑ a : Fin n, ∑ i : Fin (Nat.sqrt n), (if a = z i then c else 0) = (Nat.sqrt n : ℝ) * c := by
  rw [Finset.sum_comm]
  simp

lemma blk1 (z : Fin (Nat.sqrt n) → Fin n) :
    ∑ a : Fin n, ∑ i : Fin (Nat.sqrt n), (if a = z i then (1:ℝ) else 0) = (Nat.sqrt n : ℝ) := by
  rw [blk z 1, mul_one]

lemma degG_11 (d : ℕ) (hX : IsDRegular X d) (a : Fin n) :
    (Gn X x y).deg (.inl (.inl a)) = d + ∑ i, (if a = x i then (1:ℝ) else 0) := by
  unfold WGraph.deg
  simp only [Fintype.sum_sum_type, Gw_11, Gw_12, Gw_13, Gw_14, Finset.sum_const_zero, add_zero]
  rw [sum_adj X d hX a]

lemma degG_21 (i : Fin (Nat.sqrt n)) :
    (Gn X x y).deg (.inl (.inr i)) = 1 + Nat.sqrt n := by
  unfold WGraph.deg
  simp only [Fintype.sum_sum_type, Gw_21, Gw_22, Gw_23, Gw_24, Finset.sum_const_zero, zero_add,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma degG_33 (d : ℕ) (hX : IsDRegular X d) (b : Fin n) :
    (Gn X x y).deg (.inr (.inl b)) = d + ∑ j, (if b = y j then (1:ℝ) else 0) := by
  unfold WGraph.deg
  simp only [Fintype.sum_sum_type, Gw_31, Gw_32, Gw_33, Gw_34, Finset.sum_const_zero, zero_add]
  rw [sum_adj X d hX b]

lemma degG_43 (j : Fin (Nat.sqrt n)) :
    (Gn X x y).deg (.inr (.inr j)) = 1 + Nat.sqrt n := by
  unfold WGraph.deg
  simp only [Fintype.sum_sum_type, Gw_41, Gw_42, Gw_43, Gw_44, Finset.sum_const_zero, zero_add,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma Gn_posdeg (d : ℕ) (hd : 1 ≤ d) (hX : IsDRegular X d) : (Gn X x y).PosDeg := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  intro v
  rcases v with (a | i) | (b | j)
  · rw [degG_11 X x y d hX]; linarith [r_nonneg x a]
  · rw [degG_21]; positivity
  · rw [degG_33 X x y d hX]; linarith [r_nonneg y b]
  · rw [degG_43]; positivity

/-- cluster functions -/
def cl (a0 a1 a2 : ℝ) : GnV n → ℝ
  | .inl (.inl _) => a0
  | .inl (.inr _) => a2
  | .inr (.inl _) => a1
  | .inr (.inr _) => a2

lemma En_cl (a0 a1 a2 : ℝ) :
    En (Gn X x y) (cl a0 a1 a2) =
      2 * (Nat.sqrt n : ℝ) * ((a0 - a2) ^ 2 + (a1 - a2) ^ 2) := by
  unfold En
  simp only [Fintype.sum_sum_type, Gw_11, Gw_12, Gw_13, Gw_14, Gw_21, Gw_22, Gw_23, Gw_24,
    Gw_31, Gw_32, Gw_33, Gw_34, Gw_41, Gw_42, Gw_43, Gw_44, cl, sub_self, zero_mul, one_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, blk,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma Nm_cl (d : ℕ) (hX : IsDRegular X d) (a0 a1 a2 : ℝ) :
    Nm (Gn X x y) (cl a0 a1 a2) =
      (d * n + Nat.sqrt n) * a0 ^ 2 + (d * n + Nat.sqrt n) * a1 ^ 2 +
        2 * Nat.sqrt n * (1 + Nat.sqrt n) * a2 ^ 2 := by
  unfold Nm
  simp only [Fintype.sum_sum_type, degG_11 X x y d hX, degG_21, degG_33 X x y d hX, degG_43, cl]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, blk1, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sqrt_facts (hn : 1 ≤ n) :
    0 < Real.sqrt n ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ 2 * (Nat.sqrt n : ℝ) ∧
      Real.sqrt n ^ 2 = n ∧ 1 ≤ Nat.sqrt n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_, ?_, Real.sq_sqrt (by linarith), hm1⟩
  · have h1 : ((Nat.sqrt n : ℝ)) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    calc (Nat.sqrt n : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1
  · have h1 : (n : ℝ) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
      have h2 : n ≤ (Nat.sqrt n + 1) ^ 2 :=
        le_of_lt (by simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n)
      exact_mod_cast h2
    have h3 : Real.sqrt n ≤ (Nat.sqrt n : ℝ) + 1 := by
      calc Real.sqrt n ≤ Real.sqrt (((Nat.sqrt n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (Nat.sqrt n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have : (1:ℝ) ≤ Nat.sqrt n := by exact_mod_cast hm1
    linarith

lemma lam3_le (hn : 1 ≤ n) (d : ℕ) (hd : 1 ≤ d) (hX : IsDRegular X d) :
    lam (Gn X x y) 3 ≤ 4 / Real.sqrt n := by
  obtain ⟨hs0, hms, hsm, hs2, hm1⟩ := sqrt_facts hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  set F : Fin 3 → GnV n → ℝ := fun k =>
    cl (if k = 0 then 1 else 0) (if k = 1 then 1 else 0) (if k = 2 then 1 else 0) with hF
  have hcomb : ∀ a : Fin 3 → ℝ, ∑ k, a k • F k = cl (a 0) (a 1) (a 2) := by
    intro a
    funext v
    rcases v with (p | i) | (b | j) <;> simp [F, cl, Fin.sum_univ_three]
  have hcard : 3 ≤ Fintype.card (GnV n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  apply lam_le_test (Gn X x y) (Gn_posdeg X x y d hd hX) 3 (by norm_num) hcard F
  · intro a ha hz
    apply ha
    rw [hcomb a] at hz
    have h0 := congrFun hz (.inl (.inl ⟨0, by omega⟩))
    have h1 := congrFun hz (.inr (.inl ⟨0, by omega⟩))
    have h2 := congrFun hz (.inl (.inr ⟨0, by omega⟩))
    simp only [cl, Pi.zero_apply] at h0 h1 h2
    funext k
    fin_cases k <;> simp [h0, h1, h2]
  · intro a
    rw [hcomb a, En_cl, Nm_cl X x y d hX]
    have hm0 : (1:ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hm1
    set m : ℝ := (Nat.sqrt n : ℝ)
    set s : ℝ := Real.sqrt n
    set a0 := a 0
    set a1 := a 1
    set a2 := a 2
    have hns : (n : ℝ) = s ^ 2 := hs2.symm
    -- s * En ≤ 8 * Nm
    have e0 : (a0 - a2) ^ 2 ≤ 2 * a0 ^ 2 + 2 * a2 ^ 2 := by nlinarith [sq_nonneg (a0 + a2)]
    have e1 : (a1 - a2) ^ 2 ≤ 2 * a1 ^ 2 + 2 * a2 ^ 2 := by nlinarith [sq_nonneg (a1 + a2)]
    have hms0 : 0 ≤ m * s := by positivity
    have k1 : s * (2 * m * ((a0 - a2) ^ 2 + (a1 - a2) ^ 2)) ≤
        2 * (m * s) * (2 * a0 ^ 2 + 2 * a1 ^ 2 + 4 * a2 ^ 2) := by
      have : (a0 - a2) ^ 2 + (a1 - a2) ^ 2 ≤ 2 * a0 ^ 2 + 2 * a1 ^ 2 + 4 * a2 ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * (m * s))
      linarith
    have hmsn : m * s ≤ n := by rw [hns]; nlinarith
    have k2 : 4 * (m * s) * a0 ^ 2 ≤ 8 * (d * n) * a0 ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : (n:ℝ) ≤ d * n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have k3 : 4 * (m * s) * a1 ^ 2 ≤ 8 * (d * n) * a1 ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : (n:ℝ) ≤ d * n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have k4 : 8 * (m * s) * a2 ^ 2 ≤ 16 * (m * m) * a2 ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    have hNm : 8 * ((d * n + m) * a0 ^ 2 + (d * n + m) * a1 ^ 2 + 2 * m * (1 + m) * a2 ^ 2) ≥
        8 * (d * n) * a0 ^ 2 + 8 * (d * n) * a1 ^ 2 + 16 * (m * m) * a2 ^ 2 := by
      have : 0 ≤ m * a0 ^ 2 := by positivity
      have : 0 ≤ m * a1 ^ 2 := by positivity
      have : 0 ≤ m * a2 ^ 2 := by positivity
      nlinarith
    have key : s * (2 * m * ((a0 - a2) ^ 2 + (a1 - a2) ^ 2)) ≤
        8 * ((d * n + m) * a0 ^ 2 + (d * n + m) * a1 ^ 2 + 2 * m * (1 + m) * a2 ^ 2) := by
      nlinarith
    rw [show 2 * (4 / s) * ((d * n + m) * a0 ^ 2 + (d * n + m) * a1 ^ 2 +
        2 * m * (1 + m) * a2 ^ 2) =
        8 * ((d * n + m) * a0 ^ 2 + (d * n + m) * a1 ^ 2 + 2 * m * (1 + m) * a2 ^ 2) / s by ring]
    rw [le_div_iff₀ hs0]
    linarith

lemma Gn_unweighted : IsUnweighted (Gn X x y) := by
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · show (if GnAdj X x y u v then (1:ℝ) else 0) = 0 ∨ (if GnAdj X x y u v then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  · rcases v with (a | i) | (b | j)
    · rw [Gw_11]; simp
    · exact Gw_22 X x y i i
    · rw [Gw_33]; simp
    · exact Gw_44 X x y j j

lemma induced1_posdeg (d : ℕ) (hd : 1 ≤ d) (hX : IsDRegular X d) :
    (induced (Gn X x y) (P1 n)).PosDeg := by
  intro v
  rw [← (e1 n).apply_symm_apply v, deg_congr (H X x) _ (e1 n) (H1_w X x y)]
  exact H_posdeg X x d hd hX _

lemma induced2_posdeg (d : ℕ) (hd : 1 ≤ d) (hX : IsDRegular X d) :
    (induced (Gn X x y) (P2 n)).PosDeg := by
  intro v
  rw [← (e2 n).apply_symm_apply v, deg_congr (H X y) _ (e2 n) (H2_w X x y)]
  exact H_posdeg X y d hd hX _

lemma lam_ind1 (k : ℕ) : lam (induced (Gn X x y) (P1 n)) k = lam (H X x) k :=
  lam_congr (H X x) _ (e1 n) (H1_w X x y) k

lemma lam_ind2 (k : ℕ) : lam (induced (Gn X x y) (P2 n)) k = lam (H X y) k :=
  lam_congr (H X y) _ (e2 n) (H2_w X x y) k

end Fb8

end

open Finset
open ClusterDecomp ClusterDecomp.Supplement

namespace Fb8

lemma eventually_small (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → A / Real.sqrt n ≤ δ := by
  refine ⟨max 2 ⌈(A / δ) ^ 2⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hK : (A / δ) ^ 2 ≤ n := by
    have := Nat.le_ceil ((A / δ) ^ 2)
    have h2 : (⌈(A / δ) ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hs : A / δ ≤ Real.sqrt n := by
    calc A / δ = Real.sqrt ((A / δ) ^ 2) := (Real.sqrt_sq (div_nonneg hA hδ.le)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hK
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn2
    linarith)
  rw [div_le_iff₀ hs0]
  rw [div_le_iff₀ hδ] at hs
  linarith [mul_comm δ (Real.sqrt n)]

lemma parts (d : ℕ) (h : ℝ) (hd : 3 ≤ d) (hh0 : 0 < h) (hh1 : h ≤ 1) (n : ℕ) (hn : 2 ≤ n)
    (X : SimpleGraph (Fin n)) (hX : IsDRegular X d) (hE : Expands21 X d h)
    (x : Fin (Nat.sqrt n) → Fin n) (hx : Function.Injective x)
    (P : Fin 2 → Finset (GnV n)) (hP : P = ![P1 n, P2 n]) :
    (Pairwise fun i j => Disjoint (P i) (P j)) ∧ (∀ v, ∃ i, v ∈ P i) ∧
      (∀ i, 2 ≤ (P i).card) ∧ (∀ i, (induced (Gn X x x) (P i)).PosDeg) ∧
      (∀ i, cStar d h ^ 2 / 2 ≤ lam (induced (Gn X x x) (P i)) 2) := by
  subst hP
  have hdis : Disjoint (P1 n) (P2 n) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [P1, P2, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, hv⟩ := hb
    cases hv
  have hcard : ∀ i : Fin 2, 2 ≤ (![P1 n, P2 n] i).card := by
    intro i
    fin_cases i <;> simp [P1, P2, Finset.card_map] <;> omega
  refine ⟨?_, ?_, hcard, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdis
    · exact hdis.symm
    · exact absurd rfl hij
  · intro v
    rcases v with p | p
    · exact ⟨0, by simp [P1]⟩
    · exact ⟨1, by simp [P2]⟩
  · intro i
    fin_cases i
    · exact induced1_posdeg X x x d (by omega) hX
    · exact induced2_posdeg X x x d (by omega) hX
  · intro i
    fin_cases i
    · show cStar d h ^ 2 / 2 ≤ lam (induced (Gn X x x) (P1 n)) 2
      rw [lam_ind1]
      exact H_lam2 X x d h hd hh0 hh1 hX hE hx hn
    · show cStar d h ^ 2 / 2 ≤ lam (induced (Gn X x x) (P2 n)) 2
      rw [lam_ind2]
      exact H_lam2 X x d h hd hh0 hh1 hX hE hx hn

lemma castLE_inj (n : ℕ) : Function.Injective (Fin.castLE (Nat.sqrt_le_self n)) :=
  Fin.castLE_injective _

end Fb8

open Fb8 in
theorem solution :
    ∀ (d : ℕ) (h : ℝ), 3 ≤ d → 0 < h → h ≤ 1 → ExpanderFamily d h →
      0 < cStar d h ∧
      (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (X : SimpleGraph (Fin n)), IsDRegular X d → Expands21 X d h →
          ∀ (x y : Fin (Nat.sqrt n) → Fin n), Function.Injective x → Function.Injective y →
            cStar d h ^ 2 / 2 ≤ lam (induced (Gn X x y) (P1 n)) 2 ∧
            cStar d h ^ 2 / 2 ≤ lam (induced (Gn X x y) (P2 n)) 2 ∧
            lam (Gn X x y) 3 ≤ C / Real.sqrt n) ∧
      (∀ c0 : ℝ, 0 < c0 → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (X : SimpleGraph (Fin n)), IsDRegular X d → Expands21 X d h →
          ∀ (x y : Fin (Nat.sqrt n) → Fin n), Function.Injective x → Function.Injective y →
            2 * c0 * (3 : ℝ) ^ 6 * lam (Gn X x y) 3 ≤ δ) ∧
      ¬ LemmaB1 ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : WGraph V),
          IsUnweighted G → G.PosDeg → 3 ≤ Fintype.card V →
            ∀ P : Fin 2 → Finset V,
              (Pairwise fun i j => Disjoint (P i) (P j)) →
              (∀ v, ∃ i, v ∈ P i) →
              (∀ i, 2 ≤ (P i).card) →
              (∀ i, (induced G (P i)).PosDeg) →
              ∃ i, lam (induced G (P i)) 2 ≤ C * Real.rpow (lam G 3) γ := by
  intro d h hd hh0 hh1 hfam
  have hc0 : 0 < cStar d h := cStar_pos d h hh0 (by omega)
  have hl3 : ∀ n : ℕ, 2 ≤ n → ∀ (X : SimpleGraph (Fin n)), IsDRegular X d →
      ∀ (x y : Fin (Nat.sqrt n) → Fin n), lam (Gn X x y) 3 ≤ 4 / Real.sqrt n :=
    fun n hn X hX x y => lam3_le X x y (by omega) d (by omega) hX
  have hcard3 : ∀ n : ℕ, 2 ≤ n → 3 ≤ Fintype.card (GnV n) := by
    intro n hn
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨hc0, ⟨4, by norm_num, 2, fun n hn X hX hE x y hx hy => ⟨?_, ?_, hl3 n hn X hX x y⟩⟩,
    ?_, ?_, ?_⟩
  · rw [lam_ind1]; exact H_lam2 X x d h hd hh0 hh1 hX hE hx hn
  · rw [lam_ind2]; exact H_lam2 X y d h hd hh0 hh1 hX hE hy hn
  · intro c0 hc0' δ hδ
    obtain ⟨N, hN2, hN⟩ := eventually_small (2 * c0 * 3 ^ 6 * 4) δ (by positivity) hδ
    refine ⟨N, fun n hn X hX hE x y hx hy => ?_⟩
    have h1 := hl3 n (le_trans hN2 hn) X hX x y
    have h2 := hN n hn
    have h3 : 2 * c0 * (3 : ℝ) ^ 6 * lam (Gn X x y) 3 ≤ 2 * c0 * 3 ^ 6 * (4 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [show 2 * c0 * (3:ℝ) ^ 6 * (4 / Real.sqrt n) = 2 * c0 * 3 ^ 6 * 4 / Real.sqrt n by ring] at h3
    linarith
  · rintro ⟨c0, hc0', hB⟩
    obtain ⟨N, hN2, hN⟩ := eventually_small (2 * c0 * 3 ^ 6 * 4) (cStar d h ^ 2 / 4)
      (by positivity) (by positivity)
    obtain ⟨n, hnN, X, hX, hE⟩ := hfam N
    have hn : 2 ≤ n := le_trans hN2 hnN
    set x : Fin (Nat.sqrt n) → Fin n := Fin.castLE (Nat.sqrt_le_self n)
    have hx : Function.Injective x := castLE_inj n
    obtain ⟨hPd, hPc, hPcard, hPpos, hPlam⟩ :=
      parts d h hd hh0 hh1 n hn X hX hE x hx ![P1 n, P2 n] rfl
    obtain ⟨i, hi⟩ := hB (GnV n) (Gn X x x) (Gn_unweighted X x x) (Gn_posdeg X x x d (by omega) hX)
      3 (by norm_num) (hcard3 n hn) 2 ![P1 n, P2 n] (by norm_num) (by norm_num) hPd hPc hPcard hPpos
    have h1 := hl3 n hn X hX x x
    have h2 := hN n hnN
    have h3 : 2 * c0 * ((3 : ℕ) : ℝ) ^ 6 * lam (Gn X x x) 3 ≤
        2 * c0 * 3 ^ 6 * (4 / Real.sqrt n) := by
      push_cast
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [show 2 * c0 * (3:ℝ) ^ 6 * (4 / Real.sqrt n) = 2 * c0 * 3 ^ 6 * 4 / Real.sqrt n by ring]
      at h3
    have h4 := hPlam i
    have h5 : cStar d h ^ 2 / 2 ≤ 2 * c0 * 3 ^ 6 * 4 / Real.sqrt n := le_trans (le_trans h4 hi) h3
    have : 0 < cStar d h ^ 2 := by positivity
    linarith
  · rintro ⟨γ, hγ, C, hC, hB⟩
    set c := cStar d h
    set t : ℝ := c ^ 2 / (4 * C) with ht
    have ht0 : 0 < t := by positivity
    set ε0 : ℝ := t ^ (1 / γ) with hε0
    have hε00 : 0 < ε0 := Real.rpow_pos_of_pos ht0 _
    have hε0t : ε0 ^ γ = t := by
      rw [hε0, ← Real.rpow_mul ht0.le, one_div, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
    obtain ⟨N, hN2, hN⟩ := eventually_small 4 ε0 (by norm_num) hε00
    obtain ⟨n, hnN, X, hX, hE⟩ := hfam N
    have hn : 2 ≤ n := le_trans hN2 hnN
    set x : Fin (Nat.sqrt n) → Fin n := Fin.castLE (Nat.sqrt_le_self n)
    have hx : Function.Injective x := castLE_inj n
    obtain ⟨hPd, hPc, hPcard, hPpos, hPlam⟩ :=
      parts d h hd hh0 hh1 n hn X hX hE x hx ![P1 n, P2 n] rfl
    obtain ⟨i, hi⟩ := hB (GnV n) (Gn X x x) (Gn_unweighted X x x)
      (Gn_posdeg X x x d (by omega) hX) (hcard3 n hn) ![P1 n, P2 n] hPd hPc hPcard hPpos
    have h1 := hl3 n hn X hX x x
    have h2 := hN n hnN
    have hl0 : 0 ≤ lam (Gn X x x) 3 :=
      lam_nonneg (Gn X x x) (Gn_posdeg X x x d (by omega) hX) 3 (by norm_num) (hcard3 n hn)
    have h5 : Real.rpow (lam (Gn X x x) 3) γ ≤ t := by
      have : Real.rpow (lam (Gn X x x) 3) γ ≤ ε0 ^ γ :=
        Real.rpow_le_rpow hl0 (le_trans h1 h2) hγ.le
      rw [hε0t] at this
      exact this
    have h6 : C * Real.rpow (lam (Gn X x x) 3) γ ≤ C * t := mul_le_mul_of_nonneg_left h5 hC.le
    have h7 : C * t = c ^ 2 / 4 := by rw [ht]; field_simp
    have h4 := hPlam i
    have : 0 < c ^ 2 := by positivity
    linarith
