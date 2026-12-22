import Mathlib
import Definitions.Def_DuanEP_Pure_pairCoeff
import Definitions.Def_DuanEP_Pure_outcomeState
import Definitions.Def_DuanEP_Pure_entanglement
import Definitions.Def_DuanEP_Pure_IsMaximallyEntangled

open Filter Topology
open scoped ENNReal

namespace DuanEP.Pure.Ent

open Matrix Polynomial
open QAlgorithms.Papers.Independent.Frontier18.P01

attribute [local instance] Classical.propDecidable

noncomputable def TsumX (φ : ℝ → ℝ) (q : ℂ[X]) : ℝ := (q.roots.map fun z => φ z.re).sum

lemma trace_cfc_reX {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℂ) (hM : M.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ M).trace).re = TsumX φ M.charpoly := by
  rw [TsumX, hM.roots_charpoly_eq_eigenvalues, hM.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Multiset.map_map, Function.comp_def, Matrix.trace_diagonal]

lemma trace_cfc_diag {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℝ) (φ : ℝ → ℝ) :
    ((cfc φ (diagonal (fun s => (d s : ℂ)))).trace).re = ∑ s, φ (d s) := by
  have hH : (diagonal (fun s => (d s : ℂ))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext s; simp
  rw [trace_cfc_reX _ hH]
  have hcp : (diagonal (fun s => (d s : ℂ))).charpoly = ∏ s, (X - C (d s : ℂ)) := by
    simp [Matrix.charpoly_diagonal]
  rw [hcp, TsumX]
  have : (∏ s, (X - C (d s : ℂ))) =
      ((Finset.univ.val.map (fun s => (d s : ℂ))).map (fun a => X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  simp [Multiset.map_map, Function.comp_def]

/-- the diagonal operator with real entries `d` -/
noncomputable def dg {I : Type} (d : I → ℝ) : Matrix I I ℂ := diagonal (fun s => (d s : ℂ))

lemma dg_eq {I : Type} (d : I → ℝ) (a : I) : dg d a a = (d a : ℂ) := by
  unfold dg; exact diagonal_apply_eq _ _

lemma dg_ne {I : Type} (d : I → ℝ) (a b : I) (h : a ≠ b) : dg d a b = 0 := by
  unfold dg; exact diagonal_apply_ne _ h

lemma finite_dg {Q : Type} [Fintype Q] [DecidableEq Q] (d : Q → ℝ) :
    finiteEntropy (dg d) = ENNReal.ofReal
      (∑ s, Real.negMulLog (d s) - Real.negMulLog (∑ s, d s)) := by
  have e : dg d = diagonal (fun s => (d s : ℂ)) := by
    unfold dg; congr 1; exact Subsingleton.elim _ _
  rw [e]
  unfold finiteEntropy
  rw [trace_cfc_diag]
  have : (diagonal (fun s => (d s : ℂ))).trace.re = ∑ s, d s := by
    simp [Matrix.trace_diagonal]
  rw [this]
  congr 1
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

lemma hs_conv {I : Type} {f g : I → ℝ} {a b : ℝ} (h : HasSum f a) (e : ∀ j, g j = f j)
    (e2 : b = a) : HasSum g b := by
  rw [e2, funext e]; exact h

lemma compress_dg {I : Type} (d : I → ℝ) (s : Finset I) :
    coordinateCompression s (dg d) = dg (fun i : s => d i) := by
  funext i j
  simp only [coordinateCompression, dg, diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · have : (i : I) ≠ j := fun h' => h (Subtype.ext h')
    simp [h, this]

lemma entropy_dg {I : Type} (d : I → ℝ) (E : ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : HasSum d 1)
    (hE : HasSum (fun i => Real.negMulLog (d i)) E) :
    homogeneousEntropy (dg d) = ENNReal.ofReal E := by
  have hd1 : ∀ i, d i ≤ 1 := fun i => le_hasSum h1 i (fun _ _ => h0 _)
  have key : ∀ s : Finset I, finiteEntropy (coordinateCompression s (dg d)) =
      ENNReal.ofReal (∑ i ∈ s, Real.negMulLog (d i) - Real.negMulLog (∑ i ∈ s, d i)) := by
    intro s
    rw [compress_dg, finite_dg, Finset.sum_coe_sort s (fun i => Real.negMulLog (d i)),
      Finset.sum_coe_sort s d]
  unfold homogeneousEntropy
  apply le_antisymm
  · refine iSup_le fun s => ?_
    rw [key]
    apply ENNReal.ofReal_le_ofReal
    have a := sum_le_hasSum s (fun i _ => Real.negMulLog_nonneg (h0 i) (hd1 i)) hE
    have b := Real.negMulLog_nonneg (Finset.sum_nonneg fun i (_ : i ∈ s) => h0 i)
      (sum_le_hasSum s (fun i _ => h0 i) h1)
    linarith
  · have t : Tendsto (fun s : Finset I =>
        ENNReal.ofReal (∑ i ∈ s, Real.negMulLog (d i) - Real.negMulLog (∑ i ∈ s, d i)))
        atTop (𝓝 (ENNReal.ofReal E)) := by
      apply (ENNReal.continuous_ofReal.tendsto _).comp
      have h2 := (Real.continuous_negMulLog.tendsto 1).comp h1
      have := Tendsto.sub hE h2
      simpa using this
    refine le_of_tendsto' t fun s => ?_
    rw [← key]
    exact le_iSup (fun s : Finset I => finiteEntropy (coordinateCompression s (dg d))) s

lemma marg {I : Type} (ψ : I × I → ℂ) (d : I → ℝ) (h0 : ∀ a b, a ≠ b → ψ (a, b) = 0)
    (h1 : ∀ a, ψ (a, a) * star (ψ (a, a)) = d a) :
    traceSecond (pureKernel ψ) = dg d := by
  funext i j
  unfold traceSecond pureKernel dg
  rw [tsum_eq_single i (fun r hr => by rw [h0 i r hr.symm, zero_mul])]
  by_cases h : i = j
  · subst h; rw [h1, diagonal_apply_eq]
  · rw [h0 j i (Ne.symm h), diagonal_apply_ne _ h]; simp

lemma card_adt (m j : ℕ) : (Finset.Nat.antidiagonalTuple m j).card = (j + m - 1).choose j := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin m))) j
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.add_comm j m, ← h]
  symm
  apply Finset.card_bij (fun (f : Fin m →₀ ℕ) _ => (⇑f : Fin m → ℕ))
  · intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa [Finsupp.sum_fintype] using hf.1
  · intro f _ g _ h
    exact DFunLike.coe_injective h
  · intro b hb
    rw [Finset.Nat.mem_antidiagonalTuple] at hb
    refine ⟨Finsupp.equivFunOnFinite.symm b, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa [Finsupp.sum_fintype] using hb

lemma fCount_pos (m j : ℕ) (hm : 1 ≤ m) : 0 < fCount m j := by
  unfold fCount; exact Nat.choose_pos (by omega)

/-- uniform weights on the tuples of sum `j` -/
noncomputable def w (m j : ℕ) (a : Fin m → ℕ) : ℝ :=
  if a ∈ Finset.Nat.antidiagonalTuple m j then ((fCount m j : ℝ))⁻¹ else 0

lemma marg_outcome (m j : ℕ) :
    traceSecond (pureKernel (outcomeState m j)) = dg (w m j) := by
  apply marg
  · intro a b hab; simp [outcomeState, hab]
  · intro a
    have hiff : totalNumber a = j ↔ a ∈ Finset.Nat.antidiagonalTuple m j :=
      Finset.Nat.mem_antidiagonalTuple.symm
    unfold outcomeState w
    by_cases h : totalNumber a = j
    · rw [if_pos ⟨rfl, h⟩, if_pos (hiff.1 h), Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    · rw [if_neg (fun h' => h h'.2), if_neg (fun h' => h (hiff.2 h'))]
      simp

lemma sum_w (m j : ℕ) (g : ℝ → ℝ) (g0 : g 0 = 0) :
    HasSum (fun a => g (w m j a)) (fCount m j * g ((fCount m j : ℝ))⁻¹) := by
  have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
    (s := Finset.Nat.antidiagonalTuple m j) (f := fun a => g (w m j a))
    (fun a ha => by simp only [w, if_neg ha, g0])
  refine hs_conv this (fun _ => rfl) ?_
  rw [Finset.sum_congr rfl (fun a ha => by rw [w, if_pos ha] : ∀ a ∈ Finset.Nat.antidiagonalTuple m j,
    g (w m j a) = g ((fCount m j : ℝ))⁻¹), Finset.sum_const, card_adt, nsmul_eq_mul]
  rfl

lemma entropy_outcome (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    entanglement (outcomeState m j) = ENNReal.ofReal (Real.log (fCount m j)) := by
  have hf : (0 : ℝ) < fCount m j := by exact_mod_cast fCount_pos m j hm
  unfold entanglement
  rw [marg_outcome]
  apply entropy_dg
  · intro a; unfold w; split_ifs <;> positivity
  · refine hs_conv (sum_w m j id rfl) (fun _ => rfl) ?_
    simp only [id]; field_simp
  · refine hs_conv (sum_w m j Real.negMulLog Real.negMulLog_zero) (fun _ => rfl) ?_
    unfold Real.negMulLog
    rw [Real.log_inv]; field_simp

lemma maxent_outcome (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    IsMaximallyEntangled (outcomeState m j) (fCount m j) := by
  refine ⟨fCount_pos m j hm, ?_⟩
  have e : Fin (fCount m j) ≃ {a // a ∈ Finset.Nat.antidiagonalTuple m j} :=
    (Finset.equivFinOfCardEq (card_adt m j)).symm
  refine ⟨fun k => lp.single 2 (e k : Fin m → ℕ) (1 : ℂ), ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro k l
    rw [lp.inner_single_left]
    by_cases h : k = l
    · subst h; simp [lp.single_apply]
    · have : (e k : Fin m → ℕ) ≠ e l := fun h' => h (e.injective (Subtype.ext h'))
      simp [lp.single_apply, h, this]
  · rw [marg_outcome]
    funext a b
    have hr : ∀ k, QAlgorithms.Papers.Independent.Dependency50.P33.rankOne
        (lp.single 2 (e k : Fin m → ℕ) (1 : ℂ) : QAlgorithms.RealRegisters.Hilbert (Fin m → ℕ)) a b =
        if a = b ∧ (e k : Fin m → ℕ) = a then 1 else 0 := by
      intro k
      unfold QAlgorithms.Papers.Independent.Dependency50.P33.rankOne
      by_cases h1 : (e k : Fin m → ℕ) = a
      · by_cases h2 : a = b
        · subst h2; simp [lp.single_apply, h1]
        · have : b ≠ (e k : Fin m → ℕ) := by rw [h1]; exact Ne.symm h2
          simp [lp.single_apply, h2, this]
      · simp [lp.single_apply, h1, Ne.symm h1]
    simp only [hr]
    by_cases hab : a = b
    · subst hab
      rw [dg_eq]
      unfold w
      by_cases ha : a ∈ Finset.Nat.antidiagonalTuple m j
      · rw [if_pos ha, Finset.sum_eq_single (e.symm ⟨a, ha⟩)]
        · simp
        · intro k _ hk
          rw [if_neg]
          rintro ⟨_, h⟩
          apply hk
          rw [Equiv.eq_symm_apply]; exact Subtype.ext h
        · simp
      · rw [if_neg ha, Finset.sum_eq_zero]
        · simp
        · intro k _
          rw [if_neg]
          rintro ⟨_, h⟩
          exact ha (h ▸ (e k).2)
    · rw [dg_ne _ _ _ hab]
      simp [hab]

end DuanEP.Pure.Ent

open DuanEP.Pure DuanEP.Pure.Ent

theorem solution (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    IsMaximallyEntangled (outcomeState m j) (fCount m j) ∧
      entanglement (outcomeState m j) = ENNReal.ofReal (Real.log (fCount m j)) :=
  ⟨maxent_outcome m hm j, entropy_outcome m hm j⟩
