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

lemma log_mul_pow (x : ℝ) (h1 : x < 1) (n : ℕ) :
    Real.negMulLog ((1 - x) * x ^ n) =
      (-(1 - x) * Real.log (1 - x)) * x ^ n + (-(1 - x) * Real.log x) * (n * x ^ n) := by
  unfold Real.negMulLog
  by_cases hx : x ^ n = 0
  · simp [hx]
  · rw [Real.log_mul (by linarith) hx, Real.log_pow]; ring

end DuanEP.Pure.Ent

open DuanEP.Pure DuanEP.Pure.Ent

theorem solution (r : ℝ) :
    HasSum (fun p : ℕ × ℕ => ‖pairCoeff r p‖ ^ 2) 1 ∧
      entanglement (pairCoeff r) = ENNReal.ofReal
        (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) - Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)) := by
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have hcs := Real.cosh_sq r
  have e1 : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith
  have e2 : Real.tanh r ^ 2 = Real.sinh r ^ 2 / Real.cosh r ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hpos : 0 < 1 - Real.tanh r ^ 2 := by rw [e1]; positivity
  set x := Real.tanh r ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; linarith
  have hg := (hasSum_geometric_of_norm_lt_one hn)
  have hd : HasSum (fun n : ℕ => (1 - x) * x ^ n) 1 := by
    have := hg.mul_left (1 - x)
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  have hsq : ∀ a : ℕ, (Real.sqrt (1 - x) * Real.tanh r ^ a) ^ 2 = (1 - x) * x ^ a := by
    intro a
    rw [mul_pow, Real.sq_sqrt hpos.le, hx, ← pow_mul, ← pow_mul, mul_comm a 2]
  constructor
  · have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    rw [← hinj.hasSum_iff]
    · convert hd using 1
      funext a
      simp only [Function.comp, pairCoeff, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact hsq a
    · rintro ⟨a, b⟩ hab
      have : a ≠ b := fun h => hab ⟨a, by simp [h]⟩
      simp [pairCoeff, this]
  · unfold entanglement
    rw [marg (pairCoeff r) (fun n => (1 - x) * x ^ n)]
    · apply entropy_dg _ _ (fun i => by positivity) hd
      simp only [log_mul_pow x (by linarith)]
      have h2 := (hg.mul_left (-(1 - x) * Real.log (1 - x))).add
        ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (-(1 - x) * Real.log x))
      refine hs_conv h2 (fun _ => rfl) ?_
      rw [e1, Real.log_inv]
      by_cases hs : Real.sinh r = 0
      · have : x = 0 := by rw [e2, hs]; simp
        have hc1 : Real.cosh r ^ 2 = 1 := by rw [hcs, hs]; simp
        rw [this, hc1, hs]; simp
      · rw [e2, Real.log_div (by positivity) (by positivity)]
        field_simp
        rw [hcs]; ring
    · intro a b hab; simp [pairCoeff, hab]
    · intro a
      simp only [pairCoeff, if_true]
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [← hsq a, pow_two (√(1 - x) * _)]
