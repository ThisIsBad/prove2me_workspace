import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

namespace ClassicalShadow.Linear
theorem theorem_1 {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ)
    {M : ℕ} (hM : 1 ≤ M) (O : Fin M → Op n) (hO : ∀ i, (O i).IsHermitian)
    (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (K N : ℕ) (hK : 2 * Real.log (2 * M / δ) ≤ K) (hN1 : 1 ≤ N)
    (hN : ∀ i, 34 / ε ^ 2 * shadowNorm E (traceless (O i)) ^ 2 ≤ N) :
    1 - δ ≤ sampleProb (K := K) (N := N) E ρ
      (fun ω => ∀ i, |momEstimate E (O i) ω - ((O i) * ρ).trace.re| ≤ ε) := by sorry
end ClassicalShadow.Linear

