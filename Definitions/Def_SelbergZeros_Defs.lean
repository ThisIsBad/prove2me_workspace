import Mathlib

namespace SelbergZeros

open scoped ComplexConjugate
open Complex Set

noncomputable section

def FiniteGrowth (G : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ k : ℕ, ∀ s : ℂ, ‖G s‖ ≤ Real.exp (A * (1 + ‖s‖) ^ k)

def Ramanujan (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ ε

def EulerLog (F : ℂ → ℂ) : Prop :=
  ∃ b : ℕ → ℂ,
    (∀ n, b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) ∧
    (∃ θ C : ℝ, θ < 1 / 2 ∧ 0 < C ∧ ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = Complex.exp (LSeries b s)

structure GammaData where
  logQ : ℝ
  r : ℕ
  scale : Fin r → ℝ
  shift : Fin r → ℂ
  pos : ∀ i, 0 < scale i
  admissible : ∀ i, 0 ≤ (shift i).re
  ε : ℂ
  unit : ‖ε‖ = 1

def GammaData.degree (D : GammaData) : ℝ := 2 * ∑ i, D.scale i

def GammaData.factor (D : GammaData) (s : ℂ) : ℂ :=
  Complex.exp (D.logQ * s) * ∏ i, Complex.Gamma (D.scale i * s + D.shift i)

def GammaData.Equation (D : GammaData) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → s ≠ 1 → D.factor s ≠ 0 → D.factor (1 - conj s) ≠ 0 →
    D.factor s * F s = D.ε * conj (D.factor (1 - conj s) * F (1 - conj s))

def IsSelberg (F : ℂ → ℂ) : Prop :=
  (∃ a : ℕ → ℂ, a 1 = 1 ∧ Ramanujan a ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s)) ∧
  (∃ m : ℕ, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ FiniteGrowth H ∧
    ∀ s : ℂ, s ≠ 1 → H s = (s - 1)^m * F s) ∧
  (∃ D : GammaData, D.Equation F) ∧ EulerLog F

def SelbergGRH : Prop :=
  ∀ F : ℂ → ℂ, IsSelberg F → ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2

def lo : ℝ := 11 / 20
def hi : ℝ := 23 / 40

def RealCounterexample : Prop :=
  ∃ F : ℂ → ℂ, IsSelberg F ∧ Differentiable ℂ F ∧ ∃ x ∈ Ioo lo hi, F x = 0

end

end SelbergZeros