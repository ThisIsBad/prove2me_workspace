import Mathlib
import Definitions.Def_EthierKurtz_SDEState

open MeasureTheory
open scoped ENNReal

namespace GPhNGIDiffusion.EMError

variable {d : ℕ}

/-- `h ∈ Lip(1)`: `|h(x) − h(y)| ≤ |x − y|` for all `x, y ∈ ℝ^d` (§1.4, p. 8). -/
def IsLip1 (h : EthierKurtz.SDEState d → ℝ) : Prop :=
  ∀ x y, |h x - h y| ≤ ‖x - y‖

/-- `h ∈ Lip₀(1)`: `h ∈ Lip(1)` and `h(0) = 0` (§1.4, p. 8). -/
def IsLip1Zero (h : EthierKurtz.SDEState d → ℝ) : Prop :=
  IsLip1 h ∧ h 0 = 0

/-- The Wasserstein-1 distance in the dual form (1.5), p. 8:
`d_W(µ₁, µ₂) = sup_{h ∈ Lip(1)} |∫ h dµ₁ − ∫ h dµ₂|`.
It is valued in `[0, ∞]` and set to `∞` unless both measures are finite and have a finite first
moment; under those conditions every `h ∈ Lip(1)` is integrable, so no integral below takes Lean's
default value. -/
noncomputable def dW (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) : ℝ≥0∞ :=
  if μ₁ Set.univ < ∞ ∧ μ₂ Set.univ < ∞ ∧
      (∫⁻ x, ‖x‖ₑ ∂μ₁) < ∞ ∧ (∫⁻ x, ‖x‖ₑ ∂μ₂) < ∞ then
    ⨆ (h : EthierKurtz.SDEState d → ℝ) (_ : IsLip1 h),
      ENNReal.ofReal |∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₂|
  else ⊤

/-- The total variation distance (p. 8):
`‖µ₁ − µ₂‖_TV = sup { |∫ h dµ₁ − ∫ h dµ₂| : h ∈ B_b(ℝ^d, ℝ), ‖h‖_∞ ≤ 1 }`
(twice the probabilists' `sup_A |µ₁(A) − µ₂(A)|`). Set to `∞` unless both measures are finite. -/
noncomputable def tvNorm (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) : ℝ≥0∞ :=
  if μ₁ Set.univ < ∞ ∧ μ₂ Set.univ < ∞ then
    ⨆ (h : EthierKurtz.SDEState d → ℝ) (_ : Measurable h ∧ ∀ x, |h x| ≤ 1),
      ENNReal.ofReal |∫ x, h x ∂μ₁ - ∫ x, h x ∂μ₂|
  else ⊤

/-- The weighted total variation norm (p. 8), for a weight `V : ℝ^d → ℝ₊`:
`‖µ₁ − µ₂‖_{TV,V} = sup { |∫ ϕ dµ₁ − ∫ ϕ dµ₂| : ‖ϕ‖_V ≤ 1 }`, where
`‖ϕ‖_V = sup_x |ϕ(x)| / (1 + V(x))`, i.e. the supremum over measurable `ϕ` with
`|ϕ(x)| ≤ 1 + V(x)` for all `x`. Set to `∞` unless `∫ (1 + V) dµᵢ < ∞` for both measures; under that
condition every admissible `ϕ` is integrable. -/
noncomputable def tvNormWeighted (V : EthierKurtz.SDEState d → ℝ)
    (μ₁ μ₂ : Measure (EthierKurtz.SDEState d)) : ℝ≥0∞ :=
  if (∫⁻ x, ENNReal.ofReal (1 + V x) ∂μ₁) < ∞ ∧ (∫⁻ x, ENNReal.ofReal (1 + V x) ∂μ₂) < ∞ then
    ⨆ (ϕ : EthierKurtz.SDEState d → ℝ) (_ : Measurable ϕ ∧ ∀ x, |ϕ x| ≤ 1 + V x),
      ENNReal.ofReal |∫ x, ϕ x ∂μ₁ - ∫ x, ϕ x ∂μ₂|
  else ⊤

end GPhNGIDiffusion.EMError
