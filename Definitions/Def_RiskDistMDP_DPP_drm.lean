import Mathlib
import Definitions.Def_RiskDistMDP_DPP_IsDistRiskMeasure
import Definitions.Def_RiskDistMDP_DPP_rcd

set_option autoImplicit false

open MeasureTheory Set

namespace RiskDistMDP.DPP

open Classical in
/-- `σ` applied only inside its domain `𝒫_b(ℝ)`: `guardσ σ μ = σ μ` if `μ ∈ 𝒫_b(ℝ)` and `0`
otherwise. Used in the DRM (2.9), where the regular conditional distributions of bounded random
variables lie in `𝒫_b(ℝ)` for `ℙ`-a.e. `ω`. -/
noncomputable def guardσ (σ : Measure ℝ → EReal) (μ : Measure ℝ) : EReal :=
  if InPb μ then σ μ else 0

/-- The **finite-horizon DRM** `ς^{𝔛,γ}_{t,x,T}(ℨ)` of arXiv:2203.09612v4, (2.9), p.9:
for `0 < t < T`, `ς_{t,x,T}(ℨ) := σ_{t,x}(P^{W^T_t | 𝒰_t})` with
`W^T_t = Z_t + γ ς_{t+1, X_{t+1}, T}(ℨ)`, and `ς_{T,x,T}(ℨ) := σ_{T,x}(P^{Z_T | 𝒰_T})`.

`drm σ γ Pr 𝒰 𝔛 Z T t x ω` is the value at `(x, ω)`; `𝒰 t` is the decision information and
`𝔛 = (X_t)` the state process.

**Formalization Note**
* The recursion runs downward from `t = T`; for `t > T` the value is `0` and is never used.
* `σ_{t,x}` is applied through `guardσ`: to the regular conditional distribution when it lies in
  `𝒫_b(ℝ)`, and `0` otherwise. For `ℨ ⊂ L^∞` the conditional distributions are in `𝒫_b(ℝ)` for
  `ℙ`-a.e. `ω` (Lemma 2.7), so this changes the DRM only on a `ℙ`-null set, and it makes the joint
  measurability of Lemma 2.7 hold for every version.
* `W^T_t` uses the real number `(ς_{t+1,X_{t+1},T}(ℨ)).toReal`; Lemma 2.7 (`lemma_2_7`) states
  that these values are finite a.s. -/
noncomputable def drm {Ω 𝕏 : Type*} [mΩ : MeasurableSpace Ω] (σ : ℕ → 𝕏 → Measure ℝ → EReal)
    (γ : ℝ) (Pr : Measure Ω) [IsFiniteMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω) (𝔛 : ℕ → Ω → 𝕏)
    (Z : ℕ → Ω → ℝ) (T t : ℕ) : 𝕏 → Ω → EReal :=
  if _h : t < T then
    fun x ω => guardσ (σ t x)
      (rcd Pr (𝒰 t) (fun ω' => Z t ω' + γ * (drm σ γ Pr 𝒰 𝔛 Z T (t + 1) (𝔛 (t + 1) ω') ω').toReal) ω)
  else if t = T then
    fun x ω => guardσ (σ T x) (rcd Pr (𝒰 T) (Z T) ω)
  else
    fun _ _ => 0
termination_by T - t
decreasing_by omega

/-- The random variable `W^T_t = Z_t + γ ς^{𝔛,γ}_{t+1,X_{t+1},T}(ℨ)` of arXiv:2203.09612v4, p.9
(for `0 < t < T`), whose regular conditional distribution given `𝒰_t` defines `ς_{t,x,T}`. -/
noncomputable def drmW {Ω 𝕏 : Type*} [mΩ : MeasurableSpace Ω] (σ : ℕ → 𝕏 → Measure ℝ → EReal)
    (γ : ℝ) (Pr : Measure Ω) [IsFiniteMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω) (𝔛 : ℕ → Ω → 𝕏)
    (Z : ℕ → Ω → ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  Z t ω + γ * (drm σ γ Pr 𝒰 𝔛 Z T (t + 1) (𝔛 (t + 1) ω) ω).toReal

/-- The DRM at time `0`, `ς^{𝔛,γ}_{0,T}(ℨ) := σ₀(ℒ(Z₀ + γ ς^𝔛_{1,X₁,T}(ℨ)))`
(arXiv:2203.09612v4, p.9), for `T ∈ ℕ`.

**Formalization Note** `ℒ(·)` is the push-forward of `Pr`. `σ₀` is applied directly (it may take
the value `+∞`, so the result is kept in `EReal`). -/
noncomputable def drm0 {Ω 𝕏 : Type*} [mΩ : MeasurableSpace Ω] (σ0 : Measure ℝ → EReal)
    (σ : ℕ → 𝕏 → Measure ℝ → EReal) (γ : ℝ) (Pr : Measure Ω) [IsFiniteMeasure Pr]
    (𝒰 : ℕ → MeasurableSpace Ω) (𝔛 : ℕ → Ω → 𝕏) (Z : ℕ → Ω → ℝ) (T : ℕ) : EReal :=
  σ0 (Pr.map fun ω => Z 0 ω + γ * (drm σ γ Pr 𝒰 𝔛 Z T 1 (𝔛 1 ω) ω).toReal)

end RiskDistMDP.DPP
