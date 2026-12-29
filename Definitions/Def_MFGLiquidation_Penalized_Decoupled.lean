import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_MFGLiquidation_Penalized_Setting

namespace MFGLiquidation.Penalized

open MeasureTheory ProbabilityTheory Filter Topology Peng1990.SMP
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : ℕ}

/-- The decoupled FBSDE (2.10) for a given singular Riccati solution `A`:
`dX = −(AX + B)/(2η) dt` on `[0, T]`, `X_0 = 𝒳`;
`−dB = (κ E[(AX + B)/(2η) | 𝓕⁰] − AB/(2η)) dt − Z^B dW̃` on every `[0, τ]`, `τ < T`;
`B_T = 0`. -/
def SolvesFBSDE210 {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P)
    (A X B : ℝ≥0 → Ω → ℝ) (ZB : Fin (k + 1) → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t ≤ D.T,
      IntegrableOn (fun s : ℝ => (A s.toNNReal ω * X s.toNNReal ω + B s.toNNReal ω)
        / (2 * D.η s.toNNReal ω)) (Set.Icc 0 (t : ℝ)) ∧
      X t ω = D.𝒳 ω - ∫ s in Set.Icc (0 : ℝ) t,
        (A s.toNNReal ω * X s.toNNReal ω + B s.toNNReal ω) / (2 * D.η s.toNNReal ω)) ∧
    IsStronglyProgressive (filtF hD) X ∧
    (∃ ν, IsCondExpVersion (filtF0 hD) P D.T
        (fun t ω => (A t ω * X t ω + B t ω) / (2 * D.η t ω)) ν ∧
      ∀ τ < D.T, SolvesScalarBSDE (filtF hD) P τ D.W (B τ)
        (fun s ω b _ => D.κ s ω * ν s ω - A s ω * b / (2 * D.η s ω)) B ZB) ∧
    (∀ᵐ ω ∂P, B D.T ω = 0)

/-- The solution class of Lemma 2.6 / Proposition 2.8:
`ℋ_α × ℋ_γ × D² × L²([0, T]; ℝ^m) × L²([0, T−]; ℝ^m)`. -/
def ClassFBSDE211 {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (γ : ℝ)
    (X B Y : ℝ≥0 → Ω → ℝ) (ZB ZY : Fin (k + 1) → ℝ≥0 → Ω → ℝ) : Prop :=
  MemH (filtF hD) P D.T (D.alpha P) X ∧ MemH (filtF hD) P D.T γ B ∧
    IsD2 (filtF hD) P D.T Y ∧ IsL2Vec (filtF hD) P D.T ZB ∧ IsL2VecMinus (filtF hD) P D.T ZY

/-- The regular Riccati BSDE (4.3) = (A.3): `−dAⁿ = (2λ − (Aⁿ)²/(2η)) dt − Z^{Aⁿ} dW̃`
on `[0, T]`, `Aⁿ_T = 2n`, in `S²([0, T]) × L²([0, T]; ℝ^m)`. -/
def IsRegularRiccati {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (n : ℕ)
    (An : ℝ≥0 → Ω → ℝ) (ZAn : Fin (k + 1) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsS2 (filtF hD) P D.T An ∧ IsL2Vec (filtF hD) P D.T ZAn ∧
    SolvesScalarBSDE (filtF hD) P D.T D.W (fun _ => 2 * (n : ℝ))
      (fun s ω a _ => 2 * D.lam s ω - a ^ 2 / (2 * D.η s ω)) An ZAn

/-- `‖U‖²_{n,l} = E sup_{t ≤ T} |U_t / (T − t + η_⋆/n)^l|²`, in `[0, ∞]` (p. 25). -/
noncomputable def hnNormSq (D : Data Ω k) (P : Measure Ω) (n : ℕ) (l : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (⨆ t ∈ Set.Iic D.T,
      ENNReal.ofReal ((D.T : ℝ) - t + D.etaLow P / n) ^ (-l) * ‖U t ω‖ₑ) ^ 2 ∂P

/-- `ℋⁿ_l` (p. 25). -/
def MemHn {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (n : ℕ) (l : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyProgressive (filtF hD) U ∧ hnNormSq D P n l U < ⊤

/-- `‖U‖_{ℳⁿ_l} = ess sup_{(t,ω)} |U_t| / (T − t + η_⋆/n)^l`, in `[0, ∞]` (p. 25). -/
noncomputable def mnNorm (D : Data Ω k) (P : Measure Ω) (n : ℕ) (l : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  essSup (fun p : ℝ × Ω =>
      ENNReal.ofReal ((D.T : ℝ) - p.1 + D.etaLow P / n) ^ (-l) * ‖U p.1.toNNReal p.2‖ₑ)
    (dtP D.T P)

/-- `ℳⁿ_l` (p. 25). -/
def MemMn {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (n : ℕ) (l : ℝ)
    (U : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyProgressive (filtF hD) U ∧ mnNorm D P n l U < ⊤

/-- The penalized FBSDE (4.4) with penalty `n`, parameter `p` (the paper's 𝔭) and data `f`,
for a given solution `Aⁿ` of (4.3):
`dXⁿ = −(AⁿXⁿ + Bⁿ)/(2η) dt`, `Xⁿ_0 = 𝒳`;
`−dBⁿ = (κ p E[(AⁿXⁿ + Bⁿ)/(2η) | 𝓕⁰] + f − AⁿBⁿ/(2η)) dt − Z^{Bⁿ} dW̃`, `Bⁿ_T = 0`;
`dYⁿ = (−2λXⁿ − κ p E[(AⁿXⁿ + Bⁿ)/(2η) | 𝓕⁰] − f) dt + Z^{Yⁿ} dW̃`, `Yⁿ_T = 2n Xⁿ_T`;
all on `[0, T]`. (4.2) is the case `p = 1`, `f = 0`. -/
def SolvesFBSDE44 {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (n : ℕ)
    (An : ℝ≥0 → Ω → ℝ) (p : ℝ) (f : ℝ≥0 → Ω → ℝ) (X B Y : ℝ≥0 → Ω → ℝ)
    (ZB ZY : Fin (k + 1) → ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ t ≤ D.T,
      IntegrableOn (fun s : ℝ => (An s.toNNReal ω * X s.toNNReal ω + B s.toNNReal ω)
        / (2 * D.η s.toNNReal ω)) (Set.Icc 0 (t : ℝ)) ∧
      X t ω = D.𝒳 ω - ∫ s in Set.Icc (0 : ℝ) t,
        (An s.toNNReal ω * X s.toNNReal ω + B s.toNNReal ω) / (2 * D.η s.toNNReal ω)) ∧
    IsStronglyProgressive (filtF hD) X ∧
    ∃ ν, IsCondExpVersion (filtF0 hD) P D.T
        (fun t ω => (An t ω * X t ω + B t ω) / (2 * D.η t ω)) ν ∧
      SolvesScalarBSDE (filtF hD) P D.T D.W (fun _ => 0)
        (fun s ω b _ => D.κ s ω * p * ν s ω + f s ω - An s ω * b / (2 * D.η s ω)) B ZB ∧
      SolvesScalarBSDE (filtF hD) P D.T D.W (fun ω => 2 * (n : ℝ) * X D.T ω)
        (fun s ω _ _ => 2 * D.lam s ω * X s ω + D.κ s ω * p * ν s ω + f s ω) Y ZY

/-- The solution class of Theorem 4.3:
`ℋⁿ_α × ℋⁿ_γ × S²([0, T]) × L²([0, T]; ℝ^m) × L²([0, T]; ℝ^m)`. -/
def ClassFBSDE44 {D : Data Ω k} {P : Measure Ω} (hD : D.Standing P) (n : ℕ) (γ : ℝ)
    (X B Y : ℝ≥0 → Ω → ℝ) (ZB ZY : Fin (k + 1) → ℝ≥0 → Ω → ℝ) : Prop :=
  MemHn hD n (D.alpha P) X ∧ MemHn hD n γ B ∧ IsS2 (filtF hD) P D.T Y ∧
    IsL2Vec (filtF hD) P D.T ZB ∧ IsL2Vec (filtF hD) P D.T ZY

/-- Assumption 4.1 (p. 24; a.s. form of p. 32) on the singular Riccati solution `A`:
there is `C` such that a.s., for all `0 ≤ r ≤ s < T`,
`exp(−∫_r^s A_u/(2η_u) du) ≤ C (T − s)/(T − r)`. -/
def Assumption41 {D : Data Ω k} {P : Measure Ω} (_hD : D.Standing P)
    (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ r s : ℝ, 0 ≤ r → r ≤ s → s < D.T →
    Real.exp (-∫ u in Set.Icc r s, A u.toNNReal ω / (2 * D.η u.toNNReal ω))
      ≤ C * (((D.T : ℝ) - s) / ((D.T : ℝ) - r))

end MFGLiquidation.Penalized
