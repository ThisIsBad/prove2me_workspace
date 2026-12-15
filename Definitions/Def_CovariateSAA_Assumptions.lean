import Mathlib
import Definitions.Def_CovariateSAA_Setting

open MeasureTheory Filter Topology

namespace CovariateSAA

variable {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform convergence in probability on a set `Z` (arXiv:2207.13554v1, Assumption 2, p.11,
and Proposition 4, p.12): the random functions `h n ω` converge to `h₀` in probability
uniformly on `Z`, i.e. `sup_{z ∈ Z} |h_n(z) − h₀(z)| →p 0`. Written in event form: for every
`κ > 0`, `P{∃ z ∈ Z, |h_n(z) − h₀(z)| > κ} → 0`.

**Formalization Note** The event `{sup_{z∈Z} |h_n(z) − h₀(z)| > κ}` equals
`{∃ z ∈ Z, |h_n(z) − h₀(z)| > κ}`, so this is the paper's notion without the real `⨆` (which
Lean sets to `0` on unbounded sets). `P` is applied to arbitrary sets (outer measure); no
measurability of the event is required. -/
def UnifTendstoInProb {E : Type*} (P : Measure Ω) (h : ℕ → Ω → E → ℝ) (h₀ : E → ℝ)
    (Z : Set E) : Prop :=
  ∀ κ : ℝ, 0 < κ → Tendsto (fun n => P {ω | ∃ z ∈ Z, κ < |h n ω z - h₀ z|}) atTop (𝓝 0)

/-- Assumption 1 (arXiv:2207.13554v1, p.9): for each `z ∈ 𝒵`, `c(z, ·)` is Lipschitz on `𝒴`,
`|c(z, ȳ) − c(z, y)| ≤ L(z) ‖ȳ − y‖` for all `y, ȳ ∈ 𝒴`, with `sup_{z ∈ 𝒵} L(z) < +∞`.

**Formalization Note** `ȳ` is written `y'`. The Lipschitz constant `L` is an explicit argument;
`sup_{z∈𝒵} L(z) < +∞` is `BddAbove (L '' Z)`. A Lipschitz constant is nonnegative, which is stated
because a negative `L z` is otherwise allowed when `𝒴` has at most one point, and it makes
Lemma 1 false. -/
def Assumption1 (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz)) (𝒴 : Set (Vec dy))
    (L : Vec dz → ℝ) : Prop :=
  BddAbove (L '' Z) ∧ (∀ z ∈ Z, 0 ≤ L z) ∧
    ∀ z ∈ Z, ∀ y ∈ 𝒴, ∀ y' ∈ 𝒴, |c z y' - c z y| ≤ L z * ‖y' - y‖

/-- Assumption 2 (arXiv:2207.13554v1, p.11): for `P_X`-a.e. `x`, the FI-SAA objectives
`g*_n(·; x)` of (2) converge in probability to `g(·; x)` of (1) uniformly on `𝒵`. -/
def Assumption2 (P : Measure Ω) (PX : Measure (Vec dx)) (Pε : Measure (Vec dy))
    (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz)) : Prop :=
  ∀ᵐ x ∂PX, UnifTendstoInProb P (fun n ω z => gFI D c x n ω z) (gTrue D Pε c x) Z

/-- Assumption 3 (arXiv:2207.13554v1, p.11): the weak LLNs
`(1/n) Σ ‖Q*(xⁱ)‖⁴ →p E[‖Q*(X)‖⁴]` and `(1/n) Σ ‖[Q*(xⁱ)]⁻¹‖² →p E[‖[Q*(X)]⁻¹‖²]`.

**Formalization Note** The limits are finite real constants `m` that are not named: the paper's
expectations are such constants, and naming them by a Bochner integral would silently turn an
infinite moment into `0`. `[·]⁻¹` is `Ring.inverse`; norms are operator norms. -/
def Assumption3 (P : Measure Ω) (D : Data dx dy Ω) : Prop :=
  (∃ m : ℝ, TendstoInMeasure P
      (fun n ω => empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4)) atTop (fun _ => m)) ∧
  (∃ m : ℝ, TendstoInMeasure P
      (fun n ω => empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) atTop
      (fun _ => m))

/-- Assumption 4 (arXiv:2207.13554v1, p.11): the weak LLN `(1/n) Σ ‖εⁱ‖⁴ →p E[‖ε‖⁴]`, the limit
being a finite real constant (see `Assumption3`). -/
def Assumption4 (P : Measure Ω) (D : Data dx dy Ω) : Prop :=
  ∃ m : ℝ, TendstoInMeasure P
    (fun n ω => empMean n (fun i => ‖D.eps i ω‖ ^ 4)) atTop (fun _ => m)

/-- Assumption 5 (arXiv:2207.13554v1, p.11): consistency of the regression estimates,
(5a) `f̂_n(x) →p f*(x)` for a.e. `x`;
(5b) `(1/n) Σ ‖f*(xⁱ) − f̂_n(xⁱ)‖² →p 0`;
(5c) `Q̂_n(x) →p Q*(x)` for a.e. `x` (operator norm);
(5d) `(1/n) Σ ‖[Q̂_n(xⁱ)]⁻¹ − [Q*(xⁱ)]⁻¹‖² →p 0`. -/
def Assumption5 (P : Measure Ω) (PX : Measure (Vec dx)) (D : Data dx dy Ω) : Prop :=
  (∀ᵐ x ∂PX, TendstoInMeasure P (fun n ω => D.fhat n ω x) atTop (fun _ => D.fstar x)) ∧
  TendstoInMeasure P
    (fun n ω => empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) atTop
    (fun _ => 0) ∧
  (∀ᵐ x ∂PX, TendstoInMeasure P (fun n ω => D.Qhat n ω x) atTop (fun _ => D.Qstar x)) ∧
  TendstoInMeasure P
    (fun n ω => empMean n (fun i =>
      ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) atTop
    (fun _ => 0)

end CovariateSAA
