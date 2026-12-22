import Mathlib
import Definitions.Def_DelegatedContracting_Model
import Definitions.Def_DelegatedContracting_Distributions

namespace DelegatedContracting

/-!
# Delegated contracts for resale (Section 3.3)

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Section 3.3 (pp. 22–25,
PDF 23–26) and the proof of Proposition 6 (pp. 39–41, PDF 40–42).

A seller (principal) sells through an intermediary (delegate, value `θ₁ ∼ G`) who resells to a
consumer (agent, value `θ₂ ∼ F`), independent, on `[0,1]`. Outcomes `(q₁, q₂, t₁, t₂)` with
`qᵢ ∈ {0,1}`, `q₁ + q₂ ≤ 1`, `tᵢ` the net transfer paid by `i`; `q₁ = q₂ = 0` means the seller keeps
the good. The seller's revenue is `t₁ + t₂`.

**Formalization Note.**
* The outcome space is `ℝ × ℝ × ℝ × ℝ = (q₁, q₂, t₁, t₂)`; feasibility is imposed on menus
  (`feasibleResale`). The default outcome is `(0,0,0,0)` (no trade, no transfers).
* Payoffs `θᵢ qᵢ − tᵢ` (unit demand, quasilinear); the conditional law of the consumer's type given
  the intermediary's is `νF` (independence). The menu σ-algebra is discrete (`⊤`).
* `virtualValue F f x = x − (1 − F(x))/f(x)` (p. 23).
* The price agreement with resale price `p`, discount `d` and buyback refund `r` (p. 25):
  `{(1, 0, p − d, 0), (0, 1, −d, p), (0, 0, p − d − r, 0)}` (intermediary keeps / consumer buys /
  seller buys back).
* `discount F f pLow r φ p = p F(p) − r F(pLow) − ∫_{pLow}^{p} φ(x) f(x) dx` is the formula of
  Proposition 6 with `φ = ψ_G⁻¹ ∘ ψ_F` and `pLow = p̲ = ψ_F⁻¹(0)` (rendered page PDF 26; the text
  layer drops the underline of `p̲`).
-/

open MeasureTheory ProbabilityTheory

/-- Feasible resale outcomes (p. 23): `q₁, q₂ ∈ {0,1}`, `q₁ + q₂ ≤ 1`, transfers unrestricted. -/
def feasibleResale : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧ x.1 + x.2.1 ≤ 1}

/-- The resale game (p. 23): intermediary payoff `θ₁ q₁ − t₁`, consumer payoff `θ₂ q₂ − t₂`,
consumer type law `νF` (independent of the intermediary's), default `(0,0,0,0)`. -/
noncomputable def resaleEnv (νF : Measure unitInterval) :
    Environment unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) :=
  Environment.privateValues (Kernel.const unitInterval νF)
    (fun x θ => (θ : ℝ) * x.1 - x.2.2.1) (fun x θ => (θ : ℝ) * x.2.1 - x.2.2.2) (0, 0, 0, 0)

/-- The seller's revenue at an outcome: `t₁ + t₂`. -/
def sellerRevenue (x : ℝ × ℝ × ℝ × ℝ) (_θ : unitInterval × unitInterval) : ℝ :=
  x.2.2.1 + x.2.2.2

/-- The virtual valuation `ψ_H(x) = x − (1 − H(x))/h(x)` (p. 23). -/
noncomputable def virtualValue (H h : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - (1 - H x) / h x

/-- The price agreement with buyback policy (p. 25): resale price `p`, discount `d`, refund `r`. -/
def priceAgreementMenu (p d r : ℝ) : Menu (ℝ × ℝ × ℝ × ℝ) :=
  Menu.ofSet {(1, 0, p - d, 0), (0, 1, -d, p), (0, 0, p - d - r, 0)}

/-- The discount of Proposition 6 (p. 25):
`d(p) = p F(p) − r F(p̲) − ∫_{p̲}^{p} (ψ_G⁻¹ ∘ ψ_F)(x) f(x) dx`, with `φ = ψ_G⁻¹ ∘ ψ_F`, `pLow = p̲`. -/
noncomputable def discount (F f : ℝ → ℝ) (pLow r : ℝ) (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * F p - r * F pLow - ∫ x in pLow..p, φ x * f x

/-- The contracting space of Proposition 6: `{C^p : p ∈ [p̲, 1]}`. -/
def resaleContractSpace (F f : ℝ → ℝ) (pLow r : ℝ) (φ : ℝ → ℝ) :
    Set (Menu (ℝ × ℝ × ℝ × ℝ)) :=
  {C | ∃ p ∈ Set.Icc pLow 1, C = priceAgreementMenu p (discount F f pLow r φ p) r}

end DelegatedContracting
