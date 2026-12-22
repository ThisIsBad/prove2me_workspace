import Mathlib
import Definitions.Def_ScaleInvRM_Basic

namespace ScaleInvRM

/-!
# Regret matching: RM and RM+ (Algorithm 1) and IR-PRM, IR-PRM+ (Algorithm 2)

Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Algorithm 1 (p. 5, PDF 7) and
Algorithm 2 (p. 5, PDF 7), with the description on p. 6 (PDF 8).

**Formalization Note.**
* Actions are a finite type `ι` (the paper's `n = |ι|` actions); strategies lie in the probability
  simplex `Δ(ι) = stdSimplex ℝ ι`. `[r]₊` is the entrywise positive part `posPart r`,
  `‖v‖₁ = ∑ᵢ |vᵢ|` is `l1 v`, and `normalize v = v / ‖v‖₁`.
* `instRegret w x = w − ⟨w, x⟩·1` is the vector `g(t)` of both algorithms (with `w = u(t)` in
  Algorithm 1 and `w = u(t) − m(t)` in Algorithm 2).
* Both algorithms leave some choices "arbitrary" (a strategy when `[r]₊ = 0`). They are therefore
  formalized as **relations on whole runs** (`IsRMRun`, `IsIRPRMRun`): a run is any family of
  sequences that satisfies every line of the pseudocode for every round `t ≥ 1`, whatever the
  arbitrary choices are. The flag `plus` selects RM+ / IR-PRM+ (`true`) or RM / IR-PRM (`false`).
* `IsIRPRMRun plus m u rt xt mm r x`: `m(t)` is the prediction passed to `NextStrategy`, `u(t)` the
  utility passed to `ObserveUtility`; `rt = r̃`, `xt = x̃` (state), `mm` the prediction after line 6
  (overwritten by `0` when `[r̃(t)]₊ = 0`), `r(t)` the regret vector of line 9 and `x(t)` the played
  strategy. Repairs of the printed pseudocode, each documented in the items using them:
  - line 8 targets `‖[r̃(t)]₊‖₂` (printed `‖r̃(t)‖₂`; identical for IR-PRM+, where `r̃ ≥ 0`);
  - line 14 normalizes `[r̃(t+1)]₊` (printed `r̃(t)/‖r̃(t)‖₁`, an index typo; line 3 sets
    `x̃(1) = r̃(1)/‖r̃(1)‖₁`), and its fallback fires when `[r̃(t+1)]₊ = 0`;
  - in the branch `[r̃(t)]₊ = 0` (lines 5–7) the pseudocode returns before line 9 defines `r(t)`,
    which line 13 then reads; the run takes `r(t) = r̃(t)` (the value of line 9 with `m(t) = 0`,
    `γ = 0`).
* `γ` in line 8 exists and is unique when `[r̃(t)]₊ ≠ 0` (Appendix B, p. 24, PDF 26); the relation
  asks for some `γ` with the stated property.
-/

open Finset

/-- The entrywise positive part `[r]₊`. -/
def posPart {ι : Type} (r : ι → ℝ) : ι → ℝ := fun i => max (r i) 0

/-- The `ℓ₁` norm `‖v‖₁ = ∑ᵢ |vᵢ|`. -/
def l1 {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, |v i|

/-- `v / ‖v‖₁`. -/
noncomputable def normalize {ι : Type} [Fintype ι] (v : ι → ℝ) : ι → ℝ := (l1 v)⁻¹ • v

/-- The instantaneous regret vector `w − ⟨w, x⟩·1` (line 7 of Algorithm 1, line 12 of
Algorithm 2). -/
def instRegret {ι : Type} [Fintype ι] (w x : ι → ℝ) : ι → ℝ := fun i => w i - dot w x

/-- **RM and RM+ (Algorithm 1)** as a relation on runs: `r(1) = 0`; at every round `t ≥ 1` the
strategy is `x(t) = [r(t)]₊/‖[r(t)]₊‖₁`, or an arbitrary point of the simplex if `[r(t)]₊ = 0`; and
`r(t+1) = [r(t) + g(t)]₊` (RM+, `plus = true`) or `r(t) + g(t)` (RM), `g(t) = u(t) − ⟨u(t), x(t)⟩1`. -/
def IsRMRun {ι : Type} [Fintype ι] (plus : Bool) (u r x : ℕ → ι → ℝ) : Prop :=
  r 1 = 0 ∧
  ∀ t : ℕ, 1 ≤ t →
    (posPart (r t) = 0 → x t ∈ stdSimplex ℝ ι) ∧
    (posPart (r t) ≠ 0 → x t = normalize (posPart (r t))) ∧
    r (t + 1) = (if plus then posPart (r t + instRegret (u t) (x t))
                  else r t + instRegret (u t) (x t))

/-- **IR-PRM and IR-PRM+ (Algorithm 2)** as a relation on runs, with predictions `m(t)` and
utilities `u(t)`. Initialization: `r̃(1) ≥ 0` arbitrary, `x̃(1) = r̃(1)/‖r̃(1)‖₁` (an arbitrary
strategy if `r̃(1) = 0`). At every round `t ≥ 1`:
* if `[r̃(t)]₊ = 0`: the prediction is overwritten, `m̂(t) = 0`, and `x(t) = x̃(t)`, `r(t) = r̃(t)`;
* otherwise `m̂(t) = m(t)`, `r(t) = r̃(t) + m(t) − γ1` for a `γ` with
  `‖[r̃(t) + m(t) − γ1]₊‖₂ = ‖[r̃(t)]₊‖₂`, and `x(t) = [r(t)]₊/‖[r(t)]₊‖₁`;
* `g(t) = u(t) − m̂(t) − ⟨u(t) − m̂(t), x(t)⟩1`, `r̃(t+1) = [r(t) + g(t)]₊` (IR-PRM+) or
  `r(t) + g(t)` (IR-PRM);
* `x̃(t+1) = [r̃(t+1)]₊/‖[r̃(t+1)]₊‖₁`, or `x̃(t+1) = x(t)` if `[r̃(t+1)]₊ = 0`.

Arguments: `rt = r̃`, `xt = x̃`, `mm = m̂` (the prediction after line 6). -/
def IsIRPRMRun {ι : Type} [Fintype ι] (plus : Bool) (m u : ℕ → ι → ℝ)
    (rt xt mm r x : ℕ → ι → ℝ) : Prop :=
  (∀ i, 0 ≤ rt 1 i) ∧
  (rt 1 ≠ 0 → xt 1 = normalize (rt 1)) ∧
  (rt 1 = 0 → xt 1 ∈ stdSimplex ℝ ι) ∧
  ∀ t : ℕ, 1 ≤ t →
    (posPart (rt t) = 0 → mm t = 0 ∧ r t = rt t ∧ x t = xt t) ∧
    (posPart (rt t) ≠ 0 →
      mm t = m t ∧
      (∃ γ : ℝ, l2 (posPart (rt t + m t - fun _ => γ)) = l2 (posPart (rt t)) ∧
        r t = rt t + m t - fun _ => γ) ∧
      x t = normalize (posPart (r t))) ∧
    rt (t + 1) = (if plus then posPart (r t + instRegret (u t - mm t) (x t))
                   else r t + instRegret (u t - mm t) (x t)) ∧
    (posPart (rt (t + 1)) ≠ 0 → xt (t + 1) = normalize (posPart (rt (t + 1)))) ∧
    (posPart (rt (t + 1)) = 0 → xt (t + 1) = x t)

end ScaleInvRM
