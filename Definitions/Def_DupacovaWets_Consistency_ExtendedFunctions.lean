import Mathlib
open Filter Topology

namespace DupacovaWets.Consistency

/-- Dupačová–Wets (WP-86-41), p. 10: the effective domain `dom h = {x | h(x) < ∞}`. -/
def effDom {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | h x < ⊤}

/-- Pp. 10–11: `h : ℝⁿ → [-∞, ∞]` is *proper* if `h > -∞` and `h` is not identically `+∞`. -/
def IsProperFn {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  (∀ x, ⊥ < h x) ∧ ∃ x, h x ≠ ⊤

/-- P. 11: the epigraph `epi h = {(x, α) ∈ ℝⁿ × ℝ | h(x) ≤ α}`. -/
def epigraph {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | h p.1 ≤ (p.2 : EReal)}

/-- P. 12: `argmin h = {x | h(x) = inf h}`, the infimum taken over all of `ℝⁿ` in `[-∞, ∞]`. -/
noncomputable def argminSet {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | h x = ⨅ y, h y}

/-- P. 13, (3.7)–(3.8): the sequence `g^ν` (Lean index `k` = paper's `ν = k + 1`)
*epi-converges* to `g₀`: for every `x`, `liminf g^ν(x^ν) ≥ g₀(x)` along every sequence
`x^ν → x`, and `limsup g^ν(x^ν) ≤ g₀(x)` along some sequence `x^ν → x`. -/
def EpiConverges {n : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin n) → EReal)
    (g₀ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  ∀ x, (∀ u : ℕ → EuclideanSpace ℝ (Fin n), Tendsto u atTop (𝓝 x) →
      g₀ x ≤ liminf (fun k => g k (u k)) atTop) ∧
    ∃ u : ℕ → EuclideanSpace ℝ (Fin n), Tendsto u atTop (𝓝 x) ∧
      limsup (fun k => g k (u k)) atTop ≤ g₀ x

end DupacovaWets.Consistency
