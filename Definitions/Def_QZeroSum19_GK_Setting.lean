import Mathlib

/-!
# Quantum algorithms for zero-sum games, §1–2: the game and Algorithm 1

J. van Apeldoorn and A. Gilyén, *Quantum algorithms for zero-sum games*, arXiv:1904.03180v1,
pp. 1–3 (the matrix game, LP (1), ε-optimality, Algorithm 1) and p. 7 (Definition 5).

A matrix game is `A : Matrix (Fin n) (Fin m) ℝ`. Alice plays rows `i ∈ [n]` and maximizes `xᵀAy`;
Bob plays columns `j ∈ [m]` and minimizes it. Algorithm 1 is encoded through the law of its
sample path: after `t` iterations the draws are `ω : Fin t → Fin m × Fin n`, where `(ω τ).1` is
Bob's sampled move `a` and `(ω τ).2` is Alice's sampled move `b` of the `(τ+1)`-th iteration.
-/

namespace QZeroSum19.GK

open Matrix

/-- **Definition 5** (p. 7), classical Gibbs distribution: `G(v) = e^v / ‖e^v‖₁`, i.e.
`G(v)_k = e^{v_k} / Σ_l e^{v_l}`. -/
noncomputable def gibbs {ι : Type*} [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  fun k => Real.exp (v k) / ∑ l, Real.exp (v l)

/-- The **value** of the matrix game `M` (LP (1), p. 2): `min_{y ∈ Δ} max_i (M y)_i`, the
infimum over Bob's mixed strategies `y` of Alice's best pure-response payoff.

The infimum is taken over the image of the simplex, never as `⨅ y ∈ stdSimplex …` (which would
be `min(0, ·)` over `ℝ`). For a nonempty column type the image is nonempty and bounded below. -/
noncomputable def gameValue {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : ℝ :=
  sInf ((fun y => ⨆ i, (M *ᵥ y) i) '' stdSimplex ℝ κ)

/-- Bob's strategy `y` is **ε-optimal** (p. 2): `y ∈ Δm` and `Ay ≤ (v* + ε) e`. -/
def IsEpsOptimalBob {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) (y : Fin m → ℝ) : Prop :=
  y ∈ stdSimplex ℝ (Fin m) ∧ ∀ i, (A *ᵥ y) i ≤ gameValue A + ε

/-- Alice's strategy `x` is **ε-optimal** ("similar for Alice", p. 2, with Alice's LP (2)):
`x ∈ Δn` and `Aᵀx ≥ (v* − ε) e`. -/
def IsEpsOptimalAlice {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (ε : ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ stdSimplex ℝ (Fin n) ∧ ∀ j, gameValue A - ε ≤ (Aᵀ *ᵥ x) j

/-- ℓ₁-normalization `v / ‖v‖₁`, written `(Σ_k v_k)⁻¹ • v`; it agrees with `v / ‖v‖₁` for the
nonnegative iterates of Algorithm 1. -/
noncomputable def normalize {ι : Type*} [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  (∑ k, v k)⁻¹ • v

/-- The potential `Φ = (Σ_j P_j)(Σ_i Q_i)` of the proof of Lemma 1 (p. 4), with
`P = e^{−Aᵀx}` and `Q = e^{Ay}`. -/
noncomputable def potential {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : ℝ :=
  (∑ j, Real.exp (-(Aᵀ *ᵥ x) j)) * (∑ i, Real.exp ((A *ᵥ y) i))

/-- A sample path of `t` iterations of Algorithm 1: `(ω τ).1 = a ∈ [m]` (sampled from `p`, added
to `y`) and `(ω τ).2 = b ∈ [n]` (sampled from `q`, added to `x`) of iteration `τ + 1`. -/
abbrev SamplePath (n m t : ℕ) : Type := Fin t → Fin m × Fin n

/-- Alice's iterate after `s` updates: `x = Σ_{τ=1}^{s} η(τ) e_{b_τ}` (starting from `x = 0`). -/
noncomputable def xAfter {n m t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (s : ℕ) : Fin n → ℝ :=
  ∑ τ : Fin t, if (τ : ℕ) < s then η ((τ : ℕ) + 1) • Pi.single (ω τ).2 (1 : ℝ) else 0

/-- Bob's iterate after `s` updates: `y = Σ_{τ=1}^{s} η(τ) e_{a_τ}` (starting from `y = 0`). -/
noncomputable def yAfter {n m t : ℕ} (η : ℕ → ℝ) (ω : SamplePath n m t) (s : ℕ) : Fin m → ℝ :=
  ∑ τ : Fin t, if (τ : ℕ) < s then η ((τ : ℕ) + 1) • Pi.single (ω τ).1 (1 : ℝ) else 0

/-- The probability of a sample path under Algorithm 1 with step schedule `η`: the draws of
iteration `τ + 1` are independent, `a ∼ p = G(−Aᵀx)` and `b ∼ q = G(Ay)`, both computed from the
iterates `x, y` after `τ` updates. -/
noncomputable def pathProb {n m t : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ)
    (ω : SamplePath n m t) : ℝ :=
  ∏ τ : Fin t, gibbs (-(Aᵀ *ᵥ xAfter η ω τ)) (ω τ).1 * gibbs (A *ᵥ yAfter η ω τ) (ω τ).2

open Classical in
/-- The probability, under the law of the first `t` iterations of Algorithm 1, of an event `E`. -/
noncomputable def prob {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (t : ℕ)
    (E : SamplePath n m t → Prop) : ℝ :=
  ∑ ω, if E ω then pathProb A η ω else 0

/-- The expectation, under the law of the first `t` iterations of Algorithm 1, of `f`. -/
noncomputable def expect {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (η : ℕ → ℝ) (t : ℕ)
    (f : SamplePath n m t → ℝ) : ℝ :=
  ∑ ω, pathProb A η ω * f ω

/-- The fixed accuracy-goal step `η(τ) = ε/4` (Algorithm 1, p. 3). -/
noncomputable def etaFixed (ε : ℝ) : ℕ → ℝ := fun _ => ε / 4

/-- The anytime step `η(τ) = 1/(2√τ)` (Algorithm 1, p. 3); only read at `τ ≥ 1`. -/
noncomputable def etaAnytime : ℕ → ℝ := fun τ => 1 / (2 * Real.sqrt τ)

/-- The anytime accuracy of Lemma 1 (p. 3): `ε′(t) = (2/√t)(3 ln t + ln(nm) + ln(1/δ) + 2)`. -/
noncomputable def epsAnytime (n m : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  2 / Real.sqrt t * (3 * Real.log t + Real.log ((n : ℝ) * m) + Real.log (1 / δ) + 2)

end QZeroSum19.GK
