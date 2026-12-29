import Mathlib

namespace KallMayerSLP.GenConcave

/-- The **generalized mean** `M_γ^λ(a, b)` of two nonnegative numbers
(Kall & Mayer, *Stochastic Linear Programming* (2005), Chapter 2, §2.5.1, eq. (2.63),
pp. 122–123, PDF pp. 132–133; after Hardy, Littlewood and Pólya).

For `a, b ≥ 0`, `λ ∈ [0, 1]` and `γ ∈ ℝ ∪ {−∞} ∪ {∞}`:
`M_γ^λ(a, b) = 0` if `ab = 0`; otherwise
* `[λ a^γ + (1 − λ) b^γ]^{1/γ}` if `−∞ < γ < ∞`, `γ ≠ 0`;
* `a^λ b^{1−λ}` if `γ = 0`;
* `min {a, b}` if `γ = −∞`;
* `max {a, b}` if `γ = ∞`.

**Formalization Note.** The exponent `γ` ranges over the extended reals `EReal`
(`⊥ = −∞`, `⊤ = +∞`); the weight `λ` is the argument `lam`. The convention
`M_γ^λ(a, b) = 0` whenever `ab = 0` is the book's, for every `γ` including `+∞`; this is
not Mathlib's weighted power mean. The book defines the mean only for `a, b ≥ 0` and
`λ ∈ [0, 1]`; every statement of the mission supplies these, and the value outside that
domain is never used. -/
noncomputable def genMean (γ : EReal) (lam a b : ℝ) : ℝ :=
  if a * b = 0 then 0
  else if γ = ⊥ then min a b
  else if γ = ⊤ then max a b
  else if γ.toReal = 0 then a ^ lam * b ^ (1 - lam)
  else (lam * a ^ γ.toReal + (1 - lam) * b ^ γ.toReal) ^ (1 / γ.toReal)

end KallMayerSLP.GenConcave
