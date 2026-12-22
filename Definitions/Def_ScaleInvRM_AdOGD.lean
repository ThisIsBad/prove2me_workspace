import Mathlib
import Definitions.Def_ScaleInvRM_Basic

namespace ScaleInvRM

/-!
# Optimistic gradient descent: unconstrained OGD (Proposition 4.1) and AdOGD (Appendix A)

Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Proposition 4.1 (p. 9, PDF 11) and
Appendix A (pp. 21–22, PDF 23–24), with the self-play setting of Corollary A.2 (p. 23, PDF 25).

**Formalization Note.**
* Vectors are `ι → ℝ` with the explicit Euclidean `dot` and `l2` of `Def_ScaleInvRM_Basic`.
* `IsUnconstrainedOGDRun η m u xt x`: `x̃(1) = 0`, `x(t) = x̃(t) + η m(t)`, `x̃(t+1) = x̃(t) + η u(t)`
  for `t ≥ 1`. The paper prints `x̃(0) = 0`; rounds run `t = 1, …, T` and eq. (6) is "initialized at
  `x(1) = 0`", so the initial value is read as `x̃(1) = 0` (index typo, declared in Proposition 4.1).
* `IsEuclidProj X y p`: `p ∈ X` is a nearest point of `X` to `y` in `‖·‖₂` (the projection `Π_X(y)`,
  unique for closed convex `X`).
* `IsAdOGDRun X η m u xt x`: `x̃(1) = x(1) ∈ argmax_{x ∈ X} ⟨x, m(1)⟩`, and for every `t ≥ 1`,
  `x̃(t+1) = Π_X(x̃(t) + η(t) u(t))`, `x(t+1) = Π_X(x̃(t+1) + η(t+1) m(t+1))` (AdOGD, p. 21). The
  learning rates are real numbers; the `η(t) = +∞` best-response convention of p. 21 is not part of
  this definition (Theorem A.1 is stated for positive finite rates).
* `diamConst X = max(diam₂ X, max_{x ∈ X} ‖x‖₂)` is the paper's `D_X` (p. 21). Real suprema: used
  only for nonempty compact `X`, where both sets are nonempty and bounded.
* `misprediction m u t = P(t) = ∑_{τ=1}^{t−1} ‖u(τ) − m(τ)‖₂²` and `IsAdaptiveRate η₀ m u η` is the
  schedule of Theorem A.1: `η(t) = η₀/√P(t)` for `t ≥ 2` and `η(1) = η(2)`.
* `lipConst X Y A` is the constant `L` of Corollary A.2 with both suprema taken over pairs of
  distinct points of `X ∪ {0}`, resp. `Y ∪ {0}`. The paper takes them over pairs in `X` and in `Y`
  (p. 22); the origin is added because the proof bounds `‖u − u'‖₂` on a utility set `U ∋ 0`
  (`B_X ≤ L D_X`, p. 23), and `D_X = max(diam X, max_{x∈X} ‖x‖₂)` is exactly the diameter of
  `X ∪ {0}`. See Corollary A.2's `Differences from the source:` and DISPROOF.md. The ratios are at
  most the operator norm, so both sets are bounded; a set with no distinct pair gives `sSup ∅ = 0`.
* `IsAdOGDSelfPlay X Y A ηX ηY xt x yt y`: the simultaneous setup of Corollary A.2: utilities
  `u_X(t) = A y(t)`, `u_Y(t) = −Aᵀ x(t)`, predictions `m(1) = 0`, `m(t) = u(t−1)` for `t ≥ 2`, and
  each player runs AdOGD with the adaptive schedule of Theorem A.1 (hyperparameters `ηX`, `ηY`).
-/

open Finset

/-- **Unconstrained optimistic gradient descent** (Proposition 4.1): `x̃(1) = 0`,
`x(t) = x̃(t) + η m(t)` and `x̃(t+1) = x̃(t) + η u(t)` for every round `t ≥ 1`. -/
def IsUnconstrainedOGDRun {ι : Type} [Fintype ι] (η : ℝ) (m u xt x : ℕ → ι → ℝ) : Prop :=
  xt 1 = 0 ∧ ∀ t : ℕ, 1 ≤ t → x t = xt t + η • m t ∧ xt (t + 1) = xt t + η • u t

/-- `p` is the Euclidean projection `Π_X(y)` of `y` onto `X`: `p ∈ X` and `‖y − p‖₂ ≤ ‖y − z‖₂` for
every `z ∈ X`. -/
def IsEuclidProj {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (y p : ι → ℝ) : Prop :=
  p ∈ X ∧ ∀ z ∈ X, l2 (y - p) ≤ l2 (y - z)

/-- **AdOGD** (Appendix A, p. 21) on `X` with learning rates `η(t)`, predictions `m(t)` and
utilities `u(t)`: `x̃(1) = x(1) ∈ argmax_{x ∈ X} ⟨x, m(1)⟩`, and for every `t ≥ 1`,
`x̃(t+1) = Π_X(x̃(t) + η(t) u(t))` and `x(t+1) = Π_X(x̃(t+1) + η(t+1) m(t+1))`. -/
def IsAdOGDRun {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (η : ℕ → ℝ) (m u xt x : ℕ → ι → ℝ) :
    Prop :=
  x 1 ∈ X ∧ (∀ z ∈ X, dot z (m 1) ≤ dot (x 1) (m 1)) ∧ xt 1 = x 1 ∧
  ∀ t : ℕ, 1 ≤ t →
    IsEuclidProj X (xt t + η t • u t) (xt (t + 1)) ∧
    IsEuclidProj X (xt (t + 1) + η (t + 1) • m (t + 1)) (x (t + 1))

/-- `D_X`: the maximum of the `ℓ₂`-diameter of `X` and `max_{x ∈ X} ‖x‖₂` (p. 21). -/
noncomputable def diamConst {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) : ℝ :=
  max (sSup {d : ℝ | ∃ x ∈ X, ∃ y ∈ X, d = l2 (x - y)}) (sSup (l2 '' X))

/-- `P(t) = ∑_{τ=1}^{t−1} ‖u(τ) − m(τ)‖₂²` (Theorem A.1). -/
noncomputable def misprediction {ι : Type} [Fintype ι] (m u : ℕ → ι → ℝ) (t : ℕ) : ℝ :=
  ∑ τ ∈ Ico 1 t, l2 (u τ - m τ) ^ 2

/-- The adaptive learning-rate schedule of Theorem A.1 with hyperparameter `η₀`:
`η(t) = η₀/√P(t)` for `t ≥ 2`, and `η(1) = η(2)`. -/
def IsAdaptiveRate {ι : Type} [Fintype ι] (η₀ : ℝ) (m u : ℕ → ι → ℝ) (η : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, 2 ≤ t → η t = η₀ / Real.sqrt (misprediction m u t)) ∧ η 1 = η 2

/-- The constant `L` of Corollary A.2, with the suprema over pairs of distinct points of `X ∪ {0}`
and `Y ∪ {0}`: `max(sup_{x ≠ x'} ‖Aᵀx − Aᵀx'‖₂/‖x − x'‖₂, sup_{y ≠ y'} ‖Ay − Ay'‖₂/‖y − y'‖₂)`. -/
noncomputable def lipConst {m n : Type} [Fintype m] [Fintype n] (X : Set (m → ℝ))
    (Y : Set (n → ℝ)) (A : Matrix m n ℝ) : ℝ :=
  max (sSup {r : ℝ | ∃ x ∈ insert 0 X, ∃ x' ∈ insert 0 X, x ≠ x' ∧
          r = l2 (A.transpose.mulVec x - A.transpose.mulVec x') / l2 (x - x')})
      (sSup {r : ℝ | ∃ y ∈ insert 0 Y, ∃ y' ∈ insert 0 Y, y ≠ y' ∧
          r = l2 (A.mulVec y - A.mulVec y') / l2 (y - y')})

/-- The prediction `m(1) = 0`, `m(t) = u(t−1)` for `t ≥ 2` (Corollary A.2). -/
def prevUtility {ι : Type} (u : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ := if t ≤ 1 then 0 else u (t - 1)

/-- **Self-play of AdOGD in the simultaneous setup** (Corollary A.2): Player X plays `x(t)` (AdOGD
state `x̃(t)`) on `X`, Player Y plays `y(t)` (state `ỹ(t)`) on `Y`; the utilities are
`u_X(t) = A y(t)` and `u_Y(t) = −Aᵀ x(t)`; the predictions are `m(1) = 0` and `m(t) = u(t−1)`;
each player runs AdOGD with the adaptive schedule of Theorem A.1 with hyperparameter `ηX`, `ηY`. -/
def IsAdOGDSelfPlay {m n : Type} [Fintype m] [Fintype n] (X : Set (m → ℝ)) (Y : Set (n → ℝ))
    (A : Matrix m n ℝ) (ηX ηY : ℝ) (xt x : ℕ → m → ℝ) (yt y : ℕ → n → ℝ) : Prop :=
  ∃ etaX : ℕ → ℝ, ∃ etaY : ℕ → ℝ,
    IsAdaptiveRate ηX (prevUtility fun t => A.mulVec (y t)) (fun t => A.mulVec (y t)) etaX ∧
    IsAdOGDRun X etaX (prevUtility fun t => A.mulVec (y t)) (fun t => A.mulVec (y t)) xt x ∧
    IsAdaptiveRate ηY (prevUtility fun t => -(A.transpose.mulVec (x t)))
      (fun t => -(A.transpose.mulVec (x t))) etaY ∧
    IsAdOGDRun Y etaY (prevUtility fun t => -(A.transpose.mulVec (x t)))
      (fun t => -(A.transpose.mulVec (x t))) yt y

end ScaleInvRM
