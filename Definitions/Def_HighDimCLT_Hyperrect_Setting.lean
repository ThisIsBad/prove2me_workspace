import Mathlib

open MeasureTheory ProbabilityTheory

namespace HighDimCLT.Hyperrect

/-- The ambient space `ℝ^p`, as Euclidean space indexed by `Fin p`. -/
abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- The matrix `E[Z Z']` of second moments of a random vector `Z` in `ℝ^p`
(its covariance matrix when `Z` is centred). -/
noncomputable def covMat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (Z : Ω → E p) : Matrix (Fin p) (Fin p) ℝ :=
  fun j k => ∫ ω, Z ω j * Z ω k ∂P

/-- The normalized sum `S_n = n^{-1/2} ∑_{i=1}^n X_i`. -/
noncomputable def normSum {Ω : Type*} {n p : ℕ} (X : Fin n → Ω → E p) (ω : Ω) : E p :=
  (Real.sqrt n)⁻¹ • ∑ i, X i ω

/-- The hyperrectangle `{w ∈ ℝ^p : lo_j ≤ w_j ≤ hi_j for all j}` with extended-real endpoints,
display (4). -/
def hyperrect {p : ℕ} (lo hi : Fin p → EReal) : Set (E p) :=
  {w | ∀ j, lo j ≤ ((w j : ℝ) : EReal) ∧ ((w j : ℝ) : EReal) ≤ hi j}

/-- `L_n = max_{1 ≤ j ≤ p} ∑_i E|X_ij|³ / n`. -/
noncomputable def Ln {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X : Fin n → Ω → E p) : ℝ :=
  ⨆ j : Fin p, (∑ i, ∫ ω, |X i ω j| ^ 3 ∂P) / n

/-- `max_{1 ≤ j ≤ p} |x_j|` (a finite supremum, hence a maximum for `p ≥ 1`). -/
noncomputable def maxAbs {p : ℕ} (x : E p) : ℝ :=
  ⨆ j : Fin p, |x j|

/-- `M_{n,X}(φ) = n^{-1} ∑_i E[ max_j |X_ij|³ 1{max_j |X_ij| > √n / (4 φ log p)} ]`, display (5),
written for every real `φ`. -/
noncomputable def MnX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X : Fin n → Ω → E p) (φ : ℝ) : ℝ :=
  (∑ i, ∫ ω, (if Real.sqrt n / (4 * φ * Real.log p) < maxAbs (X i ω)
      then maxAbs (X i ω) ^ 3 else 0) ∂P) / n

/-- `M_n(φ) = M_{n,X}(φ) + M_{n,Y}(φ)`. -/
noncomputable def Mn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X Y : Fin n → Ω → E p) (φ : ℝ) : ℝ :=
  MnX P X φ + MnX P Y φ

/-- The smooth max `F_β(w) = β^{-1} log ∑_j exp(β (w_j - y_j))` (App. B). -/
noncomputable def Fβ {p : ℕ} (β : ℝ) (y w : E p) : ℝ :=
  β⁻¹ * Real.log (∑ j, Real.exp (β * (w j - y j)))

/-- The interpolant `√v S^X_n + √(1 - v) S^Y_n`. -/
noncomputable def interp {Ω : Type*} {n p : ℕ} (X Y : Fin n → Ω → E p) (v : ℝ) (ω : Ω) : E p :=
  Real.sqrt v • normSum X ω + Real.sqrt (1 - v) • normSum Y ω

/-- `ϱ_n = sup_{y ∈ ℝ^p, v ∈ [0,1]} |P(√v S^X_n + √(1-v) S^Y_n ≤ y) − P(S^Y_n ≤ y)|` (§5).
Every term lies in `[0, 1]`, so the real supremum is the true supremum. -/
noncomputable def varrho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X Y : Fin n → Ω → E p) : ℝ :=
  ⨆ (y : E p) (v : Set.Icc (0 : ℝ) 1),
    |P.real {ω | ∀ j, interp X Y v ω j ≤ y j} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}|

/-- `ϱ'_n = sup_{A ∈ 𝒜^re, v ∈ [0,1]} |P(√v S^X_n + √(1-v) S^Y_n ∈ A) − P(S^Y_n ∈ A)|` (§5).
The supremum runs over all endpoint vectors; those with some `lo_j > hi_j` give the empty set,
whose term is `0`, so they do not change the supremum. -/
noncomputable def varrho' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (X Y : Fin n → Ω → E p) : ℝ :=
  ⨆ (lo : Fin p → EReal) (hi : Fin p → EReal) (v : Set.Icc (0 : ℝ) 1),
    |P.real {ω | interp X Y v ω ∈ hyperrect lo hi} - P.real {ω | normSum Y ω ∈ hyperrect lo hi}|

end HighDimCLT.Hyperrect
