import Mathlib
import Definitions.Def_WildeQIT_fidelity
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_QAlgorithms_Defs_Ensemble

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §§2.3-2.4,
pp. 12-20 (PDF 24-32).

* Definition 2.1 (Fidelity, p. 12): `F(ρ, σ) := ‖√ρ √σ‖₁` — the published
  `WildeQIT.rootFidelity`.
* Definition 2.2 (Fidelity distance, p. 12): `d_F(ρ, σ) := √(1 − F(ρ, σ)²)`.
* Definitions 2.4-2.8 (pp. 13-15): `H(A)_ρ = −Tr[ρ log ρ]` (log base 2, the published
  `QAlgorithms.vnEntropy`), `H(A|B) = H(AB) − H(B)`, `I(A;B) = H(A) + H(B) − H(AB)`,
  `I(A⟩B) = −H(A|B)`.
* Definition 2.10 (p. 17): for `ρ^{AB} ∈ Pos(A⊗B)`,
  `H_min(A|B)_ρ := −log min{Tr[σ^B] : σ^B ∈ Pos(B), ρ^{AB} ⩽ 𝕀^A ⊗ σ^B}`.
* Definition 2.11 (p. 17): for `ρ^{AB} ∈ Pos(A⊗B)`,
  `H_2(A|B)_ρ := −log inf_{σ^B ∈ D(B), σ^B > 0} Tr[((σ^B ⊗ 𝕀^A)^{−1/2} ρ^{AB})²]`.
* Definition 2.12 (p. 18): for a pure `ψ^{ABC}`, `H_max(A|B)_ψ := −H_min(A|C)_ψ`, independent of
  the purification.
* p. 19: `𝔅(ρ, ε) := {ρ̃^{AB} : Tr[ρ̃] ⩽ 1, d_F(ρ, ρ̃) ⩽ ε}`, and Definitions 2.13-2.15:
  `H^ε_min := max_{𝔅(ρ,ε)} H_min`, `H^ε_2 := max_{𝔅(ρ,ε)} H_2`, `H^ε_max := min_{𝔅(ρ,ε)} H_max`.

**Formalization Note.** All logarithms are base 2 (Notation, p. ix).
* `H_min`, `H_2`, `H_max` and their smooth versions take values in `EReal`: `H_min(A|B)_0 = +∞`
  (the minimum is `0`), `H_2(A|B)_0 = +∞`, `H_max(A|B)_0 = −∞`; on nonzero positive operators the
  values are finite. An `EReal` supremum (infimum) of an empty set is `⊥` (`⊤`); the ball is
  nonempty whenever `ε ⩾ 0` and `Tr ρ = 1` (it contains `ρ`, as `F(ρ, ρ) = Tr ρ = 1`). The thesis
  defines the ball for `ρ ∈ D(A⊗B)` only; for a subnormalized `ρ` the plain-fidelity formula gives
  `d_F(ρ, ρ̃) ⩾ √(1 − Tr ρ) > 0`, so the ball is empty for small `ε`.
* The minimum of Definition 2.10 is a real `sInf` of a nonempty set bounded below by `0` (it is
  attained); the infimum of Definition 2.11 is a real `sInf` of a set bounded below by `0`,
  nonempty whenever `B` is (the theorems only condition on nonempty systems).
* `(σ^B)^{−1/2}` for `σ^B > 0` is the continuous functional calculus of `x ↦ x^{−1/2}`;
  `𝕀^A ⊗ σ^{−1/2}` is `(σ^B ⊗ 𝕀^A)^{−1/2}` written in the order `A ⊗ B` of `ρ^{AB}`.
* `H_max(A|B)_ρ` of a (possibly mixed, subnormalized) `ρ^{AB}` is computed on the canonical
  purification `|Ψ⟩ = Σ_q (√ρ |q⟩) ⊗ |q⟩_C` (`C ≅ AB`), which Definition 2.12 allows since the value
  does not depend on the purification.
* The elements `ρ̃` of the ball are positive semidefinite (they are the subnormalized states on
  which `H_min`, `H_2`, `H_max` are evaluated). The `max`/`min` of Definitions 2.13-2.15 are the
  `EReal` `sSup`/`sInf`; they coincide whenever the extremum is attained.
* `twoPow x = 2^x` from `EReal` to `[0, ∞]` (`2^{−∞} = 0`, `2^{+∞} = ∞`).
-/

open Matrix
open scoped Kronecker ComplexOrder ENNReal MatrixOrder

namespace DupuisDecoupling.Coding

/-- `2^x` for an extended real `x`, in `[0, ∞]`: `2^{−∞} = 0`, `2^{+∞} = ∞`. -/
noncomputable def twoPow (x : EReal) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else if x = ⊥ then 0 else ENNReal.ofReal (Real.rpow 2 x.toReal)

/-- Definition 2.2: the fidelity distance `d_F(ρ, σ) = √(1 − F(ρ, σ)²)`, with
`F(ρ, σ) = ‖√ρ √σ‖₁` (Definition 2.1, the published `WildeQIT.rootFidelity`). -/
noncomputable def fidDist {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  Real.sqrt (1 - WildeQIT.rootFidelity ρ σ ^ 2)

/-- Definition 2.10: `H_min(A|B)_ρ = −log min{Tr σ^B : σ^B ⩾ 0, ρ^{AB} ⩽ 𝕀^A ⊗ σ^B}`, in `EReal`
(`+∞` when the minimum is `0`, i.e. `ρ = 0`). -/
noncomputable def hMin {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  let m : ℝ := sInf {t : ℝ | ∃ σ : Matrix b b ℂ, σ.PosSemidef ∧
    ((1 : Matrix a a ℂ) ⊗ₖ σ - ρ).PosSemidef ∧ t = σ.trace.re}
  if m = 0 then ⊤ else ((-Real.logb 2 m : ℝ) : EReal)

/-- Definition 2.11: `H_2(A|B)_ρ = −log inf_{σ^B ∈ D(B), σ^B > 0} Tr[((σ^B ⊗ 𝕀^A)^{−1/2} ρ^{AB})²]`,
in `EReal` (`+∞` when the infimum is `0`, i.e. `ρ = 0`). -/
noncomputable def hTwo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  let m : ℝ := sInf {t : ℝ | ∃ σ : Matrix b b ℂ, WildeQIT.IsDensityOperator σ ∧ σ.PosDef ∧
    t = ((((1 : Matrix a a ℂ) ⊗ₖ cfc (fun x : ℝ => (Real.sqrt x)⁻¹) σ) * ρ) ^ 2).trace.re}
  if m = 0 then ⊤ else ((-Real.logb 2 m : ℝ) : EReal)

/-- The canonical purification `|Ψ⟩ = Σ_q (√ρ |q⟩) ⊗ |q⟩_C` of a positive operator `ρ` on `n`,
with purifying system `C` indexed by `n`: `Ψ(p, q) = (√ρ)_{p q}`, so that `Tr_C |Ψ⟩⟨Ψ| = ρ`. -/
noncomputable def canonPurif {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    n × n → ℂ :=
  fun p => CFC.sqrt ρ p.1 p.2

/-- Definition 2.12: `H_max(A|B)_ρ := −H_min(A|C)_ψ` for a purification `ψ^{ABC}` of `ρ^{AB}`,
computed on the canonical purification (purifying system `C ≅ AB`): the operator on `A ⊗ C` is
`Tr_B |Ψ⟩⟨Ψ|`. -/
noncomputable def hMax {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  - hMin (Matrix.of fun (p q : a × (a × b)) =>
      ∑ y : b, canonPurif ρ ((p.1, y), p.2) * star (canonPurif ρ ((q.1, y), q.2)))

/-- The smoothing ball `𝔅(ρ, ε) = {ρ̃ : ρ̃ ⩾ 0, Tr ρ̃ ⩽ 1, d_F(ρ, ρ̃) ⩽ ε}` (p. 19). -/
def smoothBall {n : Type} [Fintype n] [DecidableEq n] (ε : ℝ) (ρ : Matrix n n ℂ) :
    Set (Matrix n n ℂ) :=
  {ρ' | ρ'.PosSemidef ∧ ρ'.trace.re ≤ 1 ∧ fidDist ρ ρ' ≤ ε}

/-- Definition 2.13: `H^ε_min(A|B)_ρ := max_{σ ∈ 𝔅(ρ, ε)} H_min(A|B)_σ` (`EReal` supremum). -/
noncomputable def smoothHMin {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup (hMin '' smoothBall ε ρ)

/-- Definition 2.14: `H^ε_2(A|B)_ρ := max_{σ ∈ 𝔅(ρ, ε)} H_2(A|B)_σ` (`EReal` supremum). -/
noncomputable def smoothHTwo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sSup (hTwo '' smoothBall ε ρ)

/-- Definition 2.15: `H^ε_max(A|B)_ρ := min_{σ ∈ 𝔅(ρ, ε)} H_max(A|B)_σ` (`EReal` infimum). -/
noncomputable def smoothHMax {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  sInf (hMax '' smoothBall ε ρ)

/-- Definition 2.5: `H(A|B)_ρ := H(AB)_ρ − H(B)_ρ` (bits). -/
noncomputable def condEntropy {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  QAlgorithms.vnEntropy ρ - QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ρ)

/-- Definition 2.6: `I(A;B)_ρ := H(A)_ρ + H(B)_ρ − H(AB)_ρ` (bits). -/
noncomputable def mutualInfo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (WildeQIT.partialTraceRight ρ) +
    QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft ρ) - QAlgorithms.vnEntropy ρ

/-- Definition 2.8: `I(A⟩B)_ρ := −H(A|B)_ρ` (bits). -/
noncomputable def coherentInfo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  - condEntropy ρ

/-- The i.i.d. state `ρ^{AB ⊗ n}`, regrouped as an operator on `Aⁿ ⊗ Bⁿ` (indexed by
`(Fin n → a) × (Fin n → b)`): entries `∏_k ρ_{(x_k, y_k), (x'_k, y'_k)}`. -/
def tensorPowState {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun p q => ∏ k, ρ (p.1 k, p.2 k) (q.1 k, q.2 k)

end DupuisDecoupling.Coding
