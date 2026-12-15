import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator

/-!
Flammia and Liu, *Direct fidelity estimation from few Pauli measurements*, arXiv:1104.4695v3,
§Fidelity Estimation, pp. 1–2, (2)–(7), and appendix *Bounding the Failure Probabilities*, p. 6, (17).

The setting of direct fidelity estimation for an `n`-qubit pure state `ρ` and an arbitrary state `σ`:
the `d² = 4ⁿ` Pauli operators `W_k`, the characteristic function `χ_ρ(k) = tr(ρ W_k / √d)`, the
importance-sampling law `Pr(k) = χ_ρ(k)²`, the ideal estimators `X`, `Y`, the copy numbers `m_i`,
the Born-rule law of one `±1` Pauli measurement, and the finite-precision estimators `X̃_i`, `Ỹ`.
-/

namespace DirectFidelity.State

open MeasureTheory

/-- Computational-basis labels of `n` qubits: `d = 2ⁿ` of them. -/
abbrev Q (n : ℕ) : Type := Fin n → Fin 2

/-- Pauli labels of `n` qubits: one of `I, σ_x, σ_y, σ_z` (`0, 1, 2, 3`) per qubit, `d² = 4ⁿ` of them. -/
abbrev P (n : ℕ) : Type := Fin n → Fin 4

/-- The single-qubit Pauli matrices `I, σ_x, σ_y, σ_z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- The `n`-qubit Pauli operator `W_k = P_{k_1} ⊗ ⋯ ⊗ P_{k_n}`, written entrywise. -/
def W {n : ℕ} (k : P n) : Matrix (Q n) (Q n) ℂ :=
  fun x y => ∏ i, pauli1 (k i) (x i) (y i)

/-- The Hilbert-space dimension `d = 2ⁿ`. -/
noncomputable def dim (n : ℕ) : ℝ := 2 ^ n

/-- The characteristic function `χ_ρ(k) = tr(ρ W_k / √d)` (real part; it is real for Hermitian `ρ`). -/
noncomputable def chi {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (k : P n) : ℝ :=
  ((ρ * W k).trace).re / Real.sqrt (dim n)

/-- `ρ` is a pure state: `ρ = |ψ⟩⟨ψ|` for a unit vector `ψ`. -/
def IsPure {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) : Prop :=
  ∃ ψ : Q n → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ρ = Matrix.vecMulVec ψ (star ψ)

/-- The importance-sampling law (3): `Pr(k) = χ_ρ(k)²`. -/
noncomputable def prob {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (k : P n) : ℝ := chi ρ k ^ 2

/-- The ideal estimator (4): `X = χ_σ(k) / χ_ρ(k)`. -/
noncomputable def X {n : ℕ} (ρ σ : Matrix (Q n) (Q n) ℂ) (k : P n) : ℝ := chi σ k / chi ρ k

/-- The averaged ideal estimator `Y = (1/ℓ) Σ_i X_i` for the labels `k_1, …, k_ℓ`. -/
noncomputable def Y {n ℓ : ℕ} (ρ σ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n) : ℝ :=
  (1 / (ℓ : ℝ)) * ∑ i, X ρ σ (ks i)

/-- The number of Pauli observables `ℓ = ⌈1/(ε²δ)⌉`. -/
noncomputable def ell (ε δ : ℝ) : ℕ := ⌈1 / (ε ^ 2 * δ)⌉₊

/-- The number of copies (6) used for a label `k`: `⌈2/(d χ_ρ(k)² ℓ ε²) · log(2/δ)⌉`. -/
noncomputable def mDFE {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ε δ : ℝ) (ℓ : ℕ) (k : P n) : ℕ :=
  ⌈2 / (dim n * chi ρ k ^ 2 * (ℓ : ℝ) * ε ^ 2) * Real.log (2 / δ)⌉₊

/-- The copy numbers `m_i = mDFE(k_i)` of (6) along the labels `k_1, …, k_ℓ`. -/
noncomputable def mVec {n ℓ : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ε δ : ℝ) (ks : Fin ℓ → P n) :
    Fin ℓ → ℕ :=
  fun i => mDFE ρ ε δ ℓ (ks i)

/-- The law of one measurement of the Pauli observable `W_k` on `σ` (Born rule): the outcome is
`+1` with probability `(1 + tr(σ W_k))/2` and `-1` with probability `(1 - tr(σ W_k))/2`. -/
noncomputable def outcomeLaw {n : ℕ} (σ : Matrix (Q n) (Q n) ℂ) (k : P n) : Measure ℝ :=
  Real.toNNReal ((1 + ((σ * W k).trace).re) / 2) • Measure.dirac (1 : ℝ) +
    Real.toNNReal ((1 - ((σ * W k).trace).re) / 2) • Measure.dirac (-1 : ℝ)

/-- The measurement slots `(i, j)`, `i = 1, …, ℓ`, `j = 1, …, m_i`. -/
abbrev Slot {ℓ : ℕ} (m : Fin ℓ → ℕ) : Type := Σ i : Fin ℓ, Fin (m i)

/-- The law of all outcomes `A_ij` given the labels `k_1, …, k_ℓ` and the copy numbers `m`:
independent, with `A_ij` distributed as one measurement of `W_{k_i}` on `σ`. -/
noncomputable def outcomes {n ℓ : ℕ} (σ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n)
    (m : Fin ℓ → ℕ) : Measure (Slot m → ℝ) :=
  Measure.pi (fun s : Slot m => outcomeLaw σ (ks s.1))

/-- The finite-precision estimator (7): `X̃_i = (1/(m_i √d χ_ρ(k_i))) Σ_j A_ij`. -/
noncomputable def Xt {n ℓ : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n) (m : Fin ℓ → ℕ)
    (A : Slot m → ℝ) (i : Fin ℓ) : ℝ :=
  (1 / ((m i : ℝ) * Real.sqrt (dim n) * chi ρ (ks i))) * ∑ j : Fin (m i), A ⟨i, j⟩

/-- The estimate `Ỹ = (1/ℓ) Σ_i X̃_i`. -/
noncomputable def Yt {n ℓ : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n) (m : Fin ℓ → ℕ)
    (A : Slot m → ℝ) : ℝ :=
  (1 / (ℓ : ℝ)) * ∑ i, Xt ρ ks m A i

/-- Hoeffding's coefficient (17): `c_i = 1/(ℓ m_i √d χ_ρ(k_i))`. -/
noncomputable def cHoef {n ℓ : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n) (m : Fin ℓ → ℕ)
    (i : Fin ℓ) : ℝ :=
  1 / ((ℓ : ℝ) * (m i : ℝ) * Real.sqrt (dim n) * chi ρ (ks i))

/-- Hoeffding's constant (17): `C = Σ_i Σ_{j ≤ m_i} (2 c_i)²`. -/
noncomputable def Chof {n ℓ : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (ks : Fin ℓ → P n) (m : Fin ℓ → ℕ) :
    ℝ :=
  ∑ i, ∑ _j : Fin (m i), (2 * cHoef ρ ks m i) ^ 2

/-- `ρ` is well-conditioned with parameter `α` (p. 2): for every Pauli label `k`, either
`tr(ρ W_k) = 0` or `|tr(ρ W_k)| ≥ α`. -/
def IsWellConditioned {n : ℕ} (ρ : Matrix (Q n) (Q n) ℂ) (α : ℝ) : Prop :=
  ∀ k : P n, ((ρ * W k).trace).re = 0 ∨ α ≤ |((ρ * W k).trace).re|

end DirectFidelity.State
