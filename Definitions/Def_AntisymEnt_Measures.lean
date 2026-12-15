import Mathlib
import Definitions.Def_AntisymEnt_Basic

open Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

namespace AntisymEnt

/-!
# Squashed entanglement, entanglement of formation, relative entropy of entanglement, and the
# maximal purity `P_n(d)`

Christandl, Schuch, Winter, arXiv:0910.4151v5, p. 3 (Eqs. (4), (7)), p. 4 (Eq. (9)), p. 7
(PPT states), p. 8 (Lemma 7, the purity of `ψ_{A^n}`).

All entropies are in bits (`vnEntropy`).

* `condMutualInfo ω = H(AE) + H(BE) − H(ABE) − H(E)` for an operator `ω` on `(A × B) × E`.
* `squashedEnt ρ = inf { ½ I(A;B|E)_ω : E finite, ω a state on ABE, Tr_E ω = ρ }` (Eq. (4)), in
  `[0, ∞]`. `I(A;B|E) ≥ 0` on states (strong subadditivity), so `ENNReal.ofReal` loses nothing.
* `entFormation ρ = inf { Σᵢ pᵢ H(Tr_B |φᵢ⟩⟨φᵢ|) : ρ = Σᵢ pᵢ |φᵢ⟩⟨φᵢ| }` over finite ensembles
  (probabilities `pᵢ`, unit vectors `φᵢ`) (Eq. (7)), in `[0, ∞]`. The paper's minimum is
  attained; the infimum is the same number. The set is nonempty for every state (spectral
  decomposition).
* `relEnt ρ σ = D(ρ‖σ) = Tr ρ (log₂ ρ − log₂ σ)` when `supp ρ ⊆ supp σ`, and `+∞` otherwise
  (p. 4). It is computed from the spectral decompositions `ρ = Σ λᵢ |uᵢ⟩⟨uᵢ|`,
  `σ = Σ μⱼ |vⱼ⟩⟨vⱼ|`: `D = Σᵢ λᵢ log₂ λᵢ − Σᵢⱼ λᵢ |⟨uᵢ|vⱼ⟩|² log₂ μⱼ`, and
  `supp ρ ⊆ supp σ` iff `⟨uᵢ|vⱼ⟩ = 0` whenever `λᵢ > 0` and `μⱼ = 0`. On states `D ≥ 0` (Klein).
* `sepStates`: finite convex combinations of product states `ρ_A ⊗ ρ_B` (p. 2);
  `pptStates`: states whose partial transpose is positive semidefinite (p. 7).
* `relEntEnt X ρ = inf_{σ ∈ X} D(ρ‖σ)` (`E_{R,sep}` for `X = sepStates`, p. 4;
  `E_{R,PPT}` for `X = pptStates`).
* `regRelEntSep ρ = inf_{n ≥ 1} E_{R,sep}(ρ^{⊗n}) / n` (Eq. (9), `ρ^{⊗n}` across `A^n : B^n`).
  The paper's `lim_{n→∞}` exists and equals this infimum (subadditivity, since tensor products
  of separable states are separable, and Fekete's lemma). Likewise `regRelEntPPT`.
* `InAntisymPow ψ`: the vector `ψ` on `A^n B^n` lies in `(∧²ℂ^d)^{⊗n}`, i.e. changes sign under
  each local swap `a_i ↔ b_i`. `maxPurity n d = P_n(d) = sup { Tr ψ_{A^n}² : ψ ∈ (∧²ℂ^d)^{⊗n},
  ‖ψ‖ = 1 }` with `ψ_{A^n} = Tr_{B^n} |ψ⟩⟨ψ|` (p. 8). The set is bounded by `1` and, for `d ≥ 2`,
  nonempty; the supremum is attained (compact unit sphere), so it is the paper's maximum.
-/

section CMI

variable {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε] [DecidableEq α] [DecidableEq β]
  [DecidableEq ε]

/-- The marginal `ω_{AE}` of an operator on `(A × B) × E`. -/
def margAE (ω : Matrix ((α × β) × ε) ((α × β) × ε) ℂ) : Matrix (α × ε) (α × ε) ℂ :=
  fun x y => ∑ b, ω ((x.1, b), x.2) ((y.1, b), y.2)

/-- The marginal `ω_{BE}` of an operator on `(A × B) × E`. -/
def margBE (ω : Matrix ((α × β) × ε) ((α × β) × ε) ℂ) : Matrix (β × ε) (β × ε) ℂ :=
  fun x y => ∑ a, ω ((a, x.1), x.2) ((a, y.1), y.2)

/-- The marginal `ω_E` of an operator on `(A × B) × E`. -/
def margE (ω : Matrix ((α × β) × ε) ((α × β) × ε) ℂ) : Matrix ε ε ℂ :=
  fun e e' => ∑ a, ∑ b, ω ((a, b), e) ((a, b), e')

/-- The conditional mutual information `I(A;B|E) = H(AE) + H(BE) − H(ABE) − H(E)` in bits. -/
noncomputable def condMutualInfo (ω : Matrix ((α × β) × ε) ((α × β) × ε) ℂ) : ℝ :=
  vnEntropy (margAE ω) + vnEntropy (margBE ω) - vnEntropy ω - vnEntropy (margE ω)

end CMI

/-- Squashed entanglement, Eq. (4): the infimum of `½ I(A;B|E)_ω` over all finite-dimensional
extensions `ω` (states on `ABE` with `Tr_E ω = ρ`), in `[0, ∞]`. -/
noncomputable def squashedEnt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (e : ℕ) (ω : Matrix ((α × β) × Fin e) ((α × β) × Fin e) ℂ)
    (_ : IsState ω ∧ traceB ω = ρ), ENNReal.ofReal (condMutualInfo ω / 2)

/-- `(p, φ)` is a finite pure-state ensemble of `ρ`: probabilities `pᵢ`, unit vectors `φᵢ`, and
`ρ = Σᵢ pᵢ |φᵢ⟩⟨φᵢ|`. -/
def IsEnsembleOf {ι : Type*} [Fintype ι] {k : ℕ} (ρ : Matrix ι ι ℂ) (p : Fin k → ℝ)
    (φ : Fin k → ι → ℂ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsUnit' (φ i)) ∧ ρ = ∑ i, (p i : ℂ) • pureOp (φ i)

/-- Entanglement of formation, Eq. (7), across the cut `α | β`, in `[0, ∞]`. -/
noncomputable def entFormation {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (p : Fin k → ℝ) (φ : Fin k → α × β → ℂ) (_ : IsEnsembleOf ρ p φ),
    ENNReal.ofReal (∑ i, p i * vnEntropy (traceB (pureOp (φ i))))

open Classical in
/-- The relative entropy `D(ρ‖σ) = Tr ρ (log₂ ρ − log₂ σ)` if `supp ρ ⊆ supp σ`, else `+∞` (p. 4),
from the spectral decompositions; `+∞` also on non-Hermitian input (never used). -/
noncomputable def relEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  if h : ρ.IsHermitian ∧ σ.IsHermitian then
    if (∀ i j, 0 < h.1.eigenvalues i → h.2.eigenvalues j = 0 →
        ⟪h.1.eigenvectorBasis i, h.2.eigenvectorBasis j⟫_ℂ = 0) then
      ENNReal.ofReal (∑ i, h.1.eigenvalues i * Real.logb 2 (h.1.eigenvalues i) -
        ∑ i, ∑ j, h.1.eigenvalues i * ‖⟪h.1.eigenvectorBasis i, h.2.eigenvectorBasis j⟫_ℂ‖ ^ 2 *
          Real.logb 2 (h.2.eigenvalues j))
    else ⊤
  else ⊤

/-- Separable states on `α × β`: finite convex combinations of product states (p. 2). -/
def sepStates (α β : Type*) [Fintype α] [Fintype β] : Set (Matrix (α × β) (α × β) ℂ) :=
  convexHull ℝ {σ | ∃ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ), IsState ρA ∧ IsState ρB ∧
    σ = Matrix.kroneckerMap (· * ·) ρA ρB}

/-- PPT states on `α × β`: states whose partial transpose is positive semidefinite (p. 7). -/
def pptStates (α β : Type*) [Fintype α] [Fintype β] : Set (Matrix (α × β) (α × β) ℂ) :=
  {σ | IsState σ ∧ (ptransposeB σ).PosSemidef}

/-- The relative entropy of entanglement with respect to a set `X` of states,
`E_{R,X}(ρ) = inf_{σ ∈ X} D(ρ‖σ)` (p. 4). -/
noncomputable def relEntEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Set (Matrix ι ι ℂ))
    (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨅ σ ∈ X, relEnt ρ σ

/-- The regularised relative entropy of entanglement with respect to separable states, Eq. (9):
`inf_{n ≥ 1} E_{R,sep}(ρ^{⊗n}) / n`, `ρ^{⊗n}` across `A^n : B^n`. -/
noncomputable def regRelEntSep {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n), relEntEnt (sepStates (Fin n → α) (Fin n → β)) (bipPow ρ n) / (n : ℝ≥0∞)

/-- The regularised relative entropy of entanglement with respect to PPT states (p. 7, p. 15):
`inf_{n ≥ 1} E_{R,PPT}(ρ^{⊗n}) / n`. -/
noncomputable def regRelEntPPT {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n), relEntEnt (pptStates (Fin n → α) (Fin n → β)) (bipPow ρ n) / (n : ℝ≥0∞)

/-- `ψ` on `A^n B^n` lies in `(∧²ℂ^d)^{⊗n}`: it changes sign under each local swap `aᵢ ↔ bᵢ`. -/
def InAntisymPow {n d : ℕ} (ψ : (Fin n → Fin d) × (Fin n → Fin d) → ℂ) : Prop :=
  ∀ (i : Fin n) (x : (Fin n → Fin d) × (Fin n → Fin d)),
    ψ (Function.update x.1 i (x.2 i), Function.update x.2 i (x.1 i)) = -ψ x

/-- The maximal purity `P_n(d) = max { Tr ψ_{A^n}² : ψ ∈ (∧²ℂ^d)^{⊗n}, ‖ψ‖ = 1 }`,
`ψ_{A^n} = Tr_{B^n} |ψ⟩⟨ψ|` (Lemma 7, p. 8). -/
noncomputable def maxPurity (n d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ψ : (Fin n → Fin d) × (Fin n → Fin d) → ℂ,
    InAntisymPow ψ ∧ IsUnit' ψ ∧ r = purity (traceB (pureOp ψ))}

end AntisymEnt
