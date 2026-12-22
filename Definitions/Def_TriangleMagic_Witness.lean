import Mathlib
import Definitions.Def_TriangleMagic_Basic

set_option autoImplicit false

/-!
# Magic witnesses, linear detection, the minimal magic purity `r_n` and Conjecture 1

arXiv:2512.16777v2, Section V, p. 5; Appendix E, Eq. (E1), p. 14, and p. 15; Theorem 9, p. 13;
Conjecture 1, p. 4.
-/

namespace TriangleMagic

open QThermalClassical QThermalClassical.Supplement

/-- A magic witness (Eq. (E1)): a Hermitian `W` with `Tr(Wσ) ≥ 0` for every stabilizer state
`σ ∈ STAB_n`. It detects `ρ` when `Tr(Wρ) < 0`. -/
def IsMagicWitness {n : ℕ} (W : Mat n) : Prop :=
  W.IsHermitian ∧ ∀ σ ∈ (STAB : Set (Mat n)), 0 ≤ ovl W σ

/-- A linear detection method with observables `O₁, …, O_M` detects the magic of `ρ` (p. 5,
p. 15) when no stabilizer state has the same expectation values: for every `σ ∈ STAB_n` some
`Tr(Oᵢσ) ≠ Tr(Oᵢρ)`. -/
def LinearDetects {n M : ℕ} (O : Fin M → Mat n) (ρ : Mat n) : Prop :=
  ∀ σ ∈ (STAB : Set (Mat n)), ∃ i, ovl (O i) σ ≠ ovl (O i) ρ

/-- The infimum `r_n` of the purities `Tr ρ²` of `n`-qubit magic states (density matrices
outside `STAB_n`) (Theorem 9, p. 13). For `n ≥ 1` the set is nonempty (pure magic states
exist) and bounded below by `0`. -/
noncomputable def minMagicPurity (n : ℕ) : ℝ :=
  sInf {p : ℝ | ∃ ρ : Mat n, IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat n)) ∧ p = purity ρ}

/-- Conjecture 1 (p. 4) at `n` qubits (`d = 2ⁿ`): every `n`-qubit state with purity at most
`1/(d − 1/2)` is a mixture of stabilizer pure states. -/
def Conjecture1 (n : ℕ) : Prop :=
  ∀ ρ : Mat n, IsDensity ρ → purity ρ ≤ 1 / ((2 : ℝ) ^ n - 1 / 2) → ρ ∈ (STAB : Set (Mat n))

end TriangleMagic
