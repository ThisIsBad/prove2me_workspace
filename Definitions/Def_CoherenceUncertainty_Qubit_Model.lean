import Mathlib
import Definitions.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.Def_WildeQIT_binaryEntropy

namespace CoherenceUncertainty.Qubit

open scoped ComplexOrder

/-- A 2 × 2 complex matrix: an operator on the qubit space `ℂ²`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- `ρ` is a qubit state (density matrix): positive semidefinite with unit trace. -/
def IsDensity (ρ : Mat2) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A measurement basis `{|x₀⟩, |x₁⟩}` of `ℂ²`, represented by the unitary matrix whose
column `i` is the basis vector `|xᵢ⟩`. Every orthonormal basis of `ℂ²` arises this way. -/
abbrev MBasis := Matrix.unitaryGroup (Fin 2) ℂ

/-- Outcome probability `⟨xᵢ|ρ|xᵢ⟩` of measuring `ρ` in the basis `U`. -/
noncomputable def prob (U : MBasis) (ρ : Mat2) (i : Fin 2) : ℝ :=
  ((star (U : Mat2) * ρ * (U : Mat2)) i i).re

/-- `ρ_diag = Σᵢ ⟨xᵢ|ρ|xᵢ⟩ |xᵢ⟩⟨xᵢ|`: the state `ρ` after dephasing in the basis `U`
(Eq. (6)). -/
noncomputable def dephase (U : MBasis) (ρ : Mat2) : Mat2 :=
  (U : Mat2) * Matrix.diagonal (fun i => ((prob U ρ i : ℝ) : ℂ)) * star (U : Mat2)

/-- Relative entropy of coherence in the basis `U`, `C^U_RE(ρ) = H(ρ_diag) − H(ρ)`
(Eq. (6)), with `H` the von Neumann entropy in bits. -/
noncomputable def relEntCoh (U : MBasis) (ρ : Mat2) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy (dephase U ρ) - ShadowTomography.QuantumLB.vnEntropy ρ

/-- Shannon entropy in bits of a distribution `p` on two outcomes, `−Σᵢ pᵢ log₂ pᵢ`
(with `0 log 0 = 0`); `shannon (prob U ρ)` is the outcome entropy `H(X)`. -/
noncomputable def shannon (p : Fin 2 → ℝ) : ℝ := -∑ i, p i * Real.logb 2 (p i)

/-- Purity `P(ρ) = Tr[ρ²]`. -/
noncomputable def purity (ρ : Mat2) : ℝ := (ρ * ρ).trace.re

/-- Squared overlap `|⟨xᵢ|z_j⟩|²` between basis vector `i` of `U` and basis vector `j` of `V`. -/
noncomputable def overlap (U V : MBasis) (i j : Fin 2) : ℝ :=
  ‖(star (U : Mat2) * (V : Mat2)) i j‖ ^ 2

/-- `c_max(X, Z) = max_{|x⟩ ∈ X, |z⟩ ∈ Z} |⟨x|z⟩|²`, the maximum over all four pairs. -/
noncomputable def cmax (U V : MBasis) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 => overlap U V ij.1 ij.2)

/-- `c_min(X, Z) = min_{|x⟩ ∈ X, |z⟩ ∈ Z} |⟨x|z⟩|²`, the minimum over all four pairs. -/
noncomputable def cmin (U V : MBasis) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun ij : Fin 2 × Fin 2 => overlap U V ij.1 ij.2)

/-- `f(x) = H(xp + (1 − x)(1 − p))` of the proof of Theorem 2 (p. 10), with `H` the binary
entropy in bits. -/
noncomputable def fp (p x : ℝ) : ℝ := WildeQIT.binaryEntropy (x * p + (1 - x) * (1 - p))

end CoherenceUncertainty.Qubit
