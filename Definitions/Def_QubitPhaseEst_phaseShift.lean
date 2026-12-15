import Mathlib
import Definitions.Def_QubitPhaseEst_Qb

open scoped Matrix

namespace QubitPhaseEst

/-- The eigenvalue of `J_z = ½ Σ_k σ_z^{(k)}` on the computational basis vector `|x⟩`: each bit
`0` contributes `+½`, each bit `1` contributes `−½`. arXiv:quant-ph/0411133v3, Sec. II, p. 1. -/
noncomputable def mz {N : ℕ} (x : Qb N) : ℝ :=
  ∑ k, if x k = 0 then (1 / 2 : ℝ) else -1 / 2

/-- **The phase shift `U_φ = e^{−iφJ_z}`** on `N` qubits, arXiv:quant-ph/0411133v3, Sec. II, Eq. (1),
p. 1. `J_z` is diagonal in the computational basis, so this is the diagonal matrix with entries
`e^{−iφ m(x)}`; it equals `(e^{−iφσ_z/2})^{⊗N}`. -/
noncomputable def phaseShift (N : ℕ) (φ : ℝ) : Matrix (Qb N) (Qb N) ℂ :=
  Matrix.diagonal fun x => Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I)

/-- The one-qubit phase shift `u_φ = e^{−iφσ_z/2} = diag(e^{−iφ/2}, e^{iφ/2})` of
arXiv:quant-ph/0411133v3, Sec. II, Eqs. (1), (7), pp. 1–2.

**Formalization Note.** Written directly on `Fin 2`, not transported from `phaseShift 1 φ`; both
have the same entries under `Qb 1 ≃ Fin 2`. -/
noncomputable def oneQubitShift (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-((φ : ℂ) / 2) * Complex.I), Complex.exp (((φ : ℂ) / 2) * Complex.I)]

end QubitPhaseEst
