import Mathlib

namespace ShendeQSD.Synthesis

/-- **The z-axis rotation `R_z(θ)`.**
Shende, Bullock, Markov, *Synthesis of Quantum Logic Circuits*, arXiv:quant-ph/0406176v5,
§2.2, p. 5: "The z-axis rotation R_z(θ) = ( e^{−iθ/2} 0 ; 0 e^{iθ/2} )".

`rz θ = diag(e^{−iθ/2}, e^{iθ/2})`.

**Formalization Note.** A one-qubit matrix is indexed by `Bool`, `false` = `|0⟩` (first row and
column), `true` = `|1⟩`. -/
noncomputable def rz (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b =>
    if b then Complex.exp ((θ : ℂ) / 2 * Complex.I) else Complex.exp (-((θ : ℂ) / 2) * Complex.I)

end ShendeQSD.Synthesis
