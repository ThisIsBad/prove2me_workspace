import Mathlib

namespace ShendeQSD.Synthesis

/-- **The y-axis rotation `R_y(θ)`.**
Shende, Bullock, Markov, *Synthesis of Quantum Logic Circuits*, arXiv:quant-ph/0406176v5,
§2.2, p. 5: "The y-axis rotation R_y(θ) = ( cos θ/2 sin θ/2 ; −sin θ/2 cos θ/2 )".

`ry θ = [[cos(θ/2), sin(θ/2)], [−sin(θ/2), cos(θ/2)]]`.

**Formalization Note.** A one-qubit matrix is indexed by `Bool`, `false` = `|0⟩` (first row and
column), `true` = `|1⟩`. This is the paper's sign convention (p. 5), which is the transpose of the
more common `exp(−iθY/2) = [[cos(θ/2), −sin(θ/2)], [sin(θ/2), cos(θ/2)]]`; equivalently
`ry θ` is the common rotation by `−θ`. -/
noncomputable def ry (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => ((Real.cos (θ / 2) : ℝ) : ℂ)
    | false, true => ((Real.sin (θ / 2) : ℝ) : ℂ)
    | true, false => ((-Real.sin (θ / 2) : ℝ) : ℂ)
    | true, true => ((Real.cos (θ / 2) : ℝ) : ℂ)

end ShendeQSD.Synthesis
