import Mathlib

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (4.7), p.8 (PDF p.8).

The classical joint distribution `P(x, y) = |ψ(x, y)|²` of the amplitude `ψ`. It is a
probability distribution on `S_x × S_y` exactly when `Σ_{x,y} |ψ(x,y)|² = 1`. -/
noncomputable def jointProb {X Y : Type*} (ψ : Matrix X Y ℂ) (x : X) (y : Y) : ℝ :=
  ‖ψ x y‖ ^ 2

end TucciCIT
