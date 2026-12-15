import Mathlib
import Definitions.Def_SLQSolv_OpenNotClosed_Riccati

open MeasureTheory Set
open scoped NNReal Matrix

namespace SLQSolv.OpenNotClosed

variable {Ω : Type*} {n m : ℕ}

/-- The feedback gain `Θ = −(R + DᵀPD)⁻¹(BᵀP + DᵀPC + S)` built from a solution `P` of the Riccati
equation (Lean's matrix inverse; on a strongly regular solution `R + DᵀPD` is invertible). Θ_ε of
§7, p. 2306, is `thetaOf (ex71.addR ε) P_ε`. -/
noncomputable def thetaOf (d : Data Ω n m) (P : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ) (s : ℝ≥0) :
    Matrix (Fin m) (Fin n) ℝ :=
  -((sigmaR d P s)⁻¹ * gainK d P s)

/-- Example 7.1 (p. 2305), (7.1)–(7.2): `n = 1`, `m = 2`, `T = 1`, `A = 0`, `B = (1, 1)`, `C = 0`,
`D = (1, −1)`, `G = 1`, `Q = 0`, `S = (0, 0)ᵀ`, `R = 0`; no inhomogeneous terms (Problem (SLQ)⁰).
The state equation is `dX = [u₁ + u₂] ds + [u₁ − u₂] dW` and the cost is `J⁰ = E X(1)²`. -/
def ex71 : Data Ω 1 2 where
  T := 1
  A := 0
  B := fun _ => !![1, 1]
  C := 0
  D := fun _ => !![1, -1]
  b := 0
  σ := 0
  Q := 0
  S := 0
  R := 0
  q := 0
  ρ := 0
  G := 1
  g := 0

/-- Example 7.2 (p. 2306): `n = m = 1`, `T = 1`, the deterministic state equation `dX = u ds`
(`A = 0`, `B = 1`, `C = 0`, `D = 0`) and the cost `J = X(1)² + ∫ₜ¹ s² u(s)² ds`
(`G = 1`, `Q = 0`, `S = 0`, `R(s) = s²`); no inhomogeneous terms. -/
def ex72 : Data Ω 1 1 where
  T := 1
  A := 0
  B := fun _ => 1
  C := 0
  D := 0
  b := 0
  σ := 0
  Q := 0
  S := 0
  R := fun s => !![(s : ℝ) ^ 2]
  q := 0
  ρ := 0
  G := 1
  g := 0

end SLQSolv.OpenNotClosed
