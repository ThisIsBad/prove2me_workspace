import Mathlib
import Definitions.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

noncomputable section

/-!
The bound-information source of Table I and its auxiliary objects (Pauwels, Gisin, Renner,
arXiv:2607.25838v2, Table I and Eqs. (5)-(6), p. 3; Eqs. (D.1)-(D.7), pp. 10-11), and the
two-parameter family of Appendix G (Eqs. (G.1)-(G.3), p. 13).

`X, Y ∈ {0,1}` are `Fin 2`; Eve's `Z ∈ {0, 1, ⊥}` is `Option (Fin 2)`, with `none = ⊥` and
`some l = l`. A slice `M_z` is the matrix `M_z(x, y) = P(X = x, Y = y, Z = z)` with row `x` and
column `y` (all slices here are symmetric). Table I prints rows `y` and columns `x`; its entries
are those of (D.1).
-/

namespace BoundInfo

/-- The slices (D.1) of the Table I source:
`M₀ = (1/36)[[5,2],[2,0]]`, `M₁ = (1/36)[[0,2],[2,5]]`, `M_⊥ = (1/36)[[5,4],[4,5]]`. -/
def tableISlice : Option (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ
  | none => (1 / 36 : ℝ) • !![5, 4; 4, 5]
  | some l => if l = 0 then (1 / 36 : ℝ) • !![5, 2; 2, 0] else (1 / 36 : ℝ) • !![0, 2; 2, 5]

/-- The Table I source `P(x, y, z) = M_z(x, y)`. -/
def tableI : Fin 2 × Fin 2 × Option (Fin 2) → ℝ :=
  fun p => tableISlice p.2.2 p.1 p.2.1

/-- The honest marginal (D.3), `P_{XY} = (1/18)[[5,4],[4,5]]`. -/
def tableIMarginal : Fin 2 × Fin 2 → ℝ :=
  fun p => ((1 / 18 : ℝ) • !![5, 4; 4, 5] : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2

/-- The latent-bit channel (5)/(D.5), `P(L = 1 | x, y) = [[0, 1/2], [1/2, 1]]_{x,y}`. -/
def latentChannel : Fin 2 × Fin 2 → Fin 2 → ℝ :=
  fun p l =>
    let q : ℝ := (!![0, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2
    if l = 1 then q else 1 - q

/-- The `J`-slice `A = P_{XY,J=0} = (1/18)[[4,2],[2,1]]` of (6)/(D.6). -/
def matA : Matrix (Fin 2) (Fin 2) ℝ := (1 / 18 : ℝ) • !![4, 2; 2, 1]

/-- The `J`-slice `B = P_{XY,J=1} = (1/18)[[1,2],[2,4]]` of (6)/(D.7). -/
def matB : Matrix (Fin 2) (Fin 2) ℝ := (1 / 18 : ℝ) • !![1, 2; 2, 4]

/-- The source `(X, Y, J)` with slices `A` (for `J = 0`) and `B` (for `J = 1`). -/
def sourceJ : Fin 2 × Fin 2 × Fin 2 → ℝ :=
  fun p => if p.2.2 = 0 then matA p.1 p.2.1 else matB p.1 p.2.1

/-- Eve's channel `P_{Z|XY}`: the latent channel (D.5) followed by `BEC_{1/2}`. -/
def eveChannelZ : Fin 2 × Fin 2 → Option (Fin 2) → ℝ :=
  compose latentChannel (bec (1 / 2))

/-- The decoupling channel `P_{J|XY}`: the latent channel (D.5) followed by `BSC_{1/5}`. -/
def eveChannelJ : Fin 2 × Fin 2 → Fin 2 → ℝ :=
  compose latentChannel (bsc (1 / 5))

/-! ### The two-parameter family of Appendix G -/

/-- `d = t² + (1 − t)²` (G.1). -/
def gD (t : ℝ) : ℝ := t ^ 2 + (1 - t) ^ 2

/-- `δ = t² / d` (G.1). -/
def gDelta (t : ℝ) : ℝ := t ^ 2 / gD t

/-- The latent-bit slices (G.3): `C₀ = [[d/2, t(1−t)/2], [t(1−t)/2, 0]]`,
`C₁ = [[0, t(1−t)/2], [t(1−t)/2, d/2]]`. -/
def gLatentSlice (t : ℝ) (l : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then !![gD t / 2, t * (1 - t) / 2; t * (1 - t) / 2, 0]
  else !![0, t * (1 - t) / 2; t * (1 - t) / 2, gD t / 2]

/-- The Appendix G source `(X, Y, Z = BEC_ϵ(L))`, `P(x, y, z) = ∑ₗ C_l(x, y) BEC_ϵ(l, z)`. -/
def gSource (t ε : ℝ) : Fin 2 × Fin 2 × Option (Fin 2) → ℝ :=
  fun p => ∑ l : Fin 2, gLatentSlice t l p.1 p.2.1 * bec ε l p.2.2

end BoundInfo
