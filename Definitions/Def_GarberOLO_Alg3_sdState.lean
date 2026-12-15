import Mathlib
import Definitions.Def_GarberOLO_Alg3_Setting
import Definitions.Def_GarberOLO_Alg3_extOracle
import Definitions.Def_GarberOLO_Alg3_ellipsoidCut

open scoped RealInnerProductSpace

namespace GarberOLO.Alg3

/-- **The Ellipsoid states of the Separation-or-Decomposition procedure** (Lemma 5).
Garber, *Efficient Online Linear Optimization with Approximation Algorithms*, arXiv:1709.03093v1, Lemma 5, p. 9: "each iteration of the Ellipsoid method applies the following consecutive
steps:
1. (v, s) ← Ô_K(−w), where w is the current iterate. If (x − v) · w < ε, use v − x as a
separating hyperplane for the Ellipsoid method and continue to the next iteration
2. if ‖w‖ > 1, use w as a separating hyperplane for the Ellipsoid method and continue to the
next iteration
3. otherwise (‖w‖ ≤ 1 and (x − v) · w ≥ ε), declare Problem (4) feasible and return the vector w."

`sdState S OK x ε j` is the ellipsoid `(center, shape)` at the start of iteration `j`
(iterations numbered from 0). The initial state is `(0, I)`, the unit ball B(0, 1). At center
`w`, with `v := (extOracle S OK (−w)).1`: if `⟪x − v, w⟫ < ε` the next state is the cut with
`v − x`; else if `1 < ‖w‖` it is the cut with `w`; else (step 3, the procedure stops) the state
is left unchanged.

**Formalization Note.** (Reading 1.) The initial ellipsoid E₀ = B(0, 1) is the ball of
Problem (4)'s constraint ‖w‖ ≤ 1; the paper does not name E₀, and its proof (p. 11) needs
B(h/2, r) ⊂ E₀. Freezing the state after a stop is a convention: `sepOrDec` reads only the
states up to the first stop. -/
noncomputable def sdState {d : ℕ} (S : Setting d)
    (OK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (0, 1)
  | j + 1 =>
    let st := sdState S OK x ε j
    let v := (extOracle S OK (-st.1)).1
    if ⟪x - v, st.1⟫ < ε then ellipsoidCut st (v - x)
    else if 1 < ‖st.1‖ then ellipsoidCut st st.1
    else st

end GarberOLO.Alg3
