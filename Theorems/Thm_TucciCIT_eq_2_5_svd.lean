import Mathlib

open scoped Matrix

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eqs. (2.5)–(2.6), p.3 (PDF p.3): "There always exist unitary matrices
U and V such the UψV† = ψ̃, where the rectangular matrix ψ̃ is “diagonal”, in the sense that
ψ̃xy = 0 if x ≠ y. … Define pi for 0 ≤ i ≤ Nx − 1 by Uψψ†U† = ψ̃ψ̃† = diag(p0, p1, …, pNx−1).
… the pi's are non-negative numbers. Furthermore, since tr(Uψψ†U†) = Σx,y |ψxy|² = 1, the
pi's add up to one."

Rectangular singular value decomposition. Assume `N_x ≤ N_y` (the paper's standing assumption,
p.3). For every `ψ : Matrix X Y ℂ` there are an injection `e : S_x ↪ S_y` (the paper's
identification of the row index `x` with the column index `y = x`), unitaries `U`, `V` and
numbers `p_x ≥ 0` such that
1. `(UψV†)_{xy} = √p_x` if `y = e(x)` and `0` otherwise (so `ψ̃ = UψV†` is "diagonal");
2. `Uψψ†U† = diag(p_x)`;
3. if `Σ_{x,y} |ψ_{xy}|² = 1`, then `Σ_x p_x = 1`.

**Formalization Note.** "Diagonal" for a rectangular matrix with `N_x ≤ N_y` means supported on
the graph of the embedding `e`; the paper writes `x = y`. The diagonal entries are taken real and
nonnegative, `√p_x` (as in the Schmidt form (2.8), p.4). -/
theorem eq_2_5_svd {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (hXY : Fintype.card X ≤ Fintype.card Y) (ψ : Matrix X Y ℂ) :
    ∃ (e : X ↪ Y) (U : Matrix.unitaryGroup X ℂ) (V : Matrix.unitaryGroup Y ℂ) (p : X → ℝ),
      (∀ x, 0 ≤ p x) ∧
      (∀ x y, ((U : Matrix X X ℂ) * ψ * (V : Matrix Y Y ℂ)ᴴ) x y =
        if y = e x then ((Real.sqrt (p x) : ℝ) : ℂ) else 0) ∧
      (U : Matrix X X ℂ) * (ψ * ψᴴ) * (U : Matrix X X ℂ)ᴴ =
        Matrix.diagonal (fun x => ((p x : ℝ) : ℂ)) ∧
      ((∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) → ∑ x, p x = 1) := by sorry

end TucciCIT

