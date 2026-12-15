import Mathlib
import Definitions.Def_SelfTestG5_QPR

/-!
# The reduced inner product game `G5` and its reference strategy

R. Chen, *Robust self-testing of nonmaximal entanglement from a reduced inner product game*,
arXiv:2609.24349v1, Section 2 (p. 3), Eqs. (1.1), (2.1)–(2.3), and Appendix A.1, Eqs. (A.1)–(A.2),
Tables 1–2 (p. 11).

* All indices start at zero: Alice's questions `x : Fin 4`, Bob's `y : Fin 3`, answers
  `a b : Fin 5`; each of the twelve question pairs has probability `1/12`.
* `D = diag(2, 2, 2, 2, 1)` (A.1); the vectors `c₀, c₁, h, h′, d₀, d₁, k, k′` of (A.2) live in the
  first four coordinates.
* `u x a`, `v y b` are the vectors of Tables 1 and 2, each normalized individually.
* `w(x, y, a, b) = 1` iff `u_xaᵀ D v_yb ≠ 0` (2.1).
* `G5` is this game as a two-player game with the published `SelfTestG5.QPR.Game`;
  its finite-dimensional mixed-state POVM strategies and winning probability
  `ω(G5; ρ, M, N) = (1/12) Σ w(x,y,a,b) Re Tr[ρ (M_{a|x} ⊗ N_{b|y})]` (2.2) are the published
  `SelfTestG5.QPR.Strategy G5` and `Strategy.winProbability`.
* `ψ⋆ = (2|00⟩ + 2|11⟩ + 2|22⟩ + 2|33⟩ + |44⟩)/√17` (1.1), `A⋆_xa = u_xa u_xaᵀ`, `B⋆_yb = v_yb v_ybᵀ`,
  `p⋆(a, b | x, y) = |u_xaᵀ D v_yb|² / 17` (2.3).
-/

open Matrix
open scoped Kronecker

namespace SelfTestG5

noncomputable section

/-- The standard basis vector `e_i` of `ℝ⁵`. -/
def e5 (i : Fin 5) : Fin 5 → ℝ := Pi.single i 1

/-- Embed a vector of the first four coordinates into `ℝ⁵` (last coordinate zero). -/
def emb5 (w : Fin 4 → ℝ) : Fin 5 → ℝ := fun i => if h : i.val < 4 then w ⟨i.val, h⟩ else 0

/-- Normalize a real vector: `v / ‖v‖`. -/
def normalize {n : Type} [Fintype n] (w : n → ℝ) : n → ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w

/-- `D = diag(2, 2, 2, 2, 1)` (A.1). -/
def Dmat : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal ![2, 2, 2, 2, 1]

/-! ### The vectors of (A.2), first four coordinates -/

/-- `c₀ = (−e₀ − e₁ − e₂ + e₃)/2`. -/
def c0v : Fin 4 → ℝ := ![-1 / 2, -1 / 2, -1 / 2, 1 / 2]
/-- `c₁ = (e₀ + e₁ − e₂ + e₃)/2`. -/
def c1v : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, 1 / 2]
/-- `h = (−e₀ + e₁ − e₂ − e₃)/2`. -/
def hv : Fin 4 → ℝ := ![-1 / 2, 1 / 2, -1 / 2, -1 / 2]
/-- `h′ = (e₀ − e₁ − e₂ − e₃)/2`. -/
def hpv : Fin 4 → ℝ := ![1 / 2, -1 / 2, -1 / 2, -1 / 2]
/-- `d₀ = (−e₀ + e₁ − e₂ + e₃)/2`. -/
def d0v : Fin 4 → ℝ := ![-1 / 2, 1 / 2, -1 / 2, 1 / 2]
/-- `d₁ = (e₀ + e₁ + e₂ + e₃)/2`. -/
def d1v : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
/-- `k = (e₀ + e₁ − e₂ − e₃)/2`. -/
def kv : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
/-- `k′ = (−e₀ + e₁ + e₂ − e₃)/2`. -/
def kpv : Fin 4 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2]

/-! ### Tables 1 and 2 (unnormalized displayed vectors, answer labels = columns) -/

/-- Table 1, row `x`, column `a` (Alice's four bases), before normalization. -/
def aliceRaw : Fin 4 → Fin 5 → (Fin 5 → ℝ) :=
  ![![e5 0 - e5 1, e5 0 + e5 1, e5 2 - e5 3, e5 2 + e5 3, e5 4],
    ![e5 4, e5 0 - e5 2, e5 0 + e5 2, e5 1 - e5 3, e5 1 + e5 3],
    ![e5 1 - e5 2, e5 1 + e5 2, e5 0 - e5 4, e5 0 + e5 4, e5 3],
    ![e5 0 - e5 3, e5 0 + e5 3, e5 2 - e5 4, e5 2 + e5 4, e5 1]]

/-- Table 2, row `y`, column `b` (Bob's three bases), before normalization. -/
def bobRaw : Fin 3 → Fin 5 → (Fin 5 → ℝ) :=
  ![![e5 0, e5 1, e5 2, e5 3, e5 4],
    ![emb5 c0v, emb5 c1v, emb5 hv + e5 4, emb5 hv - e5 4, emb5 hpv],
    ![emb5 d0v, emb5 d1v, emb5 kv + e5 4, emb5 kv - e5 4, emb5 kpv]]

/-- `u_xa`: the normalized vector of Table 1. -/
def u (x : Fin 4) (a : Fin 5) : Fin 5 → ℝ := normalize (aliceRaw x a)

/-- `v_yb`: the normalized vector of Table 2. -/
def v (y : Fin 3) (b : Fin 5) : Fin 5 → ℝ := normalize (bobRaw y b)

/-- The weighted inner product `u_xaᵀ D v_yb`. -/
def wip (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℝ := u x a ⬝ᵥ (Dmat *ᵥ v y b)

/-- The winning predicate (2.1): `w(x, y, a, b) = 1` iff `u_xaᵀ D v_yb ≠ 0`. -/
def win (x : Fin 4) (y : Fin 3) (a b : Fin 5) : Prop := wip x y a b ≠ 0

open Classical in
/-- The game `G5` (Section 2): uniform question pairs (`1/12` each) and predicate (2.1), as a
two-player game of the published `SelfTestG5.QPR.Game`. Its strategies
`SelfTestG5.QPR.Strategy G5` are finite-dimensional mixed states with local POVMs,
and `Strategy.winProbability` is `ω(G5; ρ, M, N)` of (2.2). -/
def G5 : SelfTestG5.QPR.Game (Fin 4) (Fin 3) (Fin 5) (Fin 5) where
  questionWeight _ _ := 1 / 12
  weight_nonneg _ _ := by norm_num
  weight_normalized := by simp; norm_num
  predicate x y a b := decide (win x y a b)

/-- The reference state `|ψ⋆⟩ = (2|00⟩ + 2|11⟩ + 2|22⟩ + 2|33⟩ + |44⟩)/√17` (1.1), as a vector on
`Fin 5 × Fin 5`. -/
def psiStar : Fin 5 × Fin 5 → ℂ := fun p =>
  if p.1 = p.2 then ((if p.1 = 4 then (1 : ℝ) else 2) / Real.sqrt 17 : ℝ) else 0

/-- The ideal Alice effect `A⋆_xa = u_xa u_xaᵀ` (a real rank-one projection). -/
def Astar (x : Fin 4) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  (Matrix.vecMulVec (u x a) (u x a)).map (fun r : ℝ => (r : ℂ))

/-- The ideal Bob effect `B⋆_yb = v_yb v_ybᵀ`. -/
def Bstar (y : Fin 3) (b : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  (Matrix.vecMulVec (v y b) (v y b)).map (fun r : ℝ => (r : ℂ))

/-- The ideal correlation `p⋆(a, b | x, y) = |u_xaᵀ D v_yb|² / 17` (2.3). -/
def pStar (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℝ := (wip x y a b) ^ 2 / 17

end

end SelfTestG5
