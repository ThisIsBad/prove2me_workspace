import Mathlib
import Definitions.Def_WildeQIT_partialTrace
import Definitions.Def_TomamichelThesis_Smooth_Operators
import Definitions.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-!
# The ε-ball, the smooth entropies, the projector `Π_{XX′}` and the regroupings of systems used
in Chapter 5

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 5.1 (p. 73), Definition 5.2 (p. 74), Eq. (5.6) (p. 81). The conditional min- and
max-entropies `H_min`, `H_max` (Definitions 4.1, 4.2) are the shared `TomamichelThesis.MinMax.Hmin`
and `TomamichelThesis.MinMax.Hmax`. Logarithms are binary (`Real.logb 2`, Table 3, p. 6). A
bipartite operator on
`H_A ⊗ H_B` is indexed by `a × b`; the first factor is the system whose entropy is taken and the
second the conditioning system.
-/

/-- **Definition 5.1** (p. 73): the ε-ball `B^ε(H; ρ) = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` around
`ρ ∈ S≤(H)`. The thesis defines it for `0 ≤ ε < √tr ρ`; every statement using it carries that
condition. -/
def epsBall {n : Type} [Fintype n] [DecidableEq n] (ε : ℝ) (ρ : Matrix n n ℂ) :
    Set (Matrix n n ℂ) :=
  {τ | TomamichelThesis.MinMax.IsSubnormalized τ ∧ purifiedDist τ ρ ≤ ε}

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_min` read as the non-smooth `H_min`):
the ε-smooth min-entropy `H^ε_min(A|B)_ρ = max_{ρ̃ ∈ B^ε(ρ_AB)} H_min(A|B)_ρ̃`. The maximum over
the compact ball is written as a supremum. -/
noncomputable def smoothHmin {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup (TomamichelThesis.MinMax.Hmin '' epsBall ε ρ)

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_max` read as the non-smooth `H_max`):
the ε-smooth max-entropy `H^ε_max(A|B)_ρ = min_{ρ̃ ∈ B^ε(ρ_AB)} H_max(A|B)_ρ̃`. The minimum over
the compact ball is written as an infimum. -/
noncomputable def smoothHmax {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf (TomamichelThesis.MinMax.Hmax '' epsBall ε ρ)

/-- `ρ_{A|BC}`: an operator on `H_A ⊗ H_B ⊗ H_C` given with the grouping `(AB)C`
(index `(a × b) × c`), regrouped as `A(BC)` (index `a × (b × c)`). -/
def assocABC {a b c : Type} (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (a × (b × c)) (a × (b × c)) ℂ :=
  ρ.submatrix (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a b c).symm

/-- The marginal `ρ_BC = tr_A ρ_ABC` of an operator on `H_A ⊗ H_B ⊗ H_C` given with the grouping
`(AB)C`, as an operator on `H_B ⊗ H_C` (index `b × c`). -/
def margBC {a b c : Type} [Fintype a] (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (b × c) (b × c) ℂ :=
  WildeQIT.partialTraceLeft (assocABC ρ)

/-- **Eq. (5.6)** (p. 81): the projector `Π_{XX′} = ∑_x |x⟩⟨x|_X ⊗ |x⟩⟨x|_{X′}` (tensored with the
identity on `A` and `B`), on `H_X ⊗ H_A ⊗ H_{X′} ⊗ H_B` grouped as `(XA)(X′B)` (index
`(x × a) × (x × b)`); `H_X ≅ H_{X′}` with the same basis `{|x⟩}`. Its diagonal entry at
`((x, α), (x′, β))` is `1` if `x = x′` and `0` otherwise. -/
def coherentProj (x a b : Type) [Fintype x] [Fintype a] [Fintype b] [DecidableEq x]
    [DecidableEq a] [DecidableEq b] : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ :=
  Matrix.diagonal fun p => if p.1.1 = p.2.1 then 1 else 0

/-- An operator on `H_X ⊗ H_A ⊗ H_{X′} ⊗ H_B` given with the grouping `(XA)(X′B)` (index
`(x × a) × (x × b)`), regrouped as `A(XX′B)` (index `a × (x × (x × b))`), so that `H_min(A|XX′B)`
and `H_max(A|XX′B)` are the entropies of the regrouped operator. -/
def moveX {x a b : Type} (ρ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) :
    Matrix (a × (x × (x × b))) (a × (x × (x × b))) ℂ :=
  ρ.submatrix (fun p => ((p.2.1, p.1), p.2.2)) (fun p => ((p.2.1, p.1), p.2.2))

end TomamichelThesis.Smooth
