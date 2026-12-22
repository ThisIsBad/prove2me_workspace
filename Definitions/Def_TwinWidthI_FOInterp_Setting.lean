import Mathlib
import Definitions.Def_TwinWidthI_BoolWidth_Setting

namespace TwinWidthI.FOInterp

open Finset

/-! ### Graph twin-width in partition form (pp. 3:11–3:12, p. 3:32) -/

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in

/-- p. 3:17 (§5.2): `Q` `r`-refines `Q'`: every part of `Q` lies in a part of `Q'`, and every
part of `Q'` contains at most `r` parts of `Q`. -/
def RRefines (r : ℕ) (Q Q' : Finpartition (univ : Finset V)) : Prop :=
  Q ≤ Q' ∧ ∀ Y ∈ Q'.parts, #{X ∈ Q.parts | X ⊆ Y} ≤ r

end TwinWidthI.FOInterp

namespace TwinWidthI.FOInterp

open FirstOrder FirstOrder.Language

/-! ### First-order interpretations (§8, p. 3:40) -/

/-- p. 3:40: the quantifier depth of a first-order formula: `∀` adds one, a Boolean connective
takes the maximum of its arguments, atoms have depth `0`. (`∃ = ¬∀¬` in Mathlib, so `∃` also
adds one.) On a prenex formula `Q₁x₁ … Q_ℓx_ℓ φ*` this is the length `ℓ` of the prefix. -/
def qdepth {L : Language} {α : Type*} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (qdepth φ) (qdepth ψ)
  | _, .all φ => qdepth φ + 1

/-- p. 3:40: `φ` is a prenex first-order formula of depth `ℓ`. -/
def IsPrenexOfDepth {L : Language} {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (ℓ : ℕ) :
    Prop :=
  φ.IsPrenex ∧ qdepth φ = ℓ

/-- p. 3:40: the interpretation `φ(G)` of the graph `G` by the formula `φ(x, y)` (free variable
`0` is `x`, free variable `1` is `y`): vertex set `V(G)`, and `uv` is an edge iff
`G ⊨ φ(u, v) ∧ φ(v, u)`. The condition `u ≠ v` is added because `φ(G)` is a simple graph. -/
def interp (φ : Language.graph.Formula (Fin 2)) {W : Type*} (G : SimpleGraph W) :
    SimpleGraph W where
  Adj u v := u ≠ v ∧ (letI := G.structure; φ.Realize ![u, v]) ∧
    (letI := G.structure; φ.Realize ![v, u])
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end TwinWidthI.FOInterp
