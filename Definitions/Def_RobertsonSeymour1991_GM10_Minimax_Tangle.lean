import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph

namespace RobertsonSeymour1991.GM10.Minimax

variable {V E : Type}

namespace Hypergraph

/-- p. 154: `𝒯` is a tangle in `G` of order `θ`. -/
def IsTangle (G : Hypergraph V E) (θ : ℕ) (𝒯 : Set (G.Sub × G.Sub)) : Prop :=
  1 ≤ θ ∧
  (∀ p ∈ 𝒯, IsSeparation p.1 p.2 ∧ order p.1 p.2 < θ) ∧
  (∀ A B : G.Sub, IsSeparation A B → order A B < θ → (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯) ∧
  (∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Sub.top G) ∧
  (∀ p ∈ 𝒯, p.1.verts ≠ Set.univ)

/-- p. 154: the tangle number `θ(G)`, the maximum order of a tangle in `G` (`0` if there is none). -/
noncomputable def tangleNumber (G : Hypergraph V E) : ℕ := sSup {θ | ∃ 𝒯, IsTangle G θ 𝒯}

/-- p. 157: a separation `(A, B) ∈ 𝒯` is extreme if `A' = A` and `B' = B` for every `(A', B') ∈ 𝒯`
with `A ⊆ A'` and `B' ⊆ B`. -/
def IsExtreme {G : Hypergraph V E} (𝒯 : Set (G.Sub × G.Sub)) (A B : G.Sub) : Prop :=
  (A, B) ∈ 𝒯 ∧ ∀ A' B' : G.Sub, (A', B') ∈ 𝒯 → A.le A' → B'.le B → A' = A ∧ B' = B

end Hypergraph

end RobertsonSeymour1991.GM10.Minimax
