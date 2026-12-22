import Mathlib

/-- Luenberger §5.13: the *support functional* of a set `K` in a real normed space,
`h(f) = sup_{k ∈ K} ⟨k, f⟩`, valued in `EReal` since the supremum may be `+∞`
(and is `-∞` on the empty set). -/
noncomputable def VectorSpaceOpt_support_functional {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (K : Set X) (f : X →L[ℝ] ℝ) : EReal :=
  ⨆ k : K, ((f k : ℝ) : EReal)
