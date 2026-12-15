import Mathlib

namespace SubsamplingSM.Offline

/-- **Monotone set function.**
Harshaw, Kazemi, Feldman, Karbasi, *The Power of Subsampling in Submodular Maximization*,
arXiv:2104.02772v1, §3, p. 5 (unnumbered): "A function f is monotone if `f(A) ≤ f(B)` for all sets
`A ⊆ B`." -/
def IsMonotoneSetFn {α : Type*} (f : Finset α → ℝ) : Prop :=
  ∀ A B : Finset α, A ⊆ B → f A ≤ f B

end SubsamplingSM.Offline
