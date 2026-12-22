import Definitions.Def_WildeQIT_FinDist
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
Wilde, *Quantum Information Theory* (2nd ed.), Chapter 14 (Classical Typicality), setting:
an information source emits `n` independent, identically distributed copies of a random
variable `X` with distribution `p_X`; a realization is a sequence `xⁿ = x₁ ⋯ xₙ` and
`p_{Xⁿ}(xⁿ) = ∏ᵢ p_X(xᵢ)` (Definition 14.2.1). Sequences of length `n` over the alphabet `α`
are functions `Fin n → α`. Also: the probability of a set of sequences, and the letter counts
`N(x|xⁿ)` used by the method of types (§14.7).
-/

namespace WildeQIT

namespace FinDist

variable {α : Type} [Fintype α]

/-- The i.i.d. product distribution `p_{Xⁿ}(xⁿ) = ∏ᵢ p_X(xᵢ)` on sequences `Fin n → α`. -/
noncomputable def iid (p : FinDist α) (n : ℕ) : FinDist (Fin n → α) where
  prob x := ∏ i, p.prob (x i)
  nonneg x := Finset.prod_nonneg fun i _ => p.nonneg (x i)
  sum_eq_one := by
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) (fun _ a => p.prob a)
    simp only [Fintype.piFinset_univ, p.sum_eq_one, Finset.prod_const_one] at h
    exact h.symm

@[simp] theorem iid_prob (p : FinDist α) (n : ℕ) (x : Fin n → α) :
    (p.iid n).prob x = ∏ i, p.prob (x i) := rfl

/-- The probability `Pr{X ∈ S} = ∑_{x ∈ S} p(x)` of a set of letters. -/
noncomputable def probOf (p : FinDist α) (S : Finset α) : ℝ := ∑ x ∈ S, p.prob x

end FinDist

/-- The number `N(a|xⁿ)` of occurrences of the letter `a` in the sequence `xⁿ`. -/
def seqCount {α : Type} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i => x i = a).card

end WildeQIT
