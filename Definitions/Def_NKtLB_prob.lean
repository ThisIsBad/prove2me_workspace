import Mathlib

namespace NKtLB

/-- **Uniform probability over `{0,1}^r`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.1, p.21: "We write `U_ℓ` for the uniform
distribution over `{0,1}^ℓ`"): `Pr_{w ∼ U_r}[P(w)] = |{w ∈ {0,1}^r : P(w)}| / 2^r`.
A probability over two independent uniform strings `(w, z) ∼ U_r × U_d` is `prob (r + d)` of the
split concatenation. -/
noncomputable def prob (r : ℕ) (P : List Bool → Prop) : ℝ :=
  (Set.ncard {w : List Bool | w.length = r ∧ P w} : ℝ) / 2 ^ r

end NKtLB
