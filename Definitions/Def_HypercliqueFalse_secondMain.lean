import Mathlib
import Definitions.Def_HypercliqueFalse_TData

set_option autoImplicit false

namespace HypercliqueFalse

/-- **Lemma 4.1, second reduction: the `g`-th main child, of size `(N, M/q, a, qb, c)`.** Fischer,
*The Hyperclique Hypothesis is False*, arXiv:2611.03880 (held version, sha256 6bd5cf5d…7730), proof
of Lemma 4.1, p.11: "The second reduction is analogous: we split x₁ and x₄ instead, which are shared
by B, C, and all E_ℓ. In the main terms, the remaining digit then appears in B, C, and all E_ℓ, and
we move it into the dimension b, that is, into the index β."

Split `x₁ = q·y₁ + i` and `x₄ = q·y₄ + j`, and write `A^i`, `B^{ij}`, `C^{ij}`, `D^j`, `E^{ij}` for the
arrays at these digits. With `V_{ij} = A^i B^{ij}` and `U_{ij}[β, α] = Σ_γ C^{ij}[β, γ] D^j[γ, α]
Π_ℓ E^{ij}_ℓ[α, β, γ]` the `(i, j)` term is `tr(V_{ij} U_{ij})`, and Lemma 3.1 gives the `g`-th main
term `Σ_i tr(V_{gi} U_{ig})`, which is `T_h` of
`Ā^g = A^g`, `B̄^g[κ, (i, β)] = B^{gi}[κ, β]`, `C̄^g[(i, β), γ] = C^{ig}[β, γ]`, `D̄^g = D^g`,
`Ē^g_ℓ[α, (i, β), γ] = E^{ig}_ℓ[α, β, γ]`.

**Formalization Note.** The paper gives no formulas for this reduction; these are the formulas its
description determines. `M = M' · q`; digit split and `[q] × [b] ≅ [qb]` by `finProdFinEquiv`. -/
def secondMain {h N M' q a b c n : ℕ} (T : TData h N (M' * q) a b c n) (g : Fin q) :
    TData h N M' a (q * b) c n where
  A y₁ x₂ x₃ r := T.A (finProdFinEquiv (y₁, g)) x₂ x₃ r
  B y₁ x₂ y₄ r := Matrix.of fun κ p =>
    T.B (finProdFinEquiv (y₁, g)) x₂ (finProdFinEquiv (y₄, (finProdFinEquiv.symm p).1)) r
      κ (finProdFinEquiv.symm p).2
  C y₁ x₃ y₄ r := Matrix.of fun p γ =>
    T.C (finProdFinEquiv (y₁, (finProdFinEquiv.symm p).1)) x₃ (finProdFinEquiv (y₄, g)) r
      (finProdFinEquiv.symm p).2 γ
  D x₂ x₃ y₄ r := T.D x₂ x₃ (finProdFinEquiv (y₄, g)) r
  E ℓ y₁ x₂ x₃ y₄ r α p γ :=
    T.E ℓ (finProdFinEquiv (y₁, (finProdFinEquiv.symm p).1)) x₂ x₃ (finProdFinEquiv (y₄, g)) r
      α (finProdFinEquiv.symm p).2 γ

end HypercliqueFalse
