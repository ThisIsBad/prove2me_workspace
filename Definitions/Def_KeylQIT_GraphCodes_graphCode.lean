import Mathlib

/-!
# The graph code `V_Γ` — Keyl, arXiv:quant-ph/0202122v1, (4.29), p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, p. 52 (PDF 53):
"We start with an undirected Graph `Γ` with two kinds of vertices: A set of input vertices, labeled
by `X` and a set of output vertices labeled by `Y`. The links of the graph are given by the adjacency
matrix, i.e. a `N + M × N + M` matrix `Γ` with `Γ_jk = 1` if node `k` and `j` are linked and
`Γ_jk = 0` otherwise. With respect to `Γ` we can define now an isometry
`V_Γ : 𝓗₁^{⊗N} → 𝓗₁^{⊗M}` by
`⟨j_{N+1} … j_{N+M}|V_Γ|j_1 … j_N⟩ = exp((iπ/d) j⃗·Γj⃗)` (4.29), with
`j⃗ = (j_1, …, j_{N+M}) ∈ ℤ_d^{N+M}`."

Encoding. The vertex set is `Fin N ⊕ Fin M`: `Sum.inl n` is the input vertex `n + 1 ∈ X`,
`Sum.inr m` the output vertex `N + m + 1 ∈ Y`. The undirected graph is a `SimpleGraph` (symmetric,
no loops) and `Γ` is its adjacency matrix `G.adjMatrix`. Labels `j_k ∈ ℤ_d` are represented by
`Fin d`, i.e. by `0, …, d − 1`, and `j⃗·Γj⃗ = Σ_{k,l} j_k Γ_kl j_l` is computed with these
representatives. (Because `Γ` is symmetric with zero diagonal, `j⃗·Γj⃗ = 2 Σ_{edges} j_k j_l` and the
phase `exp((iπ/d) j⃗·Γj⃗) = exp((2πi/d) Σ_{edges} j_k j_l)` does not depend on the representatives.)

Normalization: the printed matrix elements have modulus one, so every column has norm `d^{M/2}` and
the printed `V_Γ` is not an isometry; the factor `d^{−M/2}` is added (each column then has norm one).
-/

namespace KeylQIT.GraphCodes

open Matrix

/-- The graph code `V_Γ` of (4.29), normalized: for input labels `jX : Fin N → Fin d` and output
labels `jY : Fin M → Fin d`,
`⟨jY|V_Γ|jX⟩ = d^{−M/2} · exp((iπ/d) Σ_{k,l} j_k Γ_kl j_l)` with `j = (jX, jY)`, `Γ` the adjacency
matrix of the simple graph `G` on the input vertices `Fin N` and the output vertices `Fin M`. -/
noncomputable def graphCode (d N M : ℕ) (G : SimpleGraph (Fin N ⊕ Fin M)) [DecidableRel G.Adj] :
    Matrix (Fin M → Fin d) (Fin N → Fin d) ℂ :=
  fun jY jX =>
    (((Real.sqrt d)⁻¹ ^ M : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.pi : ℂ) / (d : ℂ) *
        ∑ k, ∑ l, ((Sum.elim jX jY k : Fin d) : ℕ) * G.adjMatrix ℂ k l *
          ((Sum.elim jX jY l : Fin d) : ℕ))

end KeylQIT.GraphCodes
