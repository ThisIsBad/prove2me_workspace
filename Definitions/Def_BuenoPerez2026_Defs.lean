import Mathlib

/-!
# Definitions for Bueno and Pérez (2026), "Algebraic connectivity of complementary graphs
at fixed order", arXiv:2612.17055

Graphs are simple graphs on the vertex type `Fin n`. The Laplacian is Mathlib's
`SimpleGraph.lapMatrix` (degree matrix minus adjacency matrix).
-/

set_option autoImplicit false

namespace BuenoPerez2026

open Matrix

/-- Fiedler's algebraic connectivity `λ₂(G)`, the second smallest eigenvalue of the
Laplacian `L_G`, in its Courant–Fischer form: the infimum of the Rayleigh quotient
`xᵀ L_G x / xᵀ x` over nonzero real vectors `x` orthogonal to the all-ones vector
(the all-ones vector spans the eigenspace of the smallest eigenvalue `λ₁ = 0`).
This agrees with `λ₂(G)` for `n ≥ 2`. -/
noncomputable def algConn {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact sInf ((fun x : Fin n → ℝ => (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x)) ''
    {x : Fin n → ℝ | x ≠ 0 ∧ ∑ i, x i = 0})

/-- `β(G) = max {λ₂(G), λ₂(Ḡ)}`, the larger of the algebraic connectivities of `G` and of
its complement `Ḡ`. -/
noncomputable def beta {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  max (algConn G) (algConn Gᶜ)

/-- `τ_n = (n - √((n - 2)² + 4)) / 2`, the conjectured (now proved) minimum of `β`. -/
noncomputable def tau (n : ℕ) : ℝ :=
  ((n : ℝ) - Real.sqrt (((n : ℝ) - 2) ^ 2 + 4)) / 2

/-- `G` is a generalized bull built on the induced path `u - a - b - v`: the four vertices
are distinct, `u a`, `a b`, `b v` are the only edges among them, and every other vertex is
adjacent to both `a` and `b` and to neither `u` nor `v`. Edges among the other vertices
(the graph `H`) are arbitrary. -/
def IsGenBull {n : ℕ} (G : SimpleGraph (Fin n)) (u a b v : Fin n) : Prop :=
  [u, a, b, v].Nodup ∧ G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧
    ¬G.Adj u b ∧ ¬G.Adj u v ∧ ¬G.Adj a v ∧
    ∀ w : Fin n, w ≠ u → w ≠ a → w ≠ b → w ≠ v →
      G.Adj w a ∧ G.Adj w b ∧ ¬G.Adj w u ∧ ¬G.Adj w v

/-- `G` is a balanced thick-stemmed dandelion with parameter `k ≥ 1`: the cell map
`c : Fin n → Fin 4` has cells `V₀, V₁, V₂, V₃` of sizes `k, 1, k, 1`; two vertices in
different cells are adjacent exactly when their cells are consecutive. Edges inside a cell
are arbitrary. -/
def IsDandelion {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c : Fin n → Fin 4) : Prop :=
  1 ≤ k ∧
    (Finset.univ.filter (fun i => c i = 0)).card = k ∧
    (Finset.univ.filter (fun i => c i = 1)).card = 1 ∧
    (Finset.univ.filter (fun i => c i = 2)).card = k ∧
    (Finset.univ.filter (fun i => c i = 3)).card = 1 ∧
    ∀ i j : Fin n, c i ≠ c j →
      (G.Adj i j ↔ ((c i : ℕ) + 1 = c j ∨ (c j : ℕ) + 1 = c i))

/-- `a b` is a dominating edge of `G`: it is an edge and every other vertex is adjacent to
`a` or to `b`. -/
def IsDominatingEdge {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ∀ w : V, w ≠ a → w ≠ b → G.Adj w a ∨ G.Adj w b

end BuenoPerez2026
