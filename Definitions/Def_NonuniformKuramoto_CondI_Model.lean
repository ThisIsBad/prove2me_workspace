import Mathlib

namespace NonuniformKuramoto.CondI

/-- The right-hand side of the non-uniform Kuramoto model (8), divided by `D i` as in (18):
`θ̇_i = (ω_i − ∑_j P_ij sin(θ_i − θ_j + ϕ_ij)) / D_i` (Dörfler–Bullo, arXiv:0910.5673v4, p. 8, (8)).
Angles are represented by a real lift `θ : Fin n → ℝ` of a point of the torus. -/
noncomputable def field {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (ω i - ∑ j, P i j * Real.sin (θ i - θ j + ϕ i j)) / D i

/-- `∆̄(γ)` on lifts: all pairwise differences of the lift are at most `γ`, i.e. all angles lie in a
closed arc of length `γ` (p. 5). -/
def ArcClosed {n : ℕ} (γ : ℝ) (θ : Fin n → ℝ) : Prop :=
  ∀ i j, θ i - θ j ≤ γ

/-- `∆(γ)` on lifts: all pairwise differences of the lift are strictly less than `γ`, i.e. all angles
lie in the interior of an arc of length `γ` (p. 5). -/
def ArcOpen {n : ℕ} (γ : ℝ) (θ : Fin n → ℝ) : Prop :=
  ∀ i j, θ i - θ j < γ

/-- `θ : ℝ → (Fin n → ℝ)` is a solution of (8) on `[0, ∞)`: for every `t ≥ 0` it has derivative
`field D ω P ϕ (θ t)` within `[0, ∞)` at `t` (a one-sided derivative at `t = 0`). -/
def IsSolution {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ) (θ : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt θ (field D ω P ϕ (θ t)) (Set.Ici 0) t

/-- A set `S` of (lifted) configurations is positively invariant for (8): every solution on `[0, ∞)`
that starts in `S` stays in `S` for all `t ≥ 0`. -/
def IsPosInvariant {n : ℕ} (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ)
    (S : (Fin n → ℝ) → Prop) : Prop :=
  ∀ θ : ℝ → Fin n → ℝ, IsSolution D ω P ϕ θ → S (θ 0) → ∀ t : ℝ, 0 ≤ t → S (θ t)

/-- The graph induced by `P` (an edge `(i, j)` iff `P i j > 0`, p. 4) has a globally reachable node:
some node `k` is reachable from every node along directed edges (p. 16). -/
def HasGloballyReachableNode {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  ∃ k : Fin n, ∀ i : Fin n, Relation.ReflTransGen (fun a b => 0 < P a b) i k

end NonuniformKuramoto.CondI
