import Mathlib

namespace IsingLTL.FreeEntropy

/-- The pairing `⟨ν, f⟩ = ∑ₓ f(x) ν(x)` of a distribution `ν` and a function `f` on the same
finite set (Dembo–Montanari, *Ising Models on Locally Tree-Like Graphs*, arXiv:0804.4726v3, §3,
p. 9). -/
def pairing {X : Type*} [Fintype X] (ν : X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ x, f x * ν x

/-- The spin value `x ∈ {+1, −1}` encoded by a Boolean: `true ↦ +1`, `false ↦ −1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The spin `x_v ∈ {+1, −1}` of vertex `v` in a configuration `x` on a finite vertex set `A`;
`0` if `v ∉ A` (that value is never used on vertices of `A`). -/
def spinOf {V : Type*} [DecidableEq V] (A : Finset V) (x : {v // v ∈ A} → Bool) (v : V) : ℝ :=
  if h : v ∈ A then spin (x ⟨v, h⟩) else 0

/-- Unnormalized Boltzmann weight of the ferromagnetic Ising model on the subgraph of `G`
induced by the finite vertex set `A`, at inverse temperature `β`, with vertex fields `B`, and
with the vertices of `S` pinned to `+1` (field `B_i = +∞`):
`1{x_i = +1 ∀ i ∈ S ∩ A} · exp(β ∑_{(i,j) ∈ E(A)} x_i x_j + ∑_{i ∈ A} B_i x_i)`.
The edge sum counts every (unordered) edge once: it is half of the sum over ordered pairs. -/
noncomputable def isingWeight {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (B : V → ℝ) (S A : Finset V) (x : {v // v ∈ A} → Bool) : ℝ :=
  if ∀ v : {v // v ∈ A}, v.1 ∈ S → x v = true then
    Real.exp (β * ((∑ u : {v // v ∈ A}, ∑ w : {v // v ∈ A},
        if G.Adj u.1 w.1 then spin (x u) * spin (x w) else 0) / 2)
      + ∑ u : {v // v ∈ A}, B u.1 * spin (x u))
  else 0

/-- The **Ising measure** (Dembo–Montanari, arXiv:0804.4726v3, (1.1) p. 1 and (3.1) p. 8) on the
subgraph of `G` induced by the finite vertex set `A`:
`μ(x) = (1/Z) exp{β ∑_{(i,j)∈E} x_i x_j + ∑_{i} B_i x_i}`, `x ∈ {+1,−1}^A`, with the vertices of
`S` pinned to `+1`.

Formalization Note: configurations are `{v // v ∈ A} → Bool` (`true` = `+1`). A field
`B_i = +∞` (the plus boundary condition of (4.2), p. 10) is encoded by putting `i` in `S`,
never by a large real field. `Z > 0` always (the all-plus configuration has positive weight), so
the division is never by zero. The model of (1.1) on a finite graph `G` with constant field `B`
is `isingOn G β (fun _ => B) ∅ Finset.univ`. -/
noncomputable def isingOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (B : V → ℝ) (S A : Finset V) (x : {v // v ∈ A} → Bool) : ℝ :=
  isingWeight G β B S A x / ∑ y, isingWeight G β B S A y

/-- The magnetization `⟨x_v⟩ = μ(x_v = +1) − μ(x_v = −1)` of vertex `v` under a distribution
`μ` of configurations on `A` (arXiv:0804.4726v3, Theorem 3.2, p. 9). -/
noncomputable def magOn {V : Type*} [DecidableEq V] (A : Finset V)
    (μ : ({v // v ∈ A} → Bool) → ℝ) (v : V) : ℝ :=
  pairing μ (fun x => spinOf A x v)

/-- The centered two-point correlation `⟨x_u; x_v⟩ = ⟨x_u x_v⟩ − ⟨x_u⟩⟨x_v⟩` under `μ`
(arXiv:0804.4726v3, Lemma 4.4, p. 14). -/
noncomputable def corrOn {V : Type*} [DecidableEq V] (A : Finset V)
    (μ : ({v // v ∈ A} → Bool) → ℝ) (u v : V) : ℝ :=
  pairing μ (fun x => spinOf A x u * spinOf A x v) - magOn A μ u * magOn A μ v

/-- The marginal `μ_U` on `U` of a distribution `μ` of configurations on `A`:
`μ_U(y) = ∑_{x : x_U = y} μ(x)`. Meaningful for `U ⊆ A` (otherwise it is `0`). -/
noncomputable def marginalOn {V : Type*} [DecidableEq V] (A U : Finset V)
    (μ : ({v // v ∈ A} → Bool) → ℝ) (y : {v // v ∈ U} → Bool) : ℝ := by
  classical
  exact ∑ x, if (∀ u : {v // v ∈ U}, spinOf A x u.1 = spin (y u)) then μ x else 0

/-- The local magnetization `m_j(B)` at vertex `j` of the Ising model (3.1) on the finite graph
`G` with vertex fields `B` (arXiv:0804.4726v3, Theorem 3.2, p. 9), as a function of `B`. -/
noncomputable def localMag {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (j : V) (B : V → ℝ) : ℝ :=
  magOn Finset.univ (isingOn G β B ∅ Finset.univ) j

/-- The partial derivative `∂F/∂B_k` at `B` of a function `F` of the field vector:
`d/dt F(B + t e_k)` at `t = 0`. -/
noncomputable def partialDeriv {V : Type*} [DecidableEq V] (k : V) (F : (V → ℝ) → ℝ)
    (B : V → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (B + t • Pi.single k (1 : ℝ))) 0

end IsingLTL.FreeEntropy
