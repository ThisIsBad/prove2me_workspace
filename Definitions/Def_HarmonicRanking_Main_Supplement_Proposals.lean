import Definitions.Def_HarmonicRanking_Main_Instance

set_option autoImplicit false
noncomputable section

namespace HarmonicRanking.Main.Supplement

/-- Vertex `z` of `L ⊕ R` is an endpoint of the potential pair `e`. -/
def IsEndpoint {L R : Type*} (z : L ⊕ R) (e : L × R) : Prop :=
  z = Sum.inl e.1 ∨ z = Sum.inr e.2

/-- The pair `e` joins the two vertices `z` and `z'` (in either orientation). -/
def Joins {L R : Type*} (z z' : L ⊕ R) (e : L × R) : Prop :=
  (z = Sum.inl e.1 ∧ z' = Sum.inr e.2) ∨ (z = Sum.inr e.2 ∧ z' = Sum.inl e.1)

/-- Prospective gain (3) of an endpoint `z` on the pair `e = uv`:
`G_u(uv) = g(x_u, x_v) w_uv` for the left endpoint, `G_v(uv) = g(x_v, x_u) w_uv` for the
right endpoint. Only used when `z` is an endpoint of `e`. -/
def prospectiveGain {L R : Type*} (g : ℝ → ℝ → ℝ) (w : L × R → ℝ) (x : Ranks L R)
    (z : L ⊕ R) (e : L × R) : ℝ :=
  match z with
  | Sum.inl _ => g (x (Sum.inl e.1)) (x (Sum.inr e.2)) * w e
  | Sum.inr _ => g (x (Sum.inr e.2)) (x (Sum.inl e.1)) * w e

/-- In the residual instance with available pairs `A`, vertex `z` proposes along `e`:
`e` is an available pair at `z` maximizing `z`'s own prospective gain, ties resolved in favour
of the earliest pair of the common total order given by the injective key `ord`
(smaller key = earlier). -/
def Proposes {L R : Type*} (g : ℝ → ℝ → ℝ) (A : Finset (L × R)) (w : L × R → ℝ)
    (x : Ranks L R) (ord : L × R → ℕ) (z : L ⊕ R) (e : L × R) : Prop :=
  e ∈ A ∧ IsEndpoint z e ∧
    ∀ e' ∈ A, IsEndpoint z e' →
      prospectiveGain g w x z e' < prospectiveGain g w x z e ∨
        (prospectiveGain g w x z e' = prospectiveGain g w x z e ∧ ord e ≤ ord e')

/-- A long proposal cycle: `n ≥ 3` pairwise distinct vertices `z₀, …, z_{n-1}` such that each
`z_i` proposes along the pair joining `z_i` and `z_{i+1 mod n}`. -/
def HasLongProposalCycle {L R : Type*} (g : ℝ → ℝ → ℝ) (A : Finset (L × R))
    (w : L × R → ℝ) (x : Ranks L R) (ord : L × R → ℕ) : Prop :=
  ∃ (n : ℕ) (z : Fin n → L ⊕ R), 3 ≤ n ∧ Function.Injective z ∧
    ∀ i : Fin n, ∃ e : L × R, Joins (z i) (z (finRotate n i)) e ∧ Proposes g A w x ord (z i) e

/-- `g` is long-cycle-free on the sampled domain: no finite weighted bipartite residual
instance (finite sides, any set `A` of available pairs, nonnegative weights), no assignment of
ranks in `[0,1)` and no common total tie order produce a long proposal cycle. -/
def LongCycleFree (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] (A : Finset (L × R)) (w : L × R → ℝ),
    (∀ e, 0 ≤ w e) → ∀ (x : Ranks L R) (ord : L × R → ℕ), Function.Injective ord →
      ¬ HasLongProposalCycle g A w x ord

end HarmonicRanking.Main.Supplement
