import Mathlib
import Definitions.Def_CascadeCC_Model

namespace CascadeCC

variable {J : ℕ}

/-- The state of the Cascade Correction policy at the beginning of a period: the remaining inventory
y_t and the correction δ^v_t (Najafi, Duenyas, Jasin, Uichanco, Multi-product Dynamic Pricing with Limited Inventories under a Cascade Click Model, SSRN abstract_id=3362921, (16), p.24, and Definition 2, p.25). -/
structure CCState (J : ℕ) where
  /-- The remaining inventory. -/
  inv : Fin J → ℕ
  /-- The correction δ^v_t. -/
  corr : Fin J → ℝ

/-- The corrected expected purchase rates v̂_t = v^D − δ^v_t, Definition 2 (i), p.25, with v^D_j = σ_j(a) a_j
(SSRN abstract_id=3362921). -/
noncomputable def hatPurchase (M : Instance J) (a δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  purchase M a j - δ j

/-- The arrival rates σ̂ induced by expected purchase rates v̂: σ̂_1 = λ, σ̂_{j+1} = ζ_j (σ̂_j − v̂_j).

**Formalization Note** This recursion is the system σ̂_{2:J} = A⁻¹ M⁻¹ v̂_{1:J−1} + A⁻¹ c of (15), p.24, and
Definition 2 (i), p.25, solved row by row, with no matrices (the row j of (15) reads
−v_j ζ_j = σ_{j+1} − ζ_j σ_j). The index is a natural number, 0-based; values past `J` are 0 and unused. -/
noncomputable def hatArrival (M : Instance J) (v : Fin J → ℝ) : ℕ → ℝ
  | 0 => M.lam
  | j + 1 => if h : j < J then M.zeta ⟨j, h⟩ * (hatArrival M v j - v ⟨j, h⟩) else 0

/-- The ideal rates α̂_tj = v̂_tj / σ̂_tj, Definition 2 (ii), p.25 (SSRN abstract_id=3362921); for the first
product σ̂_t1 = λ.

**Formalization Note** At σ̂_tj = 0, Lean's `x / 0 = 0` gives α̂_tj = 0, the turn-off, which is the
applied rate there in any reading. -/
noncomputable def hatRate (M : Instance J) (a δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  hatPurchase M a δ j / hatArrival M (hatPurchase M a δ) j

open scoped Classical in
/-- The applied rates, Definition 2 (iii), p.25 (SSRN abstract_id=3362921): α̂_tj if the remaining inventory
of `j` is positive and α̂_tj ∈ Ω_α, and otherwise the turn-off, rate 0.

**Formalization Note** Rate 0 is p̄_j. The test is on [0, u], which covers both forms of Ω_α: for
Ω_α = (0, u], α̂_tj = 0 falls to the "otherwise" branch, which is the same rate. -/
noncomputable def appliedRate (M : Instance J) (a : Fin J → ℝ) (s : CCState J) (j : Fin J) : ℝ :=
  if 0 < s.inv j ∧ hatRate M a s.corr j ∈ Set.Icc 0 M.u then hatRate M a s.corr j else 0

open scoped Classical in
/-- One update of the state, on outcome `o` in the period with `t` earlier periods, of `N`: the inventory
falls by one for a sold product (Definition 2 (iv), p.25), and
δ^v_{t+1} = δ^v_t + ∆_t / (N − t) in 1-based periods ((16), p.24, SSRN abstract_id=3362921), where
∆_tj = D_tj − σ_j(α_t) α_tj is taken at the applied rates α_t.

**Formalization Note** With `t` 0-based the weight is 1 / (N − t − 1), in real subtraction. For the last
period it is 1 / 0 = 0, and that value is never read, since no period follows. The natural-number
`s.inv j - 1` does not truncate on any path of positive probability, since the applied rate of a sold-out
product is 0. -/
noncomputable def ccStep (M : Instance J) (N : ℕ) (a : Fin J → ℝ) (t : ℕ) (s : CCState J)
    (o : Option (Fin J)) : CCState J where
  inv := fun j => if o = some j then s.inv j - 1 else s.inv j
  corr := fun j => s.corr j +
    ((if o = some j then (1 : ℝ) else 0) - purchase M (appliedRate M a s) j) / ((N : ℝ) - t - 1)

/-- The fold of `ccStep` along a list of outcomes, oldest first, the head being the period with `t` earlier
periods. -/
noncomputable def ccFold (M : Instance J) (N : ℕ) (a : Fin J → ℝ) :
    ℕ → CCState J → List (Option (Fin J)) → CCState J
  | _, s, [] => s
  | t, s, o :: h => ccFold M N a (t + 1) (ccStep M N a t s o) h

/-- The state after a history `h`, for horizon `N` and initial inventory `Y`: y_1 = Y, δ^v_1 = 0, then
`ccStep` along `h`. Here `a` is a^D. -/
noncomputable def ccState (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (h : List (Option (Fin J))) : CCState J :=
  ccFold M N a 0 ⟨Y, 0⟩ h

/-- The Cascade Correction policy, Definition 2, p.25 (SSRN abstract_id=3362921), for horizon `N`, initial
inventory `Y` and stationary rates `a`. -/
noncomputable def ccPolicy (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) : RatePolicy J :=
  fun h => appliedRate M a (ccState M N Y a h)

/-- The expected total revenue V^{k,CC} of the Cascade Correction policy (SSRN abstract_id=3362921, p.22). -/
noncomputable def ccValue (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) : ℝ :=
  policyValue M N (ccPolicy M N Y a)

end CascadeCC
