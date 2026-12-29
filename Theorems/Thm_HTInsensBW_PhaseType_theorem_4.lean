import Mathlib
import Definitions.Def_HTInsensBW_PhaseType_Model

namespace HTInsensBW.PhaseType

/-- **Theorem 4, p. 25 — bounds on flow counts (heavy-traffic insensitivity).**
(Wang, Maguluri, Srikant, Ying, Heavy-traffic insensitive bounds for weighted proportionally fair bandwidth sharing policies, arXiv:1808.02120v2, p. 25, Theorem 4.)
Consider a bandwidth-sharing network with class-`D` phase-type file sizes, Poisson arrivals at
rates `λ^(ε) = (1 - ε) λ^(0)` where `λ^(0)` critically loads the set `L_s` of `L_s` links, and the
weighted proportionally fair policy with weights `κ_1, …, κ_R`. Let `N̄^(ε)` be distributed as the
stationary distribution of the flow-count process. Then, as `ε → 0+`,
`L_s min_r κ_r / ε + o(1/ε) ≤ E[Σ_r κ_r N̄^(ε)_r] ≤ L_s max_r κ_r / ε + o(1/ε)`.

**Formalization Note** The standing hypotheses of §2 and §6 are explicit: `H` has 0/1 entries and full row rank
(p. 5); every route uses at least one link and every capacity is positive (implicit on p. 5 and in
(31): without them the allocation problem (2)–(4) has no optimum); `κ_r > 0` and `λ^(0)_r > 0`
(pp. 5, 7); `λ^(0)` is on the boundary of the capacity region, encoded as (7)–(8):
`Σ_{r : ℓ ∈ r} ρ^(0)_r ≤ C_ℓ` for all links with at least one link critical (`L_s ≠ ∅`); and `x` is
the weighted proportionally fair allocation (2)–(4), as a function of the route totals. The class
`D` (p. 22) is carried by the fields of `PhaseTypeD`.
`o(1/ε)` is the `ε`–`δ` statement: for every `δ > 0` there is `ε_1 > 0` (depending only on `δ` and
the network) such that for all `0 < ε < ε_1` and every stationary distribution `π`,
`(L_s κ_min - δ)/ε ≤ E_π[Σ_r κ_r N_r] ≤ (L_s κ_max + δ)/ε`, and the expectation is finite.
"the stationary distribution" is read as every stationary distribution; existence is Lemma 7. The
flow-count process is the phase-level CTMC (58)–(60), with zero diagonal rates. -/
theorem theorem_4 {L R : ℕ} (N : BWNetwork L R)
    (hH01 : ∀ ℓ r, N.H ℓ r = 0 ∨ N.H ℓ r = 1) (hrank : N.H.rank = L)
    (hroute : ∀ r, ∃ ℓ, N.H ℓ r = 1) (hC : ∀ ℓ, 0 < N.C ℓ)
    (hκ : ∀ r, 0 < N.κ r) (hlam0 : ∀ r, 0 < N.lam0 r)
    (hload : ∀ ℓ, ∑ r, N.H ℓ r * routeLoad0 N r ≤ N.C ℓ) (hLs : (critical N).Nonempty)
    (x : (Fin R → ℕ) → Fin R → ℝ) (hx : ∀ m, IsWPFAllocation N m (x m)) :
    ∀ δ : ℝ, 0 < δ → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ε < ε₁ →
      ∀ π : State N → ℝ, IsStationary (rates N x ε) π →
        Summable (fun n => π n * wsum N n) ∧
        (((critical N).card : ℝ) * kappaMin N - δ) / ε ≤ ∑' n, π n * wsum N n ∧
        ∑' n, π n * wsum N n ≤ (((critical N).card : ℝ) * kappaMax N + δ) / ε := by sorry

end HTInsensBW.PhaseType

