import Mathlib
import Definitions.Def_ScalarMultiRisk_StandingAssumptions
import Definitions.Def_ScalarMultiRisk_priceSetStar
import Definitions.Def_ScalarMultiRisk_TimeConsistent
import Definitions.Def_ScalarMultiRisk_ApiStep
import Definitions.Def_ScalarMultiRisk_betaStep
import Definitions.Def_ScalarMultiRisk_QStar
import Definitions.Def_ScalarMultiRisk_condExpNonneg
import Definitions.Def_ScalarMultiRisk_IsSupermartingaleE

open MeasureTheory Pointwise

namespace ScalarMultiRisk

/-- **Theorem 4.15 (corrected: item 4 for all `ℚ ∈ 𝒬^e(S)`).** arXiv:1807.10694v5, Theorem 4.15,
pp.24–25. Fix `S ∈ 𝒮*` with
`π^S_t(0) = 0` for all times. The following are equivalent:
(1) `(π^S_t)` is time consistent;
(2) `π^S_t(X) = π^S_t(−π^S_s(X)e₁)` for all `t < s` and `X ∈ L∞(ℝ^d)`;
(3) `A^π_t = A^π_{t,s} + A^π_s` for all `t < s`;
(4) `β_t(ℚ,S) = β^S_{t,s}(ℚ) + 𝔼^ℚ[β_s(ℚ,S) | F_t]` for all `t < s` and `ℚ ∈ 𝒬^e(S)`;
(5) for all `ℚ ∈ Q*(S)` and `X ∈ L∞(ℝ^d)`, `V^ℚ_t(X) := π^S_t(X) + β_t(ℚ,S)` is a
`ℚ`-supermartingale.
In each case `π^S_t(X) = ess sup_{ℚ ∈ Q*(S)} (−β_t(ℚ,S) − 𝔼^ℚ[S_T^T X | F_t])` for all `X` and
all times `t`.

**Formalization Note.** "Convex" is not a hypothesis: Proposition 4.6(3) proves it. In (2),
`π^S_s(X)` is a.s. finite for `S ∈ 𝒮*` (Prop 4.7), so it is formed from its real part. In (4) all
terms are `≥ 0`, so the `EReal` sum has no `⊥ + ⊤`. Since the five conditions are equivalent,
the representation is stated as a consequence of (1).

The paper prints (4) for `ℚ ∈ Q*(S)` only. That version does not imply (1): take `d = 1`, `S ≡ 1`,
`K_t = [0, ∞)`, `T = 2`, four equally likely points, `F₁ = {ab | cd}`, `ρ₂(X) = −X`,
`ρ₀ = −𝔼_ℙ`, and `ρ₁` the worst case over `ℙ(a | ab) ∈ [1/2, 3/4]`, `ℙ(c | cd) = 1/2`. Then
`Q*(S) = {ℙ}`, all penalties of `ℙ` vanish, so the printed (4) holds, but `X = 1_b` and
`Y = (1_a + 1_b)/4` have `ρ₁(X) = ρ₁(Y)` and `ρ₀(X) < ρ₀(Y)`. The theorem the paper cites,
Föllmer–Penner Theorem 4.5(3), quantifies over all equivalent measures; here that is `𝒬^e(S)`. -/
theorem theorem_4_15 {Ω : Type*} [MeasurableSpace Ω] {T d : ℕ} [NeZero d]
    (A : Market Ω T d) (ρ : Fin (T + 1) → (Ω → Fin d → ℝ) → Ω → ℝ)
    (hρ : StandingAssumptions A ρ)
    {S : Fin (T + 1) → Ω → Fin d → ℝ} (hS : S ∈ priceSetStar A ρ)
    (hnorm : ∀ t, piS A ρ S t 0 =ᵐ[A.P] 0) :
    List.TFAE [
      TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t),
      ∀ t s : Fin (T + 1), t < s → ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        piS A ρ S t X =ᵐ[A.P]
          piS A ρ S t fun ω => (-(piS A ρ S s X ω).toReal) • QKPSDP.e1 d,
      ∀ t s : Fin (T + 1), t < s → Api A ρ S t = ApiStep A ρ S t s + Api A ρ S s,
      ∀ t s : Fin (T + 1), t < s → ∀ Q ∈ Qe A S,
        beta A ρ t Q S =ᵐ[A.P] fun ω =>
          betaStep A ρ S t s Q ω + condExpNonneg A.toFilteredSpace Q t (beta A ρ s Q S) ω,
      ∀ Q ∈ QStar A ρ S, ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        IsSupermartingaleE A.toFilteredSpace Q
          fun t ω => piS A ρ S t X ω + beta A ρ t Q S ω] ∧
    (TimeConsistent A.toFilteredSpace (fun t => piS A ρ S t) →
      ∀ t, ∀ X ∈ LinftyFull A.toFilteredSpace (Fin.last T),
        CondConvexRisk.Representation.IsEssSup A.P
          (fun Q : QStar A ρ S => dualTerm A ρ S t Q.1 (payoff (S (Fin.last T)) X))
          (piS A ρ S t X)) := by sorry

end ScalarMultiRisk

