import Mathlib
import Definitions.Def_RandAssort_Model
import Definitions.Def_RandAssort_RevenueVectors

namespace RandAssort

/-- **Proof of Theorem 1**, second display, e-companion p.ec9 of Z. Wang, H. Peura,
W. Wiesemann, *Randomized Assortment Optimization*, Operations Research (2024),
doi:10.1287/opre.2022.0129 (corrected: lower semicontinuity added):

`max_{p ∈ Δ(𝒮)} R⋆(p) = max_{p ∈ Δ(𝒮)} min_{R ∈ conv ℛ} p⊤R = min_{R ∈ conv ℛ} max_{p ∈ Δ(𝒮)} p⊤R
= min_{R ∈ conv ℛ} max_{S ∈ 𝒮} R_S`.

For a valid instance in which `u ↦ R(S, u)` is lower semicontinuous on `𝒰` for every `S ∈ 𝒮`:

1. `R⋆_rand(𝒰) = max_{p ∈ Δ(𝒮)} R⋆(p)` is attained by some `p ∈ Δ(𝒮)`;
2. `R⋆_rand(𝒰)` is the attained minimum over `R ∈ conv ℛ` of `max_{p ∈ Δ(𝒮)} p⊤R`
   (strong duality);
3. `R⋆_rand(𝒰)` is the attained minimum over `R ∈ conv ℛ` of `max_{S ∈ 𝒮} R_S`.

(The first identity of the display, `R⋆(p) = min_{R ∈ conv ℛ} p⊤R`, is e-companion eq. (5).)

**Formalization Note** `R⋆_rand(𝒰)` is the real supremum `⨆ p ∈ Δ(𝒮), R⋆(p)`
(`Instance.Rrand`); the inner maxima are real suprema over the simplex and over the finite family
`𝒮`. `IsGreatest`/`IsLeast` state that the values are attained. Without the lower semicontinuity
hypothesis the minimum over `conv ℛ` need not be attained. -/
theorem theorem_1_strong_duality {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (I : Instance n E) (hI : I.IsValid)
    (hlsc : ∀ S ∈ I.S, LowerSemicontinuousOn (fun u => I.R S u) I.U) :
    IsGreatest (Set.range fun p : stdSimplex ℝ I.S => I.RstarP p) I.Rrand ∧
    IsLeast ((fun R : I.S → ℝ => ⨆ p : stdSimplex ℝ I.S, ∑ S : I.S, (p : I.S → ℝ) S * R S) ''
      convexHull ℝ I.revSet) I.Rrand ∧
    IsLeast ((fun R : I.S → ℝ => ⨆ S : I.S, R S) '' convexHull ℝ I.revSet) I.Rrand := by sorry

end RandAssort

