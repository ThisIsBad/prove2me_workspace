import Mathlib
import Definitions.Def_ParetoDDO_Setting

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ParetoDDO

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- **Definition 3.1** (rate function; arXiv:2010.06606v4, p.19). `I : S × cl Θ → [0, ∞]` is a rate
function if `I(s, θ)` is lower semicontinuous in `s` throughout `S × cl Θ`, i.e. `s ↦ I(s, θ)` is
lower semicontinuous on `S` for every `θ ∈ cl Θ`.

**Formalization Note** `I` is a function on `ℝ^d × ℝ^d`; only its values on `S × cl Θ` matter. -/
def IsRateFunction (S Θ : Set (Vec d)) (I : Vec d → Vec d → ℝ≥0∞) : Prop :=
  ∀ θ ∈ closure Θ, LowerSemicontinuousOn (fun s => I s θ) S

/-- The interior of `D` relative to `S` (in the subspace topology of `S`): the points `s ∈ S` with an
open `U ∋ s` such that `U ∩ S ⊆ D` (arXiv:2010.06606v4, §3.1, p.19). -/
def relInterior (S D : Set (Vec d)) : Set (Vec d) :=
  {s | s ∈ S ∧ ∃ U : Set (Vec d), IsOpen U ∧ s ∈ U ∧ U ∩ S ⊆ D}

/-- **Definition 3.2** (large deviation principle; arXiv:2010.06606v4, p.19). The statistic `Ŝ` with
state space `S` satisfies an LDP with rate function `I` if, for all `θ ∈ Θ` and Borel `D ⊆ S`,
`−inf_{s ∈ int D} I(s, θ) ≤ liminf_T (1/T) log P_θ[Ŝ_T ∈ D]` (3.1a) and
`limsup_T (1/T) log P_θ[Ŝ_T ∈ D] ≤ −inf_{s ∈ cl D} I(s, θ)` (3.1b).

**Formalization Note** `int D` and `cl D` are taken in the subspace topology of `S` (§3.1 works in
"the subspace topology on S induced by the Euclidean topology"); `cl D` in `S` is `closure D ∩ S`.
Logarithms are `ENNReal.log` into `[−∞, ∞]` (`log 0 = −∞`) and infima are in `[0, ∞]`
(the empty infimum is `+∞`). The middle inequality `liminf ≤ limsup` of (3.1) always holds. -/
def IsLDP (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d))
    (I : Vec d → Vec d → ℝ≥0∞) : Prop :=
  ∀ θ ∈ Θ, ∀ D : Set (Vec d), MeasurableSet D → D ⊆ S →
    -(((⨅ s ∈ relInterior S D, I s θ : ℝ≥0∞)) : EReal) ≤
        liminf (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P θ (Ŝ T ⁻¹' D))) atTop ∧
      limsup (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P θ (Ŝ T ⁻¹' D))) atTop ≤
        -(((⨅ s ∈ closure D ∩ S, I s θ : ℝ≥0∞)) : EReal)

/-- A **good** rate function (arXiv:2010.06606v4, p.20): `{s ∈ S : I(s, θ) ≤ r}` is compact for every
`r ≥ 0` and `θ ∈ Θ`. -/
def IsGoodRateFunction (S Θ : Set (Vec d)) (I : Vec d → Vec d → ℝ≥0∞) : Prop :=
  ∀ θ ∈ Θ, ∀ ρ : ℝ≥0, IsCompact {s | s ∈ S ∧ I s θ ≤ ρ}

/-- **Definition 3.3** (regular rate function; arXiv:2010.06606v4, pp.19–20). A rate function `I` is
regular if
(i) (radial monotonicity in `θ`) `cl{θ ∈ Θ : I(s, θ) < ρ} = {θ ∈ cl Θ : I(s, θ) ≤ ρ}` for all
`s ∈ S∞ = {S∞(θ) : θ ∈ Θ}` and `ρ > 0`;
(ii) (continuity) `I` is continuous on `S × Θ`;
(iii) (level-compactness) `{(s, θ) ∈ S × cl Θ : I(s, θ) ≤ ρ}` is compact for every `ρ ≥ 0`.

**Formalization Note** The radius `ρ` of (i) and (iii) is a bound variable (the paper writes `r`); it
is not the risk-aversion parameter. Continuity in (ii) is as a `[0, ∞]`-valued map. -/
structure IsRegularRateFunction (S Θ : Set (Vec d)) (Sinf : Vec d → Vec d)
    (I : Vec d → Vec d → ℝ≥0∞) : Prop where
  /-- `I` is a rate function (Definition 3.1). -/
  isRateFunction : IsRateFunction S Θ I
  /-- (i) Radial monotonicity in `θ`. -/
  radial : ∀ s ∈ Sinf '' Θ, ∀ ρ : ℝ≥0, 0 < ρ →
    closure {θ | θ ∈ Θ ∧ I s θ < ρ} = {θ | θ ∈ closure Θ ∧ I s θ ≤ ρ}
  /-- (ii) Continuity on `S × Θ`. -/
  continuousOn : ContinuousOn (fun p : Vec d × Vec d => I p.1 p.2) (S ×ˢ Θ)
  /-- (iii) Level-compactness on `S × cl Θ`. -/
  levelCompact : ∀ ρ : ℝ≥0,
    IsCompact {p : Vec d × Vec d | p ∈ S ×ˢ closure Θ ∧ I p.1 p.2 ≤ ρ}

end ParetoDDO
