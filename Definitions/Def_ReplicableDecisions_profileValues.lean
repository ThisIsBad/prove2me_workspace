import Mathlib
import Definitions.Def_ReplicableDecisions_Experiment
import Definitions.Def_ReplicableDecisions_boundary

namespace ReplicableDecisions

/-- **The objective of the selector programs,** `max_{P∈P} Pr_{f∼µ}[P ∈ B(f)]`, for one law `µ` on
selectors common to all models. Chen, *Replicable Decisions in Finite Experiments*, STOC 2027
submission (sha256 52d181db…), §2, p.9 (PDF p.11).

**Formalization Note.** A law on the finitely many selectors is a point of `stdSimplex ℝ (ι → Y)`.
The supremum over the finite nonempty `ι` is the printed maximum. -/
noncomputable def worstCase {ι : Type*} {Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (μ : (ι → Y) → ℝ) (B : (ι → Y) → Set ι) : ℝ :=
  ⨆ i, finProb μ {f | i ∈ B f}

/-- **Values of a selector program:** the objective at each selector law supported on `Adm`. Chen,
STOC 2027 submission (sha256 52d181db…), §2, p.9 (PDF p.11).

**Formalization Note.** The profiles are read through `IsLeast` of these sets, so every asserted
value is an attained minimum (the page: "All finite minima are attained"), and an empty set is the
page's `Λ(G) = +∞`. -/
def profileValues {ι : Type*} {Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (Adm : (ι → Y) → Prop) (B : (ι → Y) → Set ι) : Set ℝ :=
  {v | ∃ μ ∈ stdSimplex ℝ (ι → Y), (∀ f, μ f ≠ 0 → Adm f) ∧ v = worstCase μ B}

/-- **Values of the joint profile** `Φ(G) = min_µ max_P Pr_{f∼µ}[P ∈ B_G(f)]`. Chen, STOC 2027
submission (sha256 52d181db…), §2, p.9 (PDF p.11). -/
def phiValues {ι : Type*} {Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (G : SimpleGraph ι) (Γ : ι → Set Y) : Set ℝ :=
  profileValues (fun _ => True) (badSet G Γ)

/-- **Values of `Ψ(G)`:** `max_P Pr[P ∈ ∂_G f]` over laws supported on everywhere-correct selectors.
Chen, STOC 2027 submission (sha256 52d181db…), §2, p.9 (PDF p.11). -/
def psiValues {ι : Type*} {Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (G : SimpleGraph ι) (Γ : ι → Set Y) : Set ℝ :=
  profileValues (EverywhereCorrect Γ) (boundary G)

/-- **Values of `Λ(G)`:** the same objective over laws supported on neighborhood-correct selectors,
(2.1). Chen, STOC 2027 submission (sha256 52d181db…), §2, p.9 (PDF p.11). -/
def lambdaValues {ι : Type*} {Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (G : SimpleGraph ι) (Γ : ι → Set Y) : Set ℝ :=
  profileValues (NeighborhoodCorrect G Γ) (boundary G)

end ReplicableDecisions
