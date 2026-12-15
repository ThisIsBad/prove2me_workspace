import Mathlib
import Definitions.Def_ReplicableDecisions_IsValid
import Definitions.Def_ReplicableDecisions_weakGraph
import Definitions.Def_ReplicableDecisions_forcedDist

open MeasureTheory

namespace ReplicableDecisions

/-- **Proposition 3.4 (A chain obstruction with separate accuracy dependence).** Chen, *Replicable
Decisions in Finite Experiments*, STOC 2027 submission (sha256 52d181db…), Proposition 3.4, p.13
(PDF p.15). Under the assumptions of Lemma 3.3: a path `P₀, …, P_D` in `G_{r_n}` with
`Γ(P₀) ∩ Γ(P_D) = ∅` has `1 ≤ 2(β + ρ) + (8/3)kρ`, `k = ⌈D/2⌉`, (3.3). For two outputs and `ρ > 0`, a
finite `D_{r_n}` has `k_{r_n} ≥ 3(1 − 2β − 2ρ)/(8ρ)`.

**Formalization Note.** A path is a Mathlib `Walk` with `IsPath`, and `D` is its length. "Two outputs"
is `Nat.card Y = 2`, with `y₀ ≠ y₁` naming them. -/
theorem proposition_3_4 {ι : Type*} {Z : Type} {Y : Type*} [Fintype ι]
    [Fintype Z] [Fintype Y] (E : Experiment ι Z) (Γ : ι → Set Y) (hΓ : ∀ i, (Γ i).Nonempty)
    {β ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : (Fin n → Z) → Ω → Y) (hA : IsValid E Γ β ρ μ A) :
    (∀ (a b : ι) (p : (weakGraph E (1 / Real.sqrt (32 * n))).Walk a b), p.IsPath →
        Γ a ∩ Γ b = ∅ →
        1 ≤ 2 * (β + ρ) + 8 / 3 * (⌈(p.length : ℝ) / 2⌉₊ : ℝ) * ρ) ∧
      (Nat.card Y = 2 → 0 < ρ → ∀ y₀ y₁ : Y, y₀ ≠ y₁ → ∀ D : ℕ,
        forcedDist (weakGraph E (1 / Real.sqrt (32 * n))) Γ y₀ y₁ = D →
        3 * (1 - 2 * β - 2 * ρ) / (8 * ρ) ≤ (⌈(D : ℝ) / 2⌉₊ : ℝ)) := by sorry

end ReplicableDecisions

