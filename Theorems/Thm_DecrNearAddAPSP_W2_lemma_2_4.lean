import Mathlib
import Definitions.Def_DecrNearAddAPSP_W2_Graphs
import Definitions.Def_DecrNearAddAPSP_W2_MonoES

namespace DecrNearAddAPSP.W2

/-- **Lemma 2.4** ([HKN15], p. 8). Let `H_0, H_1, …` be any sequence of weighted graphs on `Fin n`
with positive weights (edges may be deleted, inserted, made heavier or lighter), `s` a root and `τ`
a depth, and let `ℓ_t` be the levels of the monotone ES-tree of `H` rooted at `s` maintained up to
distance `τ`. Then (1) `ℓ_0(v) = δ_{H_0}(s, v)` for every `v` with `δ_{H_0}(s, v) ≤ τ`;
(2) `δ_{H_t}(s, v) ≤ ℓ_t(v)` for all `t, v`; (3) `ℓ_t(v) ≤ ℓ_{t+1}(v)`; (4) whenever
`ℓ_t(v) < ℓ_{t+1}(v) ≤ τ`, `ℓ_{t+1}(v) = min_{x ∈ N_{t+1}(v)} {ℓ_{t+1}(x) + w_{H_{t+1}}(x, v)}`. -/
theorem lemma_2_4 {n : ℕ} (H : ℕ → WGraph (Fin n)) (s : Fin n) (τ : ℕ)
    (hpos : ∀ t, (H t).PosWeights) :
    (∀ v, (H 0).dist s v ≤ (τ : ℕ∞) →
      monoLevels (fun t => (H t).toD) s τ 0 v = (H 0).dist s v) ∧
    (∀ t v, (H t).dist s v ≤ monoLevels (fun t => (H t).toD) s τ t v) ∧
    (∀ t v, monoLevels (fun t => (H t).toD) s τ t v ≤
      monoLevels (fun t => (H t).toD) s τ (t + 1) v) ∧
    (∀ t v, monoLevels (fun t => (H t).toD) s τ t v <
        monoLevels (fun t => (H t).toD) s τ (t + 1) v →
      monoLevels (fun t => (H t).toD) s τ (t + 1) v ≤ (τ : ℕ∞) →
      monoLevels (fun t => (H t).toD) s τ (t + 1) v =
        ⨅ x ∈ (H (t + 1)).adj.neighborSet v,
          (monoLevels (fun t => (H t).toD) s τ (t + 1) x + ((H (t + 1)).wt s(x, v) : ℕ∞))) := by sorry

end DecrNearAddAPSP.W2

