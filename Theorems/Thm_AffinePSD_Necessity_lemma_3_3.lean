import Mathlib
import Definitions.Def_AffinePSD_Necessity_Cone

namespace AffinePSD.Necessity

/-- Lemma 3.3 (arXiv:0910.0137v3, §3, p. 16). Let `ψ : ℝ_+ × S_d^+ → S_d^+` be any map with
`ψ(0,u) = u` satisfying the `ψ`-parts of Lemma 3.2 (i)–(iii): the semiflow property (3.2), order
preservation (3.3), joint continuity on `ℝ_+ × S_d^+` and analyticity of `u ↦ ψ(t,u)` on `S_d^{++}`.
Then `ψ(t,u) ∈ S_d^{++}` for all `(t,u) ∈ ℝ_+ × S_d^{++}`.

**Formalization Note.** `ψ` is a function on `ℝ × M_d`, constrained only at `t ≥ 0` and PSD `u`.
Analyticity on `S_d^{++}` is analyticity of `y ↦ ψ(t, sym y)` on the open set `{y : sym y ∈ S_d^{++}}`
of `M_d`. No process appears. -/
theorem lemma_3_3 {d : ℕ} (ψ : ℝ → Mat d → Mat d)
    (hmaps : ∀ t : ℝ, 0 ≤ t → ∀ u : Mat d, PSD u → PSD (ψ t u))
    (h0 : ∀ u : Mat d, PSD u → ψ 0 u = u)
    (hflow : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ u : Mat d, PSD u → ψ (t + s) u = ψ s (ψ t u))
    (hmono : ∀ t : ℝ, 0 ≤ t → ∀ u v : Mat d, PSD u → PSD v → PSD (u - v) →
      PSD (ψ t u - ψ t v))
    (hcont : ContinuousOn (fun q : ℝ × Mat d => ψ q.1 q.2) (Set.Ici 0 ×ˢ {u | PSD u}))
    (hanal : ∀ t : ℝ, 0 ≤ t → AnalyticOnNhd ℝ (fun y => ψ t (sym y)) {y | PD (sym y)}) :
    ∀ t : ℝ, 0 ≤ t → ∀ u : Mat d, PD u → PD (ψ t u) := by sorry

end AffinePSD.Necessity

