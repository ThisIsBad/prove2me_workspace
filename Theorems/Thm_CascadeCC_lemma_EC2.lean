import Mathlib
import Definitions.Def_CascadeCC_Analysis

namespace CascadeCC

variable {J : ℕ}

/-- Lemma EC.2, p.ec10 (SSRN abstract_id=3362921), one inductive step, with the inventory in its general form:
if α_s = α̂_s and y_s = ŷ_s for all s ≤ t − 1, where ŷ_sj = Y_j − (s − 1) v^D_j − (N − s + 1) δ^v_sj, and
‖δ^v_t‖_∞ < φ̂ = φ/2, then α_t = α̂_t and y_t = ŷ_t; moreover α̂_t lies in (0, u) and y_t > 0.

**Formalization Note** Here `h` is the history before period t, so t − 1 = `h.length`, t ≤ N, and its
prefixes `h.take s` are the histories before the earlier periods. The formula for ŷ is the general form of
(EC.36), to which it reduces when Y = N v^D; the printed "WLOG v^D_j = y_j" is not a reduction. Two premises
spell out what the page leaves implicit about the earlier periods: α̂_s is defined (`hdef`), and a sale in
the history has stock to sell (`hsale`), which holds on every path of positive probability. -/
theorem lemma_EC2 (M : Instance J) (T : ℕ) (hT : 0 < T) (y : Fin J → ℝ) (hy : ∀ j, 0 ≤ y j)
    (a : Fin J → ℝ) (ha : IsStationaryOptimal M T y a) (hlam : 0 < M.lam)
    (hau : ∀ j, a j ∈ Set.Ioo 0 M.u) (φ : ℝ) (hφ : IsAdmissible M a φ)
    (k : ℝ) (hk : 1 ≤ k) (N : ℕ) (Y : Fin J → ℕ) (hN : (N : ℝ) = k * T)
    (hY : ∀ j, (Y j : ℝ) = k * y j) (h : List (Option (Fin J))) (hlen : h.length < N)
    (hprev : ∀ s < h.length,
      ccPolicy M N Y a (h.take s) = hatRate M a (ccState M N Y a (h.take s)).corr ∧
        ∀ j, ((ccState M N Y a (h.take s)).inv j : ℝ) =
          (Y j : ℝ) - (s : ℝ) * purchase M a j -
            ((N : ℝ) - s) * (ccState M N Y a (h.take s)).corr j)
    (hdef : ∀ s < h.length, ∀ j : Fin J,
      hatArrival M (hatPurchase M a (ccState M N Y a (h.take s)).corr) j ≠ 0)
    (hsale : ∀ s < h.length, ∀ j : Fin J, h[s]? = some (some j) →
      0 < (ccState M N Y a (h.take s)).inv j)
    (hδ : ‖(ccState M N Y a h).corr‖ < φ / 2) :
    (∀ j, hatRate M a (ccState M N Y a h).corr j ∈ Set.Ioo 0 M.u) ∧
      ccPolicy M N Y a h = hatRate M a (ccState M N Y a h).corr ∧
      (∀ j, 0 < (ccState M N Y a h).inv j) ∧
      ∀ j, ((ccState M N Y a h).inv j : ℝ) =
        (Y j : ℝ) - (h.length : ℝ) * purchase M a j -
          ((N : ℝ) - h.length) * (ccState M N Y a h).corr j := by sorry

end CascadeCC

