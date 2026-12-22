import Mathlib
import Definitions.Def_WeakMFG_Existence_UHC

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix

namespace WeakMFG.Existence

/-- Theorem 7.5 (Berge's Theorem; Carmona–Lacker, arXiv:1307.1152v2, p. 24): let `E` be a metric
space, `K` a compact metric space and `φ : E × K → ℝ` continuous. Then `γ(x) := max_{y ∈ K} φ(x, y)`
is continuous, and `E ∋ x ↦ argmax_{y ∈ K} φ(x, y) := {y ∈ K : γ(x) = φ(x, y)}` is upper
hemicontinuous and compact-valued.
Formalization Note: `K` nonempty is added (the maximum needs it); `γ` is written as `⨆`, which
is a genuine maximum for compact nonempty `K`. -/
theorem theorem_7_5 {E K : Type*} [MetricSpace E] [MetricSpace K] [CompactSpace K] [Nonempty K]
    (φ : E × K → ℝ) (hφ : Continuous φ) :
    Continuous (fun x => ⨆ y, φ (x, y)) ∧
    ∀ x : E, UHCAt (fun x : E => {y : K | (⨆ y', φ (x, y')) = φ (x, y)}) x ∧
      IsCompact {y : K | (⨆ y', φ (x, y')) = φ (x, y)} := by sorry

end WeakMFG.Existence

