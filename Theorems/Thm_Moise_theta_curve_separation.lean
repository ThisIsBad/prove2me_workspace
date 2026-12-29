import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic

namespace Moise

theorem theta_curve_separation
    (α₁ α₂ α₃ : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (h₁ : Continuous α₁) (h₂ : Continuous α₂) (h₃ : Continuous α₃)
    (hinj₁ : Function.Injective α₁) (hinj₂ : Function.Injective α₂) (hinj₃ : Function.Injective α₃)
    (h0₁₂ : α₁ ⟨0, by norm_num⟩ = α₂ ⟨0, by norm_num⟩)
    (h0₂₃ : α₂ ⟨0, by norm_num⟩ = α₃ ⟨0, by norm_num⟩)
    (h1₁₂ : α₁ ⟨1, by norm_num⟩ = α₂ ⟨1, by norm_num⟩)
    (h1₂₃ : α₂ ⟨1, by norm_num⟩ = α₃ ⟨1, by norm_num⟩)
    (hdisj₁₂ : Disjoint (α₁ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₂ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩))
    (hdisj₂₃ : Disjoint (α₂ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₃ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩))
    (hdisj₁₃ : Disjoint (α₁ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)
      (α₃ '' Set.Ioo ⟨0, by norm_num⟩ ⟨1, by norm_num⟩)) :
    ∃ U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen U₃ ∧
      _root_.IsConnected U₁ ∧ _root_.IsConnected U₂ ∧ _root_.IsConnected U₃ ∧
      Disjoint U₁ U₂ ∧ Disjoint U₂ U₃ ∧ Disjoint U₁ U₃ ∧
      U₁ ∪ U₂ ∪ U₃ = (Set.range α₁ ∪ Set.range α₂ ∪ Set.range α₃)ᶜ := by sorry

end Moise

