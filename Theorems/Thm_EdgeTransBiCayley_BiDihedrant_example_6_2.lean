import Mathlib
import Definitions.Def_EdgeTransBiCayley_BiDihedrant_Gamma
open Pointwise

namespace EdgeTransBiCayley.BiDihedrant

theorem example_6_2 (n lam k : ℕ) [NeZero n] (h : Ex62Hyp n lam k) :
    (gammaData n lam k).graph.Connected ∧
    (gammaS n lam k).card = 2 * k ∧
    (∀ v, (gammaData n lam k).graph.degree v = 2 * k) ∧
    ((cParam lam (k - 1) : ZMod n) = 0 ∧ (dParam lam (k - 1) : ZMod n) = 0) ∧
    (∀ i ∈ Finset.range k,
      (1 + (lam : ZMod n) * (dParam lam i : ZMod n)) = (cParam lam ((i + 1) % k) : ZMod n)) ∧
    (∃ α : MulAut (DihedralGroup n),
      α (DihedralGroup.r (1 : ZMod n)) = DihedralGroup.r (lam : ZMod n) ∧
      α (DihedralGroup.sr (0 : ZMod n)) = DihedralGroup.sr (1 : ZMod n) ∧
      (gammaS n lam k).image α = DihedralGroup.sr (0 : ZMod n) • gammaS n lam k ∧
      (∃ φ ∈ normRH (gammaData n lam k), ∀ v, φ v = sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) v) ∧
      sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inl (1 : DihedralGroup n)) = .inl (1 : DihedralGroup n) ∧
      ∀ i ∈ Finset.range k,
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.r (cParam lam i : ZMod n))) =
            .inr (DihedralGroup.sr (dParam lam i : ZMod n)) ∧
        sigmaPerm α (DihedralGroup.sr (0 : ZMod n)) (.inr (DihedralGroup.sr (dParam lam i : ZMod n))) =
            .inr (DihedralGroup.r (cParam lam ((i + 1) % k) : ZMod n))) ∧
    IsEdgeTransitiveOn (gammaData n lam k).graph (normRH (gammaData n lam k)) := by sorry

end EdgeTransBiCayley.BiDihedrant

