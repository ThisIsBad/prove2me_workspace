import Mathlib
import Definitions.Def_ReLUSynth_Boolean_Calibrated

namespace ReLUSynth.Boolean

/-- Lemma 4.7 (p. 22). (1) For every legal candidate with cap four, some query block has no input
edge from its coordinates carrying an occurrence outside the query-baseline family, so each such
edge carries an actual value `F2^{i'} + 2w`, `i'` the level of the occurrence. (2) Fixing every
coordinate outside a block to zero, the target restricts to `g(y) = 1 ⟺ ∑_i ∑_γ 2^i y_{i,γ} ≥ Q`.
(3) The origin and all unit vectors lose; the all-ones vector and every one- or two-coordinate
deletion win. (4) Every query coordinate is essential. (5) Neither `g` nor any restriction of `g`
fixing up to two coordinates to zero or one coordinate to one is an affine function plus a scalar
multiple of one ReLU of an affine function. -/
theorem lemma_4_7 (c : CalibData) (hc : c.Valid) :
    (∀ N : Net (Coord c) (Occ c), N.Permitted InventoryRule.atMostOnce 4 →
      ∃ b : Fin c.J, ∀ (i : Fin c.r) (γ : Fin 3) (v : Fin (N.h + 1)) (o : Occ c),
        N.occ (.inEdge (.query b i γ) v) = some o →
          ∃ (b' : Fin c.J) (i' : Fin c.r) (γ' : Fin 3) (k : Fin 2),
            o = .base (.query b' i' γ') k ∧ c.inv o = (c.F : ℚ) * 2 ^ i'.val + 2 * c.w) ∧
    (∀ (b : Fin c.J) (y : Fin c.r × Fin 3 → Bool),
      c.target (c.blockEmbed b y) = queryTarget c.r y) ∧
    queryTarget c.r (fun _ => false) = false ∧
    (∀ p : Fin c.r × Fin 3, queryTarget c.r (fun p' => decide (p' = p)) = false) ∧
    (∀ S : Finset (Fin c.r × Fin 3), S.card ≤ 2 →
      queryTarget c.r (fun p => decide (p ∉ S)) = true) ∧
    (∀ p : Fin c.r × Fin 3, ∃ y : Fin c.r × Fin 3 → Bool,
      queryTarget c.r (Function.update y p false) ≠ queryTarget c.r (Function.update y p true)) ∧
    (∀ fix : Fin c.r × Fin 3 → Option Bool,
      (((∀ p, fix p ≠ some true) ∧ (Finset.univ.filter (fun p => fix p ≠ none)).card ≤ 2) ∨
        (∃ p₀, fix p₀ = some true ∧ ∀ p, p ≠ p₀ → fix p = none)) →
      ¬ ∃ (c₀ a s : ℝ) (ℓ v : Fin c.r × Fin 3 → ℝ), ∀ y : Fin c.r × Fin 3 → Bool,
        (∀ p bit, fix p = some bit → y p = bit) →
          bitR (queryTarget c.r y) =
            c₀ + ∑ p, ℓ p * bitR (y p) + a * Net.relu (s + ∑ p, v p * bitR (y p))) := by sorry

end ReLUSynth.Boolean

