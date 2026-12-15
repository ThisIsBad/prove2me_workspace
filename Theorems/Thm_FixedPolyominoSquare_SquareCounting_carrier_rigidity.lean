import Definitions.Def_FixedPolyominoSquare_SquareCounting_Carriers

namespace FixedPolyominoSquare.SquareCounting

/-- Chen--Xie, Lemma 7.1, p. 17, for the same coordinates and any finite
Wang inventory; specialize to Wprod and its stated rectangle constant. -/
theorem carrier_rigidity (W : WangSystem) (R : ℕ) (hR : 2 ≤ R) (d : CarrierData W R) :
    ((∀ p : Cell, p ∈ square (Ps W R) → p + (1, 0) ∈ square (Ps W R) →
        p + (2, 0) ∈ square (Ps W R) →
        p ∈ carrier W R d ∨ p + (1, 0) ∈ carrier W R d ∨ p + (2, 0) ∈ carrier W R d) ∧
      (∀ p : Cell, p ∈ square (Ps W R) → p + (0, 1) ∈ square (Ps W R) →
        p + (0, 2) ∈ square (Ps W R) →
        p ∈ carrier W R d ∨ p + (0, 1) ∈ carrier W R d ∨ p + (0, 2) ∈ carrier W R d)) ∧
    (∀ p ∈ square (Ps W R),
      (p.1 = 1 ∨ p.1 = 2 ∨ p.2 = 1 ∨ p.2 = 2 ∨
        ((p.1 < 3 ∨ (Ps W R : ℤ) - 3 ≤ p.1) ∧
          (p.2 < 3 ∨ (Ps W R : ℤ) - 3 ≤ p.2))) → p ∈ carrier W R d) := by sorry

end FixedPolyominoSquare.SquareCounting

