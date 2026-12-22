import Mathlib
import Definitions.Def_AdDataSharing_Base_Model

namespace AdDataSharing.Base

/-- Lemma 3 (p. 25): if ADX1 is open and full cross-targeting is an equilibrium, every
equilibrium in which at least one advertiser contracts with ADX1 has both advertisers on ADX1.
Corrected: stated off the knife edge where (No Leave) or (No Leave & Snipe) holds with equality;
there an asymmetric equilibrium with the same payoffs exists. -/
theorem lemma_3 (P : Params) (hP : P.Standing) (hk : NoKnifeEdge P)
    (hfull : ∃ σ₀ : Plan × Plan, IsSPE P true σ₀ ∧ σ₀.1.ex = .adx1 ∧ σ₀.2.ex = .adx1)
    (σ : Plan × Plan) (hσ : IsSPE P true σ) (hone : σ.1.ex = .adx1 ∨ σ.2.ex = .adx1) :
    σ.1.ex = .adx1 ∧ σ.2.ex = .adx1 := by sorry

end AdDataSharing.Base

