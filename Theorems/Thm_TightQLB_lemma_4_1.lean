import Mathlib
import Definitions.Def_TightQLB_Recording
open QAlgorithms

namespace TightQLB

/-- **Lemma 4.1 (Identities for the removal operators)**, p.22 (PDF p.25).

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…).

"Let x, z ∈ {0,1}^n and let Φ ∈ F. Then (i) Σ_w b_w† b_w = D; (ii) b_z b_z† − b_z† b_z = I − (2/N) D;
(iii) Σ_w ‖(b_w² 𝒳_x − 𝒳_x b_w²)Φ‖² = (4/N) ⟨Φ, (D − n_x)Φ⟩."

**Formalization Note.** (i) and (ii) are stated applied to an arbitrary `Φ ∈ F`, which is the
operator identity. In (iii) the right side is the real part of `⟨Φ, (D − n_x)Φ⟩` (the form is real,
`D − n_x` being a sum of projections). `H` is an arbitrary finite type; `n ≥ 1` is not needed. -/
theorem lemma_4_1 {n : ℕ} {H : Type} [Fintype H] (x z : Qubits n) (Φ : Fn n H) :
    (∑ w, bOpAdj w (bOp w Φ) = Dop Φ) ∧
    (bOp z (bOpAdj z Φ) - bOpAdj z (bOp z Φ) = Φ - (2 / (2 : ℝ) ^ n) • Dop Φ) ∧
    (∑ w, nsq (bOp w (bOp w (mulX x Φ)) - mulX x (bOp w (bOp w Φ))) =
      4 / (2 : ℝ) ^ n * (ip Φ (Dop Φ - numOp x Φ)).re) := by sorry

end TightQLB

