import Mathlib
import Definitions.Def_QAdvFew_PoQOracle_Negligible
import Definitions.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.Def_QiOPoQ_InCBQP
import Definitions.Def_QiOPoQ_encCirc
import Definitions.Def_QiOPoQ_NUPPT

set_option autoImplicit false

namespace QiOPoQ

open QAdvFew.PoQOracle QAlgorithms.Complexity

variable {G : GateSet}

/-- `Pr[A(1^λ, Obf(1^λ, C)) = 1]`, over the coins of `Obf` and of `A`. -/
noncomputable def obfAcc (Obf : UPPT) (A : NUPPT) (n : ℕ) (C : Circ G) : ℝ :=
  Obf.expect (pair (unary n) (encCirc C)) fun s => A.acc n s


/-- **Definition 3.2 (Quantum iO), against classical adversaries.** arXiv:2609.40289,
Definition 3.2, p.14: "For every two (not necessarily uniformly generated) polynomial-size circuit
families {C_{0,λ}} and {C_{1,λ}} in C such that for every λ ∈ N, shape(C_{0,λ}) = shape(C_{1,λ})
and ∥C_{0,λ} − C_{1,λ}∥⋄ ≤ negl(λ), and every (non-uniform) polynomial-time adversary A,
|Pr[A(1^λ, Obf(1^λ, C_{0,λ})) = 1] − Pr[A(1^λ, Obf(1^λ, C_{1,λ})) = 1]| ≤ negl(λ). Depending on
whether we quantify A over all PPT or QPT algorithms, Obf is secure against classical or quantum
adversaries."

The families are arbitrary functions of `λ` in C_BQP (so polynomial-size); the adversaries are
non-uniform classical PPT (`NUPPT`); `μ` is chosen after the families and the adversary. -/
def IsQiOClassical (G : GateSet) (Obf : UPPT) : Prop :=
  ∀ C0 C1 : ℕ → Circ G, InCBQP C0 → InCBQP C1 → (∀ n, shape (C0 n) = shape (C1 n)) →
    (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ n, circDist (C0 n) (C1 n) ≤ μ n) →
    ∀ A : NUPPT, ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ n,
      |obfAcc Obf A n (C0 n) - obfAcc Obf A n (C1 n)| ≤ μ n

end QiOPoQ
