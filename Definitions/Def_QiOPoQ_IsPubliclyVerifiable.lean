import Mathlib
import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.Def_QiOPoQ_pair

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms.Complexity QAdvFew.PoQOracle

/-- **Definition 3.4 (Publicly verifiable Proof of Quantumness).** arXiv:2609.40289,
Definition 3.4, p.15: "Π = (Challenge, Prove, Verify), is publicly verifiable if there is a
deterministic classical polynomial-time algorithm PublicVerify such that, for every r, every
honestly generated chall = Challenge(1^λ; r), and every response resp,
Verify(1^λ, r, chall, resp) = PublicVerify(1^λ, chall, resp)." -/
def IsPubliclyVerifiable (ℓ : Polynomial ℕ) (chal : ℕ → Str → Str)
    (verify : ℕ → Str → Str → Str → Bool) : Prop :=
  ∃ pv : ℕ → Str → Str → Bool,
    (∃ g : Str → Str, PolyTimeComputable g ∧
      ∀ n (c s : Str), g (tup [unary n, c, s]) = bitStr (pv n c s)) ∧
    ∀ n (r s : Str), r.length = ℓ.eval n → verify n r (chal n r) s = pv n (chal n r) s

end QiOPoQ
