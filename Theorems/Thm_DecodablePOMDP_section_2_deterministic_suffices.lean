import Mathlib
import Definitions.Def_DecodablePOMDP_Value

namespace DecodablePOMDP

/-- **§2, p.6 — randomised and deterministic policies have the same optimal value, and it is
attained.** For every valid POMDP with a nonempty action set, some deterministic history policy
`σ` has `V^σ_P = V*_P` (the supremum over history-dependent randomised policies), and every
deterministic policy has value at most `V*_P`; so `V*_P` is a maximum over deterministic policies.

Dobson, Jog, Shiu (preprint, sha256 c1256cbe…3584b), §2, p.6: "Since the state, action,
observation alphabets and the horizon-length are finite, the supremum is attainable, i.e., there
exists an optimal policy π∗ such that V∗P = V^{π∗}_P. … Fixing the seed yields a deterministic
policy, and thus a randomised policy is a mixture of deterministic policies. From this, it readily
follows that optimal value of the POMDP with randomised policies is the same as that with
deterministic policies." -/
theorem section_2_deterministic_suffices {S A O : Type} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq A] [Nonempty A] (P : POMDP S A O) (hP : P.IsValid) :
    (∃ σ : DetPolicyFn A O, value P (toRand σ) = optValue P) ∧
    ∀ σ : DetPolicyFn A O, value P (toRand σ) ≤ optValue P := by sorry

end DecodablePOMDP

