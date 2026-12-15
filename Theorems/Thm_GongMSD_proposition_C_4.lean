import Mathlib
import Definitions.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Proposition C.4** (arXiv:2608.09727v1, pp. 75-76). Let `G ∈ F_q^{m×n}` (`q = 2^s`) be an
X-generator matrix with `k` logical qudits, `E|u⟩ = |Σ_a u_a g_a⟩`, and model the faulty twirled
`U_7^β[g_i]` as `U_7^β[g_i]` followed by an arbitrary `Z`-type error `Z^{e_i}[g_i]`. Then for every
`β` and every error pattern `e`: (1) `E · Π_i (Z^{e_i}[g_i] U_7^β[g_i]) = (⊗_i Z^{e_i} U_7^β) · E`, so
the `m`-qudit circuit on `|+⟩^{⊗m}` produces, under `E`, the state of the traditional protocol on the
encoded `|+⟩^{⊗k}` (which `E|+⟩^{⊗m}` is: `Σ_{u ∈ F^k} |ū⟩`); (2) for every stabilizer row
`a ≥ k`, `E† X(g_a) E = X(e_a)`, so measuring qudit `a` in the `X` basis measures the X stabilizer
`X(g_a)`; consequently qudits `1,…,k` carry the output of the traditional protocol. -/
theorem proposition_C_4 (s : ℕ) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) (β : BinField s) (e : Fin n → BinField s) :
    let col : Fin n → Fin m → BinField s := fun i a => G a i
    encodeIso G * (List.ofFn fun i => zCol (e i) (col i) * u7Col β (col i)).prod =
        transversalDiag (fun i γ => sgn (tr (e i * γ)) * sgn (tr (β * γ ^ 7))) * encodeIso G ∧
      encodeIso G *ᵥ (fun _ => (1 : ℂ)) =
        (∑ u : Fin m → BinField s, if (∀ a : Fin m, k ≤ a.val → u a = 0) then codeState G k u else 0) ∧
      ∀ a : Fin m, k ≤ a.val →
        (encodeIso G)ᴴ * quditX (G a) * encodeIso G = quditX (Pi.single a 1) := by sorry

end GongMSD

