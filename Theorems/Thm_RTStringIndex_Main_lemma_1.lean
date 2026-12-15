import Mathlib
import Definitions.Def_RTStringIndex_Main_PST
import Definitions.Def_RTStringIndex_Main_Machine

set_option autoImplicit false

open DynConnWC

namespace RTStringIndex.Main

/-- **Lemma 1.** Kucherov, Nekrich, STOC 2027 submission #1543 (October 2026), p.7. "For a
centroid path h and an integer k, we can retrieve the k-th symbol on the label of h in time O(1)."
p.7: "label(h) = T[i_h + f_1 .. i_h + f_2 − 1], where the suffix stored in leaf(h) is T[i_h..],
f_1 = strdepth(parent(head(h))), and f_2 = strdepth(tail(h))".

**Formalization Note.** Memory layout: the symbols of `T$` are stored in the array starting at
cell `base` (`symCode`: letter `a` as `a + 1`, `$` as `0`), and the record of `h` at cell `rec`
holds `i_h` (the `0`-based start of the suffix of `leaf(h)`, a leaf below `tail(h)`) and, at
`rec + 1`, `strdepth(parent(head(h)))`. One program `Q` and one constant `C` serve every text,
every admissible PST state, every path and every `k` with `1 ≤ k ≤ |label(h)|`: started on the
input words `base, rec, k`, it halts within `C` steps on every tape, having written exactly the
code of the `k`-th symbol of `label(h)`. The program's own work cells are below `C`, so the layout
starts at or above `C`; all stored values fit in a `W`-bit word. -/
theorem lemma_1 :
    ∃ (Q : Program) (C : ℕ),
      ∀ (T : List ℕ) (τ : ℝ) (Big : Set (List Chr)) (D : Finset CPath) (lev : CPath → ℕ),
        Admissible (sufSet T) τ Big D lev →
        ∀ h ∈ D, ∀ ih : ℕ, ih ≤ T.length → h.2 <+: term (T.drop ih) →
        ∀ k : ℕ, 1 ≤ k → k ≤ (pathLabel h).length →
        ∀ (W : ℕ) (mem : ℕ → BitVec W) (base rec : ℕ),
          C ≤ base → C ≤ rec → base + T.length + 1 < 2 ^ W → rec + 2 < 2 ^ W →
          (∀ a ∈ T, a + 1 < 2 ^ W) →
          (∀ (j : ℕ) (hj : j < (term T).length),
            mem (base + j) = BitVec.ofNat W (symCode ((term T)[j]'hj))) →
          mem rec = BitVec.ofNat W ih →
          mem (rec + 1) = BitVec.ofNat W (topDepth h) →
          ∀ ω : ℕ → Fin (2 ^ W), ∃ t ≤ C,
            Halted Q (confFrom W Q mem [base, rec, k] ω t) ∧
            ∃ hk : k - 1 < (pathLabel h).length,
              (confFrom W Q mem [base, rec, k] ω t).output =
                [symCode ((pathLabel h)[k - 1]'hk)] := by sorry

end RTStringIndex.Main

