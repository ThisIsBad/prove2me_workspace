import Mathlib
import Definitions.Def_QAlgorithms_ClassicalStringComputability
import Definitions.Def_QiOPoQ_Circ

set_option autoImplicit false

namespace QiOPoQ

open QAlgorithms.Complexity

variable {G : GateSet}

/-- The code of a gate occurrence: the gate index, then its wires, each in unary (`encNat`). -/
def encGate {W : ℕ} (g : Σ i : Fin G.k, Fin (G.arity i) ↪ Fin W) : Str :=
  encNat g.1.val ++ (List.ofFn fun j => encNat (g.2 j).val).flatten

/-- **The classical description of a circuit** (p.13: "quantum circuits as being specified by a
classical description"): `n_in`, `n_anc`, `n_out`, the output wires, the gate count, then each
gate occurrence. **Formalization Note.** Every field is a self-delimiting `encNat` code and the
number of wires of a gate is determined by its index, so `encCirc` is injective; the length is
polynomial in the gate count and width, as p.13 requires of a description. -/
def encCirc (C : Circ G) : Str :=
  encNat C.nin ++ encNat C.nanc ++ encNat C.out.length ++
    (C.out.map fun w => encNat w.val).flatten ++ encNat C.gates.length ++
    (C.gates.map encGate).flatten

open Classical in
/-- Decoding of circuit descriptions: `some C` when `s = encCirc C`, `none` when `s` describes
no circuit over `G`. -/
noncomputable def decCirc (G : GateSet) (s : Str) : Option (Circ G) :=
  if h : ∃ C : Circ G, encCirc C = s then some h.choose else none

end QiOPoQ
