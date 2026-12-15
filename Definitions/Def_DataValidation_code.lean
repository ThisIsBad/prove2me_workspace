import Definitions.Def_DataValidation_Instance
import Definitions.Def_BinaryNat_Encoding

set_option autoImplicit false

namespace DataValidation

namespace Instance

/-- The edges of an instance as a list, in lexicographic order. -/
def edgeList (I : Instance) : List (Fin I.n × Fin I.n) :=
  ((List.finRange I.n).product (List.finRange I.n)).filter (· ∈ I.E)

/-- The six numbers written for an edge: its endpoints, `w_e`, `τ_e`, and `p_e` as numerator and
denominator in lowest terms. -/
def edgeNumbers (I : Instance) (e : Fin I.n × Fin I.n) : List ℕ :=
  [e.1.val, e.2.val, I.w e, I.τ e, (I.p e).num.natAbs, (I.p e).den]

end Instance

/-- The **binary string code** of a pair `(I, B)` of an instance and a threshold: `n`, `T`, `B` and
the list of six numbers for each edge, every number in binary (`NPBinary`).

**Formalization Note.** The paper fixes no code. Numbers are in binary because strong NP-hardness is
about instances whose numbers are small compared with a code in which they could be large; in a unary
code the bound would be empty. The code is injective on valid instances. -/
def code (I : Instance) (B : ℕ) : List Bool :=
  NPBinary.encodeNat I.n ++ NPBinary.encodeNat I.T ++ NPBinary.encodeNat B ++
    NPBinary.encodeList (I.edgeList.flatMap I.edgeNumbers)

end DataValidation
