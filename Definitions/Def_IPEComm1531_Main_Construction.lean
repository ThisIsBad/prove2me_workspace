import Mathlib
import Definitions.Def_IPEComm1531_Main_Spaces
import Definitions.Def_IPEComm1531_Main_Extractor
import Definitions.Def_IPEComm1531_Main_Addresses

set_option autoImplicit false

namespace IPEComm1531.Main

/-- `h = dim V_{3δr}`: the number of listed basis functions `f_1, …, f_h` of `V_{3δr}`. -/
def certificateDim (S : Spaces) (j : ℕ) : ℕ := S.size j (3 * slack j)

/-- `ℓ = 2 h log₂ q = 48 h`. -/
def certificateLength (S : Spaces) (j : ℕ) : ℕ := 2 * certificateDim S j * 24

/-- The `a`-th block of 24 bits of a certificate (zero-based). -/
def certBlock (S : Spaces) (j a : ℕ) (c : Bits (certificateLength S j)) : Bits 24 :=
  fun i => if h : a * 24 + i.val < certificateLength S j
    then c ⟨a * 24 + i.val, h⟩ else 0

/-- `a_c = ∑_{i=1}^h c_i f_i` (eq. (3.2), p.8). -/
noncomputable def certA (S : Spaces) (j : ℕ) (c : Bits (certificateLength S j)) :
    Fin (2 * radius j) → F :=
  ∑ a : Fin (certificateDim S j), decodeField (certBlock S j a.val c) • S.row j (3 * slack j) a

/-- `b_c = ∑_{i=1}^h c_{i+h} f_i` (eq. (3.2), p.8). -/
noncomputable def certB (S : Spaces) (j : ℕ) (c : Bits (certificateLength S j)) :
    Fin (2 * radius j) → F :=
  ∑ a : Fin (certificateDim S j),
    decodeField (certBlock S j (a.val + certificateDim S j) c) • S.row j (3 * slack j) a

/-- `Check(x, z, c) = 1{a_c ≠ 0 and p_x · a_c = p_z · b_c}` (eq. (3.4), p.9). -/
def Check (S : Spaces) (p : Prescribed) (j : ℕ) (x z : Bits (radius j))
    (c : Bits (certificateLength S j)) : Prop :=
  certA S j c ≠ 0 ∧ p j x * certA S j c = p j z * certB S j c

/-- Seed length `d` of the extractor used at level `j`. -/
def seedLength (S : Spaces) (E : Extractors) (j : ℕ) : ℕ :=
  E.seedLength (radius j) (certificateLength S j)

/-- `c_σ = Ext(u, σ) ⊕ Ext(v, σ)` (eq. (3.3), p.8). -/
def certificate (S : Spaces) (E : Extractors) (j : ℕ) (u v : Bits (radius j))
    (s : Bits (seedLength S E j)) : Bits (certificateLength S j) :=
  E.eval (radius j) (certificateLength S j) u s + E.eval (radius j) (certificateLength S j) v s

/-- Definition 3.5 (p.9) on `(x, u; y, v) ∈ ({0,1}^r)^4`, `r = r_j`:
`IPE = 1` iff some address `σ ∈ {0,1}^d` has `Check(x, y ⊕ w_σ, c_σ) = 1`. -/
noncomputable def nativeIPE (S : Spaces) (E : Extractors) (p : Prescribed) (j : ℕ)
    (x u y v : Bits (radius j)) : Bool := by
  classical
  exact decide (∃ s : Bits (seedLength S E j),
    Check S p j x (y + address (radius j) (seedLength S E j) s) (certificate S E j u v s))

/-- `IPE_n` on all pairs of `n`-bit strings (§3, p.8): with `r` the largest `r_j` such that
`2 r_j ≤ n`, Alice's first `2r` bits are `(x, u)`, Bob's are `(y, v)`, and the remaining bits
are ignored. Lengths `n < 2 r_0` (no admissible `r_j`) get the constant function `0`. -/
noncomputable def family (S : Spaces) (E : Extractors) (p : Prescribed) (n : ℕ)
    (a b : Fin n → Bool) : Bool :=
  if 2 * radius 0 ≤ n then
    nativeIPE S E p (level n) (slice (radius (level n)) 0 a)
      (slice (radius (level n)) (radius (level n)) a)
      (slice (radius (level n)) 0 b) (slice (radius (level n)) (radius (level n)) b)
  else false

end IPEComm1531.Main
