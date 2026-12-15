import Mathlib

set_option autoImplicit false

namespace IPEComm1531.Main

/-- Bit strings of length `n`, with XOR as addition (§2, p.5). -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- The field `F_q`, `q = 2^24` (§3, p.7). -/
abbrev F := GaloisField 2 24

noncomputable instance fieldFintype : Fintype F := Fintype.ofFinite F

/-- A fixed ordered `F₂`-basis `(γ₁, …, γ₂₄)` of `F_q` (§2, p.5). -/
noncomputable def fieldBasis : Module.Basis (Fin 24) (ZMod 2) F :=
  Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 (n := 24) (by decide))

/-- `r_j = q^{(j+2)/2}/4 = 2^{12 j + 22}` (§3, p.7, `q = 2^24`). -/
def radius (j : ℕ) : ℕ := 2 ^ (12 * j + 22)

/-- `δ r_j` with `δ = 2^{-9}`; exact since `2^9 ∣ r_j`. -/
def slack (j : ℕ) : ℕ := radius j / 512

/-- Hamming weight `|x|`. -/
def weight {n : ℕ} (x : Bits n) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

/-- Hamming distance `|x ⊕ y|`. -/
def distance {n : ℕ} (x y : Bits n) : ℕ := weight (x + y)

/-- Density `|X|/2^n` of a set of `n`-bit strings. -/
noncomputable def density {n : ℕ} (X : Finset (Bits n)) : ℝ := (X.card : ℝ) / (2 : ℝ) ^ n

def bitBool (b : ZMod 2) : Bool := decide (b ≠ 0)
def boolBit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A bit string as the list of its bits, in index order. -/
def bitList {n : ℕ} (x : Bits n) : List Bool := (List.finRange n).map fun i => bitBool (x i)

/-- The 24 coefficient bits of a field element in the fixed basis (§2, p.5). -/
noncomputable def encodeField (a : F) : List Bool := bitList fun i => fieldBasis.repr a i

/-- The field element with the given 24 coefficient bits. -/
noncomputable def decodeField (a : Bits 24) : F := ∑ i, a i • fieldBasis i

/-- Value of a bit string read as a binary number, most significant bit first. -/
def bitsNat {n : ℕ} (x : Bits n) : ℕ :=
  ∑ i : Fin n, if x i = 0 then 0 else 2 ^ (n - 1 - i.val)

/-- The `n`-bit binary expansion of `a` (most significant bit first). -/
def bitsOfNat (n a : ℕ) : Bits n := fun i => boolBit (a.testBit (n - 1 - i.val))

/-- Bits `off, off+1, …, off+r-1` of a Boolean input string (zero beyond its end). -/
def slice {n : ℕ} (r off : ℕ) (x : Fin n → Bool) : Bits r :=
  fun i => if h : off + i.val < n then boolBit (x ⟨off + i.val, h⟩) else 0

/-- Uniform density `|A||B|/2^{2n}` of a rectangle `A × B` of `n`-bit input pairs (§2, p.6). -/
noncomputable def rectangleDensity {n : ℕ} (A B : Finset (Fin n → Bool)) : ℝ :=
  (A.card : ℝ) * B.card / (2 : ℝ) ^ (2 * n)

/-- `A × B` is monochromatic for `f`: `f` takes one value (0 or 1) on all of it (§2, p.6). -/
def Monochromatic {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (A B : Finset (Fin n → Bool)) : Prop :=
  ∃ color : Bool, ∀ x ∈ A, ∀ y ∈ B, f x y = color

/-- The largest tower level `j` with `2 r_j ≤ n` (§3, p.7); `0` if there is none. -/
def level (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter fun j => 2 * radius j ≤ n).sup id

end IPEComm1531.Main
