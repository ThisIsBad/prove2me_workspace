import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Machine
import Definitions.Def_PrefixMixLearn_Proper_Ledger
import Definitions.Def_PrefixMixLearn_Proper_Unmixing

/-!
# Two-round estimator for balanced two-product mixtures

Supporting definitions for a constructive proof of PrefixMixLearn.Proper.theorem_3_1
(Saravanan, *Proper Agnostic Learning of Two Balanced Product Distributions from
Prefix-Conditional Samples*, Theorem 3.1, p. 4; model Definition 2.1, p. 3).
This estimator and its interfaces are original auxiliary constructions, not
additional claims attributed to the manuscript. All statistical computations
are defined on finite transcripts; their uniform log-cost RAM implementation
and their approximation guarantees are separate theorems.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 1024

open PrefixMixLearn.Proper Finset
namespace TwoPaths
noncomputable section
open scoped Classical
section
variable {a b T M B : ℕ} {α τ η w S : ℝ}

/-! ## Path statistics and view error bounds -/

def cylinder {T : ℕ} (P : Cube T → ℝ) (x : Cube T) (k : ℕ) (y : Cube T) : ℝ :=
  if ∀ i : Fin T, i.val < k → y i=x i then P y / prefMass P x k else 0

variable {β : Type}

def front (h : a+b=T) (x : Fin T → β) (i : Fin a) : β := x ⟨i.val,by omega⟩
def back (h : a+b=T) (x : Fin T → β) (i : Fin b) : β := x ⟨a+i.val,by omega⟩
def stitch (h : a+b=T) (x : Fin a → β) (y : Fin b → β) (i : Fin T) : β :=
  if l : i.val < a then x ⟨i.val,l⟩ else y ⟨i.val-a,by omega⟩
def frequency {Ω : Type} {n : ℕ} (f : Ω → ℝ) (z : Fin n → Ω) := (∑ i, f (z i)) / (n : ℝ)
def gain (p q : ℝ) := if 0 < p then min 1 (q / p) else 0

def along {d : ℕ} (x : Cube d) (r : Fin d → ℝ) (k : ℕ) : ℝ :=
  ∏ i : Fin d, if i.val < k then (if x i then r i else 1 - r i) else 1

def safePath {d : ℕ} (P Q : Cube d → ℝ) (u v : ℝ) (x : Cube d) : Prop :=
  ∀ r : Fin d → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 1 ∧ |r i - condOne Q x i| ≤ u) →
    ∀ k : ℕ, k ≤ d → |along x r k - prefMass Q x k| ≤ v * prefMass P x k

/-- For one view, bound the individual clipped product errors and, for
small total separation, both the weighted-mean and direction errors. -/
def Useful {d : ℕ} (α w S η : ℝ) (ν μ r s : Fin d → ℝ) : Prop :=
  (1-w)*S*α^2 * tv (prodLaw (clipBox α r)) (prodLaw ν) ≤ 2^48 * η ∧
  w*S*α^2 * tv (prodLaw (clipBox α s)) (prodLaw μ) ≤ 2^48 * η ∧
  (S ≤ α/128 →
    (α * l2 (fun i => (1-w)*(r i-ν i)+w*(s i-μ i)) ≤ 2^48 * η ∧
     w*(1-w)*S*α * l2 (fun i => (s i-r i)-(μ i-ν i)) ≤ 2^48 * η))

/-! ## Fixed-width sample array and dyadic statistics -/

abbrev Pool (T M : ℕ) := Fin M → Cube T
abbrev Table (T M : ℕ) := Fin (T+1) → Fin M → Fin M → Fin T → Pool T M
abbrev Data (T M : ℕ) := Pool T M × Table T M

def splice (x y : Cube T) (k : ℕ) : Cube T := fun i => if i.val < k then x i else y i

/-- Law of the full response word, including the supplied prefix. -/
def queryLaw (P : Cube T → ℝ) (X : Pool T M) (k : Fin (T+1)) (u v : Fin M) (i : Fin T) :=
  cylinder P (splice (X u) (X v) k.val) i.val

/-- Two independent-sampling stages: unconditioned paths, then conditional
rows queried at all splices of two of those paths. -/
def jointLaw (P : Cube T → ℝ) (Z : Data T M) : ℝ :=
  (∏ j, P (Z.1 j)) *
  ∏ k, ∏ u, ∏ v, ∏ i, ∏ l, queryLaw P Z.1 k u v i (Z.2 k u v i l)

structure Packet where
  d : ℝ
  e : ℝ
  n : ℝ
  f : ℝ

def ratio (h : ℝ) (z : Packet) := (z.f - h*z.n) / (z.e - h*z.d)

-- Grid rounding of an individual mean, inward at the lower boundary.
-- The grid always contains 1/2, even if α is extremely close to 1/2.
def val (B k : ℕ) := (k : ℝ) / 2^B
def digit (B : ℕ) (α z : ℝ) : ℕ := max ⌈α * 2^B⌉₊ (min (2^B - ⌈α * 2^B⌉₊) ⌊z * 2^B⌋₊)
def roundV {T : ℕ} (B : ℕ) (α : ℝ) (v : Fin T → ℝ) : Fin T → ℕ := fun i => digit B α (v i)
def mesh (B : ℕ) := (1:ℝ) / 2^B

def rounded {T : ℕ} (B : ℕ) (α : ℝ) (p q : Fin T → ℝ) (j : ℕ) : MixCode T :=
  ⟨B,roundV B α p,roundV B α q,min j (2^B)⟩

/-! ## Search slots, conditional estimates, comparison, and validation -/

-- The O(1) slots of a candidate. A grid of all these slots is searched;
-- natural-valued slots are not assumed to satisfy any semantic constraint.
structure Trial (T M : ℕ) where
  pivot : Fin T
  anchors : Fin 3 → Fin M
  left : Bool → Fin M
  right : Bool → Fin M
  weights : Fin 3 → ℕ
  leftLevel : Bool → ℕ
  rightLevel : Bool → ℕ
  center : Bool → ℕ
  mix : ℕ
  solo : Bool
  weak : Bool

variable {T M : ℕ}

/-- Exactly the finite grid searched; no sign or regularity promise on the data. -/
def Allowed (c : Trial T M) := (∀ i, c.weights i < M) ∧ (∀ j, c.leftLevel j < M) ∧
    (∀ j, c.rightLevel j < M) ∧ (∀ j, c.center j < M) ∧ c.mix < M

def heads (i : Fin T) (x : Cube T) : ℝ := if x i then 1 else 0

def selfRow (Z : Data T M) (v : Fin M) (i : Fin T) := Z.2 0 v v i

def ones (Z : Data T M) (v : Fin M) (i : Fin T) := frequency (heads i) (selfRow Z v i)

def known (Z : Data T M) (v : Fin M) := along (Z.1 v) (ones Z v) T

def afterProb (Z : Data T M) (k : Fin T) (u v : Fin M) (i : Fin T) :=
  frequency (heads i) (Z.2 k.succ u v i)

-- Only the coordinates strictly between k and i enter the likelihood.
def afterMass (Z : Data T M) (k : Fin T) (u v : Fin M) (i : Fin T) :=
  ∏ j : Fin T, if k < j ∧ j < i then
    (if Z.1 v j then afterProb Z k u v j else 1-afterProb Z k u v j) else 1

def triple (w p q : Fin 3 → ℝ) : Packet :=
  ⟨∑ j, w j * p j, w 0 * p 0, ∑ j, w j * p j * q j, w 0 * p 0 * q 0⟩

def suffixStats (Z : Data T M) (k : Fin T) (H : Fin 3 → Fin M) (v : Fin M) (w : Fin 3 → ℝ) (i : Fin T) : Packet :=
  triple w (fun j => afterMass Z k (H j) v i) (fun j => afterProb Z k (H j) v i)

def suffixRaw (B : ℕ) (Z : Data T M) (c : Trial T M) (j : Bool) (i : Fin T) :=
  ratio (val B (c.rightLevel j)) (suffixStats Z c.pivot c.anchors (c.right j) (fun l => val B (c.weights l)) i)

def preliminary (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) (j : Bool) (i : Fin T) : ℕ :=
  if i=c.pivot then min (c.center j) (2^B) else digit B α (suffixRaw B Z c j i)

def tailLike (B : ℕ) (k : Fin T) (f : Fin T → ℕ) (x : Cube T) : ℝ :=
  ∏ i, if k ≤ i then (if x i then val B (f i) else 1-val B (f i)) else 1

/-- Compare the product likelihoods on the pivot and subsequent bits. -/
def probe (B : ℕ) (k : Fin T) (p q : Fin T → ℕ) (x : Cube T) : ℝ :=
  if tailLike B k p x < tailLike B k q x then 1 else 0

def testAt (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) :=
  probe B c.pivot (preliminary B α Z c false) (preliminary B α Z c true)

def prefixStats (Z : Data T M) (v : Fin M) (e : Cube T → ℝ) (i : Fin T) : Packet :=
  ⟨1,frequency e (selfRow Z v i),ones Z v i,frequency (fun x => heads i x * e x) (selfRow Z v i)⟩

def prefixRaw (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) (j : Bool) (i : Fin T) :=
  ratio (val B (c.leftLevel j)) (prefixStats Z (c.left j) (testAt B α Z c) i)

def raw (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) (j : Bool) (i : Fin T) :=
  if i<c.pivot then prefixRaw B α Z c j i else
    if i=c.pivot then val B (c.center j) else suffixRaw B Z c j i

-- Use the two coordinates underlying restore. At the end always round
-- inward; that alone suffices to guarantee properness on arbitrary data.
def corrected (weak j : Bool) (α w : ℝ) (r s : Fin T → ℝ) (i : Fin T) : ℝ :=
  let m := clipBox α (fun i => (1-w)*r i+w*s i)
  let v := projBox α m w (fun i => s i-r i)
  if weak then (if j then m i + (1-w)*v i else m i - w*v i)
  else clipBox α (if j then s else r) i

def estimate (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) (j : Bool) : Fin T → ℝ :=
  if c.solo then ones Z (c.left false) else
    corrected c.weak j α (val B c.mix) (raw B α Z c false) (raw B α Z c true)

def candidate (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) :=
  rounded B α (estimate B α Z c false) (estimate B α Z c true) c.mix

def reward (B : ℕ) (Z : Data T M) (c : MixCode T) (i : Fin M) :=
  ⌊gain (known Z i) (mixOfCode c (Z.1 i)) * 2^B⌋₊

/-- Sum of discretized clipped likelihood ratios over the initial pool. -/
def score (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) :=
  ∑ i : Fin M, reward B Z (candidate B α Z c) i

end

/-! ## Scale and machine specification -/

def scale (T : ℕ) (α ε δ : ℚ) : ℕ := T + ⌈1 / α⌉₊ + ⌈1 / ε⌉₊ + bits δ.den + 2
def power (T : ℕ) (α ε δ : ℚ) : ℕ := 256 * bits (scale T α ε δ)

structure Instance where
  T : ℕ
  a : ℚ
  theta : ℚ
  eps : ℚ
  delta : ℚ
  P : Cube T → ℝ
  ht : 1 ≤ T
  ha : 0 < a
  ha' : a < 1/2
  hx : 0 < theta
  hx' : theta ≤ 1
  he : 0 < eps
  he' : eps ≤ 1
  hd : 0 < delta
  hd' : delta < 1
  law : IsLaw P
  pos : FullSupport P

namespace Instance
def input (x : Instance) := learnerInput x.T x.a x.theta x.eps x.delta
def budget (x : Instance) : ℕ := x.T + ⌈1 / x.a⌉₊ + ⌈1 / x.theta⌉₊ + ⌈1 / x.eps⌉₊ +
    ⌈Real.log (1 / (x.delta:ℝ))⌉₊ + encLen x.input + 2
def K (x : Instance) := power x.T x.a x.eps x.delta
def mag (x : Instance) := 2^x.K
def B (x : Instance) := 128*x.K
def M (x : Instance) := x.mag^1024
end Instance

def Wins {T M : ℕ} (B : ℕ) (α : ℝ) (Z : Data T M) (c : Trial T M) : Prop :=
  Allowed c ∧ ∀ v, Allowed v → score B α Z v ≤ score B α Z c

-- Implement the entire statistical experiment, including a coherent
-- data-dependent winner, by a single uniform bounded program.
def Implements (prog : Program) (c : ℕ) : Prop :=
  ∀ x : Instance,
    HaltsWithin prog (condOracle x.P) x.input ((x.budget:ℝ)^c) ∧
    ∃ f : Data x.T x.M → List ℕ,
      (∀ z, 0 < jointLaw x.P z → ∃ y, Wins x.B x.a z y ∧ f z = encMix (candidate x.B x.a z y)) ∧
      OutputsSatisfy prog (condOracle x.P) x.input (fun o => ∃ z, 0 < jointLaw x.P z ∧ o=f z) ∧
      ∀ E, outProb prog (condOracle x.P) x.input E = ∑ z, jointLaw x.P z * if E (f z) then 1 else 0

/-! ## High-signal reconstruction interface -/
variable {a b T M B : ℕ} {α τ η w S : ℝ}

structure Radius (T M B : ℕ) (α τ : ℝ) : Prop where
  Tpos : 1 ≤ T
  more : T < M
  bits : 1 ≤ B
  digits : 2^B < M
  positive : 0 < τ
  tiny : τ ≤ 1/128
  balance : τ ≤ α
  upper : α < 1/2
  short : (T:ℝ)*τ ≤ 1
  cell : mesh B ≤ τ^128

-- High signal assumptions. The strength S refers to the full vector,
-- not to the possibly empty subview on which we call D.2 or D.3.
structure Strong (α τ η w S : ℝ) : Prop where
  hw : 0 < w
  hw' : w < 1
  sep : 0 < S
  cap : S ≤ 1
  lower : τ^2 ≤ η
  small : 2^90 * η ≤ α^2*w*(1-w)*S^2

def closeDigits {d : ℕ} (z : ℝ) (r r' : Fin d → ℝ) := ∀ i, |r' i-r i| ≤ z

def distinguish {n : ℕ} (x y : Fin n → ℝ) (a : Cube n) : ℝ :=
  if prodLaw x a < prodLaw y a then 1 else 0

def measureR (B : ℕ) (Z : Data T M) (k : Fin T) (H : Fin 3 → Fin M)
    (wt : Fin 3 → ℕ) (v : Fin M) (c : ℕ) (i : Fin T) :=
  ratio (val B c) (suffixStats Z k H v (fun j => val B (wt j)) i)

def suffixOK (k : Fin T) (p : k.val+1+b=T) (B : ℕ) (α τ w S η : ℝ)
    (ν μ : Fin b → ℝ) (Z : Data T M) (H : Fin 3 → Fin M) : Prop :=
  ∃ (wt : Fin 3 → ℕ) (v : Bool → Fin M) (c : Bool → ℕ) (r s : Fin b → ℝ),
    (∀ i, wt i < M) ∧ (∀ j, c j < M) ∧ Useful α w S η ν μ r s ∧
    closeDigits (τ^4) r (back p (measureR B Z k H wt (v false) (c false))) ∧
    closeDigits (τ^4) s (back p (measureR B Z k H wt (v true) (c true)))

def measureL (B : ℕ) (Z : Data T M) (v : Fin M) (f : Cube T → ℝ) (l : ℕ) (i : Fin T) :=
  ratio (val B l) (prefixStats Z v f i)

def sufficient (ν μ : Fin b → ℝ) (S : ℝ) (e : Cube b → ℝ) :=
  S ≤ 8192 * (testMean (prodLaw μ) e - testMean (prodLaw ν) e)

def prefixOK (q : a+b=T) (B : ℕ) (α τ w S η : ℝ) (ν μ : Fin a → ℝ)
    (Z : Data T M) (f : Cube T → ℝ) :=
  ∃ (v : Bool → Fin M) (c : Bool → ℕ) (r s : Fin a → ℝ), (∀ j, c j < M) ∧ Useful α w S η ν μ r s ∧
    closeDigits (τ^4) r (front q (measureL B Z (v false) f (c false))) ∧
    closeDigits (τ^4) s (front q (measureL B Z (v true) f (c true)))

/-! ## Simultaneous control of conditional tests and path events -/

def steady {T M : ℕ} (u : ℝ) (F : Finset (Cube T → ℝ)) (R : Cube T → ℝ) (X : Pool T M) :=
  ∀ f ∈ F, |frequency f X - ∑ x, R x * f x| ≤ u

def clean {T M : ℕ} (u : ℝ) (F : Finset (Cube T → ℝ)) (P : Cube T → ℝ) (Z : Data T M) : Prop :=
  steady u F P Z.1 ∧ ∀ k j l i, steady u F (queryLaw P Z.1 k j l i) (Z.2 k j l i)

def payout {T : ℕ} (P : Cube T → ℝ) (c : MixCode T) : Cube T → ℝ :=
  fun x => gain (P x) (mixOfCode c x)

def Observes (B : ℕ) (τ : ℝ) (P : Cube T → ℝ) (F : Finset (Cube T → ℝ)) :=
  (∀ i, heads i ∈ F) ∧
  (∀ k (p q : Fin T → ℕ), (∀ i, p i ≤ 2^B) → (∀ i, q i ≤ 2^B) →
     probe B k p q ∈ F ∧ ∀ i, (fun x => heads i x * probe B k p q x) ∈ F) ∧
  (∀ c : MixCode T, c.prec = B → (∀ i, c.k0 i ≤ 2^B) → (∀ i, c.k1 i ≤ 2^B) → c.j ≤ 2^B →
      payout P c ∈ F) ∧
  (fun x => if ¬safePath P P (τ^256) (τ^64) x then (1:ℝ) else 0) ∈ F

def Hits (P : Cube T → ℝ) (τ : ℝ) (X : Pool T M) (A : Finset (Set (Cube T))) :=
  ∀ G ∈ A, τ^2 ≤ massOf P G → ∃ k, X k ∈ G

abbrev TestPair (T B : ℕ) := (Fin T → Fin (2^B+1)) × (Fin T → Fin (2^B+1))

end
end TwoPaths
