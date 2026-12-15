import Mathlib
import Definitions.Def_TTIDecodePTAS_Code

/-!
# Shifted dissections, lines, line segments, portals, buffers and `r`-light errors

Gu, Wang, Kubica, arXiv:2606.18145, Section III (pp. 5–6, footnote 2), Definition 2 (p. 6),
buffers (pp. 10–11), `t(ℓ, e)` (p. 13), and "plaquettes adjacent to the boundary of any shifted
square" (p. 15).

**Formalization Note.**
* Dissection (p. 5). The side length is `L = s₀ · 2^{i₀}` (the paper takes `L` and `s₀` powers of
  two; the definitions only need `L/s₀ = 2^{i₀}`). A shift `(a, b, c, d)` (`0 ≤ a, b < 2^{i₀}`,
  `0 ≤ c, d < s₀`) translates the dissection by `(a s₀ + c, b s₀ + d)`. Level-`i` squares have
  side `L/2^i = s₀ · 2^{i₀ - i}`; the level-`i` square `(i, kx, ky)` (`kx, ky < 2^i`) occupies
  relative coordinates `[kx·L/2^i, (kx+1)·L/2^i] × [ky·L/2^i, (ky+1)·L/2^i]`.
* A line segment of level `i ≥ 1` is a side of a level-`i` square: `⟨vert, i, kx, ky⟩`. A vertical
  segment lies on the vertical line through relative `x = kx·L/2^i` and runs from relative
  `y = ky·L/2^i` up by `L/2^i`; a horizontal one lies on the horizontal line through relative
  `y = ky·L/2^i` and runs from relative `x = kx·L/2^i` to the right. Its level is `i`. The level-`0`
  square (the whole torus) has no sides.
* Portals (p. 6). On a side of length `ℓ`: if `ℓ < 2m'`, every vertex; otherwise the two corners,
  the `m'` equally spaced vertices `⌊kℓ/(m'−1)⌋` (`k < m'`), the vertices one away from all of
  these, and the vertices two away from the corners. Portals of a segment are all qubits on these
  vertices. With this choice a portal of a square is a portal of one of its four subsquares.
* Buffer (pp. 10–11): `B_T` = interior of `T` and its perpendicular translations by up to `w`
  units (`w = 2` in general, `w = 1` allowed for the toric code).
* Lines (p. 5): the vertical lines `x = c + j s₀` and horizontal lines `y = d + j s₀`,
  `j < 2^{i₀}`; they do not depend on `(a, b)`.
-/

namespace TTIDecodePTAS

open Finset

variable {L : ℕ}

/-- A shift `(a, b, c, d)` of the dissection. -/
structure Shift where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

/-- The shift is in range: `0 ≤ a, b < 2^{i₀} = L/s₀`, `0 ≤ c, d < s₀`. -/
def Shift.Valid (s0 i0 : ℕ) (D : Shift) : Prop :=
  D.a < 2 ^ i0 ∧ D.b < 2 ^ i0 ∧ D.c < s0 ∧ D.d < s0

/-- The translation vector `(a s₀ + c, b s₀ + d)` of the shifted dissection. -/
def origin (s0 : ℕ) (D : Shift) : Site L :=
  (((D.a * s0 + D.c : ℕ) : ZMod L), ((D.b * s0 + D.d : ℕ) : ZMod L))

/-- Side length `L/2^i = s₀ · 2^{i₀ - i}` of a level-`i` square. -/
def sideLen (s0 i0 i : ℕ) : ℕ := s0 * 2 ^ (i0 - i)

/-- A line segment: orientation, level `i`, and the two indices `kx, ky < 2^i` (see the module
note). -/
structure Seg where
  vert : Bool
  lev : ℕ
  kx : ℕ
  ky : ℕ
  deriving DecidableEq

/-- `T` is a line segment of the dissection with maximal level `i₀`. -/
def Seg.Valid (i0 : ℕ) (T : Seg) : Prop :=
  1 ≤ T.lev ∧ T.lev ≤ i0 ∧ T.kx < 2 ^ T.lev ∧ T.ky < 2 ^ T.lev

/-- The vertex at position `t ∈ [0, L/2^i]` along the segment `T` of the shifted dissection. -/
def segPt (s0 i0 : ℕ) (D : Shift) (T : Seg) (t : ℕ) : Site L :=
  if T.vert then
    ((origin s0 D).1 + ((T.kx * sideLen s0 i0 T.lev : ℕ) : ZMod L),
      (origin s0 D).2 + ((T.ky * sideLen s0 i0 T.lev + t : ℕ) : ZMod L))
  else
    ((origin s0 D).1 + ((T.kx * sideLen s0 i0 T.lev + t : ℕ) : ZMod L),
      (origin s0 D).2 + ((T.ky * sideLen s0 i0 T.lev : ℕ) : ZMod L))

/-- The vertices of the (closed) segment `T`. -/
def segVerts (s0 i0 : ℕ) (D : Shift) (T : Seg) : Finset (Site L) :=
  (range (sideLen s0 i0 T.lev + 1)).image (segPt s0 i0 D T)

/-- The interior of `T`: its vertices without the two endpoints. -/
def segInterior (s0 i0 : ℕ) (D : Shift) (T : Seg) : Finset (Site L) :=
  (Ioo 0 (sideLen s0 i0 T.lev)).image (segPt s0 i0 D T)

/-- Positions of the portal vertices on a side of length `ℓ` with portal parameter `m'`. -/
def portalPos (m' ℓ : ℕ) : Finset ℕ :=
  if ℓ < 2 * m' then range (ℓ + 1)
  else
    let B : Finset ℕ := insert 0 (insert ℓ ((range m').image (fun k => k * ℓ / (m' - 1))))
    ((B ∪ B.image (· + 1) ∪ B.image (· - 1)) ∪ {2, ℓ - 2}).filter (· ≤ ℓ)

/-- The portal vertices `P_T` of the segment `T` (the portals are all qubits on them). -/
def portalVerts (s0 i0 : ℕ) (D : Shift) (m' : ℕ) (T : Seg) : Finset (Site L) :=
  (portalPos m' (sideLen s0 i0 T.lev)).image (segPt s0 i0 D T)

/-- The portal parameter `m = (3m' − 2)q`: a bound on the number of portals on the interior of a
segment. -/
def portalBound (q m' : ℕ) : ℕ := (3 * m' - 2) * q

/-- The buffer `B_T`: the interior of `T` together with its perpendicular translations by up to `w`
units. -/
noncomputable def buffer (w s0 i0 : ℕ) (D : Shift) (T : Seg) : Finset (Site L) :=
  ((segInterior s0 i0 D T) ×ˢ (Icc (-(w : ℤ)) (w : ℤ))).image (fun x =>
    if T.vert then (x.1.1 + ((x.2 : ℤ) : ZMod L), x.1.2) else (x.1.1, x.1.2 + ((x.2 : ℤ) : ZMod L)))

/-- A square `(i, kx, ky)` of the dissection (`i ≤ i₀`, `kx, ky < 2^i`). -/
structure Sq where
  lev : ℕ
  kx : ℕ
  ky : ℕ
  deriving DecidableEq

/-- The four sides of a square of level `≥ 1`: left, right, bottom, top. -/
def Sq.sides (S : Sq) : Finset Seg :=
  {⟨true, S.lev, S.kx, S.ky⟩, ⟨true, S.lev, (S.kx + 1) % 2 ^ S.lev, S.ky⟩,
    ⟨false, S.lev, S.kx, S.ky⟩, ⟨false, S.lev, S.kx, (S.ky + 1) % 2 ^ S.lev⟩}

/-- The four level-`(i+1)` subsquares of a level-`i` square. -/
def Sq.sub (S : Sq) (δx δy : Fin 2) : Sq :=
  ⟨S.lev + 1, 2 * S.kx + δx, 2 * S.ky + δy⟩

/-- The boundary `∂S` (vertices on the sides); empty for the level-`0` square. -/
def sqBoundary (s0 i0 : ℕ) (D : Shift) (S : Sq) : Finset (Site L) :=
  if S.lev = 0 then ∅ else S.sides.biUnion (segVerts s0 i0 D)

/-- The portal vertices `P_S` of a square (union over its sides); empty for the level-`0` square. -/
def sqPortals (s0 i0 : ℕ) (D : Shift) (m' : ℕ) (S : Sq) : Finset (Site L) :=
  if S.lev = 0 then ∅ else S.sides.biUnion (portalVerts s0 i0 D m')

/-- The interior vertices of a square; all vertices for the level-`0` square. -/
def sqInterior [NeZero L] (s0 i0 : ℕ) (D : Shift) (S : Sq) : Finset (Site L) :=
  if S.lev = 0 then univ
  else ((Ioo 0 (sideLen s0 i0 S.lev)) ×ˢ (Ioo 0 (sideLen s0 i0 S.lev))).image (fun st =>
    ((origin s0 D).1 + ((S.kx * sideLen s0 i0 S.lev + st.1 : ℕ) : ZMod L),
      (origin s0 D).2 + ((S.ky * sideLen s0 i0 S.lev + st.2 : ℕ) : ZMod L)))

/-- The plaquettes inside a square (named by their lower-left vertices); all plaquettes for the
level-`0` square. -/
def sqPlaquettes (s0 i0 : ℕ) (D : Shift) (S : Sq) : Finset (Site L) :=
  ((range (sideLen s0 i0 S.lev)) ×ˢ (range (sideLen s0 i0 S.lev))).image (fun st =>
    ((origin s0 D).1 + ((S.kx * sideLen s0 i0 S.lev + st.1 : ℕ) : ZMod L),
      (origin s0 D).2 + ((S.ky * sideLen s0 i0 S.lev + st.2 : ℕ) : ZMod L)))

/-- **Definition 2** (`r`-light). The error's support on every line segment `T` lies in the portals
`P_T`, and its weight on the interior of `T` is at most `r`. -/
def IsRLight [NeZero L] {q : ℕ} (s0 i0 : ℕ) (D : Shift) (m' r : ℕ) (e : Err L q) : Prop :=
  ∀ T : Seg, T.Valid i0 →
    (∀ i : Qubit L q, e i ≠ 0 → i.1 ∈ segVerts s0 i0 D T → i.1 ∈ portalVerts s0 i0 D m' T) ∧
    weight (restrictTo (segInterior s0 i0 D T) e) ≤ r

/-- The line `ℓ`: the vertical line `x = c + j s₀` (`vert = true`) or the horizontal line
`y = d + j s₀`. -/
def lineVerts [NeZero L] (s0 c d : ℕ) (vert : Bool) (j : ℕ) : Finset (Site L) :=
  univ.filter (fun v =>
    if vert then v.1 = ((c + j * s0 : ℕ) : ZMod L) else v.2 = ((d + j * s0 : ℕ) : ZMod L))

/-- `t(ℓ, e) = |supp e ∩ ℓ|` (p. 13). -/
def tLine [NeZero L] {q : ℕ} (s0 c d : ℕ) (vert : Bool) (j : ℕ) (e : Err L q) : ℕ :=
  weight (restrictTo (lineVerts s0 c d vert j) e)

/-- The vertex lies on one of the lines `x ≡ c` or `y ≡ d (mod s₀)`. -/
def OnLines (s0 c d : ℕ) (v : Site L) : Prop :=
  (v.1 - ((c : ℕ) : ZMod L)).val % s0 = 0 ∨ (v.2 - ((d : ℕ) : ZMod L)).val % s0 = 0

/-- The syndrome has no excitation on a plaquette adjacent to the boundary of a shifted square,
i.e. on a plaquette with a corner on a line (p. 15). Depends on `(c, d)` only. -/
def ClearOfLines (C : TTICode) (s0 c d : ℕ) (σ : Gen C L → ZMod 2) : Prop :=
  ∀ g : Gen C L, σ g ≠ 0 → ∀ dx dy : Fin 2, ¬ OnLines s0 c d (corner g.2 dx dy)

end TTIDecodePTAS
