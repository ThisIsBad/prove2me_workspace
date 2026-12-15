import Mathlib
import Definitions.Def_FixedPolyominoSquare_SquareCounting_WangModel
import Definitions.Def_FixedPolyominoSquare_SquareCounting_RectangularPartitions

namespace FixedPolyominoSquare.SquareCounting

noncomputable section
attribute [local instance] Classical.propDecidable

def sAmp (R : ℕ) : ℕ := 1024 * R ^ 3
def Ks (W : WangSystem) (R : ℕ) : ℕ := 4 * sAmp R * max W.horizontal W.vertical
def Ps (W : WangSystem) (R : ℕ) : ℕ := Ks W R + 4 * W.types + 64
def bStar (W : WangSystem) (R : ℕ) : ℕ := Ps W R - 8

/-- Directions 0,1,2,3 are west,east,south,north. Closed-side labels are zero. -/
abbrev CarrierData (W : WangSystem) (R : ℕ) :=
  {d : (Fin 4 → Bool) × Fin W.types × (Fin 4 → Fin (sAmp R)) //
    ∀ D, d.1 D = false → (d.2.2 D).val = 0}

instance carrierDataFinite (W : WangSystem) (R : ℕ) : Fintype (CarrierData W R) :=
  Fintype.ofFinite _

def opening {W : WangSystem} {R : ℕ} (d : CarrierData W R) : Fin 4 → Bool := d.val.1
def wangType {W : WangSystem} {R : ℕ} (d : CarrierData W R) : Fin W.types := d.val.2.1
def ampLabel {W : WangSystem} {R : ℕ} (d : CarrierData W R) : Fin 4 → Fin (sAmp R) := d.val.2.2

def address (R : ℕ) (a b : Bool) (colour label : ℕ) : ℕ :=
  8 + 4 * (sAmp R * colour + label) + 2 * (if a then 1 else 0) + (if b then 1 else 0)

def plug : Region := {(0, 1), (1, 0), (1, 1)}

def cavityOrigin {W : WangSystem} {R : ℕ} (d : CarrierData W R) : Cell :=
  ((16 + 4 * (wangType d).val : ℕ), 16)

def cavity {W : WangSystem} {R : ℕ} (d : CarrierData W R) : Region :=
  translate plug (cavityOrigin d)

def dent (W : WangSystem) (R : ℕ) (d : CarrierData W R) (D : Fin 4) : Cell :=
  let u := wangType d
  let η := opening d
  let l := ampLabel d
  let p : ℤ := Ps W R
  let b : ℤ := bStar W R
  if D = 0 then (0, (address R (η 2) (η 3) (W.west u).val (l 0).val : ℤ)) else
  if D = 1 then (p - 1, b) else
  if D = 2 then ((address R (η 0) (η 1) (W.south u).val (l 2).val : ℤ), 0) else
    (b, p - 1)

def bump (W : WangSystem) (R : ℕ) (d : CarrierData W R) (D : Fin 4) : Cell :=
  let u := wangType d
  let η := opening d
  let l := ampLabel d
  let p : ℤ := Ps W R
  let b : ℤ := bStar W R
  if D = 0 then (-1, b) else
  if D = 1 then (p, (address R (η 2) (η 3) (W.east u).val (l 1).val : ℤ)) else
  if D = 2 then (b, -1) else
    ((address R (η 0) (η 1) (W.north u).val (l 3).val : ℤ), p)

def carrier (W : WangSystem) (R : ℕ) (d : CarrierData W R) : Region :=
  let active := Finset.univ.filter fun D => opening d D = true
  (square (Ps W R) \ (cavity d ∪ active.image (dent W R d))) ∪ active.image (bump W R d)

/-- The family consists of geometric supports, with no invisible labels attached. -/
def starSupports (W : WangSystem) (R : ℕ) : Finset Region :=
  insert plug (Finset.univ.image (carrier W R))

def starFamily (W : WangSystem) (R : ℕ) : TileFamily where
  size := (starSupports W R).toList.length
  shape t := (starSupports W R).toList[t]

def macroEdges (n : ℕ) : ℕ := 2 * n * (n - 1)

def partitionTerm (W : WangSystem) (R n : ℕ) (D : Finset Region) : ℕ :=
  sAmp R ^ (macroEdges n - I n D) * ∏ B ∈ D, aRect W (width B) (height B)

/-- The exact nontrivial-partition sum, not a residual specified by an inequality. -/
def geometricJunk (W : WangSystem) (R n : ℕ) : ℕ :=
  ∑ D ∈ (Part n).filter (fun D => 2 ≤ D.card), partitionTerm W R n D

end
end FixedPolyominoSquare.SquareCounting
