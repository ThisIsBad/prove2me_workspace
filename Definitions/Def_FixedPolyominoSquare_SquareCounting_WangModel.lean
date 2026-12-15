import Mathlib
import Definitions.Def_FixedPolyominoSquare_SquareCounting_PolyominoModel

namespace FixedPolyominoSquare.SquareCounting

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Types are indexed independently of their four colours. -/
structure WangSystem where
  types : ℕ
  horizontal : ℕ
  vertical : ℕ
  west : Fin types → Fin horizontal
  east : Fin types → Fin horizontal
  south : Fin types → Fin vertical
  north : Fin types → Fin vertical

abbrev WangAssignment (W : WangSystem) (Ω : Region) := Ω → Fin W.types

def WangMatches (W : WangSystem) (Ω : Region) (f : WangAssignment W Ω) : Prop :=
  (∀ a b : Ω, b.val = a.val + (1, 0) → W.east (f a) = W.west (f b)) ∧
  (∀ a b : Ω, b.val = a.val + (0, 1) → W.north (f a) = W.south (f b))

def WangTilings (W : WangSystem) (Ω : Region) :=
  {f : WangAssignment W Ω // WangMatches W Ω f}

def wangCount (W : WangSystem) (Ω : Region) : ℕ :=
  (Finset.univ.filter (WangMatches W Ω)).card

def aRect (W : WangSystem) (w h : ℕ) : ℕ := wangCount W (rect w h)

def aSquare (W : WangSystem) (n : ℕ) : ℕ := aRect W n n

def Gwang (W : WangSystem) (z : Bits) : ℕ :=
  match decode z with
  | some n => if 1 ≤ n then aSquare W n else 0
  | none => 0

end
end FixedPolyominoSquare.SquareCounting
