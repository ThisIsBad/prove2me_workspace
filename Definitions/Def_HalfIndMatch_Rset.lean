import Mathlib
import Definitions.Def_HalfIndMatch_IsInducedMatching

open scoped Classical

namespace HalfIndMatch

/-- `R_S`: the vertices outside `S` with no neighbour in `S`.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs:
Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), proof of
Proposition 3.1, p.13 (PDF p.15): "Let RS ⊆ [n] \ S be the random set of vertices with no
neighbors in S." -/
noncomputable def Rset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v

/-- The event `A` of the proof of Proposition 3.1: `G[S]` is a perfect matching, i.e. every vertex
of `S` has exactly one `G`-neighbour in `S`.

Source: arXiv:2610.40369 (held version, sha256 a1b329a1…), p.13 (PDF p.15): "Let A denote the
event that G[S] is a perfect matching". -/
def IsPerfectOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃! w, w ∈ S ∧ G.Adj v w

/-- A set `T` of vertices is independent in `G`: no two vertices of `T` are adjacent. The event `B`
of the proof of Proposition 3.1 is `IsIndep G (Rset G S)`.

Source: arXiv:2610.40369 (held version, sha256 a1b329a1…), p.13 (PDF p.15): "let B denote the
event that RS is an independent set". -/
def IsIndep {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v

/-- "S spans a maximal induced matching": some maximal induced matching of `G` has endpoint set
exactly `S`.

Source: arXiv:2610.40369 (held version, sha256 a1b329a1…), eq. (3), p.13 (PDF p.15). -/
def SpansMaximal {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ M : Finset (Sym2 (Fin n)), IsMaximalInducedMatching G M ∧ vset M = S

end HalfIndMatch
