import Mathlib
import Definitions.Def_MatchIndiff_PublicSM_Model

namespace MatchIndiff.PublicSM

/-- The answer to a comparison request `(d, h, g)` (§D.8.1, p. 99): `h ≻_d g`, `h ∼_d g` or
`g ≻_d h`. -/
inductive Ans
  | better
  | tie
  | worse
  deriving DecidableEq

/-- The true answer of student row `r` to the comparison of schools `h` and `g`. -/
def trueAns {m : ℕ} (r : Fin m → ℕ) (h g : Fin m) : Ans :=
  if rk r (some h) < rk r (some g) then Ans.better
  else if rk r (some h) = rk r (some g) then Ans.tie else Ans.worse

/-- The two-bit code of an answer: `00` for `h ≻ g`, `01` for `h ∼ g`, `10` for `g ≻ h`; the
fourth code `11` is forbidden. -/
def decodeAns : Bool → Bool → Option Ans
  | false, false => some Ans.better
  | false, true => some Ans.tie
  | true, false => some Ans.worse
  | true, true => none

/-- A deterministic public procedure making comparison requests: given the mutual-pair graph
`E` (`E d h = true` iff `d` and `h` are mutually acceptable) and the answers received so far, it
names the next request `(d, h, g)` (student `d`, schools `h`, `g`) or stops (`none`). All other
public data (priorities, orders, a displayed matching, fixed choice rules) are fixed inside. -/
def Procedure (n m : ℕ) : Type :=
  (Fin n → Fin m → Bool) → List Ans → Option (Fin n × Fin m × Fin m)

/-- The public pair positions in fixed school-then-student identifier order: the pairs `(h, d)`
with `d` acceptable to `h` (there are `m_Q` of them). -/
def pubPairs {n m : ℕ} (Q : Fin m → Fin n → ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap (fun h => ((List.finRange n).filter (fun d => Q h d ≠ 0)).map (h, ·))

/-- The mutual-pair graph read from a mask: `d` and `h` are mutual iff `(h, d)` is a public pair
whose mask bit is `1`. -/
def maskE {n m : ℕ} (Q : Fin m → Fin n → ℕ) (mask : List Bool) : Fin n → Fin m → Bool :=
  fun d h => ((pubPairs Q).zip mask).any (fun x => x.1 == (h, d) && x.2)

/-- The actual mutual-pair graph `E`: `d` acceptable to `h` and `h` acceptable to `d`. -/
def trueE {n m : ℕ} (Q : Fin m → Fin n → ℕ) (P : Fin n → Fin m → ℕ) : Fin n → Fin m → Bool :=
  fun d h => decide (Q h d ≠ 0) && decide (P d h ≠ 0)

/-- Public replay of a comparison tape: starting from the answers `acc`, ask the procedure for
the next request, read its two-bit answer from the tape, and continue. Returns the full answer
list when the procedure stops exactly when the tape is consumed; `none` on a missing answer, an
invalid code or an unused suffix. -/
def replay {n m : ℕ} (next : List Ans → Option (Fin n × Fin m × Fin m)) :
    List Ans → List Bool → Option (List Ans)
  | acc, tape =>
    match next acc, tape with
    | none, [] => some acc
    | none, _ :: _ => none
    | some _, b₁ :: b₂ :: rest =>
        match decodeAns b₁ b₂ with
        | some a => replay next (acc ++ [a]) rest
        | none => none
    | some _, _ => none

/-- The check of student `d` with row `r` on a transcript certificate `board` = mask bits (one per
public pair) followed by a comparison tape (§D.8.1, p. 99): its own mask entries are correct, the
public replay (with the graph read from the mask) succeeds and consumes the tape exactly, and every
recorded answer to a request naming `d` is `d`'s true answer. -/
def tapeCheck {n m : ℕ} (Q : Fin m → Fin n → ℕ) (proc : Procedure n m) (d : Fin n)
    (r : Fin m → ℕ) (board : List Bool) : Bool :=
  let mask := board.take (pubPairs Q).length
  let tape := board.drop (pubPairs Q).length
  let E := maskE Q mask
  decide (mask.length = (pubPairs Q).length) &&
    (List.finRange m).all (fun h => decide (Q h d ≠ 0) → (E d h == decide (r h ≠ 0))) &&
    match replay (proc E) [] tape with
    | none => false
    | some ans =>
        (List.finRange ans.length).all fun k =>
          match proc E (ans.take k) with
          | some (d', h, g) => d' != d || ans.get k == trueAns r h g
          | none => true

/-- `ans` is the execution of the procedure on the actual data: every answer is the true answer
of the named student, the procedure requests at every prefix and stops after the last answer. -/
def IsTrueRun {n m : ℕ} (proc : Procedure n m) (E : Fin n → Fin m → Bool)
    (P : Fin n → Fin m → ℕ) (ans : List Ans) : Prop :=
  (∀ (k : Fin ans.length), ∃ d h g, proc E (ans.take k) = some (d, h, g) ∧
      ans.get k = trueAns (P d) h g) ∧
    proc E ans = none

end MatchIndiff.PublicSM
