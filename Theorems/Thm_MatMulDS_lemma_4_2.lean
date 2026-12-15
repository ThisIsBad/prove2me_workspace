import Mathlib
import Definitions.Def_MatMulDS_BilinearDS
import Definitions.Def_MatMulDS_MM

set_option autoImplicit false

namespace MatMulDS

/-- **Lemma 4.2 (Lifting Data Structures), pp.16–17** (Alman, Nogler, Vassilevska Williams, STOC 2027 submission, held file sha256 6c5a1c16…). Let `Dthin` be a bilinear data
structure for `Nthin × Dthin` and `Dthin × Nthin` matrices, and set `N = λout Nthin` and `D = λin Dthin`. Then we can construct a new bilinear data structure for `N × D` and `D × N`
matrices with `T^new_pre ≤ λout λin Tenc + MM(λout, λin, λout) Ppre + λout² Tbox`, (4.4), and `T^new_query ≤ λin Tquery`, (4.5).

**Formalization Note.** `λout`, `λin` are positive integers: the proof splits into `λ` strips and `MM` takes integers, and §4.2, p.16, says "We also round the parameters N and D as
needed to the nearest integer without explicitly writing this out". The lemma is about one structure, so it says nothing on uniformity; `MM` is a minimum over all bilinear algorithms, and
the uniform version is in Lemma 4.3 and Theorem 7.3. -/
theorem lemma_4_2 {F : Type} [Field F] {Nthin Dthin : ℕ} (S : BilinearDS F Nthin Dthin) (lout lin : ℕ)
    (hout : 1 ≤ lout) (hin : 1 ≤ lin) :
    ∃ S' : BilinearDS F (lout * Nthin) (lin * Dthin),
      S'.Tpre ≤ lout * lin * S.Tenc + MM F lout lin lout * S.Ppre + lout ^ 2 * S.Tbox ∧
      S'.Tquery ≤ lin * S.Tquery := by sorry

end MatMulDS

