import Mathlib
import Definitions.Def_TemperleyLieb_Gram_Algebra

noncomputable section
open scoped BigOperators

namespace TemperleyLieb.Gram

/-- The polynomials `p₀=0`, `p₁=1`, `pᵢ₊₁=Xpᵢ−pᵢ₋₁` of p. 13. -/
def p : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => Polynomial.X * p (k + 1) - p k

/-- The recursive Jucys–Murphy elements `T_k` of p. 10. The two sums are
`z_{i-1}` and `z_{i-2}`; `z₀=0` follows from the printed sum. -/
def JM (S : Type*) [CommRing S] (δ : S) (n k : ℕ) : TL S δ n :=
  Nat.strongRecOn k (fun k rec =>
    if hk : k < 2 then 0
    else if h2 : k = 2 then e S δ n 1
    else
      let i := k - 1;
      let pastZ (m : ℕ) (hm : m < k) : TL S δ n :=
        ∑ j ∈ Finset.range (m + 1), δ ^ j • rec (m - j) (by omega);
      -(e S δ n i * rec i (by omega)) - rec i (by omega) * e S δ n i +
        e S δ n i * e S δ n (i - 1) * rec i (by omega) * e S δ n i -
        pastZ (i - 1) (by omega) - e S δ n i * pastZ (i - 2) (by omega))

/-- `z_k=Σ_{j=0}^k δ^j T_{k-j}` of p. 10. -/
def zJM (S : Type*) [CommRing S] (δ : S) (n k : ℕ) : TL S δ n :=
  ∑ j ∈ Finset.range (k + 1), δ ^ j • JM S δ n (k - j)

/-- The p. 15 content `r_t(k)` in the integral polynomial ring. -/
def r {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (k : ℕ) : Polynomial ℤ :=
  if k < 2 ∨ n < k then 0
  else
    let i := cups t k
    if cupStep t k then
      (p i - Polynomial.X * p (i - 1)) * p (k - i + 1)
    else
      (p (k - i + 1) - Polynomial.X * p (k - i)) * p i

/-- The p. 16 cumulative content `z_t(k)=Σ_{i=0}^k X^i r_t(k-i)`. -/
def zt {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (k : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.X ^ i * r t (k - i)

end TemperleyLieb.Gram
