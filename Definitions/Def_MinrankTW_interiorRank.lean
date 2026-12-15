import Mathlib

namespace MinrankTW

/-- The **interior rank** `rank M_t[I_t, I_t]` of a partial matrix (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §3.2–3.3,
pp.10–11, Eq. (14)): the rank of the submatrix of `M` on the interior rows `I_r` and the
interior columns `I_c`. -/
noncomputable def interiorRank {F : Type*} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (Ir : Finset (Fin m)) (Ic : Finset (Fin n)) : ℕ :=
  (M.submatrix (fun i : Ir => (i : Fin m)) (fun j : Ic => (j : Fin n))).rank

end MinrankTW
