import Definitions.Def_HiddenIntSDP_OracleBound_Proof

namespace HiddenIntSDP.OracleBound

/-- Fei–Chen, final display of p. 20, under inequality (17). -/
theorem deterministic_bound {n k d : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k)
    (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k)
    (hbal : Balanced n k sig) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : SDPFeasible n k Y)
    (h17 : 0 ≤ S3 mu sig g Y + (1 / 4 : ℝ) * S4 mu sig Y) :
    gamma sig Y ≤ 4 * ell n k * IP1 mu sig g ∧
    IP1 mu sig g = oracleErr mu sig g := by sorry

end HiddenIntSDP.OracleBound

