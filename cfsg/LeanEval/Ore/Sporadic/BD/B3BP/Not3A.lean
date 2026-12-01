module

public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.BD.B3BLink
public import LeanEval.Ore.Sporadic.BD.Three
public import LeanEval.Ore.Sporadic.B.SlpB3.RkTRankChk
public import Certificates.Kernel.BabyMonster.FiveA.RankLin
public import Certificates.Kernel.BabyMonster.ChainN

/-!
# B-3B: `D0.t` is not in class `3A`

`rank (D0.t - 1) = 2916` on the 4370-dimensional module (the 3B value; 3A has rank 2862).  If `D0.t`
were inverted by a 2A involution, then by the two classes it is conjugate to `phiB (t3 0)` (rank 2862,
contradiction) or to `phiB (t3 1)` (whose centraliser order is divisible by `3^13`, while that of an
inverted element is `387370509926400`, not divisible by `3^13`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.LeanEval.Ore.B3B CFSG.Blueprint.NativeSporadic CFSG.KC.BM CFSG.Monster.B
  CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native CertificateChecks.KernelBM.FiveA

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- `rank (tB - 1) = 2916` (the 3B value), from the kernel-checked rank certificate. -/
theorem rank_tB : Matrix.rank ((CFSG.LeanEval.Ore.SlpB3.tB).val.val - 1) = 2916 := by
  change Matrix.rank (bMat CFSG.LeanEval.Ore.SlpB3.tB - 1) = _
  rw [CFSG.LeanEval.Ore.SlpB3.vT]
  exact rank_sub_one_of_cert (by norm_num) CFSG.KC.BM.SB3.wf_T CFSG.KC.BM.SB3.wf_PrkRkT
    CFSG.KC.BM.SB3.wf_RrkRkT (by bm_stripsx CFSG.KC.BM.SB3.rkRkT_ 69)
    CFSG.KC.BM.SB3.shape_rkRkT CFSG.KC.BM.SB3.ech_rkRkT

/-- `D0.t` is not inverted by a 2A involution (it is a `3B` element). -/
theorem not_invA'_D0 : ¬ InvA' D0.t := by
  intro hinv
  have htB : D0.t = CFSG.LeanEval.Ore.SlpB3.tB := rfl
  have ho : orderOf D0.t = 3 := by
    rw [htB]
    exact orderOf_eq_prime CFSG.LeanEval.Ore.SlpB3.tB3 CFSG.LeanEval.Ore.SlpB3.tB1
  have hcard := CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA D0.t ho hinv
  rcases two_classes D0.t ho with h | h
  · have := CFSG.Monster.Existence.rank_sub_one_of_isConj h
    rw [htB, rank_tB] at this
    have h0 := CFSG.LeanEval.Ore.BD.rk_t3_zero
    change Matrix.rank _ = 2862 at h0
    omega
  · have h1 := card_centralizer_of_isConj h
    have h3 := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23.three_pow_dvd_card_centralizer_phiB_t3_one
    rw [h1, hcard] at h3
    norm_num at h3

end CFSG.LeanEval.Ore.BD.B3B
