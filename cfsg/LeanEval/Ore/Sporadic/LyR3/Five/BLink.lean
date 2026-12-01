module

public import LeanEval.Ore.Sporadic.LyR3.Kit
public import LeanEval.Ore.Sporadic.LyR3.Five.BData
public import CFSG.RankThree.PartOne.KS.LyFiveY
public import Certificates.Kernel.SporSch.Ly.FiveClass
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Ly 5B: the corpus element `y = V0 * V1` equals `τ y' τ⁻¹` for the words `y3W`, `ypW`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.Kit

open CFSG.KC.Enum CFSG.KS CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.KD.OrdLy
open CFSG.Sporadic.LySchreier.Native CFSG.Sporadic.He.Native CFSG.Sporadic.Ly.Native
open CertificateChecks.KernelSporSch CertificateChecks.KernelSporSch.LyBS
open CertificateChecks.KernelSporSch.LyBSF CertificateChecks.KernelSporSch.LySv
open CertificateChecks.KernelSporSch.LySvF
open CertificateChecks.KernelSporSch.LyFC CertificateChecks.KernelSporSch.LyFL
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.Native CFSG.RankThree.PartOne.LyFive

local notation "U" X:max => unpackL 111 12 1332 X

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem pk_link_beq : Nat.beq (pk (y3W ++ ypW ++ invW y3W)) YY = true := by
  quickRfl

theorem arr_link : (U (pk (y3W ++ ypW ++ invW y3W))) = lyFiveYArr := by
  rw [(yArr_eq).1, Nat.eq_of_beq_eq_true pk_link_beq]

theorem link_y : wd (y3W ++ ypW ++ invW y3W) = lyFiveVJ 0 * lyFiveVJ 1 := by
  have h1 := (pk_rep (y3W ++ ypW ++ invW y3W)).1
  rw [arr_link] at h1
  exact h1.unique repM_lyFiveYArr

end CFSG.LeanEval.Ore.LyR3.Kit
