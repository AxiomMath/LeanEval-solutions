module

public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bCore
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R0
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R1
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R2
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R3
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R4
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R5
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R6
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R7
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R8
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R9
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R10
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R11
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R12
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R13
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R14
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R15
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R16
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R17
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R18
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R19
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R20
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R21
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R22
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R23
public import LeanEval.Ore.Sporadic.ONS.Cls2.c16bScan.R24

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.c16b
open CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem h1 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 1 [],
    onPath.ev t 1 ∈ [1] ∨ (cfgF (frcE e1 e2) cs cs).condK 1 [] t = false ∨
      (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 1) (1 + 1) t = 0 := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem h2 : ∀ t ∈ forcedTs onPath cs (frcE e1 e2) posT 2 [],
    onPath.ev t 2 ∈ [2] ∨ (cfgF (frcE e1 e2) cs cs).condK 2 [] t = false ∨
      (cfgF (frcE e1 e2) cs cs).sub (3 - 1 - 2) (2 + 1) t = 0 := by decide +kernel
theorem hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanB (frcE e1 e2) cs A0 k = true := by
  have h := range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (scanRange_spec scan0) (scanRange_spec scan1)) (scanRange_spec scan2)) (scanRange_spec scan3)) (scanRange_spec scan4)) (scanRange_spec scan5)) (scanRange_spec scan6)) (scanRange_spec scan7)) (scanRange_spec scan8)) (scanRange_spec scan9)) (scanRange_spec scan10)) (scanRange_spec scan11)) (scanRange_spec scan12)) (scanRange_spec scan13)) (scanRange_spec scan14)) (scanRange_spec scan15)) (scanRange_spec scan16)) (scanRange_spec scan17)) (scanRange_spec scan18)) (scanRange_spec scan19)) (scanRange_spec scan20)) (scanRange_spec scan21)) (scanRange_spec scan22)) (scanRange_spec scan23)) (scanRange_spec scan24)
  intro k hk
  exact h k (Nat.zero_le _) (by rw [TCNT0] at hk; omega)

theorem cent_le : Nat.card (Subgroup.centralizer ({repW U V} : Set J)) ≤ 16 := by
  haveI : Finite J := finite_J
  have h0 := cent_J_le cs A0 e1 e2 validB_cs hi1 hi2 hscan h1 h2
  have hl : A0.length = 16 := by decide
  rw [hl, repJ_conj U V validB_cs validB_hc hchk] at h0
  exact card_cent_le_of_conj (repW U V) (repJ hc) h0

end CFSG.LeanEval.Ore.ONS.c16b
