module

public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bDef
public import LeanEval.Ore.Sporadic.ONS.Cls2.c15aCore
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R0
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R1
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R2
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R3
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R4
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R5
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R6
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R7
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R8
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R9
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R10
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R11
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R12
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R13
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R14
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R15
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R16
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R17
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R18
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R19
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R20
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R21
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R22
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R23
public import LeanEval.Ore.Sporadic.ONS.Cls2.n15a_15bScan.R24

set_option maxRecDepth 100000

public section
namespace CFSG.LeanEval.Ore.ONS.n15a_15b
open CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.ON

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem validB_ck : validB ck = true := by decide +kernel
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem hchkk : ∀ j < 3, onPath.ev ck j =
    onPath.ev (invPath []) (pi (repApp Uk Vk (piInv (onPath.ev [] j)))) := by decide +kernel
theorem hscan : ∀ k, k < CertificateChecks.KernelSpor.ONC.TCNT 0 → scanN (frcE e1 e2) cs ck k = true := by
  have h := range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (range_append (scanNRange_spec scan0) (scanNRange_spec scan1)) (scanNRange_spec scan2)) (scanNRange_spec scan3)) (scanNRange_spec scan4)) (scanNRange_spec scan5)) (scanNRange_spec scan6)) (scanNRange_spec scan7)) (scanNRange_spec scan8)) (scanNRange_spec scan9)) (scanNRange_spec scan10)) (scanNRange_spec scan11)) (scanNRange_spec scan12)) (scanNRange_spec scan13)) (scanNRange_spec scan14)) (scanNRange_spec scan15)) (scanNRange_spec scan16)) (scanNRange_spec scan17)) (scanNRange_spec scan18)) (scanNRange_spec scan19)) (scanNRange_spec scan20)) (scanNRange_spec scan21)) (scanNRange_spec scan22)) (scanNRange_spec scan23)) (scanNRange_spec scan24)
  intro k hk
  exact h k (Nat.zero_le _) (by rw [TCNT0] at hk; omega)

theorem noconj : ¬ IsConj (repW CFSG.LeanEval.Ore.ONS.c15a.U CFSG.LeanEval.Ore.ONS.c15a.V) (repW Uk Vk) := by
  have hv0 : validB ([] : List PA) = true := rfl
  have hj := notConj_J (frcE e1 e2) CFSG.LeanEval.Ore.ONS.c15a.validB_cs validB_ck
    (hfrc_frcE (valid_of_validB CFSG.LeanEval.Ore.ONS.c15a.validB_cs)
      CFSG.LeanEval.Ore.ONS.c15a.hi1 CFSG.LeanEval.Ore.ONS.c15a.hi2)
    (sub3_zero_of_scan (frcE e1 e2) cs ck (by simp [frcE]) hscan)
  have e_ck := repJ_conj (cs := ck) (hc := []) Uk Vk validB_ck hv0 hchkk
  have e_cs := repJ_conj CFSG.LeanEval.Ore.ONS.c15a.U CFSG.LeanEval.Ore.ONS.c15a.V
    CFSG.LeanEval.Ore.ONS.c15a.validB_cs CFSG.LeanEval.Ore.ONS.c15a.validB_hc CFSG.LeanEval.Ore.ONS.c15a.hchk
  have h1 : repJ ([] : List PA) = 1 := rfl
  rw [e_ck, h1, inv_one, one_mul, mul_one] at hj
  rw [e_cs] at hj
  exact not_isConj_of_conj _ hj

end CFSG.LeanEval.Ore.ONS.n15a_15b
