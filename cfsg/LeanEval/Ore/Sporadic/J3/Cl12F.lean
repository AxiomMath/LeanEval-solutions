module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl12D
public import LeanEval.Ore.Sporadic.J3.Cl12A
public import LeanEval.Ore.Sporadic.J3.Cl12B
public import LeanEval.Ore.Sporadic.J3.Cl12C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab12 : ∀ z < 20520, rT T12 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 9163 1224 7498 915 z :=
  forall_of_halves tabA12 tabB12

@[expose] noncomputable def R12 : ↥J3Groups.P :=
  ⟨Rel 9163 1224 7498 915, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R12_comm : R12 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R12_cent : Nat.card (Subgroup.centralizer ({R12} : Set ↥J3Groups.P)) ≤ 24 :=
  J3_cent_le (T := T12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab12 (by norm_num) iter12 idx12 cnt12

theorem R12_ne : R12 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab12 (Nat.ne_of_beq_eq_false ne12)

theorem R12_ord : orderOf (R12).1 = 6 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab12) (by norm_num) (by norm_num) ord1_12 ord2_12

end CertificateChecks.KernelSpor.J3CGlue
