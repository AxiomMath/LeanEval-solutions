module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl13D
public import LeanEval.Ore.Sporadic.J3.Cl13A
public import LeanEval.Ore.Sporadic.J3.Cl13B
public import LeanEval.Ore.Sporadic.J3.Cl13C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab13 : ∀ z < 20520, rT T13 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 2671 1747 5708 1120 z :=
  forall_of_halves tabA13 tabB13

@[expose] noncomputable def R13 : ↥J3Groups.P :=
  ⟨Rel 2671 1747 5708 1120, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R13_comm : R13 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R13_cent : Nat.card (Subgroup.centralizer ({R13} : Set ↥J3Groups.P)) ≤ 12 :=
  J3_cent_le (T := T13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab13 (by norm_num) iter13 idx13 cnt13

theorem R13_ne : R13 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab13 (Nat.ne_of_beq_eq_false ne13)

theorem R13_ord : orderOf (R13).1 = 12 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab13) (by norm_num) (by norm_num) ord1_13 ord2_13

end CertificateChecks.KernelSpor.J3CGlue
