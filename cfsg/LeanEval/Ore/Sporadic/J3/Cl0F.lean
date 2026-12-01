module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl0D
public import LeanEval.Ore.Sporadic.J3.Cl0A
public import LeanEval.Ore.Sporadic.J3.Cl0B
public import LeanEval.Ore.Sporadic.J3.Cl0C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab0 : ∀ z < 20520, rT T0 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 14633 1644 18638 1766 z :=
  forall_of_halves tabA0 tabB0

@[expose] noncomputable def R0 : ↥J3Groups.P :=
  ⟨Rel 14633 1644 18638 1766, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R0_comm : R0 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R0_cent : Nat.card (Subgroup.centralizer ({R0} : Set ↥J3Groups.P)) ≤ 19 :=
  J3_cent_le (T := T0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab0 (by norm_num) iter0 idx0 cnt0

theorem R0_ne : R0 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab0 (Nat.ne_of_beq_eq_false ne0)

theorem R0_ord : orderOf (R0).1 = 19 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab0) (by norm_num) (by norm_num) ord1_0 ord2_0

end CertificateChecks.KernelSpor.J3CGlue
