module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl2D
public import LeanEval.Ore.Sporadic.J3.Cl2A
public import LeanEval.Ore.Sporadic.J3.Cl2B
public import LeanEval.Ore.Sporadic.J3.Cl2C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab2 : ∀ z < 20520, rT T2 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 5939 1651 3719 2420 z :=
  forall_of_halves tabA2 tabB2

@[expose] noncomputable def R2 : ↥J3Groups.P :=
  ⟨Rel 5939 1651 3719 2420, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R2_comm : R2 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R2_cent : Nat.card (Subgroup.centralizer ({R2} : Set ↥J3Groups.P)) ≤ 10 :=
  J3_cent_le (T := T2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab2 (by norm_num) iter2 idx2 cnt2

theorem R2_ne : R2 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab2 (Nat.ne_of_beq_eq_false ne2)

theorem R2_ord : orderOf (R2).1 = 10 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab2) (by norm_num) (by norm_num) ord1_2 ord2_2

end CertificateChecks.KernelSpor.J3CGlue
