module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl15D
public import LeanEval.Ore.Sporadic.J3.Cl15A
public import LeanEval.Ore.Sporadic.J3.Cl15B
public import LeanEval.Ore.Sporadic.J3.Cl15C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab15 : ∀ z < 20520, rT T15 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 16713 1895 888 392 z :=
  forall_of_halves tabA15 tabB15

@[expose] noncomputable def R15 : ↥J3Groups.P :=
  ⟨Rel 16713 1895 888 392, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R15_comm : R15 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R15_cent : Nat.card (Subgroup.centralizer ({R15} : Set ↥J3Groups.P)) ≤ 30 :=
  J3_cent_le (T := T15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab15 (by norm_num) iter15 idx15 cnt15

theorem R15_ne : R15 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab15 (Nat.ne_of_beq_eq_false ne15)

theorem R15_ord : orderOf (R15).1 = 5 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab15) (by norm_num) (by norm_num) ord1_15 ord2_15

end CertificateChecks.KernelSpor.J3CGlue
