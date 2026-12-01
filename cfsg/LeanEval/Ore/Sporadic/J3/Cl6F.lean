module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl6D
public import LeanEval.Ore.Sporadic.J3.Cl6A
public import LeanEval.Ore.Sporadic.J3.Cl6B
public import LeanEval.Ore.Sporadic.J3.Cl6C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab6 : ∀ z < 20520, rT T6 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 400 1114 4223 576 z :=
  forall_of_halves tabA6 tabB6

@[expose] noncomputable def R6 : ↥J3Groups.P :=
  ⟨Rel 400 1114 4223 576, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R6_comm : R6 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R6_cent : Nat.card (Subgroup.centralizer ({R6} : Set ↥J3Groups.P)) ≤ 17 :=
  J3_cent_le (T := T6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab6 (by norm_num) iter6 idx6 cnt6

theorem R6_ne : R6 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab6 (Nat.ne_of_beq_eq_false ne6)

theorem R6_ord : orderOf (R6).1 = 17 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab6) (by norm_num) (by norm_num) ord1_6 ord2_6

end CertificateChecks.KernelSpor.J3CGlue
