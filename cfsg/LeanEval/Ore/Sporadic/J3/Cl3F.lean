module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl3D
public import LeanEval.Ore.Sporadic.J3.Cl3A
public import LeanEval.Ore.Sporadic.J3.Cl3B
public import LeanEval.Ore.Sporadic.J3.Cl3C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab3 : ∀ z < 20520, rT T3 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 4443 679 2538 959 z :=
  forall_of_halves tabA3 tabB3

@[expose] noncomputable def R3 : ↥J3Groups.P :=
  ⟨Rel 4443 679 2538 959, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R3_comm : R3 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R3_cent : Nat.card (Subgroup.centralizer ({R3} : Set ↥J3Groups.P)) ≤ 10 :=
  J3_cent_le (T := T3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab3 (by norm_num) iter3 idx3 cnt3

theorem R3_ne : R3 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab3 (Nat.ne_of_beq_eq_false ne3)

theorem R3_ord : orderOf (R3).1 = 10 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab3) (by norm_num) (by norm_num) ord1_3 ord2_3

end CertificateChecks.KernelSpor.J3CGlue
