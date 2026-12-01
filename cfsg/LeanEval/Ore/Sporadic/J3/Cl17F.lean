module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl17D
public import LeanEval.Ore.Sporadic.J3.Cl17A
public import LeanEval.Ore.Sporadic.J3.Cl17B
public import LeanEval.Ore.Sporadic.J3.Cl17C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab17 : ∀ z < 20520, rT T17 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 16895 1244 8790 2439 z :=
  forall_of_halves tabA17 tabB17

@[expose] noncomputable def R17 : ↥J3Groups.P :=
  ⟨Rel 16895 1244 8790 2439, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R17_comm : R17 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R17_cent : Nat.card (Subgroup.centralizer ({R17} : Set ↥J3Groups.P)) ≤ 96 :=
  J3_cent_le (T := T17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab17 (by norm_num) iter17 idx17 cnt17

theorem R17_ne : R17 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab17 (Nat.ne_of_beq_eq_false ne17)

theorem R17_ord : orderOf (R17).1 = 4 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab17) (by norm_num) (by norm_num) ord1_17 ord2_17

end CertificateChecks.KernelSpor.J3CGlue
