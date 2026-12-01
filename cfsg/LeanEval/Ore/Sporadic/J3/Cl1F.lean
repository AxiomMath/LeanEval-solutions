module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl1D
public import LeanEval.Ore.Sporadic.J3.Cl1A
public import LeanEval.Ore.Sporadic.J3.Cl1B
public import LeanEval.Ore.Sporadic.J3.Cl1C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab1 : ∀ z < 20520, rT T1 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 6128 211 8638 1047 z :=
  forall_of_halves tabA1 tabB1

@[expose] noncomputable def R1 : ↥J3Groups.P :=
  ⟨Rel 6128 211 8638 1047, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R1_comm : R1 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R1_cent : Nat.card (Subgroup.centralizer ({R1} : Set ↥J3Groups.P)) ≤ 19 :=
  J3_cent_le (T := T1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab1 (by norm_num) iter1 idx1 cnt1

theorem R1_ne : R1 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab1 (Nat.ne_of_beq_eq_false ne1)

theorem R1_ord : orderOf (R1).1 = 19 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab1) (by norm_num) (by norm_num) ord1_1 ord2_1

end CertificateChecks.KernelSpor.J3CGlue
