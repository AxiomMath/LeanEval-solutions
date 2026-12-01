module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl14D
public import LeanEval.Ore.Sporadic.J3.Cl14A
public import LeanEval.Ore.Sporadic.J3.Cl14B
public import LeanEval.Ore.Sporadic.J3.Cl14C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab14 : ∀ z < 20520, rT T14 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 10115 2190 18703 790 z :=
  forall_of_halves tabA14 tabB14

@[expose] noncomputable def R14 : ↥J3Groups.P :=
  ⟨Rel 10115 2190 18703 790, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R14_comm : R14 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R14_cent : Nat.card (Subgroup.centralizer ({R14} : Set ↥J3Groups.P)) ≤ 30 :=
  J3_cent_le (T := T14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab14 (by norm_num) iter14 idx14 cnt14

theorem R14_ne : R14 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab14 (Nat.ne_of_beq_eq_false ne14)

theorem R14_ord : orderOf (R14).1 = 5 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab14) (by norm_num) (by norm_num) ord1_14 ord2_14

end CertificateChecks.KernelSpor.J3CGlue
