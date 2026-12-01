module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl10D
public import LeanEval.Ore.Sporadic.J3.Cl10A
public import LeanEval.Ore.Sporadic.J3.Cl10B
public import LeanEval.Ore.Sporadic.J3.Cl10C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab10 : ∀ z < 20520, rT T10 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 14541 2243 7665 2360 z :=
  forall_of_halves tabA10 tabB10

@[expose] noncomputable def R10 : ↥J3Groups.P :=
  ⟨Rel 14541 2243 7665 2360, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R10_comm : R10 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R10_cent : Nat.card (Subgroup.centralizer ({R10} : Set ↥J3Groups.P)) ≤ 27 :=
  J3_cent_le (T := T10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab10 (by norm_num) iter10 idx10 cnt10

theorem R10_ne : R10 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab10 (Nat.ne_of_beq_eq_false ne10)

theorem R10_ord : orderOf (R10).1 = 9 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab10) (by norm_num) (by norm_num) ord1_10 ord2_10

end CertificateChecks.KernelSpor.J3CGlue
