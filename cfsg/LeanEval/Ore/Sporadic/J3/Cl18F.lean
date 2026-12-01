module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl18D
public import LeanEval.Ore.Sporadic.J3.Cl18A
public import LeanEval.Ore.Sporadic.J3.Cl18B
public import LeanEval.Ore.Sporadic.J3.Cl18C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab18 : ∀ z < 20520, rT T18 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 8559 558 3267 1380 z :=
  forall_of_halves tabA18 tabB18

@[expose] noncomputable def R18 : ↥J3Groups.P :=
  ⟨Rel 8559 558 3267 1380, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R18_comm : R18 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R18_cent : Nat.card (Subgroup.centralizer ({R18} : Set ↥J3Groups.P)) ≤ 1080 :=
  J3_cent_le (T := T18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab18 (by norm_num) iter18 idx18 cnt18

theorem R18_ne : R18 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab18 (Nat.ne_of_beq_eq_false ne18)

theorem R18_ord : orderOf (R18).1 = 3 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab18) (by norm_num) (by norm_num) ord1_18 ord2_18

end CertificateChecks.KernelSpor.J3CGlue
