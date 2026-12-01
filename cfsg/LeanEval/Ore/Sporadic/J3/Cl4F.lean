module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl4D
public import LeanEval.Ore.Sporadic.J3.Cl4A
public import LeanEval.Ore.Sporadic.J3.Cl4B
public import LeanEval.Ore.Sporadic.J3.Cl4C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab4 : ∀ z < 20520, rT T4 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 6100 808 11111 129 z :=
  forall_of_halves tabA4 tabB4

@[expose] noncomputable def R4 : ↥J3Groups.P :=
  ⟨Rel 6100 808 11111 129, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R4_comm : R4 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R4_cent : Nat.card (Subgroup.centralizer ({R4} : Set ↥J3Groups.P)) ≤ 8 :=
  J3_cent_le (T := T4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab4 (by norm_num) iter4 idx4 cnt4

theorem R4_ne : R4 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab4 (Nat.ne_of_beq_eq_false ne4)

theorem R4_ord : orderOf (R4).1 = 8 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab4) (by norm_num) (by norm_num) ord1_4 ord2_4

end CertificateChecks.KernelSpor.J3CGlue
