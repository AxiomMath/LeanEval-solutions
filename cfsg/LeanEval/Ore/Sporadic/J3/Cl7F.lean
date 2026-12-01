module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl7D
public import LeanEval.Ore.Sporadic.J3.Cl7A
public import LeanEval.Ore.Sporadic.J3.Cl7B
public import LeanEval.Ore.Sporadic.J3.Cl7C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab7 : ∀ z < 20520, rT T7 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 1327 2346 18168 1237 z :=
  forall_of_halves tabA7 tabB7

@[expose] noncomputable def R7 : ↥J3Groups.P :=
  ⟨Rel 1327 2346 18168 1237, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R7_comm : R7 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R7_cent : Nat.card (Subgroup.centralizer ({R7} : Set ↥J3Groups.P)) ≤ 15 :=
  J3_cent_le (T := T7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab7 (by norm_num) iter7 idx7 cnt7

theorem R7_ne : R7 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab7 (Nat.ne_of_beq_eq_false ne7)

theorem R7_ord : orderOf (R7).1 = 15 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab7) (by norm_num) (by norm_num) ord1_7 ord2_7

end CertificateChecks.KernelSpor.J3CGlue
