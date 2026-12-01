module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl16D
public import LeanEval.Ore.Sporadic.J3.Cl16A
public import LeanEval.Ore.Sporadic.J3.Cl16B
public import LeanEval.Ore.Sporadic.J3.Cl16C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab16 : ∀ z < 20520, rT T16 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 5824 2394 7003 702 z :=
  forall_of_halves tabA16 tabB16

@[expose] noncomputable def R16 : ↥J3Groups.P :=
  ⟨Rel 5824 2394 7003 702, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R16_comm : R16 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R16_cent : Nat.card (Subgroup.centralizer ({R16} : Set ↥J3Groups.P)) ≤ 243 :=
  J3_cent_le (T := T16) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab16 (by norm_num) iter16 idx16 cnt16

theorem R16_ne : R16 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab16 (Nat.ne_of_beq_eq_false ne16)

theorem R16_ord : orderOf (R16).1 = 3 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab16) (by norm_num) (by norm_num) ord1_16 ord2_16

end CertificateChecks.KernelSpor.J3CGlue
