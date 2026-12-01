module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl11D
public import LeanEval.Ore.Sporadic.J3.Cl11A
public import LeanEval.Ore.Sporadic.J3.Cl11B
public import LeanEval.Ore.Sporadic.J3.Cl11C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab11 : ∀ z < 20520, rT T11 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 8418 1051 8055 558 z :=
  forall_of_halves tabA11 tabB11

@[expose] noncomputable def R11 : ↥J3Groups.P :=
  ⟨Rel 8418 1051 8055 558, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R11_comm : R11 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R11_cent : Nat.card (Subgroup.centralizer ({R11} : Set ↥J3Groups.P)) ≤ 27 :=
  J3_cent_le (T := T11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab11 (by norm_num) iter11 idx11 cnt11

theorem R11_ne : R11 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab11 (Nat.ne_of_beq_eq_false ne11)

theorem R11_ord : orderOf (R11).1 = 9 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab11) (by norm_num) (by norm_num) ord1_11 ord2_11

end CertificateChecks.KernelSpor.J3CGlue
