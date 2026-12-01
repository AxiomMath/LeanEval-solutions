module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl9D
public import LeanEval.Ore.Sporadic.J3.Cl9A
public import LeanEval.Ore.Sporadic.J3.Cl9B
public import LeanEval.Ore.Sporadic.J3.Cl9C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab9 : ∀ z < 20520, rT T9 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 14513 1923 4719 1858 z :=
  forall_of_halves tabA9 tabB9

@[expose] noncomputable def R9 : ↥J3Groups.P :=
  ⟨Rel 14513 1923 4719 1858, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R9_comm : R9 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R9_cent : Nat.card (Subgroup.centralizer ({R9} : Set ↥J3Groups.P)) ≤ 27 :=
  J3_cent_le (T := T9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab9 (by norm_num) iter9 idx9 cnt9

theorem R9_ne : R9 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab9 (Nat.ne_of_beq_eq_false ne9)

theorem R9_ord : orderOf (R9).1 = 9 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab9) (by norm_num) (by norm_num) ord1_9 ord2_9

end CertificateChecks.KernelSpor.J3CGlue
