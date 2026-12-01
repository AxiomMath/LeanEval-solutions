module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl8D
public import LeanEval.Ore.Sporadic.J3.Cl8A
public import LeanEval.Ore.Sporadic.J3.Cl8B
public import LeanEval.Ore.Sporadic.J3.Cl8C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab8 : ∀ z < 20520, rT T8 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 18185 259 6434 2423 z :=
  forall_of_halves tabA8 tabB8

@[expose] noncomputable def R8 : ↥J3Groups.P :=
  ⟨Rel 18185 259 6434 2423, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R8_comm : R8 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R8_cent : Nat.card (Subgroup.centralizer ({R8} : Set ↥J3Groups.P)) ≤ 15 :=
  J3_cent_le (T := T8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab8 (by norm_num) iter8 idx8 cnt8

theorem R8_ne : R8 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab8 (Nat.ne_of_beq_eq_false ne8)

theorem R8_ord : orderOf (R8).1 = 15 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab8) (by norm_num) (by norm_num) ord1_8 ord2_8

end CertificateChecks.KernelSpor.J3CGlue
