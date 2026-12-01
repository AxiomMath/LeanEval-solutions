module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl19D
public import LeanEval.Ore.Sporadic.J3.Cl19A
public import LeanEval.Ore.Sporadic.J3.Cl19B
public import LeanEval.Ore.Sporadic.J3.Cl19C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab19 : ∀ z < 20520, rT T19 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 7443 900 16318 2200 z :=
  forall_of_halves tabA19 tabB19

@[expose] noncomputable def R19 : ↥J3Groups.P :=
  ⟨Rel 7443 900 16318 2200, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R19_comm : R19 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R19_cent : Nat.card (Subgroup.centralizer ({R19} : Set ↥J3Groups.P)) ≤ 1920 :=
  J3_cent_le (T := T19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab19 (by norm_num) iter19 idx19 cnt19

theorem R19_ne : R19 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab19 (Nat.ne_of_beq_eq_false ne19)

theorem R19_ord : orderOf (R19).1 = 2 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab19) (by norm_num) (by norm_num) ord1_19 ord2_19

end CertificateChecks.KernelSpor.J3CGlue
