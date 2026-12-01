module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.Cl5D
public import LeanEval.Ore.Sporadic.J3.Cl5A
public import LeanEval.Ore.Sporadic.J3.Cl5B
public import LeanEval.Ore.Sporadic.J3.Cl5C

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

theorem tab5 : ∀ z < 20520, rT T5 z = commF LJ (PARJ 0) (LABJ 0) (PARJ 1) (LABJ 1) 12828 2217 2621 641 z :=
  forall_of_halves tabA5 tabB5

@[expose] noncomputable def R5 : ↥J3Groups.P :=
  ⟨Rel 12828 2217 2621 641, Rel_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

theorem R5_comm : R5 ∈ commutatorSet ↥J3Groups.P :=
  Rel_comm_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem R5_cent : Nat.card (Subgroup.centralizer ({R5} : Set ↥J3Groups.P)) ≤ 17 :=
  J3_cent_le (T := T5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab5 (by norm_num) iter5 idx5 cnt5

theorem R5_ne : R5 ≠ 1 :=
  Rel_ne_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab5 (Nat.ne_of_beq_eq_false ne5)

theorem R5_ord : orderOf (R5).1 = 17 :=
  J3_order (actN_Rel (by norm_num) (by norm_num) (by norm_num) (by norm_num) tab5) (by norm_num) (by norm_num) ord1_5 ord2_5

end CertificateChecks.KernelSpor.J3CGlue
