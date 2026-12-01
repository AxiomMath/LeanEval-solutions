module

public import LeanEval.Ore.Sporadic.J3.Hub
public import LeanEval.Ore.Sporadic.J3.ClassId
public import LeanEval.Ore.Sporadic.J3.Cl0F
public import LeanEval.Ore.Sporadic.J3.Cl1F
public import LeanEval.Ore.Sporadic.J3.Cl2F
public import LeanEval.Ore.Sporadic.J3.Cl3F
public import LeanEval.Ore.Sporadic.J3.Cl4F
public import LeanEval.Ore.Sporadic.J3.Cl5F
public import LeanEval.Ore.Sporadic.J3.Cl6F
public import LeanEval.Ore.Sporadic.J3.Cl7F
public import LeanEval.Ore.Sporadic.J3.Cl8F
public import LeanEval.Ore.Sporadic.J3.Cl9F
public import LeanEval.Ore.Sporadic.J3.Cl10F
public import LeanEval.Ore.Sporadic.J3.Cl11F
public import LeanEval.Ore.Sporadic.J3.Cl12F
public import LeanEval.Ore.Sporadic.J3.Cl13F
public import LeanEval.Ore.Sporadic.J3.Cl14F
public import LeanEval.Ore.Sporadic.J3.Cl15F
public import LeanEval.Ore.Sporadic.J3.Cl16F
public import LeanEval.Ore.Sporadic.J3.Cl17F
public import LeanEval.Ore.Sporadic.J3.Cl18F
public import LeanEval.Ore.Sporadic.J3.Cl19F
public import LeanEval.Ore.Sporadic.J3.P0_1
public import LeanEval.Ore.Sporadic.J3.P2_3
public import LeanEval.Ore.Sporadic.J3.P5_6
public import LeanEval.Ore.Sporadic.J3.P7_8
public import LeanEval.Ore.Sporadic.J3.P9_10
public import LeanEval.Ore.Sporadic.J3.P9_11
public import LeanEval.Ore.Sporadic.J3.P10_11
public import LeanEval.Ore.Sporadic.J3.P14_15
public import LeanEval.Ore.Sporadic.J3.P16_18
public import CFSG.ClassicalInvolution.SmallCases.Sporadic.J3

/-!
# J3: the commutator set is everything

Every element of the permutation model `J3Groups.P` of `J3` is a commutator: the twenty class
representatives `R0,…,R19` have the stated orders, are pairwise non-conjugate (`J3/P*.lean`) and
the resulting centraliser bound makes the class sizes sum to the group order, so every class meets
the commutator set (Frobenius' class-sum criterion). ATLAS p. 82.
-/

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CertificateChecks.KernelSpor.J3CGlue

open CFSG.KC.Enum CFSG.KS CFSG.KS.PEnum CFSG.KS.PC CFSG.KS.CentReg CertificateChecks.KernelSpor.J3K
  CFSG.ClassicalInvolution

/-- Every element of the permutation model `J3Groups.P` of `J3` is a commutator. -/
theorem J3_commutatorSet : commutatorSet ↥J3Groups.P = Set.univ := by
  let r : Fin 20 → ↥J3Groups.P := ![R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19]
  let c : Fin 20 → ℕ := ![19, 19, 10, 10, 8, 17, 17, 15, 15, 27, 27, 27, 24, 12, 30, 30, 243, 96, 1080, 1920]
  let ordv : Fin 20 → ℕ := ![19, 19, 10, 10, 8, 17, 17, 15, 15, 9, 9, 9, 6, 12, 5, 5, 3, 4, 3, 2]
  have hcard : Nat.card ↥J3Groups.P = 50232960 := CFSG.ClassicalInvolution.J3Proof.card_P3
  have hord : ∀ i, orderOf (r i).1 = ordv i := by
    intro i
    fin_cases i
    · exact R0_ord
    · exact R1_ord
    · exact R2_ord
    · exact R3_ord
    · exact R4_ord
    · exact R5_ord
    · exact R6_ord
    · exact R7_ord
    · exact R8_ord
    · exact R9_ord
    · exact R10_ord
    · exact R11_ord
    · exact R12_ord
    · exact R13_ord
    · exact R14_ord
    · exact R15_ord
    · exact R16_ord
    · exact R17_ord
    · exact R18_ord
    · exact R19_ord
  have hne : ∀ i j, i ≠ j → ¬ IsConj (r i) (r j) := by
    intro i j hij
    by_cases ho : ordv i = ordv j
    · fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact absurd ho (by decide)
          | exact nc0_1
          | exact fun h => nc0_1 h.symm
          | exact nc2_3
          | exact fun h => nc2_3 h.symm
          | exact nc5_6
          | exact fun h => nc5_6 h.symm
          | exact nc7_8
          | exact fun h => nc7_8 h.symm
          | exact nc9_10
          | exact fun h => nc9_10 h.symm
          | exact nc9_11
          | exact fun h => nc9_11 h.symm
          | exact nc10_11
          | exact fun h => nc10_11 h.symm
          | exact nc14_15
          | exact fun h => nc14_15 h.symm
          | exact nc16_18
          | exact fun h => nc16_18 h.symm
    · exact J3_notConj_ord (by rw [hord, hord]; exact ho)
  refine CFSG.LeanEval.Ore.commutatorSet_of_classes_nonid r c ?_ ?_ hne ?_ ?_
  · intro i
    fin_cases i
    · exact R0_comm
    · exact R1_comm
    · exact R2_comm
    · exact R3_comm
    · exact R4_comm
    · exact R5_comm
    · exact R6_comm
    · exact R7_comm
    · exact R8_comm
    · exact R9_comm
    · exact R10_comm
    · exact R11_comm
    · exact R12_comm
    · exact R13_comm
    · exact R14_comm
    · exact R15_comm
    · exact R16_comm
    · exact R17_comm
    · exact R18_comm
    · exact R19_comm
  · intro i
    fin_cases i
    · exact R0_ne
    · exact R1_ne
    · exact R2_ne
    · exact R3_ne
    · exact R4_ne
    · exact R5_ne
    · exact R6_ne
    · exact R7_ne
    · exact R8_ne
    · exact R9_ne
    · exact R10_ne
    · exact R11_ne
    · exact R12_ne
    · exact R13_ne
    · exact R14_ne
    · exact R15_ne
    · exact R16_ne
    · exact R17_ne
    · exact R18_ne
    · exact R19_ne
  · intro i
    fin_cases i
    · exact R0_cent
    · exact R1_cent
    · exact R2_cent
    · exact R3_cent
    · exact R4_cent
    · exact R5_cent
    · exact R6_cent
    · exact R7_cent
    · exact R8_cent
    · exact R9_cent
    · exact R10_cent
    · exact R11_cent
    · exact R12_cent
    · exact R13_cent
    · exact R14_cent
    · exact R15_cent
    · exact R16_cent
    · exact R17_cent
    · exact R18_cent
    · exact R19_cent
  · rw [hcard]
    decide

end CertificateChecks.KernelSpor.J3CGlue
