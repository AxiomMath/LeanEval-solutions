module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchCore

@[expose] public section

/-! Independent outer-row certificates 0--7 for `degreeSeven_modelA_check`. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

def degreeSevenModelACandidates : List (Equiv.Perm (Fin 7)) :=
  [1,
   Equiv.swap 3 4 * Equiv.swap 5 6,
   Equiv.swap 3 5 * Equiv.swap 4 6,
   Equiv.swap 3 6 * Equiv.swap 4 5,
   Equiv.swap 1 3 * Equiv.swap 2 4,
   Equiv.swap 1 4 * Equiv.swap 2 5,
   Equiv.swap 1 5 * Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 2 6,
   Equiv.swap 0 2 * Equiv.swap 1 6,
   Equiv.swap 0 3 * Equiv.swap 2 5,
   Equiv.swap 0 3 * Equiv.swap 1 4,
   Equiv.swap 0 4 * Equiv.swap 2 3,
   Equiv.swap 0 4 * Equiv.swap 1 5,
   Equiv.swap 0 5 * Equiv.swap 2 4,
   Equiv.swap 0 5 * Equiv.swap 1 3,
   Equiv.swap 0 6 * Equiv.swap 1 2]

private theorem degreeSevenModelACandidates_eq :
    compatibleInvolutions model7A.x = degreeSevenModelACandidates := by
  decide +kernel

theorem degreeSeven_modelA_check_block_0 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 0 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_1 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 1 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_2 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 2 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_3 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 3 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_4 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 4 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_5 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 5 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_6 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 6 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

theorem degreeSeven_modelA_check_block_7 :
    checkNormalFormRows 0 model7A.x (compatibleInvolutions model7A.x)
      (normalFormRowBlock 2 7 (compatibleInvolutions model7A.x))
      degreeSevenModels = true := by
  simp only [degreeSevenModelACandidates_eq]
  decide +kernel

end

end Submission.Section7LowIndexSearch

