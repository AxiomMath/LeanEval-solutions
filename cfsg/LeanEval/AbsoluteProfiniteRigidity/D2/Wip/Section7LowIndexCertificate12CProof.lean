module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCertificate12CRows0
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCertificate12CRows1
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexCertificate12CRows2

@[expose] public section

/-! Assembly of the row-wise certificate for low-index model 12C. -/

namespace Submission.Section7LowIndexCertificates

open Submission.Section7CocycleLinear
open Submission.Section7LowIndexModels

noncomputable section

private theorem table12C_cocycleCertificate :
    HasCocycleCertificate 7 permutation12C residual12C := by
  refine ⟨extract12C, correct12C, ?_⟩
  rintro ⟨g, i⟩ j
  fin_cases g
  · fin_cases i
    · exact model12C_row_0_0 j
    · exact model12C_row_0_1 j
    · exact model12C_row_0_2 j
    · exact model12C_row_0_3 j
    · exact model12C_row_0_4 j
    · exact model12C_row_0_5 j
    · exact model12C_row_0_6 j
    · exact model12C_row_0_7 j
    · exact model12C_row_0_8 j
    · exact model12C_row_0_9 j
    · exact model12C_row_0_10 j
    · exact model12C_row_0_11 j
  · fin_cases i
    · exact model12C_row_1_0 j
    · exact model12C_row_1_1 j
    · exact model12C_row_1_2 j
    · exact model12C_row_1_3 j
    · exact model12C_row_1_4 j
    · exact model12C_row_1_5 j
    · exact model12C_row_1_6 j
    · exact model12C_row_1_7 j
    · exact model12C_row_1_8 j
    · exact model12C_row_1_9 j
    · exact model12C_row_1_10 j
    · exact model12C_row_1_11 j
  · fin_cases i
    · exact model12C_row_2_0 j
    · exact model12C_row_2_1 j
    · exact model12C_row_2_2 j
    · exact model12C_row_2_3 j
    · exact model12C_row_2_4 j
    · exact model12C_row_2_5 j
    · exact model12C_row_2_6 j
    · exact model12C_row_2_7 j
    · exact model12C_row_2_8 j
    · exact model12C_row_2_9 j
    · exact model12C_row_2_10 j
    · exact model12C_row_2_11 j

theorem model12C_cocycleCertificate :
    HasCocycleCertificate 7
      (generatorPermutation model12C.x model12C.y model12C.z) residual12C := by
  rw [← permutation12C_eq_model]
  exact table12C_cocycleCertificate

end

end Submission.Section7LowIndexCertificates

