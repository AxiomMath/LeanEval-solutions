module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelAExplicitFrontierUpper
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7LowIndexSearchDegree12ModelBExplicitFrontierUpper

@[expose] public section

/-! Aggregate logical certificate for the two difficult degree-12 normals. -/

namespace Submission.Section7LowIndexSearch

open Submission.Section7InvolutionMatching
open Submission.Section7LowIndexModels

noncomputable section

theorem degreeTwelve_explicitHardNormal_outcome
    (x y z : Equiv.Perm (Fin 12))
    (hx : x = model12A.x ∨ x = model12B.x)
    (hy : y ∈ compatibleInvolutions x)
    (hz : z ∈ compatibleInvolutions x)
    (hyz : (y * z) ^ 3 = 1) :
    NormalFormLogicalOutcome ⟨x, y, z⟩ degreeTwelveModels := by
  rcases hx with rfl | rfl
  · exact degreeTwelve_modelA_explicitUpperGrid_outcome y z hy hz hyz
  · exact degreeTwelve_modelB_explicitUpperGrid_outcome y z hy hz hyz

end

end Submission.Section7LowIndexSearch
