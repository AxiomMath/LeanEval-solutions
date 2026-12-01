module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.NumEqProof.Homogeneity

set_option maxSynthPendingDepth 3

/-!
# Black box for `ampleDegEq_iff` (book 8.9.9.4)

Owner: Bertini cluster (with Picard).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS

-- B-recon: `exists_prime_of_ample` moved to `Linkage/Numerical/External.lean` (so that
-- `exists_ample_prime` can be derived from it there); name unchanged.

end KLOS

end
