module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDim1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDim2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyDim3

set_option maxSynthPendingDepth 3

/-!
# Dimension theory for families (umbrella file)

This file only re-exports `FamilyDim1`, `FamilyDim2` and `FamilyDim3`, which contain the dimension
statements for families of schemes over a field used in the reconstruction package: invariance of
topological Krull dimension under field extension for geometrically integral finite type schemes,
the bound for the dimension of a total space in terms of a component and a fibre, and the fact that
the zero scheme of a section on a reduced scheme is an effective Cartier divisor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

end KLOS.Family

end
