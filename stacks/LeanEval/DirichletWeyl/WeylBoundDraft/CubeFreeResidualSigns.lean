module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeResidualAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFourResidualSign
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubeFreeQuadraticResidualSign

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreeResidualSigns

/-- All exact cube-free primitive nonprincipal LOW residuals are nonnegative. -/
theorem low : CubeFreeMomentSigns.LowResidualNonnegative := by
  apply CubeFreeResidualAssembly.low
  · intro q _ hq χ hp hn hs T hT
    exact OriginalCubeFreeQuadraticResidualSign.low χ hq hp hn hs T hT
  · intro m _ hm ho χ hp _ hs T hT
    exact OriginalFourResidualSign.low χ hm ho hp hs T hT

/-- All exact cube-free primitive nonprincipal SHORT residuals are nonnegative. -/
theorem short : CubeFreeMomentSigns.ShortResidualNonnegative := by
  apply CubeFreeResidualAssembly.short
  · intro q _ hq χ hp hn hs T Δ hΔ hT
    exact OriginalCubeFreeQuadraticResidualSign.short χ hq hp hn hs T Δ hΔ hT
  · intro m _ hm ho χ hp _ hs T Δ hΔ hT
    exact OriginalFourResidualSign.short χ hm ho hp hs T Δ hΔ hT

end DirichletWeylBound.CubeFreeResidualSigns
