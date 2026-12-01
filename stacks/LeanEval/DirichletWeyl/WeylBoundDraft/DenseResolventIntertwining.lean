module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.DenseResolventIntertwining
variable {𝕜 H K : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- A resolvent intertwining identity on a dense shifted test range extends to the whole space. -/
theorem extend {ι : Type*} (test shifted : ι → H) (hshift : DenseRange shifted)
    (J : H →L[𝕜] K) (R : K →L[𝕜] K) (S : H →L[𝕜] H)
    (hR : ∀ i, R (J (shifted i)) = J (test i))
    (hS : ∀ i, S (shifted i) = test i) :
    R.comp J = J.comp S := by
  apply DFunLike.coe_injective
  apply hshift.equalizer (R.comp J).continuous (J.comp S).continuous
  funext i
  change R (J (shifted i)) = J (S (shifted i))
  rw [hR, hS]

end DirichletWeylBound.DenseResolventIntertwining
