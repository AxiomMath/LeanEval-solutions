module

public import LeanEval.Ore.Lie.TwistedE6.G.PropVec

/-!
# ²E₆ propagation: existence of the base vectors for the two orbit–orbit edges
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Minuscule

theorem edgeVec_01 : EdgeVec ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨12, by decide⟩ := by decide +kernel
theorem edgeVec_10 : EdgeVec ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ := by decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
