module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfDefs
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfLspan

/-!
# ²E₆(4) node 0: signed gradings and the level spans (shared definitions)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.TwistedE6G

/-- the signed grading `σ · G2` (`σ = ±1`); `rootOp γ` with `γ (nd 1) = σ` shifts it by exactly `3` -/
@[expose] def Gs (σ : ℤ) : Fin e6Data.d → ℤ := fun a => σ * G2 a

/-- span of the root operators of the `E₆` roots with `α₂`-coefficient `σ` -/
@[expose] abbrev Lsp (k : Type) [Field k] (σ : ℤ) : Submodule k (Module.End k (Fin e6Data.d →₀ k)) :=
  Lspan k σ

/-- endomorphism of a fixed-group element -/
@[expose] def Ef {k : Type} [Field k] {θ : k →+* k} (g : fixedGroup k θ) :
    Module.End k (Fin e6Data.d →₀ k) := e6Data_valid.endo k (g : e6Data_valid.minGroup k)

end CFSG.LeanEval.Ore.TwistedE6Core
