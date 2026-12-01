module

public import LeanEval.Ore.Lie.TwistedE6.G.DirtEntry
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Datum
public import LeanEval.Ore.Lie.TwistedE6.G.DirtGrade

/-!
# ²E₆(4) node 0: the `α₂`-level grading of `V₂₇` (definitions for the fpf proof)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LeanEval.Ore.TwistedE6G

/-- coefficient of `α₂` -/
@[expose] def w2 : (Fin (Tag.rank .E6) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : Fin (Tag.rank .E6) => ℤ) (nd 1)

/-- the grading of the weight basis by `ω₂^∨` (scaled by `det` of the Cartan matrix) -/
@[expose] def G2 : Fin e6Data.d → ℤ := e6Data.fgrade w2

/-- `X` preserves the grading `G` exactly -/
@[expose] def Pres {K : Type*} [Field K] {n : ℕ} (G : Fin n → ℤ) (X : Module.End K (Fin n →₀ K)) :
    Prop := ∀ a b, X (Finsupp.single a 1) b ≠ 0 → G b = G a

/-- every nonzero entry shifts `G` by exactly `s` -/
@[expose] def Ex {K : Type*} [Field K] {n : ℕ} (G : Fin n → ℤ) (s : ℤ)
    (X : Module.End K (Fin n →₀ K)) : Prop := ∀ a b, X (Finsupp.single a 1) b ≠ 0 → G b = G a + s

theorem G2_range : ∀ a, G2 a = -3 ∨ G2 a = 0 ∨ G2 a = 3 := by
  unfold G2 MinData.fgrade
  decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
