module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality

set_option maxSynthPendingDepth 3

/-!
# Base change of the isogeny of a change of variables
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {F K : Type*} [Field F] [Field K] {W₁ W₂ : WeierstrassCurve.Affine F}

theorem map_variableChangeIsogeny (f : F →+* K) (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map f • W₁.map f = W₂.map f) :
    (variableChangeIsogeny C h).map f = variableChangeIsogeny (C.map f) h' := by
  refine Isogeny.ext (CoordinateRing.algHom_ext ?_ ?_)
  · simp [variableChangeEquiv_symm_of_X, VariableChange.inv_def]
  · simp [variableChangeEquiv_symm_root, VariableChange.inv_def]

end RamanujanPetersson.PB
