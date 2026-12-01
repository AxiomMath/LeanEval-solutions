module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Model

set_option maxSynthPendingDepth 3

/-!
# `IsRegularModel` (Weil-free copy, moved out of `Statements.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Descent.Lnt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} (cb : Cb ⟶ Spec (.of k))

/-- The properties of the output of `exists_regularProjectiveModel`. -/
structure IsRegularModel (j : U ⟶ Cb) (π : T ⟶ U) {S : Scheme.{u}} (f : S ⟶ Spec (.of k))
    (p : S ⟶ Cb) (ι : T ⟶ S) : Prop where
  integral : IsIntegral S
  regular : AlgebraicGeometry.IsRegular S
  projective : KLOS.LeanEvalDefs.IsProjectiveHom f
  comp : p ≫ cb = f
  openImmersion : IsOpenImmersion ι
  pullback : CategoryTheory.IsPullback ι π p j
  flat : Flat p
  bijective : ∀ V : Cb.Opens, Function.Bijective (p.app V).hom

end KLOS.Descent.Lnt

end
