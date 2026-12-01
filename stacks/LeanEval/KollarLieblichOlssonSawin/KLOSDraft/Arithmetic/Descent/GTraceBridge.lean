module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GPoints

set_option maxSynthPendingDepth 3

/-!
# Generalised base: the base change `J̄` of `J/Ab` to `Ā = k̄ ⊗_k Ab` (port of the part of
`TraceBridge.lean` that the glue needs)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab]

/-- The base change `J̄` of `J/Ab` to `Ā = k̄ ⊗_k Ab`. -/
abbrev Jbar (kbar : Type u) [Field kbar] [Algebra k kbar]
    (J : Over (Spec (CommRingCat.of Ab))) :
    Over (Spec (CommRingCat.of (kbar ⊗[k] Ab))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : Ab →ₐ[k] kbar ⊗[k] Ab).toRingHom))).obj J

instance Jbar.grp (kbar : Type u) [Field kbar] [Algebra k kbar]
    (J : Over (Spec (CommRingCat.of Ab))) [GrpObj J] : GrpObj (Jbar (k := k) kbar J) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : Ab →ₐ[k] kbar ⊗[k] Ab).toRingHom))).mapGrp.obj
      (.mk J)).grp

end KLOS.Descent.G

end
