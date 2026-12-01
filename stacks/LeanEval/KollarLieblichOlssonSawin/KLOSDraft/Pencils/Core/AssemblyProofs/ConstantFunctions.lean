module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField

set_option maxSynthPendingDepth 3

/-!
# Rational functions without poles are constants (for `NPVar`)

On an `NPVar`, a rational function `g` with `ord_y g ≥ 0` for all codimension-one `y` lies in `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem mem_range_of_forall_ord_nonneg (hX : NPVar X k f) {g : X.functionField}
    (hg : ∀ y : CodimOne X, 0 ≤ X.ord g y.1) :
    letI := functionFieldAlgebra f
    g ∈ Set.range (algebraMap k X.functionField) := by
  haveI := hX.isProper
  letI := functionFieldAlgebra f
  have hconst := isConstantField_constantField X hX.normal f
  obtain ⟨s, hs⟩ := (hconst g).mp (Or.inl fun y => hg y)
  haveI : IsScalarTower k (constantField f) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have hfin : Module.Finite k (constantField f) := inferInstance
  have hs' : IsAlgebraic k s := Algebra.IsAlgebraic.isAlgebraic s
  have : IsAlgebraic k g := by
    rw [← hs]
    exact hs'.algebraMap
  exact hX.algClosed g this

end KLOS.Pcore

end
