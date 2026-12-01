module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Order.CompletePartialOrder
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadMorphismAux1

set_option maxSynthPendingDepth 3

/-!
# An algebraic extension is the filtered colimit of its finite subextensions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

variable (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L]

/-- finite intermediate fields of `L / K`, as a poset. -/
abbrev FinSubFld := {K₂ : IntermediateField K L // FiniteDimensional K K₂}

instance : IsDirected (FinSubFld K L) (· ≤ ·) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, by
      haveI := S.2
      haveI := T.2
      exact IntermediateField.finiteDimensional_sup S.1 T.1⟩, (le_sup_left : S.1 ≤ S.1 ⊔ T.1),
    (le_sup_right : T.1 ≤ S.1 ⊔ T.1)⟩⟩

instance : Nonempty (FinSubFld K L) := ⟨⟨⊥, inferInstance⟩⟩

/-- `S ↦ S` as a diagram of rings. -/
def fieldFun : FinSubFld K L ⥤ CommRingCat.{u} where
  obj S := CommRingCat.of S.1
  map {S T : FinSubFld K L} h := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h)).toRingHom
  map_id S := by
    apply CommRingCat.hom_ext
    ext x
    rfl
  map_comp {S T U : FinSubFld K L} f g := by
    apply CommRingCat.hom_ext
    ext x
    rfl

/-- the cocone `S → L`. -/
def fieldCocone : Cocone (fieldFun K L) where
  pt := CommRingCat.of L
  ι :=
  { app := fun S => CommRingCat.ofHom S.1.val.toRingHom
    naturality := fun {S T} h => by
      apply CommRingCat.hom_ext
      ext x
      rfl }

theorem fieldCocone_surj [Algebra.IsAlgebraic K L] (x : L) :
    ∃ (S : FinSubFld K L) (y : S.1), (fieldCocone K L).ι.app S y = x := by
  have hx : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  haveI : FiniteDimensional K (IntermediateField.adjoin K {x}) := IntermediateField.finiteDimensional_adjoin (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hx.isIntegral)
  exact ⟨⟨(IntermediateField.adjoin K {x}), inferInstance⟩, ⟨x, IntermediateField.subset_adjoin K {x} rfl⟩, rfl⟩

/-- The cocone of finite subextensions of `L / K` is a colimit cocone in `CommRingCat` when `L / K` is algebraic: `L` is the filtered union of its finite subextensions. -/
def fieldCoconeIsColimit [Algebra.IsAlgebraic K L] : IsColimit (fieldCocone K L) := by
  haveI : PreservesColimitsOfShape (FinSubFld K L) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FinSubFld K L) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨S, y, hy⟩ := fieldCocone_surj K L x
    exact ⟨S, y, hy.symm⟩
  · intro S T x y hxy
    let U : FinSubFld K L := ⟨S.1 ⊔ T.1, by
      haveI := S.2
      haveI := T.2
      exact IntermediateField.finiteDimensional_sup S.1 T.1⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, homOfLE hSU, homOfLE hTU, ?_⟩
    apply Subtype.ext
    exact hxy

end KLOS.Descent

end
