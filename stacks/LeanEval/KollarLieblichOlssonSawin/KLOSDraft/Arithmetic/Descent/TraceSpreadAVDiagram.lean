module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# `Spec L` as the limit of `Spec K` over the finite subextensions `K ⊆ L` of an algebraic `L/k₀`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L]

/-- finite subextensions of `L/k₀`, as a poset. -/
abbrev FinSub := {K : IntermediateField k₀ L // FiniteDimensional k₀ K}

instance : Nonempty (FinSub k₀ L) := ⟨⟨⊥, inferInstance⟩⟩

/-- the join of two finite subextensions. -/
def finSubSup (K K' : FinSub k₀ L) : FinSub k₀ L :=
  ⟨K.1 ⊔ K'.1, by
    haveI := K.2; haveI := K'.2; exact IntermediateField.finiteDimensional_sup _ _⟩

theorem le_finSubSup_left (K K' : FinSub k₀ L) : K ≤ finSubSup k₀ L K K' :=
  (le_sup_left : K.1 ≤ K.1 ⊔ K'.1)

theorem le_finSubSup_right (K K' : FinSub k₀ L) : K' ≤ finSubSup k₀ L K K' :=
  (le_sup_right : K'.1 ≤ K.1 ⊔ K'.1)

instance : IsDirected (FinSub k₀ L) (· ≤ ·) :=
  ⟨fun K K' => ⟨finSubSup k₀ L K K', le_finSubSup_left k₀ L K K', le_finSubSup_right k₀ L K K'⟩⟩

/-- `K ↦ K` as a diagram of rings. -/
def finSubRing : FinSub k₀ L ⥤ CommRingCat.{u} where
  obj K := CommRingCat.of K.1
  map {K K'} h := CommRingCat.ofHom (IntermediateField.inclusion (leOfHom h)).toRingHom
  map_id K := by ext x; rfl
  map_comp {K K' K''} f g := by ext x; rfl

/-- the cocone `K → L`. -/
def finSubCocone : Cocone (finSubRing k₀ L) where
  pt := CommRingCat.of L
  ι :=
  { app := fun K => CommRingCat.ofHom (K.1.val : K.1 →ₐ[k₀] L).toRingHom
    naturality := fun {K K'} h => by ext x; rfl }

theorem finSubCocone_app_apply (K : FinSub k₀ L) (x : K.1) :
    (finSubCocone k₀ L).ι.app K x = (x : L) := rfl

/-- `L` is the colimit of its finite subextensions when `L/k₀` is algebraic. -/
def finSubCoconeIsColimit [Algebra.IsAlgebraic k₀ L] : IsColimit (finSubCocone k₀ L) := by
  haveI : PreservesColimitsOfShape (FinSub k₀ L) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FinSub k₀ L) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    let x' : L := x
    refine ⟨⟨IntermediateField.adjoin k₀ {x'}, ?_⟩,
      ⟨x', IntermediateField.mem_adjoin_simple_self k₀ x'⟩, rfl⟩
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x').isIntegral
  · intro K K' x y hxy
    refine ⟨finSubSup k₀ L K K', homOfLE (le_finSubSup_left k₀ L K K'),
      homOfLE (le_finSubSup_right k₀ L K K'), ?_⟩
    apply Subtype.ext
    exact hxy

/-- the diagram `K ↦ Spec K`. -/
def finSubDiagram : (FinSub k₀ L)ᵒᵖ ⥤ Scheme.{u} := (finSubRing k₀ L).op ⋙ Scheme.Spec

/-- the cone with vertex `Spec L`. -/
def finSubCone : Cone (finSubDiagram k₀ L) := Scheme.Spec.mapCone (finSubCocone k₀ L).op

/-- `Spec L = lim Spec K`. -/
def finSubConeIsLimit [Algebra.IsAlgebraic k₀ L] : IsLimit (finSubCone k₀ L) :=
  isLimitOfPreserves Scheme.Spec (finSubCoconeIsColimit k₀ L).op

instance (i j : (FinSub k₀ L)ᵒᵖ) (f : i ⟶ j) : IsAffineHom ((finSubDiagram k₀ L).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map ((finSubRing k₀ L).map f.unop)))

instance (i : (FinSub k₀ L)ᵒᵖ) : CompactSpace ((finSubDiagram k₀ L).obj i) :=
  inferInstanceAs (CompactSpace (Spec ((finSubRing k₀ L).obj i.unop)))

instance (i : (FinSub k₀ L)ᵒᵖ) : QuasiSeparatedSpace ((finSubDiagram k₀ L).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec ((finSubRing k₀ L).obj i.unop)))

end KLOS.Descent

end
