module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections

set_option maxSynthPendingDepth 3

/-!
# The constant field of a proper integral scheme over a field

For `f : X ⟶ Spec K` proper with `X` integral, the ring `Γ(X, ⊤)` is a field `κ_X`, finite over `K`,
and `X ⟶ Spec κ_X` is the canonical structure morphism `X.toSpecΓ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

instance {X : Scheme.{u}} [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Nonempty.some inferInstance, trivial⟩⟩

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- The constant field `κ_X = Γ(X, ⊤)` of `X`, as a type depending on the structure morphism
`f : X ⟶ Spec K`. -/
def constantField (f : X ⟶ Spec (.of K)) : Type u := Γ(X, ⊤)

namespace constantField

variable (f : X ⟶ Spec (.of K))

instance : CommRing (constantField f) := inferInstanceAs (CommRing Γ(X, ⊤))

instance : Algebra K (constantField f) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra

theorem algebraMap_eq : algebraMap K (constantField f) =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom := rfl

theorem isField [IsIntegral X] [IsProper f] : IsField (constantField f) :=
  isField_of_universallyClosed K f

/-- `κ_X` is a field when `X` is integral and proper over a field. -/
instance field [IsIntegral X] [IsProper f] : Field (constantField f) :=
  (isField f).toField

instance moduleFinite [IsProper f] : Module.Finite K (constantField f) :=
  Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper K f

/-- The structure morphism `X ⟶ Spec κ_X`. -/
def toSpec [IsIntegral X] [IsProper f] : X ⟶ Spec (.of (constantField f)) := X.toSpecΓ

theorem toSpec_comp [IsIntegral X] [IsProper f] :
    toSpec f ≫ Spec.map (CommRingCat.ofHom (algebraMap K (constantField f))) = f := by
  show X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

instance [IsIntegral X] [IsProper f] : Algebra (constantField f) X.functionField :=
  inferInstanceAs (Algebra Γ(X, ⊤) X.functionField)

theorem algebraMap_functionField_eq [IsIntegral X] [IsProper f] (s : constantField f) :
    algebraMap (constantField f) X.functionField s = X.germToFunctionField ⊤ s := rfl

end constantField

end KLOS

end
