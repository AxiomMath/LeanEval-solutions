module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

set_option maxSynthPendingDepth 3

/-!
# A monomorphism whose points form a subgroup is a subgroup object

(Copy of `KLOSDraft/AbelianVariety/SubGrp.lean` from branch `agents/4e5a3f64-...` (klos-av-B), moved to
namespace `KLOS.AV.Poincare` to avoid clashing; merge by deleting one copy.)

If `i : Z ⟶ B` is a monomorphism into a group object `B` such that for every `T` the set of
`a ≫ i` (`a : T ⟶ Z`) is a subgroup of `Hom(T, B)`, then `Z` is a group object and `i` a
homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u

namespace KLOS.AV.Poincare

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The subgroup of `Hom(T, B)` of morphisms factoring through `i`. -/
def pointsSubgroup {B Z : C} [GrpObj B] (i : Z ⟶ B)
    (hmul : ∀ (T : C) (a b : T ⟶ Z), ∃ c : T ⟶ Z, c ≫ i = (a ≫ i) * (b ≫ i))
    (hone : ∀ T : C, ∃ c : T ⟶ Z, c ≫ i = 1)
    (hinv : ∀ (T : C) (a : T ⟶ Z), ∃ c : T ⟶ Z, c ≫ i = (a ≫ i)⁻¹) (T : C) :
    Subgroup (T ⟶ B) where
  carrier := {f | ∃ a : T ⟶ Z, a ≫ i = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := hmul T a b
    exact ⟨c, hc⟩
  one_mem' := hone T
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact hinv T a

variable {B Z : C} [GrpObj B] (i : Z ⟶ B) [Mono i]
  (hmul : ∀ (T : C) (a b : T ⟶ Z), ∃ c : T ⟶ Z, c ≫ i = (a ≫ i) * (b ≫ i))
  (hone : ∀ T : C, ∃ c : T ⟶ Z, c ≫ i = 1)
  (hinv : ∀ (T : C) (a : T ⟶ Z), ∃ c : T ⟶ Z, c ≫ i = (a ≫ i)⁻¹)

/-- The presheaf of groups `T ↦ {a ≫ i}`. -/
def pointsPresheaf : Cᵒᵖ ⥤ GrpCat.{v} where
  obj T := GrpCat.of (pointsSubgroup i hmul hone hinv T.unop)
  map {T T'} g := GrpCat.ofHom
    { toFun := fun x => ⟨g.unop ≫ x.1, by obtain ⟨_, a, ha⟩ := x; exact ⟨g.unop ≫ a, by simp [ha]⟩⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' := fun x y => Subtype.ext (MonObj.comp_mul _ _ _) }
  map_id T := by ext; simp
  map_comp f g := by ext; simp

/-- `Z` represents `pointsPresheaf`. -/
def pointsRepresentableBy :
    (pointsPresheaf i hmul hone hinv ⋙ forget GrpCat).RepresentableBy Z where
  homEquiv {T} := Equiv.ofBijective
    (fun a : T ⟶ Z => (⟨a ≫ i, a, rfl⟩ : pointsSubgroup i hmul hone hinv T))
    ⟨fun a b h => by simpa [cancel_mono] using congr_arg Subtype.val h,
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  homEquiv_comp f g := Subtype.ext (Category.assoc _ _ _)

lemma pointsRepresentableBy_homEquiv'_val {T : C} (a : T ⟶ Z) :
    ((pointsRepresentableBy i hmul hone hinv).homEquiv' a).1 = a ≫ i := rfl

include hmul hone hinv in
theorem exists_grpObj_isMonHom : ∃ _ : GrpObj Z, IsMonHom i := by
  letI := GrpObj.ofRepresentableBy Z _ (pointsRepresentableBy i hmul hone hinv)
  refine ⟨this, ⟨?_, ?_⟩⟩
  · have h := congr_arg Subtype.val ((pointsRepresentableBy i hmul hone hinv).homEquiv'.apply_symm_apply
      (1 : (pointsPresheaf i hmul hone hinv ⋙ forget GrpCat).obj (Opposite.op (𝟙_ C))))
    rw [pointsRepresentableBy_homEquiv'_val] at h
    refine h.trans (Eq.trans (b := (1 : 𝟙_ C ⟶ B)) rfl ?_)
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  · have h := congr_arg Subtype.val ((pointsRepresentableBy i hmul hone hinv).homEquiv'.apply_symm_apply
      ((pointsRepresentableBy i hmul hone hinv).homEquiv' (fst Z Z) *
        (pointsRepresentableBy i hmul hone hinv).homEquiv' (snd Z Z)))
    rw [pointsRepresentableBy_homEquiv'_val] at h
    refine h.trans (Eq.trans (b := (fst Z Z ≫ i) * (snd Z Z ≫ i)) rfl ?_)
    rw [Hom.mul_def]
    congr 1
    ext <;> simp

end KLOS.AV.Poincare

end
