module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# `A ⊗ₖ Ω` as a filtered colimit over finitely generated subalgebras

For a field `k`, a `k`-algebra `A` and a field extension `Ω` of `k`, the system of finitely
generated `k`-subalgebras `S ≤ Ω` is directed, and `A ⊗ₖ Ω` is its filtered colimit of the rings
`A ⊗ₖ S`.

## Main results
* `KLOS.Descent.FGSub` : the directed poset of finitely generated subalgebras of `Ω`.
* `KLOS.Descent.tensorFun` : the diagram `S ↦ A ⊗ₖ S`.
* `KLOS.Descent.tensorCoconeIsColimit` : `A ⊗ₖ Ω` is the colimit of this diagram.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace KLOS.Descent

variable (k A Ω : Type u) [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω]

/-- finitely generated `k`-subalgebras of `Ω`, as a poset. -/
abbrev FGSub := {S : Subalgebra k Ω // S.FG}

instance : IsDirected (FGSub k Ω) (· ≤ ·) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, S.2.sup T.2⟩, (le_sup_left : S.1 ≤ S.1 ⊔ T.1),
    (le_sup_right : T.1 ≤ S.1 ⊔ T.1)⟩⟩

instance : Nonempty (FGSub k Ω) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩

/-- `S ↦ A ⊗_k S` -/
def tensorFun : FGSub k Ω ⥤ CommRingCat.{u} where
  obj S := CommRingCat.of (TensorProduct k A S.1)
  map {S T : FGSub k Ω} h := CommRingCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id k A) (Subalgebra.inclusion (leOfHom h))).toRingHom
  map_id S := by
    apply CommRingCat.hom_ext
    have : Subalgebra.inclusion (le_refl S.1) = AlgHom.id k S.1 := by ext; rfl
    simp [this, Algebra.TensorProduct.map_id]
  map_comp {S T U : FGSub k Ω} f g := by
    apply CommRingCat.hom_ext
    have : Subalgebra.inclusion (leOfHom (f ≫ g)) =
        (Subalgebra.inclusion (leOfHom g)).comp (Subalgebra.inclusion (leOfHom f)) := by
      ext; rfl
    simp only [this, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    have h2 := Algebra.TensorProduct.map_comp (AlgHom.id k A) (AlgHom.id k A)
      (Subalgebra.inclusion (leOfHom g)) (Subalgebra.inclusion (leOfHom f))
    rw [AlgHom.comp_id] at h2
    rw [h2]
    rfl

/-- the cocone `A ⊗ S → A ⊗ Ω`. -/
def tensorCocone : Cocone (tensorFun k A Ω) where
  pt := CommRingCat.of (TensorProduct k A Ω)
  ι :=
  { app := fun S => (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k A) S.1.val).toRingHom :
        (tensorFun k A Ω).obj S ⟶ CommRingCat.of (TensorProduct k A Ω))
    naturality := fun {S T} h => by
      apply CommRingCat.hom_ext
      have h2 := Algebra.TensorProduct.map_comp (AlgHom.id k A) (AlgHom.id k A)
        T.1.val (Subalgebra.inclusion (leOfHom h))
      rw [AlgHom.comp_id] at h2
      have : T.1.val.comp (Subalgebra.inclusion (leOfHom h)) = S.1.val := by ext; rfl
      rw [this] at h2
      simp only [tensorFun, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
        CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      exact (congrArg AlgHom.toRingHom h2).symm }

theorem tensorCocone_app_apply (S : FGSub k Ω) (x : TensorProduct k A S.1) :
    (tensorCocone k A Ω).ι.app S x = Algebra.TensorProduct.map (AlgHom.id k A) S.1.val x := rfl

theorem tensorCocone_injective (S : FGSub k Ω) : Function.Injective ((tensorCocone k A Ω).ι.app S) := by
  intro x y hxy
  have hxy' : Algebra.TensorProduct.map (AlgHom.id k A) S.1.val x =
      Algebra.TensorProduct.map (AlgHom.id k A) S.1.val y := hxy
  have hinj : Function.Injective (LinearMap.lTensor A S.1.val.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  exact hinj hxy'

theorem tensorCocone_map_apply {S T : FGSub k Ω} (h : S ≤ T) (y : TensorProduct k A S.1) :
    (tensorCocone k A Ω).ι.app T ((tensorFun k A Ω).map (homOfLE h) y) =
      (tensorCocone k A Ω).ι.app S y := by
  have := (tensorCocone k A Ω).w (homOfLE h)
  exact congrArg (fun φ => φ y) (congrArg (fun φ => (CommRingCat.Hom.hom φ)) this)

theorem tensorCocone_surj (x : TensorProduct k A Ω) :
    ∃ (S : FGSub k Ω) (y : TensorProduct k A S.1), (tensorCocone k A Ω).ι.app S y = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⟨⊥, Subalgebra.fg_bot⟩, 0, map_zero _⟩
  | tmul a w =>
    refine ⟨⟨Algebra.adjoin k {w}, ⟨{w}, by simp⟩⟩,
      a ⊗ₜ ⟨w, Algebra.subset_adjoin rfl⟩, ?_⟩
    rfl
  | add x y hx hy =>
    obtain ⟨S, u, hu⟩ := hx
    obtain ⟨T, v, hv⟩ := hy
    let U : FGSub k Ω := ⟨S.1 ⊔ T.1, S.2.sup T.2⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, (tensorFun k A Ω).map (homOfLE hSU) u + (tensorFun k A Ω).map (homOfLE hTU) v, ?_⟩
    rw [map_add, tensorCocone_map_apply, tensorCocone_map_apply, hu, hv]
    rfl

/-- The cocone of `S ↦ S ⊗[k] A` over finitely generated subalgebras `S` of `Ω` is a colimit cocone in `CommRingCat`, with vertex `Ω ⊗[k] A`. -/
noncomputable def tensorCoconeIsColimit : IsColimit (tensorCocone k A Ω) := by
  haveI : PreservesColimitsOfShape (FGSub k Ω) (forget CommRingCat.{u}) := inferInstance
  haveI : ReflectsColimitsOfShape (FGSub k Ω) (forget CommRingCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  apply isColimitOfReflects (forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨S, y, hy⟩ := tensorCocone_surj k A Ω x
    exact ⟨S, y, hy.symm⟩
  · intro S T x y hxy
    let U : FGSub k Ω := ⟨S.1 ⊔ T.1, S.2.sup T.2⟩
    have hSU : S ≤ U := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
    have hTU : T ≤ U := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
    refine ⟨U, homOfLE hSU, homOfLE hTU, tensorCocone_injective k A Ω U ?_⟩
    exact (tensorCocone_map_apply k A Ω hSU x).trans (hxy.trans (tensorCocone_map_apply k A Ω hTU y).symm)

end KLOS.Descent
end
