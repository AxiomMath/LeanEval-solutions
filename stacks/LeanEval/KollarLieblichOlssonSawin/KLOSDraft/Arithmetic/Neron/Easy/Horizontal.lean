module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.StalkPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreStalk
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericPointDirectImage

set_option maxSynthPendingDepth 3

/-!
# A line bundle trivial on the generic fibre has a generic section that is a basis at every
horizontal point (helper for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

open Stacks.EtaleCohomology in
/-- **Spreading a trivialization of the generic fibre to the generic stalk.** Let `π : T ⟶ U` be a
dominant morphism of integral schemes and `L` an invertible module on `T` whose pullback to the
generic fibre is trivial. Then there is a basis `σ` of the stalk of `L` at the generic point of
`T` which is, at every point `z` of `T` lying over the generic point of `U`, the image of a basis of
the stalk `L_z`. -/
theorem exists_horizontal_stalk {T U : Scheme.{u}} [IsIntegral T] [IsIntegral U] (π : T ⟶ U)
    [IsDominant π] (L : T.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatIsSheaf L)
    (h0 : Stacks.SheafOfModules.pullbackPicardClass
      (pullback.fst π (genericPointInclusion U)) L hL = 0) :
    ∃ σ : L.presheaf.stalk (genericPoint T),
      Stacks.Divisors.IsStalkBasis L (genericPoint T) σ ∧
      ∀ z : T, π.base z = genericPoint U → ∃ m : L.presheaf.stalk z,
        Stacks.Divisors.IsStalkBasis L z m ∧ Stacks.Divisors.toGenericStalk L z m = σ := by
  have hLinv : AlgebraicGeometry.SheafOfModules.IsInvertible T.sheaf.obj T.ringCatSheaf.property
      L := hL
  have hM : Stacks.SheafOfModules.IsInvertible (pullback π (genericPointInclusion U)).presheaf
      (pullback π (genericPointInclusion U)).ringCatIsSheaf
      ((Scheme.Modules.pullback (pullback.fst π (genericPointInclusion U))).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible
      (pullback.fst π (genericPointInclusion U)).toLRSHom.toShHom L
  have hM0 : (pullback π (genericPointInclusion U)).picardClass
      ((Scheme.Modules.pullback (pullback.fst π (genericPointInclusion U))).obj L) hM = 0 := h0
  obtain ⟨n, hn⟩ := exists_global_frame _ hM hM0
  have hiso : ∀ x : (pullback π (genericPointInclusion U) : Scheme.{u}),
      IsIso ((pullback.fst π (genericPointInclusion U)).stalkMap x) := fun x =>
    isIso_stalkMap_pullback_fst_genericPointInclusion U π x
  obtain ⟨back, hbasis, hspec⟩ := exists_back (pullback.fst π (genericPointInclusion U)) L hiso n hn
  have hrange : ∀ z : T, π.base z = genericPoint U →
      ∃ x : (pullback π (genericPointInclusion U) : Scheme.{u}),
        (pullback.fst π (genericPointInclusion U)).base x = z := by
    intro z hz
    have : z ∈ Set.range (pullback.fst π (genericPointInclusion U)).base := by
      rw [Scheme.Pullback.range_fst]
      show π.base z ∈ Set.range (genericPointInclusion U).base
      rw [genericPointInclusion, Scheme.range_fromSpecStalk, hz]
      exact specializes_rfl
    exact this
  have hθ : π.base (genericPoint T) = genericPoint U :=
    Stacks.Divisors.base_genericPoint_of_isDominant π
  obtain ⟨θ', hθ'⟩ := hrange _ hθ
  have hemb := (pullback.fst π (genericPointInclusion U)).isEmbedding
  have hLtriv : ∀ t : T, Stacks.Divisors.IsTrivializedNear L t := fun t =>
    haveI : SheafOfModules.IsInvertible T.presheaf T.ringCatIsSheaf L := hL
    Stacks.Divisors.isTrivializedNear_of_isInvertible L t
  refine ⟨Stacks.Divisors.toGenericStalk L _ (back θ'),
    (hbasis θ').toGenericStalk (hLtriv _), fun z hz => ?_⟩
  obtain ⟨z', rfl⟩ := hrange z hz
  have hspz : θ' ⤳ z' := by
    rw [← hemb.toIsInducing.specializes_iff, hθ']
    exact (genericPoint_spec T).specializes trivial
  refine ⟨back z', hbasis z', ?_⟩
  have h1 := hspec θ' z' hspz
  unfold Stacks.Divisors.toGenericStalk
  rw [← h1]
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

end KLOS.Neron

end
