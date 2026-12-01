module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.P1

set_option maxSynthPendingDepth 3

/-!
# Function field of a scheme of finite type over a field (helpers for N2c)

For an integral scheme `X` with a morphism `f : X ⟶ Spec k` locally of finite type, the function
field `K(X)` is a `k`-algebra, essentially of finite type, and has characteristic `0` if `k` does.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

instance : Nonempty (⊤ : X.Opens) := ⟨⟨(inferInstance : Nonempty X).some, trivial⟩⟩

/-- The structure map `k ⟶ K(X)` induced by `f : X ⟶ Spec k`. -/
def functionFieldHom (f : X ⟶ Spec (.of k)) : k →+* X.functionField :=
  (X.germToFunctionField ⊤).hom.comp (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

theorem functionFieldHom_injective (f : X ⟶ Spec (.of k)) : Function.Injective (functionFieldHom f) :=
  (functionFieldHom f).injective

theorem charZero_functionField_of_hom [CharZero k] (f : X ⟶ Spec (.of k)) :
    CharZero X.functionField :=
  letI := (functionFieldHom f).toAlgebra
  charZero_of_injective_algebraMap (R := k) (functionFieldHom_injective f)

theorem essFiniteType_functionField (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    letI := (functionFieldHom f).toAlgebra
    Algebra.EssFiniteType k X.functionField := by
  letI := (functionFieldHom f).toAlgebra
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
    (x := genericPoint X) trivial
  haveI : Nonempty V := ⟨⟨genericPoint X, hxV⟩⟩
  have hft : RingHom.FiniteType (f.appLE ⊤ V le_top).hom :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ _
  let g : k →+* Γ(X, V) := (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hg : g.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  letI := g.toAlgebra
  haveI : IsScalarTower k Γ(X, V) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show functionFieldHom f x = (X.germToFunctionField V).hom (g x)
    simp [functionFieldHom, g, Scheme.Hom.appLE, Scheme.germToFunctionField]
    generalize (Scheme.ΓSpecIso (.of k)).inv.hom x = y
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top : V ⟶ ⊤) (genericPoint X) hxV
      (f.appTop.hom y)).symm
  haveI : Algebra.FiniteType k Γ(X, V) := hg
  haveI : Algebra.EssFiniteType k Γ(X, V) := inferInstance
  haveI := functionField_isFractionRing_of_isAffineOpen X V hV
  haveI : Algebra.EssFiniteType Γ(X, V) X.functionField :=
    Algebra.EssFiniteType.of_isLocalization (X.functionField) (nonZeroDivisors Γ(X, V))
  exact Algebra.EssFiniteType.comp k Γ(X, V) X.functionField

/-- The function field of an integral open subscheme of `ℙ¹_k` has the characteristic of `k`. -/
theorem charZero_functionField_openImmersion [CharZero k] {U : Scheme.{u}} {j : U ⟶ P1 k}
    [IsOpenImmersion j] [IsIntegral U] (hI : IrreducibleSpace U) :
    CharZero (@Scheme.functionField U hI) :=
  charZero_functionField_of_hom (j ≫ P1.toSpec k)

/-- The function field of an integral open subscheme of `ℙ¹_k` is essentially of finite type over
`ℚ` when `k` is. -/
theorem essFiniteType_functionField_openImmersion [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    {U : Scheme.{u}} {j : U ⟶ P1 k} [IsOpenImmersion j] [IsIntegral U]
    (hI : IrreducibleSpace U) :
    haveI := charZero_functionField_openImmersion (j := j) hI
    Algebra.EssFiniteType ℚ (@Scheme.functionField U hI) := by
  haveI := charZero_functionField_openImmersion (j := j) hI
  letI := (functionFieldHom (j ≫ P1.toSpec k)).toAlgebra
  haveI : IsScalarTower ℚ k U.functionField := inferInstance
  haveI := essFiniteType_functionField (j ≫ P1.toSpec k)
  exact Algebra.EssFiniteType.comp ℚ k _

end KLOS.Neron

end
