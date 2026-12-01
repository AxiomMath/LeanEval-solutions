module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FunctionFieldDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericResidueField

set_option maxSynthPendingDepth 3

/-!
# Birational fibres, step 1: equal dimension gives a finite function field extension
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

variable {k : Type u} [Field k]

/-- k-algebra structure on the function field. -/
@[instance_reducible]
def ffAlg {S : Scheme.{u}} [IsIntegral S] (gS : S ⟶ Spec (.of k)) : Algebra k S.functionField :=
  ((S.presheaf.germ ⊤ (genericPoint S) trivial).hom.comp (gS.appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra

theorem trdegAt_generic {S : Scheme.{u}} [IsIntegral S] (gS : S ⟶ Spec (.of k)) :
    trdegAt gS (genericPoint S) =
      letI := ffAlg gS; Cardinal.toENat (Algebra.trdeg k S.functionField) := by
  letI := ffAlg gS
  letI : Algebra k (S.residueField (genericPoint S)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gS.appTop ≫ S.Γevaluation (genericPoint S)).hom.toAlgebra
  let e : S.functionField ≃ₐ[k] S.residueField (genericPoint S) :=
    AlgEquiv.ofRingEquiv (f := (genericStalkResidueFieldIso S).commRingCatIsoToRingEquiv)
      (fun a => rfl)
  unfold trdegAt
  rw [AlgEquiv.trdeg_eq e]

theorem tower {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] (χ : V ⟶ X)
    (hχ : χ ≫ gX = gV) [IsDominant χ] :
    letI := ffAlg gX; letI := ffAlg gV
    letI : Algebra X.functionField V.functionField := (dominantFunctionFieldMap χ).toAlgebra
    IsScalarTower k X.functionField V.functionField := by
  letI := ffAlg gX; letI := ffAlg gV
  letI : Algebra X.functionField V.functionField := (dominantFunctionFieldMap χ).toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  have := dominantFunctionFieldMap_germToFunctionField_of_mem χ (genericPoint V) ⊤ trivial ⊤ trivial
    le_top
  have h2 := this (gX.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))
  have h3 : gV.appTop = gX.appTop ≫ χ.appTop := by rw [← hχ]; simp
  show (V.presheaf.germ ⊤ (genericPoint V) trivial).hom (gV.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) = dominantFunctionFieldMap χ ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom (gX.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)))
  have h4 := h2
  simp only [Scheme.germToFunctionField] at h4
  rw [h4, h3]
  simp [Scheme.Hom.appLE]
  rfl

theorem dim_eq_trdegAt {S : Scheme.{u}} [IsIntegral S] (gS : S ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] :
    topologicalKrullDim S = (trdegAt gS (genericPoint S) : WithBot ℕ∞) := by
  rw [← dim_closure_singleton gS (genericPoint S), (genericPoint_spec S).def,
    topologicalKrullDim_univ]

/-- If `χ : V ⟶ X` is a dominant `k`-morphism of integral schemes of finite type over `k` with
`dim V = dim X`, then the generic point of `V` is the only point of `V` above the generic point of
`X`.  (Both dimensions are the transcendence degrees of the function fields over `k`; the
transcendence degree of `K(V)/K(X)` is the difference, hence `0`; then use
`AlgebraicGeometry.eq_genericPoint_of_trdeg_functionField_eq_zero`.) -/
theorem eq_genericPoint_of_dim_eq {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [QuasiCompact gV] [LocallyOfFiniteType gX] [QuasiCompact gX] (χ : V ⟶ X)
    (hχ : χ ≫ gX = gV) [IsDominant χ] (hdim : topologicalKrullDim V = topologicalKrullDim X) :
    ∀ x : V, χ x = genericPoint X → x = genericPoint V := by
  have hT := tower gV gX χ hχ
  letI := ffAlg gX; letI := ffAlg gV
  letI : Algebra X.functionField V.functionField := (dominantFunctionFieldMap χ).toAlgebra
  rw [dim_eq_trdegAt gV, dim_eq_trdegAt gX, WithBot.coe_inj, trdegAt_generic, trdegAt_generic]
    at hdim
  have hfin := trdegAt_lt_top gX (genericPoint X)
  rw [trdegAt_generic] at hfin
  haveI : FaithfulSMul k X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k X.functionField).injective
  haveI : FaithfulSMul X.functionField V.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (dominantFunctionFieldMap χ).injective
  have hadd := trdeg_add_eq k X.functionField (A := V.functionField)
  have h1 : Cardinal.toENat (Algebra.trdeg k X.functionField) +
      Cardinal.toENat (Algebra.trdeg X.functionField V.functionField) =
      Cardinal.toENat (Algebra.trdeg k X.functionField) := by
    rw [← map_add, hadd, hdim]
  have h0 : Cardinal.toENat (Algebra.trdeg X.functionField V.functionField) = 0 := by
    generalize Cardinal.toENat (Algebra.trdeg k X.functionField) = a at hfin h1
    generalize Cardinal.toENat (Algebra.trdeg X.functionField V.functionField) = b at h1
    lift a to ℕ using hfin.ne
    induction b using ENat.recTopCoe with
    | top => simp at h1
    | coe b => norm_cast at h1 ⊢; omega
  haveI : LocallyOfFiniteType χ := by
    have : LocallyOfFiniteType (χ ≫ gX) := hχ ▸ inferInstance
    exact LocallyOfFiniteType.of_comp this
  exact eq_genericPoint_of_trdeg_functionField_eq_zero χ (Cardinal.toENat_eq_zero.1 h0)

end KLOS.Chow.N2.BirFib
