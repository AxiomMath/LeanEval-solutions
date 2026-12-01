module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

set_option maxSynthPendingDepth 3

/-!
# Geometrically integral divisors: `k` is algebraically closed in the residue field (char 0)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

theorem residueField_algebraic_eq_base {X Y : Scheme.{u}} [IsIntegral Y] (ι : Y ⟶ X)
    {k : Type u} [Field k] [CharZero k] (f : X ⟶ Spec (.of k))
    (hg : GeometricallyIrreducible (ι ≫ f)) (x : X) (hx : ι (genericPoint Y) = x) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    ∀ b : X.residueField x, IsAlgebraic k b → ∃ c : k, b = algebraMap k _ c := by
  subst hx
  intro b hb
  letI : Algebra k (X.residueField (ι (genericPoint Y))) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (ι (genericPoint Y))).hom.toAlgebra
  letI : Algebra k (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (ι ≫ f).appTop ≫ Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have tf := geometricallyIrreducible_tfae_functionField k Y (ι ≫ f) (genericPoint Y)
    (genericPoint_spec Y)
  have hsep := (tf.out 1 3).mp hg
  let φ := ι.residueFieldMap (genericPoint Y)
  have hcomm : ∀ c : k, φ.hom (algebraMap k (X.residueField (ι (genericPoint Y))) c) =
      algebraMap k (Y.residueField (genericPoint Y)) c := by
    intro c
    have := Scheme.Γevaluation_naturality_apply ι (genericPoint Y)
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
    exact this
  let φa : X.residueField (ι (genericPoint Y)) →ₐ[k] Y.residueField (genericPoint Y) :=
    { φ.hom with commutes' := hcomm }
  have hinj : Function.Injective φa := fun a b h => φ.hom.injective h
  have hb' : IsAlgebraic k (φa b) := (isAlgebraic_algHom_iff φa hinj).mpr hb
  haveI : PerfectField k := PerfectField.ofCharZero
  have hs : φa b ∈ separableClosure k (Y.residueField (genericPoint Y)) :=
    mem_separableClosure_iff.mpr (PerfectField.separable_of_irreducible (minpoly.irreducible hb'.isIntegral))
  rw [hsep] at hs
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hs
  refine ⟨c, hinj ?_⟩
  rw [← hc]
  exact (φa.commutes c).symm

theorem residueField_algebraic_of_isGeomIntegralDiv {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (f : X ⟶ Spec (.of k)) (y : CodimOne X) (hy : IsGeomIntegralDiv f y) :
    letI : Algebra k (X.residueField y.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y.1).hom.toAlgebra
    ∀ b : X.residueField y.1, IsAlgebraic k b → ∃ c : k, b = algebraMap k _ c := by
  haveI := (primeDivisorOf y).integral
  haveI : GeometricallyIntegral ((primeDivisorOf y).idealSheaf.subschemeι ≫ f) := hy
  exact residueField_algebraic_eq_base (primeDivisorOf y).idealSheaf.subschemeι f inferInstance y.1
    (Stacks.Divisors.PrimeDivisor.genericPoint_ofCoheightOne y.1 y.2)

end KLOS

end
