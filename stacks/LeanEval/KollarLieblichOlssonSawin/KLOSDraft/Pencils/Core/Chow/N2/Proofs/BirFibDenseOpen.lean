module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibUnramified
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibFiniteFlat
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.SingletonFibre

set_option maxSynthPendingDepth 3

/-!
# Birational fibres, step 2: finite étale over a dense open (char 0)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

variable {k : Type u} [Field k]

/-- Generic finiteness and flatness: a dominant morphism `χ : V ⟶ X` of integral schemes, locally
of finite type and quasi-compact, such that only the generic point of `V` lies over the generic
point of `X`, is finite, flat and of finite presentation over a dense open of `X`.
(Stacks 0BAI, 052B: `exists_dense_open_isFinite`,
`exists_dense_open_flat_finitePresentation_structureSheaf`; intersect the two dense opens.) -/
theorem exists_dense_open_finite_flat {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X]
    (χ : V ⟶ X) [LocallyOfFiniteType χ] [QuasiCompact χ] [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsFinite (χ ∣_ U) ∧ Flat (χ ∣_ U) ∧
      LocallyOfFinitePresentation (χ ∣_ U) :=
  exists_dense_open_finite_flat' χ hgen

/-- Generic unramifiedness in characteristic zero: for a dominant morphism `χ : V ⟶ X` of integral
schemes, locally of finite type over a field `k` of characteristic `0`, with only the generic point
of `V` over the generic point of `X`, there is an open `W ⊆ V` containing the generic point of `V`
on which `χ` is unramified.  (At the generic point both stalks are the function fields, and
`K(V)/K(X)` is finite (`tfae_trdeg_functionField_eq_zero`) and separable (char 0); use the
point-wise criteria in `StacksDraft/AlgebraicGeometry/Morphisms/Unramified/AtPointCriteria.lean`
and openness of the unramified locus `Unramified/OpenLocus.lean`.) -/
theorem exists_open_unramified [CharZero k] {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [LocallyOfFiniteType gX] (χ : V ⟶ X) (hχ : χ ≫ gX = gV) [LocallyOfFiniteType χ] [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    ∃ W : V.Opens, genericPoint V ∈ W ∧ Unramified (W.ι ≫ χ) :=
  exists_open_unramified' gV gX χ hχ hgen

end KLOS.Chow.N2.BirFib
