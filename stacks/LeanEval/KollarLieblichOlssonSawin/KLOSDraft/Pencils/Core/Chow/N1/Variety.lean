module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Fibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.OverField

set_option maxSynthPendingDepth 3

/-!
# N1.1: `X_K` is an irreducible variety of dimension `d + 1`

* `geometricallyIrreducible_of_npVar`: `X` is geometrically irreducible over `k`
  (from `k` algebraically closed in `K(X)`);
* `irreducibleSpace_XA`: `X_K` is irreducible for every field `K ⊇ k`;
* `dim_XA`: `dim X_K = dim X = d + 1` (Stacks 02FY(2) over a field, in
  `StacksDraft/AlgebraicGeometry/FibreDimensionBaseChange/OverField.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem geometricallyIrreducible_comp_isIso' {X Y Z : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ Z)
    [IsIso e] [GeometricallyIrreducible g] : GeometricallyIrreducible (g ≫ e) := by
  rw [GeometricallyIrreducible.eq_geometrically] at *
  exact ((MorphismProperty.cancel_right_of_respectsIso _ g e).mpr ‹_›)

/-- `X` is geometrically irreducible over `k` (`k` is algebraically closed in `K(X)`). -/
theorem geometricallyIrreducible_of_npVar (hX : NPVar X k f) : GeometricallyIrreducible f := by
  haveI := hX.isProper
  have hg := KLOS.geometricallyIrreducible_toSpec f hX.normal
  have hbij : Function.Bijective (algebraMap k (KLOS.constantField f)) := by
    refine ⟨(algebraMap k (KLOS.constantField f)).injective, fun c => ?_⟩
    haveI := hX.irreducible
    letI := functionFieldAlgebra f
    haveI : IsScalarTower k (KLOS.constantField f) X.functionField :=
      IsScalarTower.of_algebraMap_eq (fun x => rfl)
    have halg : IsAlgebraic k c := Algebra.IsAlgebraic.isAlgebraic c
    have hu : IsAlgebraic k (algebraMap (KLOS.constantField f) X.functionField c) :=
      halg.algebraMap
    obtain ⟨a, ha⟩ := hX.algClosed _ hu
    refine ⟨a, ?_⟩
    apply (algebraMap (KLOS.constantField f) X.functionField).injective
    rw [← IsScalarTower.algebraMap_apply]
    exact ha
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (KLOS.constantField f)))) := by
    haveI : IsIso (CommRingCat.ofHom (algebraMap k (KLOS.constantField f))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hbij
    infer_instance
  have := geometricallyIrreducible_comp_isIso' (KLOS.constantField.toSpec f)
    (Spec.map (CommRingCat.ofHom (algebraMap k (KLOS.constantField f))))
  rwa [KLOS.constantField.toSpec_comp] at this

section Variety

variable (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))

include hX hdX

/-- **(geometric irreducibility)** `X_K` is irreducible (`X` is geometrically irreducible since
`k` is algebraically closed in `K(X)`). -/
theorem irreducibleSpace_XA (K : Type u) [Field K] [Algebra k K] :
    IrreducibleSpace (XA f K) :=
  (geometricallyIrreducible_of_npVar hX).geometrically_irreducibleSpace (specOver k K)
    (pullback.fst f (specOver k K)) (pullback.snd f (specOver k K))
    (IsPullback.of_hasPullback f (specOver k K))

/-- The generic point of a scheme is a maximal element of the specialization order. -/
theorem coheight_genericPoint_eq_zero {Y : Scheme.{u}} {x : Y} (hx : IsGenericPoint x Set.univ) :
    coheight x = 0 := by
  apply Order.coheight_eq_zero.2
  intro z _
  exact hx.specializes (Set.mem_univ z)

/-- **(dimension is invariant under field extension)** `dim X_K = dim X = d + 1`
(`X_K` is integral, `dim X_K = trdeg_K K(X_K) = trdeg_k K(X)`; Stacks 02FY(2) over a field). -/
theorem dim_XA (K : Type u) [Field K] [Algebra k K] :
    topologicalKrullDim (XA f K) = (d + 1 : ℕ) := by
  haveI := hX.isProper
  haveI : IrreducibleSpace X := hX.irreducible
  haveI : IrreducibleSpace (XA f K) := irreducibleSpace_XA hX d hdX K
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd f (specOver k K)) := inferInstance
  have hwP : IsGenericPoint (genericPoint (XA f K)) Set.univ := genericPoint_spec _
  have hP : IsPullback (pullback.fst f (specOver k K)) (pullback.snd f (specOver k K)) f
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := IsPullback.of_hasPullback f _
  obtain ⟨n, hn1, hn2⟩ := exists_add_ringKrullDim_stalk_and_trdeg_of_isPullback_over_field f hP
    (genericPoint (XA f K))
  have hη : IsGenericPoint (pullback.fst f (specOver k K) (genericPoint (XA f K))) Set.univ := by
    have := hwP.image (pullback.fst f (specOver k K)).continuous
    rwa [Set.image_univ, (fst_surjective_aux f K).range_eq, closure_univ] at this
  have h0P : ringKrullDim ((XA f K).presheaf.stalk (genericPoint (XA f K))) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_genericPoint_eq_zero hX d hdX hwP]; simp
  have h0X : ringKrullDim (X.presheaf.stalk
      (pullback.fst f (specOver k K) (genericPoint (XA f K)))) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_genericPoint_eq_zero hX d hdX hη]; simp
  rw [h0P, h0X] at hn1
  have hn0 : n = 0 := by
    have : ((n : ℕ) : WithBot ℕ∞) = 0 := by simpa using hn1.symm
    exact_mod_cast this
  subst hn0
  have htP := topologicalKrullDim_eq_trdeg_residueField K (XA f K)
    (pullback.snd f (specOver k K)) (genericPoint (XA f K)) hwP
  have htX := topologicalKrullDim_eq_trdeg_residueField k X f _ hη
  rw [htP]
  rw [htX] at hdX
  rw [hn2] at hdX
  simpa using hdX

end Variety

end KLOS.Chow.N1

end
