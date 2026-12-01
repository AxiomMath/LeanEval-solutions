module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigVanish
public import StacksFrontier.AlgebraicGeometry.CohomologyShiftInjectivity.Basic
public import StacksFrontier.AlgebraicGeometry.IdealSheafSequence.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic

set_option maxSynthPendingDepth 3

/-!
# Cohomology of `L^m(-D)` versus `L^m` in degrees `≥ 2`

If `D` is a closed subscheme of a proper `k`-scheme `Y` and `L` is invertible on `Y` with `L|_D`
ample, then for `m ≫ 0` and `i ≥ 2` the dimensions of `H^i(Y, ℐ_D ⊗ L^m)` and `H^i(Y, L^m)`
agree (long exact sequence of `0 → ℐ_D ⊗ L^m → L^m → (j_*𝒪_D) ⊗ L^m → 0` and Serre vanishing).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

theorem finrank_cohomology_negativeTwist_eq {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (D : Y.IdealSheafData) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hamp : Scheme.Modules.IsAmple D.subscheme ((Scheme.Modules.pullback D.subschemeι).obj L)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ i : ℕ, 2 ≤ i →
      Module.finrank k (cohomologyOverField k f
        (tw1 L (m : ℤ) (Stacks.Divisors.negativeTwist D : Y.Modules)) i) =
      Module.finrank k (cohomologyOverField k f
        (tw1 L (m : ℤ) (SheafOfModules.unit Y.ringCatSheaf)) i) := by
  obtain ⟨N, hN⟩ := exists_isZero_cohomology_tw1_pushforward f D.subschemeι L hamp
  refine ⟨N, fun m hm i hi => ?_⟩
  let Sq : ShortComplex Y.Modules :=
    ShortComplex.mk (C := Y.Modules) (Stacks.IdealSheafSequence.divisorIdealMap D)
      (Stacks.IdealSheafSequence.divisorQuotientMap D)
      (Stacks.IdealSheafSequence.divisorIdeal_shortExact D).choose
  have hSq : Sq.ShortExact := (Stacks.IdealSheafSequence.divisorIdeal_shortExact D).choose_spec
  let F := twistedSheafFunctor (X := Y) (fun _ : Fin 1 => L) (fun _ => (m : ℤ))
  have hT : (Sq.map F).ShortExact :=
    shortExact_map_twistedSheafFunctor (fun _ : Fin 1 => L) hSq _
  have h3 : ∀ r, 0 < r → IsZero (cohomologyOverField k f (Sq.map F).X₃ r) := by
    intro r hr
    exact IsZero.of_iso (hN m hm r hr)
      (cohomologyOverFieldIso k f (twistedSheafFunctorObjIso (X := Y)
        (fun _ : Fin 1 => L) (fun _ => (m : ℤ)) Sq.X₃) r)
  obtain ⟨d, -, hab, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hT
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hinj := injective_cohomologyOverFieldMap_succ_of_isZero k f hT n (h3 n (by omega))
  have hsurj : Function.Surjective (cohomologyOverFieldMap k f (Sq.map F).f (n + 1)) := by
    intro y
    have hsub : Subsingleton (cohomologyOverField k f (Sq.map F).X₃ (n + 1)) :=
      ModuleCat.subsingleton_of_isZero (h3 (n + 1) (by omega))
    obtain ⟨x, hx⟩ := (hab (n + 1) y).1 (Subsingleton.elim _ _)
    exact ⟨x, hx⟩
  have hfr := (LinearEquiv.ofBijective (cohomologyOverFieldMap k f (Sq.map F).f (n + 1)).hom
    ⟨hinj, hsurj⟩).finrank_eq
  exact (finrank_cohomologyOverField_eq_of_iso k f
      (twistedSheafFunctorObjIso (X := Y) (fun _ : Fin 1 => L) (fun _ => (m : ℤ)) Sq.X₁)
      (n + 1)).symm.trans (hfr.trans (finrank_cohomologyOverField_eq_of_iso k f
      (twistedSheafFunctorObjIso (X := Y) (fun _ : Fin 1 => L) (fun _ => (m : ℤ)) Sq.X₂)
      (n + 1)))

end KLOS.P648.NM.Big

end
