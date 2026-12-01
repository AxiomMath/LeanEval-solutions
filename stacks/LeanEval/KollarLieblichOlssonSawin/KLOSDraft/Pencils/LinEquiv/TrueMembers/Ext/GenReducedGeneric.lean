module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Alg
public import StacksFrontier.AlgebraicGeometry.Fibres.ReducedGenericFibre
public import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct
public import StacksFrontier.FieldTheory.Separable.PerfectField
public import StacksFrontier.FieldTheory.Separable.TFAE

set_option maxSynthPendingDepth 3

/-!
# Generic fibre of `Spec B → Spec A` is geometrically reduced (char 0)

For `A ≤ B ≤ K` with `F = Frac A ⊂ K` of characteristic `0` (so `F` is perfect), the generic fibre
`F ⊗_A B ↪ K` is geometrically reduced over `F`, hence the generic point lies in the geometrically
reduced fibre locus of `A → B`. Combined with Stacks 0578
(`Algebra.exists_ne_zero_basicOpen_subset_geometricallyReducedFibreLocus`) this gives an `a ≠ 0`
such that all fibres over `D(a)` are geometrically reduced.
-/

@[expose] public noncomputable section

open Algebra
open scoped TensorProduct

universe u

namespace KLOS.GenRed

/-- The generic point lies in the geometrically reduced fibre locus once the generic fibre is
geometrically reduced over a fraction field. -/
theorem mem_locus_bot_of_isGeometricallyReduced (D T F : Type u)
    [CommRing D] [IsDomain D] [CommRing T] [Algebra D T] [Field F] [Algebra D F]
    [IsFractionRing D F] (h : IsGeometricallyReduced F (F ⊗[D] T)) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T := by
  intro κ _ _ hker
  have hinj : Function.Injective (algebraMap D κ) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (by simpa using hker)
  let _ : Algebra F κ := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower D F κ := IsScalarTower.of_algebraMap_eq fun d =>
    (IsFractionRing.lift_algebraMap hinj d).symm
  have hred : IsReduced (κ ⊗[F] (F ⊗[D] T)) := inferInstance
  exact (isReduced_congr (fibreTensorEquiv D T F κ)).mpr hred

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem generic_mem_locus [CharZero k] (A B : Subalgebra k K) (hAB : A ≤ B)
    (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Algebra.geometricallyReducedFibreLocus A B := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI := KLOS.Irred.algAF A F hAF
  haveI : IsScalarTower A F K := KLOS.Irred.algAF_scalarTower A F hAF
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFractionRing A F := KLOS.Irred.algAF_isFractionRing A F hAF hFrac
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  haveI : PerfectField F := inferInstance
  have hgr : Algebra.IsGeometricallyReduced F K := by
    exact ((Algebra.isSeparableExtension_tfae F K (ringExpChar F)).out 1 4).mp
      (Algebra.isSeparableExtension_of_perfectField F K)
  let ψ : F ⊗[A] B →ₐ[F] K :=
    Algebra.TensorProduct.lift (Algebra.ofId F K) (IsScalarTower.toAlgHom A B K)
      (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun t ht => ?_
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors A)
      (TensorProduct.mk A F B 1) t
    have h1 : ψ (s • t) = 0 := by
      rw [AlgHom.map_smul_of_tower, ht, smul_zero]
    have h2 : ψ (s • t) = (b : K) := by
      rw [hs]
      simp [ψ]
    have hb : b = 0 := Subtype.ext (h2 ▸ h1)
    have h3 : s • t = 0 := by rw [hs]; simp [hb]
    have hu : IsUnit (algebraMap A F s) := IsLocalization.map_units F s
    rw [Submonoid.smul_def, ← algebraMap_smul F (s : A) t] at h3
    exact (hu.smul_eq_zero).mp h3
  have : Algebra.IsGeometricallyReduced F (F ⊗[A] B) :=
    Algebra.IsGeometricallyReduced.of_injective ψ hψ
  exact mem_locus_bot_of_isGeometricallyReduced A B F this

/-- An element `a ≠ 0` of `A` such that all fibres over `D(a)` are geometrically reduced. -/
theorem exists_ne_zero_basicOpen_subset [CharZero k] (A B : Subalgebra k K) (hAB : A ≤ B)
    (hA : A.FG) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) (hB : B.FG) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    ∃ a : A, a ≠ 0 ∧ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ⊆
      Algebra.geometricallyReducedFibreLocus A B := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType A B := KLOS.Irred.finiteType_of_le A B hAB hB
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hA⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact Algebra.exists_ne_zero_basicOpen_subset_geometricallyReducedFibreLocus A B
    (generic_mem_locus A B hAB F hAF hFrac)

end KLOS.GenRed

end
