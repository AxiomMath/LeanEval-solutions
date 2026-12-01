module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Irred.Alg
public import StacksFrontier.RingTheory.GeometricallyIntegral.ReducedFibre
public import StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre
public import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct

set_option maxSynthPendingDepth 3

/-!
# Generic fibre geometrically reduced (char 0)
-/

@[expose] public noncomputable section

open Algebra
open scoped TensorProduct

universe u

namespace KLOS.Lift6410.FM1

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_locus_bot_of_isGeometricallyReduced (D T F : Type u)
    [CommRing D] [IsDomain D] [CommRing T] [Algebra D T] [Field F] [Algebra D F]
    [IsFractionRing D F] (h : ∀ (L : Type u) [Field L] [Algebra F L],
      IsReduced (L ⊗[F] (F ⊗[D] T))) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T := by
  intro κ _ _ hker
  have hinj : Function.Injective (algebraMap D κ) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (by simpa using hker)
  let _ : Algebra F κ := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower D F κ := IsScalarTower.of_algebraMap_eq fun d =>
    (IsFractionRing.lift_algebraMap hinj d).symm
  exact (isReduced_congr (fibreTensorEquiv D T F κ)).mpr (h κ)

theorem generic_mem_reduced [CharZero k]
    (A B : Subalgebra k K) (hAB : A ≤ B) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Algebra.geometricallyReducedFibreLocus A B := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI := KLOS.Irred.algAF A F hAF
  haveI : IsScalarTower A F K := KLOS.Irred.algAF_scalarTower A F hAF
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFractionRing A F := KLOS.Irred.algAF_isFractionRing A F hAF hFrac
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
  haveI : IsReduced (F ⊗[A] B) := isReduced_of_injective ψ.toRingHom hψ
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact mem_locus_bot_of_isGeometricallyReduced A B F fun L _ _ =>
    Algebra.isReduced_tensorProduct_of_isSeparableExtension_or_isSeparablyGenerated
      (k := F) (K := L) (S := F ⊗[A] B) (Or.inl (Algebra.isSeparableExtension_of_perfectField F L))

end KLOS.Lift6410.FM1

end
