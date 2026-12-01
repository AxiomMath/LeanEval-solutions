module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Choose
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Iso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Main

set_option maxSynthPendingDepth 3

/-!
# Proof of `E123.exists_abelianScheme_model`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.E123

theorem exists_abelianScheme_model_proof (Fb K' : Type u) [Field Fb] [Field K'] [CharZero Fb]
    [IsAlgClosed Fb] [Algebra Fb K'] [Algebra.EssFiniteType Fb K'] (htr : Algebra.trdeg Fb K' = 1)
    (A' : Over (Spec (CommRingCat.of K'))) [GrpObj A'] [IsCommMonObj A'] [IsAbelianVariety K' A'] :
    ∃ (Abar : Type u) (_ : CommRing Abar) (_ : Algebra Fb Abar) (_ : IsDomain Abar)
      (_ : Algebra.Smooth Fb Abar) (_ : Algebra Abar K') (_ : IsScalarTower Fb Abar K')
      (_ : IsFractionRing Abar K') (_ : Ring.KrullDimLE 1 Abar)
      (J : Over (Spec (CommRingCat.of Abar))) (_ : GrpObj J) (_ : IsCommMonObj J)
      (_ : IsAbelianScheme J)
      (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J ⟶ A'),
      IsIso φ ∧ IsMonHom φ := by
  classical
  obtain ⟨R0, hft, hfr⟩ := exists_fg_subalgebra Fb K'
  haveI := hft
  haveI := hfr
  obtain ⟨f, hf, hsm⟩ := exists_smooth_away Fb R0
  have hS : Submonoid.powers f ≤ nonZeroDivisors R0 :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  haveI : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hS
  have hfK : IsUnit (algebraMap R0 K' f) :=
    isUnit_iff_ne_zero.2 (by simpa using (map_ne_zero_iff _ (IsFractionRing.injective R0 K')).2 hf)
  letI : Algebra (Localization.Away f) K' := (IsLocalization.Away.lift f hfK).toAlgebra
  haveI : IsScalarTower R0 (Localization.Away f) K' := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  haveI : IsFractionRing (Localization.Away f) K' :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers f) _ _ hS
  haveI : IsScalarTower Fb (Localization.Away f) K' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Fb R0 K', IsScalarTower.algebraMap_apply R0 (Localization.Away f) K',
      ← IsScalarTower.algebraMap_apply Fb R0 (Localization.Away f)]
  haveI : Algebra.FiniteType Fb (Localization.Away f) := inferInstance
  haveI : IsNoetherianRing (Localization.Away f) := Algebra.FiniteType.isNoetherianRing Fb _
  obtain ⟨s, hs, H⟩ := KLOS.MordellWeil.Weak.Spreading.exists_abelianScheme_spread_general
    (R := Localization.Away f) (K := K') (K' := K') A'
  have hsK : IsUnit (algebraMap (Localization.Away f) K' s) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective (Localization.Away f) K')).2 hs)
  have hS1 : Submonoid.powers s ≤ nonZeroDivisors (Localization.Away f) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hs
  haveI : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hS1
  letI : Algebra (Localization.Away s) K' := (IsLocalization.Away.lift s hsK).toAlgebra
  haveI : IsScalarTower (Localization.Away f) (Localization.Away s) K' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  obtain ⟨𝒜, i1, i2, i3, ⟨GF⟩⟩ := H (Localization.Away s)
  haveI : IsScalarTower Fb (Localization.Away s) K' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Fb (Localization.Away f) K',
      IsScalarTower.algebraMap_apply (Localization.Away f) (Localization.Away s) K',
      ← IsScalarTower.algebraMap_apply Fb (Localization.Away f) (Localization.Away s)]
  haveI : IsFractionRing (Localization.Away s) K' :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers s) _ _ hS1
  haveI : Algebra.Etale (Localization.Away f) (Localization.Away s) :=
    Algebra.Etale.of_isLocalizationAway s
  haveI : Algebra.Smooth Fb (Localization.Away s) :=
    Algebra.Smooth.comp Fb (Localization.Away f) (Localization.Away s)
  haveI : Algebra.FiniteType Fb (Localization.Away s) := inferInstance
  haveI : Ring.KrullDimLE 1 (Localization.Away s) := by
    have h := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, 0} Fb
      (Localization.Away s) K').1
    rw [htr] at h
    exact Ring.krullDimLE_iff.2 (by rw [h]; simp)
  obtain ⟨φ, hφ⟩ := exists_iso_of_genericFibreG 𝒜 A' GF
  exact ⟨Localization.Away s, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 𝒜, i1, i2, i3, φ, hφ⟩

end KLOS.Descent.E123

end
