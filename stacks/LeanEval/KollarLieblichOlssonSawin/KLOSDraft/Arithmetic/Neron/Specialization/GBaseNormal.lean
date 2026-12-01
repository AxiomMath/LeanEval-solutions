module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs

set_option maxSynthPendingDepth 3

/-!
# A regular `k`-domain is integrally closed

Regular local rings are UFDs, hence integrally closed; integral closedness of a domain is checked at
the maximal ideals.  Used for the generalised base `IsGBase k Ab` (L1: finite étale covers need
`IsIntegrallyClosed Ab`).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Neron.Spec.G

theorem isIntegrallyClosed_of_isGBase {k : Type u} [Field k] {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] : IsIntegrallyClosed Ab := by
  refine IsIntegrallyClosed.of_localization_maximal (fun p hp0 hp => ?_)
  haveI : p.IsPrime := hp.isPrime
  haveI : IsRegularLocalRing (Localization.AtPrime p) := inferInstance
  haveI := IsRegularLocalRing.uniqueFactorizationMonoid (Localization.AtPrime p)
  infer_instance


theorem isRegularRing_of_isLocalization_g (R : Type u) [CommRing R] [IsRegularRing R]
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsRegularRing S := by
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine ⟨fun q hq => ?_⟩
  let p := q.comap (algebraMap R S)
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  haveI := IsRegularRing.isRegularLocalRing_localization p
  haveI : IsScalarTower R S (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (Localization.AtPrime q)).toRingEquiv

/-- Localizing a generalised base at a nonzero element gives a generalised base. -/
theorem isGBase_localization {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab]
    [IsGBase k Ab] (s : Ab) (hs : s ≠ 0) (Ab' : Type u) [CommRing Ab'] [Algebra Ab Ab']
    [Algebra k Ab'] [IsScalarTower k Ab Ab'] [IsLocalization.Away s Ab'] : IsGBase k Ab' where
  isDomain := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers s) Ab'
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  isRegularRing := isRegularRing_of_isLocalization_g Ab (Submonoid.powers s) Ab'
  finiteType := by
    haveI : Algebra.FiniteType Ab Ab' := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers s) Ab'
    exact Algebra.FiniteType.trans (S := Ab) inferInstance inferInstance

end KLOS.Neron.Spec.G

end
