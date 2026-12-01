module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GChart

set_option maxSynthPendingDepth 3

/-!
# Shrinking a chart: `Spec Ab_s ↪ Spec Ab ↪ U`  (port of `Jacobian/RelAJAway.lean`)

For `0 ≠ s ∈ Ab` the localization `Ab_s` is again a regular finite-type `k`-domain
(`isGBase_away`), and `Chart.restrict c s` is the chart `Spec Ab_s ↪ Spec Ab ↪ U`.
(The original `exists_away_model`, identifying `k[X]_f[1/s]` with some `k[X]_{f a}`, is not needed.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k]

theorem isRegularRing_of_isLocalization_gbase (R : Type u) [CommRing R] [IsRegularRing R]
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

/-- The localization of a generalised base at a nonzero element is again a generalised base. -/
theorem isGBase_away {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] (s : Ab)
    (hs : s ≠ 0) : IsGBase k (Localization.Away s) := by
  haveI : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  haveI : IsRegularRing (Localization.Away s) :=
    isRegularRing_of_isLocalization_gbase Ab (Submonoid.powers s) _
  haveI : Algebra.FiniteType Ab (Localization.Away s) := by
    exact instFiniteTypeAway s
  exact ⟨inferInstance, inferInstance, Algebra.FiniteType.trans (S := Ab) inferInstance inferInstance⟩

/-- The restriction of a chart `c` to the localization `Ab_s`. -/
def Chart.restrict {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] (c : Chart p Ab) (s : Ab) [IsGBase k (Localization.Away s)] :
    Chart p (Localization.Away s) where
  ι := Spec.map (CommRingCat.ofHom (algebraMap Ab (Localization.Away s))) ≫ c.ι
  isOpenImmersion := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Ab (Localization.Away s)))) :=
      IsOpenImmersion.of_isLocalization s
    haveI := c.isOpenImmersion
    infer_instance
  comp := by
    rw [Category.assoc, c.comp, ← Spec.map_comp]
    congr 2

end KLOS.Neron.Spec.G

end
