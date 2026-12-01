module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre

set_option maxSynthPendingDepth 3

/-!
# `(R₁)` for `Spec T` in terms of primes of `T`

`isR1_spec_iff`: `Spec T` is regular in codimension `≤ 1` iff `T_p` is a regular local ring for every
prime `p` of height `≤ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.R1Gen

def stalkEquiv (T : Type u) [CommRing T] (x : PrimeSpectrum T) :
    (Spec (CommRingCat.of T)).presheaf.stalk x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (CommRingCat.of T) x).commRingCatIsoToRingEquiv


theorem isR1_spec_iff (T : Type u) [CommRing T] :
    IsR1 (Spec (CommRingCat.of T)) ↔
      ∀ (p : Ideal T) [p.IsPrime], p.height ≤ 1 → IsRegularLocalRing (Localization.AtPrime p) := by
  constructor
  · intro h p hp hh
    haveI := hp
    have := h ⟨p, hp⟩ (by
      rw [ringKrullDim_eq_of_ringEquiv (stalkEquiv T ⟨p, hp⟩),
        IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
      exact_mod_cast hh)
    exact IsRegularLocalRing.of_ringEquiv (stalkEquiv T ⟨p, hp⟩)
  · intro h x hx
    haveI : (x : PrimeSpectrum T).asIdeal.IsPrime := (x : PrimeSpectrum T).isPrime
    have hx' := hx
    rw [ringKrullDim_eq_of_ringEquiv (stalkEquiv T x),
        IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal (Localization.AtPrime x.asIdeal)] at hx'
    have := h x.asIdeal (by exact_mod_cast hx')
    exact IsRegularLocalRing.of_ringEquiv (stalkEquiv T x).symm

end KLOS.Bertini.SmoothCI.R1Gen

end
