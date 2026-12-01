module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Global
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre

set_option maxSynthPendingDepth 3

/-!
# `(R₁)` for `Spec A` is the ring-theoretic `(R₁)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.R1

theorem ringProp_isR1_iff (A : Type u) [CommRing A] :
    RingProp Bertini.IsR1 A ↔ HasPropertyRk A 1 := by
  have key : ∀ x : PrimeSpectrum A, ∃ e : Localization.AtPrime x.asIdeal ≃+*
      (Spec (CommRingCat.of A)).presheaf.stalk x, True :=
    fun x => ⟨(StructureSheaf.stalkIso A x).toRingEquiv, trivial⟩
  constructor
  · intro h p _ hp
    obtain ⟨e, -⟩ := key ⟨p, inferInstance⟩
    have hd : ringKrullDim ((Spec (CommRingCat.of A)).presheaf.stalk (⟨p, inferInstance⟩ :
        PrimeSpectrum A)) ≤ 1 := by
      rw [← ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact_mod_cast hp
    have := h _ hd
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro h x hx
    haveI : x.asIdeal.IsPrime := x.isPrime
    obtain ⟨e, -⟩ := key x
    have hp : x.asIdeal.height ≤ 1 := by
      rw [← ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height x.asIdeal]
        at hx
      exact_mod_cast hx
    have := h x.asIdeal (by exact_mod_cast hp)
    exact IsRegularLocalRing.of_ringEquiv e

end KLOS.Bertini.SmoothCI.R1

end
