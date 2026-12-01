module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs

set_option maxSynthPendingDepth 3

/-!
# `R_p` is a discrete valuation ring with fraction field `K'`
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Extend

variable {K : Type*} [Field K] (R : Subalgebra ℤ K) [IsFractionRing R K]
  (p : Ideal R) [p.IsPrime]

instance : IsLocalization.AtPrime (localRing R p) p :=
  Localization.subalgebra.isLocalization_ofField K p.primeCompl _

instance : IsFractionRing (localRing R p) K := by
  unfold localRing
  infer_instance


variable [IsModel R]

theorem ringKrullDim_localRing (hp : p.height = 1) : ringKrullDim (localRing R p) = 1 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localRing R p), hp]; rfl

instance : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R

instance : IsNoetherianRing (localRing R p) :=
  IsLocalization.isNoetherianRing p.primeCompl (localRing R p) inferInstance

instance : IsIntegrallyClosed (localRing R p) :=
  isIntegrallyClosed_of_isLocalization (localRing R p) p.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors p)

theorem isDVR_localRing (hp : p.height = 1) : IsDiscreteValuationRing (localRing R p) := by
  have hk := ringKrullDim_localRing R p hp
  have : IsLocalRing (localRing R p) := IsLocalization.AtPrime.isLocalRing (localRing R p) p
  have hnf : ¬ IsField (localRing R p) := by
    intro h
    have := ringKrullDim_eq_zero_of_isField h
    rw [hk] at this
    simp at this
  have : Ring.DimensionLEOne (localRing R p) := by
    refine ⟨fun {Q} hQ0 hQ => ?_⟩
    have hfin : FiniteRingKrullDim (localRing R p) := by
      rw [finiteRingKrullDim_iff_ne_bot_and_top]
      simp [hk]
      exact ne_of_beq_false rfl
    apply Ideal.isMaximal_of_height_eq_ringKrullDim
    rw [hk]
    have h1 : Q.height ≤ 1 := by
      have := Ideal.height_le_ringKrullDim_of_isPrime (I := Q)
      rw [hk] at this
      exact_mod_cast this
    have h2 : Q.height ≠ 0 := by
      rwa [Ne, Ideal.height_eq_zero_iff_eq_bot]
    have : Q.height = 1 := by
      refine le_antisymm h1 ?_
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h2)
    rw [this]; rfl
  have : IsDedekindDomain (localRing R p) := {}
  exact (IsDiscreteValuationRing.TFAE (localRing R p) hnf (IsDedekindDomain (localRing R p))
    (by simp) (IsDiscreteValuationRing (localRing R p)) (by simp)).mp this

end KLOS.MordellWeil.Weak.Extend

end
