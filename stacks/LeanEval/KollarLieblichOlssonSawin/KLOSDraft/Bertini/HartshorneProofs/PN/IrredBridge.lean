module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.IrredAux
import StacksFrontier.RingTheory.AdicCompletion.MaximalIdealLocalization

set_option maxSynthPendingDepth 3

/-!
# `Ŝ ≅ K[[X]]`

The completion `Ŝ` of the local ring `S_irr` is identified with the power series ring `K[[X]]`,
compatibly with the maps from `S`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Irred

variable {K : Type u} [Field K] {N : ℕ}

theorem irr_eq_idealOfVars : irr K N = MvPolynomial.idealOfVars (Fin N) K := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars (Fin N) K), MvPolynomial.mem_pow_idealOfVars_iff']
  have key : p ∈ irr K N ↔ p.coeff 0 = 0 := by
    show p ∈ HomogeneousIdeal.irrelevant (grading K N) ↔ _
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    have : (GradedRing.proj (grading K N) 0 p : MvPolynomial (Fin N) K) =
        MvPolynomial.homogeneousComponent 0 p := MvPolynomial.decomposition.decompose'_apply p 0
    rw [this, MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_eq_zero]
  rw [key]
  constructor
  · intro h x hx
    have : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hx
    rw [this]; exact h
  · intro h; exact h 0 (by simp)

theorem exists_ringEquiv_aux (I' : Ideal (S K N)) (hI : I' = irr K N)
    (J : Ideal (Sloc K N)) (hJ : (irr K N).map (algebraMap (S K N) (Sloc K N)) = J) :
    ∃ E : AdicCompletion I' (S K N) ≃+* AdicCompletion J (Sloc K N),
      ∀ c : S K N, E (algebraMap (S K N) (AdicCompletion I' (S K N)) c) =
        algebraMap (Sloc K N) (AdicCompletion J (Sloc K N)) (algebraMap (S K N) (Sloc K N) c) := by
  subst hI hJ
  obtain ⟨E, h⟩ := Stacks.MaximalLocalization.exists_adicCompletionAlgEquiv_localizationAtPrime (irr K N)
  exact ⟨E.toRingEquiv, h⟩

/-- `K[[X]] ≃ Ŝ`, compatible with the maps from `S`. -/
theorem exists_powerSeriesEquiv :
    ∃ Φ : PS K N ≃+* Shat K N, ∀ p : S K N, Φ (ι K N p) = toShat K N p := by
  obtain ⟨E, hE⟩ := exists_ringEquiv_aux (MvPolynomial.idealOfVars (Fin N) K)
    irr_eq_idealOfVars.symm (maximalIdeal (Sloc K N)) Localization.AtPrime.map_eq_maximalIdeal
  refine ⟨(MvPowerSeries.toAdicCompletionAlgEquiv (Fin N) K).toRingEquiv.trans E, fun p => ?_⟩
  have h1 : MvPowerSeries.toAdicCompletionAlgEquiv (Fin N) K (ι K N p) =
      algebraMap (S K N) (AdicCompletion (MvPolynomial.idealOfVars (Fin N) K) (S K N)) p := by
    rw [MvPowerSeries.toAdicCompletionAlgEquiv_apply]
    exact MvPowerSeries.toAdicCompletion_coe p
  show E (MvPowerSeries.toAdicCompletionAlgEquiv (Fin N) K (ι K N p)) = _
  rw [h1, hE p]
  rfl

end Irred

end KLOS.Bertini.Hartshorne.PN

end
