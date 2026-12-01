module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionCorrespondence
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness

@[expose] public section

/-!
# Mod-power quotients under finite-index completion correspondence

The canonical map from the completion of a source correspondent onto the
completion of its target subgroup transports every finite mod-power
abelianization.  This dependency-light file deliberately avoids the broad
low-index classification import tree.
-/

open Group

namespace Submission.FiniteIndexCompletionCorrespondenceModPower

open AbsoluteProfiniteRigidity
open Submission.FiniteIndexCompletionCorrespondence
open Submission.Section7PowerAbelianizationWitness

universe u

noncomputable section

abbrev Completion (G : Type u) [Group G] := profiniteCompletion G

/-- The canonical quotient to the mod-power abelianization, stated
universe-polymorphically for use by the correspondence theorem. -/
def modPowerQuotientHom (G : Type u) [Group G] (n : ℕ) :
    G →* ModPowerAbelianization G n :=
  (QuotientGroup.mk'
    (powMonoidHom n : Abelianization G →* Abelianization G).range).comp
      Abelianization.of

theorem modPowerQuotientHom_surjective (G : Type u) [Group G] (n : ℕ) :
    Function.Surjective (modPowerQuotientHom G n) :=
  QuotientGroup.mk'_surjective _ |>.comp QuotientGroup.mk_surjective

/-- The mod-power abelianization of a finite-index target subgroup is no
larger than that of its source correspondent. -/
theorem modPowerAbelianization_card_le_of_correspondence
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    [Group.FG G]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    [Group.FG rho.range]
    (K : Subgroup rho.range) [K.FiniteIndex]
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card (ModPowerAbelianization K n) ≤
      Nat.card (ModPowerAbelianization
        (correspondingFiniteIndexSubgroup e rho K) n) := by
  let H : Subgroup G := correspondingFiniteIndexSubgroup e rho K
  have hHindex : H.index ≠ 0 := by
    rw [correspondingFiniteIndexSubgroup_index e rho K]
    exact Subgroup.FiniteIndex.index_ne_zero
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hHindex
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  letI : Group.FG K := Subgroup.fg_of_index_ne_zero K
  letI : Finite (ModPowerAbelianization H n) :=
    modPowerAbelianization_finite H hn
  letI : Finite (ModPowerAbelianization K n) :=
    modPowerAbelianization_finite K hn
  obtain ⟨r, hr⟩ :=
    finite_surjection_of_continuous_completion_surjection
      (correspondingCompletionMap e rho K)
      (correspondingCompletionMap_continuous e rho K)
      (correspondingCompletionMap_surjective e rho K)
      (modPowerQuotientHom K n)
      (modPowerQuotientHom_surjective K n)
  have hrAb : Function.Surjective (Abelianization.lift r) := by
    intro y
    obtain ⟨x, hx⟩ := hr y
    refine ⟨Abelianization.of x, ?_⟩
    simpa only [Abelianization.lift_apply_of] using hx
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (modPowerAbelianization_pow_eq_one K n)
      (Abelianization.lift r) hrAb
  exact Nat.card_le_card_of_surjective rbar hrbar

/-- A lower bound on a target subgroup's mod-power abelianization therefore
passes unchanged to its source correspondent. -/
theorem modPowerAbelianization_lower_bound_of_correspondence
    {G Lambda A : Type u} [Group G] [Group Lambda] [Group A]
    [Group.FG G]
    (e : Completion G ≃ₜ* Completion Lambda) (rho : Lambda →* A)
    [Group.FG rho.range]
    (K : Subgroup rho.range) [K.FiniteIndex]
    {n lower : ℕ} (hn : n ≠ 0)
    (hlower : lower ≤ Nat.card (ModPowerAbelianization K n)) :
    lower ≤ Nat.card (ModPowerAbelianization
      (correspondingFiniteIndexSubgroup e rho K) n) :=
  hlower.trans (modPowerAbelianization_card_le_of_correspondence
    e rho K hn)

end

end Submission.FiniteIndexCompletionCorrespondenceModPower
