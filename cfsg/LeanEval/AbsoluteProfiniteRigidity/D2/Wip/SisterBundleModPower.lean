module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleAbelianization
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness

@[expose] public section

/-!
# Finite mod-power shadows of the sister cyclic covers

The exact abelianization calculation gives a particularly useful finite
shadow: reduce the infinite-cyclic factor modulo the order of the torsion
lattice.  Both factors then survive, giving a square lower bound for the
mod-power abelianization.
-/

namespace Submission.SisterBundleModPower

open Submission.Section7PowerAbelianizationWitness
open Submission.SisterBundleAbelianization
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus

noncomputable section

/-- Reduction of the mapping-torus base modulo `n`. -/
def baseModHom (n : ℕ) :
    Multiplicative ℤ →* Multiplicative (ZMod n) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))

theorem baseModHom_surjective (n : ℕ) :
    Function.Surjective (baseModHom n) := by
  intro z
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.toAdd
  exact ⟨Multiplicative.ofAdd a, Multiplicative.toAdd.injective ha⟩

/-- The torsion lattice together with reduction of the base modulo `n`. -/
def cyclicCoverTorsionBaseModHom (d n : ℕ) :
    CyclicCoverGroup d →*
      TorsionQuotient d × Multiplicative (ZMod n) :=
  (cyclicCoverTorsionHom d).prod
    ((baseModHom n).comp SemidirectProduct.rightHom)

theorem cyclicCoverTorsionBaseModHom_surjective (d n : ℕ) :
    Function.Surjective (cyclicCoverTorsionBaseModHom d n) := by
  rintro ⟨t, z⟩
  obtain ⟨x, hx⟩ := fibreTorsionQuotientHom_surjective d t
  obtain ⟨a, ha⟩ := baseModHom_surjective n z
  refine ⟨SemidirectProduct.inl x * SemidirectProduct.inr a, ?_⟩
  apply Prod.ext
  · simp [cyclicCoverTorsionBaseModHom, cyclicCoverTorsionHom, hx]
  · simp [cyclicCoverTorsionBaseModHom, ha]

/-- If the modulus is the order of the torsion lattice, the whole finite
torsion/base product has that exponent. -/
theorem torsionBaseMod_pow_natCard
    (d : ℕ) [Finite (TorsionQuotient d)]
    (x : TorsionQuotient d ×
      Multiplicative (ZMod (Nat.card (TorsionQuotient d)))) :
    x ^ Nat.card (TorsionQuotient d) = 1 := by
  apply Prod.ext
  · exact pow_card_eq_one'
  · apply Multiplicative.toAdd.injective
    change Nat.card (TorsionQuotient d) • x.2.toAdd = 0
    exact ZModModule.char_nsmul_eq_zero
      (Nat.card (TorsionQuotient d)) x.2.toAdd

theorem torsionBaseMod_natCard
    (d : ℕ) [Finite (TorsionQuotient d)] :
    Nat.card (TorsionQuotient d ×
        Multiplicative (ZMod (Nat.card (TorsionQuotient d)))) =
      Nat.card (TorsionQuotient d) * Nat.card (TorsionQuotient d) := by
  rw [Nat.card_prod]
  congr 1
  calc
    Nat.card (Multiplicative
        (ZMod (Nat.card (TorsionQuotient d)))) =
        Nat.card (ZMod (Nat.card (TorsionQuotient d))) :=
      Nat.card_congr Multiplicative.toAdd
    _ = Nat.card (TorsionQuotient d) :=
      Nat.card_zmod (Nat.card (TorsionQuotient d))

/-- Finiteness of the torsion lattice suffices to make every nonzero
mod-power abelianization of the cyclic cover finite.  No separate finite
generation instance for the semidirect product is needed. -/
theorem cyclicCoverModPower_finite
    (d : ℕ) [Finite (TorsionQuotient d)] {n : ℕ} (hn : n ≠ 0) :
    Finite (ModPowerAbelianization (CyclicCoverGroup d) n) := by
  let B := TorsionQuotient d × Multiplicative ℤ
  letI : Group.FG B := by infer_instance
  letI : Group.FG (Abelianization (CyclicCoverGroup d)) :=
    Group.fg_of_surjective
      (cyclicCoverAbelianizationEquiv d).symm.surjective
  letI : (powMonoidHom n : Abelianization (CyclicCoverGroup d) →*
      Abelianization (CyclicCoverGroup d)).range.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg
      (Abelianization (CyclicCoverGroup d)) hn
  infer_instance

/-- Mod-power abelianization is invariant under an abstract group
equivalence. -/
def modPowerAbelianizationEquiv
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    ModPowerAbelianization G n ≃*
      ModPowerAbelianization H n :=
  QuotientGroup.congr
    (powMonoidHom n : Abelianization G →*
      Abelianization G).range
    (powMonoidHom n : Abelianization H →*
      Abelianization H).range
    e.abelianizationCongr
    (MulEquiv.map_range_powMonoidHom e.abelianizationCongr n)

theorem modPowerAbelianization_natCard_eq
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    Nat.card (ModPowerAbelianization G n) =
      Nat.card (ModPowerAbelianization H n) :=
  Nat.card_congr (modPowerAbelianizationEquiv e n).toEquiv

/-- The mod-power abelianization at the torsion order has at least the
square of that order. -/
theorem torsionQuotient_card_sq_le_modPowerAbelianization
    (d : ℕ) [Finite (TorsionQuotient d)] :
    Nat.card (TorsionQuotient d) * Nat.card (TorsionQuotient d) ≤
      Nat.card (ModPowerAbelianization (CyclicCoverGroup d)
        (Nat.card (TorsionQuotient d))) := by
  have hm : Nat.card (TorsionQuotient d) ≠ 0 :=
    Nat.ne_of_gt Nat.card_pos
  letI : Finite (ModPowerAbelianization (CyclicCoverGroup d)
      (Nat.card (TorsionQuotient d))) :=
    cyclicCoverModPower_finite d hm
  let Q := TorsionQuotient d ×
    Multiplicative (ZMod (Nat.card (TorsionQuotient d)))
  let q : CyclicCoverGroup d →* Q :=
    cyclicCoverTorsionBaseModHom d (Nat.card (TorsionQuotient d))
  have hq : Function.Surjective q :=
    cyclicCoverTorsionBaseModHom_surjective d
      (Nat.card (TorsionQuotient d))
  have hqAb : Function.Surjective (Abelianization.lift q) := by
    intro y
    obtain ⟨x, hx⟩ := hq y
    exact ⟨Abelianization.of x, by
      simpa only [Abelianization.lift_apply_of] using hx⟩
  obtain ⟨qbar, hqbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      (torsionBaseMod_pow_natCard d) (Abelianization.lift q) hqAb
  rw [← torsionBaseMod_natCard d]
  exact Nat.card_le_card_of_surjective qbar hqbar

/-- The square lower bound transfers to every abstract copy of the cyclic
cover. -/
theorem torsionQuotient_card_sq_le_modPowerAbelianization_of_mulEquiv
    {K : Type*} [Group K] (d : ℕ)
    [Finite (TorsionQuotient d)]
    (e : K ≃* CyclicCoverGroup d) :
    Nat.card (TorsionQuotient d) *
        Nat.card (TorsionQuotient d) ≤
      Nat.card (ModPowerAbelianization K
        (Nat.card (TorsionQuotient d))) := by
  rw [modPowerAbelianization_natCard_eq e]
  exact torsionQuotient_card_sq_le_modPowerAbelianization d

/-- For the degree-two cyclic cover, the order-five torsion lattice gives
at least twenty-five elements after reduction modulo five. -/
theorem twentyFive_le_modPowerAbelianization_of_degreeTwo_mulEquiv
    {K : Type*} [Group K]
    (e : K ≃* CyclicCoverGroup 2) :
    25 ≤ Nat.card (ModPowerAbelianization K 5) := by
  letI : Finite (TorsionQuotient 2) :=
    Submission.SisterBundleDegreeTwoObstruction.torsionQuotient_two_finite
  simpa only [
    Submission.SisterBundleDegreeTwoObstruction.torsionQuotient_two_natCard,
    Nat.reduceMul] using
    torsionQuotient_card_sq_le_modPowerAbelianization_of_mulEquiv 2 e

/-- In every cyclic degree at least three, the mod-power abelianization at
the torsion order has strictly more than twenty-five elements. -/
theorem twentyFive_lt_modPowerAbelianization_of_degree_ge_three_mulEquiv
    {K : Type*} [Group K] {d : ℕ} (hd : 3 ≤ d)
    (e : K ≃* CyclicCoverGroup d) :
    25 < Nat.card (ModPowerAbelianization K
      (Nat.card (TorsionQuotient d))) := by
  letI : Finite (TorsionQuotient d) := torsionQuotient_finite hd
  apply lt_of_lt_of_le _
    (torsionQuotient_card_sq_le_modPowerAbelianization_of_mulEquiv d e)
  simpa only [show 25 = 5 * 5 by norm_num] using
    Nat.mul_self_lt_mul_self (torsionQuotient_natCard_gt_five hd)

end

end Submission.SisterBundleModPower
