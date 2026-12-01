module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiHomology

@[expose] public section

/-!
# Five integral homology directions give a rank-five mod-two quotient

This is the rank-five analogue of the two-coordinate compact-core bridge.
It converts a lower bound on integral first Betti number into the concrete
`32`-element mod-two quotient used by the normal-index-five selector.
-/

namespace Submission.Section7BettiModTwoRankFive

open Submission.Section7BettiHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

universe u

/-- Restriction from `r` integral coordinates to the first five is
surjective whenever `5 ≤ r`. -/
private theorem firstFiveCoordinates_surjective
    {r : ℕ} (hr : 5 ≤ r) :
    Function.Surjective
      (LinearMap.pi (fun i : Fin 5 ↦
        (LinearMap.proj (R := ℤ)
          (Fin.castLE hr i) : (Fin r → ℤ) →ₗ[ℤ] ℤ))) := by
  let ι : Fin 5 → Fin r := Fin.castLE hr
  have hι : Function.Injective ι := Fin.castLE_injective hr
  intro y
  refine ⟨Function.extend ι y 0, ?_⟩
  funext i
  change Function.extend ι y 0 (ι i) = y i
  exact hι.extend_apply y 0 i

/-- Coordinatewise reduction of five integral coordinates modulo two. -/
def fiveCoordinateReduction :
    Multiplicative (Fin 5 → ℤ) →*
      Multiplicative (Fin 5 → ZMod 2) :=
  AddMonoidHom.toMultiplicative
    (AddMonoidHom.piMap
      (fun _ : Fin 5 ↦ Int.castAddHom (ZMod 2)))

private theorem fiveCoordinateReduction_surjective :
    Function.Surjective fiveCoordinateReduction := by
  intro y
  choose z hz using fun i : Fin 5 ↦
    ZMod.intCast_surjective (y.toAdd i)
  refine ⟨Multiplicative.ofAdd z, ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  simpa [fiveCoordinateReduction] using hz i

private theorem fiveCoordinateModTwo_pow_two
    (x : Multiplicative (Fin 5 → ZMod 2)) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • x.toAdd = 0
  exact ZModModule.char_nsmul_eq_zero 2 x.toAdd

private theorem fiveCoordinateModTwo_natCard :
    Nat.card (Multiplicative (Fin 5 → ZMod 2)) = 32 := by
  calc
    Nat.card (Multiplicative (Fin 5 → ZMod 2)) =
        Nat.card (Fin 5 → ZMod 2) :=
      (Nat.card_congr Multiplicative.ofAdd).symm
    _ = Nat.card (ZMod 2) ^ Nat.card (Fin 5) := Nat.card_fun
    _ = 2 ^ 5 := by rw [Nat.card_zmod, Nat.card_fin]
    _ = 32 := by norm_num

/-- Five integral first-homology directions give at least `32` elements in
the abelianization modulo squares. -/
theorem thirtyTwo_le_modPowerAbelianization_two_of_five_le_betti
    (G : Type u) [Group G] [Group.FG G]
    (hbetti : 5 ≤ integralFirstBettiNumber G) :
    32 ≤ Nat.card (ModPowerAbelianization G 2) := by
  let A := Additive (Abelianization G)
  let Q := TorsionFreeIntegralHomology G
  have hof : Function.Surjective
      (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization G) :=
    Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr
      (inferInstance : Group.FG (Abelianization G))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  letI : Module.Free ℤ Q :=
    Module.free_iff_isTorsionFree.mpr inferInstance
  let b : Module.Basis
      (Fin (Module.finrank ℤ Q)) ℤ Q :=
    Module.finBasis ℤ Q
  let restrict : (Fin (Module.finrank ℤ Q) → ℤ) →ₗ[ℤ]
      (Fin 5 → ℤ) :=
    LinearMap.pi (fun i : Fin 5 ↦
      (LinearMap.proj (R := ℤ)
        (Fin.castLE hbetti i) :
          (Fin (Module.finrank ℤ Q) → ℤ) →ₗ[ℤ] ℤ))
  let coordinates : Q →ₗ[ℤ] (Fin 5 → ℤ) :=
    restrict.comp b.equivFun.toLinearMap
  have hcoordinates : Function.Surjective coordinates :=
    (firstFiveCoordinates_surjective hbetti).comp b.equivFun.surjective
  let quotient : A →+ Q :=
    QuotientAddGroup.mk' (AddCommGroup.torsion A)
  let qAdd : A →+ (Fin 5 → ℤ) :=
    coordinates.toAddMonoidHom.comp quotient
  have hqAdd : Function.Surjective qAdd :=
    hcoordinates.comp (QuotientAddGroup.mk'_surjective _)
  let q : Abelianization G →* Multiplicative (Fin 5 → ℤ) :=
    AddMonoidHom.toMultiplicativeRight qAdd
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := hqAdd y.toAdd
    refine ⟨x.toMul, ?_⟩
    change Multiplicative.ofAdd (qAdd x) = y
    simpa using congrArg Multiplicative.ofAdd hx
  let r : Abelianization G →*
      Multiplicative (Fin 5 → ZMod 2) :=
    fiveCoordinateReduction.comp q
  have hr : Function.Surjective r :=
    fiveCoordinateReduction_surjective.comp hq
  letI : Finite (ModPowerAbelianization G 2) :=
    modPowerAbelianization_finite G (by norm_num)
  obtain ⟨rbar, hrbar⟩ :=
    exists_surjective_modPowerAbelianization_lift
      fiveCoordinateModTwo_pow_two r hr
  rw [← fiveCoordinateModTwo_natCard]
  exact Nat.card_le_card_of_surjective rbar hrbar

end

end Submission.Section7BettiModTwoRankFive
