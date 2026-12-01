module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# From the integral first Betti number to two homology directions

The geometric argument in Section 7 is conventionally stated as a lower
bound on the first Betti number.  This file converts that rank statement
into the concrete surjection onto `ℤ²` used by the finite-quotient
formalization.
-/

namespace Submission.Section7BettiHomology

open Submission.Section7PowerAbelianizationWitness

noncomputable section

universe u

/-- The torsion-free part of integral first homology, in additive notation. -/
abbrev TorsionFreeIntegralHomology
    (G : Type u) [Group G] :=
  Additive (Abelianization G) ⧸
    AddCommGroup.torsion (Additive (Abelianization G))

/-- The torsion-free quotient of the integral first homology is a torsion-free `ℤ`-module. -/
instance moduleIsTorsionFree_torsionFreeIntegralHomology (G : Type u) [Group G] :
    Module.IsTorsionFree ℤ (TorsionFreeIntegralHomology G) where
  isSMulRegular r hr := by
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with | _ a =>
    induction y using QuotientAddGroup.induction_on with | _ b =>
    simp only at hxy
    rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
      QuotientAddGroup.eq] at hxy
    rw [QuotientAddGroup.eq]
    have h2 : r • (-a + b) ∈ AddCommGroup.torsion (Additive (Abelianization G)) := by
      simpa [smul_add] using hxy
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at h2 ⊢
    obtain ⟨m, hm, h⟩ := h2
    refine ⟨((m : ℤ) * r).natAbs,
      Int.natAbs_pos.2 (mul_ne_zero (by exact_mod_cast hm.ne') hr0),
      natAbs_nsmul_eq_zero.2 ?_⟩
    rw [mul_smul, natCast_zsmul]
    exact h

/-- The usual integral first Betti number: the rank of the torsion-free
quotient of the abelianization. -/
noncomputable def integralFirstBettiNumber
    (G : Type u) [Group G] : ℕ :=
  Module.finrank ℤ (TorsionFreeIntegralHomology G)

/-- Restriction from `r` integral coordinates to the first two is
surjective whenever `2 ≤ r`. -/
private theorem firstTwoCoordinates_surjective
    {r : ℕ} (hr : 2 ≤ r) :
    Function.Surjective
      (LinearMap.pi (fun i : Fin 2 ↦
        (LinearMap.proj (R := ℤ)
          (Fin.castLE hr i) : (Fin r → ℤ) →ₗ[ℤ] ℤ))) := by
  let ι : Fin 2 → Fin r := Fin.castLE hr
  have hι : Function.Injective ι := Fin.castLE_injective hr
  intro y
  refine ⟨Function.extend ι y 0, ?_⟩
  funext i
  change Function.extend ι y 0 (ι i) = y i
  exact hι.extend_apply y 0 i

/-- If the first Betti number is at least two, the abelianization maps
onto `ℤ²`.  This is the algebraic conversion needed after the
half-lives-half-dies argument. -/
theorem hasTwoIntegralHomologyDirections_of_two_le_integralFirstBettiNumber
    (G : Type u) [Group G] [Group.FG G]
    (hbetti : 2 ≤ integralFirstBettiNumber G) :
    HasTwoIntegralHomologyDirections G := by
  let A := Additive (Abelianization G)
  let Q := TorsionFreeIntegralHomology G
  have hof : Function.Surjective
      (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization G) :=
    Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr (inferInstance : Group.FG (Abelianization G))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  letI : Module.Free ℤ Q :=
    Module.free_iff_isTorsionFree.mpr inferInstance
  let b : Module.Basis
      (Fin (Module.finrank ℤ Q)) ℤ Q :=
    Module.finBasis ℤ Q
  let restrict : (Fin (Module.finrank ℤ Q) → ℤ) →ₗ[ℤ]
      (Fin 2 → ℤ) :=
    LinearMap.pi (fun i : Fin 2 ↦
      (LinearMap.proj (R := ℤ)
        (Fin.castLE hbetti i) :
          (Fin (Module.finrank ℤ Q) → ℤ) →ₗ[ℤ] ℤ))
  let coordinates : Q →ₗ[ℤ] (Fin 2 → ℤ) :=
    restrict.comp b.equivFun.toLinearMap
  have hcoordinates : Function.Surjective coordinates :=
    (firstTwoCoordinates_surjective hbetti).comp b.equivFun.surjective
  let quotient : A →+ Q :=
    QuotientAddGroup.mk' (AddCommGroup.torsion A)
  let qAdd : A →+ (Fin 2 → ℤ) :=
    coordinates.toAddMonoidHom.comp quotient
  have hqAdd : Function.Surjective qAdd :=
    hcoordinates.comp (QuotientAddGroup.mk'_surjective _)
  let q : Abelianization G →* Multiplicative (Fin 2 → ℤ) :=
    AddMonoidHom.toMultiplicativeRight qAdd
  refine ⟨q, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hqAdd y.toAdd
  refine ⟨x.toMul, ?_⟩
  change Multiplicative.ofAdd (qAdd x) = y
  simpa using congrArg Multiplicative.ofAdd hx

end

end Submission.Section7BettiHomology
