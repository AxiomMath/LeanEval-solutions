import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialTotient
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergyCounting
import LeanEval.Chowla.ChowlaDraft.ReciprocalPolynomialBilinear

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The ball of units of small degree and its inverse map

Defines `UnitDegreeBall M t`, the inverse map `unitBallInverse`, the energy `reciprocalBallEnergy`, and bounds the cardinality of the ball and of fibres of the inversion.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
noncomputable section

variable {F : Type*} [Field F]

/-- Unit polynomials in a strict degree ball. -/
abbrev UnitDegreeBall (M : F[X]) (t : ℕ) :=
  {f : degreeLT F t // IsCoprime f.val M}

/-- The inverse residue attached to a supported degree-ball element. -/
def unitBallInverse {M : F[X]} {t : ℕ} (f : UnitDegreeBall M t) : AdjoinRoot M :=
  Ring.inverse (AdjoinRoot.mk M f.val.val)

/-- Every degree-ball support element maps to a unit of the residue ring. -/
theorem unitDegreeBall_isUnit_mk {M : F[X]} {t : ℕ} (f : UnitDegreeBall M t) :
    IsUnit (AdjoinRoot.mk M f.val.val) :=
  (polynomial_quotient_mk_isUnit_iff_isCoprime M f.val.val).mpr f.property.symm

variable [Finite F]

/-- The ball of units of small degree is finite. -/
instance finiteUnitDegreeBall (M : F[X]) (t : ℕ) : Finite (UnitDegreeBall M t) := by
  let : Finite (degreeLT F t) :=
    Finite.of_equiv (Fin t → F) (degreeLTEquiv F t).toEquiv.symm
  exact inferInstanceAs (Finite {f : degreeLT F t // IsCoprime f.val M})

/-- The inverse-ball energy uses the exact ordered tuple energy. -/
def reciprocalBallEnergy (M : F[X]) (t : ℕ) : ℕ :=
  letI := Fintype.ofFinite (UnitDegreeBall M t)
  finiteAdditiveEnergy (unitBallInverse (M := M) (t := t))

/-- The supported ball has no more elements than the full coefficient ball. -/
theorem card_unitDegreeBall_le (M : F[X]) (t : ℕ) :
    Nat.card (UnitDegreeBall M t)≤ Nat.card F^t := by
  let : Finite (degreeLT F t) :=
    Finite.of_equiv (Fin t → F) (degreeLTEquiv F t).toEquiv.symm
  have hh := Nat.card_le_card_of_injective (fun f : UnitDegreeBall M t => f.val)
    Subtype.val_injective
  simpa only [Nat.card_congr (degreeLTEquiv F t).toEquiv,Nat.card_fun,Nat.card_fin] using hh

/-- Every polynomial residue fiber in a degree ball has the uniform affine-ball bound. -/
theorem card_degreeLT_quotient_fiber_le {M : F[X]} (hM : M≠0) (t : ℕ) (r : AdjoinRoot M) :
    Nat.card {f : degreeLT F t // AdjoinRoot.mk M f.val=r}≤ Nat.card F^(t-M.natDegree) := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective r
  let S := {f : F[X] // (f-0).degree<(t : WithBot ℕ) ∧ M∣f-a}
  let : Finite S := finite_degreeBall_subtype t 0 (fun f => M∣f-a)
  let f : {f : degreeLT F t // AdjoinRoot.mk M f.val=AdjoinRoot.mk M a} → S :=
    fun f => ⟨f.val.val,by simpa using mem_degreeLT.mp f.val.property,
      AdjoinRoot.mk_eq_mk.mp f.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have he := congrArg (fun z : S => z.val) hxy
    exact Subtype.ext (Subtype.ext he)
  exact (Nat.card_le_card_of_injective f hf).trans (card_progression_ball_le t a 0 M hM)

/-- Unit inversion preserves the exact upper bound on every degree-ball residue fiber. -/
theorem card_unitBallInverse_fiber_le {M : F[X]} (hM : M≠0) (t : ℕ) (r : AdjoinRoot M) :
    Nat.card {f : UnitDegreeBall M t // unitBallInverse f=r}≤ Nat.card F^(t-M.natDegree) := by
  have hK (z : AdjoinRoot M) :
      Nat.card {f : UnitDegreeBall M t // AdjoinRoot.mk M f.val.val=z}≤ Nat.card F^(t-M.natDegree) := by
    let : Finite (degreeLT F t) :=
      Finite.of_equiv (Fin t → F) (degreeLTEquiv F t).toEquiv.symm
    let f : {f : UnitDegreeBall M t // AdjoinRoot.mk M f.val.val=z} →
        {f : degreeLT F t // AdjoinRoot.mk M f.val=z} := fun x => ⟨x.val.val,x.property⟩
    have hf : Function.Injective f := by
      intro x y hxy
      have he := congrArg (fun w : {f : degreeLT F t // AdjoinRoot.mk M f.val=z} => w.val) hxy
      exact Subtype.ext (Subtype.ext he)
    exact (Nat.card_le_card_of_injective f hf).trans (card_degreeLT_quotient_fiber_le hM t z)
  simpa only [one_mul,unitBallInverse] using card_unit_inverse_mul_fiber_le
    (fun f : UnitDegreeBall M t => AdjoinRoot.mk M f.val.val) unitDegreeBall_isUnit_mk
    1 isUnit_one (Nat.card F^(t-M.natDegree)) hK r

/-- Direct residue multiplicity gives the long-ball energy bound without squarefreeness. -/
theorem reciprocalBallEnergy_le_long {M : F[X]} (hM : M≠0) {t : ℕ}
    (ht : M.natDegree≤ t) : reciprocalBallEnergy M t≤ Nat.card F^(4*t-M.natDegree) := by
  let := Fintype.ofFinite (UnitDegreeBall M t)
  have hh := finiteAdditiveEnergy_le_card_cube_mul (unitBallInverse (M := M) (t := t))
    (Nat.card F^(t-M.natDegree)) (card_unitBallInverse_fiber_le hM t)
  calc
    _ ≤ Nat.card (UnitDegreeBall M t)^3*Nat.card F^(t-M.natDegree) := hh
    _ ≤ (Nat.card F^t)^3*Nat.card F^(t-M.natDegree) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_unitDegreeBall_le M t) 3)
    _ = Nat.card F^(4*t-M.natDegree) := by
      rw [←pow_mul,←pow_add]
      congr 1
      omega

end
end ChowlaAndTwinPrimeOverFqT
