module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

set_option maxSynthPendingDepth 3

/-!
# L2: shrinking a finite étale faithfully flat cover (pure algebra)

If `B` is finite étale faithfully flat over `A_a` and `t ∈ A`, then `B_t = B[1/t]` is finite étale
faithfully flat over `A_{a t}`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Neron.Spec.R2.L2

open Localization

section

variable {A : Type u} [CommRing A] (a t : A) (B : Type u) [CommRing B] [Algebra A B]
  [Algebra (Localization.Away a) B] [IsScalarTower A (Localization.Away a) B]

theorem isUnit_a_away_mul : IsUnit (algebraMap A (Localization.Away (a * t)) a) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * t)) (a * t)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_left this

theorem isUnit_t_away_mul : IsUnit (algebraMap A (Localization.Away (a * t)) t) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * t)) (a * t)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_right this

/-- The `A_a`-algebra structure on `A_{a t}`. -/
def awayMulAlg : Algebra (Localization.Away a) (Localization.Away (a * t)) :=
  (IsLocalization.Away.lift (S := Localization.Away a) a (isUnit_a_away_mul a t)).toAlgebra

theorem away_mul_tower : letI := awayMulAlg a t
    IsScalarTower A (Localization.Away a) (Localization.Away (a * t)) := by
  letI := awayMulAlg a t
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  show _ = IsLocalization.Away.lift a _ (algebraMap A (Localization.Away a) x)
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]

/-- Localization of a localization: `A_{a t}` is the localization of `A_a` at the image of `t`. -/
theorem away_mul_isLocalization : letI := awayMulAlg a t
    IsLocalization.Away (algebraMap A (Localization.Away a) t) (Localization.Away (a * t)) := by
  letI := awayMulAlg a t
  haveI := away_mul_tower a t
  -- compare with the canonical double localization
  let T0 := Localization.Away (algebraMap A (Localization.Away a) t)
  haveI : IsLocalization.Away (a * t) T0 := IsLocalization.Away.mul' (Localization.Away a) T0 a t
  let e : T0 ≃ₐ[A] Localization.Away (a * t) :=
    IsLocalization.algEquiv (Submonoid.powers (a * t)) T0 (Localization.Away (a * t))
  have hcomm : ∀ x : Localization.Away a,
      e (algebraMap (Localization.Away a) T0 x) = algebraMap (Localization.Away a) _ x := by
    intro x
    have : (e.toRingEquiv.toRingHom).comp (algebraMap (Localization.Away a) T0) =
        algebraMap (Localization.Away a) (Localization.Away (a * t)) := by
      refine IsLocalization.ringHom_ext (Submonoid.powers a) ?_
      ext y
      show e (algebraMap (Localization.Away a) T0 (algebraMap A (Localization.Away a) y)) =
        algebraMap (Localization.Away a) (Localization.Away (a * t))
          (algebraMap A (Localization.Away a) y)
      rw [← IsScalarTower.algebraMap_apply A (Localization.Away a) T0,
        ← IsScalarTower.algebraMap_apply A (Localization.Away a) (Localization.Away (a * t))]
      exact e.commutes y
    exact RingHom.congr_fun this x
  let e' : T0 ≃ₐ[Localization.Away a] Localization.Away (a * t) :=
    { e.toRingEquiv with commutes' := hcomm }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers _) e'

/-- **Shrinking a cover** (pure algebra). -/
theorem shrink_ring [Module.Finite (Localization.Away a) B] [Algebra.Etale (Localization.Away a) B]
    [Module.FaithfullyFlat (Localization.Away a) B] :
    ∃ (_ : Algebra (Localization.Away (a * t)) (Localization.Away (algebraMap A B t)))
      (_ : IsScalarTower A (Localization.Away (a * t)) (Localization.Away (algebraMap A B t))),
      Module.Finite (Localization.Away (a * t)) (Localization.Away (algebraMap A B t)) ∧
      Algebra.Etale (Localization.Away (a * t)) (Localization.Away (algebraMap A B t)) ∧
      Module.FaithfullyFlat (Localization.Away (a * t))
        (Localization.Away (algebraMap A B t)) := by
  letI := awayMulAlg a t
  haveI := away_mul_tower a t
  haveI := away_mul_isLocalization a t
  set B' := Localization.Away (algebraMap A B t) with hB'
  have hu : IsUnit (algebraMap A B' (a * t)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [IsScalarTower.algebraMap_apply A B B' a,
        IsScalarTower.algebraMap_apply A (Localization.Away a) B a]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map _ |>.map _
    · rw [IsScalarTower.algebraMap_apply A B B' t]
      exact IsLocalization.Away.algebraMap_isUnit (S := B') (algebraMap A B t)
  letI instA'B' : Algebra (Localization.Away (a * t)) B' :=
    (IsLocalization.Away.lift (S := Localization.Away (a * t)) (a * t) hu).toAlgebra
  haveI tow1 : IsScalarTower A (Localization.Away (a * t)) B' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show _ = IsLocalization.Away.lift (S := Localization.Away (a * t)) (a * t) hu _
      rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  haveI tow2 : IsScalarTower (Localization.Away a) (Localization.Away (a * t)) B' :=
    IsScalarTower.of_algebraMap_eq fun y => by
      have : (algebraMap (Localization.Away (a * t)) B').comp
          (algebraMap (Localization.Away a) (Localization.Away (a * t))) =
          algebraMap (Localization.Away a) B' := by
        refine IsLocalization.ringHom_ext (Submonoid.powers a) ?_
        ext x
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [← IsScalarTower.algebraMap_apply A (Localization.Away a) (Localization.Away (a * t)),
          ← IsScalarTower.algebraMap_apply A (Localization.Away a) B',
          IsScalarTower.algebraMap_apply A (Localization.Away (a * t)) B']
      exact (RingHom.congr_fun this y).symm
  haveI hloc : IsLocalization (Algebra.algebraMapSubmonoid B
      (Submonoid.powers (algebraMap A (Localization.Away a) t))) B' := by
    have : Algebra.algebraMapSubmonoid B (Submonoid.powers (algebraMap A (Localization.Away a) t)) =
        Submonoid.powers (algebraMap A B t) := by
      unfold Algebra.algebraMapSubmonoid
      rw [Submonoid.map_powers, ← IsScalarTower.algebraMap_apply]
    rw [this]; infer_instance
  haveI hpush : Algebra.IsPushout (Localization.Away a) B (Localization.Away (a * t)) B' :=
    Algebra.isPushout_of_isLocalization (Submonoid.powers (algebraMap A (Localization.Away a) t))
      (Localization.Away (a * t)) B B'
  haveI := hpush.symm
  let e := Algebra.IsPushout.equiv (Localization.Away a) (Localization.Away (a * t)) B B'
  refine ⟨inferInstance, tow1, ?_, ?_, ?_⟩
  · exact Module.Finite.equiv e.toLinearEquiv
  · exact Algebra.Etale.of_equiv e
  · exact Module.FaithfullyFlat.of_linearEquiv _ _ e.toLinearEquiv.symm

end

end KLOS.Neron.Spec.R2.L2

end
