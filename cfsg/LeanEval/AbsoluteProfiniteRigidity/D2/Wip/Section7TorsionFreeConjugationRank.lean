module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiHomology
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7OrderFiveRationalRank
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

/-!
# Conjugation on rationalized torsion-free first homology

For a normal subgroup, ambient conjugation acts on the torsion-free quotient
of its integral abelianization.  This file extends that action to the
rationals and combines an order-five action with a fixed nonzero class.
-/

open Group

namespace Submission.Section7TorsionFreeConjugationRank

noncomputable section

def torsionQuotientEquiv {A : Type*} [AddCommGroup A]
    (e : A ≃+ A) :
    A ⧸ AddCommGroup.torsion A ≃+ A ⧸ AddCommGroup.torsion A :=
  QuotientAddGroup.congr _ _ e e.map_torsion

example {A : Type*} [AddCommGroup A] (e : A ≃+ A) (a : A) :
    torsionQuotientEquiv e (a : A ⧸ AddCommGroup.torsion A) =
      (e a : A ⧸ AddCommGroup.torsion A) := by
  rfl

def torsionFreeConjugationAction {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] :
    G →* MulAut (Multiplicative
      (Submission.Section7BettiHomology.TorsionFreeIntegralHomology C)) where
  toFun g := (torsionQuotientEquiv
    (MulAut.conjNormal g).abelianizationCongr.toAdditive).toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro q
    apply Multiplicative.toAdd.injective
    change torsionQuotientEquiv
      (MulAut.conjNormal (H := C) 1).abelianizationCongr.toAdditive q.toAdd =
        q.toAdd
    refine QuotientAddGroup.induction_on q.toAdd ?_
    intro a
    change (↑((MulAut.conjNormal (H := C) 1).abelianizationCongr.toAdditive a) :
      Submission.Section7BettiHomology.TorsionFreeIntegralHomology C) = ↑a
    apply congrArg (QuotientAddGroup.mk'
      (AddCommGroup.torsion (Additive (Abelianization C))))
    have hc : MulAut.conjNormal (H := C) (1 : G) = 1 :=
      map_one (MulAut.conjNormal (H := C))
    rw [hc]
    change Additive.ofMul
      ((MulEquiv.refl C).abelianizationCongr a.toMul) = a
    rw [abelianizationCongr_refl]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro q
    apply Multiplicative.toAdd.injective
    change torsionQuotientEquiv
        (MulAut.conjNormal (H := C) (g * h)).abelianizationCongr.toAdditive q.toAdd =
      torsionQuotientEquiv
        (MulAut.conjNormal (H := C) g).abelianizationCongr.toAdditive
        (torsionQuotientEquiv
          (MulAut.conjNormal (H := C) h).abelianizationCongr.toAdditive q.toAdd)
    refine QuotientAddGroup.induction_on q.toAdd ?_
    intro a
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective a.toMul
    change (↑((MulAut.conjNormal (H := C) (g * h)).abelianizationCongr.toAdditive
        (Additive.ofMul (Abelianization.of c))) :
      Submission.Section7BettiHomology.TorsionFreeIntegralHomology C) =
      ↑((MulAut.conjNormal (H := C) g).abelianizationCongr.toAdditive
        ((MulAut.conjNormal (H := C) h).abelianizationCongr.toAdditive
          (Additive.ofMul (Abelianization.of c))))
    apply congrArg (QuotientAddGroup.mk'
      (AddCommGroup.torsion (Additive (Abelianization C))))
    apply Additive.toMul.injective
    change
      (MulAut.conjNormal (H := C) (g * h)).abelianizationCongr
          (Abelianization.of c) =
        (MulAut.conjNormal (H := C) g).abelianizationCongr
          ((MulAut.conjNormal (H := C) h).abelianizationCongr
            (Abelianization.of c))
    rw [abelianizationCongr_of, abelianizationCongr_of,
      abelianizationCongr_of]
    congr 1
    apply Subtype.ext
    simp [MulAut.conjNormal_apply]

abbrev Rationalization (Q : Type*) [AddCommGroup Q] [Module ℤ Q] :=
  TensorProduct ℤ ℚ Q

def rationalizeLinearMap {Q : Type*} [AddCommGroup Q] [Module ℤ Q]
    (f : Module.End ℤ Q) : Module.End ℚ (Rationalization Q) :=
  (TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ) f

theorem rationalizeLinearMap_mul {Q : Type*} [AddCommGroup Q] [Module ℤ Q]
    (f g : Module.End ℤ Q) :
    rationalizeLinearMap (f * g) =
      rationalizeLinearMap f * rationalizeLinearMap g := by
  exact TensorProduct.AlgebraTensorModule.lTensor_mul f g

theorem rationalizeLinearMap_one {Q : Type*} [AddCommGroup Q] [Module ℤ Q] :
    rationalizeLinearMap (1 : Module.End ℤ Q) = 1 := by
  exact TensorProduct.AlgebraTensorModule.lTensor_one

def rationalInclusion {Q : Type*} [AddCommGroup Q] [Module ℤ Q] :
    Q →+ Rationalization Q :=
  (TensorProduct.mk ℤ ℚ Q) 1

theorem rationalInclusion_injective {Q : Type*} [AddCommGroup Q]
    [Module ℤ Q] [Module.Free ℤ Q] :
    Function.Injective (rationalInclusion (Q := Q)) := by
  exact Module.Flat.tensorProduct_mk_injective ℤ Q ℚ

def integralTorsionFreeConjugationAction {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] :
    G →* Module.End ℤ
      (Submission.Section7BettiHomology.TorsionFreeIntegralHomology C) where
  toFun g := ((AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction C g)).toIntLinearEquiv :
    _ ≃ₗ[ℤ] _).toLinearMap
  map_one' := by
    ext q
    change Multiplicative.toAdd
      (torsionFreeConjugationAction C 1 (Multiplicative.ofAdd q)) = q
    rw [map_one]
    rfl
  map_mul' g h := by
    ext q
    change Multiplicative.toAdd
      (torsionFreeConjugationAction C (g * h) (Multiplicative.ofAdd q)) =
        Multiplicative.toAdd
          (torsionFreeConjugationAction C g
            (Multiplicative.ofAdd (Multiplicative.toAdd
              (torsionFreeConjugationAction C h (Multiplicative.ofAdd q)))))
    rw [map_mul]
    rfl

def rationalTorsionFreeConjugationAction {G : Type*} [Group G]
    (C : Subgroup G) [C.Normal] :
    G →* Module.End ℚ (Rationalization
      (Submission.Section7BettiHomology.TorsionFreeIntegralHomology C)) where
  toFun g := rationalizeLinearMap
    (integralTorsionFreeConjugationAction C g)
  map_one' := by
    rw [map_one, rationalizeLinearMap_one]
  map_mul' g h := by
    rw [map_mul, rationalizeLinearMap_mul]

theorem rationalTorsionFreeConjugationAction_inclusion
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (g : G)
    (q : Submission.Section7BettiHomology.TorsionFreeIntegralHomology C) :
    rationalTorsionFreeConjugationAction C g (rationalInclusion q) =
      rationalInclusion (AddEquiv.toMultiplicative.symm
        (torsionFreeConjugationAction C g) q) := by
  change ((TensorProduct.AlgebraTensorModule.lTensor ℚ ℚ)
    (((AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction C g)).toIntLinearEquiv :
      _ ≃ₗ[ℤ] _).toLinearMap)) (1 ⊗ₜ[ℤ] q) =
        1 ⊗ₜ[ℤ] (AddEquiv.toMultiplicative.symm
          (torsionFreeConjugationAction C g) q)
  change (LinearMap.lTensor ℚ
    (((AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction C g)).toIntLinearEquiv :
      _ ≃ₗ[ℤ] _).toLinearMap)) (1 ⊗ₜ[ℤ] q) = _
  rw [LinearMap.lTensor_tmul]
  rfl

theorem rationalTorsionFreeConjugationAction_ne_one
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    [Module.Free ℤ
      (Submission.Section7BettiHomology.TorsionFreeIntegralHomology C)]
    (g : G)
    (hne : torsionFreeConjugationAction C g ≠ 1) :
    rationalTorsionFreeConjugationAction C g ≠ 1 := by
  intro hrational
  apply hne
  apply MulEquiv.ext
  intro q
  apply Multiplicative.toAdd.injective
  apply rationalInclusion_injective
    (Q := Submission.Section7BettiHomology.TorsionFreeIntegralHomology C)
  have hi := rationalTorsionFreeConjugationAction_inclusion C g q.toAdd
  rw [hrational] at hi
  simpa using hi.symm

theorem torsionFreeConjugationAction_of_mem
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal] (c : C) :
    torsionFreeConjugationAction C (c : G) = 1 := by
  apply MulEquiv.ext
  intro q
  apply Multiplicative.toAdd.injective
  change torsionQuotientEquiv
      (MulAut.conjNormal (H := C) (c : G)).abelianizationCongr.toAdditive
        q.toAdd = q.toAdd
  refine QuotientAddGroup.induction_on q.toAdd ?_
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a.toMul
  change (↑((MulAut.conjNormal (H := C) (c : G)).abelianizationCongr.toAdditive
      (Additive.ofMul (Abelianization.of x))) :
    Submission.Section7BettiHomology.TorsionFreeIntegralHomology C) =
      ↑(Additive.ofMul (Abelianization.of x))
  apply congrArg (QuotientAddGroup.mk'
    (AddCommGroup.torsion (Additive (Abelianization C))))
  apply Additive.toMul.injective
  change (MulAut.conjNormal (H := C) (c : G)).abelianizationCongr
      (Abelianization.of x) = Abelianization.of x
  rw [abelianizationCongr_of]
  change Abelianization.of (c * x * c⁻¹) = Abelianization.of x
  simp only [map_mul, map_inv]
  rw [mul_comm (Abelianization.of c) (Abelianization.of x),
    mul_assoc, mul_inv_cancel, mul_one]

theorem five_le_integralFirstBettiNumber_of_conjugation
    {G : Type*} [Group G] (C : Subgroup G) [C.Normal]
    (hfg : Group.FG C) (g : G) (hpowmem : g ^ 5 ∈ C)
    (hne : torsionFreeConjugationAction C g ≠ 1)
    (q : Submission.Section7BettiHomology.TorsionFreeIntegralHomology C)
    (hq : q ≠ 0)
    (hfix : AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction C g) q = q) :
    5 ≤ Submission.Section7BettiHomology.integralFirstBettiNumber C := by
  let A := Additive (Abelianization C)
  let Q := Submission.Section7BettiHomology.TorsionFreeIntegralHomology C
  letI : Group.FG C := hfg
  have hof : Function.Surjective
      (Abelianization.of : C →* Abelianization C) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization C) := Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr (inferInstance : Group.FG (Abelianization C))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  letI : Module.Free ℤ Q := Module.free_iff_isTorsionFree.mpr inferInstance
  let V := Rationalization Q
  letI : FiniteDimensional ℚ V := by infer_instance
  let f : Module.End ℚ V := rationalTorsionFreeConjugationAction C g
  have hactionPow : torsionFreeConjugationAction C (g ^ 5) = 1 := by
    simpa using torsionFreeConjugationAction_of_mem C ⟨g ^ 5, hpowmem⟩
  have hintegralPow : integralTorsionFreeConjugationAction C (g ^ 5) = 1 := by
    change ((AddEquiv.toMultiplicative.symm
      (torsionFreeConjugationAction C (g ^ 5))).toIntLinearEquiv :
        Q ≃ₗ[ℤ] Q).toLinearMap = 1
    rw [hactionPow]
    ext x
    rfl
  have hrationalPow : rationalTorsionFreeConjugationAction C (g ^ 5) = 1 := by
    change rationalizeLinearMap
      (integralTorsionFreeConjugationAction C (g ^ 5)) = 1
    rw [hintegralPow, rationalizeLinearMap_one]
  have hfpow : f ^ 5 = 1 := by
    change (rationalTorsionFreeConjugationAction C g) ^ 5 = 1
    rw [← map_pow]
    exact hrationalPow
  have hfne : f ≠ 1 :=
    rationalTorsionFreeConjugationAction_ne_one C g hne
  let v : V := rationalInclusion q
  have hv : v ≠ 0 := by
    intro hv
    apply hq
    apply rationalInclusion_injective (Q := Q)
    dsimp [v, V] at hv
    simpa [rationalInclusion] using hv
  have hvfix : f v = v := by
    change rationalTorsionFreeConjugationAction C g (rationalInclusion q) =
      rationalInclusion q
    rw [rationalTorsionFreeConjugationAction_inclusion C g, hfix]
  have hrank : 5 ≤ Module.finrank ℚ V :=
    Submission.Section7OrderFiveRationalRank.five_le_finrank_of_order_five_of_nontrivial_of_fixed
        f hfpow hfne v hv hvfix
  change 5 ≤ Module.finrank ℤ Q
  simpa [V, Rationalization] using hrank

end

end Submission.Section7TorsionFreeConjugationRank
