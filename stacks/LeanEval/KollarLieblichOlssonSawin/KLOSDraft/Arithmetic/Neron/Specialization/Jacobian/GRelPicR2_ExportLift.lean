module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Maximal

set_option maxSynthPendingDepth 3

/-!
# Lifting a field point along a finite faithfully flat cover

If `B` is finite, faithfully flat over `A_a` and `ψ : A → L` is a field point with `ψ a ≠ 0`, then
there is a finite field extension `L'/L` and a lift `β : B → L'` of `ρ ∘ ψ`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Neron.Spec.G.R2.Export

theorem exists_finite_lift {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (a : A)
    [Algebra (Localization.Away a) B] [IsScalarTower A (Localization.Away a) B]
    [Module.Finite (Localization.Away a) B] [Module.FaithfullyFlat (Localization.Away a) B]
    {L : Type u} [Field L] (ψ : A →+* L) (ha : ψ a ≠ 0) :
    ∃ (L' : Type u) (_ : Field L') (ρ : L →+* L') (β : B →+* L'),
      β.comp (algebraMap A B) = ρ.comp ψ ∧ @Module.Finite L L' _ _ ρ.toAlgebra.toModule := by
  classical
  have hu : IsUnit (ψ a) := Ne.isUnit ha
  let ψa : Localization.Away a →+* L := IsLocalization.Away.lift a hu
  letI : Algebra (Localization.Away a) L := ψa.toAlgebra
  haveI : Module.FaithfullyFlat L (TensorProduct (Localization.Away a) L B) :=
    Module.FaithfullyFlat.instTensorProduct (Localization.Away a) B L
  haveI : Nontrivial (TensorProduct (Localization.Away a) L B) := by
    exact Module.FaithfullyFlat.rTensor_nontrivial (Localization.Away a) B L
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct (Localization.Away a) L B)
  haveI := hm.isPrime
  let R := TensorProduct (Localization.Away a) L B
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite L R := inferInstance
  have this : Module.Finite L (R ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ L m).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨R ⧸ m, inferInstance, algebraMap L (R ⧸ m),
    (Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[Localization.Away a] R).toRingHom,
    ?_, ?_⟩
  · ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : (Algebra.TensorProduct.includeRight : B →ₐ[Localization.Away a] R)
        (algebraMap A B x) = algebraMap L R (ψ x) := by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away a) B x]
      have e1 := (Algebra.TensorProduct.includeRight : B →ₐ[Localization.Away a] R).commutes
        (algebraMap A (Localization.Away a) x)
      have e2 := (Algebra.TensorProduct.includeLeft : L →ₐ[Localization.Away a] R).commutes
        (algebraMap A (Localization.Away a) x)
      rw [e1, ← e2]
      have : algebraMap (Localization.Away a) L (algebraMap A (Localization.Away a) x) = ψ x :=
        IsLocalization.Away.lift_eq a hu x
      rw [this]; rfl
    rw [h1]; rfl
  · have e : (algebraMap L (R ⧸ m)).toAlgebra = (inferInstance : Algebra L (R ⧸ m)) :=
      Algebra.algebra_ext _ _ (fun _ => rfl)
    rw [e]; exact this

end KLOS.Neron.Spec.G.R2.Export

end
