module

public import StacksFrontier.RingTheory.GeometricallyIntegral.FibreLocusBaseChangeDescent
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Tower
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Subalgebra
public import Mathlib.RingTheory.Localization.BaseChange

set_option maxSynthPendingDepth 3

/-!
# Generic fibre of `Spec B → Spec A` is geometrically irreducible when `Frac A` is algebraically
closed in `K = Frac B`
-/

@[expose] public noncomputable section

open Algebra
open scoped TensorProduct

universe u

namespace KLOS.Irred

/-- The generic point lies in the geometrically irreducible fibre locus once the generic fibre is
geometrically irreducible over a fraction field. -/
theorem mem_locus_bot_of_isGeometricallyIrreducible (D T F : Type u)
    [CommRing D] [IsDomain D] [CommRing T] [Algebra D T] [Field F] [Algebra D F]
    [IsFractionRing D F] (h : IsGeometricallyIrreducible F (F ⊗[D] T)) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyIrreducibleFibreLocus D T := by
  intro κ _ _ hker
  have hinj : Function.Injective (algebraMap D κ) :=
    (RingHom.injective_iff_ker_eq_bot _).mpr (by simpa using hker)
  let _ : Algebra F κ := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower D F κ := IsScalarTower.of_algebraMap_eq fun d =>
    (IsFractionRing.lift_algebraMap hinj d).symm
  have hirr := (isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct F
    (F ⊗[D] T)).mp h κ
  exact (irreducibleSpace_primeSpectrum_congr (fibreTensorEquiv D T F κ)).mpr
    ((irreducibleSpace_primeSpectrum_congr
      (Algebra.TensorProduct.comm F (F ⊗[D] T) κ).toRingEquiv).mp hirr)


variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The `A`-algebra structure on an intermediate field `F ⊇ A`. -/
@[instance_reducible]
def algAF (A : Subalgebra k K) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring) : Algebra A F :=
  ({ toFun := fun a => ⟨a.1, hAF a.2⟩
     map_one' := rfl
     map_mul' := fun _ _ => rfl
     map_zero' := rfl
     map_add' := fun _ _ => rfl } : A →+* F).toAlgebra

theorem algAF_scalarTower (A : Subalgebra k K) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring) :
    letI := algAF A F hAF
    IsScalarTower A F K :=
  letI := algAF A F hAF
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algAF_isFractionRing (A : Subalgebra k K) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) :
    letI := algAF A F hAF
    IsFractionRing A F := by
  letI := algAF A F hAF
  have hinjAF : Function.Injective (algebraMap A F) := fun a b h => Subtype.ext (congrArg (fun x : F => (x : K)) h)
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [hinjAF h]⟩⟩
  · refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    exact nonZeroDivisors.coe_ne_zero y (hinjAF (h0.trans (map_zero _).symm))
  · obtain ⟨a, ha, c, hc0, hc0', hz⟩ := hFrac z.1 z.2
    have hc' : (⟨c, hc0⟩ : A) ∈ nonZeroDivisors A :=
      mem_nonZeroDivisors_of_ne_zero (fun h => hc0' (congrArg Subtype.val h))
    refine ⟨(⟨a, ha⟩, ⟨⟨c, hc0⟩, hc'⟩), Subtype.ext ?_⟩
    show z.1 * c = a
    rw [hz]
    exact div_mul_cancel₀ _ hc0'

theorem generic_mem_aux (A B : Subalgebra k K) (hAB : A ≤ B) (F : IntermediateField k K)
    (hAF : A.toSubring ≤ F.toSubalgebra.toSubring)
    (hFrac : ∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c)
    (hBK : ∀ x : K, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c)
    (hc : ∀ x : K, IsAlgebraic F x → x ∈ F) :
    letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Algebra.geometricallyIrreducibleFibreLocus A B := by
  letI : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI := algAF A F hAF
  haveI : IsScalarTower A F K := algAF_scalarTower A F hAF
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFractionRing A F := algAF_isFractionRing A F hAF hFrac
  have hgi : Algebra.IsGeometricallyIrreducible F K := by
    apply Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot
    refine IntermediateField.ext fun x => ?_
    rw [IntermediateField.mem_bot, mem_algebraicClosure_iff]
    exact ⟨fun h => ⟨⟨x, hc x h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ isAlgebraic_algebraMap y⟩
  let ψ : F ⊗[A] B →ₐ[F] K :=
    Algebra.TensorProduct.lift (Algebra.ofId F K) (IsScalarTower.toAlgHom A B K)
      (fun _ _ => Commute.all _ _)
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun t ht => ?_
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors A)
      (TensorProduct.mk A F B 1) t
    have h1 : ψ (s • t) = 0 := by
      rw [AlgHom.map_smul_of_tower, ht, smul_zero]
    have h2 : ψ (s • t) = (b : K) := by
      rw [hs]
      simp [ψ]
    have hb : b = 0 := Subtype.ext (h2 ▸ h1)
    have h3 : s • t = 0 := by rw [hs]; simp [hb]
    have hu : IsUnit (algebraMap A F s) := IsLocalization.map_units F s
    rw [Submonoid.smul_def, ← algebraMap_smul F (s : A) t] at h3
    exact (hu.smul_eq_zero).mp h3
  have : Algebra.IsGeometricallyIrreducible F (F ⊗[A] B) :=
    Stacks.Irreducibility.TrivialSepClosure.isGeometricallyIrreducible_of_injective ψ hψ
  exact mem_locus_bot_of_isGeometricallyIrreducible A B F this

end KLOS.Irred

end
