module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Localization.FractionRing

set_option maxSynthPendingDepth 3

/-!
# The fraction field of a finitely generated `ℤ`-algebra domain of characteristic zero

It is essentially of finite type over `ℚ`.
-/

@[expose] public section

open Algebra

namespace KLOS.Ji

theorem essFiniteType_rat_of_isFractionRing (A K : Type*) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] :
    Algebra.EssFiniteType ℚ K := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType ℤ A›.out
  let σ : Finset K := s.image (algebraMap A K)
  have hA : ∀ a : A, algebraMap A K a ∈ Algebra.adjoin ℚ (σ : Set K) := by
    have : (⊤ : Subalgebra ℤ A) ≤
        Subalgebra.comap (IsScalarTower.toAlgHom ℤ A K)
          ((Algebra.adjoin ℚ (σ : Set K)).restrictScalars ℤ) := by
      rw [← hs]
      apply Algebra.adjoin_le
      intro x hx
      exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    intro a
    exact this (Algebra.mem_top (x := a))
  rw [Algebra.essFiniteType_iff]
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb' : algebraMap A K b ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  refine ⟨algebraMap A K b, hA b, hb'.isUnit, ?_⟩
  rw [div_mul_cancel₀ _ hb']
  exact hA a

end KLOS.Ji

end
