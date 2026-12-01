module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Finitely many elements of `Frac R` lie in `R[1/s]`

For a domain `R` with fraction field `K'` and a finite set `j ⊆ K'`, there is `s ≠ 0` such that
every localization `R₁ = R[1/s]` (as an `R₁`-algebra structure on `K'`) contains `ℤ[j]`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.MordellWeil.Weak.Spreading

variable {K' : Type u} [Field K'] {R : Type u} [CommRing R] [IsDomain R] [Algebra R K']
  [IsFractionRing R K']

theorem exists_denominator (j : Finset K') :
    ∃ s : R, s ≠ 0 ∧ ∀ x ∈ j, ∃ (r t : R), t ≠ 0 ∧ t ∣ s ∧
      algebraMap R K' r = x * algebraMap R K' t := by
  classical
  have h : ∀ x : K', ∃ p : R × nonZeroDivisors R, x * algebraMap R K' p.2 = algebraMap R K' p.1 :=
    fun x => IsLocalization.surj (nonZeroDivisors R) x
  choose p hp using h
  refine ⟨∏ x ∈ j, ((p x).2 : R), ?_, fun x hx => ⟨(p x).1, (p x).2, nonZeroDivisors.coe_ne_zero (p x).2,
    Finset.dvd_prod_of_mem _ hx, (hp x).symm⟩⟩
  exact Finset.prod_ne_zero_iff.2 fun x _ => nonZeroDivisors.coe_ne_zero (p x).2

theorem exists_ringHom_adjoin (j : Finset K') (s : R) (hs : ∀ x ∈ j, ∃ (r t : R), t ≠ 0 ∧ t ∣ s ∧
      algebraMap R K' r = x * algebraMap R K' t)
    (R₁ : Type u) [CommRing R₁] [Algebra R R₁] [IsLocalization.Away s R₁] [Algebra R₁ K']
    [IsScalarTower R R₁ K'] :
    ∃ φ : Algebra.adjoin ℤ (j : Set K') →+* R₁, ∀ b, algebraMap R₁ K' (φ b) = (b : K') := by
  have hinj : Function.Injective (algebraMap R₁ K') := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (S := R₁) s a
    have h1 : algebraMap R K' r = 0 := by
      rw [IsScalarTower.algebraMap_apply R R₁ K', ← hr, map_mul, ha, zero_mul]
    have h2 : r = 0 := (IsFractionRing.injective R K') (by rw [h1, map_zero])
    rw [h2, map_zero] at hr
    have hu : IsUnit (algebraMap R R₁ (s ^ n)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := R₁) s).pow n
    exact (hu.mul_left_eq_zero).1 (by simpa using hr)
  have hmem : ∀ x ∈ j, ∃ y : R₁, algebraMap R₁ K' y = x := by
    intro x hx
    obtain ⟨r, t, ht0, hts, hrt⟩ := hs x hx
    obtain ⟨u, hu⟩ := hts
    have hsu : IsUnit (algebraMap R R₁ s) := IsLocalization.Away.algebraMap_isUnit s
    have htu : IsUnit (algebraMap R R₁ t) := by
      rw [hu, map_mul] at hsu
      exact isUnit_of_mul_isUnit_left hsu
    refine ⟨algebraMap R R₁ r * ↑htu.unit⁻¹, ?_⟩
    have ht : algebraMap R K' t ≠ 0 :=
      fun h => ht0 ((IsFractionRing.injective R K') (by rw [h, map_zero]))
    apply mul_right_cancel₀ ht
    rw [← hrt, map_mul, ← IsScalarTower.algebraMap_apply R R₁ K', IsScalarTower.algebraMap_apply R R₁ K' t,
      mul_assoc, ← map_mul]
    simp [IsScalarTower.algebraMap_apply R R₁ K']
  let S : Subalgebra ℤ K' := (algebraMap R₁ K').toIntAlgHom.range
  have hB : Algebra.adjoin ℤ (j : Set K') ≤ S := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨y, hy⟩ := hmem x hx
    exact ⟨y, hy⟩
  have hex : ∀ b : Algebra.adjoin ℤ (j : Set K'), ∃ y : R₁, algebraMap R₁ K' y = (b : K') := by
    intro b
    exact hB b.2
  choose g hg using hex
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hg⟩
  · apply hinj; rw [hg]; simp
  · intro a b; apply hinj; rw [hg, map_mul, hg, hg]; simp
  · apply hinj; rw [hg]; simp
  · intro a b; apply hinj; rw [hg, map_add, hg, hg]; simp

end KLOS.MordellWeil.Weak.Spreading

end
