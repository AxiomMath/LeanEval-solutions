module

import TauCeti.Algebra.Group.Units.Basic

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Phi
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Torus

/-!
# `Φ(Dt α) = (1, [α])`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal
  CFSG.ClassicalInvolution CFSG.LieType.Universal.Spin
open scoped commutatorElement

variable {m : ℕ} {K : Type} [Field K] {b c : K}

theorem polar_qs (x y : Idx m → K) :
    QuadraticMap.polar (qs m K b c) x y = Bf b c x y := by
  rw [qs_polar (b := b) (c := c), Q_add (b := b) (c := c)]; ring

theorem Q_E0_sub (r : K) :
    Q (m + 1) K b c ((E0 m : Idx (m + 1) → K) - r • (F0 m : Idx (m + 1) → K)) = - r := by
  have h := Q_add (b := b) (c := c) (E0 m) ((-r) • F0 m)
  rw [Q_smul, Q_F0, Q_E0, Bf_smul_right, Bf_E0_F0] at h
  have e : (E0 m : Idx (m + 1) → K) - r • (F0 m : Idx (m + 1) → K) =
      (E0 m : Idx (m + 1) → K) + (-r) • (F0 m : Idx (m + 1) → K) := by module
  rw [e, h]; ring

theorem Dt_apply_e0 (α : Kˣ) (x : Idx (m + 1) → K) :
    act (Dt m K α) x (.inl 0) = (α : K) * x (.inl 0) := by
  rw [act_Dt_apply]; simp [daOf, dtS]

theorem Dt_apply_f0 (α : Kˣ) (x : Idx (m + 1) → K) :
    act (Dt m K α) x (.inr (.inl 0)) = ((α⁻¹ : Kˣ) : K) * x (.inr (.inl 0)) := by
  rw [act_Dt_apply]; simp [daOf, dtS]

theorem Dt_apply_other (α : Kˣ) (x : Idx (m + 1) → K) (k : Idx (m + 1)) (h1 : k ≠ .inl 0)
    (h2 : k ≠ .inr (.inl 0)) : act (Dt m K α) x k = x k := by
  rw [act_Dt_apply]
  rcases k with i | i | j
  · have : i ≠ 0 := fun h => h1 (by rw [h])
    simp [daOf, dtS, Function.update_apply, this]
  · have : i ≠ 0 := fun h => h2 (by rw [h])
    simp [daOf, dtS, Function.update_apply, this]
  · simp [daOf]

/-- Coordinates of the reflection in `E₀ - r F₀`. -/
theorem refl_apply (r : K) (hr : r ≠ 0) (x : Idx (m + 1) → K)
    [Invertible (qs (m + 1) K b c ((E0 m : Idx (m + 1) → K) - r • (F0 m : Idx (m + 1) → K)))] (k : Idx (m + 1)) :
    (reflection (qs (m + 1) K b c) ((E0 m : Idx (m + 1) → K) - r • (F0 m : Idx (m + 1) → K)) x) k =
      x k - ((x (.inr (.inl 0)) - r * x (.inl 0)) / (-r)) *
        (((E0 m : Idx (m + 1) → K) - r • (F0 m : Idx (m + 1) → K)) k) := by
  rw [reflection_apply_eq_sub_div, polar_qs, qs_apply, Q_E0_sub, Bf_comm, Bf_sub_right,
    Bf_smul_right, Bf_E0_right, Bf_F0_right]
  simp [Pi.sub_apply, Pi.smul_apply]

theorem Dt_mem_og (b c : K) (α : Kˣ) :
    toLinEquiv (Idx (m + 1)) K (Dt m K α) ∈ orthogonalGroup (qs (m + 1) K b c) := by
  have := Dt_mem_iso (m := m) b c α
  rw [iso_eq_comap] at this
  exact this

theorem Dt_eq_refl [Finite K] [Invertible (2 : K)] (α : Kˣ)
    [Invertible (qs (m + 1) K b c ((E0 m : Idx (m + 1) → K) - (1 : K) • (F0 m : Idx (m + 1) → K)))]
    [Invertible (qs (m + 1) K b c ((E0 m : Idx (m + 1) → K) - (α : K) • (F0 m : Idx (m + 1) → K)))] :
    (⟨toLinEquiv (Idx (m + 1)) K (Dt m K α), Dt_mem_og b c α⟩ :
        orthogonalGroup (qs (m + 1) K b c)) =
      reflectionOrthogonal (qs (m + 1) K b c)
          ((E0 m : Idx (m + 1) → K) - (1 : K) • (F0 m : Idx (m + 1) → K)) *
        reflectionOrthogonal (qs (m + 1) K b c)
          ((E0 m : Idx (m + 1) → K) - (α : K) • (F0 m : Idx (m + 1) → K)) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext k
  have hα : (α : K) ≠ 0 := α.ne_zero
  show act (Dt m K α) x k = _
  rw [Subgroup.coe_mul, LinearEquiv.mul_apply, coe_reflectionOrthogonal, coe_reflectionOrthogonal]
  rw [refl_apply 1 one_ne_zero, refl_apply (α : K) hα x k, refl_apply (α : K) hα x (.inr (.inl 0)),
    refl_apply (α : K) hα x (.inl 0)]
  by_cases h1 : k = .inl 0
  · subst h1
    rw [Dt_apply_e0]
    simp [E0, F0, Pi.single_apply]
    field_simp
    ring
  by_cases h2 : k = .inr (.inl 0)
  · subst h2
    rw [Dt_apply_f0]
    simp [E0, F0, Pi.single_apply]
    field_simp
    ring
  · rw [Dt_apply_other α x k h1 h2]
    simp [E0, F0, Pi.single_apply, h1, h2]

theorem phi_Dt [Finite K] [Invertible (2 : K)] (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (α : Kˣ) :
    detSpinorNorm (nondegenerate_quadMinus_of_finite (m + 2) K hbc)
      ⟨toLinEquiv (Idx (m + 1)) K (Dt m K α), Dt_mem_og b c α⟩ = (1, squareClassHom α) := by
  have hu0 : qs (m + 1) K b c ((E0 m : Idx (m + 1) → K) - (1 : K) • (F0 m : Idx (m + 1) → K)) ≠ 0 := by
    rw [qs_apply, Q_E0_sub]; simp
  have hw0 : qs (m + 1) K b c ((E0 m : Idx (m + 1) → K) - (α : K) • (F0 m : Idx (m + 1) → K)) ≠ 0 := by
    rw [qs_apply, Q_E0_sub]; simpa using α.ne_zero
  letI iu := invertibleOfNonzero hu0
  letI iw := invertibleOfNonzero hw0
  rw [Dt_eq_refl α, map_mul, detSpinorNorm_reflectionOrthogonal, detSpinorNorm_reflectionOrthogonal]
  refine Prod.ext (by simp) ?_
  show squareClassHom _ * squareClassHom _ = squareClassHom α
  rw [← map_mul]
  congr 1
  apply Units.ext
  have h1 : Q (m + 1) K b c ((E0 m : Idx (m + 1) → K) - F0 m) = -1 := by
    simpa using Q_E0_sub (m := m) (b := b) (c := c) (1 : K)
  simp [unitOfInvertible, qs_apply, Q_E0_sub, h1]

end CFSG.LeanEval.Ore.OmegaMinus
