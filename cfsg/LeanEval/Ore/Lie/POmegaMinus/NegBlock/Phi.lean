module

import TauCeti.Algebra.Group.Units.Basic

public import LeanEval.Ore.Lie.POmegaMinus.NegBlock.Spinor
public import LeanEval.Ore.Lie.POmegaMinus.TorusParams
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.Odd

/-!
# `Φ = (det, spinor norm)`: membership in `Ω`, determinant of matrices, class selection
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CliffordAlgebra CFSG.ClassicalGroups.Orthogonal
  CFSG.ClassicalInvolution CFSG.LieType.Universal.Spin
open scoped commutatorElement

variable {K : Type} [Field K] {b c : K}

/-- `Φ = 1` on an isometry of `Idx M` (`M ≥ 2`, odd characteristic) puts it in `Ω`. -/
theorem mem_omega_of_phi [Finite K] [Invertible (2 : K)] {M : ℕ} (hM : 2 ≤ M)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (z : GL (Idx M) K) (hz : z ∈ Iso M K b c)
    (hΦ : detSpinorNorm (nondegenerate_quadMinus_of_finite (M + 1) K hbc)
      ⟨toLinEquiv (Idx M) K z, by rw [iso_eq_comap] at hz; exact hz⟩ = 1) :
    z ∈ OmegaM M K b c := by
  have hz' : toLinEquiv (Idx M) K z ∈ orthogonalGroup (qs M K b c) := by
    rw [iso_eq_comap] at hz; exact hz
  have hP : (minusPair (n := M + 1) K b c ⟨0, by omega⟩).Orth
      (minusPair (n := M + 1) K b c ⟨1, by omega⟩) :=
    minusPair_orth (n := M + 1) (fun h => by simpa using congrArg Fin.val h)
  have hEc := elementaryGroup_quadMinus_le_commutator (m := M + 1) (by omega) hbc
  have h3 := ker_detSpinorNorm_le_elementary (Q := qs M K b c)
    (nondegenerate_polarBilin_quadMinus_of_finite (M + 1) K hbc) hP hEc ⟨_, hz'⟩ hΦ
  rw [omega_eq_comap]
  exact hEc h3

/-- The determinant of an isometry, read off its matrix. -/
theorem orthogonalDet_toLin {ι : Type} [Fintype ι] [DecidableEq ι] {Q : QuadraticForm K (ι → K)}
    (z : GL ι K) (hz : toLinEquiv ι K z ∈ orthogonalGroup Q) :
    ((orthogonalDet Q ⟨toLinEquiv ι K z, hz⟩ : Kˣ) : K) = (z : Matrix ι ι K).det := by
  rw [orthogonalDet_apply, LinearEquiv.coe_det]
  have : (((toLinEquiv ι K z : (ι → K) ≃ₗ[K] (ι → K)) : (ι → K) →ₗ[K] (ι → K))) =
      Matrix.toLin' (z : Matrix ι ι K) := by
    apply LinearMap.ext; intro v; simp [toLinEquiv_apply]
  rw [this, LinearMap.det_toLin']

theorem squareClassHom_sq (s : Kˣ) : squareClassHom (K := K) (s * s) = 1 := by
  have : s * s ∈ (squareClassHom (K := K)).ker := by
    rw [ker_squareClassHom, Subgroup.mem_square]; exact ⟨s, rfl⟩
  exact MonoidHom.mem_ker.1 this

theorem squareClassHom_surj : Function.Surjective (squareClassHom (K := K)) := fun ξ =>
  ⟨Additive.toMul (Quotient.out (Multiplicative.toAdd ξ)), by
    rw [squareClassHom_apply, squareClass_toMul_out]; rfl⟩

/-- Units of a prescribed square class avoiding a small finite set. -/
theorem exists_unit_class [Finite K] (ξ : Multiplicative (SquareClassGroup K)) (F : Finset Kˣ)
    (hF : 2 * F.card < Nat.card K - 1) :
    ∃ α : Kˣ, α ∉ F ∧ squareClassHom α = ξ := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨u₀, hu₀⟩ := squareClassHom_surj ξ
  set F' : Finset Kˣ := F.image (fun x => u₀⁻¹ * x) with hF'
  have hcard : F'.card ≤ F.card := Finset.card_image_le
  have hK : Fintype.card Kˣ = Nat.card K - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
  obtain ⟨s, hs⟩ := exists_sq_not_mem F' (by rw [hK]; omega)
  refine ⟨u₀ * s ^ 2, ?_, ?_⟩
  · intro hmem
    apply hs
    rw [hF', Finset.mem_image]
    exact ⟨u₀ * s ^ 2, hmem, by group⟩
  · rw [map_mul, hu₀, pow_two, squareClassHom_sq, mul_one]

end CFSG.LeanEval.Ore.OmegaMinus
