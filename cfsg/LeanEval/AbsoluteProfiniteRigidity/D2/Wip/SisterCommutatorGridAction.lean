module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterCommutatorGridBasis

@[expose] public section

/-! The action on the peripheral basis is determined by its abelianized conjugators. -/

namespace Submission.SisterCommutatorGridAction

open Submission.SisterBundleMappingTorus
open Submission.SisterBundleCyclicCovers
open Submission.SisterPeripheralConjugacy
open Submission.SisterCommutatorGridBasis

/-- Match the two-coordinate lattice with the pair-indexed Schreier construction. -/
def latticeLabels : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- The concrete peripheral basis with the same coordinates as `fibreExponent`. -/
def latticeBasisEquiv : FreeGroup (Fin 2 → ℤ) ≃* fibreExponent.ker :=
  (FreeGroup.freeGroupCongr latticeLabels).trans gridBasisEquiv

@[simp] theorem latticeBasisEquiv_of (v : Fin 2 → ℤ) :
    (↑(latticeBasisEquiv (FreeGroup.of v)) : FibreGroup) =
      fibreWord v * peripheral * (fibreWord v)⁻¹ := by
  change (↑(gridBasisEquiv (FreeGroup.of (v 0, v 1))) : FibreGroup) = _
  exact gridBasisEquiv_of _ _

/-- Every automorphism preserves the exact exponent kernel. -/
theorem aut_preserves_kernel (φ : MulAut FibreGroup) (x : fibreExponent.ker) :
    φ x.1 ∈ fibreExponent.ker := by
  let f : FreeGroup (Fin 2 → ℤ) →* Multiplicative (Fin 2 → ℤ) :=
    ((fibreExponent.comp φ.toMonoidHom).comp fibreExponent.ker.subtype).comp
      latticeBasisEquiv.toMonoidHom
  have hf : f = 1 := by
    apply FreeGroup.ext_hom
    intro v
    change fibreExponent (φ (↑(latticeBasisEquiv (FreeGroup.of v)))) = 1
    rw [latticeBasisEquiv_of]
    simp only [peripheral, map_mul, map_inv]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_one]
    abel
  have h := DFunLike.congr_fun hf (latticeBasisEquiv.symm x)
  simpa only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    latticeBasisEquiv.apply_symm_apply, Subgroup.subtype_apply, MonoidHom.one_apply] using h

/-- Restriction of an arbitrary fibre automorphism to the characteristic exponent kernel. -/
def kernelAut (φ : MulAut FibreGroup) : MulAut fibreExponent.ker where
  toFun x := ⟨φ x.1, aut_preserves_kernel φ x⟩
  invFun x := ⟨φ.symm x.1, aut_preserves_kernel φ.symm x⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (φ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (φ.map_mul x.1 y.1)

@[simp] theorem kernelAut_coe (φ : MulAut FibreGroup) (x : fibreExponent.ker) :
    (↑(kernelAut φ x) : FibreGroup) = φ x.1 := rfl

/-- The abelianized peripheral conjugator locates the image basis conjugacy class.
The conjugacy asserted here occurs inside the exponent kernel itself. -/
theorem basis_conjugacy (φ : MulAut FibreGroup) (t : FibreGroup)
    (ht : φ peripheral = t * peripheral * t⁻¹) (v w : Fin 2 → ℤ)
    (hw : (fibreExponent (φ (fibreWord v) * t)).toAdd = w) :
    IsConj (kernelAut φ (latticeBasisEquiv (FreeGroup.of v)))
      (latticeBasisEquiv (FreeGroup.of w)) := by
  let u : fibreExponent.ker := ⟨φ (fibreWord v) * t * (fibreWord w)⁻¹, by
    apply Multiplicative.toAdd.injective
    change (fibreExponent (φ (fibreWord v) * t * (fibreWord w)⁻¹)).toAdd = 0
    rw [map_mul, toAdd_mul, map_inv, toAdd_inv, hw, fibreExponent_fibreWord]
    exact add_neg_cancel w⟩
  apply IsConj.symm
  apply isConj_iff.mpr
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change (↑u : FibreGroup) * ↑(latticeBasisEquiv (FreeGroup.of w)) * (↑u : FibreGroup)⁻¹ =
    φ (↑(latticeBasisEquiv (FreeGroup.of v)))
  rw [latticeBasisEquiv_of, latticeBasisEquiv_of]
  change (φ (fibreWord v) * t * (fibreWord w)⁻¹) *
      (fibreWord w * peripheral * (fibreWord w)⁻¹) *
      (φ (fibreWord v) * t * (fibreWord w)⁻¹)⁻¹ =
    φ (fibreWord v * peripheral * (fibreWord v)⁻¹)
  rw [φ.map_mul, φ.map_mul, φ.map_inv, ht]
  group

/-- The actual twisted monodromy acts by an affine map on basis conjugacy classes. -/
theorem twisted_basis_conjugacy (d : ℕ) (g t : FibreGroup)
    (ht : (sisterMonodromyAut ^ d) peripheral = t * peripheral * t⁻¹)
    (v : Fin 2 → ℤ) :
    IsConj (kernelAut (MulAut.conj g * sisterMonodromyAut ^ d)
      (latticeBasisEquiv (FreeGroup.of v)))
      (latticeBasisEquiv (FreeGroup.of
        (Matrix.toLin' (sisterMonodromy ^ d) v + (fibreExponent (g*t)).toAdd))) := by
  apply basis_conjugacy _ (g*t)
  · change g * ((sisterMonodromyAut ^ d) peripheral) * g⁻¹ = _
    rw [ht]
    group
  · change (fibreExponent ((g * ((sisterMonodromyAut ^ d) (fibreWord v)) * g⁻¹) *
      (g*t))).toAdd = _
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv,
      fibreExponent_sisterMonodromyAut_pow_apply, fibreExponent_fibreWord]
    abel

/-- Powers of the lattice generators are peripheral in the ambient free group. -/
theorem basis_zpow_peripheral (v : Fin 2 → ℤ) (n : ℤ) :
    IsConj ((↑(latticeBasisEquiv (FreeGroup.of v)) : FibreGroup) ^ n) (peripheral ^ n) := by
  rw [latticeBasisEquiv_of]
  apply IsConj.symm
  apply isConj_iff.mpr
  exact ⟨fibreWord v, map_zpow (MulAut.conj (fibreWord v)) peripheral n⟩

end Submission.SisterCommutatorGridAction
