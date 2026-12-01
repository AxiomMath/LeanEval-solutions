module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SubgroupExtensionIndex
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleProfiniteBase

@[expose] public section

/-! The sister-subgroup index follows from its fibre index and nonzero degree. -/

namespace Submission.Section7SisterSubgroupFiniteIndex

open Submission.SisterBundleMappingTorus
open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleFibreContainingSubgroup
open Submission.SisterBundleProfiniteBase

/-- Nonzero degree means the image in the integral base has positive index. -/
theorem rightImage_finiteIndex_of_nonzeroDegree
    (K : Subgroup (CyclicCoverGroup 1))
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) :
    (K.map SemidirectProduct.rightHom).FiniteIndex := by
  obtain ⟨d, hd⟩ := exists_rightImage_eq_baseScaleHom_range K
  have hd0 : d ≠ 0 := by
    intro hz
    apply hdegree
    intro k hk
    have hm : k.right ∈ (baseScaleHom d).range := hd ▸ ⟨k, hk, rfl⟩
    obtain ⟨z, hz'⟩ := hm
    change k.right = 1
    apply Multiplicative.toAdd.injective
    change k.right.toAdd = 0
    have he := congrArg Multiplicative.toAdd hz'
    simpa only [baseScaleHom_toAdd, hz, Nat.cast_zero, zero_mul] using he.symm
  exact ⟨by rw [hd, baseScaleHom_range_index]; exact hd0⟩

/-- This is purely subgroup index bookkeeping. Finite generation and
monodromy dynamics are used upstream to establish the fibre's finite index. -/
theorem finiteIndex_of_fibre_finiteIndex
    (K : Subgroup (CyclicCoverGroup 1))
    [(fibreIntersection K).FiniteIndex]
    (hdegree : ¬ K ≤ (SemidirectProduct.rightHom :
      CyclicCoverGroup 1 →* Multiplicative ℤ).ker) : K.FiniteIndex := by
  let : (K.map SemidirectProduct.rightHom).FiniteIndex :=
    rightImage_finiteIndex_of_nonzeroDegree K hdegree
  let : (K.comap (SemidirectProduct.inl : FibreGroup →* CyclicCoverGroup 1)).FiniteIndex :=
    (inferInstance : (fibreIntersection K).FiniteIndex)
  exact Submission.SubgroupExtensionIndex.finiteIndex_of_image_and_exact_kernel
    SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom K

end Submission.Section7SisterSubgroupFiniteIndex
