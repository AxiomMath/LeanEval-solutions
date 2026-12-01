module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleCoverEmbedding

@[expose] public section

/-!
# Fibre-containing subgroups of the sister bundle

A subgroup of the mapping torus which contains the full free fibre is the
inverse image of a subgroup of the integral base.  Since every subgroup of
`ℤ` consists of the multiples of one nonnegative integer, such a subgroup is
exactly one of the cyclic-cover subgroups constructed by
`cyclicCoverScaleHom`.
-/

open Group

namespace Submission.SisterBundleFibreContainingSubgroup

open Submission.SisterBundleCoverEmbedding
open Submission.SisterBundleMappingTorus

noncomputable section

/-- The image on the integral base of any subgroup is the subgroup of
multiples of a nonnegative integer. -/
theorem exists_rightImage_eq_baseScaleHom_range
    (K : Subgroup (CyclicCoverGroup 1)) :
    ∃ d : ℕ,
      Subgroup.map SemidirectProduct.rightHom K =
        (baseScaleHom d).range := by
  let A : AddSubgroup ℤ :=
    Subgroup.toAddSubgroup'
      (Subgroup.map SemidirectProduct.rightHom K)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, A = AddSubgroup.closure {a} := by
    obtain ⟨g, hg⟩ := A.isAddCyclic
    refine ⟨g, ?_⟩
    rw [← AddSubgroup.zmultiples_eq_closure]
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    · rintro ⟨k, rfl⟩
      exact A.zsmul_mem g.2 k
  refine ⟨a.natAbs, ?_⟩
  ext z
  change z.toAdd ∈ A ↔ z ∈ (baseScaleHom a.natAbs).range
  rw [ha, ← AddSubgroup.zmultiples_eq_closure,
    ← Int.zmultiples_natAbs, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Multiplicative.ofAdd w, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [baseScaleHom_toAdd]
    change (a.natAbs : ℤ) * w = z.toAdd
    exact hw.symm
  · rintro ⟨w, hw⟩
    refine ⟨w.toAdd, ?_⟩
    have hw' := congrArg Multiplicative.toAdd hw
    simpa only [baseScaleHom_toAdd] using hw'.symm

/-- Projection to the base after the cyclic-cover embedding is multiplication
by the cover degree. -/
theorem rightHom_comp_cyclicCoverScaleHom (d : ℕ) :
    SemidirectProduct.rightHom.comp (cyclicCoverScaleHom 1 d) =
      (baseScaleHom d).comp SemidirectProduct.rightHom := by
  ext g
  change ((cyclicCoverScaleHom 1 d g).right).toAdd =
    (d : ℤ) * g.right.toAdd
  exact cyclicCoverScaleHom_right 1 d g

/-- The full fibre is the kernel of the right projection, in the only form
needed for subgroup correspondence. -/
theorem rightHom_ker_le_of_fibre_range_le
    (K : Subgroup (CyclicCoverGroup 1))
    (hfibre : SemidirectProduct.inl.range ≤ K) :
    SemidirectProduct.rightHom.ker ≤ K := by
  intro g hg
  change g.right = 1 at hg
  have heq : SemidirectProduct.inl g.left = g := by
    apply SemidirectProduct.ext
    · simp
    · simp [hg]
  rw [← heq]
  exact hfibre ⟨g.left, rfl⟩

/-- Every cyclic-cover range contains the full fibre. -/
theorem rightHom_ker_le_cyclicCoverScaleHom_range (d : ℕ) :
    SemidirectProduct.rightHom.ker ≤
      (cyclicCoverScaleHom 1 d).range := by
  intro g hg
  change g.right = 1 at hg
  refine ⟨⟨g.left, 1⟩, ?_⟩
  apply SemidirectProduct.ext
  · simp
  · apply Multiplicative.toAdd.injective
    simp [hg]

/-- A subgroup of the sister mapping torus containing its full free fibre is
exactly the range of one cyclic-cover embedding.  The cover degree is also
its subgroup index. -/
theorem exists_eq_cyclicCoverScaleHom_range_of_fibre_range_le
    (K : Subgroup (CyclicCoverGroup 1))
    (hfibre : SemidirectProduct.inl.range ≤ K) :
    ∃ d : ℕ,
      K = (cyclicCoverScaleHom 1 d).range ∧ K.index = d := by
  obtain ⟨d, hbase⟩ := exists_rightImage_eq_baseScaleHom_range K
  have hmap :
      Subgroup.map SemidirectProduct.rightHom
          (cyclicCoverScaleHom 1 d).range =
        (baseScaleHom d).range := by
    rw [MonoidHom.map_range, rightHom_comp_cyclicCoverScaleHom]
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.right, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨SemidirectProduct.inr w, ?_⟩
      simp
  have hKker : SemidirectProduct.rightHom.ker ≤ K :=
    rightHom_ker_le_of_fibre_range_le K hfibre
  have hScaleker : SemidirectProduct.rightHom.ker ≤
      (cyclicCoverScaleHom 1 d).range :=
    rightHom_ker_le_cyclicCoverScaleHom_range d
  have hK : K = (cyclicCoverScaleHom 1 d).range := by
    apply Subgroup.map_injective_of_ker_le SemidirectProduct.rightHom
      hKker hScaleker
    exact hbase.trans hmap.symm
  exact ⟨d, hK, by rw [hK, cyclicCoverScaleHom_range_index]⟩

/-- A finite-index fibre-containing subgroup has positive cyclic-cover
degree, and is therefore abstractly the corresponding cyclic-cover group. -/
theorem exists_cyclicCover_mulEquiv_of_fibre_range_le_of_finiteIndex
    (K : Subgroup (CyclicCoverGroup 1))
    (hfibre : SemidirectProduct.inl.range ≤ K)
    (hfinite : K.FiniteIndex) :
    ∃ d : ℕ, d ≠ 0 ∧ K.index = d ∧
      Nonempty (K ≃* CyclicCoverGroup d) := by
  obtain ⟨d, hK, hindex⟩ :=
    exists_eq_cyclicCoverScaleHom_range_of_fibre_range_le K hfibre
  have hd : d ≠ 0 := by
    rw [← hindex]
    exact Subgroup.finiteIndex_iff.mp hfinite
  let eRange : K ≃* (cyclicCoverScaleHom 1 d).range :=
    MulEquiv.subgroupCongr hK
  let eScale : CyclicCoverGroup (1 * d) ≃*
      (cyclicCoverScaleHom 1 d).range := by
    exact MonoidHom.ofInjective (cyclicCoverScaleHom_injective 1 d hd)
  let eOneMul : CyclicCoverGroup (1 * d) ≃* CyclicCoverGroup d := by
    rw [one_mul]
  exact ⟨d, hd, hindex,
    ⟨(eRange.trans eScale.symm).trans eOneMul⟩⟩

/-- If the fibre-containing finite-index subgroup is proper, its cyclic-cover
degree is at least two. -/
theorem exists_cyclicCover_mulEquiv_of_fibre_range_le_of_finiteIndex_of_ne_top
    (K : Subgroup (CyclicCoverGroup 1))
    (hfibre : SemidirectProduct.inl.range ≤ K)
    (hfinite : K.FiniteIndex) (hproper : K ≠ ⊤) :
    ∃ d : ℕ, 2 ≤ d ∧ K.index = d ∧
      Nonempty (K ≃* CyclicCoverGroup d) := by
  obtain ⟨d, hd, hindex, he⟩ :=
    exists_cyclicCover_mulEquiv_of_fibre_range_le_of_finiteIndex
      K hfibre hfinite
  have hd2 : 2 ≤ d := by
    have hd1 : d ≠ 1 := by
      intro hd1
      apply hproper
      apply Subgroup.index_eq_one.mp
      rw [hindex, hd1]
    omega
  exact ⟨d, hd2, hindex, he⟩

end

end Submission.SisterBundleFibreContainingSubgroup
