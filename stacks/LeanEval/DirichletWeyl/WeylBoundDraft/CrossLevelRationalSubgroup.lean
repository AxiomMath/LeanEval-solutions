module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCommensuratorSubgroup

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CrossLevelRationalSubgroup
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HyperbolicQuotient
open scoped MatrixGroups Pointwise

/-- The literal real matrix associated to a rational commensurator. -/
def real (g : GL (Fin 2) ℚ) : GL (Fin 2) ℝ := g.map (Rat.castHom ℝ)

/-- Integral matrices in Gamma0 whose conjugate by g inverse is again in Gamma0. -/
def integral (q N : ℕ) (g : GL (Fin 2) ℚ) : Subgroup SL(2,ℤ) :=
  Gamma0 q ⊓ conjGL (Gamma0 N) (real g⁻¹)

/-- The actual effective intersection subgroup acting on the original quotient domain. -/
def subgroup (q N : ℕ) (g : GL (Fin 2) ℚ) : Subgroup (effectiveGamma0 q) :=
  ((integral q N g).map effectiveProjection).comap (effectiveGamma0 q).subtype

instance integral_finiteIndex (q N : ℕ) [NeZero q] [NeZero N] (g : GL (Fin 2) ℚ) :
    (integral q N g).FiniteIndex := by
  have : (conjGL (Gamma0 N) (real g⁻¹)).FiniteIndex :=
    ((Gamma0_is_congruence N).conjGL g⁻¹).finiteIndex
  exact inferInstanceAs ((Gamma0 q ⊓ conjGL (Gamma0 N) (real g⁻¹)).FiniteIndex)

instance subgroup_finiteIndex (q N : ℕ) [NeZero q] [NeZero N] (g : GL (Fin 2) ℚ) :
    (subgroup q N g).FiniteIndex := by
  have : ((integral q N g).map effectiveProjection).FiniteIndex :=
    ⟨fun h => (integral_finiteIndex q N g).index_ne_zero
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ effectiveProjection_surjective))⟩
  exact Subgroup.instFiniteIndex_subgroupOf _ _

/-- Each actual effective intersection element has an integral Gamma0 conjugate. -/
theorem conjugate_lift (q N : ℕ) (g : GL (Fin 2) ℚ) (k : subgroup q N g) :
    ∃ b : Gamma0 N, ∀ z : UpperHalfPlane,
      k • (real g • z) = real g • (gamma0Projection N b • z) := by
  have hk := k.property
  change k.val.val ∈ (integral q N g).map effectiveProjection at hk
  obtain ⟨a,ha,he⟩ := hk
  obtain ⟨b,hb,hbe⟩ := mem_conjGL.mp ha.2
  have hbR : mapGL ℝ b = (real g)⁻¹ * mapGL ℝ a * real g := by
    simpa only [real,map_inv,inv_inv,mapGL,MonoidHom.comp_apply,algebraMap_int_eq] using hbe
  have hm : mapGL ℝ a * real g = real g * mapGL ℝ b := by
    rw [hbR]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  refine ⟨⟨b,hb⟩,fun z => ?_⟩
  change k.val.val • (real g • z) = real g • (gamma0Projection N ⟨b,hb⟩ • z)
  rw [← he,effectiveProjection_smul,gamma0Projection_smul]
  change mapGL ℝ a • (real g • z) = real g • (mapGL ℝ b • z)
  rw [← mul_smul,← mul_smul,hm]

/-- Actual action faithfulness in the nested effective subgroup. -/
theorem eq_one_of_smul (q N : ℕ) (g : GL (Fin 2) ℚ) (k : subgroup q N g)
    (hk : ∀ z : UpperHalfPlane, k • z = z) : k = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  exact hk

/-- The image of the ORIGINAL noncompact domain has disjoint translates under the finite-index
intersection subgroup. No compact truncation or domain-covering assumption is used. -/
theorem disjoint_image (q N : ℕ) (g : GL (Fin 2) ℚ) (k : subgroup q N g) (hk : k ≠ 1) :
    Disjoint (k • (real g • gamma0Domain N)) (real g • gamma0Domain N) := by
  obtain ⟨b,hb⟩ := conjugate_lift q N g k
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨y,hy,he⟩
  have hbx : gamma0Projection N b • x ∈ gamma0Domain N := by
    change real g • y = k • (real g • x) at he
    rw [hb x] at he
    have hxy := (MulAction.injective (real g)) he
    rwa [← hxy]
  have hbone := eq_one_of_subgroupDomain (effectiveGamma0 N) (gamma0Projection N b) hx hbx
  apply hk
  apply eq_one_of_smul
  intro z
  have h := hb ((real g)⁻¹ • z)
  simpa only [hbone,one_smul,smul_inv_smul] using h

end DirichletWeylBound.CrossLevelRationalSubgroup
