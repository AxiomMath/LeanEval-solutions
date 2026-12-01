module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.RankCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ClosedPtsVanish
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeTopRatio
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# `RatioTrdeg` for the complete system of a very ample divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.LeanEvalDefs

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- The ratios of the complete system have transcendence degree `≥ 2` (the coordinate functions of
the immersion `X ⊂ ℙᴺ` generate `K(X)`, of transcendence degree `dim X`). -/
theorem trdeg_ratioField_top (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E), 2 ≤ Algebra.trdeg k (ratioField (⊤ : Submodule k (L k E))) := by
  intro S Mo
  letI := functionFieldAlgebra f
  haveI := hX.irreducible
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := by
    haveI := hX.isProper
    infer_instance
  have hc : IsConstantField X k := KLOS.Pdeg.isConstantField_of_npVar' hX
  have hg := KStr_g_eq (f := f) S
  have himm : IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver
      (fun i => Mo.e (Mo.b i)) Mo.generates f) := by
    have h := Mo.immersion
    rw [hg] at h
    exact h
  have himm' : IsImmersion (toProjectiveSpaceOfModule Mo.b (fun i => Mo.e (Mo.b i)) Mo.generates f) := by
    rw [AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff]; exact himm
  have hφ := Stacks.ImmersionEvaluationSurjective.surjectiveOnStalks_toPolynomialModel
    (fun i => Mo.e (Mo.b i)) Mo.generates f Mo.b
  obtain ⟨i, hi, j, ind⟩ := imageDim_core_top f (M := Mo.M) (fun i => Mo.e (Mo.b i)) Mo.generates
    hφ 2 (by exact_mod_cast hdim)
  have hmem : ∀ a, X.presheaf.germ (Stacks.ProjectiveFromSections.nvOpen Mo.M (Mo.e (Mo.b i)))
      (genericPoint X) hi (Stacks.ProjectiveFromSections.ratio (fun i => Mo.e (Mo.b i)) i (j a)) ∈
        ratioField (⊤ : Submodule k (L k E)) := by
    intro a
    have hne : ((Mo.b i : L k E) : X.functionField) ≠ 0 := fun h => Mo.b.ne_zero i (Subtype.ext h)
    have := germ_mul_eq hc Mo.toSheafModel _ hi (Mo.b i) (Mo.b (j a)) _
      (Stacks.ProjectiveFromSections.ratio_smul (fun i => Mo.e (Mo.b i)) i (j a))
    exact IntermediateField.subset_adjoin k _ ⟨Mo.b (j a), Submodule.mem_top, Mo.b i,
      Submodule.mem_top, hne, (eq_div_of_mul_eq hne this)⟩
  let F := ratioField (⊤ : Submodule k (L k E))
  let y : Fin 2 → F := fun a => ⟨_, hmem a⟩
  have hy : AlgebraicIndependent k y := by
    apply AlgebraicIndependent.of_comp F.val
    exact ind
  have := hy.lift_cardinalMk_le_trdeg
  simpa using this

/-- The complete system of a very ample divisor is mobile (`Mo.generates`). -/
theorem isMobileSub_top (hX : NPVar X k f) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E), IsMobileSub (⊤ : Submodule k (L k E)) := by
  intro S Mo y
  letI := functionFieldAlgebra f
  obtain ⟨i, hi⟩ := Stacks.ProjectiveFromSections.exists_mem_nvCover_of_generatesStalks _
    Mo.generates y.1
  have hne : Mo.b i ≠ 0 := Mo.b.ne_zero i
  refine ⟨(Mo.b i : L k E), Submodule.mem_top, fun h => hne (Subtype.ext h), ?_⟩
  rw [← Mo.support_eq _ hne]
  have h2 : y.1 ∈ Stacks.Ample.nonvanishingLocus Mo.M (Mo.e (Mo.b i)) := hi
  rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme] at h2
  simpa using h2

theorem ratioTrdeg_top' (hX : NPVar X k f) (hdim : 2 ≤ topologicalKrullDim X) (E : Div X) :
    letI := functionFieldAlgebra f
    ∀ (S : KStr X k) (Mo : VeryAmpleModel S E), RatioTrdeg (⊤ : Submodule k (L k E)) :=
  fun S Mo => ⟨trdeg_ratioField_top hX hdim E S Mo, isMobileSub_top hX E S Mo⟩

end KLOS.HP647.Leaf

end
