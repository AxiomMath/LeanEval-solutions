module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldGeom

set_option maxSynthPendingDepth 3

/-!
# Projectivity over the constant field

If `X` is projective over `K` (in the LeanEval sense), it is projective over `κ_X`: the closed
immersion `X ⟶ ℙⁿ_K` and `X ⟶ Spec κ_X` give a closed immersion `X ⟶ ℙⁿ_{κ_X} = ℙⁿ_K ×_K κ_X`.
Also `κ_X` is finitely generated over `ℚ` / uncountable if `K` is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

/-- Projectivity descends along any factorization through `Spec S`: if `g ≫ Spec ψ = f` with `f`
projective over `K`, then `g` is projective over `S`. -/
theorem isProjectiveHom_of_comp {S : Type u} [CommRing S] (ψ : K →+* S) (g : X ⟶ Spec (.of S))
    (hg : g ≫ Spec.map (CommRingCat.ofHom ψ) = f) (hf : IsProjectiveHom f) :
    IsProjectiveHom g := by
  obtain ⟨n, i, hi, hfi⟩ := hf
  have : IsClosedImmersion i := hi
  let i₁ : X ⟶ AlgebraicGeometry.Proj (Stacks.ProjectiveCohomology.polyGrading K n) :=
    i ≫ dropLastProj K n
  have hi₁f : i₁ ≫ Stacks.ProjectiveCohomology.projModelToSpec K n = f := by
    rw [← Stacks.ProjectiveCohomology.toSpecZero_comp_Spec_map_ofHom_algebraMap]
    show i ≫ dropLastProj K n ≫ projToSpec _ = f
    rw [dropLastProj_comp, hfi]
  have sq := Stacks.ProjectiveCohomology.isPullback_projModelToSpec K S n ψ
  let h := sq.lift g i₁ (by rw [hg, hi₁f])
  have h1 : h ≫ Stacks.ProjectiveCohomology.projModelMap n ψ = i₁ := sq.lift_snd _ _ _
  have h2 : h ≫ Stacks.ProjectiveCohomology.projModelToSpec S n = g := sq.lift_fst _ _ _
  have : IsSeparated (Stacks.ProjectiveCohomology.projModelMap n ψ) :=
    MorphismProperty.of_isPullback sq inferInstance
  have : IsClosedImmersion (h ≫ Stacks.ProjectiveCohomology.projModelMap n ψ) := by
    rw [h1]; infer_instance
  refine ⟨n + 1, h, IsClosedImmersion.of_comp h (Stacks.ProjectiveCohomology.projModelMap n ψ), ?_⟩
  rw [← h2, ← Stacks.ProjectiveCohomology.toSpecZero_comp_Spec_map_ofHom_algebraMap]
  rfl

theorem isProjectiveHom_toSpec [IsIntegral X] [IsProper f] (hf : IsProjectiveHom f) :
    IsProjectiveHom (constantField.toSpec f) :=
  isProjectiveHom_of_comp f (algebraMap K (constantField f)) _ (constantField.toSpec_comp f) hf

theorem essFiniteType_rat_constantField [IsIntegral X] [IsProper f] [CharZero K] [Algebra.EssFiniteType ℚ K] :
    Algebra.EssFiniteType ℚ (constantField f) :=
  Algebra.EssFiniteType.comp ℚ K (constantField f)

theorem finiteType_rat_constantField [IsIntegral X] [IsProper f] [CharZero K] [Algebra.FiniteType ℚ K] :
    Algebra.FiniteType ℚ (constantField f) :=
  Algebra.FiniteType.trans (S := K) inferInstance inferInstance

theorem uncountable_constantField [IsIntegral X] [IsProper f] [Uncountable K] :
    Uncountable (constantField f) :=
  (algebraMap K (constantField f)).injective.uncountable

end KLOS

end
