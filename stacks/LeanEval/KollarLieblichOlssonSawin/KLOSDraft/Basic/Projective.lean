module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceNoetherian.Basic
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import StacksFrontier.AlgebraicGeometry.RelativeProjChain.PolynomialSurjection
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0

set_option maxSynthPendingDepth 3

/-!
# `IsProjectiveHom` and the Stacks project notion of projective morphism

The LeanEval notion `IsProjectiveHom f` (factorization through a closed immersion into
`AlgebraicGeometry.Proj (homogeneousSubmodule (Fin n) K)`) implies H-projectivity
`AlgebraicGeometry.IsProjectiveMorphism` of StacksDraft.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS

attribute [local instance] MvPolynomial.gradedAlgebra

section
variable (K : Type u) [CommRing K] (n : ℕ)

/-- The variables of `K[T₀..Tₙ₋₁]` as images of `T₀..Tₙ` (the last one going to `0`). -/
def dropLastVar (i : Fin (n + 1)) : MvPolynomial (Fin n) K :=
  if h : i.1 < n then MvPolynomial.X ⟨i.1, h⟩ else 0

theorem dropLastVar_mem (i : Fin (n + 1)) :
    dropLastVar K n i ∈ MvPolynomial.homogeneousSubmodule (Fin n) K 1 := by
  unfold dropLastVar
  split_ifs
  · exact MvPolynomial.isHomogeneous_X K _
  · exact zero_mem _

/-- The surjection of graded rings `K[T₀..Tₙ] → K[T₀..Tₙ₋₁]`, sending the last variable to `0`. -/
def dropLast : MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K →+*ᵍ
    MvPolynomial.homogeneousSubmodule (Fin n) K :=
  Stacks.AlgebraicGeometry.RelativeProjChain.polyGradedHom
    (MvPolynomial.homogeneousSubmodule (Fin n) K) (R := K)
    (fun r => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin n) r))
    (dropLastVar K n) (dropLastVar_mem K n)

theorem dropLast_apply (p : MvPolynomial (Fin (n + 1)) K) :
    dropLast K n p = MvPolynomial.aeval (dropLastVar K n) p := rfl

theorem dropLast_surjective : Function.Surjective (dropLast K n) := by
  intro s
  have hmem : s ∈ (MvPolynomial.aeval (R := K) (dropLastVar K n)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have : Algebra.adjoin K (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) = ⊤ :=
      MvPolynomial.adjoin_range_X
    have hle : Algebra.adjoin K (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ≤
        Algebra.adjoin K (Set.range (dropLastVar K n)) := by
      apply Algebra.adjoin_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castSucc i, by simp [dropLastVar]⟩
    rw [this] at hle
    exact hle trivial
  exact hmem

/-- The closed immersion `ℙ^{n-1} → ℙ^n` (as `Proj`s). -/
def dropLastProj : AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin n) K) ⟶
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
  AlgebraicGeometry.Proj.map (dropLast K n) (AlgebraicGeometry.Proj.irrelevant_le_map_of_surjective _ (dropLast_surjective K n))

instance : IsClosedImmersion (dropLastProj K n) :=
  AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective' (dropLast K n) (dropLast_surjective K n)

theorem dropLastProj_comp :
    dropLastProj K n ≫ KLOS.LeanEvalDefs.projToSpec (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) =
      KLOS.LeanEvalDefs.projToSpec (MvPolynomial.homogeneousSubmodule (Fin n) K) := by
  unfold KLOS.LeanEvalDefs.projToSpec dropLastProj
  rw [AlgebraicGeometry.Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [dropLast_apply]

end

/-- A projective morphism in the sense of LeanEval is H-projective in the sense of the Stacks
project. -/
theorem isProjectiveMorphism_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : IsProjectiveMorphism f := by
  obtain ⟨n, i, hi, rfl⟩ := hf
  refine ⟨n, i ≫ dropLastProj K n ≫ (Stacks.ProjectiveCohomology.projModelIso K n).hom, ?_, ?_⟩
  · have : IsClosedImmersion i := hi
    have : IsIso (Stacks.ProjectiveCohomology.projModelIso K n).hom := inferInstance
    infer_instance
  · have h := Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism K n
    show (i ≫ dropLastProj K n ≫ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, h,
      ← Stacks.ProjectiveCohomology.toSpecZero_comp_Spec_map_ofHom_algebraMap]
    exact congrArg (i ≫ ·) (dropLastProj_comp K n)

theorem isProper_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : IsProper f :=
  isProper_of_isProjectiveMorphism f (isProjectiveMorphism_of_isProjectiveHom hf)

theorem locallyOfFiniteType_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : LocallyOfFiniteType f :=
  have := isProper_of_isProjectiveHom hf
  inferInstance

theorem isSeparated_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : IsSeparated f :=
  have := isProper_of_isProjectiveHom hf
  inferInstance

theorem quasiCompact_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : QuasiCompact f :=
  have := isProper_of_isProjectiveHom hf
  inferInstance

theorem compactSpace_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) : CompactSpace X :=
  have := quasiCompact_of_isProjectiveHom hf
  QuasiCompact.compactSpace_of_compactSpace f

theorem isLocallyNoetherian_of_isProjectiveHom' {X : Scheme.{u}} {K : Type u} [CommRing K]
    [IsNoetherianRing K] {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) :
    IsLocallyNoetherian X :=
  have := locallyOfFiniteType_of_isProjectiveHom hf
  LocallyOfFiniteType.isLocallyNoetherian f

theorem isNoetherian_of_isProjectiveHom {X : Scheme.{u}} {K : Type u} [CommRing K]
    [IsNoetherianRing K] {f : X ⟶ Spec (.of K)} (hf : IsProjectiveHom f) :
    IsNoetherian X :=
  have := isLocallyNoetherian_of_isProjectiveHom' hf
  have := compactSpace_of_isProjectiveHom hf
  {}

end KLOS

end
