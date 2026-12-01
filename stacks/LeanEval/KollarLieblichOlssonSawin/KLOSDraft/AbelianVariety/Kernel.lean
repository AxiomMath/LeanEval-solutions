module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import StacksFrontier.Topology.Dimension.OpenGeneralizingMap
public import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField

set_option maxSynthPendingDepth 3

/-!
# AV-A5: fibres of a homomorphism are translates of its kernel

For a homomorphism `φ : A ⟶ B` of group objects of `Over S`, the fibre product `A ×_B A` is
isomorphic over the first factor to `A × ker φ` via `(a, a') ↦ (a, a⁻¹ a')`.  Hence the first
projection `A ×_B A ⟶ A`, a base change of `φ`, is a base change of `ker φ ⟶ S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {S : Scheme.{u}} {A B : Over S} [GrpObj A] [GrpObj B] (φ : A ⟶ B) [IsMonHom φ]

/-- The kernel of `φ` as an object of `Over S`. -/
abbrev kerO : Over S := pullback φ η[B]

/-- The map `A ×_B A ⟶ ker φ`, `(a, a') ↦ a⁻¹ a'`. -/
def kerGraph : pullback φ φ ⟶ kerO φ :=
  pullback.lift ((pullback.fst φ φ)⁻¹ * pullback.snd φ φ) (toUnit _) (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, pullback.condition, inv_mul_cancel,
      ← CategoryTheory.Hom.one_def])

theorem kerO_fst_comp : pullback.fst φ η[B] ≫ φ = 1 := by
  rw [pullback.condition, CategoryTheory.Hom.one_def]
  congr 1
  exact toUnit_unique _ _

theorem kerGraph_fst : kerGraph φ ≫ pullback.fst φ η[B] =
    (pullback.fst φ φ)⁻¹ * pullback.snd φ φ := pullback.lift_fst _ _ _

theorem isPullback_kerGraph :
    IsPullback (kerGraph φ) (pullback.fst φ φ) (toUnit (kerO φ)) (toUnit A) := by
  have w : kerGraph φ ≫ toUnit (kerO φ) = pullback.fst φ φ ≫ toUnit A := toUnit_unique _ _
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.snd (s.snd * (s.fst ≫ pullback.fst φ η[B])) (by
      rw [MonObj.mul_comp, Category.assoc, kerO_fst_comp, MonObj.comp_one, mul_one]))
    ?_ ?_ ?_)
  · intro s
    apply pullback.hom_ext
    · rw [Category.assoc, kerGraph_fst, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst,
        pullback.lift_snd, inv_mul_cancel_left]
    · exact toUnit_unique _ _
  · intro s
    exact pullback.lift_fst _ _ _
  · intro s m h1 h2
    apply pullback.hom_ext
    · rw [h2, pullback.lift_fst]
    · rw [pullback.lift_snd]
      have := congrArg (fun x => x ≫ pullback.fst φ η[B]) h1
      simp only [Category.assoc, kerGraph_fst, MonObj.comp_mul, GrpObj.comp_inv, h2] at this
      exact (inv_mul_eq_iff_eq_mul.1 this)

theorem isFinite_kerO_hom (hk : IsFinite (KLOS.Descent.kerHom φ)) : IsFinite (kerO φ).hom := by
  have hpb : IsPullback (pullback.fst φ η[B]).left (pullback.snd φ η[B]).left φ.left η[B].left :=
    (IsPullback.of_hasPullback φ η[B]).map (Over.forget _)
  let e := hpb.isoPullback
  have he : e.hom ≫ pullback.fst φ.left η[B].left = (pullback.fst φ η[B]).left :=
    hpb.isoPullback_hom_fst
  have : (kerO φ).hom = e.hom ≫ KLOS.Descent.kerHom φ := by
    rw [KLOS.Descent.kerHom, ← Category.assoc, he]
    exact (Over.w (pullback.fst φ η[B])).symm
  rw [this]
  infer_instance

/-- If the kernel is finite, the first projection `A ×_B A ⟶ A` is finite. -/
theorem isFinite_fst_left (hk : IsFinite (KLOS.Descent.kerHom φ)) :
    IsFinite (pullback.fst φ φ).left := by
  have h := (isPullback_kerGraph φ).map (Over.forget _)
  have := isFinite_kerO_hom φ hk
  exact MorphismProperty.of_isPullback h (P := @IsFinite) this

/-- A homomorphism of group schemes over a field with finite kernel, from a proper `A` to a
separated `B`, is finite. -/
theorem isFinite_left_of_finite_ker {L : Type u} [Field L] {A B : Over (Spec (.of L))}
    [GrpObj A] [GrpObj B] [IsProper A.hom] [IsSeparated B.hom] (φ : A ⟶ B) [IsMonHom φ]
    (hk : IsFinite (KLOS.Descent.kerHom φ)) : IsFinite φ.left := by
  have hcomp : φ.left ≫ B.hom = A.hom := Over.w φ
  haveI : IsProper (φ.left ≫ B.hom) := by rw [hcomp]; infer_instance
  haveI : IsProper φ.left := IsProper.of_comp φ.left B.hom
  haveI := isFinite_fst_left φ hk
  have hP : IsPullback (pullback.fst φ φ).left (pullback.snd φ φ).left φ.left φ.left :=
    (IsPullback.of_hasPullback φ φ).map (Over.forget _)
  haveI : LocallyQuasiFinite φ.left := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun b => ?_
    by_cases hb : ∃ x, φ.left x = b
    · obtain ⟨x, rfl⟩ := hb
      refine ((pullback.fst φ φ).left.finite_preimage_singleton x).image
        (pullback.snd φ φ).left |>.subset ?_
      intro x' hx'
      obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ.left)
        (g := φ.left) x x' hx'.symm
      refine ⟨hP.isoPullback.inv p, ?_, ?_⟩
      · show (pullback.fst φ φ).left _ = x
        rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, hp1]
      · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, hp2]
    · convert Set.finite_empty
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hb ⟨y, h⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite φ.left

section IsogenyAPI

variable {L : Type u} [Field L] {A B C : Over (Spec (.of L))} [GrpObj A] [GrpObj B] [GrpObj C]

/-- A finite surjective homomorphism is an isogeny. -/
theorem IsIsogeny.of_isFinite_left (φ : A ⟶ B) [IsMonHom φ] [IsFinite φ.left]
    [Surjective φ.left] : IsIsogeny φ where
  surjective := Surjective.surj
  finite_ker := by
    rw [kerHom_eq_snd]
    infer_instance

/-- The underlying morphism of an isogeny of abelian varieties is finite. -/
theorem IsIsogeny.isFinite_left [IsProper A.hom] [IsSeparated B.hom] (φ : A ⟶ B) [IsIsogeny φ] :
    IsFinite φ.left :=
  isFinite_left_of_finite_ker φ IsIsogeny.finite_ker

/-- The underlying morphism of an isogeny is surjective. -/
theorem IsIsogeny.surjective_left (φ : A ⟶ B) [IsIsogeny φ] : Surjective φ.left :=
  ⟨IsIsogeny.surjective⟩

/-- Composition of isogenies of abelian varieties is an isogeny. -/
instance IsIsogeny.comp [IsProper A.hom] [IsProper B.hom] [IsSeparated C.hom]
    (φ : A ⟶ B) (ψ : B ⟶ C) [IsIsogeny φ] [IsIsogeny ψ] : IsIsogeny (φ ≫ ψ) := by
  haveI := IsIsogeny.isFinite_left φ
  haveI : IsSeparated B.hom := inferInstance
  haveI : IsFinite ψ.left := IsIsogeny.isFinite_left ψ
  haveI := IsIsogeny.surjective_left φ
  haveI := IsIsogeny.surjective_left ψ
  haveI : IsMonHom (φ ≫ ψ) := inferInstance
  haveI : IsFinite (φ ≫ ψ).left := by rw [Over.comp_left]; infer_instance
  haveI : Surjective (φ ≫ ψ).left := by rw [Over.comp_left]; infer_instance
  exact IsIsogeny.of_isFinite_left (φ ≫ ψ)

/-- A finite morphism of abelian varieties does not lower the dimension of the target. -/
theorem dim_le_of_isFinite [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B)
    [IsFinite φ.left] :
    Stacks.Groupoids.abelianVarietyDimension A ≤ Stacks.Groupoids.abelianVarietyDimension B := by
  have h2 : topologicalKrullDim A.left ≤ topologicalKrullDim B.left :=
    Topology.topologicalKrullDim_le_of_injOn_specializes φ.left φ.left.continuous
      fun a b hab he => (φ.left.isDiscrete_preimage_singleton (φ.left b)).eq_of_specializes hab
        (by simpa using he) (by simp)
  rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension,
    Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension] at h2
  exact_mod_cast h2

/-- **An isogeny preserves the dimension.** -/
theorem IsIsogeny.dim_eq [IsAbelianVariety L A] [IsAbelianVariety L B] (φ : A ⟶ B)
    [IsIsogeny φ] :
    Stacks.Groupoids.abelianVarietyDimension A = Stacks.Groupoids.abelianVarietyDimension B := by
  haveI : IsFinite φ.left := IsIsogeny.isFinite_left φ
  have h1 : topologicalKrullDim B.left ≤ topologicalKrullDim A.left :=
    topologicalKrullDim_le_of_surjective_of_isClosedMap φ.left IsIsogeny.surjective
      φ.left.isClosedMap
  have h2 : topologicalKrullDim A.left ≤ topologicalKrullDim B.left :=
    Topology.topologicalKrullDim_le_of_injOn_specializes φ.left φ.left.continuous
      fun a b hab he => (φ.left.isDiscrete_preimage_singleton (φ.left b)).eq_of_specializes hab
        (by simpa using he) (by simp)
  have := le_antisymm h2 h1
  rw [Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension,
    Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension] at this
  exact_mod_cast this

end IsogenyAPI

end KLOS.AV

end
