module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Extending a generic point of a proper scheme over a Dedekind base (valuative criterion, globalized)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme

universe u

namespace KLOS.Neron.Spec

section Extend

/-- Valuative criterion in the form needed. -/
theorem exists_lift_valuativeSq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (R : Type u)
    [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (i₁ : Spec (CommRingCat.of K) ⟶ X) (i₂ : Spec (CommRingCat.of R) ⟶ Y)
    (h : i₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i₂) :
    ∃ l : Spec (CommRingCat.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = i₁ ∧ l ≫ f = i₂ := by
  let S : ValuativeCommSq f := { R := R, K := K, i₁ := i₁, i₂ := i₂, commSq := ⟨h⟩ }
  have hex : ValuativeCriterion.Existence f :=
    (IsProper.eq_valuativeCriterion ▸ (inferInstance : IsProper f) :
      (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) f).1.1.1.existence
  obtain ⟨⟨l, h1, h2⟩⟩ := hex S
  exact ⟨l, h1, h2⟩

variable {A : Type u} [CommRing A] [IsDomain A]

/-- The partial map at a nongeneric point `x`, from the valuative criterion at the DVR `𝒪_{X,x}`. -/
theorem exists_partialMap_at (hD : IsDedekindDomain A) (J : Over (Spec (CommRingCat.of A)))
    [IsProper J.hom]
    (f0 : Spec (Spec (CommRingCat.of A)).functionField ⟶ J.left)
    (h : f0 ≫ J.hom = (Spec (CommRingCat.of A)).fromSpecStalk (genericPoint (Spec (CommRingCat.of A))) ≫ 𝟙 _)
    (x : Spec (CommRingCat.of A)) (hx : x ≠ genericPoint (Spec (CommRingCat.of A))) :
    ∃ φ : Spec ((Spec (CommRingCat.of A)).presheaf.stalk x) ⟶ J.left,
      φ ≫ J.hom = (Spec (CommRingCat.of A)).fromSpecStalk x ≫ 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap ((Spec (CommRingCat.of A)).presheaf.stalk x)
        (Spec (CommRingCat.of A)).functionField)) ≫ φ = f0 := by
  have hP : x.asIdeal ≠ ⊥ := by
    intro hb
    apply hx
    have : x = (⊥ : PrimeSpectrum A) := PrimeSpectrum.ext hb
    rw [this]; exact (genericPoint_eq_bot_of_affine (CommRingCat.of A)).symm
  haveI : x.asIdeal.IsPrime := x.isPrime
  haveI hdom : IsDomain ((Spec (CommRingCat.of A)).presheaf.stalk x) := inferInstance
  letI : Algebra A ((Spec (CommRingCat.of A)).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra A x
  haveI : IsLocalization.AtPrime ((Spec (CommRingCat.of A)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk A x
  haveI : IsDiscreteValuationRing ((Spec (CommRingCat.of A)).presheaf.stalk x) :=
    haveI := hD
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP ((Spec (CommRingCat.of A)).presheaf.stalk x)
  haveI : ValuationRing ((Spec (CommRingCat.of A)).presheaf.stalk x) := inferInstance
  have hcomm : f0 ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap
      ((Spec (CommRingCat.of A)).presheaf.stalk x) (Spec (CommRingCat.of A)).functionField)) ≫
      (Spec (CommRingCat.of A)).fromSpecStalk x := by
    rw [h, Category.comp_id]
    exact (SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)).symm
  obtain ⟨l, h1, h2⟩ := @exists_lift_valuativeSq _ _ J.hom ‹_› ((Spec (CommRingCat.of A)).presheaf.stalk x)
    _ hdom ‹_› (Spec (CommRingCat.of A)).functionField _ _ _ f0 ((Spec (CommRingCat.of A)).fromSpecStalk x) hcomm
  exact ⟨l, by simpa using h2, h1⟩


theorem fromSpecStalkOfMem_specializes {X Y : Scheme.{u}} (g : X.PartialMap Y) {x y : X}
    (hxy : x ⤳ y) (hx : x ∈ g.domain) (hy : y ∈ g.domain) :
    g.fromSpecStalkOfMem hx = Spec.map (X.presheaf.stalkSpecializes hxy) ≫
      g.fromSpecStalkOfMem hy := by
  unfold Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono g.domain.ι, Category.assoc, Opens.fromSpecStalkOfMem_ι,
    Opens.fromSpecStalkOfMem_ι, SpecMap_stalkSpecializes_fromSpecStalk]

theorem isDominant_fromSpecStalk_generic (X : Scheme.{u}) [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq, Scheme.range_fromSpecStalk]
  have : (genericPoint X) ∈ {y : X | y ⤳ genericPoint X} := specializes_rfl
  refine Set.eq_univ_of_univ_subset ?_
  have h1 : closure {genericPoint X} = Set.univ := genericPoint_spec X
  exact h1.symm.subset.trans (closure_mono (Set.singleton_subset_iff.2 this))


/-- **Globalized valuative criterion**: over a Dedekind domain `A`, a morphism `Spec K(A) → J` over
`Spec A` into a proper `J` extends to a section `Spec A → J`. -/
theorem exists_section_of_functionField (hD : IsDedekindDomain A)
    (J : Over (Spec (CommRingCat.of A))) [IsProper J.hom] [LocallyOfFiniteType J.hom]
    (f0 : Spec (Spec (CommRingCat.of A)).functionField ⟶ J.left)
    (h : f0 ≫ J.hom = (Spec (CommRingCat.of A)).fromSpecStalk (genericPoint (Spec (CommRingCat.of A))) ≫ 𝟙 _) :
    ∃ s : Spec (CommRingCat.of A) ⟶ J.left, s ≫ J.hom = 𝟙 _ ∧
      (Spec (CommRingCat.of A)).fromSpecStalk (genericPoint (Spec (CommRingCat.of A))) ≫ s = f0 := by
  let r : (Spec (CommRingCat.of A)) ⤏ J.left :=
    RationalMap.ofFunctionField (𝟙 _) J.hom f0 h
  have hr : r.fromFunctionField = f0 := RationalMap.fromFunctionField_ofFunctionField _ _ _ h
  have hdom : ∀ x, x ∈ r.domain := by
    intro x
    rw [RationalMap.mem_domain]
    by_cases hx : x = genericPoint (Spec (CommRingCat.of A))
    · subst hx
      exact ⟨PartialMap.ofFromSpecStalk (𝟙 _) J.hom f0 h,
        PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, rfl⟩
    · obtain ⟨φ, hφ1, hφ2⟩ := exists_partialMap_at hD J f0 h x hx
      refine ⟨PartialMap.ofFromSpecStalk (𝟙 _) J.hom φ hφ1,
        PartialMap.mem_domain_ofFromSpecStalk _ _ _ _, ?_⟩
      apply RationalMap.eq_of_fromFunctionField_eq
      rw [hr, RationalMap.fromFunctionField_toRationalMap]
      change PartialMap.fromSpecStalkOfMem _ _ = _
      rw [fromSpecStalkOfMem_specializes _ (genericPoint_specializes x) _
        (PartialMap.mem_domain_ofFromSpecStalk _ _ _ _),
        PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
      exact hφ2
  haveI : IsSeparated J.hom := inferInstance
  haveI : J.left.IsSeparated := by
    have : (terminal.from J.left : J.left ⟶ _) = J.hom ≫ terminal.from _ := terminal.hom_ext _ _
    rw [Scheme.isSeparated_iff, this]
    infer_instance
  let P := r.toPartialMap
  have hP : P.domain = ⊤ := by
    refine top_le_iff.1 fun x _ => ?_
    exact hdom x
  let s : Spec (CommRingCat.of A) ⟶ J.left :=
    (Spec (CommRingCat.of A)).topIso.inv ≫ ((Spec (CommRingCat.of A)).isoOfEq hP.symm).hom ≫ P.hom
  have hPs : s.toPartialMap = P :=
    PartialMap.ext _ _ hP.symm (by simp [s, Hom.toPartialMap])
  have hrs : s.toPartialMap.toRationalMap = r := by
    rw [hPs]; exact RationalMap.toRationalMap_toPartialMap r
  have hgen : (Spec (CommRingCat.of A)).fromSpecStalk (genericPoint (Spec (CommRingCat.of A))) ≫ s = f0 := by
    have := congrArg RationalMap.fromFunctionField hrs
    rw [RationalMap.fromFunctionField_toRationalMap, hr] at this
    rw [← this]
    exact (PartialMap.fromSpecStalkOfMem_toPartialMap s _).symm
  refine ⟨s, ?_, hgen⟩
  haveI := isDominant_fromSpecStalk_generic (Spec (CommRingCat.of A))
  refine ext_of_isDominant_of_isSeparated (terminal.from (Spec (CommRingCat.of A)))
    (terminal.hom_ext _ _)
    ((Spec (CommRingCat.of A)).fromSpecStalk (genericPoint (Spec (CommRingCat.of A)))) ?_
  rw [← Category.assoc, hgen, h]

end Extend

end KLOS.Neron.Spec

end
