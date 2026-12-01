module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale
public import StacksFrontier.AlgebraicGeometry.Etale.Descent
public import StacksFrontier.AlgebraicGeometry.Curves.NodeQuadraticAlgebra.SeparableTower
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.AtPointCriteria
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.OverField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension

set_option maxSynthPendingDepth 3

/-!
# The base change `X_K = X ×_k Spec κ(p)` (leaf A of `exists_curve_over_residue`)

`resPr : X_K → X` is finite étale and surjective (base change of `Spec κ(p) → Spec k`, finite
separable in characteristic `0`).  From this: `X_K` is normal (Stacks 0C3M), geometrically
irreducible (Stacks 054Q, both directions), projective, of the same dimension (Stacks 02FY),
the points `range resSec`, `range resPt` are closed and `range resSec` consists of
nonsingular points when `p` is (étale ascent of regularity, Stacks 031E + 02GU).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits KLOS.LeanEvalDefs KLOS
namespace KLOS.Link.Res
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

theorem resHom_eq (p : X) : resHom f p = CommRingCat.ofHom (@algebraMap k (X.residueField p) _ _ (residueAlg f p)) := rfl

section
variable [LocallyOfFiniteType f] [CharZero k] (p : X) (hp : IsClosed {p})
include hp

theorem finite_resField : letI := residueAlg f p; Module.Finite k (X.residueField p) := finite_residueField_of_closed (f := f) p hp

theorem sep_resField : letI := residueAlg f p; Algebra.IsSeparable k (X.residueField p) := by
  letI := residueAlg f p
  haveI := finite_resField f p hp
  infer_instance

theorem etale_resField : letI := residueAlg f p; Algebra.Etale k (X.residueField p) := by
  letI := residueAlg f p
  haveI := finite_resField f p hp
  haveI := sep_resField f p hp
  haveI : Algebra.FormallyEtale k (X.residueField p) := Algebra.FormallyEtale.of_isSeparable k _
  haveI : Algebra.FinitePresentation k (X.residueField p) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

theorem etale_resPr : Etale (resPr f p) := by
  letI := residueAlg f p
  haveI := etale_resField f p hp
  have : Etale (Spec.map (resHom f p)) := by
    rw [resHom_eq]
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr ‹_›
  exact inferInstanceAs (Etale (pullback.fst f (Spec.map (resHom f p))))

theorem finite_resPr : IsFinite (resPr f p) := by
  letI := residueAlg f p
  haveI := finite_resField f p hp
  have : IsFinite (Spec.map (resHom f p)) := by
    rw [resHom_eq]
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr ‹_›
  exact inferInstanceAs (IsFinite (pullback.fst f (Spec.map (resHom f p))))

end

theorem regular_stalk_of_etale {U V : Scheme.{u}} (π : U ⟶ V) [Etale π] [IsLocallyNoetherian U]
    [IsLocallyNoetherian V] (z : U) (h : IsRegularLocalRing (V.presheaf.stalk (π z))) :
    IsRegularLocalRing (U.presheaf.stalk z) := by
  algebraize [(π.stalkMap z).hom]
  have hloc : IsLocalHom (algebraMap (V.presheaf.stalk (π z)) (U.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (π.stalkMap z).hom)
  have hflat : Module.Flat (V.presheaf.stalk (π z)) (U.presheaf.stalk z) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap π z)
  have hcrit := ((etaleAt_tfae π z).out 1 7).mp ((etale_iff_forall_etaleAt π).mp ‹Etale π› z)
  have hmax : (IsLocalRing.maximalIdeal (V.presheaf.stalk (π z))).map
      (algebraMap (V.presheaf.stalk (π z)) (U.presheaf.stalk z)) =
      IsLocalRing.maximalIdeal (U.presheaf.stalk z) := hcrit.2.1
  refine isRegularLocalRing_of_flat_of_closedFibre _ _ h ?_ hflat
  have : IsField (ClosedFibre (V.presheaf.stalk (π z)) (U.presheaf.stalk z)) := by
    unfold ClosedFibre
    rw [hmax]
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (IsLocalRing.maximalIdeal.isMaximal _)
  letI := this.toField
  infer_instance


/-- In characteristic zero, a geometrically irreducible integral scheme over `k` has `k`
algebraically closed in its function field (converse of
`Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar`; Stacks 054Q). -/
theorem algClosed_of_geometricallyIrreducible {Y : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
    (g : Y ⟶ Spec (.of K)) [IrreducibleSpace Y] [IsIntegral Y] [GeometricallyIrreducible g] :
    letI := functionFieldAlgebra g
    ∀ a : Y.functionField, IsAlgebraic K a → a ∈ Set.range (algebraMap K Y.functionField) := by
  letI := functionFieldAlgebra g
  intro a ha
  have hξ : IsGenericPoint (genericPoint Y) Set.univ := genericPoint_spec Y
  have tfae := geometricallyIrreducible_tfae_functionField K Y g (genericPoint Y) hξ
  letI : Algebra K (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have hbot := (tfae.out 1 3).1 ‹_›
  let φ : Y.functionField →ₐ[K] Y.residueField (genericPoint Y) :=
    { (Y.residue (genericPoint Y)).hom with
      commutes' := fun c => by
        show (Y.residue (genericPoint Y)).hom
            ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
              (g.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (Y.residue (genericPoint Y)).hom.injective
  have hmem : φ a ∈ separableClosure K (Y.residueField (genericPoint Y)) := by
    rw [mem_separableClosure_iff]
    exact (minpoly.irreducible ((isAlgebraic_iff_isIntegral.mp ((isAlgebraic_algHom_iff φ hinj).mpr ha)))).separable
  rw [hbot] at hmem
  obtain ⟨c, hc⟩ := (IntermediateField.mem_bot).1 hmem
  refine ⟨c, hinj ?_⟩
  rw [φ.commutes]; exact hc

section NP
variable (hX : NPVar X k f) (p : X) (hp : IsClosed {p})
include hX hp

theorem isNormalScheme_Xres : IsNormalScheme (Xres f p) := by
  haveI := hX.charZero
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := residueAlg f p
  haveI := isNormal_of_isNormalScheme hX.normal
  haveI := finite_resField f p hp
  haveI := sep_resField f p hp
  haveI : Algebra.IsSeparableExtension k (X.residueField p) :=
    Algebra.IsSeparableExtension.of_isSeparable k _
  haveI : IsNormal (Xres f p) :=
    AlgebraicGeometry.isNormal_pullback_of_isSeparableExtension k (X.residueField p) f
  exact isNormalScheme_of_isNormal (Xres f p)

theorem isProjectiveHom_Xres : IsProjectiveHom (resG' f p) :=
  isProjectiveHom_of_isProjectiveMorphism
    ((isProjectiveMorphism_of_isProjectiveHom hX.proj).baseChange (Spec.map (resHom f p)))

theorem irreducibleSpace_Xres : IrreducibleSpace (Xres f p) := by
  haveI := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : IrreducibleSpace (Spec (X.residueField p)) := inferInstance
  exact inferInstanceAs (IrreducibleSpace ((Limits.pullback f (Spec.map (resHom f p)) : Scheme.{u})))

theorem isIntegral_Xres : IsIntegral (Xres f p) := by
  haveI := irreducibleSpace_Xres f hX p hp
  have hn := isNormalScheme_Xres f hX p hp
  haveI : ∀ x : Xres f p, IsDomain ((Xres f p).presheaf.stalk x) := fun x => (hn x).1
  haveI : IsReduced (Xres f p) := isReduced_of_isReduced_stalk (Xres f p)
  exact isIntegral_of_irreducibleSpace_of_isReduced (Xres f p)

theorem npvar_Xres' : NPVar (Xres f p) (KK p) (resG' f p) := by
  haveI := hX.charZero
  letI := residueAlg f p
  haveI : CharZero (KK p) := charZero_of_injective_algebraMap (algebraMap k (KK p)).injective
  haveI := irreducibleSpace_Xres f hX p hp
  haveI := isIntegral_Xres f hX p hp
  haveI := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  haveI : GeometricallyIrreducible (resG' f p) :=
    inferInstanceAs (GeometricallyIrreducible (pullback.snd f (Spec.map (resHom f p))))
  exact ⟨inferInstance, inferInstance, isNormalScheme_Xres f hX p hp, isProjectiveHom_Xres f hX p hp,
    algClosed_of_geometricallyIrreducible (resG' f p)⟩

theorem surjective_resPr : Surjective (resPr f p) := by
  haveI := hX.charZero
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := residueAlg f p
  haveI := finite_resField f p hp
  haveI : Surjective (Spec.map (resHom f p)) := by
    rw [resHom_eq]
    infer_instance
  exact inferInstanceAs (Surjective (pullback.fst f (Spec.map (resHom f p))))

theorem resPr_genericPoint :
    haveI := irreducibleSpace_Xres f hX p hp
    haveI := hX.irreducible
    resPr f p (genericPoint (Xres f p)) = genericPoint X := by
  haveI := irreducibleSpace_Xres f hX p hp
  haveI := hX.irreducible
  haveI := surjective_resPr f hX p hp
  refine ((genericPoint_spec X).eq ?_).symm
  show closure {resPr f p (genericPoint (Xres f p))} = Set.univ
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := (surjective_resPr f hX p hp).surj y
  have hx : x ∈ closure {genericPoint (Xres f p)} := by
    rw [(genericPoint_spec (Xres f p)).def]; trivial
  have := image_closure_subset_closure_image (resPr f p).continuous ⟨x, hx, rfl⟩
  simpa using this

theorem dim_Xres' : topologicalKrullDim (Xres f p) = topologicalKrullDim X := by
  haveI := hX.charZero
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  letI := residueAlg f p
  haveI := irreducibleSpace_Xres f hX p hp
  haveI := isIntegral_Xres f hX p hp
  haveI : LocallyOfFiniteType (resG' f p) := locallyOfFiniteType_of_isProjectiveHom (isProjectiveHom_Xres f hX p hp)
  have hP : IsPullback (resPr f p) (resG' f p) f (Spec.map (CommRingCat.ofHom (algebraMap k (KK p)))) :=
    IsPullback.of_hasPullback f (Spec.map (resHom f p))
  have key := exists_add_ringKrullDim_stalk_and_trdeg_of_isPullback_over_field f hP
    (genericPoint (Xres f p))
  have hgen := resPr_genericPoint f hX p hp
  rw [topologicalKrullDim_eq_trdeg (resG' f p), topologicalKrullDim_eq_trdeg f]
  obtain ⟨n, h1, h2⟩ := key
  rw [hgen] at h1 h2
  have e1 : ringKrullDim ((Xres f p).presheaf.stalk (genericPoint (Xres f p))) = 0 :=
    ringKrullDim_eq_zero_of_field (Xres f p).functionField
  have e2 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
    ringKrullDim_eq_zero_of_field X.functionField
  rw [e1, e2, zero_add] at h1
  have hn : n = 0 := by
    have : ((n : ℕ∞) : WithBot ℕ∞) = 0 := h1.symm
    exact_mod_cast this
  subst hn
  simp only [Nat.cast_zero, add_zero] at h2
  rw [h2]

end NP


theorem isClosed_singleton_of_closedImmersion {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Spec (.of K) ⟶ Y) (hg : IsClosedImmersion g) {y : Y} (hy : y ∈ Set.range g) : IsClosed {y} := by
  have h : Set.range g = {y} := by
    obtain ⟨a, rfl⟩ := hy
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      rw [Subsingleton.elim b a]; rfl
    · rintro rfl; exact ⟨a, rfl⟩
  rw [← h]
  haveI := hg
  exact g.isClosedEmbedding.isClosed_range

section Pts
variable (hX : NPVar X k f) (p : X) (hp : IsClosed {p})
include hX hp

theorem isClosedImmersion_resSec : IsClosedImmersion (resSec f p) := by
  haveI := hX.charZero
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := finite_resPr f p hp
  have h : resSec f p ≫ resPr f p = X.fromSpecResidueField p := by
    exact pullback.lift_fst _ _ _
  haveI : IsClosedImmersion (resSec f p ≫ resPr f p) := by
    rw [h]; exact isClosed_singleton_iff_isClosedImmersion.mp hp
  exact IsClosedImmersion.of_comp (resSec f p) (resPr f p)

theorem isClosedImmersion_resPt (q : X) (hq : IsClosed {q}) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q) : IsClosedImmersion (resPt f p q φ hφ) := by
  haveI := hX.charZero
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := finite_resPr f p hp
  have h : resPt f p q φ hφ ≫ resPr f p = X.fromSpecResidueField q := by
    exact pullback.lift_fst _ _ _
  haveI : IsClosedImmersion (resPt f p q φ hφ ≫ resPr f p) := by
    rw [h]; exact isClosed_singleton_iff_isClosedImmersion.mp hq
  exact IsClosedImmersion.of_comp (resPt f p q φ hφ) (resPr f p)

theorem Xres_points' (q : X) (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X)
    (φ : X.residueField p ⟶ X.residueField q) (hφ : resHom f p ≫ φ = resHom f q) :
    (∀ x ∈ Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ), IsClosed {x}) ∧
    (Set.range (resSec f p) ∪ Set.range (resPt f p q φ hφ)).Finite ∧
    ∃ p₀ ∈ Set.range (resSec f p), p₀ ∈ nonsingularLocus (Xres f p) := by
  have hc1 := isClosedImmersion_resSec f hX p hp
  have hc2 := isClosedImmersion_resPt f hX p hp q hq φ hφ
  have hfin : ∀ {K : Type u} [Field K] {Y : Scheme.{u}} (g : Spec (.of K) ⟶ Y),
      (Set.range g).Finite := by
    intro K _ Y g
    refine Set.Finite.subset (Set.finite_singleton (g (Classical.arbitrary _))) ?_
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (Classical.arbitrary _)]; rfl
  refine ⟨?_, (hfin _).union (hfin _), ?_⟩
  · rintro x (hx | hx)
    · exact isClosed_singleton_of_closedImmersion (resSec f p) hc1 hx
    · exact isClosed_singleton_of_closedImmersion (resPt f p q φ hφ) hc2 hx
  · haveI := hX.charZero
    haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI := hX.isLocallyNoetherian
    haveI := etale_resPr f p hp
    haveI := isIntegral_Xres f hX p hp
    haveI : LocallyOfFiniteType (resG' f p) :=
      locallyOfFiniteType_of_isProjectiveHom (isProjectiveHom_Xres f hX p hp)
    haveI : IsLocallyNoetherian (Xres f p) := LocallyOfFiniteType.isLocallyNoetherian (resG' f p)
    let x₀ := resSec f p (Classical.arbitrary _)
    refine ⟨x₀, ⟨_, rfl⟩, ?_⟩
    have hx₀ : resPr f p x₀ = p := by
      have h : resSec f p ≫ resPr f p = X.fromSpecResidueField p := pullback.lift_fst _ _ _
      have := congrArg (fun g => g (Classical.arbitrary (Spec (X.residueField p)))) h
      simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
      exact this
    have hreg : IsRegularLocalRing (X.presheaf.stalk p) := hpns
    have key : ∀ y, resPr f p x₀ = y → IsRegularLocalRing (X.presheaf.stalk y) →
        IsRegularLocalRing ((Xres f p).presheaf.stalk x₀) := by
      rintro y rfl h
      exact regular_stalk_of_etale (resPr f p) x₀ h
    exact key p hx₀ hreg

end Pts

end KLOS.Link.Res

end
