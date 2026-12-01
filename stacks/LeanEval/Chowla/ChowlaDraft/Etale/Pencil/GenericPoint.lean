module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SpecializationMapAndFibres
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkOfDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedFibreBaseChangeComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLerayGlobalSectionsAb
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DerivedStalkIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.DerivedProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeAllUniverses
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineStalkCount
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisDescentSheaf.FiberAction
public import StacksFrontier.CategoryTheory.Localization.NatTransMapDerivedCategory

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Geometric generic points and fibres of proper morphisms

General ingredients for identifying the cohomology of the
geometric fibres of a proper family over an irreducible base with the cohomology of the geometric generic
fibre:

* `exists_geometricPoint_strictHenselization_over_genericPoint`: every strict henselization of an irreducible
  scheme has a geometric point lying over the generic point;
* `nonempty_derivedStalk_iso_of_range_eq`: derived stalks at two geometric points with the same image are
  isomorphic functors;
* `nonempty_stalk_iso_globalSections_geometricFibre`: proper base change: the stalk of `Rf_*K` at `s` is
  `RΓ(X_s, K|_{X_s})`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology IsLocalRing

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

/-- **A geometric point of the strict henselization over the generic point.** If `S` is irreducible, then
`Spec 𝒪^{sh}_{S,s}` has a geometric point whose image in `S` is the generic point. (The local ring injects
faithfully flatly into the étale local ring, so `Spec 𝒪^{sh} ⟶ Spec 𝒪_{S,s}` is surjective, and a preimage of the
generic point of `Spec 𝒪_{S,s}` maps to the generic point of `S`.) -/
theorem exists_geometricPoint_strictHenselization_over_genericPoint (B : BigEtaleSite.{u})
    {S : Scheme.{u}} (hS : B.Contains S) [IrreducibleSpace S] (s : GeometricPoint S) :
    ∃ t : GeometricPoint (strictHenselization B S hS s),
      Set.range (specializedGeometricPoint B S hS s t).hom.base = {genericPoint S} := by
  set x := s.hom (closedPoint s.residueField)
  -- surjectivity of `Spec 𝒪^{sh} → Spec 𝒪_{S,x}`
  have hsurj : Function.Surjective
      (PrimeSpectrum.comap (structureSheafStalkFromLocalRing B S hS s)) := by
    let T := geometricHenselizationTower S s
    have : Module.FaithfullyFlat ↥(S.presheaf.stalk x) T.strictHenselization :=
      IsHenselization.faithfullyFlat
        (L := separableClosure (ResidueField ↥(S.presheaf.stalk x)) s.residueField)
    let e := etaleLocalRingAlgEquivStrictHenselization B S hS s
    have hφ : structureSheafStalkFromLocalRing B S hS s =
        (e.toRingEquiv.toRingHom).comp (algebraMap _ T.strictHenselization) := by
      ext a
      exact (e.commutes a).symm
    intro P
    obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := ↥(S.presheaf.stalk x)) (B := T.strictHenselization) P
    refine ⟨PrimeSpectrum.comap (e.symm.toRingEquiv.toRingHom) Q, ?_⟩
    rw [hφ, ← hQ, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    ext a
    exact e.symm_apply_apply _
  obtain ⟨w, hw⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec S).specializes (Set.mem_univ x)
  obtain ⟨q, hq⟩ := hsurj (show PrimeSpectrum ↥(S.presheaf.stalk x) from w)
  have hpq : strictHenselizationToBase B S hS s q = genericPoint S := by
    rw [← hw]
    exact congrArg (S.fromSpecStalk x) hq
  refine ⟨GeometricPoint.ofPoint _ q, ?_⟩
  have hl := GeometricPoint.ofPoint_liesOver (strictHenselization B S hS s) q
  ext y
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have : z = default := Subsingleton.elim _ _
    subst this
    show (strictHenselizationToBase B S hS s) (((GeometricPoint.ofPoint _ q).hom) default) = _
    rw [hl, hpq]
  · rintro rfl
    exact ⟨default, by
      show (strictHenselizationToBase B S hS s) (((GeometricPoint.ofPoint _ q).hom) default) = _
      rw [hl, hpq]⟩

/-- Stalk functors at geometric points of a separably closed field are naturally isomorphic to the
sections functor. -/
def stalkAbIsoSections (K : Type u) [Field K] [IsSepClosed K] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (π : Spec (.of Ω) ⟶ Spec (.of K)) :
    smallEtaleStalkAb π ≅
      (sheafSections (Spec (.of K)).smallEtaleTopology Ab.{u + 1}).obj
        (Opposite.op (Scheme.Etale.mk (𝟙 (Spec (.of K))))) := by
  let adj := constantSheafAdj (Spec (.of K)).smallEtaleTopology Ab.{u + 1}
    (isTerminalEtaleMkId (Spec (.of K)))
  have := isEquivalence_sheafSections_final_of_isSepClosed K Ab.{u + 1}
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  let e : constantSheaf (Spec (.of K)).smallEtaleTopology Ab.{u + 1} ⋙ smallEtaleStalkAb π ≅
      𝟭 Ab.{u + 1} :=
    NatIso.ofComponents
      (fun M => (CategoryTheory.Sites.constantSheafFiberIso (Scheme.pointSmallEtale π) M :))
      (fun f => (CategoryTheory.Sites.constantSheafFiberIso_naturality _ f).symm)
  exact Functor.isoWhiskerRight (asIso adj.counit).symm (smallEtaleStalkAb π) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫ Functor.rightUnitor _

/-- **Stalks do not change along an extension of separably closed fields**, as functors. -/
def stalkAbCompIso {X : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (y : Spec (.of K) ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (π : Spec (.of Ω) ⟶ Spec (.of K)) :
    smallEtaleStalkAb (π ≫ y) ≅ smallEtaleStalkAb y :=
  (smallEtalePullbackStalkAbIso y π).symm ≪≫
    Functor.isoWhiskerLeft _ (stalkAbIsoSections K π ≪≫ (stalkAbIsoSections K (𝟙 _)).symm) ≪≫
    (by simpa using smallEtalePullbackStalkAbIso y (𝟙 (Spec (.of K))))

/-- Derived stalk functors at `π ≫ y` and `y` are isomorphic. -/
def derivedStalkCompIso {X : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    (y : Spec (.of K) ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (π : Spec (.of Ω) ⟶ Spec (.of K)) :
    smallEtaleDerivedStalkAb (π ≫ y) ≅ smallEtaleDerivedStalkAb y :=
  asIso (NatTrans.mapDerivedCategory (stalkAbCompIso y π).hom)

attribute [local instance] GeometricPoint.residueFieldAlgebra in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Stalks at geometric points with the same image are isomorphic.** (Both factor through a common
geometric point of the separable closure of the residue field, and stalks do not change along an extension
of separably closed fields.) -/
theorem nonempty_derivedStalk_iso_of_range_eq {S : Scheme.{u}} (x₁ x₂ : GeometricPoint S)
    (h : Set.range x₁.hom.base = Set.range x₂.hom.base) :
    Nonempty (smallEtaleDerivedStalkAb x₁.hom ≅ smallEtaleDerivedStalkAb x₂.hom) := by
  have hp : x₂.hom default = x₁.hom default := by
    have : x₁.hom default ∈ Set.range x₂.hom.base := h ▸ ⟨default, rfl⟩
    obtain ⟨a, ha⟩ := this
    rw [Subsingleton.elim default a]; exact ha
  letI := GeometricPoint.residueFieldAlgebra x₁
  let φ₂ : S.residueField (x₁.hom default) →+* x₂.residueField :=
    ((S.residueFieldCongr hp.symm).hom ≫
      CommRingCat.ofHom (GeometricPoint.residueFieldHom x₂)).hom
  letI : Algebra (S.residueField (x₁.hom default)) x₂.residueField := φ₂.toAlgebra
  haveI : IsSepClosed ↥(GeometricPoint.separableClosure x₁) :=
    (separableClosure.isSepClosure (S.residueField (x₁.hom default)) x₁.residueField).sep_closed
  haveI : Algebra.IsAlgebraic (S.residueField (x₁.hom default))
      ↥(GeometricPoint.separableClosure x₁) := inferInstance
  let ψ : ↥(GeometricPoint.separableClosure x₁) →ₐ[S.residueField (x₁.hom default)]
      x₂.residueField := IsAlgClosed.lift
  have hx₂ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x₁.sepClosureOver = x₂.hom := by
    rw [GeometricPoint.sepClosureOver, ← Category.assoc, ← Spec.map_comp]
    have : (CommRingCat.ofHom (algebraMap (S.residueField (x₁.hom default))
          ↥(GeometricPoint.separableClosure x₁)) ≫ CommRingCat.ofHom ψ.toRingHom) =
        (S.residueFieldCongr hp.symm).hom ≫
          CommRingCat.ofHom (GeometricPoint.residueFieldHom x₂) := by
      ext c
      exact ψ.commutes c
    rw [this]
    have e := Spec.map_comp (S.residueFieldCongr hp.symm).hom
      (CommRingCat.ofHom (GeometricPoint.residueFieldHom x₂))
    have e2 := Scheme.residueFieldCongr_fromSpecResidueField hp.symm
    have e3 := GeometricPoint.specMap_residueFieldHom_comp_fromSpecResidueField x₂
    rw [e, Category.assoc, e2]
    exact e3
  have e1 := derivedStalkCompIso x₁.sepClosureOver
    (Spec.map (CommRingCat.ofHom (algebraMap ↥(GeometricPoint.separableClosure x₁) x₁.residueField)))
  have e2 := derivedStalkCompIso x₁.sepClosureOver (Spec.map (CommRingCat.ofHom ψ.toRingHom))
  rw [GeometricPoint.specMap_algebraMap_comp_sepClosureOver] at e1
  rw [hx₂] at e2
  exact ⟨e1 ≪≫ e2.symm⟩

/-- Any two geometric points of an irreducible scheme specialize from geometric points of the strict
henselizations having isomorphic stalk functors (both over the generic point). -/
theorem exists_stalk_iso_specializations (B : BigEtaleSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    [IrreducibleSpace S] (s₁ s₂ : GeometricPoint S) :
    ∃ (t₁ : GeometricPoint (strictHenselization B S hS s₁))
      (t₂ : GeometricPoint (strictHenselization B S hS s₂)),
      Nonempty (smallEtaleDerivedStalkAb (specializedGeometricPoint B S hS s₁ t₁).hom ≅
        smallEtaleDerivedStalkAb (specializedGeometricPoint B S hS s₂ t₂).hom) := by
  obtain ⟨t₁, h₁⟩ := exists_geometricPoint_strictHenselization_over_genericPoint B hS s₁
  obtain ⟨t₂, h₂⟩ := exists_geometricPoint_strictHenselization_over_genericPoint B hS s₂
  exact ⟨t₁, t₂, nonempty_derivedStalk_iso_of_range_eq _ _ (h₁.trans h₂.symm)⟩

/-- **Stalk of `Rf_* K` = cohomology of the geometric fibre** (proper base change, Stacks 0A2A/0DDE together
with `RΓ` of a separably closed point being the identity): for `f : X ⟶ S` proper, `K ∈ D(X_ét)` bounded below
with torsion cohomology sheaves and `s` a geometric point of `S`,
`(Rf_* K)_s ≅ RΓ(X_s, K|_{X_s})`. -/
theorem nonempty_stalk_iso_globalSections_geometricFibre {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (K : smallEtaleDerivedCategory X) (m : ℤ) (hKm : K.IsGE m)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} X.smallEtaleTopology K)
    (s : GeometricPoint S) :
    Nonempty ((smallEtaleDerivedStalkAb s.hom).obj ((smallEtaleDerivedPushforwardAb f).obj K) ≅
      (smallEtaleDerivedGlobalSections (geometricFibre f s)).obj
        ((smallEtaleDerivedPullbackAb (geometricFibreToSource f s)).obj K)) := by
  have hiso : IsIso ((geometricFibreDerivedBaseChangeAb f s).app K) := by
    unfold geometricFibreDerivedBaseChangeAb
    have h := isIso_etaleAbelianDerivedBaseChange_of_cohomologyCommutesWithBaseChange.{u, u + 1}
      (cohomologyCommutesWithBaseChange_of_isProper_allUniverses.{u + 1, u} f)
      (IsPullback.of_hasPullback f s.hom) K m hKm hKt
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    refine @IsIso.comp_isIso' _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso' _ _ _ _ _ _ _ h ?_)
    exact Functor.map_isIso _ _
  haveI := isIso_derivedGeometricStalkToPullbackSections s.hom
  exact ⟨asIso ((derivedGeometricStalkToPullbackSections s.hom).app _) ≪≫
    (smallEtaleDerivedGlobalSections s.source).mapIso
      (asIso ((geometricFibreDerivedBaseChangeAb f s).app K)) ≪≫
    (smallEtaleDerivedGlobalSectionsPushforwardIsoAb (geometricFibreToPoint f s)).app _⟩

end ChowlaDraft.Pencil
