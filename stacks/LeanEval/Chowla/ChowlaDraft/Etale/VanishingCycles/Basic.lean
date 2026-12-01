module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SpecializationStalkIdentifications
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictHenselizationStalkCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.DerivedPushforwardStalkUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.CospecializationMapDerived
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.StrictHenselizationSections
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Nearby and vanishing cycles (just enough for Sawin–Shusterman §2)

Skeleton for the node `VC` of `BLUEPRINT-SS21.md`.

Setup: `f : X ⟶ S` a morphism, `η : T ⟶ S` a (geometric generic) point, `ι : Z ⟶ X` the inclusion
of the special fibre.  With `j̄ : X_η̄ = X ×_S T ⟶ X` the projection we put
`Ψ̃ K = Rj̄_* j̄⁻¹ K ∈ D(X)` (so `RΨ K = ι⁻¹ Ψ̃ K`; stalks of `RΨ K` at points of `Z` are the stalks
of `Ψ̃ K`), and `RΦ K = cone (K → Ψ̃ K)` (restricted to the special fibre by `ι⁻¹`).

We work with the derived categories of abelian étale sheaves, `smallEtaleDerivedCategory`, exactly
as Stacks' `IsLocallyAcyclicAt`; torsion coefficients enter as the hypothesis `ℓ • 𝟙 K = 0`.

Following [Stacks, Tags 0GJN, 0GJP], SGA 4½ Th. finitude 2.12–2.14, SGA 7 XIII 2.1.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

attribute [local instance] HasDerivedCategory.standard

namespace ChowlaDraft
namespace VanishingCycles

noncomputable section

variable {X S T : Scheme.{u}} (f : X ⟶ S) (η : T ⟶ S)

/-- The generic fibre `X_η̄ = X ×_S T`. -/
noncomputable abbrev genericFibre : Scheme.{u} := pullback f η

/-- The projection `j̄ : X_η̄ ⟶ X`. -/
noncomputable abbrev genericFibreToSource : genericFibre f η ⟶ X := pullback.fst f η

/-- The nearby cycles complex on all of `X`: `Ψ̃ K = Rj̄_* j̄⁻¹ K`.  Its restriction to the
special fibre is `RΨ K`. -/
def nearbyCyclesAll :
    smallEtaleDerivedCategory X ⥤ smallEtaleDerivedCategory X :=
  smallEtaleDerivedPullbackAb (genericFibreToSource f η) ⋙
    smallEtaleDerivedPushforwardAb (genericFibreToSource f η)

/-- The adjunction unit `K ⟶ Rj̄_* j̄⁻¹ K`. -/
def nearbyCyclesUnit :
    Functor.id (smallEtaleDerivedCategory X) ⟶ nearbyCyclesAll f η :=
  (smallEtaleDerivedAdjunctionAb (genericFibreToSource f η)).unit

variable {Z : Scheme.{u}} (ι : Z ⟶ X)

/-- `RΨ K = ι⁻¹ Rj̄_* j̄⁻¹ K` on the special fibre. -/
def nearbyCycles (K : smallEtaleDerivedCategory X) : smallEtaleDerivedCategory Z :=
  (smallEtaleDerivedPullbackAb ι).obj ((nearbyCyclesAll f η).obj K)

/-- The specialization map `K|_Z ⟶ RΨ K`. -/
def nearbyCyclesSpecialization (K : smallEtaleDerivedCategory X) :
    (smallEtaleDerivedPullbackAb ι).obj K ⟶ nearbyCycles f η ι K :=
  (smallEtaleDerivedPullbackAb ι).map ((nearbyCyclesUnit f η).app K)

/-- `Φ̃ K = cone (K ⟶ Rj̄_* j̄⁻¹ K)` on `X`. -/
def vanishingCyclesAll (K : smallEtaleDerivedCategory X) : smallEtaleDerivedCategory X :=
  (distinguished_cocone_triangle ((nearbyCyclesUnit f η).app K)).choose

/-- `RΦ K = cone (K|_Z ⟶ RΨ K)`. -/
def vanishingCycles (K : smallEtaleDerivedCategory X) :
    smallEtaleDerivedCategory Z :=
  (distinguished_cocone_triangle (nearbyCyclesSpecialization f η ι K)).choose

/-! ### Stalks: Milnor fibres and local acyclicity -/

section Stalks

variable (B : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S)
  (K : smallEtaleDerivedCategory X)

/-- **(a) Stalks of `RΨ` are cohomology of Milnor fibres** (SGA 4½ Th. finitude 2.12–2.13,
[Stacks, Tag 0GJN]): if the geometric point `t` of the strict henselization of `S` at `f(z)` is
the generic geometric point `η`, then `(RΨ K)_z ≅ RΓ(F_{z,t}, K)`, compatibly with the map
`K_z ⟶ (RΨ K)_z` (adjunction unit) and Stacks' canonical map
`α_{K,z,t} : K_z ⟶ RΓ(F_{z,t}, K)` (`vanishingCyclesFibreMap`).

Proof sketch: stalk of `Rj̄_*` at `z` = `RΓ` of `X_(z) ×_X X_η̄` ([Stacks, 03Q9/0GJ*], strict
henselization `X_(z) ×_S T = X_(z) ×_{S_(s)} T`, `S` strictly henselian), and `X_(z) ×_{S} T`
is exactly the Milnor fibre `vanishingCyclesFibre`. -/
theorem exists_stalk_nearbyCycles_iso_vanishingCyclesFibre
    (z : GeometricPoint X) (t : GeometricPoint (strictHenselization B S hS (z.map f)))
    (e : t.source ≅ T)
    (he : t.hom ≫ strictHenselizationToBase B S hS (z.map f) = e.hom ≫ η)
    (hsh : IsIso (strictHenselizationToBase B S hS (z.map f)))
    [QuasiCompact (genericFibreToSource f η)] [QuasiSeparated (genericFibreToSource f η)]
    (m : ℤ) (hKm : K.IsGE m) :
    ∃ φ : (smallEtaleDerivedStalkAb z.hom).obj ((nearbyCyclesAll f η).obj K) ⟶
        (smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hX hS f z t) ⋙
          smallEtaleDerivedGlobalSections (vanishingCyclesFibre B hX hS f z t)).obj K,
      IsIso φ ∧ (smallEtaleDerivedStalkAb z.hom).map ((nearbyCyclesUnit f η).app K) ≫ φ =
        (vanishingCyclesFibreMap B hX hS f z t).app K := by
  set j := genericFibreToSource f η with hj
  have hA : IsPullback (pullback.fst f η) (pullback.snd f η) f η := IsPullback.of_hasPullback f η
  have hB := IsPullback.of_hasPullback j (strictHenselizationToBase B X hX z)
  have hC := hB.paste_horiz hA.flip
  have hsq := strictHenselizationSquareMap_comp B hX hS f z
  have hF : IsPullback (strictHenselizationBaseChangeToStrictHenselization B hX j z)
      (pullback.fst j (strictHenselizationToBase B X hX z) ≫ pullback.snd f η ≫ e.inv)
      (strictHenselizationSquareMap B hX hS f z) t.hom := by
    have h0 := hC.flip
    refine IsPullback.of_iso h0 (Iso.refl _) (Iso.refl _) e.symm (asIso (strictHenselizationToBase B S hS (z.map f))).symm ?_ ?_ ?_ ?_
    all_goals (try simp)
    · rw [← Category.assoc, ← hsq]
      simp
    · rw [he]
      simp
  let q := strictHenselizationBaseChangeToStrictHenselization B hX j z
  let ψ : vanishingCyclesFibre B hX hS f z t ≅ strictHenselizationBaseChange B hX j z :=
    IsPullback.isoIsPullback _ _
      (IsPullback.of_hasPullback t.hom (strictHenselizationSquareMap B hX hS f z)) hF.flip
  have hψ : ψ.hom ≫ q = vanishingCyclesFibreToStrictHenselization B hX hS f z t :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  have key := derivedStalk_unit_comp_derivedPushforwardStalkToStrictHenselizationSections
    B hX j z K
  have hcomp := NatTrans.congr_app (vanishingCyclesMap_comp B X hX z q ψ.hom) K
  have hM : ((smallEtaleDerivedPullbackAb j).obj K).IsGE m :=
    (smallEtalePullbackAb j).isGE_obj_mapDerivedCategory K m hKm
  have hX0 := derivedPushforwardStalkFormula B hX j z ((smallEtaleDerivedPullbackAb j).obj K) m hM
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp] at hcomp
  have main : ∀ q' : vanishingCyclesFibre B hX hS f z t ⟶ strictHenselization B X hX z,
      ψ.hom ≫ q = q' → ∃ φ : (smallEtaleDerivedStalkAb z.hom).obj ((nearbyCyclesAll f η).obj K) ⟶
        (smallEtaleDerivedPullbackAb (q' ≫ strictHenselizationToBase B X hX z) ⋙
          smallEtaleDerivedGlobalSections (vanishingCyclesFibre B hX hS f z t)).obj K,
        IsIso φ ∧ (smallEtaleDerivedStalkAb z.hom).map ((nearbyCyclesUnit f η).app K) ≫ φ =
          (vanishingCyclesMap B X hX z q').app K := by
    intro q' hq'
    subst hq'
    haveI := hX0
    haveI := isIso_smallEtaleDerivedGlobalSectionsRestriction ψ.hom
    refine ⟨(derivedPushforwardStalkToStrictHenselizationSections B hX j z).app
        ((smallEtaleDerivedPullbackAb j).obj K) ≫
      (smallEtaleDerivedGlobalSections (strictHenselizationBaseChange B hX j z)).map
        ((smallEtaleDerivedPullbackAbCompIsoQhLift
          (strictHenselizationBaseChangePullbackAbCompIso B hX j z)).hom.app K) ≫
      (smallEtaleDerivedGlobalSectionsRestriction ψ.hom).app
          ((smallEtaleDerivedPullbackAb (q ≫ strictHenselizationToBase B X hX z)).obj K) ≫
        (smallEtaleDerivedGlobalSections (vanishingCyclesFibre B hX hS f z t)).map
          ((Functor.mapDerivedCategoryCompIsoOfCompIso
            (etaleStalkSectionsRestrictionCompIso B X hX z q ψ.hom)).hom.app K), ?_, ?_⟩
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ hX0 (@IsIso.comp_isIso _ _ _ _ _ _ _
        (Functor.map_isIso _ _) (@IsIso.comp_isIso _ _ _ _ _ _ _ ?_ (Functor.map_isIso _ _)))
      exact NatIso.isIso_app_of_isIso _ _
    · rw [hcomp, ← key]
      simp only [Category.assoc]
      rfl
  rw [vanishingCyclesFibreMap_eq]
  exact main _ hψ

/-- **(b) Local acyclicity at `z` iff the vanishing cycles have zero stalk** (the stalk of
`cone(K → RΨ K)`; the cone is `RΦ K`): `f` is locally acyclic relative to `K` at `z` (for the
single generic geometric point `η = t`) iff the stalk of `RΦ K` at `z` vanishes.  Stated for
`Φ̃ = cone (K ⟶ Rj̄_* j̄⁻¹ K)` on all of `X`; `RΦ K = ι⁻¹ Φ̃ K`.

Proof: by (a) the map `K_z ⟶ (RΨK)_z` is `α`, and the stalk functor is a triangulated functor,
so a map is an iso iff the cone of its stalk vanishes. -/
theorem isIso_stalk_nearbyCyclesUnit_iff_isZero_stalk_vanishingCyclesAll
    (z : GeometricPoint X) :
    IsIso ((smallEtaleDerivedStalkAb z.hom).map ((nearbyCyclesUnit f η).app K)) ↔
      IsZero ((smallEtaleDerivedStalkAb z.hom).obj (vanishingCyclesAll f η K)) := by
  obtain ⟨g, h, hT⟩ := (distinguished_cocone_triangle ((nearbyCyclesUnit f η).app K)).choose_spec
  have h1 := (smallEtaleDerivedStalkAb z.hom).map_distinguished _ hT
  exact (Triangle.isZero₃_iff_isIso₁ _ h1).symm

/-- **Local acyclicity at `z` for the generic point `η`, via vanishing cycles.**  For a geometric
point `t` of `S_(f z)` lying over `η` (as in (a)), Stacks' map `α_{K,z,t}` is an isomorphism iff
the stalk of `Φ̃ K` at `z` vanishes. -/
theorem isIso_vanishingCyclesFibreMap_iff_isZero_stalk_vanishingCyclesAll
    (z : GeometricPoint X) (t : GeometricPoint (strictHenselization B S hS (z.map f)))
    (e : t.source ≅ T)
    (he : t.hom ≫ strictHenselizationToBase B S hS (z.map f) = e.hom ≫ η)
    (hsh : IsIso (strictHenselizationToBase B S hS (z.map f)))
    [QuasiCompact (genericFibreToSource f η)] [QuasiSeparated (genericFibreToSource f η)]
    (m : ℤ) (hKm : K.IsGE m) :
    IsIso ((vanishingCyclesFibreMap B hX hS f z t).app K) ↔
      IsZero ((smallEtaleDerivedStalkAb z.hom).obj (vanishingCyclesAll f η K)) := by
  rw [← isIso_stalk_nearbyCyclesUnit_iff_isZero_stalk_vanishingCyclesAll]
  obtain ⟨φ, hφ, hc⟩ := exists_stalk_nearbyCycles_iso_vanishingCyclesFibre f η B hX hS K z t e he
    hsh m hKm
  rw [← hc]
  haveI := hφ
  exact isIso_comp_right_iff _ φ

/-- Local acyclicity of `f` at `z` relative to `K` implies the stalk of `Φ̃ K` at `z` vanishes
(when the generic geometric point `η` is realised by some `t` as in (a)). -/
theorem isZero_stalk_vanishingCyclesAll_of_isLocallyAcyclicAt
    (z : GeometricPoint X) (h : IsLocallyAcyclicAt B hX hS f K z)
    (t : GeometricPoint (strictHenselization B S hS (z.map f)))
    (e : t.source ≅ T)
    (he : t.hom ≫ strictHenselizationToBase B S hS (z.map f) = e.hom ≫ η)
    (hsh : IsIso (strictHenselizationToBase B S hS (z.map f)))
    [QuasiCompact (genericFibreToSource f η)] [QuasiSeparated (genericFibreToSource f η)]
    (m : ℤ) (hKm : K.IsGE m) :
    IsZero ((smallEtaleDerivedStalkAb z.hom).obj (vanishingCyclesAll f η K)) :=
  (isIso_vanishingCyclesFibreMap_iff_isZero_stalk_vanishingCyclesAll f η B hX hS K z t e he
    hsh m hKm).1 (h t)

/-- Stalks of abelian étale sheaves commute with inverse image: `(ι⁻¹ F)_z ≅ F_{ι z}`
(Stacks, Tag 03Q9; via `F_x = Γ(x, x⁻¹F)`, Tag 03Q1). -/
def smallEtaleStalkPullbackAbIso (z : GeometricPoint Z) :
    smallEtaleStalkAb (z.map ι).hom ≅ smallEtalePullbackAb ι ⋙ smallEtaleStalkAb z.hom :=
  geometricStalkPullbackSectionsAbIso (z.hom ≫ ι) ≪≫
    Functor.isoWhiskerRight (smallEtalePullbackAbCompIso z.hom ι).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (geometricStalkPullbackSectionsAbIso z.hom).symm

/-- Stalks of `ι⁻¹ K` at a geometric point `z` of `Z` agree with the stalks of `K` at `z.map ι`.
(Stacks, Tag 03Q9 / 0GJN; derived version of stalks commuting with inverse image.) -/
theorem nonempty_iso_stalk_pullback (K : smallEtaleDerivedCategory X) (z : GeometricPoint Z) :
    Nonempty ((smallEtaleDerivedStalkAb z.hom).obj ((smallEtaleDerivedPullbackAb ι).obj K) ≅
      (smallEtaleDerivedStalkAb (z.map ι).hom).obj K) :=
  ⟨(((mapDerivedCategoryCompIso
      (smallEtalePullbackAb ι) (smallEtaleStalkAb z.hom)) ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (smallEtaleStalkPullbackAbIso ι z).symm).app K)⟩

end Stalks

end

end VanishingCycles
end ChowlaDraft
