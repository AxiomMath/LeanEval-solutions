module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictlyHenselianFibreSections
public import StacksFrontier.CategoryTheory.Elements
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.GeometricFibreSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictlyHenselianSectionsRestriction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Restriction to a separably closed point over the closed point of a strictly henselian scheme

Variants of `Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_strictlyHenselian`
and `Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange`
with `Ω` only *separably closed* (instead of algebraically closed); the proofs are copied from
`AxiomMath/Stacks` (the hypothesis `IsAlgClosed` is only used through `IsSepClosed`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace ChowlaDraft
namespace VanishingCycles
open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
  (hx : x (default : Spec (.of Ω)) = IsLocalRing.closedPoint R)

/-- `Spec` of a field extension is an epimorphism of schemes. -/
theorem epi_spec_map_field {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    Epi (Spec.map (CommRingCat.ofHom f)) := by
  have : IsRegularEpi (Spec.map (CommRingCat.ofHom f)) :=
    isRegularEpi_of_flat_of_surjective_of_isAffine _
  infer_instance

/-- The final object of the small étale site of `Spec R`, with the geometric point itself as its
lift, viewed as an étale neighbourhood of that point. -/
def pointSmallEtaleClosedPointElementSep :
    (pointSmallEtale x).fiber.obj (Scheme.Etale.mk (𝟙 (Spec (.of R)))) :=
  CategoryTheory.Over.homMk x (by
    change x ≫ (𝟙 (Spec (.of R))) = x
    simp)

/-- **Over a strictly henselian local ring the étale neighbourhoods of a geometric point above
the closed point have an initial object**, namely the final object of the small étale site with
the point itself as its lift: an étale scheme with a lift of the point admits a section through
that lift, and only one. -/
def isInitialPointSmallEtaleClosedPointElementSep :
    IsInitial (show (pointSmallEtale x).fiber.Elements from
      Functor.elementsMk _ (Scheme.Etale.mk (𝟙 (Spec (.of R))))
        (pointSmallEtaleClosedPointElementSep x)) := by
  classical
  have hsec : ∀ U : (pointSmallEtale x).fiber.Elements,
      ∃ t : Spec (.of R) ⟶ U.fst.left,
        t ≫ U.fst.hom = 𝟙 (Spec (.of R)) ∧ x ≫ t = U.snd.left := fun U ↦ by
    let : Etale U.fst.hom := U.fst.prop
    let g : Spec (.of (AlgebraicClosure Ω)) ⟶ Spec (.of Ω) :=
      Spec.map (CommRingCat.ofHom (algebraMap Ω (AlgebraicClosure Ω)))
    have : Epi g := epi_spec_map_field _
    obtain ⟨t, ht, hpt⟩ := AlgebraicGeometry.exists_hom_of_strictlyHenselian
      ({ residueField := AlgebraicClosure Ω, hom := g ≫ x } : GeometricPoint (Spec (.of R)))
      (𝟙 (Spec (.of R))) (g ≫ x) (Category.comp_id _)
      (by
        change x (g (default : Spec (.of (AlgebraicClosure Ω)))) = _
        rw [Subsingleton.elim (g (default : Spec (.of (AlgebraicClosure Ω)))) default]
        exact hx) U.fst.hom (g ≫ U.snd.left)
      (by
        exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (CategoryTheory.Over.w U.snd)))
    exact ⟨t, ht, (cancel_epi g).1 (by simpa using hpt)⟩
  refine IsInitial.ofUniqueHom (fun U ↦ Functor.Elements.homMk
    (MorphismProperty.Over.homMk (hsec U).choose (hsec U).choose_spec.1) ?_) (fun U m ↦ ?_)
  · apply CategoryTheory.Over.OverMorphism.ext
    change x ≫ (hsec U).choose = U.snd.left
    exact (hsec U).choose_spec.2
  · apply Functor.Elements.Hom.ext
    apply MorphismProperty.Over.Hom.ext
    let : Etale U.fst.hom := U.fst.prop
    have hw : m.1.left ≫ U.fst.hom = 𝟙 (Spec (.of R)) := CategoryTheory.Over.w m.1.hom
    have hpoint : x ≫ m.1.left = U.snd.left := congrArg (fun b ↦ b.left) m.2
    exact eq_of_etale_section_of_comp_eq U.fst.hom x hx m.1.left (hsec U).choose hw
      (hsec U).choose_spec.1 (hpoint.trans (hsec U).choose_spec.2.symm)

include hx in
/-- **Restriction of sections to a geometric point over the closed point of a strictly henselian
local scheme is an isomorphism.** For `R` strictly henselian local, `x : Spec Ω ⟶ Spec R` over
the closed point and `F` an abelian sheaf on the small étale site of `Spec R`, the restriction
`Γ(Spec R, F) ⟶ Γ(Spec Ω, x⁻¹F)` is an isomorphism. -/
theorem isIso_smallEtaleGlobalSectionsRestrictionAb_of_strictlyHenselian
    (F : Sheaf (smallEtaleTopology (Spec (.of R))) Ab.{u + 1}) :
    IsIso ((smallEtaleGlobalSectionsRestrictionAb x).app F) := by
  let P := Spec (.of Ω)
  let x' : P ⟶ Spec (.of R) := 𝟙 P ≫ x
  have hx' : x' (default : P) = IsLocalRing.closedPoint R := by
    simpa only [x', Category.id_comp] using hx
  let ΦT := Scheme.pointSmallEtale x'
  let ΦP := Scheme.pointSmallEtale (𝟙 P)
  let G := (smallEtalePullbackAb x).obj F
  let hTt : IsTerminal (Scheme.Etale.mk (𝟙 (Spec (.of R)))) := isTerminalEtaleMkId _
  let hPt : IsTerminal (Scheme.Etale.mk (𝟙 P)) := isTerminalEtaleMkId P
  let vT : ΦT.fiber.obj (Scheme.Etale.mk (𝟙 (Spec (.of R)))) :=
    pointSmallEtaleClosedPointElementSep x'
  let vP : ΦP.fiber.obj (Scheme.Etale.mk (𝟙 P)) := pointSmallEtaleIdElement Ω
  let ℓ : Scheme.Etale.mk (𝟙 P) ⟶
      (smallEtaleBaseChange x).obj (Scheme.Etale.mk (𝟙 (Spec (.of R)))) :=
    smallEtaleBaseChangeLift x (Scheme.Etale.mk (𝟙 (Spec (.of R)))) x (Category.comp_id x)
  have hgT : IsIso (ΦT.toPresheafFiber _ vT F.obj) :=
    (ΦT.isColimitPresheafFiberCocone F.obj).isIso_ι_app_of_isTerminal
      (op (ΦT.fiber.elementsMk _ vT)) (isInitialPointSmallEtaleClosedPointElementSep x' hx').op
  have hgP : IsIso (ΦP.toPresheafFiber _ vP G.obj) :=
    (ΦP.isColimitPresheafFiberCocone G.obj).isIso_ι_app_of_isTerminal
      (op (ΦP.fiber.elementsMk _ vP)) (isInitialPointSmallEtaleIdElement Ω).op
  have hsub : Subsingleton (ΦP.fiber.obj
      ((smallEtaleBaseChange x).obj (Scheme.Etale.mk (𝟙 (Spec (.of R)))))) :=
    ΦP.subsingleton_fiber_obj (𝟙 _) (isTerminalSmallEtaleBaseChangeObj x hTt)
  have hv : ΦP.fiber.map ℓ vP = (pointSmallEtaleComapFiberIso x (𝟙 P)).hom.app _ vT :=
    Subsingleton.elim _ _
  have hgerm := toPresheafFiber_comp_smallEtaleStalkPullbackAbIso_inv x (𝟙 P) F
    (Scheme.Etale.mk (𝟙 (Spec (.of R)))) vT
  let B := ((smallEtaleAdjunctionAb x).unit.app F).hom.app
    (op (Scheme.Etale.mk (𝟙 (Spec (.of R)))))
  have hw := ΦP.toPresheafFiber_w ℓ vP G.obj
  have key : (B ≫ G.obj.map ℓ.op) ≫ ΦP.toPresheafFiber _ vP G.obj =
      ΦT.toPresheafFiber _ vT F.obj ≫ (smallEtaleStalkPullbackAbIso x (𝟙 P)).inv.app F :=
    (Category.assoc B _ _).trans ((congrArg (B ≫ ·) (hw.trans (congrArg
      (fun v => ΦP.toPresheafFiber _ v G.obj) hv))).trans hgerm.symm)
  have hBC : IsIso (B ≫ G.obj.map ℓ.op) := by
    rw [← isIso_comp_right_iff _ (ΦP.toPresheafFiber _ vP G.obj), key]
    exact IsIso.comp_isIso' hgT
      (inferInstanceAs (IsIso (((smallEtaleStalkPullbackAbIso x (𝟙 P)).app F).inv)))
  show IsIso
    ((Sheaf.ΓNatIsoSheafSections (smallEtaleTopology (Spec (.of R))) Ab.{u + 1} hTt).hom.app F ≫
      (B ≫ G.obj.map ℓ.op) ≫
        (Sheaf.ΓNatIsoSheafSections (smallEtaleTopology P) Ab.{u + 1} hPt).inv.app G)
  infer_instance

include hx in
/-- **Restriction of derived sections to a geometric point over the closed point of a strictly
henselian local scheme is an isomorphism.** For `R` strictly henselian local, `x : Spec Ω ⟶ Spec R`
over the closed point and every object `N` of the unbounded derived category of abelian sheaves
on the small étale site of `Spec R`, the canonical map `RΓ(Spec R, N) ⟶ RΓ(Spec Ω, x⁻¹N)` is an
isomorphism. -/
theorem isIso_smallEtaleDerivedGlobalSectionsRestriction_of_strictlyHenselian
    (N : smallEtaleDerivedCategory (Spec (.of R))) :
    IsIso ((smallEtaleDerivedGlobalSectionsRestriction x).app N) := by
  have : ∀ F, IsIso ((smallEtaleGlobalSectionsRestrictionAb x).app F) :=
    isIso_smallEtaleGlobalSectionsRestrictionAb_of_strictlyHenselian x hx
  have : IsIso (smallEtaleGlobalSectionsRestrictionAb x) := NatIso.isIso_of_isIso_app _
  have : (Sheaf.Γ (smallEtaleTopology (Spec (.of Ω))) Ab.{u + 1}).IsEquivalence :=
    isEquivalence_globalSections_of_isSepClosed Ω Ab.{u + 1}
  have : PreservesFiniteColimits (Sheaf.Γ (smallEtaleTopology (Spec (.of R))) Ab.{u + 1}) :=
    preservesFiniteColimits_of_natIso (asIso (smallEtaleGlobalSectionsRestrictionAb x)).symm
  have := Localization.essSurj DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf (smallEtaleTopology (Spec (.of R))) Ab.{u + 1}) (.up ℤ))
  rw [← NatTrans.isIso_app_iff_of_iso _ (DerivedCategory.Qh.objObjPreimageIso N)]
  obtain ⟨M⟩ := DerivedCategory.Qh.objPreimage N
  have hfac := smallEtaleDerivedGlobalSectionsRestriction_fac_app x
    ((HomotopyCategory.quotient _ (.up ℤ)).obj M)
  have hT := Stacks.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact
    (Sheaf.Γ (smallEtaleTopology (Spec (.of R))) Ab.{u + 1}) M
  have hP := Stacks.Homology.DerivedSquare.isIso_totalRightDerivedUnit_app_of_exact
    (Sheaf.Γ (smallEtaleTopology (Spec (.of Ω))) Ab.{u + 1})
    (((smallEtalePullbackAb x).mapHomologicalComplex (.up ℤ)).obj M)
  have hc : IsIso ((smallEtaleDerivedGlobalSectionsUnit (Spec (.of R))).app
        ((HomotopyCategory.quotient _ (.up ℤ)).obj M) ≫
      (smallEtaleDerivedGlobalSectionsRestriction x).app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (.up ℤ)).obj M))) := by
    rw [hfac]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' hP inferInstance)
  have hT' : IsIso ((smallEtaleDerivedGlobalSectionsUnit (Spec (.of R))).app
      ((HomotopyCategory.quotient _ (.up ℤ)).obj M)) := hT
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hT' hc


variable {Y X' : Scheme.{u}} (p : Y ⟶ Spec (.of R)) (i : X' ⟶ Y) (q : X' ⟶ Spec (.of Ω))
  (w : i ≫ p = q ≫ x)

private theorem isIso_map_etaleAbelianDerivedAdjunction_unit_app_iff {Z T : Scheme.{u}}
    (c : T ⟶ Z) (N : smallEtaleDerivedCategory Z) {E : Type*} [Category E]
    (F : smallEtaleDerivedCategory Z ⥤ E) :
    IsIso (F.map ((etaleAbelianDerivedAdjunction.{u, 0} c).unit.app N)) ↔
      IsIso (F.map ((smallEtaleDerivedAdjunctionAb c).unit.app N)) := by
  let D₂ : etaleAbelianDerivedInverseImage.{u, 0} c ⊣ smallEtaleDerivedPushforwardAb c :=
    etaleAbelianDerivedAdjunction.{u, 0} c
  have hu := Adjunction.unit_leftAdjointUniq_hom_app (smallEtaleDerivedAdjunctionAb c) D₂ N
  have h : F.map (D₂.unit.app N) = F.map ((smallEtaleDerivedAdjunctionAb c).unit.app N) ≫
      F.map ((smallEtaleDerivedPushforwardAb c).map
        ((Adjunction.leftAdjointUniq (smallEtaleDerivedAdjunctionAb c) D₂).hom.app N)) := by
    rw [← Functor.map_comp, hu]
  change IsIso (F.map (D₂.unit.app N)) ↔ _
  rw [h, isIso_comp_right_iff]

include hx in
/-- **Restriction of derived sections to the closed geometric fibre over a strictly henselian
base, from base change.** For a commutative square `i ≫ p = q ≫ x` with `x` a geometric point
over the closed point of the spectrum of a strictly henselian local ring, and an object `M` of
`D(Y_étale)` at which the base change map `x⁻¹Rp_*M ⟶ Rq_*i⁻¹M` is invertible, restriction of
derived sections `RΓ(Y, M) ⟶ RΓ(X', i⁻¹M)` is an isomorphism. -/
theorem isIso_smallEtaleDerivedGlobalSectionsRestriction_of_isIso_baseChange
    (M : smallEtaleDerivedCategory Y)
    (hBC : IsIso ((etaleAbelianDerivedBaseChange.{u, 0} p x i q w).app M)) :
    IsIso ((smallEtaleDerivedGlobalSectionsRestriction i).app M) := by
  rw [smallEtaleDerivedGlobalSectionsRestriction_app]
  refine IsIso.comp_isIso' ?_ inferInstance
  rw [isIso_smallEtaleDerivedGlobalSections_map_iff p]
  -- derived sections over `Spec R` of the unit for `x`, at `Rp_* M`
  have hx₁ := isIso_map_etaleAbelianDerivedAdjunction_unit_app x
    ((smallEtaleDerivedPushforwardAb p).obj M)
    (isIso_smallEtaleDerivedGlobalSectionsRestriction_of_strictlyHenselian x hx _)
  -- the horizontal mate
  have hm := etaleAbelianDerivedAdjunction_unit_app_comp_map_etaleAbelianDerivedBaseChange.{u, 0}
    p x i q w (i ≫ p) rfl w M
  have h₄ := (congrArg (fun φ => IsIso ((smallEtaleDerivedGlobalSections (Spec (.of R))).map φ))
    hm).mp (by rw [Functor.map_comp]; exact IsIso.comp_isIso' hx₁ inferInstance)
  simp only [Functor.map_comp] at h₄
  have hDE : IsIso ((smallEtaleDerivedGlobalSections (Spec (.of R))).map
      ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} i p (i ≫ p) rfl).inv.app
        ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M)) ≫
      (smallEtaleDerivedGlobalSections (Spec (.of R))).map
        ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} q x (i ≫ p) w).hom.app
          ((etaleAbelianDerivedInverseImage.{u, 0} i).obj M))) :=
    IsIso.comp_isIso' (Functor.map_isIso _ _) (Functor.map_isIso _ _)
  have h₂ := (@isIso_comp_right_iff _ _ _ _ _ _ _ hDE).mp h₄
  exact (isIso_map_etaleAbelianDerivedAdjunction_unit_app_iff i M
    (smallEtaleDerivedPushforwardAb p ⋙ smallEtaleDerivedGlobalSections (Spec (.of R)))).mp h₂

include hx in
/-- **Restriction of derived sections to the closed geometric fibre over a strictly henselian
base, when cohomology commutes with base change.** For a cartesian square
```
X' --i--> Y
|q        |p
v         v
Spec Ω -x-> Spec R
```
with `R` strictly henselian local and `x` a geometric point over the closed point, if cohomology
commutes with base change for `p`, then for every bounded below object `M` of `D(Y_étale)` with
torsion cohomology sheaves restriction of derived sections `RΓ(Y, M) ⟶ RΓ(X', i⁻¹M)` is an
isomorphism.

The base change map is invertible at `M` (Tag 0DDE,
`Stacks.EtaleCohomology.isIso_etaleAbelianDerivedBaseChange_of_cohomologyCommutesWithBaseChange`),
so this is
`Stacks.EtaleCohomology.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_isIso_baseChange`.
With the proper base change theorem (Tag 095T) the hypothesis holds for every proper `p`. -/
theorem isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange
    (hp : CohomologyCommutesWithBaseChange.{u, 0} p) (sq : IsPullback i q p x)
    (M : smallEtaleDerivedCategory Y) (m : ℤ) (hM : M.IsGE m)
    (hMt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} (smallEtaleTopology Y) M) :
    IsIso ((smallEtaleDerivedGlobalSectionsRestriction i).app M) :=
  isIso_smallEtaleDerivedGlobalSectionsRestriction_of_isIso_baseChange x hx p i q sq.w M
    (isIso_etaleAbelianDerivedBaseChange_of_cohomologyCommutesWithBaseChange hp sq M m hM hMt)


end VanishingCycles
end ChowlaDraft

end
