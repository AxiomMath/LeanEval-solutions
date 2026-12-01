module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.HenselizationIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Gluing étale local rings and strict henselizations at geometric points

For a geometric point `s` of a scheme `Y` lying over `q`, we relate the ordinary local ring
`𝒪_{Y,q}` to the étale local ring (the stalk of the structure sheaf on the big étale site, i.e.
the strict henselization, Stacks 04HW) via `stalkLam`, and the residue field at `q` to that of
the geometric point via `resIota`.  When the residue field at `q` is separably closed, étale
local rings (hence strict henselizations) at two geometric points over `q` are isomorphic,
compatibly with the maps from `𝒪_{Y,q}` and with the maps induced by a morphism `f : X ⟶ S`.
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

open CategoryTheory IsLocalRing AlgebraicGeometry

universe u

attribute [local instance] structureSheafStalkToGeometricField_isLocalHom

section Glue

variable (B : BigEtaleSite.{u}) {Y : Scheme.{u}} (hY : B.Contains Y) (s : GeometricPoint Y)
  (q : Y) (h : s.hom (IsLocalRing.closedPoint s.residueField) = q)

include h in
/-- The map from the ordinary local ring at `q` to the étale local ring at a geometric point
lying over `q`. -/
noncomputable def stalkLam : ↥(Y.presheaf.stalk q) →+* ↥(etaleLocalRing B Y hY s) := by
  subst h; exact structureSheafStalkFromLocalRing B Y hY s

include h in
/-- The embedding of the residue field at `q` into the residue field of a geometric point
over `q`. -/
noncomputable def resIota : ResidueField ↥(Y.presheaf.stalk q) →+* s.residueField := by
  subst h; exact algebraMap _ _

/-- The canonical map from the strict henselization to `Y` is `Spec` of `stalkLam` followed by
`Y.fromSpecStalk q`. -/
theorem toBase_eq_stalkLam :
    strictHenselizationToBase B Y hY s =
      Spec.map (CommRingCat.ofHom (stalkLam B hY s q h)) ≫ Y.fromSpecStalk q := by
  subst h; rfl

/-- The étale local ring is an ind-étale algebra over the ordinary local ring at `q` via
`stalkLam` (Stacks 04GN, 04HX). -/
theorem indEtale_stalkLam :
    letI := (stalkLam B hY s q h).toAlgebra
    (CommAlgCat.etale.{u} ↥(Y.presheaf.stalk q)).ind.{u}
      (CommAlgCat.of ↥(Y.presheaf.stalk q) ↥(etaleLocalRing B Y hY s)) := by
  subst h
  exact StacksDraft.indEtale_iff.mp (indEtale_etaleLocalRing B Y hY s)

/-- Evaluating `stalkLam a` at the geometric point is the image of the residue of `a` under
`resIota`. -/
theorem toGeometricField_stalkLam (a : ↥(Y.presheaf.stalk q)) :
    structureSheafStalkToGeometricField B Y hY s (stalkLam B hY s q h a) =
      resIota s q h (residue _ a) := by
  subst h
  have := ConcreteCategory.congr_hom (ofHom_toGeometricField_comp_fromLocalRing B Y hY s) a
  refine this.trans ?_
  exact congrArg (fun φ : _ ⟶ CommRingCat.of s.residueField => φ a)
    (Scheme.residue_descResidueField (f := Scheme.stalkClosedPointTo s.hom)).symm

/-- An element of the residue field of the geometric point lies in the image of the residue field
of the étale local ring iff it is separable over the residue field at `q`. -/
theorem mem_range_iff_stalkLam (c : s.residueField) :
    letI := (resIota s q h).toAlgebra
    c ∈ Set.range (etaleResidueFieldToGeometricField B Y hY s) ↔
      c ∈ separableClosure (ResidueField ↥(Y.presheaf.stalk q)) s.residueField := by
  subst h
  exact mem_range_etaleResidueFieldToGeometricField_iff B Y hY s c


/-- **Étale local rings at two geometric points over the same point `q` are isomorphic** over the
local ring at `q`, provided their residue-field data match: `j_i : K → Ω_i` are field embeddings
of a common field receiving the stalk at `q` through `ρ`, such that the image of the residue
field of the étale local ring is the same subfield of `K` for both points. -/
theorem exists_etaleLocalRing_equiv (s₁ s₂ : GeometricPoint Y) (q : Y)
    (h₁ : s₁.hom (closedPoint s₁.residueField) = q)
    (h₂ : s₂.hom (closedPoint s₂.residueField) = q)
    {K : Type u} [Field K] (ρ : ↥(Y.presheaf.stalk q) →+* K) (j₁ : K →+* s₁.residueField)
    (j₂ : K →+* s₂.residueField)
    (hρ₁ : ∀ a, structureSheafStalkToGeometricField B Y hY s₁ (stalkLam B hY s₁ q h₁ a) =
      j₁ (ρ a))
    (hρ₂ : ∀ a, structureSheafStalkToGeometricField B Y hY s₂ (stalkLam B hY s₂ q h₂ a) =
      j₂ (ρ a))
    (hr₁ : ∀ c, etaleResidueFieldToGeometricField B Y hY s₁ c ∈ j₁.range)
    (hr₂ : ∀ c, etaleResidueFieldToGeometricField B Y hY s₂ c ∈ j₂.range)
    (hP : ∀ k, j₁ k ∈ (etaleResidueFieldToGeometricField B Y hY s₁).range ↔
      j₂ k ∈ (etaleResidueFieldToGeometricField B Y hY s₂).range) :
    ∃ g : ↥(etaleLocalRing B Y hY s₁) ≃+* ↥(etaleLocalRing B Y hY s₂),
      (∀ a, g (stalkLam B hY s₁ q h₁ a) = stalkLam B hY s₂ q h₂ a) ∧
      ∀ r k, j₁ k = structureSheafStalkToGeometricField B Y hY s₁ r →
        j₂ k = structureSheafStalkToGeometricField B Y hY s₂ (g r) := by
  letI := (stalkLam B hY s₁ q h₁).toAlgebra
  letI := (stalkLam B hY s₂ q h₂).toAlgebra
  haveI := etaleLocalRing_strictHenselian B Y hY s₁
  haveI := etaleLocalRing_strictHenselian B Y hY s₂
  obtain ⟨g, hg1, hg2⟩ := exists_ringEquiv_of_embeddings (indEtale_stalkLam B hY s₁ q h₁)
    (indEtale_stalkLam B hY s₂ q h₂) (etaleResidueFieldToGeometricField B Y hY s₁)
    (etaleResidueFieldToGeometricField B Y hY s₂) j₁ j₂ ρ hr₁ hr₂ hP
    (fun b => by
      rw [etaleResidueFieldToGeometricField_residue]; exact hρ₁ b)
    (fun b => by
      rw [etaleResidueFieldToGeometricField_residue]; exact hρ₂ b)
  refine ⟨g, hg1, fun r k hk => ?_⟩
  have := hg2 r k (by rw [etaleResidueFieldToGeometricField_residue]; exact hk)
  rwa [etaleResidueFieldToGeometricField_residue] at this


/-- An element of a field `Ω` separable over a subfield image of a field `F` through a separably
closed `K` lies in the image of `K`. -/
theorem mem_range_of_mem_separableClosure {F K Ω : Type u} [Field F] [Field K] [Field Ω]
    [IsSepClosed K] (ρ : F →+* K) (ι : K →+* Ω) (c : Ω)
    (hc : letI := (ι.comp ρ).toAlgebra; c ∈ separableClosure F Ω) : c ∈ ι.range := by
  letI := ρ.toAlgebra
  letI := ι.toAlgebra
  letI := (ι.comp ρ).toAlgebra
  haveI : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : c ∈ separableClosure K Ω := separableClosure.le_restrictScalars F K Ω hc
  haveI : Algebra.IsSeparable K (separableClosure K Ω) := inferInstance
  obtain ⟨a, ha⟩ := IsSepClosed.algebraMap_surjective K (separableClosure K Ω) ⟨c, h1⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- The image of `k : K` in `Ω` is separable over `F` iff `k` is. -/
theorem map_mem_separableClosure_iff {F K Ω : Type u} [Field F] [Field K] [Field Ω]
    (ρ : F →+* K) (ι : K →+* Ω) (k : K) :
    (letI := (ι.comp ρ).toAlgebra; ι k ∈ separableClosure F Ω) ↔
      (letI := ρ.toAlgebra; IsSeparable F k) := by
  letI := ρ.toAlgebra
  letI := ι.toAlgebra
  letI := (ι.comp ρ).toAlgebra
  haveI : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [mem_separableClosure_iff]
  exact ⟨fun h => (isSeparable_map_iff (IsScalarTower.toAlgHom F K Ω) ι.injective).1 h,
    fun h => (isSeparable_map_iff (IsScalarTower.toAlgHom F K Ω) ι.injective).2 h⟩

/-- For a separably closed residue field `K`, the image in `Ω` of `K` contains
the residue field of the étale local ring. -/
theorem etaleResidueField_mem_range [IsSepClosed (ResidueField ↥(Y.presheaf.stalk q))]
    (c : (ResidueField ↥(etaleLocalRing B Y hY s))) :
    etaleResidueFieldToGeometricField B Y hY s c ∈ (resIota s q h).range := by
  refine mem_range_of_mem_separableClosure (RingHom.id (ResidueField ↥(Y.presheaf.stalk q))) (resIota s q h) _ ?_
  have := (mem_range_iff_stalkLam B hY s q h _).1 ⟨c, rfl⟩
  simpa using this

/-- For a separably closed residue field at `q`, the image of `resIota` lies in the image of the
residue field of the étale local ring (converse of `etaleResidueField_mem_range`). -/
theorem mem_range_etaleResidueField_of_resIota [IsSepClosed (ResidueField ↥(Y.presheaf.stalk q))]
    (k : ResidueField ↥(Y.presheaf.stalk q)) :
    resIota s q h k ∈ (etaleResidueFieldToGeometricField B Y hY s).range := by
  refine (mem_range_iff_stalkLam B hY s q h _).2 ?_
  exact (map_mem_separableClosure_iff (RingHom.id (ResidueField ↥(Y.presheaf.stalk q))) (resIota s q h) k).2
    (by letI := (RingHom.id (ResidueField ↥(Y.presheaf.stalk q))).toAlgebra; exact isSeparable_algebraMap (F := ResidueField ↥(Y.presheaf.stalk q)) k)


section Map

variable {X S : Scheme.{u}} (f : X ⟶ S) (hX : B.Contains X) (hS : B.Contains S)
  (x : GeometricPoint X) (p : X) (hx : x.hom (closedPoint x.residueField) = p)
  (hfx : (x.map f).hom (closedPoint (x.map f).residueField) = f p)

/-- Evaluation at a geometric point of the germ of a function on the target of `f` equals
evaluation of its pullback to the residue field at `p`. -/
theorem toGeometricField_stalkLam_map (a : ↥(S.presheaf.stalk (f p))) :
    structureSheafStalkToGeometricField B S hS (x.map f) (stalkLam B hS (x.map f) (f p) hfx a) =
      resIota x p hx (ResidueField.map (f.stalkMap p).hom (residue _ a)) := by
  subst hx
  rw [toGeometricField_stalkLam]
  have := ConcreteCategory.congr_hom (Scheme.descResidueField_stalkClosedPointTo_comp f x.hom)
    (residue _ a)
  exact this

/-- The map `stalkLam` is compatible with `etaleLocalRingHom`. -/
theorem etaleLocalRingHom_stalkLam (a : ↥(S.presheaf.stalk (f p))) :
    etaleLocalRingHom B hX hS f x (stalkLam B hS (x.map f) (f p) hfx a) =
      stalkLam B hX x p hx (f.stalkMap p a) := by
  subst hx
  exact congrArg (fun k : _ →+* _ => k a) (etaleLocalRingHom_comp_fromLocalRing B hX hS f x)

end Map

section MapAux

variable {X S : Scheme.{u}} (f : X ⟶ S) (hS : B.Contains S) (x : GeometricPoint X) (p : X)
  (hx : x.hom (closedPoint x.residueField) = p)
  (hfx : (x.map f).hom (closedPoint (x.map f).residueField) = f p)

include B hS in
/-- Functoriality of `resIota`: for `f : X ⟶ S` it factors through the induced map of residue
fields at `p` and `f p`. -/
theorem resIota_map :
    resIota (x.map f) (f p) hfx =
      (resIota x p hx).comp (ResidueField.map (f.stalkMap p).hom) := by
  refine RingHom.ext fun c => ?_
  obtain ⟨a, rfl⟩ := residue_surjective c
  have h1 := toGeometricField_stalkLam B hS (x.map f) (f p) hfx a
  have h2 := toGeometricField_stalkLam_map B f hS x p hx hfx a
  exact h1.symm.trans h2

include hfx in
/-- The image under `resIota` of an element `k` of the residue field at `p` lies in the residue
field of the étale local ring of the target iff `k` is separable over the residue field at
`f p`. -/
theorem resIota_mem_range_iff (k : ResidueField ↥(X.presheaf.stalk p)) :
    resIota x p hx k ∈ (etaleResidueFieldToGeometricField B S hS (x.map f)).range ↔
      letI := (ResidueField.map (f.stalkMap p).hom).toAlgebra; IsSeparable (ResidueField ↥(S.presheaf.stalk (f p))) k := by
  rw [← map_mem_separableClosure_iff (ResidueField.map (f.stalkMap p).hom) (resIota x p hx) k,
    ← resIota_map B f hS x p hx hfx]
  exact mem_range_iff_stalkLam B hS (x.map f) (f p) hfx _

end MapAux

section Main

variable {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S)
  (x x' : GeometricPoint X) (p : X)
  (hx : x.hom (closedPoint x.residueField) = p) (hx' : x'.hom (closedPoint x'.residueField) = p)

/-- The pushforward geometric point `x.map f` has closed point sent to `f p`. -/
theorem map_closedPoint_eq (x : GeometricPoint X) (hx : x.hom (closedPoint x.residueField) = p) :
    (x.map f).hom (closedPoint (x.map f).residueField) = f p := by
  rw [← hx]; rfl

/-- **Étale local rings at two geometric points over the same point with separably closed residue
field are isomorphic**, compatibly with the maps from the local ring at the point and with the
maps induced by a morphism `f`. -/
theorem exists_etaleLocalRing_equiv_of_sepClosed
    [IsSepClosed (ResidueField ↥(X.presheaf.stalk p))] :
    ∃ (gX : ↥(etaleLocalRing B X hX x) ≃+* ↥(etaleLocalRing B X hX x'))
      (gS : ↥(etaleLocalRing B S hS (x.map f)) ≃+* ↥(etaleLocalRing B S hS (x'.map f))),
      (∀ a, gX (stalkLam B hX x p hx a) = stalkLam B hX x' p hx' a) ∧
      (∀ a, gS (stalkLam B hS (x.map f) (f p) (map_closedPoint_eq f p x hx) a) =
        stalkLam B hS (x'.map f) (f p) (map_closedPoint_eq f p x' hx') a) ∧
      ∀ r, etaleLocalRingHom B hX hS f x' (gS r) = gX (etaleLocalRingHom B hX hS f x r) := by
  have hfx := map_closedPoint_eq f p x hx
  have hfx' := map_closedPoint_eq f p x' hx'
  obtain ⟨gX, hgX1, hgX2⟩ := exists_etaleLocalRing_equiv B hX x x' p hx hx' (residue _)
    (resIota x p hx) (resIota x' p hx')
    (fun a => toGeometricField_stalkLam B hX x p hx a)
    (fun a => toGeometricField_stalkLam B hX x' p hx' a)
    (fun c => etaleResidueField_mem_range B hX x p hx c)
    (fun c => etaleResidueField_mem_range B hX x' p hx' c)
    (fun k => ⟨fun _ => mem_range_etaleResidueField_of_resIota B hX x' p hx' k,
      fun _ => mem_range_etaleResidueField_of_resIota B hX x p hx k⟩)
  have hrS : ∀ (y : GeometricPoint X) (hy : y.hom (closedPoint y.residueField) = p)
      (hfy : (y.map f).hom (closedPoint (y.map f).residueField) = f p) (c),
      etaleResidueFieldToGeometricField B S hS (y.map f) c ∈ (resIota y p hy).range := by
    intro y hy hfy c
    refine mem_range_of_mem_separableClosure (ResidueField.map (f.stalkMap p).hom)
      (resIota y p hy) _ ?_
    have := (mem_range_iff_stalkLam B hS (y.map f) (f p) hfy _).1 ⟨c, rfl⟩
    rwa [resIota_map B f hS y p hy hfy] at this
  obtain ⟨gS, hgS1, hgS2⟩ := exists_etaleLocalRing_equiv B hS (x.map f) (x'.map f) (f p) hfx hfx'
    ((ResidueField.map (f.stalkMap p).hom).comp (residue _)) (resIota x p hx) (resIota x' p hx')
    (fun a => toGeometricField_stalkLam_map B f hS x p hx hfx a)
    (fun a => toGeometricField_stalkLam_map B f hS x' p hx' hfx' a)
    (hrS x hx hfx) (hrS x' hx' hfx')
    (fun k => (resIota_mem_range_iff B f hS x p hx hfx k).trans
      (resIota_mem_range_iff B f hS x' p hx' hfx' k).symm)
  refine ⟨gX, gS, hgX1, hgS1, fun r => ?_⟩
  letI : Algebra ↥(S.presheaf.stalk (f p)) ↥(etaleLocalRing B S hS (x.map f)) :=
    (stalkLam B hS (x.map f) (f p) hfx).toAlgebra
  letI : Algebra ↥(S.presheaf.stalk (f p)) ↥(etaleLocalRing B X hX x') :=
    ((stalkLam B hX x' p hx').comp (f.stalkMap p).hom).toAlgebra
  haveI := etaleLocalRing_strictHenselian B X hX x'
  refine congrArg (fun m : ↥(etaleLocalRing B S hS (x.map f)) →+* ↥(etaleLocalRing B X hX x') =>
    m r) (ringHom_eq_of_residue_eq (indEtale_stalkLam B hS (x.map f) (f p) hfx)
    ((etaleLocalRingHom B hX hS f x').comp gS.toRingHom)
    (gX.toRingHom.comp (etaleLocalRingHom B hX hS f x)) ?_ ?_ ?_)
  · intro b
    show etaleLocalRingHom B hX hS f x' (gS (stalkLam B hS (x.map f) (f p) hfx b)) = _
    rw [hgS1, etaleLocalRingHom_stalkLam B f hX hS x' p hx' hfx']
    rfl
  · intro b
    show gX (etaleLocalRingHom B hX hS f x (stalkLam B hS (x.map f) (f p) hfx b)) = _
    rw [etaleLocalRingHom_stalkLam B f hX hS x p hx hfx, hgX1]
    rfl
  · refine RingHom.ext fun r => ?_
    refine etaleResidueFieldToGeometricField_injective B X hX x' ?_
    show etaleResidueFieldToGeometricField B X hX x'
        (residue _ (etaleLocalRingHom B hX hS f x' (gS r))) =
      etaleResidueFieldToGeometricField B X hX x' (residue _ (gX (etaleLocalRingHom B hX hS f x r)))
    rw [etaleResidueFieldToGeometricField_residue, etaleResidueFieldToGeometricField_residue]
    have e1 : ∀ (y : GeometricPoint X) (t),
        structureSheafStalkToGeometricField B X hX y (etaleLocalRingHom B hX hS f y t) =
          structureSheafStalkToGeometricField B S hS (y.map f) t := fun y t =>
      congrArg (fun m : _ →+* _ => m t) (toGeometricField_comp_etaleLocalRingHom B hX hS f y)
    obtain ⟨k, hk⟩ := hrS x hx hfx (residue _ r)
    rw [etaleResidueFieldToGeometricField_residue] at hk
    have h1 := hgS2 r k hk
    have h2 := hgX2 (etaleLocalRingHom B hX hS f x r) k (by rw [e1]; exact hk)
    rw [e1, h1.symm, h2]

end Main

/-- Composition of `Spec.map` of ring homomorphisms. -/
theorem specMap_ofHom_comp {R R' T : Type u} [CommRing R] [CommRing R'] [CommRing T]
    (g : R →+* R') (l : T →+* R) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom l) =
      Spec.map (CommRingCat.ofHom (g.comp l)) := by
  rw [← Spec.map_comp]; rfl

/-- The isomorphism of spectra induced by a ring isomorphism. -/
noncomputable def specIsoOfRingEquiv {R R' : Type u} [CommRing R] [CommRing R'] (g : R ≃+* R') :
    Spec (CommRingCat.of R') ≅ Spec (CommRingCat.of R) where
  hom := Spec.map (CommRingCat.ofHom g.toRingHom)
  inv := Spec.map (CommRingCat.ofHom g.symm.toRingHom)
  hom_inv_id := by
    rw [specMap_ofHom_comp, ← Spec.map_id]
    congr 2; ext r; simp
  inv_hom_id := by
    rw [specMap_ofHom_comp, ← Spec.map_id]
    congr 2; ext r; simp

/-- **Strict henselizations at two geometric points over the same point with separably closed
residue field are canonically isomorphic**, compatibly with the maps to `X`, `S` and with the
canonical square. -/
theorem exists_strictHenselization_iso_of_sepClosed' {X S : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) (x x' : GeometricPoint X) (p : X)
    (hx : x.hom default = p) (hx' : x'.hom default = p)
    (hp : IsSepClosed (ResidueField ↥(X.presheaf.stalk p))) :
    ∃ (φX : strictHenselization B X hX x' ≅ strictHenselization B X hX x)
      (φS : strictHenselization B S hS (x'.map f) ≅ strictHenselization B S hS (x.map f)),
      φX.hom ≫ strictHenselizationToBase B X hX x = strictHenselizationToBase B X hX x' ∧
      φS.hom ≫ strictHenselizationToBase B S hS (x.map f) =
        strictHenselizationToBase B S hS (x'.map f) ∧
      strictHenselizationSquareMap B hX hS f x' ≫ φS.hom =
        φX.hom ≫ strictHenselizationSquareMap B hX hS f x := by
  have hx0 : x.hom (closedPoint x.residueField) = p := by
    exact (congrArg x.hom (Subsingleton.elim _ _)).trans hx
  have hx0' : x'.hom (closedPoint x'.residueField) = p := by
    exact (congrArg x'.hom (Subsingleton.elim _ _)).trans hx'
  haveI := hp
  obtain ⟨gX, gS, h1, h2, h3⟩ := exists_etaleLocalRing_equiv_of_sepClosed B hX hS f x x' p hx0 hx0'
  refine ⟨specIsoOfRingEquiv gX, specIsoOfRingEquiv gS, ?_, ?_, ?_⟩
  · show Spec.map (CommRingCat.ofHom gX.toRingHom) ≫ _ = _
    rw [toBase_eq_stalkLam B hX x p hx0, toBase_eq_stalkLam B hX x' p hx0', ← Category.assoc,
      specMap_ofHom_comp]
    congr 3
    exact RingHom.ext h1
  · show Spec.map (CommRingCat.ofHom gS.toRingHom) ≫ _ = _
    rw [toBase_eq_stalkLam B hS (x.map f) (f p) (map_closedPoint_eq f p x hx0),
      toBase_eq_stalkLam B hS (x'.map f) (f p) (map_closedPoint_eq f p x' hx0'), ← Category.assoc,
      specMap_ofHom_comp]
    congr 3
    exact RingHom.ext h2
  · show Spec.map _ ≫ Spec.map (CommRingCat.ofHom gS.toRingHom) =
      Spec.map (CommRingCat.ofHom gX.toRingHom) ≫ Spec.map _
    rw [specMap_ofHom_comp, specMap_ofHom_comp]
    exact congrArg (fun m : _ →+* _ => Spec.map (CommRingCat.ofHom m)) (RingHom.ext h3)
end Glue

end LocalModel
end ChowlaDraft
