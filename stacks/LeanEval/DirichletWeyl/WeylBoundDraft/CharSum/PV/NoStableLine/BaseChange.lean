module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.CrossTermData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Conjugates
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeRange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.ClosedPointFiniteResidueField
public import Mathlib.FieldTheory.Finite.GaloisField
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeFibreScheme
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeDeck

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Base change of a curve over `𝔽_p` to `𝔽_{p²}` (leaves for `exists_baseChange_two`)

Geometric inputs (sorried leaves, each with its own task) about `U' = U ×_{𝔽_p} 𝔽_{p²}`:
existence, closed points and their fibres, Frobenius cosets, and the position of the image of
`π₁(U')` relative to the index-two subgroup `H`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

/-- `U'` with `g` is the base change `U ×_{𝔽_p} 𝔽_{p²}`. -/
abbrev IsBC {p : ℕ} [Fact p.Prime] {U U' : Scheme.{0}} (f : U ⟶ Spec (.of (ZMod p)))
    (g : U' ⟶ U) (f' : U' ⟶ Spec (.of (GaloisField p 2))) : Prop :=
  IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f]
  {U' : Scheme.{0}} [ConnectedSpace U'] {f' : U' ⟶ Spec (.of (GaloisField p 2))}
  [LocallyOfFiniteType f'] (g : U' ⟶ U)

/-- Connectedness of the geometric fibre is invariant under change of algebraic closure of the
base field: the geometric fibre of `U_{𝔽_{p²}} → 𝔽_{p²}` is that of `U → 𝔽_p`. -/
theorem connected_geomFibre_baseChange {U U' : Scheme.{0}}
    (f : U ⟶ Spec (.of (ZMod p))) (g : U' ⟶ U) (f' : U' ⟶ Spec (.of (GaloisField p 2)))
    (hg : IsBC f g f')
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))] :
    ConnectedSpace ↥(Limits.pullback f' (Spec.map (CommRingCat.ofHom
        (algebraMap (GaloisField p 2) (AlgebraicClosure (GaloisField p 2)))))) := by
  set K := AlgebraicClosure (GaloisField p 2)
  let ι : GaloisField p 2 →+* K := algebraMap _ _
  let κ : K ≃ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosure.equiv (ZMod p) K _
  let κ' : AlgebraicClosure (ZMod p) →+* K := κ.symm.toRingEquiv.toRingHom
  have h1 : IsPullback (Limits.pullback.fst f' (Spec.map (CommRingCat.ofHom ι)) ≫ g)
      (Limits.pullback.snd f' (Spec.map (CommRingCat.ofHom ι))) f
      (Spec.map (CommRingCat.ofHom ι) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))) :=
    (IsPullback.of_hasPullback f' (Spec.map (CommRingCat.ofHom ι))).paste_horiz hg
  have h2 : IsPullback (Limits.pullback.fst f' (Spec.map (CommRingCat.ofHom ι)) ≫ g)
      (Limits.pullback.snd f' (Spec.map (CommRingCat.ofHom ι)) ≫
        Spec.map (CommRingCat.ofHom κ')) f
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
    haveI : IsIso (CommRingCat.ofHom κ.toRingEquiv.toRingHom) :=
      (RingEquiv.toCommRingCatIso κ.toRingEquiv).isIso_hom
    haveI : IsIso (Spec.map (CommRingCat.ofHom κ.toRingEquiv.toRingHom)) := inferInstance
    refine h1.of_iso' (Iso.refl _) (Iso.refl _)
      (asIso (Spec.map (CommRingCat.ofHom κ.toRingEquiv.toRingHom))) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp only [Iso.refl_hom, Category.id_comp, asIso_hom, Category.assoc]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have : κ'.comp κ.toRingEquiv.toRingHom = RingHom.id _ := by ext x; simp [κ']
      rw [show CommRingCat.ofHom (κ'.comp κ.toRingEquiv.toRingHom) = 𝟙 _ from by
        rw [this]; rfl, Spec.map_id]
      rfl
    · simp
    · simp only [asIso_hom, Iso.refl_hom, Category.comp_id, Category.assoc]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext x
      exact (congrArg κ (IsScalarTower.algebraMap_apply (ZMod p) (GaloisField p 2) K x).symm).trans
        (κ.commutes x)
  exact (Scheme.homeoOfIso (h2.isoPullback)).connectedSpace_iff.2 inferInstance

/-- **(leaf, existence)** The base change `U' = U_{𝔽_{p²}}` with a lift `x'` of the geometric
point `x` (so `x'.map g = x`), satisfying all hypotheses of the `m = 1` theory. -/
theorem exists_baseChangeCurve [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))] (x : GeometricPoint U) :
    ∃ (U' : Scheme.{0}) (_ : ConnectedSpace U') (f' : U' ⟶ Spec (.of (GaloisField p 2)))
      (_ : LocallyOfFiniteType f') (_ : QuasiCompact f') (_ : IsSeparated f')
      (_ : SmoothOfRelativeDimension 1 f')
      (_ : ConnectedSpace ↥(Limits.pullback f' (Spec.map (CommRingCat.ofHom
        (algebraMap (GaloisField p 2) (AlgebraicClosure (GaloisField p 2))))))),
      ∃ (g : U' ⟶ U) (x' : GeometricPoint U'), x'.map g = x ∧ IsBC f g f' := by
  set ι₀ : ZMod p →+* GaloisField p 2 := algebraMap _ _
  have hBC := IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ι₀))
  haveI : LocallyOfFiniteType (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι₀))) :=
    inferInstance
  haveI : QuasiCompact (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι₀))) :=
    inferInstance
  haveI : IsSeparated (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι₀))) :=
    inferInstance
  haveI : SmoothOfRelativeDimension 1 (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι₀))) :=
    
      (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback hBC ‹_›
  haveI hfib := connected_geomFibre_baseChange f _ _ hBC
  haveI : ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom ι₀))) := by
    have : Function.Surjective (Limits.pullback.fst
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι₀)))
        (Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p 2)
          (AlgebraicClosure (GaloisField p 2)))))) := by
      haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (GaloisField p 2)
          (AlgebraicClosure (GaloisField p 2))))) := inferInstance
      exact (Surjective.surj (f := Limits.pullback.fst _ _))
    exact this.connectedSpace (Scheme.Hom.continuous _)
  refine ⟨_, inferInstance, _, inferInstance, inferInstance, inferInstance, inferInstance,
    hfib, Limits.pullback.fst _ _, ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (x.hom ≫ f)
  letI : Algebra (ZMod p) x.residueField := φ.hom.toAlgebra
  haveI : CharP x.residueField p := charP_of_injective_algebraMap (φ.hom.injective) p
  let σ : GaloisField p 2 →ₐ[ZMod p] x.residueField := IsAlgClosed.lift
  have hcomm : x.hom ≫ f = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom ι₀) := by
    rw [← hφ, ← Spec.map_comp]
    congr 1
    ext a
    exact (σ.commutes a).symm
  refine ⟨⟨x.residueField, Limits.pullback.lift x.hom
    (Spec.map (CommRingCat.ofHom σ.toRingHom)) hcomm⟩, ?_, hBC⟩
  simp only [GeometricPoint.map, Limits.pullback.lift_fst]

variable (hg : IsBC f g f')

include hg in
/-- **(leaf)** Closed points of `U'` map to closed points of `U`. -/
theorem baseChange_closed (y' : closedPoints U') : g.base y'.1 ∈ closedPoints U := by
  haveI := finite_residueField f' y'.1 y'.2
  haveI : Finite (U.residueField (g.base y'.1)) :=
    Finite.of_injective (g.residueFieldMap y'.1).hom (g.residueFieldMap y'.1).hom.injective
  exact isClosed_singleton_of_finite_residueField f _

include hg in
/-- Compatibility of the structure maps to residue fields along `g`. -/
theorem fieldToResidue_baseChange (y : U') :
    (fieldToResidue f (g.base y)) ≫ g.residueFieldMap y =
      CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)) ≫ fieldToResidue f' y := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_comp, ← fromSpecResidueField_comp_eq f,
    ← fromSpecResidueField_comp_eq f', Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    Category.assoc, hg.w]

/-- The map on closed points induced by `g`. -/
def cpMap (y' : closedPoints U') : closedPoints U := ⟨g.base y'.1, baseChange_closed f g hg y'⟩

/-- The residue degree `[κ(y') : κ(g y')]`. -/
def bcDeg {U U' : Scheme.{0}} [ConnectedSpace U] [ConnectedSpace U']
    (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f]
    {f' : U' ⟶ Spec (.of (GaloisField p 2))} [LocallyOfFiniteType f'] (g : U' ⟶ U)
    (hg : IsBC f g f') (y' : closedPoints U') : ℕ :=
  haveI := finite_residueField f' y'.1 y'.2
  haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
  residueFieldMapDegree g y'

include hg in
/-- **(leaf)** Degrees: `[κ(y') : 𝔽_p] = 2 [κ(y') : 𝔽_{p²}] = [κ(y') : κ(g y')] [κ(g y') : 𝔽_p]`. -/
theorem baseChange_deg (y' : closedPoints U') :
    2 * residueDegree f' y'.1 = residueDegree f (cpMap f g hg y').1 * bcDeg f g hg y' := by
  haveI := finite_residueField f' y'.1 y'.2
  haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
  unfold residueDegree bcDeg residueFieldMapDegree cpMap
  simp only
  letI A1 : Algebra (ZMod p) (U.residueField (g.base y'.1)) := (fieldToResidue f _).hom.toAlgebra
  letI A2 : Algebra (U.residueField (g.base y'.1)) (U'.residueField y'.1) :=
    (g.residueFieldMap y'.1).hom.toAlgebra
  letI A3 : Algebra (GaloisField p 2) (U'.residueField y'.1) := (fieldToResidue f' y'.1).hom.toAlgebra
  letI A4 : Algebra (ZMod p) (U'.residueField y'.1) :=
    ((algebraMap (U.residueField (g.base y'.1)) (U'.residueField y'.1)).comp
      (algebraMap (ZMod p) (U.residueField (g.base y'.1)))).toAlgebra
  haveI : IsScalarTower (ZMod p) (U.residueField (g.base y'.1)) (U'.residueField y'.1) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (ZMod p) (GaloisField p 2) (U'.residueField y'.1) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      have := congrArg (fun φ => φ.hom x) (fieldToResidue_baseChange f g hg y'.1)
      exact this
  haveI : Module.Finite (ZMod p) (U.residueField (g.base y'.1)) := Module.Finite.of_finite
  haveI : Module.Finite (U.residueField (g.base y'.1)) (U'.residueField y'.1) := Module.Finite.of_finite
  haveI : Module.Finite (ZMod p) (GaloisField p 2) := inferInstance
  haveI : Module.Finite (GaloisField p 2) (U'.residueField y'.1) := Module.Finite.of_finite
  haveI : Module.Free (U.residueField (g.base y'.1)) (U'.residueField y'.1) :=
    Module.Free.of_divisionRing _ _
  haveI : Module.Free (ZMod p) (U.residueField (g.base y'.1)) := Module.Free.of_divisionRing _ _
  haveI : Module.Free (ZMod p) (GaloisField p 2) := Module.Free.of_divisionRing _ _
  haveI : Module.Free (GaloisField p 2) (U'.residueField y'.1) := Module.Free.of_divisionRing _ _
  haveI : Module.Free (ZMod p) (U'.residueField y'.1) := Module.Free.of_divisionRing _ _
  have h1 := Module.finrank_mul_finrank (ZMod p) (U.residueField (g.base y'.1)) (U'.residueField y'.1)
  have h2 := Module.finrank_mul_finrank (ZMod p) (GaloisField p 2) (U'.residueField y'.1)
  rw [GaloisField.finrank p (by norm_num)] at h2
  omega

include hg in
/-- **(leaf)** The fibre of `g` over a closed point `y` of degree `d`: two points with trivial
residue extension if `d` is even (`κ(y) ⊗ 𝔽_{p²} ≅ κ(y)²`), one point with a quadratic residue
extension if `d` is odd (`κ(y) ⊗ 𝔽_{p²}` is a field). -/
theorem baseChange_fibre (y : closedPoints U) :
    ∃ s : Finset (closedPoints U'), (∀ y', y' ∈ s ↔ cpMap f g hg y' = y) ∧
      (2 ∣ residueDegree f y.1 → s.card = 2 ∧ ∀ y' ∈ s, bcDeg f g hg y' = 1) ∧
      (¬ 2 ∣ residueDegree f y.1 → s.card = 1 ∧ ∀ y' ∈ s, bcDeg f g hg y' = 2) := by
  classical
  obtain ⟨y, hyc⟩ := y
  haveI : Finite (U.residueField y) := finite_residueField f y hyc
  letI : Algebra (ZMod p) (U.residueField y) := (fieldToResidue f y).hom.toAlgebra
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := fibre_structure_aux hg (U.residueField y)
    (U.fromSpecResidueField y) y (Scheme.range_fromSpecResidueField y)
    (fromSpecResidueField_comp_eq f y)
  have hq : 1 < Nat.card (U.residueField y) := Finite.one_lt_card
  have hdeg : ∀ (y' : closedPoints U') (m : ℕ), g.base y'.1 = y →
      Nat.card (U'.residueField y'.1) = Nat.card (U.residueField y) ^ m → bcDeg f g hg y' = m := by
    intro y' m hy' hm
    subst hy'
    haveI := finite_residueField f' y'.1 y'.2
    haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
    exact residueFieldMapDegree_eq_of_natCard g y' m hq hm
  refine ⟨s.subtype (fun y' => y' ∈ closedPoints U'), ?_, ?_, ?_⟩
  · intro y'
    rw [Finset.mem_subtype, hs1, Subtype.ext_iff]
    rfl
  · intro hd
    obtain ⟨hc, hm⟩ := hs3 hd
    have hcard : (s.subtype (fun y' => y' ∈ closedPoints U')).card = s.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem
        (p := fun y' => y' ∈ closedPoints U') (fun y' hy' => hs2 y' hy')]
    refine ⟨hcard.trans hc, fun y' hy' => ?_⟩
    have h1 := (Finset.mem_subtype.mp hy')
    exact hdeg y' 1 ((hs1 _).mp h1) (by simpa using hm _ h1)
  · intro hd
    obtain ⟨hc, hm⟩ := hs4 hd
    have hcard : (s.subtype (fun y' => y' ∈ closedPoints U')).card = s.card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem
        (p := fun y' => y' ∈ closedPoints U') (fun y' hy' => hs2 y' hy')]
    refine ⟨hcard.trans hc, fun y' hy' => ?_⟩
    have h1 := (Finset.mem_subtype.mp hy')
    exact hdeg y' 2 ((hs1 _).mp h1) (hm _ h1)

variable (x' : GeometricPoint U')

include hg in
/-- **(leaf)** For an index-two subgroup `H ⊇ ker(π₁(U) → π₁(𝔽_p))`: the image of `π₁(U')` lies in
`H` (it is the preimage of the index-two subgroup of `π₁(𝔽_p) = Ẑ`), and `F_y ∉ H` for `y` of odd
degree. Needs that `U` has connected geometric fibre. -/
theorem baseChange_range [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (H : Subgroup (EtaleFundamentalGroup U (x'.map g)))
    (hHN : (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ H) (hHidx : H.index = 2) :
    (∀ γ, etaleFundamentalGroupMap g x' γ ∈ H) ∧
      ∀ y : closedPoints U, ¬ 2 ∣ residueDegree f y.1 →
        geometricFrobeniusFamily f (x'.map g) y ∉ H :=
  baseChange_range_aux f g x' hg.w H hHN hHidx

include hg in
/-- **(leaf, from `exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow`)** -/
theorem baseChange_frob (y' : closedPoints U') :
    ∃ h : EtaleFundamentalGroup U (x'.map g),
      etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y') =
        h * geometricFrobeniusFamily f (x'.map g) (cpMap f g hg y') ^ bcDeg f g hg y' * h⁻¹ := by
  haveI := finite_residueField f' y'.1 y'.2
  haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
  exact exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow g x' y'
    (baseChange_closed f g hg y') f f'

include hg in
/-- **(leaf, geometric content of the deck transformation)** There is a character
`ρ : π₁(U) → Z/2` (the action on the two-point fibre of `U'/U` over the base point) which kills
`ker(π₁(U) → π₁(𝔽_p))`, such that for each `y'` with trivial residue extension the deck
transformation moves `y'` to `y'' ≠ y'` above the same point and the Frobenius elements are
conjugate by some `t` with `ρ t ≠ 1` (the ambiguity of the choice of Frobenius elements lies in
the image of `π₁(U')`, which is killed by `ρ`). -/
theorem baseChange_deck_geom [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))] :
    ∃ ρ : EtaleFundamentalGroup U (x'.map g) →* Multiplicative (ZMod 2),
      (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ ρ.ker ∧
      ∀ y' : closedPoints U', bcDeg f g hg y' = 1 →
        ∃ y'' : closedPoints U', y'' ≠ y' ∧ cpMap f g hg y'' = cpMap f g hg y' ∧
          ∃ t, ρ t ≠ 1 ∧ etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y'') =
            t * etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y') * t⁻¹ := by
  have hfe := finiteEtale_of_isBCSq f g f' hg
  obtain ⟨ρ, hker, hρ⟩ := exists_rho_deck f g f' hg hfe x'
  refine ⟨ρ, hker, fun y' hy' => ?_⟩
  obtain ⟨σ, hσ, hσσ, τ, hτ, hσf⟩ := exists_deck_aut f g f' hg
  haveI : IsIso σ := ⟨σ, hσσ, hσσ⟩
  have hcl : σ.base y'.1 ∈ closedPoints U' := by
    have h1 : IsClosed ({y'.1} : Set U') := y'.2
    have h2 := (Scheme.homeoOfIso (asIso σ)).isClosedMap _ h1
    rw [Set.image_singleton] at h2
    exact h2
  have hgσ : g.base (σ.base y'.1) = g.base y'.1 := by
    rw [← Scheme.Hom.comp_apply σ g, hσ]
  refine ⟨⟨σ.base y'.1, hcl⟩, ?_, Subtype.ext hgσ, ?_⟩
  · intro h
    haveI := finite_residueField f' y'.1 y'.2
    haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
    exact deck_base_ne g f' σ hσ τ hτ hσf y' hy' (congrArg Subtype.val h)
  · obtain ⟨t, ht1, ht2⟩ := exists_deckPath g hfe σ hσ hσσ x' f' y' ⟨σ.base y'.1, hcl⟩ rfl
    refine ⟨t, fun h => ?_, ht2⟩
    exact deckLift_ne_tautLift g f' hfe σ hσ τ hτ hσf x' (ht1.symm.trans ((hρ t).1 h))

include hg in
/-- **(deck transformation)** If `y'` has trivial residue extension over `g y'`, the deck
transformation of `U'/U` (from the nontrivial automorphism of `𝔽_{p²}/𝔽_p`) moves `y'` to another
point `y''` above the same point of `U`, and the Frobenius elements are related by conjugation by
an element of `π₁(U)` outside `H` (the element acting as the generator of `Gal(𝔽_{p²}/𝔽_p)`;
the ambiguity of the choice of Frobenius elements lies in the image of `π₁(U') ⊆ H`). -/
theorem baseChange_deck [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (H : Subgroup (EtaleFundamentalGroup U (x'.map g)))
    (hHN : (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ H) (hHidx : H.index = 2)
    (y' : closedPoints U') (hy' : bcDeg f g hg y' = 1) :
    ∃ y'' : closedPoints U', y'' ≠ y' ∧ cpMap f g hg y'' = cpMap f g hg y' ∧
      ∃ t ∉ H, etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y'') =
        t * etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y') * t⁻¹ := by
  obtain ⟨ρ, hρ, hall⟩ := baseChange_deck_geom f g hg x'
  obtain ⟨y'', hne, hy'', t, ht, hconj⟩ := hall y' hy'
  refine ⟨y'', hne, hy'', t, ?_, hconj⟩
  have hq : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  obtain ⟨φ, -, hdec⟩ := etaleFundamentalGroup_decomp f hq (x'.map g)
  have hρsq : ∀ s, ρ (s * s) = 1 := fun s => by
    rw [map_mul]
    generalize ρ s = a
    revert a
    decide
  have hHρ : H ≤ ρ.ker := by
    intro h hh
    obtain ⟨s, k, hk, h1 | h1⟩ := hdec h
    · rw [MonoidHom.mem_ker, h1, map_mul, hρsq, one_mul]
      exact hρ hk
    · exfalso
      have hφ : φ ∈ H := by
        have : φ⁻¹ ∈ H := by
          have e : φ⁻¹ = h * k⁻¹ * (s * s)⁻¹ := by
            rw [h1]; group
          rw [e]
          exact H.mul_mem (H.mul_mem hh (H.inv_mem (hHN hk)))
            (H.inv_mem (mul_self_mem_of_index_eq_two hHidx s))
        simpa using H.inv_mem this
      have htop : H = ⊤ := by
        rw [eq_top_iff]
        intro γ _
        obtain ⟨σ, k, hk, h | h⟩ := hdec γ
        · rw [h]; exact H.mul_mem (mul_self_mem_of_index_eq_two hHidx σ) (hHN hk)
        · rw [h]; exact H.mul_mem (H.mul_mem (H.inv_mem hφ)
            (mul_self_mem_of_index_eq_two hHidx σ)) (hHN hk)
      rw [htop, Subgroup.index_top] at hHidx
      omega
  intro htH
  exact ht (MonoidHom.mem_ker.1 (hHρ htH))

include hg in
/-- For `y` of even degree the two points `y₁ ≠ y₂` above `y` have Frobenius elements
mapping to conjugates of `F_y` by an element of `H`, resp. outside `H` (the deck transformation
`Gal(𝔽_{p²}/𝔽_p)` swaps `y₁, y₂` and acts on `π₁(U)` by conjugation by an element outside `H`). -/
theorem baseChange_coset [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (H : Subgroup (EtaleFundamentalGroup U (x'.map g)))
    (hHN : (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ H) (hHidx : H.index = 2)
    (y : closedPoints U) (hy : 2 ∣ residueDegree f y.1) :
    ∃ y₁ y₂ : closedPoints U', y₁ ≠ y₂ ∧ cpMap f g hg y₁ = y ∧ cpMap f g hg y₂ = y ∧
      ∃ h₁ ∈ H, ∃ h₂ ∉ H,
        etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y₁) =
          h₁ * geometricFrobeniusFamily f (x'.map g) y * h₁⁻¹ ∧
        etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y₂) =
          h₂ * geometricFrobeniusFamily f (x'.map g) y * h₂⁻¹ := by
  obtain ⟨s, hs, hev, -⟩ := baseChange_fibre f g hg y
  obtain ⟨-, hdeg1⟩ := hev hy
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, y₁ ∈ s := by
    obtain ⟨hc, -⟩ := hev hy
    exact Finset.card_pos.1 (by omega)
  have hy₁y : cpMap f g hg y₁ = y := (hs _).1 hy₁
  obtain ⟨y₂, hne, hy₂y, t, htH, ht⟩ :=
    baseChange_deck f g hg x' H hHN hHidx y₁ (hdeg1 y₁ hy₁)
  rw [hy₁y] at hy₂y
  obtain ⟨c, hc⟩ := baseChange_frob f g hg x' y₁
  rw [hdeg1 y₁ hy₁, pow_one] at hc
  subst hy₁y
  by_cases hcH : c ∈ H
  · refine ⟨y₁, y₂, hne.symm, rfl, hy₂y, c, hcH, t * c, ?_, hc, ?_⟩
    · simp [Subgroup.mul_mem_iff_of_index_two hHidx, htH, hcH]
    · rw [ht, hc]; group
  · refine ⟨y₂, y₁, hne, hy₂y, rfl, t * c, ?_, c, hcH, ?_, hc⟩
    · simp [Subgroup.mul_mem_iff_of_index_two hHidx, htH, hcH]
    · rw [ht, hc]; group

end DirichletWeylBound.CharSum.NoStableLine
