module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProper
public import Mathlib.FieldTheory.Finite.GaloisField
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeRange
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Deck transformations and the étale fundamental group (leaves for `baseChange_deck_geom`)

Generic statements about a finite étale `g : X' ⟶ X` of connected schemes with an involutive
automorphism `σ` over `X`: the image of `π₁(X', x')` fixes the tautological lift `x'` of `x'.map g`,
and there is an element of `π₁(X, x'.map g)` moving this lift to `x' ≫ σ` and conjugating the
images of Frobenius elements at `y'` and `σ y'`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

section Generic

variable {X' X : Scheme.{0}} [ConnectedSpace X'] [ConnectedSpace X] (g : X' ⟶ X)
  (hg : finiteEtale g)

/-- The finite étale cover `X' → X` as an object of `FiniteEtaleOver X`. -/
abbrev deckObj : FiniteEtaleOver X := MorphismProperty.Over.mk ⊤ g hg

/-- The tautological lift of `x'.map g` to `X'`, namely `x'` itself. -/
def tautLift (x' : GeometricPoint X') : finiteEtaleFiber (x'.map g) (deckObj g hg) :=
  ⟨x'.hom, rfl⟩

/-- The action of `π₁(X, z)` on the fibre of a finite étale cover at `z`. -/
def fibreAct {z : GeometricPoint X} (t : EtaleFundamentalGroup X z) (V : FiniteEtaleOver X) :
    finiteEtaleFiber z V → finiteEtaleFiber z V := fun q => t.asIso.hom.app V q

/-- **(leaf)** The image of `π₁(X', x')` in `π₁(X, g x')` fixes the tautological lift `x'` of
`g x'` to the cover `X'` (the diagonal `X' → X' ×_X X'` is a section, whose fibre is a point). -/
theorem etaleFundamentalGroupMap_tautLift (x' : GeometricPoint X') (c : EtaleFundamentalGroup X'
    x') :
    fibreAct (etaleFundamentalGroupMap g x' c) (deckObj g hg) (tautLift g hg x') =
      tautLift g hg x' := by
  let I : FiniteEtaleOver X' := MorphismProperty.Over.mk ⊤ (𝟙 X') (MorphismProperty.id_mem _ _)
  let B : FiniteEtaleOver X' := (finiteEtaleBaseChange g).obj (deckObj g hg)
  let D : I ⟶ B := MorphismProperty.Over.homMk
    (pullback.lift (𝟙 X') (𝟙 X') rfl) (by
      show _ ≫ pullback.snd _ _ = 𝟙 X'
      exact pullback.lift_snd _ _ _) trivial
  let q0 : finiteEtaleFiber x' I := ⟨x'.hom, by
    show x'.hom ≫ 𝟙 X' = x'.hom
    simp⟩
  have hq : ∀ q : finiteEtaleFiber x' I, q = q0 := fun q =>
    Subtype.ext q.2
  let p0 : finiteEtaleFiber x' B := (finiteEtaleFiberFunctor x').map D q0
  have hproj : finiteEtaleFiberProjection g x' (deckObj g hg) p0 = tautLift g hg x' := by
    refine Subtype.ext ?_
    show (x'.hom ≫ pullback.lift (𝟙 X') (𝟙 X') _) ≫ pullback.fst _ _ = x'.hom
    erw [Category.assoc, pullback.lift_fst]
    simp
  have hfix : ((c.asIso.app B).hom) p0 = p0 := by
    have h1 := ConcreteCategory.congr_hom (c.asIso.hom.naturality D) q0
    have h2 : (c.asIso.hom.app I) q0 = q0 := hq _
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h2] at h1
    exact h1
  have key := etaleFundamentalGroupMap_finiteEtaleFiberProjection g x' (deckObj g hg) c p0
  rw [hfix, hproj] at key
  exact key.symm

/-- The lift `x' ≫ σ` of `x'.map g` to the cover `X'`, for a deck transformation `σ`. -/
def deckLift (σ : X' ⟶ X') (hσ : σ ≫ g = g) (x' : GeometricPoint X') :
    finiteEtaleFiber (x'.map g) (deckObj g hg) :=
  ⟨x'.hom ≫ σ, by
    show (x'.hom ≫ σ) ≫ g = x'.hom ≫ g
    rw [Category.assoc, hσ]⟩

section DeckPathHelpers

variable (σ : X' ⟶ X') (x' : GeometricPoint X')

theorem eqToIso_fiber_heq {Y : Scheme.{0}} {a b : GeometricPoint Y} (h : a = b)
    (V : FiniteEtaleOver Y) (q : finiteEtaleFiber a V) :
    HEq ((eqToIso (congrArg finiteEtaleFiberFunctor h)).hom.app V q).1 q.1 := by
  subst h
  rfl

/-- The identification of the two descriptions of the image of `x'` in `X`, for `σ ≫ g = g₂`. -/
def castIsoGen {g₂ : X' ⟶ X} (h : σ ≫ g = g₂) :
    finiteEtaleFiberFunctor ((x'.map σ).map g) ≅ finiteEtaleFiberFunctor (x'.map g₂) :=
  eqToIso (congrArg finiteEtaleFiberFunctor
    ((GeometricPoint.map_map σ g x').trans (congrArg (fun k => x'.map k) h)))

/-- The identification of the two descriptions of the image of `x'` in `X`. -/
abbrev castIso (hσ : σ ≫ g = g) :
    finiteEtaleFiberFunctor ((x'.map σ).map g) ≅ finiteEtaleFiberFunctor (x'.map g) :=
  castIsoGen g σ x' hσ

theorem castIso_inv_val (hσ : σ ≫ g = g) (V : FiniteEtaleOver X)
    (q : finiteEtaleFiber (x'.map g) V) :
    ((castIso g σ x' hσ).inv.app V q).1 = q.1 := by
  have h := eqToIso_fiber_heq ((GeometricPoint.map_map σ g x').trans
    (congrArg (fun k => x'.map k) hσ)).symm V q
  exact eq_of_heq h

/-- View an automorphism of a fibre functor as an element of `π₁`. -/
def asAut {Y : Scheme.{0}} [ConnectedSpace Y] {z : GeometricPoint Y}
    (i : finiteEtaleFiberFunctor z ≅ finiteEtaleFiberFunctor z) : EtaleFundamentalGroup Y z := Aut.of i

/-- View an element of `π₁` as an automorphism of a fibre functor. -/
def autIso {Y : Scheme.{0}} [ConnectedSpace Y] {z : GeometricPoint Y}
    (i : EtaleFundamentalGroup Y z) : finiteEtaleFiberFunctor z ≅ finiteEtaleFiberFunctor z := i.asIso

/-- The element of `π₁(X, g x')` attached to a path `P : F_{σ x'} ≅ F_{x'}`. -/
def deckT (hσ : σ ≫ g = g)
    (P : finiteEtaleFiberFunctor (x'.map σ) ≅ finiteEtaleFiberFunctor x') :
    EtaleFundamentalGroup X (x'.map g) :=
  asAut ((castIso g σ x' hσ).symm ≪≫ fiberFunctorTransportIso g P)

/-- The trivial finite étale cover. -/
abbrev trivCover : FiniteEtaleOver X' :=
  MorphismProperty.Over.mk ⊤ (𝟙 X') (finiteEtale.id_mem X')

theorem fibreAct_deckT (hg : finiteEtale g) (hσ : σ ≫ g = g) (hσσ : σ ≫ σ = 𝟙 X')
    (P : finiteEtaleFiberFunctor (x'.map σ) ≅ finiteEtaleFiberFunctor x') :
    fibreAct (deckT g σ x' hσ P) (deckObj g hg) (tautLift g hg x') =
      deckLift g hg σ hσ x' := by
  let B : FiniteEtaleOver X' := (finiteEtaleBaseChange g).obj (deckObj g hg)
  let l : X' ⟶ pullback (deckObj g hg).hom g :=
    pullback.lift σ (𝟙 X') (by show σ ≫ g = 𝟙 X' ≫ g; rw [hσ, Category.id_comp])
  let s : trivCover ⟶ B := MorphismProperty.Over.homMk l
    (by show l ≫ pullback.snd _ _ = 𝟙 X'; exact pullback.lift_snd _ _ _)
  -- the point of the base change over `x'.map σ`
  let p0 : finiteEtaleFiber (x'.map σ) B :=
    ⟨pullback.lift x'.hom (x'.hom ≫ σ) (by
      show x'.hom ≫ g = (x'.hom ≫ σ) ≫ g
      rw [Category.assoc, hσ]), pullback.lift_snd _ _ _⟩
  let a : finiteEtaleFiber (x'.map σ) trivCover := ⟨(x'.map σ).hom, Category.comp_id _⟩
  let b : finiteEtaleFiber x' trivCover := ⟨x'.hom, Category.comp_id _⟩
  have hPa : P.hom.app trivCover a = b := by
    refine Subtype.ext ?_
    have h2 := (P.hom.app trivCover a).2
    have h3 : (P.hom.app trivCover a).1 ≫ 𝟙 X' = (P.hom.app trivCover a).1 :=
      Category.comp_id _
    exact h3.symm.trans h2
  have hnat : P.hom.app B ((finiteEtaleFiberFunctor (x'.map σ)).map s a) =
      (finiteEtaleFiberFunctor x').map s (P.hom.app trivCover a) :=
    ConcreteCategory.congr_hom (P.hom.naturality s) a
  have hl_fst : l ≫ pullback.fst (deckObj g hg).hom g = σ := pullback.lift_fst _ _ _
  have hl_snd : l ≫ pullback.snd (deckObj g hg).hom g = 𝟙 X' := pullback.lift_snd _ _ _
  have hp_fst : p0.1 ≫ pullback.fst (deckObj g hg).hom g = x'.hom := pullback.lift_fst _ _ _
  have hp_snd : p0.1 ≫ pullback.snd (deckObj g hg).hom g = x'.hom ≫ σ :=
    pullback.lift_snd _ _ _
  have hsa : (finiteEtaleFiberFunctor (x'.map σ)).map s a = p0 := by
    refine Subtype.ext (pullback.hom_ext ?_ ?_)
    · show ((x'.map σ).hom ≫ l) ≫ pullback.fst (deckObj g hg).hom g =
        p0.1 ≫ pullback.fst (deckObj g hg).hom g
      rw [hp_fst, Category.assoc, hl_fst]
      show (x'.hom ≫ σ) ≫ σ = x'.hom
      rw [Category.assoc, hσσ, Category.comp_id]
    · show ((x'.map σ).hom ≫ l) ≫ pullback.snd (deckObj g hg).hom g =
        p0.1 ≫ pullback.snd (deckObj g hg).hom g
      rw [hp_snd, Category.assoc, hl_snd]
      exact Category.comp_id _
  have hq0 : (castIso g σ x' hσ).inv.app (deckObj g hg) (tautLift g hg x') =
      finiteEtaleFiberProjection g (x'.map σ) (deckObj g hg) p0 := by
    refine Subtype.ext ?_
    rw [castIso_inv_val]
    show x'.hom = p0.1 ≫ pullback.fst (deckObj g hg).hom g
    exact hp_fst.symm
  show (fiberFunctorTransportIso g P).hom.app (deckObj g hg)
    ((castIso g σ x' hσ).inv.app (deckObj g hg) (tautLift g hg x')) = _
  rw [hq0, fiberFunctorTransportIso_hom_app]
  refine Subtype.ext ?_
  have : P.hom.app B p0 = (finiteEtaleFiberFunctor x').map s b := by
    rw [← hsa]
    exact hnat.trans (congrArg _ hPa)
  rw [this]
  show (x'.hom ≫ l) ≫ pullback.fst (deckObj g hg).hom g = x'.hom ≫ σ
  rw [Category.assoc, hl_fst] <;> rfl

theorem deckT_comp (hσ : σ ≫ g = g) (P : finiteEtaleFiberFunctor (x'.map σ) ≅
    finiteEtaleFiberFunctor x')
    (d : EtaleFundamentalGroup X' x') :
    deckT g σ x' hσ (P ≪≫ autIso d) =
      etaleFundamentalGroupMap g x' d * deckT g σ x' hσ P := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext V
  ext q
  obtain ⟨r, hr⟩ := (finiteEtaleFiberProjectionEquiv g (x'.map σ) V).surjective
    ((castIso g σ x' hσ).inv.app V q)
  have hr' : finiteEtaleFiberProjection g (x'.map σ) V r =
      (castIso g σ x' hσ).inv.app V q := hr
  have e1 := fiberFunctorTransportIso_hom_app g (P ≪≫ autIso d) V r
  have e2 := fiberFunctorTransportIso_hom_app g P V r
  have e3 := etaleFundamentalGroupMap_finiteEtaleFiberProjection g x' V d
    (P.hom.app _ r)
  change (fiberFunctorTransportIso g (P ≪≫ autIso d)).hom.app V
      ((castIso g σ x' hσ).inv.app V q) =
    (etaleFundamentalGroupMap g x' d).asIso.hom.app V
      ((fiberFunctorTransportIso g P).hom.app V ((castIso g σ x' hσ).inv.app V q))
  rw [← hr', e1, e2]
  exact e3

theorem castIsoGen_map {g₂ : X' ⟶ X} (h : σ ≫ g = g₂) (c : EtaleFundamentalGroup X' x') :
    etaleFundamentalGroupMulEquiv (castIsoGen g σ x' h)
      (etaleFundamentalGroupMap g (x'.map σ) (etaleFundamentalGroupMap σ x' c)) =
      etaleFundamentalGroupMap g₂ x' c := by
  subst h
  have hΦ : castIsoGen g σ x' rfl = (fiberFunctorMapCompIso σ g x').symm :=
    Iso.ext (by simp [castIsoGen, fiberFunctorMapCompIso])
  rw [hΦ, ← etaleFundamentalGroupMulEquiv_mapCompIso σ g x' c]
  exact etaleFundamentalGroupMulEquiv_symm_apply_apply _ _

theorem mulEquiv_autOf {Y : Scheme.{0}} [ConnectedSpace Y] {z : GeometricPoint Y}
    (i : finiteEtaleFiberFunctor z ≅ finiteEtaleFiberFunctor z) (u : EtaleFundamentalGroup Y z) :
    etaleFundamentalGroupMulEquiv i u = asAut i * u * (asAut i)⁻¹ :=
  rfl

end DeckPathHelpers

section DeckFrobenius

variable (σ : X' ⟶ X')

theorem residueFieldMapDegree_involution (hσσ : σ ≫ σ = 𝟙 X') (y' : closedPoints X')
    [Finite (X'.residueField y'.1)] [Finite (X'.residueField (σ.base y'.1))] :
    residueFieldMapDegree σ y' = 1 := by
  haveI : IsIso σ := ⟨σ, hσσ, hσσ⟩
  unfold residueFieldMapDegree
  letI := (σ.residueFieldMap y'.1).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap
    (ConcreteCategory.bijective_of_isIso (σ.residueFieldMap y'.1))

theorem exists_deckT_frobenius (hσ : σ ≫ g = g) (hσσ : σ ≫ σ = 𝟙 X')
    (x' : GeometricPoint X') (y' : closedPoints X') (hyc : σ.base y'.1 ∈ closedPoints X')
    [Finite (X'.residueField y'.1)] [Finite (X'.residueField (σ.base y'.1))]
    (t' : finiteEtaleFiberFunctor (Stacks.Frobenius.geometricPointAt X' y'.1) ≅
        finiteEtaleFiberFunctor x')
    (t1 : finiteEtaleFiberFunctor (Stacks.Frobenius.geometricPointAt X' (σ.base y'.1)) ≅
      finiteEtaleFiberFunctor x') :
    ∃ P : finiteEtaleFiberFunctor (x'.map σ) ≅ finiteEtaleFiberFunctor x',
      etaleFundamentalGroupMap g x' (frobeniusDataOfPath x' ⟨σ.base y'.1, hyc⟩ t1).element =
        deckT g σ x' hσ P * etaleFundamentalGroupMap g x'
            (frobeniusDataOfPath x' y' t').element * (deckT g σ x' hσ P)⁻¹ := by
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso X' (Stacks.Frobenius.geometricPointAt X'
      (σ.base y'.1))
    (x'.map σ)
  obtain ⟨P0⟩ := nonempty_finiteEtaleFiberFunctorIso X' (x'.map σ) x'
  obtain ⟨h, hh⟩ := exists_etaleFundamentalGroupMap_element_eq_conj_pow σ x' y' hyc t' t
  rw [residueFieldMapDegree_involution σ hσσ y', pow_one] at hh
  obtain ⟨c, hc⟩ : ∃ c : EtaleFundamentalGroup X' x',
      t1 = (t ≪≫ P0) ≪≫ autIso c :=
    ⟨asAut ((t ≪≫ P0).symm ≪≫ t1), by simp [asAut, autIso]⟩
  subst hc
  let M := etaleFundamentalGroupMulEquiv P0
  have hE1 : (frobeniusDataOfPath x' ⟨σ.base y'.1, hyc⟩ ((t ≪≫ P0) ≪≫ autIso c)).element =
      c * M (frobeniusDataOfPath (x'.map σ) ⟨σ.base y'.1, hyc⟩ t).element * c⁻¹ := by
    have hel := FrobeniusData.element_path_trans
      (frobeniusDataOfPath x' ⟨σ.base y'.1, hyc⟩ (t ≪≫ P0)) c
    refine hel.trans ?_
    congr 2
  have hM : M (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element) =
      M h * M (frobeniusDataOfPath (x'.map σ) ⟨σ.base y'.1, hyc⟩ t).element * (M h)⁻¹ := by
    rw [hh, map_mul, map_mul, map_inv]
  have hE2 : (frobeniusDataOfPath x' ⟨σ.base y'.1, hyc⟩ ((t ≪≫ P0) ≪≫ autIso c)).element =
      (c * (M h)⁻¹) * M (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element) *
        (c * (M h)⁻¹)⁻¹ := by
    rw [hE1, hM]; group
  have hg1 := congrArg (etaleFundamentalGroupMap g x') hE2
  rw [map_mul, map_mul, map_inv] at hg1
  have hT := etaleFundamentalGroupMulEquiv_transportIso g P0
    (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element)
  have hcast := castIsoGen_map g σ x' hσ (frobeniusDataOfPath x' y' t').element
  have hcast' := etaleFundamentalGroupMulEquiv_symm_apply_apply (castIso g σ x' hσ)
    (etaleFundamentalGroupMap g (x'.map σ)
      (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element))
  have hcast'' : etaleFundamentalGroupMulEquiv (castIso g σ x' hσ).symm
      (etaleFundamentalGroupMap g x' (frobeniusDataOfPath x' y' t').element) =
      etaleFundamentalGroupMap g (x'.map σ)
        (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element) := by
    rw [← hcast', hcast]
  have hW : etaleFundamentalGroupMap g x'
      (M (etaleFundamentalGroupMap σ x' (frobeniusDataOfPath x' y' t').element)) =
      deckT g σ x' hσ P0 * etaleFundamentalGroupMap g x' (frobeniusDataOfPath x' y' t').element *
        (deckT g σ x' hσ P0)⁻¹ := by
    rw [← hT, ← hcast'', ← etaleFundamentalGroupMulEquiv_trans]
    exact mulEquiv_autOf _ _
  refine ⟨P0 ≪≫ autIso (c * (M h)⁻¹), ?_⟩
  rw [deckT_comp]
  rw [hg1, hW]
  simp only [mul_inv_rev, mul_assoc]

end DeckFrobenius

/-- **(leaf)** Deck path: for an involutive automorphism `σ` of `X'` over `X` there is an element
`t` of `π₁(X, g x')` moving the tautological lift `x'` to `x' ≫ σ` and conjugating the images of
the geometric Frobenius elements at `y'` and `σ y'`. -/
theorem exists_deckPath (σ : X' ⟶ X') (hσ : σ ≫ g = g) (hσσ : σ ≫ σ = 𝟙 X')
    (x' : GeometricPoint X') {k' : Type} [Field k'] [Finite k'] (f' : X' ⟶ Spec (.of k'))
    [LocallyOfFiniteType f'] (y' y'' : closedPoints X') (hy : y''.1 = σ.base y'.1) :
    ∃ t : EtaleFundamentalGroup X (x'.map g),
      fibreAct t (deckObj g hg) (tautLift g hg x') =
        deckLift g hg σ hσ x' ∧
      etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y'') =
        t * etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y') * t⁻¹ := by
  obtain ⟨y'', hy''⟩ := y''
  have hy : y'' = σ.base y'.1 := hy
  subst hy
  haveI := finite_residueField f' y'.1 y'.2
  haveI := finite_residueField f' _ hy''
  obtain ⟨P, hP⟩ := exists_deckT_frobenius g σ hσ hσσ x' y' hy''
    (nonempty_finiteEtaleFiberFunctorIso X' (Stacks.Frobenius.geometricPointAt X' y'.1) x').some
    (nonempty_finiteEtaleFiberFunctorIso X' (Stacks.Frobenius.geometricPointAt X' (σ.base y'.1))
        x').some
  refine ⟨deckT g σ x' hσ P, fibreAct_deckT g σ x' hg hσ hσσ P, ?_⟩
  show etaleFundamentalGroupMap g x' (frobeniusDataOfPath x' ⟨σ.base y'.1, hy''⟩ _).element⁻¹ =
    _ * etaleFundamentalGroupMap g x' (frobeniusDataOfPath x' y' _).element⁻¹ * _
  rw [map_inv, map_inv, hP]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end Generic

section BaseChange

variable {p : ℕ} [Fact p.Prime] {U U' : Scheme.{0}} (f : U ⟶ Spec (.of (ZMod p)))
  (g : U' ⟶ U) (f' : U' ⟶ Spec (.of (GaloisField p 2)))

/-- The base change square for `U' = U ×_{𝔽_p} 𝔽_{p²}` (unfolds `IsBC`). -/
abbrev IsBCSq : Prop :=
  IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))))

/-- The ring automorphism `τ` of `𝔽_{p²}` as an automorphism of its spectrum. -/
abbrev specAut (τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) :
    Spec (.of (GaloisField p 2)) ⟶ Spec (.of (GaloisField p 2)) :=
  Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)

/-- **(leaf)** The deck transformation of `U' = U ×_{𝔽_p} 𝔽_{p²}` over `U`: an involution
`σ = id × Spec τ` for the nontrivial automorphism `τ` of `𝔽_{p²}/𝔽_p` (pullback universal
property). -/
theorem exists_deck_aut (hg : IsBCSq f g f') :
    ∃ σ : U' ⟶ U', σ ≫ g = g ∧ σ ≫ σ = 𝟙 U' ∧
      ∃ τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2, τ ≠ 1 ∧ σ ≫ f' = f' ≫ specAut τ := by
  have hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by norm_num)
  haveI : Fintype ((GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) := Fintype.ofFinite _
  have hcard : Nat.card ((GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfr]
  haveI : Nontrivial ((GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) :=
    Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨τ, hτ⟩ := exists_ne (1 : (GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2))
  have hτ2 : τ * τ = 1 := by
    have := pow_card_eq_one' (G := (GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) (x := τ)
    rwa [hcard, pow_two] at this
  have hτι : specAut τ ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))) =
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))) := by
    unfold specAut
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact τ.commutes a
  have hττ : specAut τ ≫ specAut τ = 𝟙 _ := by
    unfold specAut
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    have := congrArg (fun e : (GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2) => e a) hτ2
    exact this
  have w : g ≫ f = (f' ≫ specAut τ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2))) := by
    rw [Category.assoc, hτι]; exact hg.w
  refine ⟨hg.lift g (f' ≫ specAut τ) w, hg.lift_fst _ _ _, ?_, τ, hτ, hg.lift_snd _ _ _⟩
  refine hg.hom_ext ?_ ?_
  · rw [Category.assoc, hg.lift_fst, hg.lift_fst, Category.id_comp]
  · rw [Category.assoc, hg.lift_snd, ← Category.assoc, hg.lift_snd, Category.assoc, hττ,
      Category.comp_id, Category.id_comp]

/-- **(leaf)** `g : U' → U` is finite étale, being the base change of `Spec 𝔽_{p²} → Spec 𝔽_p`. -/
theorem finiteEtale_of_isBCSq (hg : IsBCSq f g f') : finiteEtale g := by
  haveI : Algebra.FormallyEtale (ZMod p) (GaloisField p 2) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FinitePresentation (ZMod p) (GaloisField p 2) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.Etale (ZMod p) (GaloisField p 2) := Algebra.Etale.mk
  have h0 : finiteEtale
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))) := by
    refine ⟨?_, ?_⟩
    · rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.mpr inferInstance
    · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact (RingHom.etale_algebraMap).mpr inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hg.flip h0

/-- **(leaf)** The deck lift `x' ≫ σ` differs from the tautological lift `x'` when `σ` covers a
nontrivial automorphism `τ` of `𝔽_{p²}`. -/
theorem deckLift_ne_tautLift (hfe : finiteEtale g) (σ : U' ⟶ U') (hσ : σ ≫ g = g)
    (τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) (hτ : τ ≠ 1) (hσf : σ ≫ f' = f' ≫ specAut τ)
    (x' : GeometricPoint U') : deckLift g hfe σ hσ x' ≠ tautLift g hfe x' := by
  intro h
  have h1 : x'.hom ≫ σ = x'.hom := congrArg Subtype.val h
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (x'.hom ≫ f')
  have h2 : x'.hom ≫ f' = (x'.hom ≫ f') ≫ specAut τ := by
    calc x'.hom ≫ f' = (x'.hom ≫ σ) ≫ f' := by rw [h1]
      _ = x'.hom ≫ σ ≫ f' := Category.assoc _ _ _
      _ = (x'.hom ≫ f') ≫ specAut τ := by rw [hσf, Category.assoc]
  rw [← hφ] at h2
  unfold specAut at h2
  rw [← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  apply hτ
  ext a
  have h4 := congrArg (fun r => r.hom a) h3
  exact (φ.hom.injective (by simpa using h4.symm))

/-- Auxiliary: a residue-field endomorphism compatible with a surjective `g^♯` is the identity. -/
theorem residueFieldMap_eq_congr_of_surj (g : U' ⟶ U) (a c : U') (e : c = a)
    (s : U'.residueField c ⟶ U'.residueField a)
    (hs : Function.Surjective (g.residueFieldMap a).hom)
    (hg : g.residueFieldMap c ≫ s =
      (U.residueFieldCongr (congrArg g.base e)).hom ≫ g.residueFieldMap a) :
    s = (U'.residueFieldCongr e).hom := by
  subst e
  ext b
  obtain ⟨x, rfl⟩ := hs b
  have := congr(($hg).hom x)
  simpa using this

/-- **(leaf)** A deck transformation moves every closed point of trivial residue extension
(`[κ(y') : κ(g y')] = 1`): since `g^♯ : κ(g y') ≅ κ(y')` and `σ` acts on `κ(y') ⊇ 𝔽_{p²}` through
`τ ≠ 1`. -/
theorem deck_base_ne [ConnectedSpace U] [ConnectedSpace U'] (σ : U' ⟶ U') (hσ : σ ≫ g = g)
    (τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) (hτ : τ ≠ 1) (hσf : σ ≫ f' = f' ≫ specAut τ)
    (y' : closedPoints U') [Finite (U'.residueField y'.1)] [Finite (U.residueField (g.base y'.1))]
    (hdeg : residueFieldMapDegree g y' = 1) : σ.base y'.1 ≠ y'.1 := by
  intro e
  have hs : Function.Surjective (g.residueFieldMap y'.1).hom := by
    letI := (g.residueFieldMap y'.1).hom.toAlgebra
    have h1 : Module.finrank (U.residueField (g.base y'.1)) (U'.residueField y'.1) = 1 := hdeg
    haveI : Module.Free (U.residueField (g.base y'.1)) (U'.residueField y'.1) :=
      Module.Free.of_divisionRing _ _
    have hb := Subalgebra.bot_eq_top_of_finrank_eq_one h1
    intro b
    have : b ∈ (⊤ : Subalgebra (U.residueField (g.base y'.1)) (U'.residueField y'.1)) :=
      Algebra.mem_top
    rw [← hb, Algebra.mem_bot] at this
    exact this
  have hcomp := Scheme.Hom.residueFieldMap_congr hσ y'.1
  rw [Scheme.residueFieldMap_comp] at hcomp
  have hsc := residueFieldMap_eq_congr_of_surj g y'.1 _ e (σ.residueFieldMap y'.1) hs hcomp
  have hw : U'.fromSpecResidueField y'.1 ≫ σ = U'.fromSpecResidueField y'.1 := by
    have h1 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField σ y'.1
    rw [hsc] at h1
    rw [← h1]
    exact Scheme.residueFieldCongr_fromSpecResidueField (X := U') e
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (U'.fromSpecResidueField y'.1 ≫ f')
  have h2 : U'.fromSpecResidueField y'.1 ≫ f' =
      (U'.fromSpecResidueField y'.1 ≫ f') ≫ specAut τ := by
    calc U'.fromSpecResidueField y'.1 ≫ f'
        = (U'.fromSpecResidueField y'.1 ≫ σ) ≫ f' := by rw [hw]
      _ = U'.fromSpecResidueField y'.1 ≫ σ ≫ f' := Category.assoc _ _ _
      _ = (U'.fromSpecResidueField y'.1 ≫ f') ≫ specAut τ := by rw [hσf, Category.assoc]
  rw [← hφ] at h2
  unfold specAut at h2
  rw [← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  apply hτ
  ext a
  have h4 := congrArg (fun r => r.hom a) h3
  exact (φ.hom.injective (by simpa using h4.symm))

variable [ConnectedSpace U] [ConnectedSpace U'] 

/-- Any two ring homomorphisms from `𝔽_{p²}` into a field differ by an automorphism of
`𝔽_{p²}/𝔽_p` (normality of `𝔽_{p²}/𝔽_p`). -/
theorem exists_algEquiv_comp_eq {Ω : Type*} [Field Ω] (a b : GaloisField p 2 →+* Ω) :
    ∃ e : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2, b = a.comp (e : _ →+* _) := by
  haveI : CharP Ω p := charP_of_injective_ringHom a.injective p
  letI : Algebra (ZMod p) Ω := ZMod.algebra Ω p
  letI : Algebra (GaloisField p 2) Ω := a.toAlgebra
  haveI : IsScalarTower (ZMod p) (GaloisField p 2) Ω :=
    IsScalarTower.of_algebraMap_eq (fun r => RingHom.congr_fun
      (RingHom.ext_zmod (algebraMap (ZMod p) Ω)
        ((algebraMap (GaloisField p 2) Ω).comp (algebraMap (ZMod p) (GaloisField p 2)))) r)
  have hc : b.comp (algebraMap (ZMod p) (GaloisField p 2)) = algebraMap (ZMod p) Ω :=
    RingHom.ext_zmod _ _
  let b' : GaloisField p 2 →ₐ[ZMod p] Ω :=
    { b with commutes' := fun r => RingHom.congr_fun hc r }
  refine ⟨Normal.algHomEquivAut (E := GaloisField p 2) (ZMod p) Ω b', ?_⟩
  have h := (Normal.algHomEquivAut (E := GaloisField p 2) (ZMod p) Ω).symm_apply_apply b'
  ext x
  have := congrArg (fun φ : GaloisField p 2 →ₐ[ZMod p] Ω => φ x) h
  simp only [Normal.algHomEquivAut_symm_apply] at this
  exact this.symm

/-- The abstract two-point fibre: an action of a group on a two-element set is given by a
character with values in `Z/2`, trivial exactly on the stabiliser of a point. -/
theorem exists_character_of_two {G F : Type*} [Group G] (act : G → F → F)
    (h1 : ∀ x, act 1 x = x) (hm : ∀ g h x, act (g * h) x = act g (act h x)) (a b : F)
    (hab : a ≠ b) (hF : ∀ x, x = a ∨ x = b) :
    ∃ ρ : G →* Multiplicative (ZMod 2), ∀ γ, ρ γ = 1 ↔ act γ a = a := by
  classical
  have inj : ∀ g x y, act g x = act g y → x = y := fun g x y h => by
    have := congrArg (act g⁻¹) h
    simpa [← hm, h1] using this
  have hb : ∀ g, act g a ≠ a → act g a = b := fun g h => (hF _).resolve_left h
  have hb' : ∀ g, act g a = a → act g b = b := fun g h => by
    rcases hF (act g b) with h' | h'
    · exact absurd (inj g _ _ (h'.trans h.symm)) (Ne.symm hab)
    · exact h'
  have ha' : ∀ g, act g a = b → act g b = a := fun g h => by
    rcases hF (act g b) with h' | h'
    · exact h'
    · exact absurd (inj g _ _ (h'.trans h.symm)) (Ne.symm hab)
  refine ⟨{ toFun := fun γ => if act γ a = a then 1 else Multiplicative.ofAdd 1
            map_one' := by simp [h1]
            map_mul' := ?_ }, ?_⟩
  · intro γ δ
    by_cases e1 : act γ a = a <;> by_cases e2 : act δ a = a
    · simp [e1, e2, hm]
    · have := hb δ e2
      have h3 : act (γ * δ) a ≠ a := by
        rw [hm, this, hb' γ e1]; exact Ne.symm hab
      simp [e1, e2, h3]
    · have h3 : act (γ * δ) a ≠ a := by
        rw [hm, e2, hb γ e1]; exact Ne.symm hab
      simp [e1, e2, h3]
    · have h3 : act (γ * δ) a = a := by
        rw [hm, hb δ e2, ha' γ (hb γ e1)]
      simp only [e1, e2, h3, ite_true, ite_false]
      decide
  · intro γ
    by_cases e : act γ a = a
    · show (if act γ a = a then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd 1) = 1
        ↔ _
      simp [e]
    · show (if act γ a = a then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd 1) = 1
        ↔ _
      simp only [e, ite_false]
      exact ⟨fun h => absurd h (by decide), fun h => h.elim⟩

/-- Every point of the fibre of `U' → U` over `g x'` is `x'` or `x' ≫ σ`. -/
theorem fibre_eq_taut_or_deck (hg : IsBCSq f g f') (hfe : finiteEtale g) (σ : U' ⟶ U')
    (hσ : σ ≫ g = g) (τ : GaloisField p 2 ≃ₐ[ZMod p] GaloisField p 2) (hτ : τ ≠ 1)
    (hσf : σ ≫ f' = f' ≫ specAut τ) (x' : GeometricPoint U')
    (q : finiteEtaleFiber (x'.map g) (deckObj g hfe)) :
    q = tautLift g hfe x' ∨ q = deckLift g hfe σ hσ x' := by
  haveI : Fintype ((GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by norm_num)
  have hcard : Nat.card ((GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfr]
  have huniq := (Nat.card_eq_two_iff' (1 : (GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2))).1 hcard
  obtain ⟨y, _, hy⟩ := huniq
  have hqg : q.1 ≫ g = x'.hom ≫ g := q.2
  obtain ⟨a, ha⟩ := Spec.map_surjective (x'.hom ≫ f')
  obtain ⟨b, hb⟩ := Spec.map_surjective (q.1 ≫ f')
  obtain ⟨e, he⟩ := exists_algEquiv_comp_eq a.hom b.hom
  have hbe : q.1 ≫ f' = (x'.hom ≫ f') ≫ specAut e := by
    rw [← hb, ← ha]
    unfold specAut
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact congrArg (fun r : _ →+* _ => r z) he
  have hcases : e = 1 ∨ e = τ := by
    rcases eq_or_ne e 1 with h | h
    · exact Or.inl h
    · exact Or.inr ((hy e h).trans (hy τ hτ).symm)
  rcases hcases with h | h
  · subst h
    left
    refine Subtype.ext (hg.hom_ext ?_ ?_)
    · exact hqg
    · have : specAut (1 : (GaloisField p 2) ≃ₐ[ZMod p] (GaloisField p 2)) = 𝟙 _ := by
        unfold specAut
        rw [← Spec.map_id]
        congr 1
      show q.1 ≫ f' = x'.hom ≫ f'
      rw [hbe, this, Category.comp_id]
  · subst h
    right
    refine Subtype.ext (hg.hom_ext ?_ ?_)
    · show q.1 ≫ g = (x'.hom ≫ σ) ≫ g
      rw [Category.assoc, hσ]; exact hqg
    · show q.1 ≫ f' = (x'.hom ≫ σ) ≫ f'
      rw [hbe, Category.assoc, Category.assoc, hσf]

/-- The image of `π₁(U) → π₁(𝔽_p)`-kernel elements fixes `x'` (`U' = f^* Spec 𝔽_{p²}`). -/
theorem ker_fix_tautLift (hg : IsBCSq f g f') (hfe : finiteEtale g) (x' : GeometricPoint U')
    (γ : EtaleFundamentalGroup U (x'.map g))
    (hγ : etaleFundamentalGroupMap f (x'.map g) γ = 1) :
    fibreAct γ (deckObj g hfe) (tautLift g hfe x') = tautLift g hfe x' := by
  have hι : finiteEtale
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p 2)))) :=
    ⟨by
      rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance, by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      refine RingHom.etale_algebraMap.2 ?_
      exact ⟨Algebra.FormallyEtale.of_isSeparable (ZMod p) (GaloisField p 2),
        Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩
  let W : FiniteEtaleOver (Spec (.of (ZMod p))) := MorphismProperty.Over.mk ⊤ _ hι
  let B : FiniteEtaleOver U := (finiteEtaleBaseChange f).obj W
  let φ : deckObj g hfe ⟶ B := MorphismProperty.Over.homMk
    (pullback.lift f' g hg.w.symm) (by
      show _ ≫ pullback.snd _ _ = g
      exact pullback.lift_snd _ _ _) trivial
  let z : GeometricPoint U := x'.map g
  have hall : ∀ p0 : finiteEtaleFiber z B, fibreAct γ B p0 = p0 := by
    intro p0
    have key := etaleFundamentalGroupMap_finiteEtaleFiberProjection f z W γ p0
    rw [hγ] at key
    exact (finiteEtaleFiberProjectionEquiv f z W).injective key
  have h1 := ConcreteCategory.congr_hom (γ.asIso.hom.naturality φ) (tautLift g hfe x')
  simp only [ConcreteCategory.comp_apply] at h1
  have h2 := hall ((finiteEtaleFiberFunctor z).map φ (tautLift g hfe x'))
  refine Subtype.ext (hg.hom_ext ?_ ?_)
  · exact (fibreAct γ (deckObj g hfe) (tautLift g hfe x')).2.trans (tautLift g hfe x').2.symm
  · have h3 : (finiteEtaleFiberFunctor z).map φ (fibreAct γ (deckObj g hfe) (tautLift g hfe x')) =
        (finiteEtaleFiberFunctor z).map φ (tautLift g hfe x') := by
      refine Eq.trans ?_ h2
      exact h1.symm
    have hfst : ∀ r : finiteEtaleFiber z (deckObj g hfe),
        ((finiteEtaleFiberFunctor z).map φ r).1 ≫ pullback.fst W.hom f = r.1 ≫ f' := fun r => by
      show (r.1 ≫ pullback.lift f' g _) ≫ _ = _
      erw [Category.assoc, pullback.lift_fst]
      rfl
    have h4 := congrArg (fun r => r.1 ≫ pullback.fst W.hom f) h3
    erw [hfst, hfst] at h4
    exact h4

/-- **(leaf)** The character `ρ : π₁(U, g x') → Z/2`, the action on the two-point fibre
`{x', x' ≫ σ}` of `U' → U` over `g x'`: it kills `ker (π₁(U) → π₁(𝔽_p))` (the cover is pulled
back from `Spec 𝔽_{p²} → Spec 𝔽_p`) and is trivial exactly on the stabiliser of `x'`. -/
theorem exists_rho_deck (hg : IsBCSq f g f') (hfe : finiteEtale g) (x' : GeometricPoint U') :
    ∃ ρ : EtaleFundamentalGroup U (x'.map g) →* Multiplicative (ZMod 2),
      (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ ρ.ker ∧
      ∀ γ, ρ γ = 1 ↔ fibreAct γ (deckObj g hfe) (tautLift g hfe x') = tautLift g hfe x' := by
  obtain ⟨σ, hσ, _, τ, hτ, hσf⟩ := exists_deck_aut f g f' hg
  obtain ⟨ρ, hρ⟩ := exists_character_of_two
    (fun (γ : EtaleFundamentalGroup U (x'.map g)) => fibreAct γ (deckObj g hfe))
    (fun _ => rfl) (fun _ _ _ => rfl) (tautLift g hfe x') (deckLift g hfe σ hσ x')
    (deckLift_ne_tautLift g f' hfe σ hσ τ hτ hσf x').symm
    (fun q => fibre_eq_taut_or_deck f g f' hg hfe σ hσ τ hτ hσf x' q)
  refine ⟨ρ, fun γ hγ => ?_, hρ⟩
  rw [MonoidHom.mem_ker, hρ]
  exact ker_fix_tautLift f g f' hg hfe x' γ (MonoidHom.mem_ker.1 hγ)

end BaseChange

end DirichletWeylBound.CharSum.NoStableLine
