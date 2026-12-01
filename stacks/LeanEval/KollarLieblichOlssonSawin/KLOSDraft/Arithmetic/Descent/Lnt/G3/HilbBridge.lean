module

public import StacksFrontier.AlgebraicGeometry.Quot.HilbertPolynomialHilbertProper
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertPolynomialHilbertSeparatedFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeModuleRelativeAmpleTransfer

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# G3/S2: a projective surface over `K` as a morphism of algebraic spaces

Given a scheme `T` with `f : T ⟶ Spec K`, we choose a big fppf site `B` containing `Spec ℤ`,
`Spec K` and `T`, view `f` as a morphism `schemeSpaceMap fobj` of algebraic spaces over
`Spec ℤ` (`AlgebraicGeometry.integerBase`), and transport `f` proper / relatively ample
invertible `H` to the hypotheses of Stacks 0DPH / 0DPI.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

variable {K : Type u} [Field K] {T : Scheme.{u}}

/-- The structure morphism `Spec K ⟶ Spec ℤ` (with `ℤ` lifted to universe `u`). -/
def specToInt (K : Type u) [Field K] : Spec (.of K) ⟶ integerBase.{u} :=
  Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp (ULift.ringEquiv (R := ℤ)).toRingHom))

/-- A big fppf site containing `Spec ℤ`, `Spec K` and `T`. -/
structure Site (K : Type u) [Field K] (T : Scheme.{u}) where
  B : BigFppfSite.{u}
  hZ : B.Contains integerBase
  hK : B.Contains (Spec (.of K))
  hT : B.Contains T

/-- Existence of such a site. -/
theorem Site.nonempty (K : Type u) [Field K] (T : Scheme.{u}) : Nonempty (Site K T) := by
  let S₀ : Set Scheme.{u} := {integerBase, Spec (.of K), T}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
  exact ⟨⟨B, hB _ (by simp [S₀]), hB _ (by simp [S₀]), hB _ (by simp [S₀])⟩⟩

namespace Site

variable (σ : Site K T) (f : T ⟶ Spec (.of K))

/-- `Spec K` as an object of the big fppf site over `Spec ℤ`. -/
def Kobj : BigFppfOver σ.B integerBase σ.hZ :=
  BigFppfOver.mk σ.B integerBase σ.hZ σ.hK (specToInt K)

/-- `T` as an object of the big fppf site over `Spec ℤ`. -/
def Tobj : BigFppfOver σ.B integerBase σ.hZ :=
  BigFppfOver.mk σ.B integerBase σ.hZ σ.hT (f ≫ specToInt K)

/-- `f` as a morphism of the site. -/
def fobj : σ.Tobj f ⟶ σ.Kobj :=
  BigFppfOver.homMk σ.B integerBase σ.hZ σ.hK (specToInt K) (σ.Tobj f |> fun _ => f) rfl

variable [IsProper f]

instance : IsProper ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (σ.fobj f)) :=
  inferInstanceAs (IsProper f)

theorem finitePresentation_toScheme_fobj :
    FinitePresentation ((BigFppfOver.toScheme σ.B integerBase σ.hZ).map (σ.fobj f)) :=
  ⟨inferInstanceAs (LocallyOfFinitePresentation f), inferInstanceAs (QuasiCompact f),
    inferInstanceAs (QuasiSeparated f)⟩

theorem isProper_fsp :
    Space.IsProper σ.B integerBase σ.hZ (schemeSpaceMap (σ.fobj f)).hom :=
  Space.isProper_yoneda_map _ _ _ _ inferInstance

theorem isFinitePresentation_fsp :
    Space.IsFinitePresentation σ.B integerBase σ.hZ (schemeSpaceMap (σ.fobj f)).hom :=
  Space.isFinitePresentation_yoneda_map _ _ _ _ (σ.finitePresentation_toScheme_fobj f)

/-- `Φ H`: the module on the small étale site of `schemeSpace (Tobj)` attached to `H`. -/
def Phi (H : T.Modules) : Space.Modules.{u, u} σ.B integerBase σ.hZ (schemeSpace (σ.Tobj f)).1
    (schemeSpace (σ.Tobj f)).2 :=
  (Space.representedSmallEtaleModuleEquivalence σ.B integerBase σ.hZ (σ.Tobj f)).functor.obj
    ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite σ.B)
      ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj (σ.Tobj f)) (σ.Tobj f).left.property).obj H)

variable (H : T.Modules) [hH : Stacks.Ample.IsInvertibleModule T H]

instance : Stacks.Ample.IsInvertibleModule ((BigFppfOver.toScheme σ.B integerBase σ.hZ).obj
    (σ.Tobj f)) H := hH

theorem isInvertible_Phi :
    Stacks.SheafOfModules.IsInvertible
      (Space.structurePresheaf σ.B integerBase σ.hZ (schemeSpace (σ.Tobj f)).1)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Space.smallEtaleRingedSite σ.B integerBase σ.hZ (schemeSpace (σ.Tobj f)).1
          (schemeSpace (σ.Tobj f)).2).O)).property (σ.Phi f H) :=
  Space.isInvertible_representedSmallEtaleModuleEquivalence_functor_obj_associatedModule
    σ.B integerBase σ.hZ (σ.Tobj f) H hH

theorem isRelativelyAmple_Phi (hamp : Stacks.RelativeAmple.IsRelativelyAmple f H) :
    Space.IsRelativelyAmple σ.B integerBase σ.hZ (schemeSpaceMap (σ.fobj f)) (σ.Phi f H) :=
  Space.isRelativelyAmple_schemeSpaceMap_associatedModule (σ.fobj f) H hamp

variable {P : ℤ → ℤ} {p : Polynomial ℚ} (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ))
  (hamp : Stacks.RelativeAmple.IsRelativelyAmple f H)

/-- The Hilbert functor `Hilb^{P,H}_{T/K}` of Stacks 0DPG, a subfunctor of the Hilbert presheaf of
`schemeSpaceMap (fobj)`. -/
abbrev hilbFunctor (P : ℤ → ℤ) :=
  Space.hilbertPolynomialHilbert (schemeSpaceMap (σ.fobj f)) (σ.isFinitePresentation_fsp f)
    (σ.Phi f H) (hL := σ.isInvertible_Phi f H) P

include hP hamp

/-- Stacks 0DPH for `T ⟶ Spec K`: `Hilb^P` is a proper algebraic space over `Spec K`. -/
theorem exists_hilb_isProper :
    ∃ (M : (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ ⥤ Type u)
      (e : M ⋙ uliftFunctor.{u + 1, u} ≅ (σ.hilbFunctor f H P).toFunctor)
      (q : M ⟶ (schemeSpace σ.Kobj).obj),
      Functor.whiskerRight q uliftFunctor.{u + 1, u} =
          e.hom ≫ (σ.hilbFunctor f H P).ι ≫
            Space.hilbertPresheafToBase (schemeSpaceMap (σ.fobj f)) ∧
        IsAlgebraicSpace σ.B integerBase σ.hZ M ∧
        Space.IsProper σ.B integerBase σ.hZ q :=
  Space.exists_hilbertPolynomialHilbert_isProper (schemeSpaceMap (σ.fobj f))
    (σ.isProper_fsp f) (σ.isFinitePresentation_fsp f) (σ.Phi f H) (hL := σ.isInvertible_Phi f H)
    (σ.isRelativelyAmple_Phi f H hamp) hP

/-- Stacks 0DPI for `T ⟶ Spec K`. -/
theorem exists_hilb_isSeparated_isFinitePresentation :
    ∃ (M : (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ ⥤ Type u)
      (e : M ⋙ uliftFunctor.{u + 1, u} ≅ (σ.hilbFunctor f H P).toFunctor)
      (q : M ⟶ (schemeSpace σ.Kobj).obj),
      Functor.whiskerRight q uliftFunctor.{u + 1, u} =
          e.hom ≫ (σ.hilbFunctor f H P).ι ≫
            Space.hilbertPresheafToBase (schemeSpaceMap (σ.fobj f)) ∧
        IsAlgebraicSpace σ.B integerBase σ.hZ M ∧
        Space.IsSeparated σ.B integerBase σ.hZ q ∧
        Space.IsFinitePresentation σ.B integerBase σ.hZ q :=
  Space.exists_hilbertPolynomialHilbert_isSeparated_isFinitePresentation
    (schemeSpaceMap (σ.fobj f)) (σ.isProper_fsp f).1 (σ.isFinitePresentation_fsp f) (σ.Phi f H)
    (hL := σ.isInvertible_Phi f H) (σ.isRelativelyAmple_Phi f H hamp) hP

/-- **`Hilb^P_{T/K}` is a proper algebraic space of finite presentation over `Spec K`**
(Stacks 0DPH and 0DPI combined): the Hilbert functor has a model `M` in the universe of the site,
identified with it over `Spec K`, which is an algebraic space and whose structure morphism `q`
is proper and of finite presentation. -/
theorem exists_hilb :
    ∃ (M : (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ ⥤ Type u)
      (e : M ⋙ uliftFunctor.{u + 1, u} ≅ (σ.hilbFunctor f H P).toFunctor)
      (q : M ⟶ (schemeSpace σ.Kobj).obj),
      Functor.whiskerRight q uliftFunctor.{u + 1, u} =
          e.hom ≫ (σ.hilbFunctor f H P).ι ≫
            Space.hilbertPresheafToBase (schemeSpaceMap (σ.fobj f)) ∧
        IsAlgebraicSpace σ.B integerBase σ.hZ M ∧
        Space.IsProper σ.B integerBase σ.hZ q ∧
        Space.IsFinitePresentation σ.B integerBase σ.hZ q := by
  obtain ⟨M, e, q, hq, hM, hpr⟩ := σ.exists_hilb_isProper f H hP hamp
  obtain ⟨M', e', q', hq', hM', -, hfp⟩ := σ.exists_hilb_isSeparated_isFinitePresentation f H hP hamp
  have ff := fullyFaithfulULiftFunctor.{u + 1, u}.whiskeringRight (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ
  let i : M ≅ M' := ff.preimageIso (e ≪≫ e'.symm)
  have hi : i.hom ≫ q' = q := by
    apply ff.map_injective
    have h1 : Functor.whiskerRight i.hom uliftFunctor.{u + 1, u} = e.hom ≫ e'.inv :=
      ff.map_preimage _
    change Functor.whiskerRight (i.hom ≫ q') uliftFunctor.{u + 1, u} =
      Functor.whiskerRight q uliftFunctor.{u + 1, u}
    rw [Functor.whiskerRight_comp, hq, hq']
    rw [h1]
    simp
  refine ⟨M, e, q, hq, hM, hpr, ?_⟩
  have sq : IsPullback i.hom q q' (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hi⟩
  exact Space.IsFinitePresentation.of_isPullback σ.B integerBase σ.hZ hM hM'
    (isAlgebraicSpace_yoneda σ.B integerBase σ.hZ σ.Kobj)
    (isAlgebraicSpace_yoneda σ.B integerBase σ.hZ σ.Kobj) sq hfp

end Site

/-- Over a field, an ample invertible module is relatively ample for the structure morphism. -/
theorem isRelativelyAmple_of_isAmple (f : T ⟶ Spec (.of K)) (H : T.Modules)
    [Stacks.Ample.IsInvertibleModule T H] (hH : Stacks.Ample.IsAmple T H) :
    Stacks.RelativeAmple.IsRelativelyAmple f H :=
  (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f H).2 hH

/-- **Main statement of G3/S2.** For `f : T ⟶ Spec K` proper (e.g. `T` projective over `K`) and an
ample invertible `H` on `T`, for every numerical polynomial `P` there is a big fppf site `σ`
containing `Spec ℤ`, `Spec K`, `T`, and an algebraic space `M` over `Spec ℤ` (a model of the Hilbert
functor `Hilb^{P,H}_{T/K}`), proper and of finite presentation over `Spec K`. -/
theorem exists_hilb_of_isAmple (f : T ⟶ Spec (.of K)) [IsProper f] (H : T.Modules)
    [Stacks.Ample.IsInvertibleModule T H] (hH : Stacks.Ample.IsAmple T H)
    {P : ℤ → ℤ} {p : Polynomial ℚ} (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ)) :
    ∃ σ : Site K T, ∃ (M : (BigFppfOver σ.B integerBase σ.hZ)ᵒᵖ ⥤ Type u)
      (e : M ⋙ uliftFunctor.{u + 1, u} ≅ (σ.hilbFunctor f H P).toFunctor)
      (q : M ⟶ (schemeSpace σ.Kobj).obj),
      Functor.whiskerRight q uliftFunctor.{u + 1, u} =
          e.hom ≫ (σ.hilbFunctor f H P).ι ≫
            Space.hilbertPresheafToBase (schemeSpaceMap (σ.fobj f)) ∧
        IsAlgebraicSpace σ.B integerBase σ.hZ M ∧
        Space.IsProper σ.B integerBase σ.hZ q ∧
        Space.IsFinitePresentation σ.B integerBase σ.hZ q := by
  obtain ⟨σ⟩ := Site.nonempty K T
  exact ⟨σ, σ.exists_hilb f H hP (isRelativelyAmple_of_isAmple f H hH)⟩

end KLOS.Descent.Lnt.G3

end
