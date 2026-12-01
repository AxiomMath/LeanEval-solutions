module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.NodesBasic

set_option maxSynthPendingDepth 3

/-!
# The Jacobian of a smooth projective geometrically connected curve over an arbitrary field

General (curve-intrinsic) form of `exists_fieldAJ` (JD-b, see `Pieces.lean`).

* `CurveAJ f`: for `f : C ⟶ Spec K`, an abelian variety `J` over `K` together with Abel–Jacobi
  homomorphisms `Pic⁰(C_L) → J(L)` for every field extension `φ : K → L`, injective, bijective if
  `C_L` has an `L`-point, and **natural in `L`**.  (`J` is then `Pic⁰_{C/K}`.)
* `exists_finite_separable_point` (E3, char 0, proved): a smooth curve has a point over a finite separable
  extension.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

section Defs

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- `C_L = C ×_K Spec L` for a ring map `φ : K → L`. -/
abbrev extCurve (f : C ⟶ Spec (CommRingCat.of K)) {L : Type u} [Field L] (φ : K →+* L) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom φ))

/-- The structure morphism `C_L ⟶ Spec L`. -/
abbrev extCurveπ (f : C ⟶ Spec (CommRingCat.of K)) {L : Type u} [Field L] (φ : K →+* L) :
    extCurve f φ ⟶ Spec (CommRingCat.of L) :=
  pullback.snd _ _

/-- The projection `C_L ⟶ C`. -/
abbrev extCurveι (f : C ⟶ Spec (CommRingCat.of K)) {L : Type u} [Field L] (φ : K →+* L) :
    extCurve f φ ⟶ C :=
  pullback.fst _ _

/-- **Abel–Jacobi data of a curve `C/K`**: an abelian variety `J` over `K` (`= Pic⁰_{C/K}`) and, for
every field extension `φ : K → L` essentially of finite type, an injective homomorphism `Pic⁰(C_L) → J(L)`, bijective if `C_L`
has an `L`-point, and natural in `L`. -/
structure CurveAJ (f : C ⟶ Spec (CommRingCat.of K)) where
  J : Over (Spec (CommRingCat.of K))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianVariety K J]
  aj : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ →
    Multiplicative (picDegZero (extCurveπ f φ)) →* PtsAt J φ
  aj_injective : ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ), Function.Injective (aj φ hφ)
  aj_surjective : ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ extCurve f φ, σ ≫ extCurveπ f φ = 𝟙 _) →
      Function.Surjective (aj φ hφ)
  aj_natural : ∀ {L L' : Type u} [Field L] [Field L'] (φ : K →+* L) (hφ : EssFT φ) (ρ : L →+* L')
    (φ' : K →+* L') (hφ' : EssFT φ') (h : ρ.comp φ = φ') (g : extCurve f φ' ⟶ extCurve f φ)
    (_ : g ≫ extCurveπ f φ = extCurveπ f φ' ≫ Spec.map (CommRingCat.ofHom ρ))
    (_ : g ≫ extCurveι f φ = extCurveι f φ')
    (x : picDegZero (extCurveπ f φ)) (x' : picDegZero (extCurveπ f φ')),
    pullbackPicardHom g (x : (extCurve f φ).picardGroup) = (x' : (extCurve f φ').picardGroup) →
      aj φ' hφ' (Multiplicative.ofAdd x') = PtsAt.map J ρ h (aj φ hφ (Multiplicative.ofAdd x))

attribute [instance] CurveAJ.grp CurveAJ.comm CurveAJ.abelian

end Defs

section External

variable {K : Type u} [Field K] {C : Scheme.{u}}

/-- **E3**: in characteristic `0` a smooth curve has a point over a finite separable (Galois)
extension: `KLOS.MordellWeil.exists_finite_galois_point`.  (In positive characteristic one needs the
étale-local section theorem, EGA IV 17.16.3, since closed points can have inseparable residue
fields; all uses here are in characteristic `0`.) -/
theorem exists_finite_separable_point [CharZero K] (f : C ⟶ Spec (CommRingCat.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K')
      (_ : Algebra.IsSeparable K K'),
      ∃ σ : Spec (CommRingCat.of K') ⟶ KLOS.MordellWeil.baseChangeCurve K' f,
        σ ≫ KLOS.MordellWeil.baseChangeHom K' f = 𝟙 _ := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := KLOS.MordellWeil.curve_instances K C f h1 h2 h3
  obtain ⟨L, _, _, _, _, σ, hσ⟩ := KLOS.MordellWeil.exists_finite_galois_point K C f
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, σ, hσ⟩

end External

end KLOS.Neron.Spec

end
