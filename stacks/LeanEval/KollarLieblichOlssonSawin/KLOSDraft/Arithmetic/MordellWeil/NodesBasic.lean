module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Curve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Point
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Small.Pullback
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom

set_option maxSynthPendingDepth 3

/-!
# Bridges and reductions for node N2b (light part of `Nodes.lean`)

See `blueprint/B-mordellWeil.md` for the dependency graph and difficulty estimates.

Structure:
* `B0`–`B1` bridge the hypotheses of `KLOS.Neron.pic_fg_of_curve` to those of StacksDraft's curve
  Picard theory (`schemePicard`, `picardDegree`, `IsCurve`, ...).
* `R1`–`R2` reduce to `Pic⁰` of a *pointed* curve over a finite Galois extension.
* `M-MW` is the Mordell–Weil theorem for pointed curves over fields f.g. over `ℚ`; it is proved
  from `M-weak` (weak Mordell–Weil), `M-ht` (a Néron–Tate-type height with Northcott) and the
  proved descent lemma `fg_of_height_descent`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil

/-! ### Bridges -/

/-- The base change `C_L = C ×_K Spec L` of a `K`-scheme to an extension field `L`. -/
abbrev baseChangeCurve {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of K)) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- The structure morphism `C_L ⟶ Spec L`. -/
abbrev baseChangeHom {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {C : Scheme.{u}} (f : C ⟶ Spec (.of K)) : baseChangeCurve L f ⟶ Spec (.of L) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- (B0) A smooth relative-dimension-1 projective morphism to `Spec K` with geometrically
connected fibres is a smooth projective geometrically irreducible curve in the sense of
StacksDraft. -/
theorem curve_instances (K : Type u) [Field K] (C : Scheme.{u}) (f : C ⟶ Spec (.of K))
    (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    IsCurve K f ∧ IsProper f ∧ Smooth f ∧ GeometricallyIrreducible f ∧
      IsProjectiveVariety K f :=
  Small.curve_instances' K C f h1 h2 h3

/-- (B1) The two spellings of the Picard group agree. -/
theorem nonempty_picardGroup_addEquiv (X : Scheme.{u}) :
    Nonempty (X.picardGroup ≃+ schemePicard X) :=
  Small.nonempty_picardGroup_addEquiv' X

/-! ### Reductions -/

/-- (B2) The hypotheses of `pic_fg_of_curve` are stable under extension of the base field. -/
theorem baseChange_hyps (K L : Type u) [Field K] [Field L] [Algebra K L] (C : Scheme.{u})
    (f : C ⟶ Spec (.of K)) (h1 : SmoothOfRelativeDimension 1 f) (h2 : IsProjectiveMorphism f)
    (h3 : KLOS.Neron.GeomConnectedFibres f) :
    SmoothOfRelativeDimension 1 (baseChangeHom L f) ∧ IsProjectiveMorphism (baseChangeHom L f) ∧
      KLOS.Neron.GeomConnectedFibres (baseChangeHom L f) :=
  Small.baseChange_hyps' f h1 h2 h3

/-- (R2) Pullback along a finite Galois base change of a geometrically connected proper curve is
injective on `Pic` and preserves degrees (Hilbert 90: `H¹(Gal(L/K), L^×) = 0` and
`H⁰(C_L, 𝒪^×) = L^×`; degrees: `picardDegree_schemePullbackClass_of_isPullback`). -/
theorem exists_picard_pullback_injective (K L : Type u) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (C : Scheme.{u}) (f : C ⟶ Spec (.of K))
    [IsCurve K f] [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    (hdim : topologicalKrullDim C ≤ 1)
    [IsCurve L (baseChangeHom L f)] [IsProper (baseChangeHom L f)]
    (hdim' : topologicalKrullDim (baseChangeCurve L f) ≤ 1) :
    ∃ ι : schemePicard C →+ schemePicard (baseChangeCurve L f),
      Function.Injective ι ∧
        ∀ x, picardDegree L (baseChangeHom L f) hdim' (ι x) = picardDegree K f hdim x :=
  Small.exists_picard_pullback_injective' K L C f hdim hdim'

/-- (R1) A smooth curve over a field of characteristic `0` acquires a rational point over a finite
Galois extension (a closed point has a finite separable residue field). -/
theorem exists_finite_galois_point (K : Type u) [Field K] [CharZero K] (C : Scheme.{u})
    (f : C ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      ∃ σ : Spec (.of L) ⟶ baseChangeCurve L f, σ ≫ baseChangeHom L f = 𝟙 _ :=
  Small.exists_finite_galois_point' K C f

end KLOS.MordellWeil

end
