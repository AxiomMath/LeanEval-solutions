module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Statements
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F2W4.Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.F2W4.Mu
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.BaseU
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible

set_option maxSynthPendingDepth 3

/-!
# Route (B) for Lang–Néron route F: constructibility instead of the relative Jacobian

See `blueprint/B-LNT-F2.md`.  F1/F2 are replaced by
* **F1'** (`finite_etaleH_of_isConstructibleAbelianSheaf_of_isSeparated` in `F1W1.lean`, Freitag–Kiehl I.5.3 a)):
  `H^q(X, F)` is finite for every `q` when `F` is a constructible (torsion prime to the
  characteristic) abelian sheaf on a scheme `X` of finite type over a separably closed field with
  `dim X ≤ 1`;
* **F2'** (`isConstructible_higherDirectImage_muLift`): `R^q π_* μ_ℓ` is constructible for
  `π : T ⟶ U` of the Setting (Freitag–Kiehl I.8.10 + bridge `R^q f_! = R^q f_*` for proper `f`).

Together with Weil's `IsConstructibleAbelianSheaf.subsingleton_sheafH_of_two_le_of_isAffine`
(`H^q = 0`, `q ≥ 2`, constructible on an affine curve) all Leray `E₂^{p,q}` with `p + q = 2` are
finite, which is what F3 needs.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe t u

namespace KLOS.Descent.Lnt

section F2prime

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (B : BigEtaleSite.{u}) (T U : B.Scheme) (π : T ⟶ U) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}]

/-- `μ_ℓ` on `T` (lifted to `AddCommGrpCat.{u+1}`) is a constructible sheaf (it is finite locally
constant: `μ_ℓ ≅ ℤ/ℓ` over an algebraically closed field of characteristic `0`). -/
theorem isConstructibleAbelianSheaf_muLift {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U.obj ⟶ Cb} (h : GSetting k Cb U.obj T.obj cb j π.hom) :
    IsConstructibleAbelianSheaf B T (muLift B ℓ T) :=
  haveI := isFiniteLocallyConstant_muLift (k := k) B ℓ T (π.hom ≫ j ≫ cb)
  isConstructibleAbelianSheaf_of_isFiniteLocallyConstant B T (muLift B ℓ T)

/-- **F2'.** For `π : T ⟶ U` as in the Setting, every `R^q π_* μ_ℓ` is a constructible abelian
sheaf on `U`.  (From `isConstructibleAbelianSheaf_higherDirectImageProperSupport` with the
identity compactification of the proper morphism `π`, plus the bridge
`R^q π_! ≅ R^q π_*` between Weil's module/derived formalism and `BigEtaleSite.higherDirectImage`.) -/
theorem isConstructibleAbelianSheaf_higherDirectImage_muLift {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U.obj ⟶ Cb}
    (h : GSetting k Cb U.obj T.obj cb j π.hom) (q : ℕ) :
    IsConstructibleAbelianSheaf B U
      ((BigEtaleSite.higherDirectImage.{u + 1} B π q).obj (muLift B ℓ T)) := by
  haveI := isProper_of_isProjectiveMorphism π.hom h.projective
  haveI : Smooth π.hom := haveI := h.smooth; SmoothOfRelativeDimension.smooth 1 π.hom
  haveI : LocallyOfFinitePresentation π.hom := inferInstance
  haveI := h.noetherianSpace_U
  haveI := h.isLocallyNoetherian_U
  haveI : QuasiSeparatedSpace U.obj := IsLocallyNoetherian.quasiSeparatedSpace
  exact isConstructibleAbelianSheaf_higherDirectImage_of_isProper B π (muLift B ℓ T)
    (isConstructibleAbelianSheaf_muLift B T U π ℓ h) q

end F2prime

end KLOS.Descent.Lnt

end
