module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GTraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GNodes

set_option maxSynthPendingDepth 3

/-!
# Relative-Jacobian covers: the interface between the geometry and the glue

`RelJacCover J` packages, for an abelian scheme `J/Spec A` (`A` a domain over `k`), a basic open
`U_g = Spec A_g`, a `GSetting` (smooth projective curve family `π : T ⟶ U` with section `σ`,
compactified base curve `Cb`), the chart `Spec A_g ↪ U`, the relative Jacobian `R.J` with its
Abel–Jacobi model `M` (`PhiLink`), and a homomorphism `φ : R.J ⟶ J|_{A_g}` which is
quasi-surjective on sections (`y ^ m ∈ φ(R.J(A_g))`).  See `BLUEPRINT-LangNeron.md`.

(Design note, lead 2026-11-07: an earlier version asked for a homomorphism `ψ` with `ψ ≫ φ = [m]`.
Over the non-closed field `K = Frac A` such a hom-level quasi-section needs Poincaré reducibility
over `K` (Galois descent of homomorphisms), which the library only has over `K̄`
(`AV.exists_quasi_section`).  The points-level statement is `AV.exists_quasi_section_points`, valid
over any field of characteristic `0`, and suffices for the transfer `hasSTDatum_of_cover`.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- The generic fibre `J_K` of `J/Spec A_g`'s restriction, `K = Frac A_g`. -/
abbrev JgenAt (g : A) (J : Over (Spec (CommRingCat.of A))) :
    Over (Spec (CommRingCat.of (FractionRing (Localization.Away g)))) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap A (FractionRing (Localization.Away g)))))).obj J

instance JgenAt.grp (g : A) (J : Over (Spec (CommRingCat.of A))) [GrpObj J] :
    GrpObj (JgenAt g J) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom
    (algebraMap A (FractionRing (Localization.Away g)))))).mapGrp.obj (.mk J)).grp

/-- **Generic stage of a relative-Jacobian cover**: a `GSetting` over `U = Spec A_g` (smooth
projective curve family `π : T ⟶ U` with section `σ`, whose generic fibre `T_K` has the Jacobian
`G.J` (`CurveAJ`)) and homomorphisms of abelian varieties over `K = Frac A_g`
`φK : G.J ⟶ J_K`, quasi-surjective on `K`-points: `y ^ m ∈ φK(G.J(K))` for every `y ∈ J(K)`
(`J_K` is a quotient of `Jac(T_K)`; `AV.exists_quasi_section_points`). -/
structure GenericCover (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] where
  g : A
  hg : g ≠ 0
  Cb : Scheme.{u}
  U : Scheme.{u}
  T : Scheme.{u}
  cb : Cb ⟶ Spec (CommRingCat.of k)
  j : U ⟶ Cb
  π : T ⟶ U
  h : GSetting k Cb U T cb j π
  [gbase : IsGBase k (Localization.Away g)]
  c : Chart (j ≫ cb) (Localization.Away g)
  σ : U ⟶ T
  hσ : σ ≫ π = 𝟙 U
  G : CurveAJ (baseFibreπ c π (algebraMap (Localization.Away g)
    (FractionRing (Localization.Away g))))
  φK : G.J ⟶ JgenAt g J
  [hφK : IsMonHom φK]
  m : ℕ
  hm : 0 < m
  /-- quasi-surjectivity of `φK` on `K`-points: every `y ∈ J(K)` has `y ^ m ∈ φK(G.J(K))`. -/
  hqs : ∀ y : PtsAt (JgenAt g J) (RingHom.id (FractionRing (Localization.Away g))),
    ∃ x : PtsAt G.J (RingHom.id (FractionRing (Localization.Away g))), x ≫ φK = y ^ m

/-- **Relative-Jacobian cover**: as `GenericCover`, but with the relative Jacobian `R.J/Spec A_g`
(an abelian scheme with `Φ`, `GenericIso` to the Jacobian of the generic curve), its model `M` of
Abel–Jacobi maps with the `Φ`–`aj` link, and the homomorphism `φ` *over `A_g`*, quasi-surjective on
sections. -/
structure RelJacCover (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] where
  g : A
  hg : g ≠ 0
  Cb : Scheme.{u}
  U : Scheme.{u}
  T : Scheme.{u}
  cb : Cb ⟶ Spec (CommRingCat.of k)
  j : U ⟶ Cb
  π : T ⟶ U
  h : GSetting k Cb U T cb j π
  [gbase : IsGBase k (Localization.Away g)]
  c : Chart (j ≫ cb) (Localization.Away g)
  σ : U ⟶ T
  hσ : σ ≫ π = 𝟙 U
  R : RelJacobian h c
  M : ModelAJ c π R.J
  hlink : KLOS.Descent.G.PhiLink h c R M
  φ : R.J ⟶ Jloc g J
  [hφ : IsMonHom φ]
  m : ℕ
  hm : 0 < m
  /-- quasi-surjectivity of `φ` on sections over `A_g`: `y ^ m ∈ φ(R.J(A_g))` for all `y`. -/
  hqs : ∀ y : Sections (Jloc g J), ∃ x : Sections R.J, x ≫ φ = y ^ m

/-- `(B, τ)` is a maximal constant pair of `J̄ = Jbar k J` over `k ⊗[k] Ab` (the form used by
`glue_hfg_algClosed`), for an abelian scheme (group scheme) `J/Spec Ab`. -/
def IsMaxBar {Ab : Type u} [CommRing Ab] [Algebra k Ab] (J : Over (Spec (CommRingCat.of Ab)))
    [GrpObj J] (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k (k ⊗[k] Ab)).obj B ⟶ G.Jbar (k := k) k J) : Prop :=
  @IsMaxConstantPair' _ _ _ _ _ (G.Jbar (k := k) k J) (G.Jbar.grp (k := k) k J) B _ τ

attribute [instance] GenericCover.gbase GenericCover.hφK RelJacCover.gbase
  RelJacCover.hφ

end KLOS.Descent

end
