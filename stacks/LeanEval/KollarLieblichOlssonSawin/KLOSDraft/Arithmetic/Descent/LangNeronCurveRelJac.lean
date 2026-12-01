module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveCover
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveGenericTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSteps
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveRelJacAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveSpread

set_option maxSynthPendingDepth 3

/-!
# Sub-lemma F-b: relative Jacobian of a generic cover, homomorphisms spread over `A_g`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  TensorProduct KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.G

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J]

/-- The restriction of `J/Spec A` along a ring map `a : A → Ab'`. -/
abbrev JpullAt {Ab' : Type u} [CommRing Ab'] (a : A →+* Ab') (J : Over (Spec (CommRingCat.of A))) :
    Over (Spec (CommRingCat.of Ab')) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj J

instance JpullAt.grp {Ab' : Type u} [CommRing Ab'] (a : A →+* Ab')
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] : GrpObj (JpullAt a J) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom a))).mapGrp.obj (.mk J)).grp

/-- A ring map compatible with the charts (`c'.ι = Spec g ≫ c.ι`) is `k`-linear. -/
theorem chart_algebraMap_comp {U : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {B B' : Type u}
    [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B'] [IsGBase k B] [IsGBase k B']
    (c : Chart p B) (c' : Chart p B') (g : B →+* B')
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι) (x : k) :
    g (algebraMap k B x) = algebraMap k B' x := by
  have h := c'.comp
  rw [hc, Category.assoc, c.comp, ← Spec.map_comp] at h
  have h2 := Spec.map_injective h
  exact congrArg (fun f => f.hom x) h2

/-- Intermediate form of `RelJacCover`: the chart ring is an arbitrary generalised base `Ab'`
with an open immersion `Spec Ab' ↪ Spec A` (`a : A → Ab'`), instead of `Localization.Away g`.
It is turned into a `RelJacCover` by `RelJacCover.ofGen` (re-chart). -/
structure RelJacCoverGen (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] where
  Ab : Type u
  [ring : CommRing Ab]
  [alg : Algebra k Ab]
  [gbase : IsGBase k Ab]
  a : A →+* Ab
  ha : Function.Injective a
  /-- `a` is a `k`-algebra map. -/
  ha_alg : ∀ x : k, a (algebraMap k A x) = algebraMap k Ab x
  hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom a))
  Cb : Scheme.{u}
  U : Scheme.{u}
  T : Scheme.{u}
  cb : Cb ⟶ Spec (CommRingCat.of k)
  j : U ⟶ Cb
  π : T ⟶ U
  h : GSetting k Cb U T cb j π
  c : Chart (j ≫ cb) Ab
  σ : U ⟶ T
  hσ : σ ≫ π = 𝟙 U
  R : RelJacobian h c
  M : ModelAJ c π R.J
  hlink : KLOS.Descent.G.PhiLink h c R M
  φ : R.J ⟶ JpullAt a J
  [hφ : IsMonHom φ]
  m : ℕ
  hm : 0 < m
  /-- quasi-surjectivity of `φ` on sections over `Ab`. -/
  hqs : ∀ y : Sections (JpullAt a J), ∃ x : Sections R.J, x ≫ φ = y ^ m

attribute [instance] RelJacCoverGen.ring RelJacCoverGen.alg RelJacCoverGen.gbase
  RelJacCoverGen.hφ

/-- Rational points are dense in any locally finite type `k`-scheme, `k = k̄` (Nullstellensatz). -/
theorem ratPtDense_of_isAlgClosed [IsAlgClosed k] {U : Scheme.{u}} (p : U ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] : RatPtDense p := by
  intro W hW
  obtain ⟨x, hx⟩ := hW
  obtain ⟨V, hV, hxV, hVW⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens (show x ∈ W from hx)
  have hVa : IsAffineOpen V := hV
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  let g : Spec Γ(U, V) ⟶ Spec (CommRingCat.of k) := hVa.fromSpec ≫ p
  let φ : CommRingCat.of k ⟶ Γ(U, V) := Spec.preimage g
  letI : Algebra k Γ(U, V) := φ.hom.toAlgebra
  have hg : Spec.map φ = g := Spec.map_preimage g
  haveI : LocallyOfFiniteType g := by
    haveI : LocallyOfFiniteType hVa.fromSpec := inferInstance
    dsimp only [g]; infer_instance
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := hg ▸ inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  haveI : Algebra.FiniteType k Γ(U, V) := hft
  obtain ⟨ψ⟩ := nonempty_algHom_of_isAlgClosed (k := k) (R := Γ(U, V))
  refine ⟨⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hVa.fromSpec, ?_⟩, ?_⟩
  · rw [Category.assoc]
    change _ ≫ g = _
    rw [← hg, ← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of k)
    ext a
    exact ψ.commutes a
  · apply hVW
    have : (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hVa.fromSpec).base default
        ∈ Set.range hVa.fromSpec.base := ⟨_, rfl⟩
    rwa [hVa.range_fromSpec] at this

/-- An open immersion `Spec B ↪ Spec A` preserves `Krull dimension ≤ 1`.

Proof: every prime `q` of `B` is `a⁻¹`-related to a prime `p` of `A` with `B_q ≅ A_p` (open
immersion = local isomorphism, `IsOpenImmersion` on stalks), so `height q = height p ≤ 1`. -/
theorem krullDimLE_one_of_isOpenImmersion {B : Type u} [CommRing B] (a : A →+* B)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom a))] [Ring.KrullDimLE 1 A] :
    Ring.KrullDimLE 1 B := by
  have hemb : Topology.IsEmbedding (PrimeSpectrum.comap a) :=
    (Scheme.Hom.isOpenEmbedding (Spec.map (CommRingCat.ofHom a))).isEmbedding
  have h := hemb.isInducing.topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  rw [Ring.krullDimLE_iff] at *
  exact h.trans ‹_›

/-- **Spreading a homomorphism of abelian schemes out of the generic fibre, with quasi-surjectivity
on sections.**  Let `B` be a regular `k`-domain of finite type (`IsGBase`) of dimension `≤ 1` with
fraction field `K`, `X/B` and `Y/A` abelian schemes, `a : A → B`.  If `φK : X_K → Y_K` is a
homomorphism, quasi-surjective on `K`-points (`y ^ m ∈ φK(X(K))`), then it is the generic fibre of a
homomorphism `φ` over some localization `B_s`, `s ≠ 0`, and `φ` is quasi-surjective on sections over
`B_s`.

Proof: EGA IV 8.8.2 (`Stacks.AlgebraicGeometry.ModuleLimits.exists_map_of_pullback_of_isLimit`, for
`Spec K = lim Spec B_s`) for the morphism; the identity `φ(xy) = φ x φ y` holds on the generic fibre
hence at some finite stage (part (3) of the same theorem, `X×X` and `X` are quasi-compact
quasi-separated).  Quasi-surjectivity: `B_s` is a Noetherian normal domain of dimension `≤ 1`
(regular ⇒ normal), so sections of `X|_{B_s}`, `Y|_{B_s}` are the `K`-points
(`E123.sections_bijective_of_dim_le_one`, E123Model.lean:40), compatibly with `φ` / `φK`
(the generic fibre of `φ` is `φK`). -/
theorem exists_spread_homs {B : Type u} [CommRing B] [Algebra k B] [IsGBase k B]
    [Ring.KrullDimLE 1 B] (a : A →+* B)
    (X : Over (Spec (CommRingCat.of B))) [GrpObj X] [IsCommMonObj X] [IsAbelianScheme X]
    (Y : Over (Spec (CommRingCat.of A))) [GrpObj Y] [IsCommMonObj Y] [IsAbelianScheme Y]
    (φK : JpullAt (algebraMap B (FractionRing B)) X ⟶ JpullAt ((algebraMap B (FractionRing B)).comp a) Y)
    [IsMonHom φK] (m : ℕ)
    (hqsK : ∀ y : PtsAt (JpullAt ((algebraMap B (FractionRing B)).comp a) Y)
        (RingHom.id (FractionRing B)),
      ∃ x : PtsAt (JpullAt (algebraMap B (FractionRing B)) X) (RingHom.id (FractionRing B)),
        x ≫ φK = y ^ m) :
    ∃ (s : B) (_ : s ≠ 0) (φ : JpullAt (algebraMap B (Localization.Away s)) X ⟶
        JpullAt ((algebraMap B (Localization.Away s)).comp a) Y) (_ : IsMonHom φ),
      ∀ y : Sections (JpullAt ((algebraMap B (Localization.Away s)).comp a) Y),
        ∃ x : Sections (JpullAt (algebraMap B (Localization.Away s)) X), x ≫ φ = y ^ m := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : IsIntegrallyClosed B := IsRegularRing.isIntegrallyClosed _
  exact exists_spread_homs_of_core a X Y φK m hqsK

/-- **Restriction of the relative Jacobian data to a localization `Ab_s`**: `R.J` is replaced by its
pullback, `Φ` by its image under `Sections J → Sections (J|_{Ab_s})`, the model `M` and the link
`PhiLink` are restricted along the localization. -/
theorem RelJacobian.exists_restrict {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
    {j : U ⟶ Cb} {π : T ⟶ U} (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab]
    [Algebra k Ab] [IsGBase k Ab] [IsAlgClosed k] (c : Chart (j ≫ cb) Ab) (R : RelJacobian h c)
    (M : ModelAJ c π R.J) (hlink : KLOS.Descent.G.PhiLink h c R M) (s : Ab) (hs : s ≠ 0)
    [IsGBase k (Localization.Away s)] :
    ∃ (R' : RelJacobian h (c.restrict s)) (M' : ModelAJ (c.restrict s) π R'.J)
      (_ : KLOS.Descent.G.PhiLink h (c.restrict s) R' M')
      (e : R'.J ≅ JpullAt (algebraMap Ab (Localization.Away s)) R.J), IsMonHom e.hom := by
  haveI := h.smooth
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : Flat π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  have hfp : FinitePresentation π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨M', hl'⟩ := KLOS.Neron.Spec.G.ModelAJ.exists_restrictAlg
    (Ab' := Localization.Away s) h hfp R M hlink s
  refine ⟨R.restrictAlg (Ab' := Localization.Away s) h hfp s, M', hl',
    Iso.refl _, ?_⟩
  exact (inferInstance : IsMonHom (𝟙 (JpullAt (algebraMap Ab (Localization.Away s)) R.J)))

/-- **Transport of the generic homomorphism along `GenericIso`.**  The homomorphism `φK : G.J → J_K`
gives a homomorphism `φ' : 𝒥_{K'} → J_{K'}`, `K' = Frac Ab'` (`g : A_g ↪ Ab'` induces
`K ≅ K'`; `GenericIso` is an isomorphism of the generic fibre of `𝒥` with `G.J`, by Yoneda / Weil's
extension of rational maps to abelian varieties), and the points-level quasi-surjectivity `X.hqs`
transports to `φ'` (points over isomorphic fields, `PtsAt.map` along `K ≅ K'`).  The extra
hypothesis that `Spec g` is an open immersion gives `K ≅ K'`
(`exists_fractionRing_equiv_of_isOpenImmersion`); the scheme-level isomorphism comes from Weil's
theorem `weil_iso_of_pts`. -/
theorem GenericCover.exists_generic_homs (X : GenericCover k J) {Ab' : Type u} [CommRing Ab']
    [Algebra k Ab'] [IsGBase k Ab'] (g : Localization.Away X.g →+* Ab') (hg : Function.Injective g)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom g))]
    (𝒥 : Over (Spec (CommRingCat.of Ab'))) [GrpObj 𝒥] [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    (E : GenericIso X.c X.π X.G g 𝒥) :
    ∃ (φ' : JpullAt (algebraMap Ab' (FractionRing Ab')) 𝒥 ⟶
        JpullAt ((algebraMap Ab' (FractionRing Ab')).comp
          (g.comp (algebraMap A (Localization.Away X.g)))) J) (_ : IsMonHom φ'),
      ∀ y : PtsAt (JpullAt ((algebraMap Ab' (FractionRing Ab')).comp
          (g.comp (algebraMap A (Localization.Away X.g)))) J) (RingHom.id (FractionRing Ab')),
        ∃ x : PtsAt (JpullAt (algebraMap Ab' (FractionRing Ab')) 𝒥) (RingHom.id (FractionRing Ab')),
          x ≫ φ' = y ^ X.m := by
  classical
  haveI := X.gbase
  obtain ⟨e, he⟩ := exists_fractionRing_equiv_of_isOpenImmersion g
  haveI : IsAbelianVariety (FractionRing Ab') (JpullAt (algebraMap Ab' (FractionRing Ab')) 𝒥) :=
    isAbelianVariety_Jgen 𝒥
  haveI := X.G.abelian
  have hφ : ∀ {L : Type u} [Field L] (χ : FractionRing Ab' →+* L),
      (χ.comp e.toRingHom).comp (algebraMap (Localization.Away X.g)
        (FractionRing (Localization.Away X.g))) =
      (χ.comp (algebraMap Ab' (FractionRing Ab'))).comp g := by
    intro L _ χ
    rw [RingHom.comp_assoc, he, RingHom.comp_assoc]
  have hψ : (algebraMap Ab' (FractionRing Ab')).comp
      (g.comp (algebraMap A (Localization.Away X.g))) =
      e.toRingHom.comp (algebraMap A (FractionRing (Localization.Away X.g))) := by
    rw [IsScalarTower.algebraMap_eq A (Localization.Away X.g) (FractionRing (Localization.Away X.g))]
    ext x
    exact (RingHom.congr_fun he (algebraMap A (Localization.Away X.g) x)).symm
  obtain ⟨φ', hφ', hq⟩ := exists_hom_of_transport e.toRingHom J
    (algebraMap A (FractionRing (Localization.Away X.g))) _ hψ e.symm.toRingHom
    (by ext x; simp) (by ext x; simp) X.G.J
    (baseChangeOver (algebraMap Ab' (FractionRing Ab')) 𝒥)
    (fun χ => (ptsPullback (algebraMap Ab' (FractionRing Ab')) 𝒥 χ).trans
      (E.e (χ.comp (algebraMap Ab' (FractionRing Ab'))) (χ.comp e.toRingHom) (hφ χ)))
    (by
      intro L L' _ _ ρ χ χ' h w
      simp only [MulEquiv.trans_apply]
      rw [ptsPullback_map]
      exact E.natural ρ _ _ (hφ χ) _ _ (hφ χ')
        (by rw [← RingHom.comp_assoc, h]) (by rw [← RingHom.comp_assoc, h]) _)
    X.φK X.m X.hqs
  exact ⟨φ', hφ', hq⟩

/-- **F-b1 (relative Jacobian and spreading of the homomorphisms, over a general chart ring).**
From a `GenericCover` produce a `RelJacCoverGen`.

Proof: `k` algebraically closed, so `RatPtDense (j ≫ cb)`.  `exists_relJacobian_g_model_of_curveAJ`
(Neron/Specialization/Jacobian/GNodes.lean:127) applied to `(h, hd, c, G)` gives `Ab'`, a chart
`c'` (`g' : A_g ↪ Ab'`, `c'.ι = Spec g' ≫ c.ι`, so `Spec g'` and `Spec (A → A_g → Ab')` are open
immersions), `R : RelJacobian h c'`, `M : ModelAJ c' π R.J` with the link (`PhiLink`) and
`GenericIso c π G g' R.J`.  The generic hom `φK` (through `GenericIso`, which by Yoneda is an
isomorphism of the generic fibre of `R.J` with `G.J`) is spread out over a localization
`Ab'_s` of `Ab'` (`Weak.Spreading.exists_abelianScheme_spread_general` /
`TraceSpreadMorphism*`; `R.J`, `J` are of finite presentation, so `Hom_K(R.J_K, J_K) =
colim_s Hom_{Ab'_s}`; the homomorphism property holds generically hence on a dense open since
`R.J×R.J` is integral and `J` separated).  Quasi-surjectivity `hqs` on sections over `Ab'_s`: sections
of the abelian schemes `R.J`, `J|_{Ab'_s}` over the regular dimension-`1` domain `Ab'_s` are the
`K`-points (`E123.sections_bijective_of_dim_le_one`, `K = Frac Ab'_s ≅ Frac A_g`), and on `K`-points
it is `X.hqs` transported along `GenericIso` and the field isomorphism.  Then restrict `R, M, hlink, c` to
`Ab'_s` (`Chart.restrict`, GRelAJAway.lean:52) and use `Ab'_s` as the chart ring. -/
theorem RelJacCoverGen.exists_of_genericCover [IsAlgClosed k] [CharZero k] [IsDomain A]
    [Ring.KrullDimLE 1 A] [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (X : GenericCover k J) :
    Nonempty (RelJacCoverGen k J) := by
  classical
  haveI := X.gbase
  haveI : LocallyOfFiniteType (X.j ≫ X.cb) := by
    haveI := X.h.isOpenImmersion
    haveI := X.h.smooth_cb
    infer_instance
  have hd : RatPtDense (X.j ≫ X.cb) := ratPtDense_of_isAlgClosed _
  obtain ⟨Ab', _, _, _, c', g, hg, hc, R, M, E, hlink⟩ :=
    exists_relJacobian_g_model_of_curveAJ X.h hd X.c X.G
  haveI := c'.isOpenImmersion
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom g)) := by
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom g) ≫ X.c.ι) := hc ▸ c'.isOpenImmersion
    haveI := X.c.isOpenImmersion
    exact IsOpenImmersion.of_comp _ X.c.ι
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away X.g)))) :=
    IsOpenImmersion.of_isLocalization X.g
  haveI : Ring.KrullDimLE 1 Ab' := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (g.comp (algebraMap A (Localization.Away X.g))))) := by
      rw [show Spec.map (CommRingCat.ofHom (g.comp (algebraMap A (Localization.Away X.g)))) =
          Spec.map (CommRingCat.ofHom g) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away X.g))) by
        rw [← Spec.map_comp]; rfl]
      infer_instance
    exact krullDimLE_one_of_isOpenImmersion (g.comp (algebraMap A (Localization.Away X.g)))
  obtain ⟨φ', hφ', hqs'⟩ := X.exists_generic_homs g hg R.J E
  obtain ⟨s, hs, φ, hφ, hqs⟩ := exists_spread_homs (k := k)
    (g.comp (algebraMap A (Localization.Away X.g))) R.J J φ' X.m hqs'
  haveI : IsGBase k (Localization.Away s) := isGBase_away (k := k) s hs
  obtain ⟨R', M', hl', e, he⟩ := RelJacobian.exists_restrict X.h c' R M
    (fun {L} _ ψ hψ x hx => hlink x ψ hψ hx) s hs
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Ab' (Localization.Away s)))) :=
    IsOpenImmersion.of_isLocalization s
  have hinj : Function.Injective
      ((algebraMap Ab' (Localization.Away s)).comp (g.comp (algebraMap A (Localization.Away X.g)))) :=
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs)).comp
      (hg.comp (IsLocalization.injective _
        (powers_le_nonZeroDivisors_of_noZeroDivisors X.hg)))
  have hk : ∀ x : k, ((algebraMap Ab' (Localization.Away s)).comp
      (g.comp (algebraMap A (Localization.Away X.g)))) (algebraMap k A x) =
        algebraMap k (Localization.Away s) x := by
    intro x
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply k A (Localization.Away X.g),
      chart_algebraMap_comp X.c c' g hc x,
      ← IsScalarTower.algebraMap_apply k Ab' (Localization.Away s)]
  refine ⟨{ Ab := Localization.Away s
            a := (algebraMap Ab' (Localization.Away s)).comp
              (g.comp (algebraMap A (Localization.Away X.g)))
            ha := hinj
            ha_alg := hk
            hopen := ?_
            Cb := X.Cb, U := X.U, T := X.T, cb := X.cb, j := X.j, π := X.π, h := X.h
            c := c'.restrict s, σ := X.σ, hσ := X.hσ, R := R', M := M', hlink := hl'
            φ := e.hom ≫ φ, m := X.m, hm := X.hm
            hqs := ?_ }⟩
  · have key : ∀ {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
        (f : R₁ →+* R₂) (f' : R₂ →+* R₃),
        Spec.map (CommRingCat.ofHom (f'.comp f)) =
          Spec.map (CommRingCat.ofHom f') ≫ Spec.map (CommRingCat.ofHom f) := by
      intros; rw [← Spec.map_comp]; rfl
    rw [key (g.comp (algebraMap A (Localization.Away X.g))) (algebraMap Ab' (Localization.Away s)),
      key (algebraMap A (Localization.Away X.g)) g]
    infer_instance
  · intro y
    obtain ⟨x, hx⟩ := hqs y
    exact ⟨x ≫ e.inv, by rw [Category.assoc, Iso.inv_hom_id_assoc, hx]⟩

section Homs

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [Algebra k R₁]
  [Algebra k R₂] [Algebra k R₃] [IsDomain R₁] [IsDomain R₂] [IsDomain R₃]

/-- Naturality of `sectionsRestrict` in the group scheme. -/
theorem sectionsRestrict_comp (ι : R₂ →+* R₃) {R J₂ : Over (Spec (CommRingCat.of R₂))}
    [GrpObj R] [GrpObj J₂] (φ : R ⟶ J₂) [IsMonHom φ] (x : Sections R) :
    sectionsRestrict ι J₂ (x ≫ φ) =
      sectionsRestrict ι R x ≫ (Over.pullback (Spec.map (CommRingCat.ofHom ι))).map φ :=
  (sectionsRestrict_comp_map ι φ x).symm

/-- **Sections of an abelian scheme extend from a localisation of a Dedekind-type base**: if `R₃` is the
localisation of the Noetherian normal domain `R₂` of dimension `≤ 1` at `s`, every section of the
abelian scheme `J₂/R₂` restricts surjectively... i.e. `J₂(R₂) → J₂'(R₃)` (`J₂' = J₂ ×_{R₂} R₃`) is
surjective.

Proof: both sides inject into `J₂(K)`, `K = Frac R₂ = Frac R₃` (`ofSection_injective_of_injective`,
`ofSection_injective_fractionRing`) and `J₂(R₂) = J₂(K)` by `E123.sections_bijective_of_dim_le_one`;
`sectionsPullback`/`ptsPullback_ofSection` identify the restriction with the map on `K`-points. -/
theorem sectionsRestrict_surjective_loc {R₂ R₃ : Type u} [CommRing R₂] [CommRing R₃] [IsDomain R₂]
    [Algebra R₂ R₃] (s : R₂) (hs : s ≠ 0) [IsLocalization.Away s R₃] [Ring.KrullDimLE 1 R₂]
    [IsIntegrallyClosed R₂] [IsNoetherianRing R₂] (J₂ : Over (Spec (CommRingCat.of R₂)))
    [GrpObj J₂] [IsCommMonObj J₂] [IsAbelianScheme J₂] :
    Function.Surjective (sectionsRestrict (algebraMap R₂ R₃) J₂) := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors R₂ := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  exact (sectionsRestrict_bijective (Submonoid.powers s) hM J₂).2

include k in
/-- **Base change of the homomorphism `φ` along a tower `R₁ → R₂ → R₃`**: given identifications
`J₂ ≅ σ^* J₁`, `J₃ ≅ (ε σ)^* J₁`, a homomorphism `φ : R ⟶ J₂` base changes to
`ε^* R ⟶ J₃`; if sections of `J₂` over `R₂` restrict surjectively to sections over `R₃`, then
quasi-surjectivity of `φ` on sections is inherited.  (Generalisation of `exists_pullback_homs`.) -/
theorem exists_pullback_homs_tower (σ : R₁ →ₐ[k] R₂) (ε : R₂ →ₐ[k] R₃)
    (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁]
    (J₂ : Over (Spec (CommRingCat.of R₂))) [GrpObj J₂]
    (J₃ : Over (Spec (CommRingCat.of R₃))) [GrpObj J₃]
    (D₁₂ : BaseData σ J₁ J₂) (D₁₃ : BaseData (ε.comp σ) J₁ J₃)
    (R : Over (Spec (CommRingCat.of R₂))) [GrpObj R]
    (φ : R ⟶ J₂) [IsMonHom φ] (m : ℕ)
    (hsurj : Function.Surjective (sectionsRestrict ε.toRingHom J₂))
    (hqs : ∀ y : Sections J₂, ∃ x : Sections R, x ≫ φ = y ^ m) :
    ∃ (φ' : baseChangeOver ε.toRingHom R ⟶ J₃), IsMonHom φ' ∧
      ∀ y : Sections J₃, ∃ x : Sections (baseChangeOver ε.toRingHom R), x ≫ φ' = y ^ m := by
  classical
  let Dρ : BaseData ε J₂ J₃ := D₁₂.ofTower D₁₃
  haveI : IsMonHom Dρ.e.hom := Dρ.isMonHom
  haveI : IsMonHom Dρ.e.inv := inferInstance
  haveI hFφ : IsMonHom ((Over.pullback (specMap ε)).map φ) := KLOS.AV.isMonHom_pullback_map _ φ
  have t1 : IsMonHom ((Over.pullback (specMap ε)).map φ ≫ Dρ.e.inv) :=
    instIsMonHomComp ((Over.pullback (specMap ε)).map φ) Dρ.e.inv
  refine ⟨(Over.pullback (specMap ε)).map φ ≫ Dρ.e.inv, t1, fun y => ?_⟩
  obtain ⟨s, hs⟩ := hsurj (y ≫ Dρ.e.hom)
  obtain ⟨x, hx⟩ := hqs s
  refine ⟨sectionsRestrict ε.toRingHom R x, ?_⟩
  have h1 : sectionsRestrict ε.toRingHom R x ≫ (Over.pullback (specMap ε)).map φ =
      (y ≫ Dρ.e.hom) ^ m := by
    have := sectionsRestrict_comp ε.toRingHom φ x
    rw [hx, map_pow, hs] at this
    exact this.symm
  rw [← Category.assoc, h1]
  have := map_pow (IsMonHom.monoidHom Dρ.e.inv (𝟙_ (Over (Spec (CommRingCat.of R₃))))) (y ≫ Dρ.e.hom) m
  simp only [IsMonHom.monoidHom_apply] at this
  rw [this, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Homs

/-- **F-b2 (re-chart to a principal open of `A`).**  Turn a `RelJacCoverGen` into a `RelJacCover`
whose chart ring is literally `Localization.Away g''`.

Proof: `Spec Ab ↪ Spec A` is an open immersion of integral schemes, so its image is a nonempty open
and contains some `D(g'')`, `g'' ≠ 0` (`A` a domain, `a` injective).  Then `A_{g''} → Ab` is the
open immersion `D(g'') ↪ Spec Ab`; restrict the chart `c`, `R`, `M`, `hlink`, `φ` along it
(`hqs` restricts since sections over `Ab` and over `A_{g''}` are both the `K`-points,
`E123.sections_bijective_of_dim_le_one`)
(`Chart.restrict`, `GenericIso.restrictLoc`, ...: `degZero c π` does not depend on the chart as
`U` is connected and degrees are locally constant); this re-chart is shared with sub-lemma G-a
(`RelJacCover.exists_maxPair`). -/
theorem RelJacCover.ofGen [IsAlgClosed k] [CharZero k] [IsDomain A] [Ring.KrullDimLE 1 A]
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (X : RelJacCoverGen k J) : Nonempty (RelJacCover k J) := by
  classical
  haveI : Nontrivial X.Ab := inferInstance
  haveI := X.hopen
  obtain ⟨g, hg, r, hra, hr⟩ := exists_away_factor X.a X.hopen
  letI : Algebra X.Ab (Localization.Away g) := r.toAlgebra
  haveI : IsScalarTower k X.Ab (Localization.Away g) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show algebraMap k (Localization.Away g) x = r (algebraMap k X.Ab x)
      rw [← X.ha_alg x, ← RingHom.comp_apply r X.a, hra,
        ← IsScalarTower.algebraMap_apply k A (Localization.Away g)]
  haveI hloc : IsLocalization.Away (X.a g) (Localization.Away g) :=
    isLocalization_away_of_openImmersion X.a X.hopen g r hra hr
  have hs : X.a g ≠ 0 := fun h0 => hg (X.ha (by rw [h0, map_zero]))
  haveI : IsGBase k (Localization.Away g) := isGBase_of_isLocalization_away (X.a g) hs
  haveI := X.h.smooth
  have hprop : IsProper X.π := isProper_of_isProjectiveMorphism X.π X.h.projective
  haveI : IsProper X.π := hprop
  haveI : Smooth X.π := SmoothOfRelativeDimension.smooth 1 X.π
  haveI : Flat X.π := inferInstance
  haveI : IsSeparated X.π := inferInstance
  haveI : QuasiSeparated X.π := IsSeparated.instQuasiSeparated X.π
  have hfp : FinitePresentation X.π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨M', hlink'⟩ := KLOS.Neron.Spec.G.ModelAJ.exists_restrictAlg
    (Ab' := Localization.Away g) X.h hfp X.R X.M X.hlink (X.a g)
  let σ : A →ₐ[k] X.Ab := ⟨X.a, fun x => X.ha_alg x⟩
  let ε : X.Ab →ₐ[k] Localization.Away g := IsScalarTower.toAlgHom k _ _
  have hεσ : ε.comp σ = IsScalarTower.toAlgHom k A (Localization.Away g) :=
    AlgHom.ext fun x => RingHom.congr_fun hra x
  let D₁₂ : BaseData σ J (JpullAt X.a J) := ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 (JpullAt X.a J)))⟩
  obtain ⟨D₁₃, -⟩ := BaseData.exists_cast hεσ.symm (locBaseData (k := k) g J)
  haveI : IsCommMonObj (JpullAt X.a J) :=
    KLOS.Neron.Spec.R2.L6.Ab.pullback_isCommMonObj (Spec.map (CommRingCat.ofHom X.a)) J
  haveI : IsAbelianScheme (JpullAt X.a J) :=
    KLOS.Neron.Spec.R2.L6.Ab.isAbelianScheme_pullback (Spec.map (CommRingCat.ofHom X.a)) J
  haveI : IsIntegrallyClosed X.Ab := IsRegularRing.isIntegrallyClosed X.Ab
  haveI : IsNoetherianRing X.Ab := Algebra.FiniteType.isNoetherianRing k X.Ab
  haveI : Ring.KrullDimLE 1 X.Ab := krullDimLE_one_of_isOpenImmersion X.a
  have hsurj : Function.Surjective (sectionsRestrict ε.toRingHom (JpullAt X.a J)) :=
    sectionsRestrict_surjective_loc (X.a g) hs (JpullAt X.a J)
  obtain ⟨φ', hφ', hqs'⟩ := exists_pullback_homs_tower (k := k) σ ε J (JpullAt X.a J)
    (Jloc g J) D₁₂ D₁₃ X.R.J X.φ X.m hsurj X.hqs
  exact ⟨{ g := g
           hg := hg
           Cb := X.Cb
           U := X.U
           T := X.T
           cb := X.cb
           j := X.j
           π := X.π
           h := X.h
           c := X.c.restrictAlg (Ab' := Localization.Away g) (X.a g)
           σ := X.σ
           hσ := X.hσ
           R := X.R.restrictAlg (Ab' := Localization.Away g) X.h hfp (X.a g)
           M := M'
           hlink := hlink'
           φ := φ'
           hφ := hφ'
           m := X.m
           hm := X.hm
           hqs := hqs' }⟩

/-- **F-b (relative Jacobian and spreading of the homomorphisms).**  From a `GenericCover` produce a
`RelJacCover`.

Proof (≈ 4–6 h): `k` algebraically closed, so `RatPtDense (j ≫ cb)` (closed points of a variety over
`k = k̄` are rational and dense).  `exists_relJacobian_g_model_of_curveAJ`
(Neron/Specialization/Jacobian/GNodes.lean:127) applied to `(h, hd, c, G)` gives `Ab'`, a
localization-type chart `c'` (`g' : A_g ↪ Ab'`, `c'.ι = Spec g' ≫ c.ι`), `R : RelJacobian h c'`,
`M : ModelAJ c' π R.J` with `Φ`–`aj` link (`PhiLink`) and `GenericIso c π G g' R.J`.  Then the
generic hom `φK` (through `GenericIso`, an isomorphism of the generic fibre of `R.J` with
`G.J`) is spread out over a further localization (`TraceSpreadMorphism*.lean`,
`Weak.Spreading.exists_abelianScheme_spread_general`) to a hom `φ` over the chart ring, and
quasi-surjectivity passes from `K`-points to sections (`E123.sections_bijective_of_dim_le_one`).  Finally re-chart so
that the chart ring is literally `Localization.Away g''` for some `g'' ≠ 0` of `A` (the chart
`Spec Ab' ↪ Spec A_g` is an open immersion of affine integral schemes with the same fraction field;
shrink to a principal open `D(g'')` inside it and restrict `R, M` (`Chart.restrict`,
GRelAJAway.lean:52, together with `RelJacCover.exists_maxPair`'s restriction machinery); this
rechart is shared with sub-lemma G-a — if convenient, do it there). -/
theorem RelJacCover.exists_of_genericCover [IsAlgClosed k] [CharZero k] [IsDomain A]
    [Ring.KrullDimLE 1 A] [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (X : GenericCover k J) :
    Nonempty (RelJacCover k J) := by
  obtain ⟨Y⟩ := RelJacCoverGen.exists_of_genericCover X
  exact RelJacCover.ofGen Y

end KLOS.Descent

end
