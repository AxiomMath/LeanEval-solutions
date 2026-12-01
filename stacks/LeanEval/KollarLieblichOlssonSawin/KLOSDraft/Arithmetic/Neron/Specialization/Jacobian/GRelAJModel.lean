module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GLangNeronBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GChart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJExtend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericFibre

set_option maxSynthPendingDepth 3

/-!
# Relative Abel–Jacobi models over a general base

Defines the data `ModelAJ` of a relative Abel–Jacobi map from a family of curves `π : T → U`
into a group scheme `J` over `Spec Ab` compatible with all essentially-finite-type field points,
and the subgroup `genDegZero` of Picard classes of degree zero at the generic point. Also
contains auxiliary algebra (`exists_retraction`, spreading of generic sections to sections of
`J` over a Dedekind base). Step of the Lang–Néron descent, see BLUEPRINT-LangNeron.md.

## Main results
* `KLOS.Neron.Spec.G.ringFibre`, `ringFibreMap` : base change of `T` along a ring map, and the
  comparison from field fibres.
* `KLOS.Neron.Spec.G.ModelAJ` : a compatible family of Abel–Jacobi maps.
* `KLOS.Neron.Spec.G.exists_retraction` : a homomorphism `G → ℤ` splits off its kernel.
* `KLOS.Neron.Spec.G.exists_section_of_generic` : over a Dedekind base, a generic point of an
  abelian scheme extends to a global section.
* `KLOS.Neron.Spec.G.genDegZero` : classes of generic degree zero.
* `KLOS.Neron.Spec.G.mem_picDegZero_of_genDegZero` : such classes have degree zero in every
  fibre.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G



section Model

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- `T_R = T ×_U Spec R` for a ring map `ψ : k[X]_f → R` (any ring `R`). -/
abbrev ringFibre (c : Chart p Ab) (π : T ⟶ U) {R : Type u} [CommRing R]
    (ψ : Ab →+* R) : Scheme.{u} :=
  pullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)

/-- The map `T_{s ∘ φ} ⟶ T_R` for a field point `s : R → L` of `R`. -/
def ringFibreMap (c : Chart p Ab) (π : T ⟶ U) {R : Type u} [CommRing R]
    (φ : Ab →+* R) {L : Type u} [Field L] (s : R →+* L) :
    baseFibre c π (s.comp φ) ⟶ ringFibre c π φ :=
  pullback.map π (Spec.map (CommRingCat.ofHom (s.comp φ)) ≫ c.ι) π
    (Spec.map (CommRingCat.ofHom φ) ≫ c.ι) (𝟙 _) (Spec.map (CommRingCat.ofHom s)) (𝟙 _)
    (by simp) (by
      simp only [Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      rfl)

/-- **Field-point Abel–Jacobi data of an abelian scheme, with its algebraicity.**  Besides the data of
`RelAJ` without `Φ` (`aj`, `aj_injective`, `aj_surjective`) this records `aj_spec`, the *specialization
compatibility*: if `x ∈ Pic T` has degree `0` on every fibre and `s ∈ J(A)` restricts at the generic
field point `A → Frac A` to `aj(x|T_K)`, then `s` restricts to `aj_ψ(x|T_ψ)` at **every** field point `ψ`.
(For `J = Pic⁰_{T/A}` this holds since both sides are the image of `x` under `Pic(T) → Pic_{T/A}(A)`.) -/
structure ModelAJ (c : Chart p Ab) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Ab)))) [GrpObj J]
    where
  aj : ∀ {L : Type u} [Field L] (ψ : Ab →+* L), EssFT ψ →
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt J ψ
  aj_injective : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
    Function.Injective (aj ψ hψ)
  aj_surjective : ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _) →
      Function.Surjective (aj ψ hψ)
  aj_spec : ∀ (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : Ab →+* L),
      pullbackPicardHom (baseFibreι c π ψ) x ∈ picDegZero (baseFibreπ c π ψ))
    (s : Sections J),
    PtsAt.ofSection J (algebraMap (Ab) (FractionRing (Ab))) s =
      aj (algebraMap (Ab) (FractionRing (Ab)))
        (essFT_algebraMap_fractionRing _) (Multiplicative.ofAdd ⟨_, hall _⟩) →
    ∀ {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
      PtsAt.ofSection J ψ s = aj ψ hψ (Multiplicative.ofAdd ⟨_, hall ψ⟩)
  /-- **Naturality** of the Abel–Jacobi maps along field extensions `ρ : L → L'`. -/
  aj_natural : ∀ {L L' : Type u} [Field L] [Field L'] (ψ : Ab →+* L)
    (hψ : EssFT ψ) (ρ : L →+* L') (ψ' : Ab →+* L') (hψ' : EssFT ψ')
    (h : ρ.comp ψ = ψ') (x : picDegZero (baseFibreπ c π ψ)) (x' : picDegZero (baseFibreπ c π ψ')),
    pullbackPicardHom (baseFibreMap c π ρ h) (x : (baseFibre c π ψ).picardGroup) =
      (x' : (baseFibre c π ψ').picardGroup) →
      aj ψ' hψ' (Multiplicative.ofAdd x') = PtsAt.map J ρ h (aj ψ hψ (Multiplicative.ofAdd x))
  /-- **Families version of `aj_spec`.**  Let `S` be a domain, regular (e.g. essentially smooth over `A'` via `φ`), `x` a line
  bundle on `T_S` of degree `0` at every field point of `S`, and `σ ∈ J(S)` whose generic point
  `σ_{Frac S}` is the Abel–Jacobi point of `x|_{T_{Frac S}}`.  Then `σ_s = aj_s(x|_{T_s})` at every
  field point `s : S → L`. -/
  aj_fam : ∀ {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (φ : Ab →+* S) (hφe : EssFT φ) (x : (ringFibre c π φ).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (s : S →+* L),
      pullbackPicardHom (ringFibreMap c π φ s) x ∈ picDegZero (baseFibreπ c π (s.comp φ)))
    (σ : PtsAt J φ),
    PtsAt.map J (algebraMap S (FractionRing S)) rfl σ =
      aj ((algebraMap S (FractionRing S)).comp φ)
        (essFT_comp φ _ (hφe) (essFT_algebraMap_fractionRing S))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap S (FractionRing S))⟩) →
    ∀ {L : Type u} [Field L] (s : S →+* L) (hs : EssFT s),
      PtsAt.map J s rfl σ = aj (s.comp φ) (essFT_comp φ s (hφe) hs)
        (Multiplicative.ofAdd ⟨_, hx s⟩)

end Model




theorem essFT_algebraMap_localization {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (M : Submonoid A) [IsLocalization M R] : EssFT (algebraMap A R) := by
  have : (algebraMap A R).toAlgebra = (inferInstance : Algebra A R) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold EssFT
  rw [this]
  exact Algebra.EssFiniteType.of_isLocalization R M


section Retraction

/-- A homomorphism `g : G → ℤ` has a retraction of `G` onto `ker g` (the image of `g` is free). -/
theorem exists_retraction {G : Type*} [AddCommGroup G] (g : G →+ ℤ) :
    ∃ r : G →+ G, (∀ x, g (r x) = 0) ∧ ∀ x, g x = 0 → r x = x := by
  obtain ⟨⟨d, hd⟩, hgen⟩ := IsAddCyclic.exists_generator (α := g.range)
  obtain ⟨x0, hx0⟩ := hd
  have hdvd : ∀ x, d ∣ g x := by
    intro x
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen ⟨g x, x, rfl⟩)
    exact ⟨n, by simpa [mul_comm] using (congrArg Subtype.val hn).symm⟩
  let t : G →+ G :=
    { toFun := fun x => (g x / d) • x0
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add]
        rw [Int.add_ediv_of_dvd_left (hdvd x), add_smul] }
  refine ⟨AddMonoidHom.id G - t, fun x => ?_, fun x hx => ?_⟩
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, t, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, map_zsmul, hx0, smul_eq_mul]
    rw [Int.ediv_mul_cancel (hdvd x)]; ring
  · simp [t, hx]

end Retraction

section Xi

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  {c : Chart p Ab} {π : T ⟶ U} [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]
  {J : Over (Spec (CommRingCat.of (Ab)))} [GrpObj J]

/-- **(E2; valuative criterion)** On an abelian (proper) scheme `J` over the Dedekind domain
`A = k[X]_f`, every `K`-point extends to a section over `A`: `J(A) = J(K)` (EGA II 7.3.8: at each
height-one prime the point extends to `A_𝔭` by the valuative criterion of properness, hence to a
neighbourhood by finite presentation, and these glue by separatedness; injectivity is
`ofSection_injective_fractionRing`).  Stated for the generic point only.

Proved from `exists_section_of_functionField` (`RelAJExtend.lean`): the valuative criterion at the DVRs
`𝒪_{X,x}`, `spread_out_of_isGermInjective'` and the gluing of partial maps (`Scheme.RationalMap.domain`). -/
theorem exists_section_of_generic [IsDedekindDomain Ab] [IsCommMonObj J] [IsAbelianScheme J]
    (w : PtsAt J (algebraMap (Ab) (FractionRing (Ab)))) :
    ∃ s : Sections J, PtsAt.ofSection J
      (algebraMap (Ab) (FractionRing (Ab))) s = w := by
  obtain ⟨e, he, hfac⟩ := GenericFibre.exists_iso_spec_stalk (U := Spec (CommRingCat.of (Ab)))
    (CommRingCat.of (Ab)) (𝟙 _)
  haveI := he
  have hw : w.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap (Ab)
      (FractionRing (Ab)))) := by
    have := Over.w w
    simpa using this
  have hcomm : (inv e ≫ w.left) ≫ J.hom = (Spec (CommRingCat.of (Ab))).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of (Ab)))) ≫ 𝟙 _ := by
    have h1 : e ≫ (Spec (CommRingCat.of (Ab))).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of (Ab)))) ≫ 𝟙 _ =
        Spec.map (CommRingCat.ofHom (algebraMap (Ab)
          (FractionRing (Ab)))) := by
      simpa using hfac
    rw [Category.assoc, hw]
    exact (IsIso.inv_comp_eq e).2 h1.symm
  obtain ⟨s, hs1, hs2⟩ := exists_section_of_functionField inferInstance J (inv e ≫ w.left) hcomm
  refine ⟨Over.homMk s (by simpa using hs1), ?_⟩
  apply Over.OverMorphism.ext
  show Spec.map (CommRingCat.ofHom (algebraMap (Ab)
      (FractionRing (Ab)))) ≫ s = w.left
  have h1 : e ≫ (Spec (CommRingCat.of (Ab))).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of (Ab)))) =
        Spec.map (CommRingCat.ofHom (algebraMap (Ab)
          (FractionRing (Ab)))) := by
      simpa using hfac
  conv_lhs => rw [← h1]
  rw [Category.assoc, hs2]
  simp

/-- The classes of generic degree `0`: the domain of the global section map. -/
def genDegZero (c : Chart p Ab) (π : T ⟶ U) [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π] : AddSubgroup T.picardGroup :=
  (degAt c π (algebraMap (Ab) (FractionRing (Ab)))).ker

theorem mem_picDegZero_of_genDegZero (hfp : FinitePresentation π)
    {x : T.picardGroup} (hx : x ∈ genDegZero c π)
    {L : Type u} [Field L] (ψ : Ab →+* L) :
    pullbackPicardHom (baseFibreι c π ψ) x ∈ picDegZero (baseFibreπ c π ψ) := by
  rw [mem_picDegZero_iff_degAt, degAt_eq_degAt c π hfp ψ
    (algebraMap (Ab) (FractionRing (Ab)))]
  exact hx

/-- **The global section map** `Ξ : {x | deg x = 0} → J(A)`, a homomorphism with `Ξ(x)|ψ = aj_ψ(x|T_ψ)`
at every field point `ψ`. -/
theorem exists_Xi [IsDedekindDomain Ab] (hfp : FinitePresentation π)
    [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c π J) :
    ∃ Ξ : Multiplicative (genDegZero c π) →* Sections J,
      ∀ (x : genDegZero c π) {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ),
        PtsAt.ofSection J ψ (Ξ (Multiplicative.ofAdd x)) =
          M.aj ψ hψ (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup),
            mem_picDegZero_of_genDegZero hfp x.2 ψ⟩) := by
  set ψK := algebraMap (Ab) (FractionRing (Ab))
  have hall : ∀ x : genDegZero c π, ∀ {L : Type u} [Field L] (ψ : Ab →+* L),
      pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈
        picDegZero (baseFibreπ c π ψ) := fun x _ _ ψ => mem_picDegZero_of_genDegZero hfp x.2 ψ
  have hex : ∀ x : genDegZero c π, ∃ s : Sections J, PtsAt.ofSection J ψK s =
      M.aj ψK (essFT_algebraMap_fractionRing _) (Multiplicative.ofAdd ⟨_, hall x ψK⟩) := fun x =>
    exists_section_of_generic _
  choose S hS using hex
  have hspec : ∀ (x : genDegZero c π) {L : Type u} [Field L] (ψ : Ab →+* L)
      (hψ : EssFT ψ),
      PtsAt.ofSection J ψ (S x) = M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hall x ψ⟩) :=
    fun x _ _ ψ hψ =>
    M.aj_spec (x : T.picardGroup) (fun ψ' => hall x ψ') (S x) (hS x) ψ hψ
  refine ⟨MonoidHom.mk' (fun x => S (Multiplicative.toAdd x)) ?_, fun x _ _ ψ hψ => hspec x ψ hψ⟩
  intro x y
  show S (Multiplicative.toAdd x + Multiplicative.toAdd y) =
    S (Multiplicative.toAdd x) * S (Multiplicative.toAdd y)
  apply ofSection_injective_fractionRing J
  rw [map_mul (PtsAt.ofSection J ψK), hS, hS, hS, ← map_mul]
  congr 1
  apply congrArg Multiplicative.ofAdd
  exact Subtype.ext (map_add _ _ _)

end Xi

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(JD-c) from the model**: `exists_relAJ` follows from `exists_modelAJ` (E1, `RelAJSpread.lean`) and `exists_section_of_generic`
(E2, valuative criterion): the global section map `Ξ` on classes of generic degree `0` is built in
`exists_Xi`, and `Φ` is `Ξ ∘ r` for a retraction `r` of `P0` onto the classes of generic degree `0`
(`exists_retraction`; by constancy of the degree, `Φ_spec` only concerns classes of generic degree `0`). -/
theorem exists_relAJ_of_model' (h : GSetting k Cb U T cb j π)
    (H : ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (J : Over (Spec (CommRingCat.of Ab'))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c' π J)) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (D : RelAJData c' π) (M : ModelAJ c' π D.J),
      ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ), D.rel.aj ψ hψ = M.aj ψ hψ := by
  obtain ⟨Ab', _, _, _, c', J, g, cm, ab, ⟨M⟩⟩ := H
  haveI := isDedekindDomain_of_chart h c'
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  have hfp : FinitePresentation π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Ξ, hΞ⟩ := exists_Xi hfp M
  set ψK := algebraMap (Ab') (FractionRing (Ab'))
  let gd : degZero c' π →+ ℤ := (degAt c' π ψK).comp (degZero c' π).subtype
  obtain ⟨r, hr0, hr1⟩ := exists_retraction gd
  let r' : degZero c' π →+ genDegZero c' π :=
    AddMonoidHom.codRestrict ((degZero c' π).subtype.comp r) (genDegZero c' π) (fun x => hr0 x)
  refine ⟨Ab', _, _, _, c', {
    J := J
    rel := {
      aj := M.aj
      aj_injective := M.aj_injective
      aj_surjective := M.aj_surjective
      Φ := Ξ.comp (AddMonoidHom.toMultiplicative r')
      Φ_spec := ?_ } }, M, fun _ _ => rfl⟩
  intro L _ ψ hψ x hx
  have hg : gd x = 0 := by
    have := (mem_picDegZero_iff_degAt c' π ψ _).1 hx
    rw [degAt_eq_degAt c' π hfp ψ ψK] at this
    exact this
  have hrx : r' x = ⟨(x : T.picardGroup), hg⟩ := Subtype.ext (by
    have := congrArg Subtype.val (hr1 x hg)
    exact this)
  show PtsAt.ofSection J ψ (Ξ (Multiplicative.ofAdd (r' x))) = _
  rw [hΞ (r' x) ψ hψ]
  simp only [hrx]

/-- **(JD-c) for a given model**: the relative Abel–Jacobi map `Φ : P₀ → 𝒥(Ab')` compatible with
the given `M.aj`. -/
theorem exists_relAJ_Phi (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab']
    [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab') (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
    [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c' π J) :
    ∃ Φ : Multiplicative (degZero c' π) →* Sections J,
      ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ) (x : degZero c' π)
        (hx : pullbackPicardHom (baseFibreι c' π ψ) (x : T.picardGroup) ∈
          picDegZero (baseFibreπ c' π ψ)),
        PtsAt.ofSection J ψ (Φ (Multiplicative.ofAdd x)) =
          M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩) := by
  haveI := isDedekindDomain_of_chart h c'
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  have hfp : FinitePresentation π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Ξ, hΞ⟩ := exists_Xi hfp M
  set ψK := algebraMap (Ab') (FractionRing (Ab'))
  let gd : degZero c' π →+ ℤ := (degAt c' π ψK).comp (degZero c' π).subtype
  obtain ⟨r, hr0, hr1⟩ := exists_retraction gd
  let r' : degZero c' π →+ genDegZero c' π :=
    AddMonoidHom.codRestrict ((degZero c' π).subtype.comp r) (genDegZero c' π) (fun x => hr0 x)
  refine ⟨Ξ.comp (AddMonoidHom.toMultiplicative r'), ?_⟩
  intro L _ ψ hψ x hx
  have hg : gd x = 0 := by
    have := (mem_picDegZero_iff_degAt c' π ψ _).1 hx
    rw [degAt_eq_degAt c' π hfp ψ ψK] at this
    exact this
  have hrx : r' x = ⟨(x : T.picardGroup), hg⟩ := Subtype.ext (by
    have := congrArg Subtype.val (hr1 x hg)
    exact this)
  show PtsAt.ofSection J ψ (Ξ (Multiplicative.ofAdd (r' x))) = _
  rw [hΞ (r' x) ψ hψ]
  simp only [hrx]


/-- **(JD-c) from the model** (forgetting the model). -/
theorem exists_relAJ_of_model (h : GSetting k Cb U T cb j π)
    (H : ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (J : Over (Spec (CommRingCat.of Ab'))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c' π J)) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab'), Nonempty (RelAJData c' π) := by
  obtain ⟨Ab', _, _, _, c', D, _, _⟩ := exists_relAJ_of_model' h H
  exact ⟨Ab', _, _, _, c', ⟨D⟩⟩

end Main

end KLOS.Neron.Spec.G

end
