module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.LangNeronBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJExtend
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericFibre

set_option maxSynthPendingDepth 3

/-!
# Model of the relative Abel–Jacobi map, and `exists_relAJ` from a model

Defines `ModelAJ`, the field-point Abel–Jacobi data of an abelian scheme `J` over `A = k[X]_f` for
a smooth proper relative curve `π : T → U` with chart `c`: for every essentially-finite-type field
point `ψ : A → L` a homomorphism `aj ψ` from the degree-zero Picard group of the fibre `T_ψ` to
`J(ψ)` that is injective, surjective when there is a section, natural in `L`, compatible with
specialization (`aj_spec`, `aj_fam`). The `ModelAJ.*Prop` definitions spell out each field.
We then build the global section map `Ξ` from the valuative criterion and deduce `exists_relAJ`
(step JD-c: from `exists_modelAJ` of `RelAJSpread` plus a retraction onto generic degree zero).

## Main results
* `KLOS.Neron.Spec.ringFibre`, `ringFibreMap`, `genPt` : the fibre `T_R` for a ring `R` and the
  generic point of a domain.
* `KLOS.Neron.Spec.ModelAJ` : the model structure.
* `KLOS.Neron.Spec.exists_retraction` : a homomorphism `G → ℤ` has a retraction onto its kernel.
* `KLOS.Neron.Spec.exists_section_of_generic` : (E2, valuative criterion) a `K`-point of an abelian
  scheme over a Dedekind domain `A` extends to a section over `A`.
* `KLOS.Neron.Spec.exists_Xi` : the global section map `Ξ` on classes of generic degree `0`.
* `KLOS.Neron.Spec.exists_relAJ_of_model'`, `exists_relAJ_of_model` : `exists_relAJ` from a model;
  used in `Pieces`, `Nodes`, `GPieces`, `GNodes`, `GRelAJModel`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec



section Model

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}

/-- `T_R = T ×_U Spec R` for a ring map `ψ : k[X]_f → R` (any ring `R`). -/
abbrev ringFibre (c : Chart p f) (π : T ⟶ U) {R : Type u} [CommRing R]
    (ψ : Localization.Away f →+* R) : Scheme.{u} :=
  pullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)

/-- The map `T_{s ∘ φ} ⟶ T_R` for a field point `s : R → L` of `R`. -/
def ringFibreMap (c : Chart p f) (π : T ⟶ U) {R : Type u} [CommRing R]
    (φ : Localization.Away f →+* R) {L : Type u} [Field L] (s : R →+* L) :
    baseFibre c π (s.comp φ) ⟶ ringFibre c π φ :=
  pullback.map π (Spec.map (CommRingCat.ofHom (s.comp φ)) ≫ c.ι) π
    (Spec.map (CommRingCat.ofHom φ) ≫ c.ι) (𝟙 _) (Spec.map (CommRingCat.ofHom s)) (𝟙 _)
    (by simp) (by
      simp only [Category.comp_id, ← Category.assoc, ← Spec.map_comp]
      rfl)

/-- The generic point `A → Frac A`, as a ring map into the `Field` structure on `Frac A`
(stated this way so that elaborating `ModelAJ.aj_spec` avoids an expensive instance unification). -/
abbrev genPt (A : Type u) [CommRing A] [IsDomain A] :
    A →+* @FractionRing A _ := algebraMap A (FractionRing A)

theorem essFT_genPt (A : Type u) [CommRing A] [IsDomain A] :
    @EssFT A (FractionRing A) _ (@Field.toCommRing (FractionRing A) inferInstance)
      (genPt A) :=
  essFT_algebraMap_fractionRing A

/-- The type of the Abel–Jacobi maps `aj` of a `ModelAJ`. -/
abbrev ModelAJ.AjType (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] : Type _ :=
  ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L), EssFT ψ →
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt J ψ

/-- Injectivity of `aj` (the type of `ModelAJ.aj_injective`). -/
def ModelAJ.InjProp (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (aj : ModelAJ.AjType c π J) : Prop :=
  ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
    Function.Injective (aj ψ hψ)

/-- Surjectivity of `aj` when there is a section (the type of `ModelAJ.aj_surjective`). -/
def ModelAJ.SurjProp (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (aj : ModelAJ.AjType c π J) : Prop :=
  ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
    (∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _) →
      Function.Surjective (aj ψ hψ)

/-- Specialization compatibility (the type of `ModelAJ.aj_spec`). -/
def ModelAJ.SpecCompatProp (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    [IsDomain (Localization.Away f)] (aj : ModelAJ.AjType c π J) : Prop :=
  ∀ (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L),
      pullbackPicardHom (baseFibreι c π ψ) x ∈ picDegZero (baseFibreπ c π ψ))
    (s : Sections J),
    PtsAt.ofSection J (genPt (Localization.Away f)) s =
      aj (genPt (Localization.Away f)) (essFT_genPt _)
        (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c π (genPt (Localization.Away f))) x,
          hall (genPt (Localization.Away f))⟩) →
    ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
      PtsAt.ofSection J ψ s = aj ψ hψ (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c π ψ) x, hall ψ⟩)


/-- **Naturality** of the Abel–Jacobi maps along field extensions (the type of `ModelAJ.aj_natural`;
a separate definition keeps the generated structure declarations small). -/
def ModelAJ.NaturalProp (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    (aj : ModelAJ.AjType c π J) : Prop :=
  ∀ {L L' : Type u} [Field L] [Field L'] (ψ : Localization.Away f →+* L)
    (hψ : EssFT ψ) (ρ : L →+* L') (ψ' : Localization.Away f →+* L') (hψ' : EssFT ψ')
    (h : ρ.comp ψ = ψ') (x : picDegZero (baseFibreπ c π ψ)) (x' : picDegZero (baseFibreπ c π ψ')),
    pullbackPicardHom (baseFibreMap c π ρ h) (x : (baseFibre c π ψ).picardGroup) =
      (x' : (baseFibre c π ψ').picardGroup) →
      aj ψ' hψ' (Multiplicative.ofAdd x') = PtsAt.map J ρ h (aj ψ hψ (Multiplicative.ofAdd x))

/-- Families version of `aj_spec` (the type of `ModelAJ.aj_fam`). -/
def ModelAJ.FamProp (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    [IsDomain (Localization.Away f)] (aj : ModelAJ.AjType c π J) : Prop :=
  ∀ {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (φ : Localization.Away f →+* S) (hφe : EssFT φ) (x : (ringFibre c π φ).picardGroup)
    (hx : ∀ {L : Type u} [Field L] (s : S →+* L),
      pullbackPicardHom (ringFibreMap c π φ s) x ∈ picDegZero (baseFibreπ c π (s.comp φ)))
    (σ : PtsAt J φ),
    PtsAt.map J (genPt S) rfl σ =
      aj ((genPt S).comp φ)
        (essFT_comp φ _ (hφe) (essFT_genPt S))
        (Multiplicative.ofAdd ⟨pullbackPicardHom (ringFibreMap c π φ (genPt S)) x, hx (genPt S)⟩) →
    ∀ {L : Type u} [Field L] (s : S →+* L) (hs : EssFT s),
      PtsAt.map J s rfl σ = aj (s.comp φ) (essFT_comp φ s (hφe) hs)
        (Multiplicative.ofAdd ⟨pullbackPicardHom (ringFibreMap c π φ s) x, hx s⟩)


set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **Field-point Abel–Jacobi data of an abelian scheme, with its algebraicity.**  Besides the data of
`RelAJ` without `Φ` (`aj`, `aj_injective`, `aj_surjective`) this records `aj_spec`, the *specialization
compatibility*: if `x ∈ Pic T` has degree `0` on every fibre and `s ∈ J(A)` restricts at the generic
field point `A → Frac A` to `aj(x|T_K)`, then `s` restricts to `aj_ψ(x|T_ψ)` at **every** field point `ψ`.
(For `J = Pic⁰_{T/A}` this holds since both sides are the image of `x` under `Pic(T) → Pic_{T/A}(A)`.) -/
structure ModelAJ (c : Chart p f) (π : T ⟶ U)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]
    [IsDomain (Localization.Away f)] where
  aj : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L), EssFT ψ →
    Multiplicative (picDegZero (baseFibreπ c π ψ)) →* PtsAt J ψ
  aj_injective : ModelAJ.InjProp c π J aj
  aj_surjective : ModelAJ.SurjProp c π J aj
  aj_spec : ModelAJ.SpecCompatProp c π J aj
  /-- **Naturality** of the Abel–Jacobi maps along field extensions `ρ : L → L'`. -/
  aj_natural : ModelAJ.NaturalProp c π J aj

  /-- **Families version of `aj_spec`.**  Let `S` be a domain, regular (e.g. essentially smooth over `A'` via `φ`), `x` a line
  bundle on `T_S` of degree `0` at every field point of `S`, and `σ ∈ J(S)` whose generic point
  `σ_{Frac S}` is the Abel–Jacobi point of `x|_{T_{Frac S}}`.  Then `σ_s = aj_s(x|_{T_s})` at every
  field point `s : S → L`. -/
  aj_fam : ModelAJ.FamProp c π J aj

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

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  {c : Chart p f} {π : T ⟶ U} [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]
  {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

/-- **(E2; valuative criterion)** On an abelian (proper) scheme `J` over the Dedekind domain
`A = k[X]_f`, every `K`-point extends to a section over `A`: `J(A) = J(K)` (EGA II 7.3.8: at each
height-one prime the point extends to `A_𝔭` by the valuative criterion of properness, hence to a
neighbourhood by finite presentation, and these glue by separatedness; injectivity is
`ofSection_injective_fractionRing`).  Stated for the generic point only.

Proved from `exists_section_of_functionField` (`RelAJExtend.lean`): the valuative criterion at the DVRs
`𝒪_{X,x}`, `spread_out_of_isGermInjective'` and the gluing of partial maps (`Scheme.RationalMap.domain`). -/
theorem exists_section_of_generic (hf : f ≠ 0) [IsCommMonObj J] [IsAbelianScheme J]
    (w : haveI := isDomain_away hf
      PtsAt J (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))) :
    haveI := isDomain_away hf
    ∃ s : Sections J, PtsAt.ofSection J
      (algebraMap (Localization.Away f) (FractionRing (Localization.Away f))) s = w := by
  haveI := isDomain_away hf
  haveI : IsDedekindDomain (Localization.Away f) :=
    IsLocalization.isDedekindDomain k[X] (powers_le_nonZeroDivisors_of_noZeroDivisors hf) _
  obtain ⟨e, he, hfac⟩ := GenericFibre.exists_iso_spec_stalk (U := Spec (CommRingCat.of (Localization.Away f)))
    (CommRingCat.of (Localization.Away f)) (𝟙 _)
  haveI := he
  have hw : w.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))) := by
    have := Over.w w
    simpa using this
  have hcomm : (inv e ≫ w.left) ≫ J.hom = (Spec (CommRingCat.of (Localization.Away f))).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of (Localization.Away f)))) ≫ 𝟙 _ := by
    have h1 : e ≫ (Spec (CommRingCat.of (Localization.Away f))).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of (Localization.Away f)))) ≫ 𝟙 _ =
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
          (FractionRing (Localization.Away f)))) := by
      simpa using hfac
    rw [Category.assoc, hw]
    exact (IsIso.inv_comp_eq e).2 h1.symm
  obtain ⟨s, hs1, hs2⟩ := exists_section_of_functionField inferInstance J (inv e ≫ w.left) hcomm
  refine ⟨Over.homMk s (by simpa using hs1), ?_⟩
  apply Over.OverMorphism.ext
  show Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f)))) ≫ s = w.left
  have h1 : e ≫ (Spec (CommRingCat.of (Localization.Away f))).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of (Localization.Away f)))) =
        Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f)
          (FractionRing (Localization.Away f)))) := by
      simpa using hfac
  conv_lhs => rw [← h1]
  rw [Category.assoc, hs2]
  simp

/-- The classes of generic degree `0`: the domain of the global section map. -/
def genDegZero (c : Chart p f) (π : T ⟶ U) [SmoothOfRelativeDimension 1 π] [Flat π] [IsProper π]
    [IsDomain (Localization.Away f)] : AddSubgroup T.picardGroup :=
  (degAt c π (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))).ker

theorem mem_picDegZero_of_genDegZero (hf : f ≠ 0) (hfp : FinitePresentation π)
    [IsDomain (Localization.Away f)] {x : T.picardGroup} (hx : x ∈ genDegZero c π)
    {L : Type u} [Field L] (ψ : Localization.Away f →+* L) :
    pullbackPicardHom (baseFibreι c π ψ) x ∈ picDegZero (baseFibreπ c π ψ) := by
  rw [mem_picDegZero_iff_degAt, degAt_eq_degAt c π hf hfp ψ
    (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))]
  exact hx

/-- **The global section map** `Ξ : {x | deg x = 0} → J(A)`, a homomorphism with `Ξ(x)|ψ = aj_ψ(x|T_ψ)`
at every field point `ψ`. -/
theorem exists_Xi (hf : f ≠ 0) (hfp : FinitePresentation π)
    [IsCommMonObj J] [IsAbelianScheme J]
    [IsDomain (Localization.Away f)] (M : ModelAJ c π J) :
    ∃ Ξ : Multiplicative (genDegZero c π) →* Sections J,
      ∀ (x : genDegZero c π) {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ),
        PtsAt.ofSection J ψ (Ξ (Multiplicative.ofAdd x)) =
          M.aj ψ hψ (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup),
            mem_picDegZero_of_genDegZero hf hfp x.2 ψ⟩) := by
  set ψK := genPt (Localization.Away f)
  have hall : ∀ x : genDegZero c π, ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L),
      pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈
        picDegZero (baseFibreπ c π ψ) := fun x _ _ ψ => mem_picDegZero_of_genDegZero hf hfp x.2 ψ
  have hex : ∀ x : genDegZero c π, ∃ s : Sections J, PtsAt.ofSection J ψK s =
      M.aj ψK (essFT_genPt _) (Multiplicative.ofAdd ⟨_, hall x ψK⟩) := fun x =>
    exists_section_of_generic hf _
  choose S hS using hex
  have hspec : ∀ (x : genDegZero c π) {L : Type u} [Field L] (ψ : Localization.Away f →+* L)
      (hψ : EssFT ψ),
      PtsAt.ofSection J ψ (S x) = M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hall x ψ⟩) :=
    fun x _ _ ψ hψ =>
    M.aj_spec (x : T.picardGroup) (fun ψ' => hall x ψ') (S x) (hS x) ψ hψ
  refine ⟨MonoidHom.mk' (fun x => S (Multiplicative.toAdd x)) ?_, fun x _ _ ψ hψ => hspec x ψ hψ⟩
  intro x y
  show S (Multiplicative.toAdd x + Multiplicative.toAdd y) =
    S (Multiplicative.toAdd x) * S (Multiplicative.toAdd y)
  apply ofSection_injective_fractionRing J
  have hm : ∀ a b : Sections J, PtsAt.ofSection J ψK (a * b) =
      PtsAt.ofSection J ψK a * PtsAt.ofSection J ψK b := fun a b => map_mul _ a b
  have hmid : M.aj ψK (essFT_genPt _) (Multiplicative.ofAdd ⟨_, hall (Multiplicative.toAdd x +
        Multiplicative.toAdd y) ψK⟩) =
      M.aj ψK (essFT_genPt _) (Multiplicative.ofAdd ⟨_, hall (Multiplicative.toAdd x) ψK⟩) *
        M.aj ψK (essFT_genPt _) (Multiplicative.ofAdd ⟨_, hall (Multiplicative.toAdd y) ψK⟩) := by
    rw [← map_mul]
    congr 1
    apply congrArg Multiplicative.ofAdd
    exact Subtype.ext (map_add _ _ _)
  exact (hS _).trans (hmid.trans ((congrArg₂ (· * ·) (hS _).symm (hS _).symm).trans (hm _ _).symm))

end Xi

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(JD-c) from the model**: `exists_relAJ` follows from `exists_modelAJ` (E1, `RelAJSpread.lean`) and `exists_section_of_generic`
(E2, valuative criterion): the global section map `Ξ` on classes of generic degree `0` is built in
`exists_Xi`, and `Φ` is `Ξ ∘ r` for a retraction `r` of `P0` onto the classes of generic degree `0`
(`exists_retraction`; by constancy of the degree, `Φ_spec` only concerns classes of generic degree `0`). -/
theorem exists_relAJ_of_model' (h : Setting k U T j π)
    (Q : ∀ {f' : k[X]}, Chart (j ≫ P1.toSpec k) f' → Prop)
    (H : ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f') (_ : Q c')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf'))) :
    ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f') (_ : Q c')
      (D : RelAJData c' π),
      haveI := isDomain_away hf'
      Nonempty (ModelAJ c' π D.J) := by
  obtain ⟨f', hf', c', hQ, J, g, cm, ab, ⟨M⟩⟩ := H
  haveI := isDomain_away hf'
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  have hfp : FinitePresentation π := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨Ξ, hΞ⟩ := exists_Xi hf' hfp M
  set ψK := algebraMap (Localization.Away f') (FractionRing (Localization.Away f'))
  let gd : degZero c' π →+ ℤ := (degAt c' π ψK).comp (degZero c' π).subtype
  obtain ⟨r, hr0, hr1⟩ := exists_retraction gd
  let r' : degZero c' π →+ genDegZero c' π :=
    AddMonoidHom.codRestrict ((degZero c' π).subtype.comp r) (genDegZero c' π) (fun x => hr0 x)
  refine ⟨f', hf', c', hQ, {
    J := J
    rel := {
      aj := M.aj
      aj_injective := M.aj_injective
      aj_surjective := M.aj_surjective
      Φ := Ξ.comp (AddMonoidHom.toMultiplicative r')
      Φ_spec := ?_ } }, ⟨M⟩⟩
  intro L _ ψ hψ x hx
  have hg : gd x = 0 := by
    have := (mem_picDegZero_iff_degAt c' π ψ _).1 hx
    rw [degAt_eq_degAt c' π hf' hfp ψ ψK] at this
    exact this
  have hrx : r' x = ⟨(x : T.picardGroup), hg⟩ := Subtype.ext (by
    have := congrArg Subtype.val (hr1 x hg)
    exact this)
  show PtsAt.ofSection J ψ (Ξ (Multiplicative.ofAdd (r' x))) = _
  rw [hΞ (r' x) ψ hψ]
  simp only [hrx]

/-- **(JD-c) from the model** (forgetting the model). -/
theorem exists_relAJ_of_model (h : Setting k U T j π)
    (H : ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf'))) :
    ∃ (f' : k[X]) (_ : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f'), Nonempty (RelAJData c' π) := by
  obtain ⟨f', hf', c', _, D, _⟩ := exists_relAJ_of_model' h (fun _ => True)
    (by
      obtain ⟨f', hf', c', J, g, cm, ab, hM⟩ := H
      exact ⟨f', hf', c', trivial, J, g, cm, ab, hM⟩)
  exact ⟨f', hf', c', ⟨D⟩⟩

end Main

end KLOS.Neron.Spec

end
