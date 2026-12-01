module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueCRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianCompat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RestrictSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianKer

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Stage-level relative Jacobian data `RelJacobianK h c R L` for finitely generated `L / k`

Breakdown of `relJacobian_stage` (see `RelJacobianBC.lean`) into sorried sub-leaves.

**Statement problem (reported to the lead).**  `RelJacobian h c` records only `J`, `Φ` and three
properties, *not* the Abel–Jacobi data `ModelAJ c π J` (`aj`, `aj_spec`, `aj_natural`, `aj_fam`)
needed to define `Φ_L`.  Hence the sub-leaves below take `M : ModelAJ c π R.J` as an extra
hypothesis; `relJacobian_stage_of_model` is the version with `M`.

Notation: `A = k[X]_f`, `S = L ⊗_k A = L[X]_f` (a Dedekind domain, in particular a regular domain
essentially of finite type over `A` when `L/k` is finitely generated), `ψ_L = inclA f L : A → S`,
`T_S = relFibre c π ψ_L`, and `toTL : T_S ⟶ T_L`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
  KLOS.Descent KLOS.Descent.Glue

universe u

namespace KLOS.Descent.Stage

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f : k[X]} (h : Setting k U T j π) (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c)
  (L : Type u) [Field L] [Algebra k L]

/-- `T_{L ⊗ A} ⟶ T_L`. -/
def toTL : relFibre c π (inclA f L) ⟶ baseChangeK (j ≫ P1.toSpec k) π L :=
  toBaseChange (π := π) c L (inclA f L) (algebraMap L _) (incA_compat L)

/-- `P0_L`: classes of `Pic T_L` of degree `0` on every fibre of `T_{L⊗A} → Spec (L ⊗ A)`. -/
def stageP0 : AddSubgroup (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup :=
  (famDegZero c π (inclA f L)).comap (pullbackPicardHom (toTL (π := π) c L))

variable {c R L}

theorem mem_famDegZero_of_stageP0 (x : stageP0 (π := π) c L) :
    pullbackPicardHom (toTL (π := π) c L) (x : _) ∈ famDegZero c π (inclA f L) := x.2

/-- The class of `x ∈ P0_L` on the generic fibre `T_{Frac S}`, as an element of `Pic⁰`. -/
def genCls [IsDomain (L ⊗[k] Localization.Away f)] (x : stageP0 (π := π) c L) :
    Multiplicative (picDegZero (baseFibreπ c π ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)))) :=
  Multiplicative.ofAdd
    ⟨pullbackPicardHom (fibreMap c π (inclA f L) (algebraMap _
        (FractionRing (L ⊗[k] Localization.Away f))))
      (pullbackPicardHom (toTL (π := π) c L) (x : _)),
      mem_picDegZero_of_famDegZero' c π _ (mem_famDegZero_of_stageP0 x) _⟩

theorem genCls_add [IsDomain (L ⊗[k] Localization.Away f)] (x y : stageP0 (π := π) c L) :
    genCls (c := c) (L := L) (x + y) = genCls x * genCls y := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  simp only [genCls, toAdd_ofAdd, toAdd_mul]
  exact (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)

theorem genCls_zero [IsDomain (L ⊗[k] Localization.Away f)] :
    genCls (c := c) (L := L) (0 : stageP0 (π := π) c L) = 1 := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  simp only [genCls, toAdd_ofAdd, toAdd_one]
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- The generic Abel–Jacobi value `aj_{Frac S}(x|_{T_{Frac S}})` of `x ∈ P0_L`. -/
def genAJ [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (Localization.Away f)]
    {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J] (M : ModelAJ c π J)
    (hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)))
    (x : stageP0 (π := π) c L) : PtsAt J ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)) :=
  M.aj _ hess (genCls x)


/-- **(S1) Ring facts** (~60 lines).  For `f ≠ 0`, `L/k` finitely generated of characteristic `0`:
`S = L ⊗_k k[X]_f` is a domain (`isDomain_tensor`), Dedekind (localization of `L[X]`, via the
iso `L ⊗ k[X]_f ≃ L[X]_f` of `RestrictSections`/`A1`), regular, and `A → S` is `EssFT`
(`Algebra.EssFiniteType k L` ⇒ `L ⊗ A` finite type over `A`).  Proof plan: transport
`IsLocalization.isDedekindDomain` along `σ1/ρ1`; regularity from Dedekind
(`IsRegularRing` of a Dedekind domain: localizations at primes are DVRs/fields). -/
theorem stage_ring (hf : f ≠ 0) [Algebra.EssFiniteType k L] :
    IsDomain (L ⊗[k] Localization.Away f) ∧ IsDedekindDomain (L ⊗[k] Localization.Away f) ∧
      IsRegularRing (L ⊗[k] Localization.Away f) ∧ EssFT (inclA f L) := by
  have hdom : IsDomain (L ⊗[k] Localization.Away f) := isDomain_tensor L hf
  have hf' : f.map (algebraMap k L) ≠ 0 := fun h0 =>
    hf ((Polynomial.map_eq_zero_iff (algebraMap k L).injective).mp h0)
  let e : A1 f L ≃+* L ⊗[k] Localization.Away f :=
    (RingEquiv.ofRingHom (σ1 f L) (ρ1 f L) (σ1_ρ1 f L) (ρ1_σ1 f L)).symm
  have hded : IsDedekindDomain (L ⊗[k] Localization.Away f) := by
    letI : Algebra L[X] (L ⊗[k] Localization.Away f) :=
      ((e : A1 f L →+* _).comp (algebraMap L[X] (A1 f L))).toAlgebra
    haveI : IsLocalization (Submonoid.powers (f.map (algebraMap k L)))
        (L ⊗[k] Localization.Away f) :=
      IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (f.map (algebraMap k L)))
        (AlgEquiv.ofRingEquiv (f := e) (fun x => rfl))
    exact IsLocalization.isDedekindDomain L[X]
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf') _
  refine ⟨hdom, hded, inferInstance, ?_⟩
  show @Algebra.EssFiniteType (Localization.Away f) (L ⊗[k] Localization.Away f) _ _
    (inclA f L).toAlgebra
  letI := Algebra.TensorProduct.rightAlgebra (R := k) (A := L) (B := Localization.Away f)
  haveI : Algebra.EssFiniteType (Localization.Away f) (Localization.Away f ⊗[k] L) :=
    Algebra.EssFiniteType.baseChange k L (Localization.Away f)
  have e : (Localization.Away f ⊗[k] L) ≃ₐ[Localization.Away f] (L ⊗[k] Localization.Away f) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm k (Localization.Away f) L).toRingEquiv)
      (fun a => by simp [Algebra.TensorProduct.algebraMap_apply]; rfl)
  have : Algebra.EssFiniteType (Localization.Away f) (L ⊗[k] Localization.Away f) :=
    (Algebra.EssFiniteType.iff_of_algEquiv e).mp inferInstance
  exact this

/-- the evaluation at `a ∈ k` as a ring map `k[X]_f → L`. -/
abbrev evalL (a : k) (ha : f.eval a ≠ 0) : Localization.Away f →+* L :=
  (evalAwayR f (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)).toRingHom

theorem evalL_hom (a : k) (ha : f.eval a ≠ 0) :
    (evT f L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)).toRingHom.comp (inclA f L) =
      evalL (f := f) (L := L) a ha := evT_comp_inclA f L _ _

theorem toBaseChange_fibre (a : k) (ha : f.eval a ≠ 0) :
    toBaseChange (π := π) c L (evalL (f := f) (L := L) a ha) (RingHom.id L) (by
      ext x; simp [evalL, evalAwayR_algebraMap]) =
    fibreMap' c π (inclA f L) (evT f L (algebraMap k L a)
      (isUnit_aeval_algebraMap f a ha)).toRingHom _ (evalL_hom a ha) ≫ toTL (π := π) c L := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k L)
  · unfold toBaseChange fibreMap' toTL
    erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · unfold toBaseChange fibreMap' toTL
    erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc]
    erw [pullback.lift_snd]
    rw [Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap L (L ⊗[k] Localization.Away f)) ≫
        CommRingCat.ofHom (evT f L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)).toRingHom =
        CommRingCat.ofHom (RingHom.id L) :=
      CommRingCat.hom_ext (RingHom.ext fun x => (evT f L _ _).commutes x)
    rw [this]

theorem evalL_eq (a : k) (ha : f.eval a ≠ 0) :
    evalL (f := f) (L := L) a ha = (algebraMap k L).comp (evalAway f a ha).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply Polynomial.ringHom_ext
  · intro r
    simp [evalL, evalAwayR_algebraMap, evalAway, Polynomial.aeval_def]
  · simp [evalL, evalAwayR_algebraMap, evalAway, Polynomial.aeval_def]

theorem spec_evalL (a : k) (ha : f.eval a ≠ 0) :
    Spec.map (CommRingCat.ofHom (evalL (f := f) (L := L) a ha)) ≫ c.ι =
      specExt k L ≫ (c.pt a ha).1 := by
  show _ = Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫
    Spec.map (CommRingCat.ofHom (evalAway f a ha).toRingHom) ≫ c.ι
  rw [← Category.assoc, ← Spec.map_comp, evalL_eq]
  rfl

/-- `T_{ψ'} ⟶ T_a`, `ψ' = ev_a : A → L`. -/
def qMap (a : k) (ha : f.eval a ≠ 0) :
    relFibre c π (evalL (f := f) (L := L) a ha) ⟶ fibre π (c.pt a ha).1 :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specExt k L) (by
    rw [Category.assoc]
    exact pullback.condition.trans (congrArg _ (spec_evalL (c := c) a ha)))

theorem qMap_fst (a : k) (ha : f.eval a ≠ 0) :
    qMap (π := π) (c := c) (L := L) a ha ≫ fibreι π (c.pt a ha).1 = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem qMap_snd (a : k) (ha : f.eval a ≠ 0) :
    qMap (π := π) (c := c) (L := L) a ha ≫ fibreStructure π (c.pt a ha).1 =
      pullback.snd _ _ ≫ specExt k L :=
  pullback.lift_snd _ _ _

/-- The morphism `relFibre c π (evalL a ha) ⟶ fibreK π (c.pt a ha).1 L` induced by `qMap` and the second projection. -/
def gMap (a : k) (ha : f.eval a ≠ 0) :
    relFibre c π (evalL (f := f) (L := L) a ha) ⟶ fibreK π (c.pt a ha).1 L :=
  pullback.lift (qMap (π := π) (c := c) (L := L) a ha) (pullback.snd _ _) (qMap_snd a ha)

theorem gMap_fst (a : k) (ha : f.eval a ≠ 0) :
    gMap (π := π) (c := c) (L := L) a ha ≫ pullback.fst _ _ = qMap (π := π) (c := c) a ha :=
  pullback.lift_fst _ _ _

theorem gMap_snd (a : k) (ha : f.eval a ≠ 0) :
    gMap (π := π) (c := c) (L := L) a ha ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem fibreKι_fst (a : k) (ha : f.eval a ≠ 0) :
    fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ fibreι π (c.pt a ha).1 :=
  pullback.lift_fst _ _ _

theorem fibreKι_snd (a : k) (ha : f.eval a ≠ 0) :
    fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L ≫ pullback.snd _ _ =
      pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem toBaseChange_factor (a : k) (ha : f.eval a ≠ 0) :
    toBaseChange (π := π) c L (evalL (f := f) (L := L) a ha) (RingHom.id L) (by
        ext x; simp [evalL, evalAwayR_algebraMap]) =
      gMap (π := π) (c := c) (L := L) a ha ≫
        fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k L)
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (gMap (π := π) (c := c) (L := L) a ha ≫ ·) (fibreKι_fst a ha)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ fibreι π (c.pt a ha).1) (gMap_fst a ha)).trans (qMap_fst a ha)
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (gMap (π := π) (c := c) (L := L) a ha ≫ ·) (fibreKι_snd a ha)).trans ?_
    refine (gMap_snd a ha).trans ?_
    simp

theorem pullback_fibreMap_toTL (a : k) (ha : f.eval a ≠ 0)
    (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)
    (hx : pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) x = 0) :
    pullbackPicardHom (fibreMap' c π (inclA f L) (evT f L (algebraMap k L a)
      (isUnit_aeval_algebraMap f a ha)).toRingHom (evalL (f := f) (L := L) a ha)
      (evalL_hom a ha)) (pullbackPicardHom (toTL (π := π) c L) x) = 0 := by
  have e1 := toBaseChange_fibre (π := π) (c := c) (L := L) a ha
  have e2 := toBaseChange_factor (π := π) (c := c) (L := L) a ha
  rw [← pullbackPicardHom_comp_apply, ← e1, e2, pullbackPicardHom_comp_apply, hx, map_zero]

theorem pullback_fibreMap_toTL' (a : k) (ha : f.eval a ≠ 0)
    (ψ' : Localization.Away f →+* L) (hψ : (evT f L (algebraMap k L a)
      (isUnit_aeval_algebraMap f a ha)).toRingHom.comp (inclA f L) = ψ')
    (hev : ψ' = evalL (f := f) (L := L) a ha)
    (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)
    (hx : pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) x = 0) :
    pullbackPicardHom (fibreMap' c π (inclA f L) (evT f L (algebraMap k L a)
      (isUnit_aeval_algebraMap f a ha)).toRingHom ψ' hψ) (pullbackPicardHom (toTL (π := π) c L) x)
      = 0 := by
  subst hev
  exact pullback_fibreMap_toTL a ha x hx

theorem ringFibreMap_eq (φ : Localization.Away f →+* L ⊗[k] Localization.Away f) {M : Type u}
    [Field M] (s : L ⊗[k] Localization.Away f →+* M) :
    ringFibreMap c π φ s = fibreMap c π φ s := by
  apply pullback.hom_ext
  · unfold ringFibreMap fibreMap
    erw [pullback.map_fst]
  · unfold ringFibreMap fibreMap
    erw [pullback.map_snd]

/-- **(S2) `mem_of_trivial` for `P0_L`** (~120 lines).  A class of `Pic T_L` trivial on the
rational fibre `T_{a,L}` lies in `stageP0`.  Plan: `S` is a domain so `Spec S` is preconnected;
take `θ₀ = evT f L a`, `ψ' = evalAwayR a` (field `L`, `evT ∘ inclA = evalAwayR`); the fibre
`T_{ψ'}` is `T_{a,L}` (comparison `fibreMap' ∘ toTL = fibreKι` up to the identification of
pullbacks, ~60 lines); then `mem_famDegZero_of_connected`. -/
theorem stageP0_mem_of_trivial (h : Setting k U T j π) (hf : f ≠ 0) [Algebra.EssFiniteType k L]
    [IsDomain (L ⊗[k] Localization.Away f)] (a : k) (ha : f.eval a ≠ 0)
    (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup)
    (hx : pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) x = 0) :
    x ∈ stageP0 (π := π) c L := by
  haveI : PreconnectedSpace (Spec (CommRingCat.of (L ⊗[k] Localization.Away f))) :=
    preconnected_spec_of_isDomain _
  show pullbackPicardHom (toTL (π := π) c L) x ∈ famDegZero c π (inclA f L)
  refine mem_famDegZero_of_connected h c (inclA f L) _ (evT f L (algebraMap k L a)
    (isUnit_aeval_algebraMap f a ha)).toRingHom (evalL (f := f) (L := L) a ha)
    (evalL_hom a ha) ?_
  rw [pullback_fibreMap_toTL a ha x hx]
  exact zero_mem _

/-- **(S3a) Uniqueness of sections** (~50 lines).  `J` is separated over the domain `S`, so a
section of `J(S)` is determined by its restriction to `Frac S`: `ext_of_isDominant_of_isSeparated`
(cf. `RelAJModel.section_spec_injective`). -/
theorem stage_section_unique [IsDomain (L ⊗[k] Localization.Away f)]
    (σ σ' : PtsAt R.J (inclA f L))
    (hσ : PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl σ =
      PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl σ') : σ = σ' := by
  have h1 := congrArg CategoryTheory.Over.Hom.left hσ
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left] at h1
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (inclA f L))) :
      Over (Spec (CommRingCat.of (Localization.Away f)))).left :=
    (inferInstance : IsReduced (Spec (CommRingCat.of (L ⊗[k] Localization.Away f))))
  apply Over.OverMorphism.ext
  refine ext_of_isDominant_of_isSeparated R.J.hom ?_
    (Spec.map (CommRingCat.ofHom (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))))) h1
  have e1 := Over.w σ
  have e2 := Over.w σ'
  simp only [Over.mk_hom] at e1 e2
  exact e1.trans e2.symm

/-- Valuative criterion over a Dedekind domain `S`, copied from `exists_section_of_generic`
(which is for `S = k[X]_f`): a `Frac S`-point of an abelian scheme over `S` extends to a section. -/
theorem exists_section_of_generic_dedekind {S : Type u} [CommRing S] [IsDomain S]
    [IsDedekindDomain S] (J : Over (Spec (CommRingCat.of S))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (w : PtsAt J (algebraMap S (FractionRing S))) :
    ∃ s : Sections J, PtsAt.ofSection J (algebraMap S (FractionRing S)) s = w := by
  obtain ⟨e, he, hfac⟩ := GenericFibre.exists_iso_spec_stalk (U := Spec (CommRingCat.of S))
    (CommRingCat.of S) (𝟙 _)
  haveI := he
  have hw : w.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
    have := Over.w w
    simpa using this
  have hcomm : (inv e ≫ w.left) ≫ J.hom = (Spec (CommRingCat.of S)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of S))) ≫ 𝟙 _ := by
    have h1 : e ≫ (Spec (CommRingCat.of S)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of S))) ≫ 𝟙 _ =
        Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
      simpa using hfac
    rw [Category.assoc, hw]
    exact (IsIso.inv_comp_eq e).2 h1.symm
  obtain ⟨s, hs1, hs2⟩ := exists_section_of_functionField inferInstance J (inv e ≫ w.left) hcomm
  refine ⟨Over.homMk s (by simpa using hs1), ?_⟩
  apply Over.OverMorphism.ext
  show Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫ s = w.left
  have h1 : e ≫ (Spec (CommRingCat.of S)).fromSpecStalk
        (genericPoint (Spec (CommRingCat.of S))) =
        Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
      simpa using hfac
  conv_lhs => rw [← h1]
  rw [Category.assoc, hs2]
  simp

/-- **(S3b) Extension of generic points** (~120 lines): the relative Weil extension.  Every
`Frac(S)`-point of `J` over `A` extends to an `S`-point.  Route 1 (as instructed): apply the
black box `relWeil_testRing` with `K = L`, `Rr = L` (smooth, geometrically integral), transporting
along `testRing L L ≃ L ⊗ A` (`Algebra.TensorProduct.rid`).  Route 2 (no black box; preferred
since `S` is *Dedekind*): `Jbar L J` (`ptsBar`) is proper over `Spec S`, so
`exists_section_of_functionField` (valuative criterion at the DVRs of the Dedekind domain `S`)
gives the section; needs the abelian-scheme base change `baseChange_abelian` or just properness of
the base change of `J`. -/
theorem stage_section_exists (hf : f ≠ 0) [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDedekindDomain (L ⊗[k] Localization.Away f)]
    (t : PtsAt R.J ((algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L))) :
    ∃ σ : PtsAt R.J (inclA f L), PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl σ = t := by
  haveI : IsAbelianScheme (Jbar L R.J) := isAbelianScheme_pullback _ R.J
  haveI : IsCommMonObj (Jbar L R.J) := pullback_isCommMonObj _ R.J
  obtain ⟨s, hs⟩ := exists_section_of_generic_dedekind (Jbar L R.J)
    ((ptsBar (f := f) L R.J (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f)))).symm t)
  refine ⟨ptsBar (f := f) L R.J (RingHom.id _) (PtsAt.ofSection _ (RingHom.id _) s), ?_⟩
  have := ptsBar_map (f := f) L R.J (RingHom.id _) (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))) (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))) rfl (PtsAt.ofSection _ (RingHom.id _) s)
  rw [PtsAt.map_ofSection, hs] at this
  exact this.symm.trans (MulEquiv.apply_symm_apply _ t)

/-- **(S5) `vanishes`** (~100 lines).  For `σ = Φ_L x` (`x ∈ stageP0`) and `a ∈ k` with `f(a)≠0`,
if `x|_{T_{a,L}} = 0` then `Sp σ = 1`.  Plan: `aj_fam` with `S = L ⊗ A`, `s = evT f L a : S → L`
(field point with `s ∘ inclA = evalAwayR a`, `EssFT` since surjective) gives
`σ_s = aj_{s∘ψ}(x|T_s)`; `x|T_s = pullback of x along fibreKι` is `0`, `aj` is a homomorphism. -/
theorem stage_vanishes (hf : f ≠ 0) [CharZero k] [Algebra.EssFiniteType k L]
    [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    [IsDomain (L ⊗[k] Localization.Away f)] [IsRegularRing (L ⊗[k] Localization.Away f)]
    (Φ : Multiplicative (stageP0 (π := π) c L) →* Sec f R.J L)
    (hgen : ∀ x : stageP0 (π := π) c L, ∀ hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)),
      PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
          (FractionRing (L ⊗[k] Localization.Away f))) rfl (Φ (Multiplicative.ofAdd x)) =
        genAJ M hess x) :
    ∀ (a : k) (ha : f.eval a ≠ 0) (x : stageP0 (π := π) c L),
      pullbackPicardHom (fibreKι (j ≫ P1.toSpec k) π (c.pt a ha).1 (c.pt a ha).2 L) (x : _) = 0 →
        Sp f R.J L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)
          (Φ (Multiplicative.ofAdd x)) = 1 := by
  intro a ha x hx
  obtain ⟨-, -, -, hess0⟩ := stage_ring (L := L) hf
  let θ0 := (evT f L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)).toRingHom
  have hθ0 : EssFT θ0 := essFT_of_surjective _ (fun l => ⟨algebraMap L _ l,
    (evT f L (algebraMap k L a) (isUnit_aeval_algebraMap f a ha)).commutes l⟩)
  let x' := pullbackPicardHom (toTL (π := π) c L) (x : _)
  have hmem : ∀ {M' : Type u} [Field M'] (s : L ⊗[k] Localization.Away f →+* M'),
      pullbackPicardHom (ringFibreMap c π (inclA f L) s) x' ∈
        picDegZero (baseFibreπ c π (s.comp (inclA f L))) := fun s => by
    rw [ringFibreMap_eq]
    exact mem_picDegZero_of_famDegZero' c π _ (mem_famDegZero_of_stageP0 x) s
  have hfam := M.aj_fam (inclA f L) hess0 x' hmem (Φ (Multiplicative.ofAdd x)) (by
    refine (hgen x (essFT_comp _ _ hess0 (essFT_algebraMap_fractionRing _))).trans ?_
    congr 1) θ0 hθ0
  have key : ∀ (ψ'' : Localization.Away f →+* L) (hψ : θ0.comp (inclA f L) = ψ'')
      (hev : ψ'' = evalL (f := f) (L := L) a ha),
      PtsAt.map R.J θ0 hψ (Φ (Multiplicative.ofAdd x)) = 1 := by
    intro ψ'' hψ hev
    subst hψ
    rw [hfam]
    refine Eq.trans ?_ (map_one (M.aj _ (essFT_comp _ _ hess0 hθ0)))
    congr 1
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    show pullbackPicardHom (ringFibreMap c π (inclA f L) θ0) x' = 0
    exact (congrArg (fun g => pullbackPicardHom g x')
      (ringFibreMap_eq (c := c) (π := π) (inclA f L) θ0)).trans
      (pullback_fibreMap_toTL' a ha _ rfl hev _ hx)
  exact key _ (evT_comp_inclA f L _ _) rfl

/-- **(S6) `ker_torsion`** (~300 lines; the hardest leaf).  If `Φ_L x = 1` then `x` is torsion in
`Pic T_L`.  Plan: `Φ x = 1` ⇒ `aj_{Frac S}(x|_{T_{Frac S}}) = 1` ⇒ `x|_{T_{Frac S}} = 0`
(`aj_injective`), `Frac S = L(X)`.  So `x` dies on the generic fibre of `T_L → U_L`; base change the
`Setting` to `L` (`settingPn_bc`, as in `GlueG0.exists_kModel_overK'`) and apply `ker_genericFibre`
(vertical divisors + `Pic(U_L)` torsion) — the bulk of the work is identifying the generic fibre of
`T_L → U_L` with `T_{Frac S}` (pullback pasting). -/
theorem stage_ker_torsion (hf : f ≠ 0) [CharZero k] [Algebra.EssFiniteType k L]
    [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    [IsDomain (L ⊗[k] Localization.Away f)]
    (x : stageP0 (π := π) c L) (hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)))
    (hx : genAJ M hess x = 1) :
    IsOfFinAddOrder (x : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup) := by
  have h1 : genCls (c := c) (L := L) x = 1 :=
    M.aj_injective _ hess (hx.trans (map_one _).symm)
  have h2 : pullbackPicardHom (fibreMap c π (inclA f L) (algebraMap _
      (FractionRing (L ⊗[k] Localization.Away f))))
      (pullbackPicardHom (toTL (π := π) c L) (x : _)) = 0 := by
    have := congrArg (fun y => ((Multiplicative.toAdd y : _) : _)) h1
    exact congrArg Subtype.val (show Multiplicative.toAdd (genCls (c := c) (L := L) x) = 0 from
      congrArg Multiplicative.toAdd h1)
  exact KLOS.Descent.Ker.ker_torsion_core c L h (x : _) h2

theorem genAJ_add [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (Localization.Away f)]
    (M : ModelAJ c π R.J) (hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)))
    (x y : stageP0 (π := π) c L) : genAJ M hess (x + y) = genAJ M hess x * genAJ M hess y := by
  exact (congrArg (M.aj _ hess) (genCls_add (c := c) (L := L) x y)).trans (map_mul _ _ _)

theorem genAJ_zero [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (Localization.Away f)]
    (M : ModelAJ c π R.J) (hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L))) :
    genAJ M hess (0 : stageP0 (π := π) c L) = 1 := by
  exact (congrArg (M.aj _ hess) (genCls_zero (c := c) (L := L))).trans (map_one _)

/-- **(S4) Canonical stage datum** (~100 lines): for `M : ModelAJ c π R.J`, `L/k` finitely
generated, there is `D : RelJacobianK h c R L` with `CanonFor M L D`: `P0 = stageP0`, `Φ x :=` the
section from (S3b) of `aj_{Frac S}(x|_{T_{Frac S}})`, a homomorphism by (S3a); `vanishes` (S5);
`ker_torsion` (S6). -/
theorem stage_datum (hf : f ≠ 0) [CharZero k] [Algebra.EssFiniteType k L]
    [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    [IsDomain (L ⊗[k] Localization.Away f)] :
    ∃ D : RelJacobianK h c R L, CanonFor M L D := by
  obtain ⟨-, hded, hreg, hess0⟩ := stage_ring (L := L) hf
  haveI := hded
  haveI := hreg
  have hess : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)) :=
    essFT_comp _ _ hess0 (essFT_algebraMap_fractionRing _)
  let gen : Multiplicative (stageP0 (π := π) c L) →* PtsAt R.J ((algebraMap
      (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))).comp
      (inclA f L)) :=
    { toFun := fun z => genAJ M hess (Multiplicative.toAdd z)
      map_one' := genAJ_zero h M hess
      map_mul' := fun z w => genAJ_add h M hess (Multiplicative.toAdd z) (Multiplicative.toAdd w) }
  have hex : ∀ z, ∃ σ : PtsAt R.J (inclA f L), PtsAt.map R.J (algebraMap
      (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))) rfl σ = gen z :=
    fun z => stage_section_exists h hf (gen z)
  choose Φf hΦf using hex
  have hinj : ∀ σ σ' : PtsAt R.J (inclA f L), PtsAt.map R.J (algebraMap
      (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))) rfl σ =
      PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl σ' → σ = σ' :=
    fun σ σ' => stage_section_unique h σ σ'
  let Φ : Multiplicative (stageP0 (π := π) c L) →* Sec f R.J L :=
    { toFun := Φf
      map_one' := hinj _ _ ((hΦf 1).trans (by rw [map_one, map_one]))
      map_mul' := fun z w => hinj _ _ (by rw [hΦf, map_mul, map_mul, hΦf, hΦf]) }
  have hgen : ∀ x : stageP0 (π := π) c L, ∀ hess' : EssFT ((algebraMap
      (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))).comp
      (inclA f L)), PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl (Φ (Multiplicative.ofAdd x)) =
      genAJ M hess' x := fun x _ => hΦf (Multiplicative.ofAdd x)
  have hvan := stage_vanishes h hf M Φ hgen
  refine ⟨{ P0 := stageP0 (π := π) c L
            mem_of_trivial := fun a ha x hx => stageP0_mem_of_trivial h hf a ha x hx
            Φ := Φ
            vanishes := hvan
            ker_torsion := fun x hx => by
              obtain ⟨n, hn, hxn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
                (stage_ker_torsion h hf M x hess
                  ((hgen x hess).symm.trans (by rw [hx, map_one])))
              exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hxn⟩ }, ?_⟩
  exact ⟨fun x hx => hx, fun x hx => hx, fun x hx hess' => hgen ⟨x, hx⟩ hess'⟩

omit [Algebra k L] in
theorem baseChangeStageMap_fst' (K K' : Type u) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] :
    baseChangeStageMap (j := j) (π := π) K K' ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- Tower compatibility of the maps `toBaseChange` for `K ⊆ K'` and `σ : S → S'`. -/
theorem toBC_tower (K K' : Type u) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (ψ' : Localization.Away f →+* S') (σ : S →+* S')
    (hσ : σ.comp ψ = ψ') (θ : K →+* S) (θ' : K' →+* S')
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f)))
    (hθ' : θ'.comp (algebraMap k K') = ψ'.comp (algebraMap k (Localization.Away f)))
    (hcomm : σ.comp θ = θ'.comp (algebraMap K K')) :
    fibreMap' c π ψ σ ψ' hσ ≫ toBaseChange (π := π) c K ψ θ hθ =
      toBaseChange (π := π) c K' ψ' θ' hθ' ≫ baseChangeStageMap (j := j) (π := π) K K' := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k K)
  · simp [baseChangeStageMap_fst']
  · simp only [Category.assoc, toBaseChange_snd, fibreMap'_snd_assoc, baseChangeStageMap_snd,
      toBaseChange_snd_assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext hcomm

theorem fibreMap_comp_fibreMap {S S' M : Type u} [CommRing S] [CommRing S'] [CommRing M]
    (ψ : Localization.Away f →+* S) (σ : S →+* S') (θ' : S' →+* M) :
    fibreMap c π (σ.comp ψ) θ' ≫ fibreMap c π ψ σ = fibreMap c π ψ (θ'.comp σ) := by
  show fibreMap' c π (σ.comp ψ) θ' _ rfl ≫ fibreMap' c π ψ σ _ rfl =
    fibreMap' c π ψ (θ'.comp σ) _ rfl
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ?_).trans (fibreMap'_fst (c := c) (π := π) ψ (θ'.comp σ) _ _).symm
    exact (congrArg (fibreMap' c π (σ.comp ψ) θ' _ rfl ≫ ·)
      (fibreMap'_fst (c := c) (π := π) ψ σ _ rfl)).trans (fibreMap'_fst (c := c) (π := π) (σ.comp ψ) θ' _ rfl)
  · refine ((Category.assoc _ _ _).trans ?_).trans (fibreMap'_snd (c := c) (π := π) ψ (θ'.comp σ) _ _).symm
    refine (congrArg (fibreMap' c π (σ.comp ψ) θ' _ rfl ≫ ·)
      (fibreMap'_snd (c := c) (π := π) ψ σ _ rfl)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom σ))
      (fibreMap'_snd (c := c) (π := π) (σ.comp ψ) θ' _ rfl)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← Spec.map_comp]
    rfl

theorem pullback_mem_famDegZero {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (σ : S →+* S') {x : (relFibre c π ψ).picardGroup}
    (hx : x ∈ famDegZero c π ψ) :
    pullbackPicardHom (fibreMap c π ψ σ) x ∈ famDegZero c π (σ.comp ψ) := by
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at hx ⊢
  intro M _ θ'
  rw [← pullbackPicardHom_comp_apply, fibreMap_comp_fibreMap]
  exact hx M _ (θ'.comp σ)

theorem mapT_injective {L' : Type u} [Field L'] [Algebra k L'] (ι : L →ₐ[k] L') :
    Function.Injective (mapT f ι) := by
  have h1 : Function.Injective ι.toLinearMap := ι.toRingHom.injective
  have := Module.Flat.rTensor_preserves_injective_linearMap (M := Localization.Away f)
    ι.toLinearMap h1
  have key : ∀ x, LinearMap.rTensor (Localization.Away f) ι.toLinearMap x = mapT f ι x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mapT]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  intro x y hxy
  apply this
  rw [key, key]; exact hxy

theorem mapT_nonZeroDivisors {L' : Type u} [Field L'] [Algebra k L']
    [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (L' ⊗[k] Localization.Away f)]
    (ι : L →ₐ[k] L') :
    nonZeroDivisors (L ⊗[k] Localization.Away f) ≤
      (nonZeroDivisors (L' ⊗[k] Localization.Away f)).comap (mapT f ι).toRingHom := by
  intro z hz
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  refine mem_nonZeroDivisors_of_ne_zero ?_
  intro h0
  exact hz0 (mapT_injective ι (by simpa using h0))

/-- the induced map `Frac(L ⊗ A) → Frac(L' ⊗ A)`. -/
def fracMap {L' : Type u} [Field L'] [Algebra k L'] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)]
    (ι : L →ₐ[k] L') :
    FractionRing (L ⊗[k] Localization.Away f) →+* FractionRing (L' ⊗[k] Localization.Away f) :=
  IsLocalization.map (M := nonZeroDivisors (L ⊗[k] Localization.Away f))
    (S := FractionRing (L ⊗[k] Localization.Away f))
    (T := nonZeroDivisors (L' ⊗[k] Localization.Away f))
    (Q := FractionRing (L' ⊗[k] Localization.Away f)) (mapT f ι).toRingHom
    (mapT_nonZeroDivisors ι)

theorem fracMap_algebraMap {L' : Type u} [Field L'] [Algebra k L']
    [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (L' ⊗[k] Localization.Away f)]
    (ι : L →ₐ[k] L') (y : L ⊗[k] Localization.Away f) :
    fracMap ι (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f)) y) =
      algebraMap (L' ⊗[k] Localization.Away f) (FractionRing (L' ⊗[k] Localization.Away f))
        (mapT f ι y) :=
  IsLocalization.map_eq (M := nonZeroDivisors (L ⊗[k] Localization.Away f))
    (S := FractionRing (L ⊗[k] Localization.Away f))
    (T := nonZeroDivisors (L' ⊗[k] Localization.Away f))
    (Q := FractionRing (L' ⊗[k] Localization.Away f)) (mapT_nonZeroDivisors ι) y

theorem toBC_fibreMap (K : Type u) [Field K] [Algebra k K] {S S' : Type u} [CommRing S]
    [CommRing S'] (ψ : Localization.Away f →+* S) (ψ' : Localization.Away f →+* S')
    (σ : S →+* S') (hσ : σ.comp ψ = ψ') (θ : K →+* S)
    (hθ : θ.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f)))
    (hθ' : (σ.comp θ).comp (algebraMap k K) = ψ'.comp (algebraMap k (Localization.Away f))) :
    fibreMap' c π ψ σ ψ' hσ ≫ toBaseChange (π := π) c K ψ θ hθ =
      toBaseChange (π := π) c K ψ' (σ.comp θ) hθ' := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k K)
  · exact ((Category.assoc _ _ _).trans ((congrArg (fibreMap' c π ψ σ ψ' hσ ≫ ·)
      (toBaseChange_fst (π := π) c K ψ θ hθ)).trans (fibreMap'_fst (c := c) (π := π) ψ σ ψ' hσ))).trans
      (toBaseChange_fst (π := π) c K ψ' (σ.comp θ) hθ').symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (fibreMap' c π ψ σ ψ' hσ ≫ ·)
      (toBaseChange_snd (π := π) c K ψ θ hθ)).trans ?_)).trans
      (toBaseChange_snd (π := π) c K ψ' (σ.comp θ) hθ').symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom θ))
      (fibreMap'_snd (c := c) (π := π) ψ σ ψ' hσ)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← Spec.map_comp]
    rfl

theorem toBC_stage (K K' : Type u) [Field K] [Field K'] [Algebra k K] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] {S : Type u} [CommRing S]
    (ψ : Localization.Away f →+* S) (θ' : K' →+* S)
    (hθ' : θ'.comp (algebraMap k K') = ψ.comp (algebraMap k (Localization.Away f)))
    (hθ : (θ'.comp (algebraMap K K')).comp (algebraMap k K) =
      ψ.comp (algebraMap k (Localization.Away f))) :
    toBaseChange (π := π) c K' ψ θ' hθ' ≫ baseChangeStageMap (j := j) (π := π) K K' =
      toBaseChange (π := π) c K ψ (θ'.comp (algebraMap K K')) hθ := by
  apply pullback.hom_ext (f := π ≫ j ≫ P1.toSpec k) (g := specExt k K)
  · exact ((Category.assoc _ _ _).trans ((congrArg (toBaseChange (π := π) c K' ψ θ' hθ' ≫ ·)
      (baseChangeStageMap_fst' (π := π) K K')).trans
      (toBaseChange_fst (π := π) c K' ψ θ' hθ'))).trans
      (toBaseChange_fst (π := π) c K ψ _ hθ).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (toBaseChange (π := π) c K' ψ θ' hθ' ≫ ·)
      (baseChangeStageMap_snd (j := j) (π := π) K K')).trans ?_)).trans
      (toBaseChange_snd (π := π) c K ψ _ hθ).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))
      (toBaseChange_snd (π := π) c K' ψ θ' hθ')).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← Spec.map_comp]
    rfl

theorem pullback_mem_famDegZero' {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (ψ' : Localization.Away f →+* S') (σ : S →+* S')
    (hσ : σ.comp ψ = ψ') {x : (relFibre c π ψ).picardGroup} (hx : x ∈ famDegZero c π ψ) :
    pullbackPicardHom (fibreMap' c π ψ σ ψ' hσ) x ∈ famDegZero c π ψ' := by
  subst hσ
  exact pullback_mem_famDegZero ψ σ hx

theorem toBC_congr (K : Type u) [Field K] [Algebra k K] {S : Type u} [CommRing S]
    (ψ : Localization.Away f →+* S) (θ₁ θ₂ : K →+* S) (e : θ₁ = θ₂)
    (h₁ : θ₁.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f)))
    (h₂ : θ₂.comp (algebraMap k K) = ψ.comp (algebraMap k (Localization.Away f))) :
    toBaseChange (π := π) c K ψ θ₁ h₁ = toBaseChange (π := π) c K ψ θ₂ h₂ := by
  subst e; rfl

theorem tower_S {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L'] [IsScalarTower k L L'] :
    toTL (π := π) c L' ≫ baseChangeStageMap (j := j) (π := π) L L' =
      fibreMap' c π (inclA f L) (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom (inclA f L')
        (mapT_comp_inclA f (IsScalarTower.toAlgHom k L L')) ≫ toTL (π := π) c L := by
  refine (toBC_stage (π := π) (c := c) L L' (inclA f L') (algebraMap L' _)
    (incA_compat L') ?_).trans ?_
  · ext x
    have h := RingHom.congr_fun (incA_compat (f := f) L') x
    show algebraMap L' (L' ⊗[k] Localization.Away f) (algebraMap L L' (algebraMap k L x)) =
      inclA f L' (algebraMap k (Localization.Away f) x)
    rw [← IsScalarTower.algebraMap_apply k L L']
    exact h
  · refine Eq.trans ?_ (toBC_fibreMap (π := π) (c := c) L (inclA f L) (inclA f L')
      (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom
      (mapT_comp_inclA f (IsScalarTower.toAlgHom k L L')) (algebraMap L _) (incA_compat L) ?_).symm
    · exact toBC_congr (π := π) (c := c) L (inclA f L') _ _ (by
        ext x; simp [mapT]) _ _
    · ext x
      have h := RingHom.congr_fun (incA_compat (f := f) L') x
      show algebraMap L' (L' ⊗[k] Localization.Away f) (algebraMap L L' (algebraMap k L x)) =
        inclA f L' (algebraMap k (Localization.Away f) x)
      rw [← IsScalarTower.algebraMap_apply k L L']
      exact h

theorem fibre_square {S S' F F' : Type u} [CommRing S] [CommRing S'] [CommRing F] [CommRing F']
    (ψ : Localization.Away f →+* S) (ψ' : Localization.Away f →+* S') (σ : S →+* S')
    (hσ : σ.comp ψ = ψ') (a : S →+* F) (a' : S' →+* F') (ρ : F →+* F')
    (hρ : ρ.comp a = a'.comp σ) (h2 : ρ.comp (a.comp ψ) = a'.comp ψ') :
    fibreMap' c π ψ' a' (a'.comp ψ') rfl ≫ fibreMap' c π ψ σ ψ' hσ =
      fibreMap' c π (a.comp ψ) ρ (a'.comp ψ') h2 ≫ fibreMap' c π ψ a (a.comp ψ) rfl := by
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ((congrArg (fibreMap' c π ψ' a' (a'.comp ψ') rfl ≫ ·)
      (fibreMap'_fst (c := c) (π := π) ψ σ ψ' hσ)).trans
      (fibreMap'_fst (c := c) (π := π) ψ' a' (a'.comp ψ') rfl))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (fibreMap' c π (a.comp ψ) ρ (a'.comp ψ') h2 ≫ ·)
      (fibreMap'_fst (c := c) (π := π) ψ a (a.comp ψ) rfl)).trans
      (fibreMap'_fst (c := c) (π := π) (a.comp ψ) ρ (a'.comp ψ') h2))).symm
  · have hsq : Spec.map (CommRingCat.ofHom a') ≫ Spec.map (CommRingCat.ofHom σ) =
        Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom a) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hρ.symm)
    calc _ = fibreMap' c π ψ' a' (a'.comp ψ') rfl ≫ (fibreMap' c π ψ σ ψ' hσ ≫ pullback.snd _ _) :=
          Category.assoc _ _ _
      _ = fibreMap' c π ψ' a' (a'.comp ψ') rfl ≫ (pullback.snd _ _ ≫
            Spec.map (CommRingCat.ofHom σ)) :=
          congrArg _ (fibreMap'_snd (c := c) (π := π) ψ σ ψ' hσ)
      _ = (fibreMap' c π ψ' a' (a'.comp ψ') rfl ≫ pullback.snd _ _) ≫
            Spec.map (CommRingCat.ofHom σ) := (Category.assoc _ _ _).symm
      _ = (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom a')) ≫
            Spec.map (CommRingCat.ofHom σ) :=
          congrArg (· ≫ _) (fibreMap'_snd (c := c) (π := π) ψ' a' (a'.comp ψ') rfl)
      _ = pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom a') ≫ Spec.map (CommRingCat.ofHom σ)) :=
          Category.assoc _ _ _
      _ = pullback.snd _ _ ≫ (Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom a)) :=
          congrArg _ hsq
      _ = (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ Spec.map (CommRingCat.ofHom a) :=
          (Category.assoc _ _ _).symm
      _ = (fibreMap' c π (a.comp ψ) ρ (a'.comp ψ') h2 ≫ pullback.snd _ _) ≫
            Spec.map (CommRingCat.ofHom a) :=
          congrArg (· ≫ _) (fibreMap'_snd (c := c) (π := π) (a.comp ψ) ρ (a'.comp ψ') h2).symm
      _ = fibreMap' c π (a.comp ψ) ρ (a'.comp ψ') h2 ≫ (pullback.snd _ _ ≫
            Spec.map (CommRingCat.ofHom a)) := Category.assoc _ _ _
      _ = fibreMap' c π (a.comp ψ) ρ (a'.comp ψ') h2 ≫ (fibreMap' c π ψ a (a.comp ψ) rfl ≫
            pullback.snd _ _) :=
          congrArg _ (fibreMap'_snd (c := c) (π := π) ψ a (a.comp ψ) rfl).symm
      _ = _ := (Category.assoc _ _ _).symm

theorem baseFibreMap_eq_fibreMap' {S S' : Type u} [Field S] [Field S']
    (ψ : Localization.Away f →+* S) (ψ' : Localization.Away f →+* S') (ρ : S →+* S')
    (h : ρ.comp ψ = ψ') :
    baseFibreMap c π ρ h = fibreMap' c π ψ ρ ψ' h := by
  apply pullback.hom_ext
  · exact (baseFibreMap_ι c π ρ h).trans (fibreMap'_fst (c := c) (π := π) ψ ρ ψ' h).symm
  · exact (baseFibreMap_π c π ρ h).trans (fibreMap'_snd (c := c) (π := π) ψ ρ ψ' h).symm

/-- **(S7) Compatibility of canonical data** (~150 lines).  If `D, D'` are canonical for `L ⊆ L'`
then `Compat h c R D D'`.  `P0_le`: `toTL` commutes with `baseChangeStageMap` and the
`inclA`-fibres (`famDegZero` is functorial: `fibreMap` along `mapT`); `Φ_nat`: both sides are
sections of `J` over the domain `S' = L' ⊗ A` whose generic values agree by `aj_natural`
(`ρ = Frac(S) → Frac(S')`) and `ptsMap` functoriality of `SecMap`; conclude by (S3a). -/
theorem ptsMap_congr {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] {ψ : A →+* B} {ψ' : A →+* B'}
    {ρ₁ ρ₂ : B →+* B'} (e : ρ₁ = ρ₂) (h₁ : ρ₁.comp ψ = ψ') (h₂ : ρ₂.comp ψ = ψ') (w : PtsAt J ψ) :
    PtsAt.map J ρ₁ h₁ w = PtsAt.map J ρ₂ h₂ w := by
  subst e; rfl

theorem fracMap_comp_algS {L' : Type u} [Field L'] [Algebra k L']
    [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (L' ⊗[k] Localization.Away f)]
    (ι : L →ₐ[k] L') :
    (fracMap ι).comp (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) =
      (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))).comp (mapT f ι).toRingHom :=
  RingHom.ext fun y => fracMap_algebraMap ι y

theorem fracMap_comp_inclA {L' : Type u} [Field L'] [Algebra k L']
    [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (L' ⊗[k] Localization.Away f)]
    (ι : L →ₐ[k] L') :
    (fracMap ι).comp ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)) =
      (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))).comp (inclA f L') := by
  rw [← RingHom.comp_assoc, fracMap_comp_algS, RingHom.comp_assoc, mapT_comp_inclA]

theorem pic_identity {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)]
    (x0 : (baseChangeK (j ≫ P1.toSpec k) π L).picardGroup) :
    pullbackPicardHom (baseFibreMap c π (fracMap (IsScalarTower.toAlgHom k L L'))
      (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L')))
      (pullbackPicardHom (fibreMap c π (inclA f L) (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))))
        (pullbackPicardHom (toTL (π := π) c L) x0)) =
    pullbackPicardHom (fibreMap c π (inclA f L') (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))))
      (pullbackPicardHom (toTL (π := π) c L')
        (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') x0)) := by
  have hmor : baseFibreMap c π (fracMap (IsScalarTower.toAlgHom k L L'))
        (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L')) ≫
      fibreMap c π (inclA f L) (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) ≫ toTL (π := π) c L =
      fibreMap c π (inclA f L') (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))) ≫ toTL (π := π) c L' ≫
        baseChangeStageMap (j := j) (π := π) L L' := by
    rw [tower_S, ← Category.assoc (fibreMap c π (inclA f L') _),
      show fibreMap c π (inclA f L') (algebraMap (L' ⊗[k] Localization.Away f)
          (FractionRing (L' ⊗[k] Localization.Away f))) =
        fibreMap' c π (inclA f L') _ _ rfl from rfl,
      fibre_square (c := c) (π := π) (inclA f L) (inclA f L') (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom
        (mapT_comp_inclA f (IsScalarTower.toAlgHom k L L')) _ _ (fracMap (IsScalarTower.toAlgHom k L L'))
        (fracMap_comp_algS _) (fracMap_comp_inclA _), baseFibreMap_eq_fibreMap', Category.assoc]
    rfl
  refine ((congrArg _ (pullbackPicardHom_comp_apply _ _ _).symm).trans
    (pullbackPicardHom_comp_apply _ _ _).symm).trans ?_
  refine (congrArg (fun m => pullbackPicardHom m x0) hmor).trans ?_
  exact (pullbackPicardHom_comp_apply _ _ _).trans
    (congrArg _ (pullbackPicardHom_comp_apply _ _ _))

theorem pic_identity_gen {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)]
    (xs : stageP0 (π := π) c L) (xs' : stageP0 (π := π) c L')
    (hxs : (xs' : (baseChangeK (j ≫ P1.toSpec k) π L').picardGroup) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') (xs : _)) :
    pullbackPicardHom (baseFibreMap c π (fracMap (IsScalarTower.toAlgHom k L L'))
      (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L')))
      ((Multiplicative.toAdd (genCls (c := c) (L := L) xs) : _) :
        (baseFibre c π ((algebraMap (L ⊗[k] Localization.Away f)
          (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L))).picardGroup) =
      ((Multiplicative.toAdd (genCls (c := c) (L := L') xs') : _) :
        (baseFibre c π ((algebraMap (L' ⊗[k] Localization.Away f)
          (FractionRing (L' ⊗[k] Localization.Away f))).comp (inclA f L'))).picardGroup) := by
  have key := pic_identity (c := c) (π := π) (L := L) (L' := L') xs.1
  have key2 : pullbackPicardHom (fibreMap c π (inclA f L')
    (algebraMap (L' ⊗[k] Localization.Away f) (FractionRing (L' ⊗[k] Localization.Away f))))
    (pullbackPicardHom (toTL (π := π) c L')
      (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') xs.1)) =
    pullbackPicardHom (fibreMap c π (inclA f L')
    (algebraMap (L' ⊗[k] Localization.Away f) (FractionRing (L' ⊗[k] Localization.Away f))))
    (pullbackPicardHom (toTL (π := π) c L') xs'.1) :=
    congrArg (fun y => pullbackPicardHom (fibreMap c π (inclA f L') (algebraMap (L' ⊗[k] Localization.Away f) (FractionRing (L' ⊗[k] Localization.Away f)))) (pullbackPicardHom (toTL (π := π) c L') y)) hxs.symm
  exact key.trans key2

theorem aj_nat_stage {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)] [IsDomain (Localization.Away f)]
    (M : ModelAJ c π R.J)
    (hessG : EssFT ((algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L)))
    (hessG' : EssFT ((algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))).comp (inclA f L')))
    (xs : stageP0 (π := π) c L) (xs' : stageP0 (π := π) c L')
    (hxs : (xs' : (baseChangeK (j ≫ P1.toSpec k) π L').picardGroup) =
      pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') (xs : _)) :
    M.aj _ hessG' (genCls (c := c) (L := L') xs') =
      PtsAt.map R.J (fracMap (IsScalarTower.toAlgHom k L L'))
        (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L'))
        (M.aj _ hessG (genCls (c := c) (L := L) xs)) :=
  M.aj_natural _ hessG (fracMap (IsScalarTower.toAlgHom k L L')) _ hessG'
    (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L'))
    (Multiplicative.toAdd (genCls (c := c) (L := L) xs))
    (Multiplicative.toAdd (genCls (c := c) (L := L') xs'))
    (pic_identity_gen (c := c) (π := π) xs xs' hxs)

theorem stage_P0_le {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    [IsDomain (L ⊗[k] Localization.Away f)] [IsDomain (L' ⊗[k] Localization.Away f)]
    (D : RelJacobianK h c R L) (D' : RelJacobianK h c R L')
    (hD : CanonFor M L D) (hD' : CanonFor M L' D') :
    ∀ x ∈ D.P0, pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L L') x ∈ D'.P0 := by
  intro x hx
  apply hD'.degZero_mem
  have h1 := hD.mem_degZero x hx
  have h2 := pullback_mem_famDegZero' (c := c) (π := π) (inclA f L) (inclA f L')
    (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom
    (mapT_comp_inclA f (IsScalarTower.toAlgHom k L L')) h1
  rw [← pullbackPicardHom_comp_apply]
  change pullbackPicardHom (toTL (π := π) c L' ≫ baseChangeStageMap (j := j) (π := π) L L') x ∈
    famDegZero c π (inclA f L')
  rw [tower_S, pullbackPicardHom_comp_apply]
  exact h2

theorem secMap_generic {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)] (σ : Sec f R.J L) :
    PtsAt.map R.J (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))) rfl
      (SecMap f R.J (IsScalarTower.toAlgHom k L L') σ) =
    PtsAt.map R.J (fracMap (IsScalarTower.toAlgHom k L L'))
      (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L'))
      (PtsAt.map R.J (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))) rfl σ) := by
  have hc1 : ((fracMap (IsScalarTower.toAlgHom k L L')).comp (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f)))).comp (inclA f L) =
      (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))).comp (inclA f L') := by
    rw [RingHom.comp_assoc]; exact fracMap_comp_inclA (IsScalarTower.toAlgHom k L L')
  have hc2 : ((algebraMap (L' ⊗[k] Localization.Away f)
      (FractionRing (L' ⊗[k] Localization.Away f))).comp
      (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom).comp (inclA f L) =
      (algebraMap (L' ⊗[k] Localization.Away f)
        (FractionRing (L' ⊗[k] Localization.Away f))).comp (inclA f L') := by
    rw [RingHom.comp_assoc, mapT_comp_inclA]
  have e1 := PtsAt.map_map R.J (algebraMap (L ⊗[k] Localization.Away f)
      (FractionRing (L ⊗[k] Localization.Away f))) (fracMap (IsScalarTower.toAlgHom k L L'))
      (rfl : _ = (algebraMap (L ⊗[k] Localization.Away f)
        (FractionRing (L ⊗[k] Localization.Away f))).comp (inclA f L))
      (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L L')) σ
  have e2 := PtsAt.map_map R.J (mapT f (IsScalarTower.toAlgHom k L L')).toRingHom
      (algebraMap (L' ⊗[k] Localization.Away f) (FractionRing (L' ⊗[k] Localization.Away f)))
      (mapT_comp_inclA f (IsScalarTower.toAlgHom k L L')) rfl σ
  have e3 := ptsMap_congr R.J (fracMap_comp_algS (f := f) (IsScalarTower.toAlgHom k L L')) hc1 hc2 σ
  exact e2.trans (e3.symm.trans e1.symm)

theorem stage_compat (hf : f ≠ 0) [CharZero k] [IsDomain (Localization.Away f)]
    (M : ModelAJ c π R.J) {L' : Type u} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] [Algebra.EssFiniteType k L] [Algebra.EssFiniteType k L']
    [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (L' ⊗[k] Localization.Away f)]
    (D : RelJacobianK h c R L) (D' : RelJacobianK h c R L')
    (hD : CanonFor M L D) (hD' : CanonFor M L' D') : RelJacobianK.Compat h c R D D' := by
  obtain ⟨-, -, -, hessL⟩ := stage_ring (L := L) hf
  obtain ⟨-, -, -, hessL'⟩ := stage_ring (L := L') hf
  let algS := algebraMap (L ⊗[k] Localization.Away f) (FractionRing (L ⊗[k] Localization.Away f))
  let algS' := algebraMap (L' ⊗[k] Localization.Away f)
    (FractionRing (L' ⊗[k] Localization.Away f))
  have hessG : EssFT (algS.comp (inclA f L)) :=
    essFT_comp _ _ hessL (essFT_algebraMap_fractionRing _)
  have hessG' : EssFT (algS'.comp (inclA f L')) :=
    essFT_comp _ _ hessL' (essFT_algebraMap_fractionRing _)
  have hP := stage_P0_le h M D D' hD hD'
  refine ⟨hP, fun x => ?_⟩
  apply stage_section_unique h
  have hxP := hP x x.2
  have hL := hD'.generic ⟨_, hxP⟩ (hD'.mem_degZero _ hxP) hessG'
  have hR := hD.generic x (hD.mem_degZero x x.2) hessG
  let xs : stageP0 (π := π) c L := ⟨(x : _), hD.mem_degZero x x.2⟩
  let xs' : stageP0 (π := π) c L' := ⟨_, hD'.mem_degZero _ hxP⟩
  have hL' : PtsAt.map R.J algS' rfl (D'.Φ (Multiplicative.ofAdd ⟨_, hxP⟩)) =
      M.aj _ hessG' (genCls (c := c) (L := L') xs') := hL
  have hR' : PtsAt.map R.J algS rfl (D.Φ (Multiplicative.ofAdd x)) =
      M.aj _ hessG (genCls (c := c) (L := L) xs) := hR
  have hnat := aj_nat_stage h (c := c) (π := π) M hessG hessG' xs xs' rfl
  refine hL'.trans (hnat.trans ?_)
  rw [← hR']
  exact (secMap_generic h (D.Φ (Multiplicative.ofAdd x))).symm

/-- **Degenerate case `f = 0`** (~30 lines): `Localization.Away 0` is the zero ring, no `a` with
`f(a) ≠ 0`; take `P0 = ⊥`, `Φ = 1`; all fields vacuous / trivial, `Compat` trivial. -/
def zeroStage (hf : f = 0) (L : Type u) [Field L] [Algebra k L] : RelJacobianK h c R L where
  P0 := ⊥
  mem_of_trivial a ha _ _ := (ha (by simp [hf])).elim
  Φ := 1
  vanishes a ha _ _ := (ha (by simp [hf])).elim
  ker_torsion x _ := by
    have : x = 0 := Subtype.ext (AddSubgroup.mem_bot.mp x.2)
    rw [this]; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩

theorem stage_zero (hf : f = 0) :
    ∃ D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L → RelJacobianK h c R L,
      ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL') := by
  refine ⟨fun L _ _ _ => zeroStage (c := c) (R := R) h hf L, fun L L' _ _ _ _ _ _ hL hL' => ?_⟩
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · have : x = 0 := AddSubgroup.mem_bot.mp hx
    rw [this, map_zero]; exact zero_mem _
  · exact (map_one (zeroStage (c := c) (R := R) h hf L').Φ).trans
      (map_one (SecMap f R.J (IsScalarTower.toAlgHom k L L'))).symm

/-- **Assembly**: `relJacobian_stage` for `R` admitting an Abel–Jacobi model `M` of `R.J`
(statement as the frozen `relJacobian_stage`).  Choose `D L hL` by `stage_datum`, `Compat` by
`stage_compat`; `f = 0` by `stage_zero`. -/
theorem relJacobian_stage_of_model [CharZero k] (M : ∀ hf : f ≠ 0,
      haveI := isDomain_away hf; ModelAJ c π R.J) :
    ∃ D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L → RelJacobianK h c R L,
      (∀ (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)],
        haveI := isDomain_away hf; CanonFor (M hf) L (D L hL)) ∧
      ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL') := by
  by_cases hf : f = 0
  · obtain ⟨D, hD⟩ := stage_zero h hf (c := c) (R := R)
    exact ⟨D, fun hf' => absurd hf hf', hD⟩
  · haveI := isDomain_away hf
    have hex : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L →
        ∃ D : RelJacobianK h c R L, ∀ [IsDomain (L ⊗[k] Localization.Away f)],
          CanonFor (M hf) L D := by
      intro L _ _ hL
      haveI := isDomain_tensor L hf
      haveI := hL
      obtain ⟨D, hD⟩ := stage_datum h hf (L := L) (M hf)
      exact ⟨D, fun {_} => hD⟩
    let D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L →
        RelJacobianK h c R L := fun L _ _ hL => Classical.choose (hex L hL)
    have hD : ∀ (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)], CanonFor (M hf) L (D L hL) :=
      fun L _ _ hL _ => Classical.choose_spec (hex L hL)
    refine ⟨D, fun hf' L _ _ hL _ => hD L hL, ?_⟩
    intro L L' _ _ _ _ _ _ hL hL'
    haveI := isDomain_tensor L hf
    haveI := isDomain_tensor L' hf
    haveI := hL
    haveI := hL'
    exact stage_compat h hf (M hf) (D L hL) (D L' hL') (hD L hL) (hD L' hL')

end KLOS.Descent.Stage

end
