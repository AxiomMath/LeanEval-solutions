module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import LeanEval.Chowla.Weil.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Bridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedAmplitude

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d5: the special fibre

`Z ≅ ℙ^t_k` and `ι^*K ≅ j_! L_{G₀}` with `G₀ = fibrePoly (pencilNorm αs f t) 0` (the fibre of the pencil
at `c = 0`).  Proof sketch: base change of the chart `𝒰 ⊂ ℙ^t_{𝔸²}` to the point `(1, 0)` gives the open
`U_{f,t} = {N(f + h) ≠ 0} ⊂ 𝔸^t ⊂ ℙ^t_k`, identify `Pencil.pencilNorm` at `(1, 0)` with the root product
via `ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod`, the Kummer sheaf with `L_{G₀}`;
then `H^i(ℙ^t_k, j_! L) = Kummer.Hc` by compactification independence (`HcIsoOfCompactification`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

attribute [local instance] HasDerivedCategory.standard
  isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
/-- The singleton complex `L_G` (Kummer sheaf of `G`, forgotten to abelian sheaves) in
`D(U_G,ét)`. -/
noncomputable abbrev kummerComplex {n : ℕ} (G : MvPolynomial (Fin n) k) (hk : ringChar k ≠ 2) :
    smallEtaleDerivedCategory (Kummer.U k G) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((etaleModuleForgetAb (ZMod ℓ) (Kummer.U k G)).obj (Kummer.kummerSheaf k ℓ G hk))

section Chart

/-- Evaluation of the base ring `k[c₁, c₂]` of the pencil at the point `(1, 0)`. -/
noncomputable def specEv (k : Type u) [Field k] : MvPolynomial (Fin 2) k →+* k :=
  (MvPolynomial.aeval (R := k) (S₁ := k) ![1, 0]).toRingHom

/-- `specEv` restricts to the identity on constants. -/
theorem specEv_C (r : k) : specEv k (MvPolynomial.C r) = r := by
  simp [specEv]

/-- The special point `Spec k → S → 𝔸²` is the point `(1, 0)`. -/
theorem specialPoint_comp_baseToPencilBase :
    specialPoint k ≫ baseToPencilBase k = Spec.map (CommRingCat.ofHom (specEv k)) := by
  rw [baseToPencilBase, ← Category.assoc]
  have h := geometricPointToStrictHenselization_comp (lineSite k) (Kummer.affLine k)
    (lineSite_contains k) (zeroPoint k)
  change (geometricPointToStrictHenselization (lineSite k) (Kummer.affLine k) (lineSite_contains k)
    (zeroPoint k) ≫ strictHenselizationToBase (lineSite k) (Kummer.affLine k) (lineSite_contains k)
    (zeroPoint k)) ≫ sigma k = _
  rw [h, sigma]
  refine (Spec.map_comp (CommRingCat.ofHom (MvPolynomial.aeval (R := k)
    (S₁ := Polynomial k) ![1, Polynomial.X]).toRingHom)
    (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))).symm.trans ?_
  congr 1
  refine CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_))
  · simp [specEv]
  · fin_cases i <;> simp [specEv]

/-- Specializing the parameters via `specEv` maps the pencil norm polynomial to the explicit polynomial of the special fibre. -/
theorem map_specEv_pencilNorm {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    MvPolynomial.map (specEv k) (Pencil.pencilNorm k f (gOf k αs) t) =
      fibrePoly (pencilNorm αs f t) 0 := by
  classical
  have hg : (gOf k αs).Monic := Polynomial.monic_multiset_prod_of_monic _ _
    fun _ _ => Polynomial.monic_X_sub_C _
  have hroots : (gOf k αs).roots = αs := Polynomial.roots_multiset_prod_X_sub_C αs
  have hsep : Squarefree (gOf k αs) := rootPoly_squarefree hnd
  have hspl : (gOf k αs).Splits := rootPoly_splits αs
  unfold Pencil.pencilNorm
  rw [ChowlaAndTwinPrimeOverFqT.map_intervalNormPoly (hg.map _)]
  have e1 : ((gOf k αs).map (algebraMap k (Pencil.BaseRing k))).map (specEv k) = gOf k αs := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id using 2
    exact RingHom.ext fun r => specEv_C r
  have e2 : (Pencil.pencilBaseElt k f t).map (specEv k) = f := by
    have hc : (specEv k).comp (algebraMap k (Pencil.BaseRing k)) = RingHom.id k :=
      RingHom.ext fun r => specEv_C r
    have h0 : specEv k (MvPolynomial.X 0) = 1 := by simp [specEv]
    have h1 : specEv k (MvPolynomial.X 1) = 0 := by simp [specEv]
    simp only [Pencil.pencilBaseElt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hc, h0, h1]
    simp
  rw [e1, e2, ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod hg hsep hspl]
  unfold pencilNorm fibrePoly
  rw [map_multiset_prod, Multiset.map_map, Finset.prod, Multiset.toFinset_val, hroots]
  rw [Multiset.dedup_eq_self.2 hnd]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp [linForm, Fin.sum_univ_castSucc]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Base change of `k[c₁,c₂][h]` along `(1,0)` is `k[h]`. -/
theorem isPushout_specEv_fibre (t : ℕ) :
    IsPushout (CommRingCat.ofHom (specEv k))
      (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)))
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin t) k)))
      (CommRingCat.ofHom (MvPolynomial.map (specEv k))) := by
  letI : Algebra (Pencil.BaseRing k) k := (specEv k).toAlgebra
  exact CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstance : Algebra.IsPushout (Pencil.BaseRing k) k (Pencil.FibreRing k t)
      (MvPolynomial (Fin t) k))

/-- The ring map `k[c][h][1/N] → k[h][1/G₀]` induced by specialisation at `(1, 0)`. -/
noncomputable def specAway {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    Pencil.AffineRing k f (gOf k αs) t →+*
      PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0) :=
  IsLocalization.Away.lift (Pencil.pencilNorm k f (gOf k αs) t)
    (g := (algebraMap (MvPolynomial (Fin t) k)
      (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))).comp
        (MvPolynomial.map (specEv k)))
    (by
      rw [RingHom.comp_apply, map_specEv_pencilNorm hnd f t]
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- The specialisation square at the level of schemes: `U_{G₀}` is the fibre of
`𝒰 → 𝔸²` over the point `(1, 0)`. -/
theorem isPullback_specAway {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) (t : ℕ) :
    IsPullback (Kummer.toSpec (fibrePoly (pencilNorm αs f t) 0))
      (Spec.map (CommRingCat.ofHom (specAway hnd f t)))
      (Spec.map (CommRingCat.ofHom (specEv k)))
      (Pencil.pencilProj k f (gOf k αs) t) := by
  have hN := map_specEv_pencilNorm hnd f t
  have h2 : IsPushout (CommRingCat.ofHom (MvPolynomial.map (specEv k)))
      (CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)))
      (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin t) k)
        (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))))
      (CommRingCat.ofHom (specAway hnd f t)) := by
    haveI : IsLocalization ((Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t)).map
        (MvPolynomial.map (specEv k)))
        (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0)) := by
      rw [Submonoid.map_powers, hN]
      infer_instance
    exact CommRingCat.isPushout_of_isLocalization (MvPolynomial.map (specEv k)) (specAway hnd f t)
      (RingHom.ext fun x => IsLocalization.lift_eq _ x) (Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t))
  have h3 := (isPushout_specEv_fibre (k := k) t).flip.paste_horiz h2.flip
  have h4 := (isPullback_SpecMap_of_isPushout _ _ _ _ h3).flip
  have e1 : CommRingCat.ofHom (algebraMap k (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))) =
      CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin t) k)) ≫
        CommRingCat.ofHom (algebraMap (MvPolynomial (Fin t) k)
          (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))) :=
    CommRingCat.hom_ext (RingHom.ext fun x => IsScalarTower.algebraMap_apply k
      (MvPolynomial (Fin t) k) (PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0)) x)
  have e2 : CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.AffineRing k f (gOf k αs) t)) =
      CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)) ≫
        CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)) :=
    CommRingCat.hom_ext (RingHom.ext fun x => IsScalarTower.algebraMap_apply (Pencil.BaseRing k)
      (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t) x)
  rw [Kummer.toSpec, specStructureMap, e1, Pencil.pencilProj, e2]
  exact h4

end Chart

/-- **d5(a). The chart of the special fibre.** The base change of the open chart
`𝒰 = pencilAffine ⊂ ℙ^t_{𝔸²}` along `Z ⟶ X ⟶ ℙ^t_{𝔸²}` is `U_{G₀} = Spec k[x][1/G₀]`,
`G₀ = fibrePoly (pencilNorm αs f t) 0`: there are an open immersion `j' : U_{G₀} ⟶ Z`, compatible with
the structure maps to `Spec k`, and a ring map `ψ : k[t-vars,c][1/N] → k[x][1/G₀]` sending the pencil
norm to `G₀` such that `φ = Spec ψ : U_{G₀} ⟶ 𝒰` makes the square a pullback.  (The ring map `ψ` with
`ψ N = G₀` is part of the statement: the pullback property alone does not determine `φ` up to the
Kummer sheaf, e.g. one may precompose with a monomial torus automorphism.)

Proof sketch: `Z = pullback (pullback π s) s₀ ≅ ℙ^t ×_{𝔸²} Spec k` (pasting of pullbacks; the point
`Spec k → S → 𝔸¹ → 𝔸²` is `(1, 0)`, d1), so `Z ≅ ℙ^t_k` (`Proj` commutes with base change,
`Pencil.projectiveSpace`).  Base change of `Proj.basicOpen (X 0 * N)` is
`Proj.basicOpen (X 0 * N(1,0))`, which is `Spec` of `k[x][1/G₀]` (`PrincipalOpenRing k t G₀`) since
`N(1,0) = G₀` (`Pencil.pencilNorm` specialised at `(1,0)`, via `intervalNormPoly_eq_prod`). -/
theorem exists_specialFibre_chart (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs) :
    ∃ (j' : Kummer.U k (fibrePoly (pencilNorm αs f t) 0) ⟶ famZ k αs f t)
      (ψ : Pencil.AffineRing k f (gOf k αs) t →+*
        PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))
      (_ : IsOpenImmersion j'),
      ψ (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
          algebraMap _ _ (fibrePoly (pencilNorm αs f t) 0) ∧
      j' ≫ pullback.snd (famF k αs f t) (specialPoint k) =
          Kummer.toSpec (fibrePoly (pencilNorm αs f t) 0) ∧
        IsPullback j' (Spec.map (CommRingCat.ofHom ψ)) (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k))
          (pencilC k αs f t).j := by
  set G₀ := fibrePoly (pencilNorm αs f t) 0 with hG₀
  set C := pencilC k αs f t with hC
  set φ₀ : Kummer.U k G₀ ⟶ Pencil.pencilAffine k f (gOf k αs) t :=
    Spec.map (CommRingCat.ofHom (specAway hnd f t)) with hφ₀
  have hsq : IsPullback (Kummer.toSpec G₀) φ₀ (specialPoint k ≫ baseToPencilBase k)
      (Pencil.pencilProj k f (gOf k αs) t) := by
    rw [specialPoint_comp_baseToPencilBase]
    exact isPullback_specAway hnd f t
  have hw : (φ₀ ≫ C.j) ≫ C.π = Kummer.toSpec G₀ ≫ specialPoint k ≫ baseToPencilBase k := by
    rw [Category.assoc, C.comm, ← hsq.w]
  let u : Kummer.U k G₀ ⟶ famX k αs f t :=
    pullback.lift (φ₀ ≫ C.j) (Kummer.toSpec G₀ ≫ specialPoint k) (by rw [hw, Category.assoc])
  let j' : Kummer.U k G₀ ⟶ famZ k αs f t :=
    pullback.lift u (Kummer.toSpec G₀) (pullback.lift_snd _ _ _)
  have hj'snd : j' ≫ pullback.snd (famF k αs f t) (specialPoint k) = Kummer.toSpec G₀ :=
    pullback.lift_snd _ _ _
  have hj'q : j' ≫ famι k αs f t ≫ pullback.fst C.π (baseToPencilBase k) = φ₀ ≫ C.j := by
    rw [← Category.assoc]
    change (pullback.lift u (Kummer.toSpec G₀) _ ≫ pullback.fst _ _) ≫ _ = _
    rw [pullback.lift_fst]
    exact pullback.lift_fst _ _ _
  have hp : IsPullback (pullback.snd (famF k αs f t) (specialPoint k))
      (famι k αs f t ≫ pullback.fst C.π (baseToPencilBase k))
      (specialPoint k ≫ baseToPencilBase k) C.π :=
    ((IsPullback.of_hasPullback (famF k αs f t) (specialPoint k)).paste_horiz
      (IsPullback.of_hasPullback C.π (baseToPencilBase k))).flip
  have hpb : IsPullback j' φ₀ (famι k αs f t ≫ pullback.fst C.π (baseToPencilBase k)) C.j := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (famF k αs f t) (specialPoint k))
      (h₂₂ := C.π) ?_ hj'q hp
    rw [hj'snd, C.comm]
    exact hsq
  haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback hpb.flip inferInstance
  refine ⟨j', specAway hnd f t, inferInstance, ?_, hj'snd, hpb⟩
  change specAway hnd f t (algebraMap (MvPolynomial (Fin t) (MvPolynomial (Fin 2) k)) _ _) = _
  rw [specAway, IsLocalization.Away.lift, IsLocalization.lift_eq, RingHom.comp_apply,
    map_specEv_pencilNorm hnd f t]

/-- **d5(b). `j_!` commutes with base change** (derived, abelian sheaves): for a pullback square of an
open immersion `j` along `g`, `g^{-1} j_! ≅ j'_! g'^{-1}`.  Proof: `j'` is an open immersion; both sides
are computed on the abelian level by `extensionByZero` and its compatibility with inverse image
(Stacks 0F7?; grep `etaleAbelianInverseImage` + `extensionByZero` in StacksFrontier `ExtensionByZero/`),
then pass to derived categories (`Functor.mapDerivedCategoryCompIsoOfIso`). -/
theorem nonempty_derivedPullback_extensionByZero_iso {U X U' X' : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (g : X' ⟶ X) (j' : U' ⟶ X') [IsOpenImmersion j'] (g' : U' ⟶ U)
    (h : IsPullback j' g' g j) :
    Nonempty (Pencil.derivedExtensionByZeroAb j ⋙ smallEtaleDerivedPullbackAb g ≅
      smallEtaleDerivedPullbackAb g' ⋙ Pencil.derivedExtensionByZeroAb j') := by
  have e₀ := etaleAbelianInverseImageExtensionByZeroIso.{0} (φ := j) (iB := g) (i := g')
    (φA := j') h.flip
  have E : smallEtalePullbackAb g' ⋙ extensionByZero.{u, 0} j' ≅
      extensionByZero.{u, 0} j ⋙ smallEtalePullbackAb g :=
    Functor.isoWhiskerRight (smallEtalePullbackAbIsoInverseImage g') _ ≪≫ e₀ ≪≫
      Functor.isoWhiskerLeft _ (smallEtalePullbackAbIsoInverseImage g).symm
  exact ⟨((Functor.mapDerivedCategoryCompIsoOfIso E).symm ≪≫
    Functor.mapDerivedCategoryCompIsoOfIso (Iso.refl _)).symm⟩

/-- **d5(c). Compatibility of the Kummer sheaf with the ring map.** Along `φ : U_{G₀} ⟶ 𝒰` of
`exists_specialFibre_chart`, the inverse image of `famL` (Kummer sheaf of `pencilNorm`) is the Kummer
sheaf of `G₀`.  Uses `ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso`
(MainEstimate/Bridge.lean) for the ring map `AffineRing ⊗ k ≅ PrincipalOpenRing k t G₀` sending the norm
to `G₀`, then `nonempty_kummerSheaf_iso_kummerSheafN`-type identification with `Kummer.kummerSheaf`. -/
theorem nonempty_derivedPullback_famL_iso (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (ψ : Pencil.AffineRing k f (gOf k αs) t →+*
      PrincipalOpenRing k t (fibrePoly (pencilNorm αs f t) 0))
    (hψ : ψ (algebraMap _ _ (Pencil.pencilNorm k f (gOf k αs) t)) =
      algebraMap _ _ (fibrePoly (pencilNorm αs f t) 0)) :
    Nonempty ((smallEtaleDerivedPullbackAb (Spec.map (CommRingCat.ofHom ψ))).obj
        (famL k αs f t ℓ) ≅
      kummerComplex ℓ (fibrePoly (pencilNorm αs f t) 0) hk) := by
  obtain ⟨e⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_inverseImage_kummerSheafN_iso ℓ ψ _ _ hψ
  let e₁ := (etaleModuleForgetPullbackAbIso.{u} (ZMod ℓ) (Spec.map (CommRingCat.ofHom ψ))).app
    (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ (algebraMap (Pencil.FibreRing k t)
      (Pencil.AffineRing k f (gOf k αs) t) (Pencil.pencilNorm k f (gOf k αs) t)))
  let e₂ := (etaleModuleForgetAb (ZMod ℓ) (Kummer.U k (fibrePoly (pencilNorm αs f t) 0))).mapIso e
  exact ⟨((smallEtalePullbackAb (Spec.map (CommRingCat.ofHom ψ))).mapDerivedCategorySingleFunctor
      0).app _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso (e₁ ≪≫ e₂)⟩

/-- `H^n(RΓ(Y, F[0])) ≅ R^nΓ(Y, F)` for an abelian étale sheaf `F` in degree `n ≥ 0`. -/
noncomputable def cohomologyGroupSingleIso (Y : Scheme.{u}) (F : Sheaf Y.smallEtaleTopology Ab.{u + 1})
    (n : ℕ) :
    (DerivedCategory.homologyFunctor Ab.{u + 1} (n : ℤ)).obj
        ((smallEtaleDerivedGlobalSections Y).obj ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      ((Sheaf.Γ Y.smallEtaleTopology Ab.{u + 1}).rightDerived n).obj F :=
  Stacks.DerivedFunctor.homologyTotalRightDerivedSingleIso _ (smallEtaleDerivedGlobalSections Y)
    (smallEtaleDerivedGlobalSectionsUnit Y)
    (Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) F n

/-- **d5(d). Cohomology of `j'_! L` on a proper scheme is `Hc`.** If `p : Z ⟶ Spec k` is proper and
`j' : U_G ⟶ Z` is an open immersion over `Spec k`, then `H^i(Z, j'_! L_G) ≃ H^i_c(U_G, L_G)`.
Proof: `CompactificationOf.ofFactor j' p (toSpec G) h` is a compactification; `HcIsoOfCompactification`
identifies `compactlySupportedCohomologyGroup` for it with `Hc`; and for it `derivedLowerShriek` is
`derivedExtensionByZero` followed by the (proper) pushforward to `Spec k`, so the
`compactlySupportedCohomologyGroup` is `H^i(RΓ(Z, j'_! L))` (`VanishingCycles.cohomologyGroup` =
homology of `RΓ`; compare `compactlySupportedCohomologyGroupSingleIso`, StacksFrontier
`TorsionModules/CompactSupportCurveFiniteness.lean`); the passage from `ModuleCat (ZMod ℓ)`-valued
to `Ab`-valued derived categories is by forgetting. -/
theorem nonempty_cohomologyGroup_extensionByZero_equiv_Hc {n : ℕ} (G : MvPolynomial (Fin n) k)
    (hk : ringChar k ≠ 2) {Z : Scheme.{u}} (p : Z ⟶ Spec (CommRingCat.of k)) [IsProper p]
    (j' : Kummer.U k G ⟶ Z) [IsOpenImmersion j'] (h : j' ≫ p = Kummer.toSpec G) (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup Z
        ((Pencil.derivedExtensionByZeroAb j').obj (kummerComplex ℓ G hk)) i ≃+
      Kummer.Hc k ℓ G hk i) := by
  let c : CompactificationOf (Over.mk (Kummer.toSpec G)) :=
    CompactificationOf.ofFactor (X₀ := Over.mk (Kummer.toSpec G)) j' p (Kummer.toSpec G) h
  let L := Kummer.kummerSheaf k ℓ G hk
  let eA : VanishingCycles.cohomologyGroup Z
        ((Pencil.derivedExtensionByZeroAb j').obj (kummerComplex ℓ G hk)) i ≅
      (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj
      ((smallEtaleDerivedGlobalSections Z).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          ((extensionByZero.{u, 0} j').obj ((etaleModuleForgetAb (ZMod ℓ) (Kummer.U k G)).obj L)))) :=
    (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
      ((smallEtaleDerivedGlobalSections Z).mapIso
        ((Functor.mapDerivedCategorySingleFunctor (extensionByZero.{u, 0} j') 0).app _))
  rcases lt_or_ge i 0 with hi | hi
  · have h1 : Limits.IsZero (VanishingCycles.cohomologyGroup Z
        ((Pencil.derivedExtensionByZeroAb j').obj (kummerComplex ℓ G hk)) i) :=
      Limits.IsZero.of_iso (Stacks.DerivedFunctor.isZero_homology_totalRightDerived_single _ _ 0 i
        (fun q hq => by omega)) eA
    have h2 : Limits.IsZero (Kummer.Hc k ℓ G hk i) :=
      Limits.IsZero.of_iso
        (isZero_compactlySupportedCohomologyGroup_single_of_neg k (Kummer.toSpec G) c (ZMod ℓ) L i hi)
        (Kummer.HcIsoOfCompactification ℓ G hk i c).symm
    have h1' := AddCommGrpCat.subsingleton_of_isZero h1
    have h2' := ModuleCat.subsingleton_of_isZero h2
    exact ⟨AddEquiv.mk ⟨fun _ => 0, fun _ => 0, (fun _ => Subsingleton.elim _ _),
      (fun _ => Subsingleton.elim _ _)⟩ (fun _ _ => Subsingleton.elim _ _)⟩
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  let eB := cohomologyGroupSingleIso Z ((extensionByZero.{u, 0} j').obj
    ((etaleModuleForgetAb (ZMod ℓ) (Kummer.U k G)).obj L)) m
  let eC : ((Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).rightDerived m).obj
      ((extensionByZero.{u, 0} j').obj ((etaleModuleForgetAb (ZMod ℓ) (Kummer.U k G)).obj L)) ≅
      ((Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).rightDerived m).obj
        ((etaleModuleForgetAb (ZMod ℓ) Z).obj ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j').obj L)) :=
    ((Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).rightDerived m).mapIso
      ((etaleModuleForgetExtensionByZeroIso.{u, 0} (ZMod ℓ) j').app L).symm
  let eD := ((etaleModuleCohomologyForgetIso.{u, 0} (ZMod ℓ) Z m).app
    ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j').obj L)).symm
  let eE := (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1}).mapIso
    ((compactlySupportedCohomologyGroupSingleIso.{u, 0} (ZMod ℓ) k (Kummer.toSpec G) c m L).symm)
  let eF := (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1}).mapIso
    (Kummer.HcIsoOfCompactification ℓ G hk m c)
  exact ⟨(eA ≪≫ eB ≪≫ eC ≪≫ eD ≪≫ eE ≪≫ eF).addCommGroupIsoToAddEquiv⟩

/-- **d5. Cohomology of the special fibre.** -/
theorem specialFibre_cohomology (hk : ringChar k ≠ 2) (hℓK : IsUnit (ℓ : k))
    {αs : Multiset k} (hnd : αs.Nodup) (f : Polynomial k) {t : ℕ} (htd : t ≤ Multiset.card αs)
    (i : ℤ) :
    Nonempty (VanishingCycles.cohomologyGroup (famZ k αs f t)
        ((smallEtaleDerivedPullbackAb (famι k αs f t)).obj (famK k αs f t ℓ)) i ≃+
      Kummer.Hc k ℓ (fibrePoly (pencilNorm αs f t) 0) hk i) := by
  obtain ⟨j', ψ, hj, hψ, hp, hpb⟩ := exists_specialFibre_chart (k := k) hk hnd f htd
  obtain ⟨e₁⟩ := nonempty_derivedPullback_extensionByZero_iso (pencilC k αs f t).j
    (famι k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) j'
    (Spec.map (CommRingCat.ofHom ψ)) hpb
  obtain ⟨e₂⟩ := nonempty_derivedPullback_famL_iso (ℓ := ℓ) hk hnd f htd ψ hψ
  obtain ⟨e₃⟩ := nonempty_cohomologyGroup_extensionByZero_equiv_Hc (ℓ := ℓ)
    (fibrePoly (pencilNorm αs f t) 0) hk (pullback.snd (famF k αs f t) (specialPoint k)) j' hp i
  -- `ι^* K = ι^* fst^* j_! L = (ι ≫ fst)^* j_! L ≅ j'_! φ^* L ≅ j'_! L'`
  have e₄ : (smallEtaleDerivedPullbackAb (famι k αs f t)).obj (famK k αs f t ℓ) ≅
      (Pencil.derivedExtensionByZeroAb j').obj (kummerComplex ℓ (fibrePoly (pencilNorm αs f t) 0) hk) := by
    refine ((Functor.mapDerivedCategoryCompIsoOfIso
      (smallEtalePullbackAbCompIso (famι k αs f t)
        (pullback.fst (pencilC k αs f t).π (baseToPencilBase k)))).symm.app _) ≪≫
      e₁.app (famL k αs f t ℓ) ≪≫ (Pencil.derivedExtensionByZeroAb j').mapIso e₂
  exact ⟨(((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    ((smallEtaleDerivedGlobalSections _).mapIso e₄)).addCommGroupIsoToAddEquiv).trans e₃⟩

end PencilData
end LocalModel
end ChowlaDraft
