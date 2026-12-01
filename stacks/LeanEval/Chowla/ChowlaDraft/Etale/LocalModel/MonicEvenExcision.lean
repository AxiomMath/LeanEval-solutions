
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Central
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.ChartProjHom
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.KummerPullback
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Projectivisation
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.ProjKillZero
import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Geometry for the excision `U_G ⊂ A'.U ⊃ B.U` (node MON-a, `m` even)

General-arrangement ingredients for `monicEven_exists_excisionData`:

* (a) `GenPosArrangement.exists_chart_openImmersion`: `x ↦ [1 : x]` is an open immersion
  `Spec k[x][1/∏ ℓ_i(1,x)] ⟶ A.U` with range `{x₀ ≠ 0}` and `p^#(g) u² = G`;
* (b) `GenPosArrangement.exists_closedImmersion_complement`: `B.U ⟶ A.U` closed immersion onto
  `{x₀ = 0}` when the forms of `A` restrict to the forms of `B`;
* (c) `GenPosArrangement.exists_kummerSheaf_of_chart`: Kummer sheaf of `A` restricting to `L_G`;
* (d) `GenPosArrangement.isKummerSheaf_inverseImage`: its pullback to `B` is a Kummer sheaf.
-/

section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial

namespace ChowlaDraft
namespace GenPosArrangement

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- `G = ∏_{i} ℓ_i(1, x)` over *all* the forms (unlike `affineProd`, which omits `i = 0`). -/
noncomputable def affineProdAll {t r : ℕ} (A : GenPosArrangement k t r) : MvPolynomial (Fin t) k :=
  ∏ i : Fin (r + 1), A.affineForm i

/-- The open `{x₀ ≠ 0}` of `A.U`. -/
noncomputable def chartOpen {t r : ℕ} (A : GenPosArrangement k t r) : A.U.Opens :=
  A.ι ⁻¹ᵁ Proj.basicOpen (Arrangement.gradedPieces k t) (MvPolynomial.X 0)

/-- On the affine chart of a general-position arrangement, the product of the linear forms evaluates (at the universal chart point) to a unit of the principal-open ring. -/
theorem isUnit_aeval_chartPt_prodForm' {t r : ℕ} (A : GenPosArrangement k t r) :
    IsUnit (aeval (LocalModel.chartPt k t A.affineProdAll) A.prodForm) := by
  have : aeval (LocalModel.chartPt k t A.affineProdAll) A.prodForm =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t A.affineProdAll) A.affineProdAll := by
    rw [GenPosArrangement.prodForm, map_prod, GenPosArrangement.affineProdAll, map_prod]
    exact Finset.prod_congr rfl fun i _ => LocalModel.aeval_chartPt_formPoly A _ i
  rw [this]
  exact Kummer.isUnit_G _

open HomogeneousLocalization in
/-- The chart ring map `A_{(X₀ ∏ℓ)} → R` of the dehomogenisation, composed with `awayMap`, is
`projHom`. -/
theorem projHom_eq_comp_awayMap {t r : ℕ} (A : GenPosArrangement k t r) {R : Type u} [CommRing R]
    [Algebra k R] {x : Fin (t + 1) → R} (hx : IsUnit (aeval x A.prodForm))
    (hx' : IsUnit (aeval x (MvPolynomial.X 0 * A.prodForm))) :
    A.projHom hx = ((IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 * A.prodForm))
        (MvPolynomial.X 0 * A.prodForm)
        (g := (aeval x : MvPolynomial (Fin (t + 1)) k →ₐ[k] R).toRingHom) hx').comp
        (algebraMap (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k)
          (MvPolynomial.X 0 * A.prodForm)) (Localization.Away (MvPolynomial.X 0 * A.prodForm)))).comp
      (awayMap (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k)
        (e := 1) (f := A.prodForm) (g := MvPolynomial.X 0) (x := MvPolynomial.X 0 * A.prodForm)
        (by rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_X _ _)
        (mul_comm _ _)) := by
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply, projHom, HomogeneousLocalization.algebraMap_apply]
  rw [val_awayMap]
  have : (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 * A.prodForm))
        (MvPolynomial.X 0 * A.prodForm)
        (g := (aeval x : MvPolynomial (Fin (t + 1)) k →ₐ[k] R).toRingHom) hx').comp
      (Localization.awayLift (algebraMap (MvPolynomial (Fin (t + 1)) k) _) _
        (isUnit_of_dvd_unit (map_dvd _ (⟨MvPolynomial.X 0, mul_comm _ _⟩ : A.prodForm ∣ MvPolynomial.X 0 * A.prodForm)) (IsLocalization.Away.algebraMap_isUnit _))) =
      (IsLocalization.Away.lift (S := Localization.Away A.prodForm) A.prodForm
        (g := (aeval x : MvPolynomial (Fin (t + 1)) k →ₐ[k] R).toRingHom) hx) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers A.prodForm) ?_
    refine RingHom.ext fun b => ?_
    simp [IsLocalization.Away.lift_eq, Localization.awayLift]
  exact (congrArg (fun φ => φ a.val) this).symm

/-- **(a)** The dehomogenisation `x ↦ [1 : x]`,
`A.projMap`, is an open immersion `Spec k[x][1/G] ⟶ A.U` (`G = ∏ ℓ_i(1,x)`) onto `{x₀ ≠ 0}`;
it lies over `k`, and `p^#(g) · u² = G` for the unit `g = ∏ℓ_i/ℓ_0^{r+1}` when `r + 1 = 2m`. -/
theorem exists_chart_openImmersion {t r : ℕ} (A : GenPosArrangement k t r) {m : ℕ}
    (hm : r + 1 = 2 * m) :
    ∃ (jU : Kummer.U k A.affineProdAll ⟶ A.U) (_ : IsOpenImmersion jU)
      (u : (PrincipalOpenRing k t A.affineProdAll)ˣ),
      jU ≫ A.toSpec = Kummer.toSpec A.affineProdAll ∧
      Set.range jU = (A.chartOpen : Set A.U) ∧
      (Scheme.ΓSpecIso (.of (PrincipalOpenRing k t A.affineProdAll))).hom
          (jU.appTop (A.gUnit : Γ(A.U, ⊤))) * (u : PrincipalOpenRing k t A.affineProdAll) ^ 2 =
        algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t A.affineProdAll) A.affineProdAll := by
  classical
  set G := A.affineProdAll with hGdef
  have hx := isUnit_aeval_chartPt_prodForm' A
  have hX0 : aeval (LocalModel.chartPt k t G) (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) k) = 1 := by
    simp [LocalModel.chartPt]
  have hx' : IsUnit (aeval (LocalModel.chartPt k t G) (MvPolynomial.X 0 * A.prodForm)) := by
    rw [map_mul, hX0, one_mul]; exact hx
  have hG : ProjChart.dehom k t A.prodForm = G := by
    simp only [GenPosArrangement.prodForm, map_prod, GenPosArrangement.dehom_formPoly, hGdef,
      GenPosArrangement.affineProdAll]
  have hbij := LocalModel.bijective_projHomAux (k := k) (t := t) (P := A.prodForm) (r := r + 1)
    A.prodForm_mem rfl hG hx'
  set φ' := ((IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 * A.prodForm))
        (MvPolynomial.X 0 * A.prodForm)
        (g := (aeval (LocalModel.chartPt k t G) : MvPolynomial (Fin (t + 1)) k →ₐ[k]
          PrincipalOpenRing k t G).toRingHom) hx').comp
        (algebraMap (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k) (MvPolynomial.X 0 * A.prodForm))
          (Localization.Away (MvPolynomial.X 0 * A.prodForm)))) with hφ'
  haveI : IsIso (Spec.map (CommRingCat.ofHom φ')) :=
    inferInstanceAs (IsIso (Spec.map (RingEquiv.ofBijective φ' hbij).toCommRingCatIso.hom))
  have hg1 : (MvPolynomial.X 0 : MvPolynomial (Fin (t + 1)) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k 1 := by
    rw [MvPolynomial.mem_homogeneousSubmodule]; exact MvPolynomial.isHomogeneous_X _ _
  have hfac : A.projMap hx ≫ A.ι = Spec.map (CommRingCat.ofHom φ') ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k)
        (MvPolynomial.X 0 * A.prodForm)
        (by simpa [add_comm] using SetLike.mul_mem_graded hg1 A.prodForm_mem) (by omega) := by
    have h1 := Proj.SpecMap_awayMap_awayι (Arrangement.gradedPieces k t) A.prodForm_mem
      (Nat.succ_pos r) hg1 (x := MvPolynomial.X 0 * A.prodForm) (mul_comm _ _)
    rw [projMap, Category.assoc]
    have h3 : A.isoSpecAway.inv ≫ A.ι = Proj.awayι (Arrangement.gradedPieces k t) A.prodForm
      A.prodForm_mem (Nat.succ_pos r) := rfl
    rw [h3, projHom_eq_comp_awayMap A hx hx']
    have hcomp : ∀ {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z] (f : X →+* Y)
        (g : Y →+* Z), Spec.map (CommRingCat.ofHom (g.comp f)) =
        Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
      fun f g => Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    rw [hcomp, Category.assoc, h1]
    rfl
  have hopen : IsOpenImmersion (A.projMap hx) := by
    haveI : IsOpenImmersion (A.projMap hx ≫ A.ι) := by
      rw [hfac]; infer_instance
    exact IsOpenImmersion.of_comp _ A.ι
  have hunit : IsUnit (aeval (LocalModel.chartPt k t G) (A.formPoly 0)) := by
    have : aeval (LocalModel.chartPt k t G) A.prodForm =
        aeval (LocalModel.chartPt k t G) (A.formPoly 0) *
          aeval (LocalModel.chartPt k t G) A.prodTail := by
      rw [A.prodForm_eq, map_mul]
    rw [this] at hx
    exact isUnit_of_mul_isUnit_left hx
  have hform : aeval (LocalModel.chartPt k t G) A.prodForm =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) G := by
    rw [GenPosArrangement.prodForm, map_prod, hGdef, GenPosArrangement.affineProdAll, map_prod]
    exact Finset.prod_congr rfl fun i _ => LocalModel.aeval_chartPt_formPoly A _ i
  refine ⟨A.projMap hx, hopen, (hunit.pow m).unit, A.projMap_toSpec hx, ?_, ?_⟩
  · have hrange : Set.range (A.projMap hx ≫ A.ι) =
        (Proj.basicOpen (Arrangement.gradedPieces k t) (MvPolynomial.X 0 * A.prodForm) :
          Set (Arrangement.ProjSpace k t)) := by
      rw [hfac]
      simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      rw [Set.range_eq_univ.2 (Scheme.Hom.surjective _), Set.image_univ]
      exact congrArg (fun U : (Arrangement.ProjSpace k t).Opens => (U : Set (Arrangement.ProjSpace k t)))
        (Proj.opensRange_awayι (Arrangement.gradedPieces k t) _ _ _)
    ext y
    have hy : A.ι y ∈ (A.opens : Set (Arrangement.ProjSpace k t)) := by
      rw [← Scheme.Opens.range_ι (U := A.opens)]; exact ⟨y, rfl⟩
    have hinj : Function.Injective A.ι := A.ι.isOpenEmbedding.injective
    have : y ∈ Set.range (A.projMap hx) ↔ A.ι y ∈ Set.range (A.projMap hx ≫ A.ι) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact (hinj.mem_set_image).symm
    rw [this, hrange]
    rw [Proj.basicOpen_mul]
    change _ ↔ A.ι y ∈ (Proj.basicOpen (Arrangement.gradedPieces k t) (MvPolynomial.X 0) : Set _)
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
  · have key := A.ΓSpecIso_projMap_gUnit hx hm
    rw [hform] at key
    simpa using key

/-- The image of the closed immersion `iZ : B.U ⟶ A.U` (setting the zeroth coordinate to zero) is exactly the complement of the chart open `{x₀ ≠ 0}` in `A.U`. -/
theorem range_iZ_eq {s r : ℕ} (A : GenPosArrangement k (s + 1) r)
    (B : GenPosArrangement k s r) (hAB : ∀ i j, A.form i j.succ = B.form i j) :
    Set.range (KillZero.iZ A B hAB) = (A.chartOpen : Set A.U)ᶜ := by
  have hy : ∀ y : A.U, y ∈ (A.chartOpen : Set A.U) ↔
      (MvPolynomial.X 0 : MvPolynomial (Fin (s + 2)) k) ∉
        (A.ι y).asHomogeneousIdeal.toIdeal := fun y => by
    change A.ι y ∈ Proj.basicOpen _ _ ↔ _
    rw [Proj.mem_basicOpen]
    exact Iff.rfl
  ext y
  rw [Set.mem_compl_iff, hy, not_not, ← KillZero.mem_range_map_iff]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨B.ι z, ?_⟩
    exact (congrArg (fun f => f z) (KillZero.iZ_ι A B hAB)).symm
  · rintro ⟨w, hw⟩
    have hwB : w ∈ B.opens := by
      rw [← KillZero.preimage_opens A B hAB]
      change KillZero.map k s w ∈ A.opens
      rw [hw]
      exact y.2
    obtain ⟨z, rfl⟩ : w ∈ Set.range B.ι := by
      rw [Scheme.Opens.range_ι]; exact hwB
    refine ⟨z, A.opens.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f => f z) (KillZero.iZ_ι A B hAB)).trans hw

/-- **(b)**  If the forms of `A` (in `ℙ^{s+1}`) restrict to the
forms of `B` (in `ℙ^s`) on `{x₀ = 0}`, then `B.U ⟶ A.U` is a closed immersion onto the complement of
`{x₀ ≠ 0}`, over `k`, and `g_A` restricts to `g_B`.  (Proj of the quotient `k[X]/(X₀)`.) -/
theorem exists_closedImmersion_complement {s r : ℕ} (A : GenPosArrangement k (s + 1) r)
    (B : GenPosArrangement k s r) (hAB : ∀ i j, A.form i j.succ = B.form i j) :
    ∃ (iZ : B.U ⟶ A.U) (_ : IsClosedImmersion iZ),
      iZ ≫ A.toSpec = B.toSpec ∧ Set.range iZ = (A.chartOpen : Set A.U)ᶜ ∧
      iZ.appTop (A.gUnit : Γ(A.U, ⊤)) = (B.gUnit : Γ(B.U, ⊤)) := by
  refine ⟨KillZero.iZ A B hAB, inferInstance, ?_, range_iZ_eq A B hAB,
    KillZero.iZ_appTop_gUnit A B hAB⟩
  change KillZero.iZ A B hAB ≫ A.ι ≫ Arrangement.ProjSpace.toSpec k (s + 1) = _
  rw [← Category.assoc, KillZero.iZ_ι, Category.assoc, KillZero.map_comp_toSpec]

/-- **(c)** The Kummer sheaf of `A` and its restriction to the chart. -/
theorem exists_kummerSheaf_of_chart {t r : ℕ} (A : GenPosArrangement k t r) (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) (ht : 1 ≤ t) (hr : Even (r + 1)) {m : ℕ} (hm : r + 1 = 2 * m)
    (jU : Kummer.U k A.affineProdAll ⟶ A.U) [IsOpenImmersion jU]
    (u : (PrincipalOpenRing k t A.affineProdAll)ˣ)
    (hpg : (Scheme.ΓSpecIso (.of (PrincipalOpenRing k t A.affineProdAll))).hom
          (jU.appTop (A.gUnit : Γ(A.U, ⊤))) * (u : PrincipalOpenRing k t A.affineProdAll) ^ 2 =
        algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t A.affineProdAll) A.affineProdAll) :
    ∃ L : EtaleModules.{u, 0} (ZMod ℓ) A.U,
      Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom A.gUnit)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (A.gUnit : Γ(A.U, ⊤))))) ℓ) ≅ ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L) ∧
      A.IsKummerSheaf ℓ L ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L ≅
        Kummer.kummerSheaf k ℓ A.affineProdAll hk) := by
  have h2 : IsUnit (2 : Γ(A.U, ⊤)) := A.isUnit_two_gamma hk
  obtain ⟨L, hcov, ⟨hiso⟩⟩ := LocalModel.exists_kummerSheaf_pullback_aux (ℓ := ℓ) A hℓ2 hk
    A.affineProdAll jU A.gUnit u h2 hpg
  refine ⟨L, hcov, A.isKummerSheaf_of_oddAlong ℓ A.gUnit h2
    (fun i => A.oddAlong_gUnit ht hr i) L hcov, ⟨?_⟩⟩
  exact ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) jU).symm.app L) ≪≫ hiso.symm

/-- **(d)** Pullback of the Kummer sheaf along a morphism
`i : B.U ⟶ A.U` with `i^#(g_A) = g_B` is a Kummer sheaf of `B`: finite base change of the cover
`y² = g_A` (`nonempty_inverseImage_cokernel_unit_iso`) and `isKummerSheaf_of_oddAlong`. -/
theorem isKummerSheaf_inverseImage {s r s' r' : ℕ} (A : GenPosArrangement k s r)
    (B : GenPosArrangement k s' r') (hk : ringChar k ≠ 2) (hs' : 1 ≤ s') (hr' : Even (r' + 1))
    (i : B.U ⟶ A.U) (hi : i.appTop (A.gUnit : Γ(A.U, ⊤)) = (B.gUnit : Γ(B.U, ⊤)))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (hL : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (A.kummerCoverHom A.gUnit)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (A.gUnit : Γ(A.U, ⊤))))) ℓ) ≅ ExtensionTorsor.unitSheaf (X := A.U) ℓ ⊞ L)) :
    B.IsKummerSheaf ℓ ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj L) := by
  have h2A : IsUnit (2 : Γ(A.U, ⊤)) := A.isUnit_two_gamma hk
  have h2B : IsUnit (2 : Γ(B.U, ⊤)) := B.isUnit_two_gamma hk
  have hfin : IsFinite (A.kummerCoverHom A.gUnit) := by
    unfold GenPosArrangement.kummerCoverHom
    have := ChowlaDraft.QuadraticCover.isFinite_coverHom (G := (A.gUnit : Γ(A.U, ⊤)))
    infer_instance
  let φ0 : Γ(A.U, ⊤) ⟶ Γ(B.U, ⊤) := i.appTop
  have hq : i ≫ A.U.isoSpec.hom = B.U.isoSpec.hom ≫ Spec.map φ0 := by
    have h1 := Scheme.toSpecΓ_naturality i
    exact h1
  have hi' : i = B.U.isoSpec.hom ≫ Spec.map φ0 ≫ A.U.isoSpec.inv := by
    rw [← Category.assoc, ← hq]; simp
  obtain ⟨g', hg'⟩ := ChowlaDraft.KummerBridge.exists_isPullback_coverHom
    (G := (A.gUnit : Γ(A.U, ⊤))) φ0.hom
  have tA : IsPullback (𝟙 _) (ChowlaDraft.QuadraticCover.coverHom (A.gUnit : Γ(A.U, ⊤)))
      (A.kummerCoverHom A.gUnit) A.U.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by simp [GenPosArrangement.kummerCoverHom]⟩
  have sq1 : IsPullback g' (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (A.gUnit : Γ(A.U, ⊤))))
      (A.kummerCoverHom A.gUnit) (Spec.map φ0 ≫ A.U.isoSpec.inv) := by
    simpa using hg'.paste_horiz tA
  have tB : IsPullback (𝟙 _)
      (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (A.gUnit : Γ(A.U, ⊤))) ≫ B.U.isoSpec.inv)
      (ChowlaDraft.QuadraticCover.coverHom (φ0.hom (A.gUnit : Γ(A.U, ⊤)))) B.U.isoSpec.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have sq2 := tB.paste_horiz sq1
  rw [← hi'] at sq2
  have hex : ∀ G : Γ(B.U, ⊤), φ0.hom (A.gUnit : Γ(A.U, ⊤)) = G →
      ∃ g'' : Spec (.of (ChowlaDraft.QuadraticCover.Ring G)) ⟶ _,
        IsPullback g'' (ChowlaDraft.QuadraticCover.coverHom G ≫ B.U.isoSpec.inv)
          (A.kummerCoverHom A.gUnit) i := by
    intro G h; subst h; exact ⟨_, sq2⟩
  obtain ⟨g'', sq⟩ := hex (B.gUnit : Γ(B.U, ⊤)) hi
  obtain ⟨e⟩ := hL
  have sq' : IsPullback g'' (B.kummerCoverHom B.gUnit) (A.kummerCoverHom A.gUnit) i := sq
  haveI := isIso_etaleModuleBaseChange_app_of_isFinite.{u, 0} (ZMod ℓ)
    (A.kummerCoverHom A.gUnit) i g'' (B.kummerCoverHom B.gUnit) sq'
    (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
      (A.gUnit : Γ(A.U, ⊤))))) ℓ)
  let β := asIso ((etaleModuleBaseChangeGeneral.{u, 0} (ZMod ℓ) (A.kummerCoverHom A.gUnit) i g''
    (B.kummerCoverHom B.gUnit) sq'.w).app (ExtensionTorsor.unitSheaf (X := Spec (.of
      (ChowlaDraft.QuadraticCover.Ring (A.gUnit : Γ(A.U, ⊤))))) ℓ))
  haveI : PreservesBiproductsOfShape WalkingPair
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i) := PreservesFiniteBiproducts.preserves
  haveI : PreservesBinaryBiproducts (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  have hcov : Nonempty ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) (B.kummerCoverHom B.gUnit)).obj
        (ExtensionTorsor.unitSheaf (X := Spec (.of (ChowlaDraft.QuadraticCover.Ring
          (B.gUnit : Γ(B.U, ⊤))))) ℓ) ≅
      ExtensionTorsor.unitSheaf (X := B.U) ℓ ⊞
        (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj L) :=
    ⟨(etaleModuleDirectImage.{u, 0} (ZMod ℓ) (B.kummerCoverHom B.gUnit)).mapIso
        (unitSheafInverseImageIso (ℓ := ℓ) g'').symm ≪≫ β.symm ≪≫
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).mapIso e ≪≫
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).mapBiprod _ _ ≪≫
      biprod.mapIso (unitSheafInverseImageIso (ℓ := ℓ) i) (Iso.refl _)⟩
  exact B.isKummerSheaf_of_oddAlong ℓ B.gUnit h2B (fun j => B.oddAlong_gUnit hs' hr' j) _ hcov

end GenPosArrangement
end ChowlaDraft
