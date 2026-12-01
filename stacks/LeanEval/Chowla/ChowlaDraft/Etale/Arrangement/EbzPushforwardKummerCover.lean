module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.EbzPushforwardPlumbing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-! # Part of the split of `ExtensionByZeroEqPushforward`: Kummer double cover rank -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

section SmoothKummerModelAux

/-- An open immersion `jP : P ⟶ X` whose range is `h⁻¹(W)` is the base change of `W.ι` along `h`. -/
theorem exists_isPullback_of_range_eq {P X Y : Scheme.{u}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (h : X ⟶ Y) (W : Y.Opens) (hr : Set.range jP.base = h.base ⁻¹' (W : Set Y)) :
    ∃ b : P ⟶ W.toScheme, IsPullback jP b h W.ι := by
  have sq : IsPullback (h ⁻¹ᵁ W).ι (h ∣_ W) h W.ι := (isPullback_morphismRestrict h W).flip
  let e : P ≅ (h ⁻¹ᵁ W).toScheme := IsOpenImmersion.isoOfRangeEq jP (h ⁻¹ᵁ W).ι (by
    rw [hr, Scheme.Opens.range_ι]; rfl)
  refine ⟨e.hom ≫ (h ∣_ W), ?_⟩
  refine IsPullback.of_iso sq e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [e]
  · simp
  · simp
  · simp

/-- Sums of odd exponents: `∏ y_k^{e_k} = (∏ y_k) · (∏ y_k^{(e_k-1)/2})²` in a commutative group. -/
theorem prod_zpow_eq_prod_mul_sq {G : Type*} [CommGroup G] {n : ℕ} (y : Fin n → G)
    (e : Fin n → ℤ) (he : ∀ k, Odd (e k)) :
    ∃ d : G, ∏ k, y k ^ e k = (∏ k, y k) * d ^ 2 := by
  refine ⟨∏ k, y k ^ ((e k - 1) / 2), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨f, hf⟩ := he k
  have : (e k - 1) / 2 = f := by omega
  rw [this, hf, ← zpow_natCast, ← zpow_mul, ← zpow_one_add]
  congr 1
  ring_nf
  
/-- The double cover `s² = u` of an affine scheme `V` on which `2` is a unit:
an étale `p : X ⟶ V`, surjective on geometric points, with a unit `s` of `X` with `s² = p^* u`. -/
theorem exists_sqrtCover (V : Scheme.{u}) [IsAffine V] (u : Γ(V, ⊤)ˣ)
    (h2 : IsUnit (2 : Γ(V, ⊤))) :
    ∃ (X : Scheme.{u}) (p : X ⟶ V) (_ : Etale p) (s : Γ(X, ⊤)ˣ),
      (∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V),
        ∃ z' : Spec (.of Ω) ⟶ X, z' ≫ p = z) ∧
      (s : Γ(X, ⊤)) ^ 2 = p.appTop (u : Γ(V, ⊤)) := by
  classical
  let G : Γ(V, ⊤) := u
  let pc : Spec (.of (QuadraticCover.Ring G)) ⟶ V := QuadraticCover.coverHom G ≫ V.isoSpec.inv
  have hG : IsUnit G := u.isUnit
  have happ : ∀ x : Γ(V, ⊤), (Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).hom (pc.appTop x) =
      algebraMap Γ(V, ⊤) (QuadraticCover.Ring G) x := by
    intro x
    rw [Scheme.Hom.comp_appTop]
    have h0 : V.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V, ⊤)).hom := Scheme.toSpecΓ_appTop _
    have h1 : (V.isoSpec.inv.appTop) = (Scheme.ΓSpecIso Γ(V, ⊤)).inv := by
      have := V.isoSpec.inv_hom_id
      have h3 := congrArg Scheme.Hom.appTop this
      rw [Scheme.Hom.comp_appTop, h0] at h3
      refine (cancel_epi (Scheme.ΓSpecIso Γ(V, ⊤)).hom).1 (h3.trans ?_)
      simp
    rw [h1]
    have := congr($(Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap Γ(V, ⊤) (QuadraticCover.Ring G)))).hom
      ((Scheme.ΓSpecIso Γ(V, ⊤)).inv x))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [QuadraticCover.coverHom]
    erw [this]
    simp only [CommRingCat.hom_ofHom]
    congr 1
    exact (Scheme.ΓSpecIso Γ(V, ⊤)).inv_hom_id_apply x
  haveI : Etale (QuadraticCover.coverHom G) := QuadraticCover.etale_coverHom h2 hG
  have hsq : ((Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).inv
      (AdjoinRoot.root (QuadraticCover.poly G))) ^ 2 = pc.appTop G := by
    apply (Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).commRingCatIsoToRingEquiv.injective
    show (Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).hom (_ ^ 2) =
      (Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).hom (pc.appTop G)
    rw [happ, map_pow, Iso.inv_hom_id_apply]
    exact QuadraticCover.root_sq G

  have hunit : IsUnit ((Scheme.ΓSpecIso (.of (QuadraticCover.Ring G))).inv
      (AdjoinRoot.root (QuadraticCover.poly G))) := by
    refine (isUnit_pow_iff (n := 2) (by norm_num)).1 ?_
    rw [hsq]
    exact (u.isUnit).map _
  refine ⟨Spec (.of (QuadraticCover.Ring G)), pc, inferInstance, hunit.unit, ?_, ?_⟩
  · intro Ω _ _ z
    let z0 : Spec (.of Ω) ⟶ Spec (.of Γ(V, ⊤)) := z ≫ V.isoSpec.hom
    let φ0 : Γ(V, ⊤) →+* Ω := (Spec.preimage z0).hom
    haveI : NeZero (2 : Ω) := ⟨by
      have := h2.map φ0
      rw [map_ofNat] at this
      exact this.ne_zero⟩
    obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (φ0 G) 2
    have hroot : (Polynomial.eval₂ φ0 r (QuadraticCover.poly G)) = 0 := by
      unfold QuadraticCover.poly
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hr, sub_self]
    let φ : QuadraticCover.Ring G →+* Ω := AdjoinRoot.lift φ0 r hroot
    refine ⟨Spec.map (CommRingCat.ofHom φ), ?_⟩
    show Spec.map _ ≫ QuadraticCover.coverHom G ≫ V.isoSpec.inv = z
    rw [← Category.assoc, QuadraticCover.coverHom, ← Spec.map_comp]
    have e : CommRingCat.ofHom (algebraMap Γ(V, ⊤) (QuadraticCover.Ring G)) ≫
        CommRingCat.ofHom φ = Spec.preimage z0 := by
      ext a
      exact AdjoinRoot.lift_of (f := QuadraticCover.poly G) (h := hroot)
    rw [e, Spec.map_preimage]
    simp [z0]
  · show (hunit.unit : Γ(Spec (.of (QuadraticCover.Ring G)), ⊤)) ^ 2 = pc.appTop G
    rw [IsUnit.unit_spec]
    exact hsq

end SmoothKummerModelAux

section KummerDoubleCoverRank

variable {K : Type u} [Field K]

open ChowlaDraft.Pencil ChowlaDraft.QuadraticCover ChowlaDraft.KummerSquare Stacks.EtaleCohomology.Purity

/-- The cover `Spec R[Y]/(Y² - a) ⟶ Spec R` is finite locally free of rank `2` for `R ≠ 0`. -/
theorem isFiniteLocallyFreeOfRank_coverHom_two {R : Type u} [CommRing R] [Nontrivial R] (a : R) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (ChowlaDraft.QuadraticCover.coverHom a) 2 := by
  refine (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module _ _ 2).2 ?_
  refine Module.IsFiniteLocallyFreeOfRank.of_basis ?_
  have hd : (ChowlaDraft.QuadraticCover.poly a).natDegree = 2 := by
    unfold ChowlaDraft.QuadraticCover.poly
    exact Polynomial.natDegree_X_pow_sub_C
  exact (AdjoinRoot.powerBasis' (ChowlaDraft.QuadraticCover.monic_poly a)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hd]))

lemma specHom_isoSpec_gen {X T : Scheme.{u}} [IsAffine X] (u : T ⟶ X) (x : Γ(X, ⊤)) :
    specHom (u ≫ X.isoSpec.hom) x = u.appTop x := by
  have h0 : X.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).hom := Scheme.toSpecΓ_appTop _
  show (u ≫ X.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(X, ⊤)).inv x) = _
  rw [appTop_comp_apply, h0]
  congr 1
  exact (Scheme.ΓSpecIso Γ(X, ⊤)).inv_hom_id_apply x

/-- The coordinate `t` on `𝔾_m`. -/
noncomputable abbrev tG (K : Type u) [Field K] : Γ((punctured K).toScheme, ⊤) := tSec (𝟙 (punctured K).toScheme)

lemma hom_ext_sqPre {T : Scheme.{u}} {f f' : T ⟶ (squarePreimage K).toScheme}
    (h1 : f ≫ kummerDoubleCover K = f' ≫ kummerDoubleCover K)
    (h2 : (f ≫ (squarePreimage K).ι).appTop (coordinate K) =
      (f' ≫ (squarePreimage K).ι).appTop (coordinate K)) : f = f' := by
  rw [← cancel_mono (squarePreimage K).ι]
  have key : ∀ m : T ⟶ (squarePreimage K).toScheme, (m ≫ (squarePreimage K).ι) ≫
      affineLine K ↘ Spec (.of K) =
      (m ≫ kummerDoubleCover K) ≫ (punctured K).ι ≫ affineLine K ↘ Spec (.of K) := by
    intro m
    rw [Category.assoc, sqIota_over]
    simp
  apply AffineSpace.hom_ext
  · rw [key f, key f', h1]
  · intro i
    obtain ⟨i⟩ := i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h2

/-- The isomorphism `D(t²) ≅ Spec Γ(𝔾_m)[Y]/(Y² - t)` over `𝔾_m ≅ Spec Γ(𝔾_m)`. -/
lemma exists_iso_kummerDoubleCover :
    ∃ e : (squarePreimage K).toScheme ≅ Spec (.of (Ring (tG K))),
      kummerDoubleCover K = e.hom ≫ coverHom (tG K) ≫ (punctured K).toScheme.isoSpec.inv := by
  set P0 := (punctured K).toScheme with hP0
  set sp : P0 ⟶ Spec (.of Γ(P0, ⊤)) := P0.isoSpec.hom with hsp
  set t0 : Γ(P0, ⊤) := tG K with ht0
  have ht0u : IsUnit t0 := isUnit_tSec _
  set W := (squarePreimage K).toScheme with hW
  set sW : Γ(W, ⊤) := (squarePreimage K).ι.appTop (coordinate K) with hsW
  have hsq : sW ^ 2 = (kummerDoubleCover K).appTop t0 := by
    have := congrArg (fun m => m.appTop (coordinate K)) (kummerDoubleCover_comp_ι (K := K))
    simp only [appTop_comp_apply, squareMap_appTop_coordinate, map_pow] at this
    rw [hsW, ← this]
    simp [ht0, tG, tSec]
  have hsq' : sW ^ 2 = specHom (kummerDoubleCover K ≫ sp) t0 := by
    rw [hsp, specHom_isoSpec_gen, hsq]
  let e1 : W ⟶ Spec (.of (Ring t0)) := sqrtHom t0 (kummerDoubleCover K ≫ sp) sW hsq'
  have e1c : e1 ≫ coverHom t0 = kummerDoubleCover K ≫ sp := sqrtHom_coverHom _ _ _ _
  have e1r : rootSec t0 e1 = sW := appTop_sqrtHom_root _ _ _ _
  have hrs : rootSec t0 (𝟙 (Spec (.of (Ring t0)))) ^ 2 =
      specHom (coverHom t0) t0 := rootSec_sq t0 _ (Category.id_comp _)
  have hu : IsUnit (rootSec t0 (𝟙 (Spec (.of (Ring t0))))) := by
    refine (isUnit_pow_iff two_ne_zero).1 ?_
    rw [hrs]
    exact ht0u.map _
  let f0 : Spec (.of (Ring t0)) ⟶ Spec (.of K) :=
    coverHom t0 ≫ P0.isoSpec.inv ≫ (punctured K).ι ≫ affineLine K ↘ Spec (.of K)
  let e2 : Spec (.of (Ring t0)) ⟶ W := toSquarePre f0 _ hu
  have e2a : (e2 ≫ (squarePreimage K).ι).appTop (coordinate K) =
      rootSec t0 (𝟙 (Spec (.of (Ring t0)))) := toSquarePre_appTop _ _ _
  have e2c : e2 ≫ kummerDoubleCover K = coverHom t0 ≫ P0.isoSpec.inv := by
    rw [← cancel_mono (punctured K).ι, Category.assoc, Category.assoc, kummerDoubleCover_comp_ι,
      ← Category.assoc e2]
    apply AffineSpace.hom_ext
    · rw [Category.assoc, squareMap_over, toSquarePre_over]
      simp [f0] <;> rfl
    · intro i
      obtain ⟨i⟩ := i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      show (_ ≫ squareMap K).appTop (coordinate K) = _
      rw [comp_squareMap_appTop, e2a, hrs]
      have hinv : ∀ x : Γ(P0, ⊤), P0.isoSpec.inv.appTop x = (Scheme.ΓSpecIso Γ(P0, ⊤)).inv x := by
        intro x
        have h0 : P0.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(P0, ⊤)).hom :=
          Scheme.toSpecΓ_appTop _
        have : P0.isoSpec.inv.appTop x =
            P0.isoSpec.inv.appTop (P0.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(P0, ⊤)).inv x)) := by
          rw [h0]; congr 1; exact ((Scheme.ΓSpecIso Γ(P0, ⊤)).inv_hom_id_apply x).symm
        rw [this, ← appTop_comp_apply]
        simp
      show _ = (QuadraticCover.coverHom t0 ≫ P0.isoSpec.inv ≫ (punctured K).ι).appTop (coordinate K)
      rw [appTop_comp_apply, appTop_comp_apply]
      have : (punctured K).ι.appTop (coordinate K) = t0 := by simp [ht0, tG, tSec]
      rw [this, hinv]
      rfl
  have hr1 : rootSec t0 (𝟙 (Spec (.of (Ring t0)))) =
      (Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly t0)) := by simp [rootSec]
  have e12 : e1 ≫ e2 = 𝟙 W := by
    refine hom_ext_sqPre ?_ ?_
    · rw [Category.assoc, e2c, ← Category.assoc, e1c, Category.assoc, hsp]; simp
    · rw [Category.assoc, appTop_comp_apply, e2a, hr1, Category.id_comp]
      exact e1r
  have e21 : e2 ≫ e1 = 𝟙 _ := by
    refine hom_ext_sqrt t0 ?_ ?_
    · rw [Category.assoc, e1c, ← Category.assoc, e2c]; simp [hsp]
    · rw [appTop_comp_apply]
      have e1r' : e1.appTop ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root (poly t0))) = sW := e1r
      rw [e1r']
      exact e2a
  refine ⟨⟨e1, e2, e12, e21⟩, ?_⟩
  show _ = e1 ≫ _
  rw [← Category.assoc, e1c, Category.assoc]
  change _ = _ ≫ P0.isoSpec.hom ≫ P0.isoSpec.inv
  rw [Iso.hom_inv_id, Category.comp_id]

end KummerDoubleCoverRank


end ChowlaDraft
