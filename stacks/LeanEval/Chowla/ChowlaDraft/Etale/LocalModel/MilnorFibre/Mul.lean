import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorFibre.Translate
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Central
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Monic
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MilnorIndep
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.PencilData
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.ShriekConstantCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Multiplicativity of the Milnor fibre data

Pullback of `extByZeroKummer` along products with a function nonvanishing at the point, and
the factorization `pencilNorm_eq` (split from `MilnorFibre.lean`).
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The pullback of a polynomial `G` (a global function on `𝔸^{n+1}`) to a scheme over `𝔸^{n+1}`,
as a global section. -/
noncomputable def pullbackFunction {n : ℕ} {F : Scheme.{u}} (f : F ⟶ Kummer.affSpace n k)
    (G : MvPolynomial (Fin (n + 1)) k) : Γ(F, ⊤) :=
  f.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) k))).inv G)

/-- Base change of a localization `A → A_G` along a ring map `ψ : A → R`: `R → R_{ψ G}`. -/
theorem exists_isPullback_spec_localization {A R Ag Rg : Type u} [CommRing A] [CommRing R]
    [CommRing Ag] [CommRing Rg] [Algebra A Ag] [Algebra R Rg] (ψ : A →+* R) (G : A)
    [IsLocalization.Away G Ag] [IsLocalization.Away (ψ G) Rg] :
    ∃ φ : Ag →+* Rg, φ.comp (algebraMap A Ag) = (algebraMap R Rg).comp ψ ∧
      IsPullback (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (algebraMap R Rg)))
        (Spec.map (CommRingCat.ofHom (algebraMap A Ag))) (Spec.map (CommRingCat.ofHom ψ)) := by
  have hu : IsUnit ((algebraMap R Rg).comp ψ G) := IsLocalization.Away.algebraMap_isUnit (ψ G)
  let φ : Ag →+* Rg := IsLocalization.Away.lift (S := Ag) G
    (g := (algebraMap R Rg).comp ψ) hu
  have hc : φ.comp (algebraMap A Ag) = (algebraMap R Rg).comp ψ := IsLocalization.lift_comp _
  refine ⟨φ, hc, ?_⟩
  have hM : (Submonoid.powers G).map ψ = Submonoid.powers (ψ G) := by
    rw [Submonoid.map_powers]
  haveI : IsLocalization ((Submonoid.powers G).map ψ) Rg := by
    rw [hM]; infer_instance
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization ψ φ hc (Submonoid.powers G))).flip

/-- Precomposing a pullback square with an isomorphism on the corner. -/
theorem isPullback_comp_inv {F Q U A' : Scheme.{u}} (θ : F ⟶ Q) [IsIso θ] (q : Q ⟶ A')
    (j : U ⟶ A') {P : Scheme.{u}} (a : P ⟶ U) (b : P ⟶ Q) (sq : IsPullback a b j q) :
    IsPullback a (b ≫ CategoryTheory.inv θ) j (θ ≫ q) := by
  have h2 : IsPullback (CategoryTheory.inv θ) q (θ ≫ q) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have := sq.flip.paste_horiz h2
  simpa using this.flip

open KummerBridge QuadraticCover in
/-- The inverse image of the Kummer sheaf `L_G` along `Spec φ` for any ring map
`φ : k[x][1/G] → B` is the cokernel of the unit of the double cover `y² = φ G` of `Spec B`. -/
theorem nonempty_inverseImage_kummerSheaf_iso_cokernel {k : Type u} [Field k] {ℓ : ℕ}
    [Fact ℓ.Prime] {n : ℕ} (G : MvPolynomial (Fin n) k) (hk : ringChar k ≠ 2) {B : Type u}
    [CommRing B] (φ : PrincipalOpenRing k n G →+* B) :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod ℓ)
      (Spec.map (CommRingCat.ofHom φ))).obj (Kummer.kummerSheaf k ℓ G hk) ≅
      Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ)
        (coverHom (φ (algebraMap _ _ G)))).unit.app (Kummer.constSheaf ℓ (Spec (.of B))))) := by
  let g0 := algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G
  obtain ⟨g', hg'⟩ := exists_isPullback_coverHom (G := g0) φ
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod ℓ) (coverHom g0)
    (Spec.map (CommRingCat.ofHom φ)) g' (coverHom (φ g0)) hg' (Kummer.constSheaf ℓ (Kummer.U k G))
  let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).obj
      (Kummer.constSheaf ℓ (Kummer.U k G)) ≅ Kummer.constSheaf ℓ (Spec (.of B)) :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (Spec.map (CommRingCat.ofHom φ))).app _
  exact ⟨e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) (coverHom (φ g0)) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod ℓ) (coverHom (φ g0))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coverHom (φ g0))).unit.naturality
      e₂.hom).symm⟩

open KummerBridge QuadraticCover in
/-- **Square classes pull back**: if along `f : F ⟶ 𝔸^{n+1}` (`F` affine) the function `G₂` pulls
back to the square of a unit, then `f⁻¹ j_! L_{G₁G₂} ≅ f⁻¹ j_! L_{G₁}`: over
`f⁻¹ U_{G₁G₂} = f⁻¹ U_{G₁}` the double covers `y² = G₁G₂` and `y² = G₁` are identified by
`y ↦ y u⁻¹`. -/
theorem nonempty_pullback_extByZeroKummer_mul_of_sq (hk : ringChar k ≠ 2) {n : ℕ}
    (G₁ G₂ : MvPolynomial (Fin (n + 1)) k) {F : Scheme.{u}} [IsAffine F]
    (f : F ⟶ Kummer.affSpace n k)
    (u : Γ(F, ⊤)ˣ) (hu : pullbackFunction f G₂ = (u : Γ(F, ⊤)) ^ 2) :
    Nonempty ((smallEtaleDerivedPullbackAb f).obj (Kummer.extByZeroKummer ℓ hk (G₁ * G₂)) ≅
      (smallEtaleDerivedPullbackAb f).obj (Kummer.extByZeroKummer ℓ hk G₁)) := by
  classical
  let ψc : CommRingCat.of (MvPolynomial (Fin (n + 1)) k) ⟶ Γ(F, ⊤) :=
    (Scheme.ΓSpecIso _).inv ≫ f.appTop
  let ψ : MvPolynomial (Fin (n + 1)) k →+* Γ(F, ⊤) := ψc.hom
  have hψ : ∀ G, pullbackFunction f G = ψ G := fun G => rfl
  have hf : f = F.toSpecΓ ≫ Spec.map ψc := by
    show f = F.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso _).inv ≫ f.appTop)
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc]
    simp [Kummer.affSpace]
  have hψ12 : ψ (G₁ * G₂) = ψ G₁ * (u : Γ(F, ⊤)) ^ 2 := by
    rw [map_mul, ← hu]; rfl
  let Rg := Localization.Away (ψ (G₁ * G₂))
  have hAs : Associated (ψ (G₁ * G₂)) (ψ G₁) := by
    rw [hψ12]; exact associated_mul_unit_left _ _ (u.isUnit.pow 2)
  haveI : IsLocalization.Away (ψ G₁) Rg := IsLocalization.Away.of_associated hAs
  obtain ⟨φ₁₂, hc₁₂, sq₁₂⟩ := exists_isPullback_spec_localization
    (Ag := PrincipalOpenRing k (n + 1) (G₁ * G₂)) (Rg := Rg) ψ (G₁ * G₂)
  obtain ⟨φ₁, hc₁, sq₁⟩ := exists_isPullback_spec_localization
    (Ag := PrincipalOpenRing k (n + 1) G₁) (Rg := Rg) ψ G₁
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(F, ⊤) Rg)) ≫
      CategoryTheory.inv F.toSpecΓ) := by
    haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Γ(F, ⊤) Rg))) :=
      IsOpenImmersion.of_isLocalization (ψ (G₁ * G₂))
    infer_instance
  have sqF₁₂ := isPullback_comp_inv F.toSpecΓ (Spec.map ψc) _ _ _ sq₁₂
  have sqF₁ := isPullback_comp_inv F.toSpecΓ (Spec.map ψc) _ _ _ sq₁
  rw [← hf] at sqF₁₂ sqF₁
  let u' : Rgˣ := Units.map (algebraMap Γ(F, ⊤) Rg).toMonoidHom u
  have hh : φ₁₂ (algebraMap _ _ (G₁ * G₂)) = φ₁ (algebraMap _ _ G₁) * (u' : Rg) ^ 2 := by
    have e12 := RingHom.congr_fun hc₁₂ (G₁ * G₂)
    have e1 := RingHom.congr_fun hc₁ G₁
    simp only [RingHom.comp_apply] at e12 e1
    have h2 : algebraMap Γ(F, ⊤) Rg (ψ G₁ * (u : Γ(F, ⊤)) ^ 2) =
        algebraMap Γ(F, ⊤) Rg (ψ G₁) * (algebraMap Γ(F, ⊤) Rg u) ^ 2 := by
      rw [map_mul, map_pow]
    rw [e12, e1]
    exact (congrArg (algebraMap Γ(F, ⊤) Rg) hψ12).trans h2
  obtain ⟨e1⟩ := nonempty_inverseImage_kummerSheaf_iso_cokernel (ℓ := ℓ) (G₁ * G₂) hk φ₁₂
  obtain ⟨e3⟩ := nonempty_inverseImage_kummerSheaf_iso_cokernel (ℓ := ℓ) G₁ hk φ₁
  let E := e1 ≪≫ (Kummer.cokernelUnitCoverSqIso ℓ (G := φ₁ (algebraMap _ _ G₁)) u'
    hh (Kummer.constSheaf ℓ (Spec (.of Rg)))).symm ≪≫ e3.symm
  let M : (etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj
      ((etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm (G₁ * G₂))).obj
        (Kummer.kummerSheaf k ℓ (G₁ * G₂) hk)) ≅
      (etaleModuleInverseImage.{u, 0} (ZMod ℓ) f).obj
      ((etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm G₁)).obj
        (Kummer.kummerSheaf k ℓ G₁ hk)) :=
    ((etaleModuleInverseImageExtensionByZeroIso (ZMod ℓ) sqF₁₂).app _).symm ≪≫
      (etaleModuleExtensionByZero (ZMod ℓ) _).mapIso E ≪≫
      ((etaleModuleInverseImageExtensionByZeroIso (ZMod ℓ) sqF₁).app _)
  refine ⟨?_⟩
  unfold Kummer.extByZeroKummer
  exact ((Functor.mapDerivedCategorySingleFunctor
      (smallEtalePullbackAb f) 0).app _) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      (((etaleModuleForgetPullbackAbIso (ZMod ℓ) f).app _) ≪≫
        (etaleModuleForgetAb (ZMod ℓ) _).mapIso M ≪≫
        ((etaleModuleForgetPullbackAbIso (ZMod ℓ) f).app _).symm) ≪≫
    ((Functor.mapDerivedCategorySingleFunctor
      (smallEtalePullbackAb f) 0).app _).symm

/-- A ring isomorphism reflects and preserves units. -/
theorem isUnit_hom_iff {R S : CommRingCat.{u}} (e : R ≅ S) (r : R) :
    IsUnit (e.hom r) ↔ IsUnit r :=
  isUnit_map_iff (e.commRingCatIsoToRingEquiv) r

/-- A section of `Spec K` whose basic open is `⊤` is a unit. -/
theorem isUnit_of_basicOpen_eq_top_spec {K : Type u} [Field K]
    (r : Γ(Spec (CommRingCat.of K), ⊤)) (htop : (Spec (CommRingCat.of K)).basicOpen r = ⊤) :
    IsUnit r := by
  rw [basicOpen_eq_of_affine'] at htop
  refine (isUnit_hom_iff (Scheme.ΓSpecIso (CommRingCat.of K)) r).mp ?_
  rw [isUnit_iff_ne_zero]
  have hmem : (⟨(⊥ : Ideal K), inferInstance⟩ : PrimeSpectrum K) ∈
      PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso (CommRingCat.of K)).hom r) := by
    rw [htop]; trivial
  rw [PrimeSpectrum.mem_basicOpen] at hmem
  exact fun h0 => hmem (by simpa using h0)

/-- In a strictly henselian local ring in which `2` is a unit, every unit is a square. -/
theorem exists_unit_sq_of_strictlyHenselian {R : Type*} [CommRing R] [StrictlyHenselianLocalRing R]
    (h2 : IsUnit (2 : R)) {a : R} (ha : IsUnit a) : ∃ u : Rˣ, a = (u : R) ^ 2 := by
  classical
  have h2' : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    have h := h2.map (IsLocalRing.residue R)
    rw [map_ofNat] at h
    exact h.ne_zero
  have hres : IsLocalRing.residue R a ≠ 0 :=
    (ha.map (IsLocalRing.residue R)).ne_zero
  have hsep : (Polynomial.X ^ 2 - Polynomial.C (IsLocalRing.residue R a) :
      Polynomial (IsLocalRing.ResidueField R)).Separable := by
    have : (2 : IsLocalRing.ResidueField R) ≠ 0 := h2'
    exact Polynomial.separable_X_pow_sub_C _ (by simpa using this) hres
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root
    (Polynomial.X ^ 2 - Polynomial.C (IsLocalRing.residue R a) :
      Polynomial (IsLocalRing.ResidueField R)) (by
        have : (Polynomial.X ^ 2 - Polynomial.C (IsLocalRing.residue R a) :
          Polynomial (IsLocalRing.ResidueField R)).degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num
        exact this) hsep
  obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective r
  have hroot : IsLocalRing.residue R (a₀ ^ 2 - a) = 0 := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hr
  have hmem : a₀ ^ 2 - a ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.residue_eq_zero_iff _).mp hroot
  have ha₀ : IsUnit a₀ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    apply hres
    have : IsLocalRing.residue R (a₀ ^ 2) = IsLocalRing.residue R a := by
      have := hroot; rw [map_sub, sub_eq_zero] at this; exact this
    rw [← this, map_pow, h0]; simp
  obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian
    (Polynomial.X ^ 2 - Polynomial.C a : Polynomial R)
    (Polynomial.monic_X_pow_sub_C _ (by norm_num)) a₀
    (by simpa using hmem)
    (by simpa [one_add_one_eq_two] using h2.mul ha₀)
  have hbu : IsUnit b := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have : IsLocalRing.residue R b = IsLocalRing.residue R a₀ := by
      have := (IsLocalRing.residue_eq_zero_iff _).mpr hb'
      rw [map_sub, sub_eq_zero] at this; exact this
    rw [this]; exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ha₀
  refine ⟨hbu.unit, ?_⟩
  simp [Polynomial.IsRoot, sub_eq_zero] at hb
  simpa using hb.symm

/-- If `G₂(x) ≠ 0` then `G₂` pulls back to a square of a unit on the Milnor fibre: it is a unit in
the strictly henselian local ring `𝒪^sh_{X,x}` (its value at the closed point is nonzero), hence a
square by Hensel's lemma (`char k ≠ 2`, residue field separably closed). -/
theorem exists_unit_sq_pullbackFunction_milnorFibre (hk : ringChar k ≠ 2) {n : ℕ}
    (G₂ : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k} (hG₂ : eval x G₂ ≠ 0)
    (m : Kummer.MilnorChoice n x) :
    ∃ u : Γ(m.fibre, ⊤)ˣ, pullbackFunction
      (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t) G₂ =
        (u : Γ(m.fibre, ⊤)) ^ 2 := by
  classical
  set h : Γ(Kummer.affSpace n k, ⊤) :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) k))).inv G₂ with hh
  have hfib : vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t =
      vanishingCyclesFibreToStrictHenselization m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t
        ≫ strictHenselizationToBase m.B (Kummer.affSpace n k) m.hX m.z := rfl
  -- the pullback of `G₂` to the geometric point is a unit
  have hunit0 : IsUnit (m.z.hom.appTop h) := by
    have htop : (Spec (CommRingCat.of m.z.residueField)).basicOpen (m.z.hom.appTop h) = ⊤ := by
      rw [← Scheme.preimage_basicOpen_top, eq_top_iff]
      intro p _
      have hp : m.z.hom p ∈ Set.range m.z.hom := ⟨p, rfl⟩
      rw [m.hz] at hp
      show m.z.hom p ∈ (Kummer.affSpace n k).basicOpen h
      rw [hh, basicOpen_eq_of_affine, Set.mem_singleton_iff.mp hp]
      show G₂ ∉ RingHom.ker (MvPolynomial.eval x)
      simpa [RingHom.mem_ker] using hG₂
    exact isUnit_of_basicOpen_eq_top_spec _ htop
  haveI : StrictlyHenselianLocalRing ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z) :=
    etaleLocalRing_strictHenselian _ _ _ _
  set β := strictHenselizationToBase m.B (Kummer.affSpace n k) m.hX m.z with hβ
  set g : Γ(strictHenselization m.B (Kummer.affSpace n k) m.hX m.z, ⊤) := β.appTop h with hg
  set ε := structureSheafStalkToGeometricField m.B (Kummer.affSpace n k) m.hX m.z with hε
  haveI := structureSheafStalkToGeometricField_isLocalHom m.B (Kummer.affSpace n k) m.hX m.z
  have hcomp := geometricPointToStrictHenselization_comp m.B (Kummer.affSpace n k) m.hX m.z
  have h1 : m.z.hom.appTop h =
      (geometricPointToStrictHenselization m.B (Kummer.affSpace n k) m.hX m.z).appTop g := by
    rw [← hcomp]; rfl
  have h2 : ε ((Scheme.ΓSpecIso (CommRingCat.of
        ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z))).hom g) =
      (Scheme.ΓSpecIso (CommRingCat.of m.z.residueField)).hom
        ((geometricPointToStrictHenselization m.B (Kummer.affSpace n k) m.hX m.z).appTop g) := by
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom ε)) g).symm
  have ha : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of
        ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z))).hom g) := by
    refine (isUnit_map_iff ε _).mp ?_
    rw [h2, ← h1]
    exact (isUnit_hom_iff _ _).mpr hunit0
  have h2u : IsUnit (2 : ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z)) := by
    let ψ : k →+* ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z) :=
      (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin (n + 1)) k) ≫
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin (n + 1)) k))).inv ≫ β.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of
          ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z))).hom).hom
    have := (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hk)).map ψ
    rwa [map_ofNat] at this
  obtain ⟨u, hu⟩ := exists_unit_sq_of_strictlyHenselian h2u ha
  set T := vanishingCyclesFibreToStrictHenselization m.B m.hX m.hS (Kummer.pencilMap n k)
    m.z m.t with hT
  let Γi := Scheme.ΓSpecIso (CommRingCat.of
        ↥(etaleLocalRing m.B (Kummer.affSpace n k) m.hX m.z))
  have hgu : g = (Γi.inv (u : _)) ^ 2 := by
    have : g = Γi.inv (Γi.hom g) := (Iso.hom_inv_id_apply Γi g).symm
    rw [this, hu, map_pow]
  refine ⟨Units.map T.appTop.hom.toMonoidHom (Units.map Γi.inv.hom.toMonoidHom u), ?_⟩
  show T.appTop g = _
  rw [hgu, map_pow]
  rfl

/-- Pulled back to the Milnor fibre (for a fixed choice `m`), `j_! L_{G₁G₂} ≅ j_! L_{G₁}` when
`G₂(x) ≠ 0`: near `x` we have `U_{G₁G₂} = U_{G₁}` and `L_{G₁G₂} = L_{G₁} ⊗ L_{G₂}` with
`L_{G₂}` lisse of rank one, hence constant on the strict henselization at `x`. -/
theorem pullback_extByZeroKummer_mul [IsAlgClosed k] (hk : ringChar k ≠ 2) {n : ℕ}
    (G₁ G₂ : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k} (hG₂ : eval x G₂ ≠ 0)
    (m : Kummer.MilnorChoice n x) :
    Nonempty ((smallEtaleDerivedPullbackAb
      (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t)).obj
        (Kummer.extByZeroKummer ℓ hk (G₁ * G₂)) ≅
      (smallEtaleDerivedPullbackAb
      (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z m.t)).obj
        (Kummer.extByZeroKummer ℓ hk G₁)) := by
  obtain ⟨u, hu⟩ := exists_unit_sq_pullbackFunction_milnorFibre hk G₂ hG₂ m
  exact nonempty_pullback_extByZeroKummer_mul_of_sq (ℓ := ℓ) hk G₁ G₂ _ u hu

/-- **Lisse rank-one factors do not change the Milnor fibre cohomology**: if `G₂(x) ≠ 0` then
near `x` we have `U_{G₁G₂} = U_{G₁}` and `L_{G₁G₂} = L_{G₁} ⊗ L_{G₂}` with `L_{G₂}` lisse
of rank one, which is constant on the strict henselization at `x`. -/
theorem hmil_mul_of_eval_ne_zero [IsAlgClosed k] [NeZero (ℓ : k)] (hk : ringChar k ≠ 2) {n : ℕ}
    (G₁ G₂ : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k} (hG₂ : eval x G₂ ≠ 0)
    (m m' : Kummer.MilnorChoice n x) (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk (G₁ * G₂) m i ≃ₗ[ZMod ℓ] Kummer.Hmil ℓ hk G₁ m' i) := by
  obtain ⟨e⟩ := pullback_extByZeroKummer_mul (ℓ := ℓ) hk G₁ G₂ hG₂ m
  obtain ⟨e'⟩ := hmil_choice_indep (ℓ := ℓ) hk G₁ m m' i
  let e1 : Kummer.Hmil ℓ hk (G₁ * G₂) m i ≃+ Kummer.Hmil ℓ hk G₁ m i :=
    (((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
      ((smallEtaleDerivedGlobalSections m.fibre).mapIso e)).addCommGroupIsoToAddEquiv)
  exact ⟨({ e1 with map_smul' := ZMod.map_smul e1.toAddMonoidHom } : _ ≃ₗ[ZMod ℓ] _).trans e'⟩

/-- Translation of the linear form `linForm t α` shifts it by a constant. -/
theorem translate_linForm {t : ℕ} (v : Fin t → k) (α : k) :
    translate v (linForm t α) = linForm t α + C (∑ j : Fin t, v j * α ^ (j : ℕ)) := by
  simp only [translate, linForm, map_add, map_sum, map_mul, aeval_X, aeval_C, Fin.snoc_castSucc,
    Fin.snoc_last, algebraMap_eq, add_mul, Finset.sum_add_distrib, map_pow, map_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  simp only [mul_comm (C (v _))]
  ring

/-- `translate v` commutes with products over a multiset. -/
theorem translate_multiset_prod {n : ℕ} (v : Fin n → k) (s : Multiset (MvPolynomial (Fin (n + 1)) k)) :
    translate v s.prod = (s.map (translate v)).prod := by
  unfold translate
  exact map_multiset_prod _ _

/-- Factorisation of the pencil norm into the translated model norm and a factor that is a unit at
the bad point. -/
theorem pencilNorm_eq (αs : Multiset k) (f : Polynomial k) {t : ℕ} (h₀ : Fin t → k) :
    ∃ R : MvPolynomial (Fin (t + 1)) k, eval (badPoint h₀) R ≠ 0 ∧
      pencilNorm αs f t = translate (-h₀) (rootsNorm (badRoots αs f h₀) t) * R := by
  classical
  refine ⟨((αs.filter fun α => ¬ (f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0)).map
    fun α => C (f.eval α) + linForm t α).prod, ?_, ?_⟩
  · rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨α, hα, he⟩ := Multiset.mem_map.1 h0
    rw [Multiset.mem_filter] at hα
    apply hα.2
    simpa [linForm, badPoint, Function.comp, Fin.snoc, mul_comm] using he
  · set p : k → Prop := fun α => f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0 with hp
    have h1 : pencilNorm αs f t =
        ((αs.filter p).map fun α => C (f.eval α) + linForm t α).prod *
        ((αs.filter fun α => ¬ p α).map fun α => C (f.eval α) + linForm t α).prod := by
      unfold pencilNorm
      conv_lhs => rw [← Multiset.filter_add_not p αs]
      rw [Multiset.map_add, Multiset.prod_add]
    rw [h1, badRoots, rootsNorm]
    rw [translate_multiset_prod, Multiset.map_map]
    congr 1
    congr 1
    refine Multiset.map_congr rfl fun α hα => ?_
    rw [Multiset.mem_filter] at hα
    simp only [Function.comp, translate_linForm]
    have this : f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0 := hα.2
    have h2 : f.eval α = ∑ j : Fin t, (-h₀) j * α ^ (j : ℕ) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linear_combination this
    rw [h2]
    exact add_comm _ _

end LocalModel
end ChowlaDraft
