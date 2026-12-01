module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.EbzPushforwardKummerCover

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-! # Part of the split of `ExtensionByZeroEqPushforward`: general-position arrangement basics -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) (ℓ : ℕ)
attribute [local instance] HasDerivedCategory.standard

/-- `L` viewed as a complex concentrated in degree `0`. -/
noncomputable abbrev sheafComplex (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) :
    DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) A.U) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj L

/-- `H^j(U, L)`. -/
noncomputable def cohomology (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) (j : ℤ) :
    ModuleCat.{u + 1} (ZMod ℓ) :=
  (DerivedCategory.Plus.homologyFunctor _ j).obj
    ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) A.U).obj (A.sheafComplex ℓ L))

/-- `H^j_c(U, L)`, computed through a compactification `jc` of `U ⟶ Spec K`. -/
noncomputable def compactCohomology (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (jc : CompactificationOf (Over.mk A.toSpec)) (j : ℤ) : ModuleCat.{u + 1} (ZMod ℓ) :=
  (compactlySupportedCohomologyGroup.{u, 0} K A.toSpec jc (ZMod ℓ) j).obj (A.sheafComplex ℓ L)

instance : QuasiCompact A.ι := by
  haveI : LocallyOfFiniteType (Arrangement.ProjSpace.toSpec K t) := by
    unfold Arrangement.ProjSpace.toSpec
    infer_instance
  haveI : IsLocallyNoetherian (Arrangement.ProjSpace K t) :=
    LocallyOfFiniteType.isLocallyNoetherian (Arrangement.ProjSpace.toSpec K t)
  infer_instance
instance : QuasiSeparated A.ι := inferInstance

variable {A ℓ}
variable [Fact ℓ.Prime] [IsAlgClosed K] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : K))
  {L : EtaleModules.{u, 0} (ZMod ℓ) A.U}
include hℓ2 hℓK

/-- The canonical Kummer unit `∏_{i ≠ i0} (ℓ_i/ℓ_{i0})^{e_i}` as a unit of `Γ(U, ⊤)`. -/
noncomputable def kummerUnitU (i0 : Fin (r + 1)) : Γ(A.U, ⊤)ˣ :=
  Units.map (A.U.presheaf.map (eqToHom (by simp)).op).hom.toMonoidHom
    (Units.map (A.ι.app A.opens).hom.toMonoidHom (A.kummerUnit i0))

/-- Stalk-wise form of `i^* Rj_* L = 0`: if for every geometric point `w`
of the compactification outside `U` all the stalks of the higher direct images `R^q j_* L`
(computed on abelian sheaves) vanish, then `i^* Rj_* L = 0` in `D⁺(Z)`.
Proof: `i^*` commutes with stalks (`(i^*M)_w = M_{i w}`), the cohomology sheaves of `Rj_* L` are
`R^q j_* L` (`etaleModuleCohomologyForgetIso`), and an object of `D⁺` with vanishing stalks of all
cohomology sheaves is zero (stalks over all geometric points detect zero sheaves). -/
theorem isZero_boundary_of_isZero_stalks
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U)
    (jc : CompactificationOf (Over.mk A.toSpec)) {Z : Scheme.{u}} (z : Z ⟶ jc.space)
    [IsClosedImmersion z] (hz : Set.range z.base = (Set.range jc.immersion.base)ᶜ)
    (h : ∀ (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ jc.space),
      Set.range w.base ⊆ (Set.range jc.immersion.base)ᶜ →
      IsZero ((smallEtaleStalkAb w).obj
        (((smallEtalePushforwardAb jc.immersion).rightDerived q).obj
          ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L)))) :
    IsZero ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.immersion).obj (A.sheafComplex ℓ L))) := by
  classical
  letI := etaleModules_enoughInjectives.{u, 0} (ZMod ℓ) A.U
  set E := (etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapDerivedCategoryPlus.obj
      ((etaleModuleDerivedDirectImage.{u, 0} (ZMod ℓ) jc.immersion).obj (A.sheafComplex ℓ L))
    with hE
  have key : ∀ n : ℤ, IsZero ((DerivedCategory.Plus.homologyFunctor _ n).obj E) := by
    intro n
    refine IsZero.of_iso ?_
      (((etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapDerivedCategoryPlusHomologyIso n).app _)
    by_cases hn : 0 ≤ n
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have h1 := Stacks.EtaleCohomology.Purity.isZero_etaleModuleInverseImage_rightDerived_of_ab
        (ZMod ℓ) jc.immersion z L m (by
          refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun s => ?_
          refine IsZero.of_iso (h m (s.hom ≫ z) ?_)
            ((smallEtalePullbackStalkAbIso z s.hom).app _)
          rw [← hz]
          rintro _ ⟨a, rfl⟩
          exact ⟨s.hom.base a, rfl⟩)
      exact h1.of_iso ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).mapIso
        (((Stacks.DerivedIndexing.rightDerivedIso
          (etaleModuleDirectImage.{u, 0} (ZMod ℓ) jc.immersion) m).app L).symm))
    · have hp : n < 0 := by omega
      refine (etaleModuleInverseImage.{u, 0} (ZMod ℓ) z).map_isZero ?_
      exact (((Functor.isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
        (etaleModuleDirectImage.{u, 0} (ZMod ℓ) jc.immersion)
        (etaleModuleDirectImage.{u, 0} (ZMod ℓ) jc.immersion).rightDerivedFunctorPlus
        (etaleModuleDirectImage.{u, 0} (ZMod ℓ) jc.immersion).rightDerivedFunctorPlusUnith).1
          n hp).obj L)
  have : E.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).mpr (fun i _ ↦ key i)
  have : E.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).mpr (fun i _ ↦ key i)
  rw [IsZero.iff_id_eq_zero]
  exact DerivedCategory.Plus.ι.map_injective
    ((DerivedCategory.TStructure.t.isZero E.obj 0 1).eq_of_src _ _)

omit hℓ2 hℓK in
/-- Torsion orders of the Kummer sheaf are invertible on `ℙ^t`:
`L` is `ℓ`-torsion and `ℓ` is a unit in `Γ(ℙ^t, ⊤) ⊇ K`. -/
theorem hasTorsionOrdersInvertibleOn_forget (hℓK : IsUnit (ℓ : K))
    (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) :
    Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn (Arrangement.ProjSpace K t)
      ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L) := by
  have hu : IsUnit (ℓ : Γ(Arrangement.ProjSpace K t, ⊤)) := by
    have := hℓK.map ((Arrangement.ProjSpace.toSpec K t).appTop.hom.comp
      (Scheme.ΓSpecIso (.of K)).inv.hom)
    simpa using this
  intro V x
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun W f _ =>
    ⟨ℓ, ⟨(Fact.out : ℓ.Prime).pos, hu⟩, ?_⟩⟩
  have h2 : ℓ • 𝟙 ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L) = 0 :=
    nsmul_id_forgetZMod_eq_zero ℓ A.U L
  have hx : ℓ • x = 0 := by
    have key : ∀ n : ℕ, ((n • 𝟙 ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) A.U).obj L) :
        _ ⟶ _).hom.app (Opposite.op V)) x = n • x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, Sheaf.Hom.add_app, succ_nsmul]
        simp [ih]
    have := congrArg (fun φ => φ.hom.app (Opposite.op V) x) h2
    simpa [key] using this
  rw [← map_nsmul, hx, map_zero]

omit hℓ2 hℓK in
/-- Stalks of `R^q j_* F` for an open immersion `j` can be
computed on an open `V ∋ w` of the target (smooth, indeed étale, base change along `V.ι`). -/
theorem isZero_stalk_rightDerived_of_restrict {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn X F)
    (V : X.Opens) (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ V.toScheme)
    (h : IsZero ((smallEtaleStalkAb z).obj
      (((smallEtalePushforwardAb (j ∣_ V)).rightDerived q).obj
        ((smallEtalePullbackAb (j ⁻¹ᵁ V).ι).obj F)))) :
    IsZero ((smallEtaleStalkAb (z ≫ V.ι)).obj
      (((smallEtalePushforwardAb j).rightDerived q).obj F)) := by
  have sq : IsPullback (j ∣_ V) (j ⁻¹ᵁ V).ι V.ι j :=
    (isPullback_morphismRestrict j V)
  haveI : IsIso ((higherBaseChangeMapAb V.ι j (j ∣_ V) (j ⁻¹ᵁ V).ι sq.w q).app F) :=
    isIso_higherBaseChangeMapAb_app_of_quasiCompact_of_smooth j V.ι
      (j ∣_ V) (j ⁻¹ᵁ V).ι sq F hF q
  have h1 : IsZero ((smallEtaleStalkAb z).obj
      ((smallEtalePullbackAb V.ι).obj
        (((smallEtalePushforwardAb j).rightDerived q).obj F)) ) :=
    h.of_iso ((smallEtaleStalkAb z).mapIso (asIso ((higherBaseChangeMapAb V.ι j (j ∣_ V)
      (j ⁻¹ᵁ V).ι sq.w q).app F)))
  exact h1.of_iso ((smallEtalePullbackStalkAbIso V.ι z).app _).symm

omit hℓ2 hℓK in
/-- Transport of the stalk vanishing along an isomorphism of the
target of the compactification: if `f ≫ e.hom = j` with `e` an isomorphism. -/
theorem isZero_stalk_rightDerived_of_comp_iso {U X Y : Scheme.{u}} (j : U ⟶ X) (f : U ⟶ Y)
    (e : Y ≅ X) (hf : f ≫ e.hom = j) (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ Y)
    (h : IsZero ((smallEtaleStalkAb (w ≫ e.hom)).obj
      (((smallEtalePushforwardAb j).rightDerived q).obj F))) :
    IsZero ((smallEtaleStalkAb w).obj
      (((smallEtalePushforwardAb f).rightDerived q).obj F)) := by
  have sq : IsPullback f (𝟙 U) e.hom j := by
    exact IsPullback.of_vert_isIso ⟨by simpa using hf⟩
  have hw : f ≫ e.hom = 𝟙 U ≫ j := by simpa using hf
  haveI := isIso_higherBaseChangeMapAb_app_of_isOpenImmersion sq q F
  have h1 : IsZero ((smallEtaleStalkAb w).obj
      ((smallEtalePullbackAb e.hom).obj (((smallEtalePushforwardAb j).rightDerived q).obj F))) :=
    IsZero.of_iso h (((smallEtalePullbackStalkAbIso e.hom w).app _))
  have h2 := h1.of_iso ((smallEtaleStalkAb w).mapIso (asIso
    ((higherBaseChangeMapAb e.hom j f (𝟙 U) hw q).app F))).symm
  exact h2.of_iso ((smallEtaleStalkAb w).mapIso
    (((smallEtalePushforwardAb f).rightDerived q).mapIso
      ((smallEtalePullbackAbIdOf (𝟙 U) rfl).app F)).symm)

omit hℓ2 hℓK in
/-- Sheaves annihilated by `ℓ` have torsion orders invertible on any `S` on which `ℓ` is a unit. -/
theorem hasTorsionOrdersInvertibleOn_of_nsmul_eq_zero {S Y : Scheme.{u}} (hℓ0 : 0 < ℓ)
    (hu : IsUnit (ℓ : Γ(S, ⊤))) (F : Sheaf Y.smallEtaleTopology Ab.{u + 1})
    (h2 : ∀ V (z : ToType (F.obj.obj V)), (ℓ : ℤ) • z = 0) :
    Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn S F := by
  intro V x
  refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun W f _ => ⟨ℓ, ⟨hℓ0, hu⟩, ?_⟩⟩
  have hx : ℓ • x = 0 := by simpa using h2 (Opposite.op V) x
  rw [← map_nsmul, hx, map_zero]

omit hℓ2 hℓK in
/-- If `2` is a unit on `U` then it is a unit on every open of `ℙ^t` (it is a unit of `K`, as
`U` is non-empty). -/
theorem isUnit_two_opens (h2 : IsUnit (2 : Γ(A.U, ⊤))) (V : (Arrangement.ProjSpace K t).Opens) :
    IsUnit (2 : Γ(V.toScheme, ⊤)) := by
  haveI : Nonempty A.U := (A.nonempty_opensOf Finset.univ).to_subtype
  haveI : Nontrivial Γ(A.U, ⊤) := by
    have : Nonempty (PrimeSpectrum Γ(A.U, ⊤)) :=
      Nonempty.map (Scheme.isoSpec A.U).hom.homeomorph.toFun inferInstance
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 this
  have hK : IsUnit (2 : K) := by
    by_contra hK
    have h0 : (2 : K) = 0 := by simpa [isUnit_iff_ne_zero] using hK
    let g : K →+* Γ(A.U, ⊤) :=
      (A.toSpec.appTop.hom).comp (Scheme.ΓSpecIso (.of K)).inv.hom
    have : (2 : Γ(A.U, ⊤)) = 0 := by
      rw [← map_ofNat g 2, h0, map_zero]
    rw [this] at h2
    exact not_isUnit_zero h2
  let g' : K →+* Γ(V.toScheme, ⊤) :=
    ((V.ι ≫ Arrangement.ProjSpace.toSpec K t).appTop.hom).comp (Scheme.ΓSpecIso (.of K)).inv.hom
  have := hK.map g'
  rwa [map_ofNat] at this

end GenPosArrangement

end ChowlaDraft
