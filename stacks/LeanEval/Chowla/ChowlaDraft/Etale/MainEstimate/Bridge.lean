module

public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import LeanEval.Chowla.ChowlaDraft.Etale.ModEllTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationDualCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportComparison

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bridge: `ℓ`-adic `H_c` over `F` versus mod-`ℓ` Kummer `H_c` over `k̄` (node N1-BR)

Sub-lemmas of `ChowlaAndTwinPrimeOverFqT.finrank_intervalCohomology_le_Hc`.

* `kummerSheafN`, `HcN`: the Kummer sheaf and its `H_c` with `ZMod N`-coefficients for an arbitrary
  `N` (for `N = ℓ` these are `Kummer.kummerSheaf`, `Kummer.Hc`; the bridge produces `N = ℓ^(0+1)`).
* `nonempty_inverseImage_kummerSheafN_iso`: the Kummer sheaf is compatible with ring maps.
* `finrank_HcN_eq`: `ZMod (ℓ^(0+1))` versus `ZMod ℓ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard


section HcN

variable (N : ℕ) {k : Type u} [Field k] {n : ℕ} (G : MvPolynomial (Fin n) k)

/-- `H^i_c(U_G, L_G)` with `ZMod N` coefficients, through the Nagata compactification. -/
def HcN (i : ℤ) : ModuleCat.{u + 1} (ZMod N) :=
  (compactlySupportedCohomologyGroup k (ChowlaDraft.Kummer.toSpec G)
    (ChowlaDraft.Kummer.compactification k G) (ZMod N) i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj
      (kummerSheafN N (algebraMap (MvPolynomial (Fin n) k)
        (ChowlaDraft.PrincipalOpenRing k n G) G)))

/-- The two formulations `Kummer.Hc` and `HcN` of compactly supported cohomology of the Kummer sheaf agree (by definition). -/
theorem Hc_eq_HcN (ℓ : ℕ) [Fact ℓ.Prime] (hk : ringChar k ≠ 2) (i : ℤ) :
    ChowlaDraft.Kummer.Hc k ℓ G hk i = HcN ℓ G i := rfl

/-- `ZMod (ℓ^(0+1))` versus `ZMod ℓ`. -/
theorem finrank_HcN_eq (ℓ : ℕ) [Fact ℓ.Prime] (hk : ringChar k ≠ 2) (i : ℤ)
    (M : ℕ) (hM : M = ℓ) :
    Module.finrank (ZMod M) (HcN M G i) =
      Module.finrank (ZMod ℓ) (ChowlaDraft.Kummer.Hc k ℓ G hk i) := by
  subst hM
  rfl

end HcN

/-! ### Compatibility of the Kummer sheaf with ring maps -/

section InverseImage

open ChowlaDraft.KummerBridge

variable (N : ℕ) {A A' : Type u} [CommRing A] [CommRing A']

/-- **The Kummer sheaf is compatible with ring maps**: the inverse image of `L_G` along
`Spec A' ⟶ Spec A` is `L_{φ G}` (unit cokernels commute with finite base change). -/
theorem nonempty_inverseImage_kummerSheafN_iso (φ : A →+* A') (G : A) (G' : A')
    (hG : φ G = G') :
    Nonempty ((etaleModuleInverseImage.{u, 0} (ZMod N)
      (Spec.map (CommRingCat.ofHom φ))).obj (kummerSheafN N G) ≅ kummerSheafN N G') := by
  subst hG
  obtain ⟨g', hg'⟩ := exists_isPullback_coverHom (G := G) φ
  obtain ⟨e₁⟩ := nonempty_inverseImage_cokernel_unit_iso (ZMod N) (ChowlaDraft.QuadraticCover.coverHom G)
    (Spec.map (CommRingCat.ofHom φ)) g' (ChowlaDraft.QuadraticCover.coverHom (φ G)) hg'
    (constSheafN N (Spec (.of A)))
  let e₂ : (etaleModuleInverseImage.{u, 0} (ZMod N) (Spec.map (CommRingCat.ofHom φ))).obj
      (constSheafN N (Spec (.of A))) ≅ constSheafN N (Spec (.of A')) :=
    (etaleModuleInverseImageConstantIso.{u, 0} (ZMod N) (Spec.map (CommRingCat.ofHom φ))).app _
  exact ⟨e₁ ≪≫ Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod N) (ChowlaDraft.QuadraticCover.coverHom (φ G)) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod N) (ChowlaDraft.QuadraticCover.coverHom (φ G))).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod N)
      (ChowlaDraft.QuadraticCover.coverHom (φ G))).unit.naturality e₂.hom).symm⟩

end InverseImage

/-! ### The level-zero sheaf is the Kummer sheaf -/

section LevelZero

open ChowlaDraft.KummerBridge ChowlaDraft.QuadraticCover

variable (B : BigEtaleSite.{u}) {A : Type u} [CommRing A] [ConnectedSpace (Spec (.of A))]
  (hX : schemeSizeBelow B.cutoff (Spec (.of A)))
  (x : GeometricPoint (Spec (.of A))) (ℓ : ℕ) [Fact ℓ.Prime] (G : A)

/-- The sheaf `L_G` of `KummerSheafBridge` (built from the lisse trivial sheaf) is `kummerSheafN`. -/
theorem nonempty_kummerSheaf_iso_kummerSheafN :
    Nonempty (ChowlaDraft.KummerBridge.kummerSheaf B hX x ℓ G ≅ kummerSheafN (ℓ ^ (0 + 1)) G) := by
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨e₂⟩ := nonempty_lisseEtaleSheaf_trivialContinuousModule_iso B ⟨Spec (.of A), hX⟩ x
    (ℓ ^ (0 + 1))
  exact ⟨Limits.cokernel.mapIso _ _ e₂
    ((etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom G) ⋙
      etaleModuleDirectImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom G)).mapIso e₂)
    ((etaleModuleInverseImageAdj.{u, 0} (ZMod (ℓ ^ (0 + 1))) (coverHom G)).unit.naturality
      e₂.hom).symm⟩

end LevelZero

/-! ### Plumbing: the two presentations of `H_c(X_k̄, -)` -/

section Plumbing

variable {Λ : Type} [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- `H^i_c(X_k̄, M)` of a sheaf `M` in degree `0` as computed by `compactSupportFrobeniusCohomology`
(the form used in the `ℓ`-adic library) is `H^i_c` of the inverse image of `M` to `X_k̄`
(Stacks 0GJZ with the base-changed compactification). -/
theorem nonempty_homology_compactSupportFrobeniusCohomology_single_iso
    (M : EtaleModules.{u, 0} Λ X) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) i).obj
      (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{u, 0} Λ f j kbar
        ⟨(CochainComplex.singleFunctor _ 0).obj M, CochainComplex.plus_singleFunctor_obj M⟩)) ≅
      (compactlySupportedCohomologyGroup kbar (pullback.snd f (Stacks.Frobenius.specAlgebraMap k kbar))
        (compactificationFieldBaseChange f j kbar) Λ i).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleInverseImage.{u, 0} Λ (pullback.fst f (Stacks.Frobenius.specAlgebraMap k kbar))).obj M))) := by
  refine ⟨(DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso ?_⟩
  exact (compactSupportFrobeniusCohomologyIso.{u, 0} Λ f j kbar _).symm ≪≫
    (geometricCompactSupportCohomology.{u, 0} f j kbar Λ).mapIso
      (fieldBaseChangeRestrictionSingleIso (Over.mk f) kbar M)

end Plumbing

/-! ### Base change of the principal open `Spec F[v][1/G]` to `k̄` -/

section BaseChangePrincipalOpen

open ChowlaDraft
open scoped TensorProduct

/-- **`X_{k̄} = U_{G_{k̄}}`.** For a field extension `k̄/F` and `G ∈ F[v₁,…,v_t]`, the base change
`Spec F[v][1/G] ×_F k̄` is `Spec k̄[v][1/G_{k̄}]`, via the ring map `φ : F[v][1/G] → k̄[v][1/G_{k̄}]`
carrying `G` to `G_{k̄}`.
Proof: `F[v][1/G] ⊗_F k̄ ≅ k̄[v][1/G_{k̄}]` (`MvPolynomial.algebraTensorAlgEquiv` and
`IsLocalization.tensorProduct`, Mathlib/RingTheory/Localization/BaseChange), then the pullback of
spectra of a pushout (`isPullback_SpecMap_of_isPushout`). -/
theorem exists_isIso_baseChange_principalOpen (F : Type u) [Field F] (kbar : Type u) [Field kbar]
    [Algebra F kbar] (t : ℕ) (G : MvPolynomial (Fin t) F) :
    ∃ (φ : PrincipalOpenRing F t G →+*
        PrincipalOpenRing kbar t (MvPolynomial.map (algebraMap F kbar) G))
      (σ : Spec (.of (PrincipalOpenRing kbar t (MvPolynomial.map (algebraMap F kbar) G))) ⟶
        pullback (specStructureMap F (PrincipalOpenRing F t G))
          (Stacks.Frobenius.specAlgebraMap F kbar)),
      φ (algebraMap _ _ G) = algebraMap _ _ (MvPolynomial.map (algebraMap F kbar) G) ∧
      IsIso σ ∧
      σ ≫ pullback.snd _ _ = specStructureMap kbar
        (PrincipalOpenRing kbar t (MvPolynomial.map (algebraMap F kbar) G)) ∧
      σ ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ) := by
  classical
  let G' := MvPolynomial.map (algebraMap F kbar) G
  let e2 := MvPolynomial.algebraTensorAlgEquiv F kbar (σ := Fin t)
  let e1 := IsLocalization.Away.tensorProductEquivTMulRight F kbar G (PrincipalOpenRing F t G)
  have he2 : e2 ((1 : kbar) ⊗ₜ[F] G) = G' := by simp [e2, G']
  let ε2 : Localization.Away ((1 : kbar) ⊗ₜ[F] G) ≃+* PrincipalOpenRing kbar t G' :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ((1 : kbar) ⊗ₜ[F] G))
      (T := Submonoid.powers G') (Localization.Away ((1 : kbar) ⊗ₜ[F] G))
      (PrincipalOpenRing kbar t G') e2.toRingEquiv (by
        rw [← he2]
        exact Submonoid.map_powers e2.toRingEquiv.toMonoidHom _)
  let eps : kbar ⊗[F] PrincipalOpenRing F t G ≃+* PrincipalOpenRing kbar t G' :=
    e1.toRingEquiv.trans ε2
  have hεa : ∀ a : MvPolynomial (Fin t) F,
      eps ((1 : kbar) ⊗ₜ[F] algebraMap _ (PrincipalOpenRing F t G) a) =
        algebraMap _ _ (MvPolynomial.map (algebraMap F kbar) a) := by
    intro a
    simp [eps, ε2, e1, e2]
  have hepsc : ∀ c : kbar, eps (c ⊗ₜ[F] 1) = algebraMap kbar (PrincipalOpenRing kbar t G') c := by
    intro c
    have h2 := IsLocalization.Away.tensorProductEquivTMulRight_tmul (R := F) (S := kbar) (g := G) (B := PrincipalOpenRing F t G) (x := c) (a := (1 : MvPolynomial (Fin t) F))
    rw [map_one] at h2
    show ε2 (e1 (c ⊗ₜ[F] 1)) = _
    rw [h2]
    refine (IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.Away ((1 : kbar) ⊗ₜ[F] G))
      (Q := PrincipalOpenRing kbar t G') (j := e2.toRingEquiv) _ _).trans ?_
    have h3 : e2 (c ⊗ₜ[F] (1 : MvPolynomial (Fin t) F)) =
        algebraMap kbar (MvPolynomial (Fin t) kbar) c := by
      simp [e2, MvPolynomial.smul_eq_C_mul]
    change algebraMap (MvPolynomial (Fin t) kbar) (PrincipalOpenRing kbar t G')
      (e2 (c ⊗ₜ[F] 1)) = _
    rw [h3, ← IsScalarTower.algebraMap_apply]
  let φ : PrincipalOpenRing F t G →+* PrincipalOpenRing kbar t G' :=
    eps.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hP : IsPushout (CommRingCat.ofHom (algebraMap F (PrincipalOpenRing F t G)))
      (CommRingCat.ofHom (algebraMap F kbar)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (algebraMap kbar (PrincipalOpenRing kbar t G'))) := by
    refine (CommRingCat.isPushout_tensorProduct F kbar (PrincipalOpenRing F t G)).flip.of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) eps.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      first | simpa using hepsc c | simp [φ]
    · refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      first | simpa using hepsc c | simp [φ]
  have hpb := isPullback_SpecMap_of_isPushout _ _ _ _ hP
  refine ⟨φ, hpb.isoPullback.hom, ?_, inferInstance, ?_, ?_⟩
  · have := hεa G
    simpa [φ] using this
  · exact hpb.isoPullback_hom_snd
  · exact hpb.isoPullback_hom_fst

end BaseChangePrincipalOpen

/-! ### Level zero of `H_c` is the Kummer `H_c` over `k̄` -/

section Assembly

open ChowlaDraft

variable {F : Type u} [Field F] [Fintype F] (ℓ : ℕ) [Fact ℓ.Prime]
  (t : ℕ) (G : MvPolynomial (Fin t) F)
  (kbar : Type u) [Field kbar] [Algebra F kbar]

/-- **Level zero of `H^i_c(X_{k̄}, F)` is `H^i_c(U_{G_{k̄}}, L)`** (with `ZMod (ℓ^(0+1))`
coefficients): if the level-zero sheaf of `L` on `X = Spec F[v][1/G]` is the Kummer sheaf of `G`,
its `H^i_c(X_{k̄}, -)` through any compactification `j` of `X` is `HcN` of `G_{k̄}`. -/
theorem nonempty_levelZero_iso_HcN
    (M : EtaleModules.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec (.of (PrincipalOpenRing F t G))))
    (hM : Nonempty (M ≅ kummerSheafN (ℓ ^ (0 + 1)) (algebraMap _ (PrincipalOpenRing F t G) G)))
    (j : CompactificationOf (Over.mk (specStructureMap F (PrincipalOpenRing F t G)))) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1)))) i).obj
      (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (0 + 1)))
        (specStructureMap F (PrincipalOpenRing F t G)) j kbar
        ⟨(CochainComplex.singleFunctor _ 0).obj M, CochainComplex.plus_singleFunctor_obj M⟩)) ≅
      HcN (ℓ ^ (0 + 1)) (MvPolynomial.map (algebraMap F kbar) G) i) := by
  obtain ⟨φ, σ, hφ, hσ, hσ₂, hσ₁⟩ := exists_isIso_baseChange_principalOpen F kbar t G
  obtain ⟨e₀⟩ := hM
  obtain ⟨e₁⟩ := nonempty_homology_compactSupportFrobeniusCohomology_single_iso
    (Λ := ZMod (ℓ ^ (0 + 1))) (specStructureMap F (PrincipalOpenRing F t G)) j kbar M i
  obtain ⟨e₂⟩ := nonempty_inverseImage_kummerSheafN_iso (ℓ ^ (0 + 1)) φ _ _ hφ
  have hN : 0 < ℓ ^ (0 + 1) := pow_pos (Fact.out : ℓ.Prime).pos _
  let eF : (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) σ).obj
      ((etaleModuleInverseImage.{u, 0} _ (pullback.fst _ (Stacks.Frobenius.specAlgebraMap F kbar))).obj M) ≅
      kummerSheafN (ℓ ^ (0 + 1)) (algebraMap _ _ (MvPolynomial.map (algebraMap F kbar) G)) :=
    ((etaleModuleInverseImageCompIso'.{u, 0} (ZMod (ℓ ^ (0 + 1))) σ (pullback.fst _ _)
      (Spec.map (CommRingCat.ofHom φ)) hσ₁.symm).app M).symm ≪≫
      (etaleModuleInverseImage.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec.map (CommRingCat.ofHom φ))).mapIso
        e₀ ≪≫ e₂
  obtain ⟨e₃⟩ := Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso (k := kbar)
    (ℓ ^ (0 + 1)) hN σ
    (pullback.snd _ (Stacks.Frobenius.specAlgebraMap F kbar))
    (specStructureMap kbar (PrincipalOpenRing kbar t (MvPolynomial.map (algebraMap F kbar) G))) hσ₂
    (compactificationFieldBaseChange (specStructureMap F (PrincipalOpenRing F t G)) j kbar)
    (Kummer.compactification kbar (MvPolynomial.map (algebraMap F kbar) G))
    ((etaleModuleInverseImage.{u, 0} _ (pullback.fst _ _)).obj M)
    (kummerSheafN (ℓ ^ (0 + 1)) (algebraMap _ _ (MvPolynomial.map (algebraMap F kbar) G))) eF i
  exact ⟨e₁ ≪≫ e₃⟩

end Assembly

end ChowlaAndTwinPrimeOverFqT
