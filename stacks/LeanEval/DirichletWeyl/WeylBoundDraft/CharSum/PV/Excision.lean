module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicExcisionWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveLinearCoinvariants
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.CoinvariantsVanish

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Rational excision sequence for `H^i_c(X_k̄, F ⊗ ℚ_ℓ)`

For an open immersion `jU : U ⟶ X` with complementary closed immersion `iZ : Z ⟶ X`, and an ℓ-adic
sheaf `F` on `X` whose open-part levels have finite `H^i_c`, the sequence
`H^i_c(U_k̄, F|_U ⊗ ℚ_ℓ) → H^i_c(X_k̄, F ⊗ ℚ_ℓ) → H^i_c(Z_k̄, F|_Z ⊗ ℚ_ℓ)`
is exact (levelwise `exact_compactSupportSheafCohomology_openClosed`, then `rationalLim`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

theorem function_exact_conj {R : Type*} [Ring R] {M₁ M₂ N₁ N₂ P₁ P₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup P₁]
    [AddCommGroup P₂] [Module R M₁] [Module R M₂] [Module R N₁] [Module R N₂] [Module R P₁]
    [Module R P₂] {α : M₂ →ₗ[R] N₂} {β : N₂ →ₗ[R] P₂} (h : Function.Exact α β)
    (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : N₁ ≃ₗ[R] N₂) (e₃ : P₁ ≃ₗ[R] P₂) :
    Function.Exact (e₂.symm.toLinearMap ∘ₗ α ∘ₗ e₁.toLinearMap)
      (e₃.symm.toLinearMap ∘ₗ β ∘ₗ e₂.toLinearMap) := by
  intro y
  change e₃.symm (β (e₂ y)) = 0 ↔ y ∈ Set.range (fun x => e₂.symm (α (e₁ x)))
  rw [LinearEquiv.map_eq_zero_iff, h (e₂ y)]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e₁.symm x, by simp [hx]⟩
  · rintro ⟨x, hx⟩
    exact ⟨e₁ x, by simp [← hx]⟩

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {X : B.Scheme} [IsNoetherian X.1]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]

/-- **Rational excision sequence** for `H^i_c(X_k̄, F ⊗ ℚ_ℓ)`: there are `ℚ_ℓ`-linear maps
`H^i_c(U_k̄, F|_U) → H^i_c(X_k̄, F) → H^i_c(Z_k̄, F|_Z)` that are exact in the middle, provided the
`H^i_c(X_k̄, j_{U!}(F|_U)_n)` are finite. -/
theorem LAdicSheaf.exists_exact_rationalGeometricCompactlySupportedCohomology_openClosed
    (F : LAdicSheaf.{u, u + 1} B X ℓ) (i : ℤ) {U Z : B.Scheme} [IsNoetherian U.1]
    [IsNoetherian Z.1] (jU : U ⟶ X) (iZ : Z ⟶ X) [IsOpenImmersion (B.inclusion.map jU)]
    [IsClosedImmersion (B.inclusion.map iZ)] [QuasiCompact (B.inclusion.map jU ≫ f)]
    (hij : Set.range (B.inclusion.map jU).base = (Set.range (B.inclusion.map iZ).base)ᶜ)
    (hfin : ∀ n, Finite ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      ((etaleModuleOpenPart ℤ_[ℓ] (B.inclusion.map jU)).obj
        ((LAdicSheaf.padicTower B X ℓ F).obj n)))) :
    ∃ (α : (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ
        (B.inclusion.map jU ≫ f) (j.restrictOpen (B.inclusion.map jU)) kbar
        (LAdicSheaf.inverseImage jU F) i) ⟶
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)
      (β : (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) ⟶
        LAdicSheaf.rationalGeometricCompactlySupportedCohomology B Z ℓ (B.inclusion.map iZ ≫ f)
          (j.restrictClosed (B.inclusion.map iZ)) kbar (LAdicSheaf.inverseImage iZ F) i),
      Function.Exact α.hom β.hom := by
  set jU' := B.inclusion.map jU
  set iZ' := B.inclusion.map iZ
  set T := LAdicSheaf.padicTower B X ℓ F
  let eU : T ⋙ etaleModuleRestriction.{u, 0} ℤ_[ℓ] jU' ≅
      LAdicSheaf.padicTower B U ℓ (LAdicSheaf.inverseImage jU F) :=
    Functor.isoWhiskerLeft T (etaleModuleInverseImageRestrictionIso.{u, 0} ℤ_[ℓ] jU').symm ≪≫
      LAdicSheaf.padicTowerInverseImageIso B ℓ jU F
  let eZ : T ⋙ etaleModuleInverseImage.{u, 0} ℤ_[ℓ] iZ' ≅
      LAdicSheaf.padicTower B Z ℓ (LAdicSheaf.inverseImage iZ F) :=
    LAdicSheaf.padicTowerInverseImageIso B ℓ iZ F
  let EU := towerOpenPartCohomologyIso f j kbar jU' T i ≪≫ Functor.isoWhiskerRight eU
    (compactSupportSheafCohomology ℤ_[ℓ] (jU' ≫ f) (j.restrictOpen jU') kbar i)
  let EZ := towerClosedPartCohomologyIso f j kbar iZ' T i ≪≫ Functor.isoWhiskerRight eZ
    (compactSupportSheafCohomology ℤ_[ℓ] (iZ' ≫ f) (j.restrictClosed iZ') kbar i)
  let a : (T ⋙ etaleModuleOpenPart ℤ_[ℓ] jU') ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j kbar i ⟶
      T ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j kbar i :=
    Functor.whiskerLeft T
      (Functor.whiskerRight (etaleModuleExtensionByZeroAdj.{u, 0} ℤ_[ℓ] jU').counit
        (compactSupportSheafCohomology ℤ_[ℓ] f j kbar i))
  let b : T ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j kbar i ⟶
      (T ⋙ etaleModuleClosedPart ℤ_[ℓ] iZ') ⋙ compactSupportSheafCohomology ℤ_[ℓ] f j kbar i :=
    Functor.whiskerLeft T (Functor.whiskerRight (etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] iZ').unit
      (compactSupportSheafCohomology ℤ_[ℓ] f j kbar i))
  let α' := (rationalLim.{u + 1} (ℓ := ℓ)).map a
  let β' := (rationalLim.{u + 1} (ℓ := ℓ)).map b
  have hex : Function.Exact α'.hom β'.hom := by
    refine exact_rationalLimMap_of_finite (ℓ := ℓ) a b (fun n => ?_) (fun n => ?_)
    · exact exact_compactSupportSheafCohomology_openClosed ℤ_[ℓ] f j kbar iZ' jU' hij (T.obj n) i
    · exact hfin n
  let eUr := (rationalLim.{u + 1} (ℓ := ℓ)).mapIso (EU ≪≫
    LAdicSheaf.padicTowerCohomologyIso B U ℓ (jU' ≫ f) (j.restrictOpen jU') kbar
      (LAdicSheaf.inverseImage jU F) i)
  let eXr := (rationalLim.{u + 1} (ℓ := ℓ)).mapIso
    (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j kbar F i)
  let eZr := (rationalLim.{u + 1} (ℓ := ℓ)).mapIso (EZ ≪≫
    LAdicSheaf.padicTowerCohomologyIso B Z ℓ (iZ' ≫ f) (j.restrictClosed iZ') kbar
      (LAdicSheaf.inverseImage iZ F) i)
  refine ⟨eUr.inv ≫ α' ≫ eXr.hom, eXr.inv ≫ β' ≫ eZr.hom, ?_⟩
  exact function_exact_conj hex eUr.symm.toLinearEquiv eXr.symm.toLinearEquiv
    eZr.symm.toLinearEquiv

/-- A representation with no stable line (for a rank-two space) has vanishing coinvariants. -/
theorem subsingleton_coinvariants_of_no_stable_line {K V H : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Group H] [FiniteDimensional K V] (hV : Module.finrank K V = 2)
    (ρ : Representation K H V)
    (hρ : ∀ L : Submodule K V, Module.finrank K L = 1 → ∃ h : H, ∃ w ∈ L, ρ h w ∉ L) :
    Subsingleton (Representation.Coinvariants ρ) := by
  have h := DirichletWeylBound.CharSum.PV.subsingleton_coinvariants_twist hV ρ 1 hρ
  have e : DirichletWeylBound.CharSum.PV.twistRep ρ 1 = ρ := by
    ext h v; simp
  rwa [e] at h

section Bridge

/-- **`H²_c` of a rank-two lisse sheaf with no geometric stable line vanishes**: on a smooth
geometrically connected curve `U` over a finite field, for `σ : π₁(U, x) → GL₂(E)`
(`E` finite over `ℚ_ℓ`, `ℓ ≠ p`), if no line of `E²` is stable under the geometric fundamental group
`ker (π₁(U) → Gal(k̄/k))`, then `H²_c(U_k̄, ℱ_{Res_b σ} ⊗ ℚ_ℓ) = 0`.  Combines
`curveLinearCoinvariantsInput` (`H²_c ≃ₗ[E]` geometric coinvariants) with
`subsingleton_coinvariants_of_no_stable_line`. -/
theorem LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_two_of_no_stable_line
    (B : BigEtaleSite.{u}) (U : B.Scheme) (ℓ : ℕ)
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.1 U.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [IsNoetherian U.1] [Fact ℓ.Prime] [ConnectedSpace U.1]
    (k : Type u) [Field k] [Fintype k] (f : U.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (p n : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ n) (hℓ : ℓ ≠ p)
    (x : GeometricPoint U.1)
    (E : Type) [Field E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] {d : ℕ}
    (b : Module.Basis (Fin d) ℚ_[ℓ] E) (σ : EtaleFundamentalGroup U.1 x →* GL (Fin 2) E)
    (hσ : Continuous (restrictScalarsRep b σ))
    (hirr : ∀ L : Submodule E (Fin 2 → E), Module.finrank E L = 1 →
      ∃ h ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, ∃ w ∈ L,
        matrixRepresentation σ h w ∉ L) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      (restrictScalarsRepCoefficientSheaf B U x b σ hσ).toLAdicSheaf 2) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  obtain ⟨φ, hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x kbar
  letI := (restrictScalarsRepCoefficientSheaf B U x b σ hσ).rationalCohomologyModule f j kbar 2 E
  obtain ⟨e, -⟩ := curveLinearCoinvariantsInput B U ℓ k f j kbar p n hcard hℓ x E b σ hσ φ hφ
  have := subsingleton_coinvariants_of_no_stable_line (K := E) (V := Fin 2 → E)
    (by simp) ((matrixRepresentation σ).comp
      (etaleFundamentalGroupMap f x).toMonoidHom.ker.subtype)
    (fun L hL => by
      obtain ⟨h, hh, w, hw, hn⟩ := hirr L hL
      exact ⟨⟨h, hh⟩, w, hw, hn⟩)
  exact e.toEquiv.subsingleton

end Bridge

end Stacks.EtaleCohomology
