module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Bridge
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafBridge
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFirstProjectionFibreCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportCurveFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZero
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `H^i_c(Spec k, L_1)` for `k` algebraically closed

For `k` algebraically closed of characteristic `≠ 2`, `U_1 = Spec k` and the Kummer sheaf `L_1`
is the constant sheaf of rank one (its lisse avatar has trivial `π₁`-action,
`KummerBridge.nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule`), so `H^i_c(U_1, L_1)` has
dimension `≤ 1` for `i = 0` and vanishes otherwise.

* `finrank_globalSections_kummerSheafN_one_le`: `Γ(Spec Ω, L_1)` has dimension `≤ 1`.
* `finrank_Hc_one_le`: the bound for `Kummer.Hc k ℓ 1`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

/-- **Global sections of the Kummer sheaf `L_1` over an algebraically closed field** have
dimension `≤ 1`: `L_1` is the lisse sheaf of the sign module, on which `π₁ = 1` acts trivially, so
it is the constant sheaf `Λ`. -/
theorem finrank_globalSections_kummerSheafN_one_le (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (hΩ : ringChar Ω ≠ 2) (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) (hN : ℓ ^ (0 + 1) = N) :
    Module.finrank (ZMod N) ((etaleModuleGlobalSections.{u, 0} (ZMod N) (Spec (.of Ω))).obj
      (kummerSheafN N (1 : Ω))) ≤ 1 := by
  subst hN
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small.{u} ({Spec (.of Ω)} : Set Scheme.{u})
  have hX : B.Contains (Spec (.of Ω)) := hB _ (by simp)
  let x : GeometricPoint (Spec (.of Ω)) := ⟨Ω, 𝟙 _⟩
  have h2 : IsUnit (2 : Ω) := (Ring.two_ne_zero hΩ).isUnit
  have hG : IsUnit (1 : Ω) := isUnit_one
  haveI : IsNoetherian (Spec (.of Ω)) := inferInstance
  obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_kummerSheaf_iso_lisseEtaleSheaf_signModule B hX x ℓ h2 hG
  obtain ⟨e₂⟩ := nonempty_kummerSheaf_iso_kummerSheafN B hX x ℓ (1 : Ω)
  haveI : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  haveI : Subsingleton (EtaleFundamentalGroup (Spec (.of Ω)) x) :=
    subsingleton_etaleFundamentalGroup_spec_of_isSepClosed x
  obtain ⟨e₃⟩ := nonempty_lisseEtaleSheaf_iso_constantSheaf_of_trivial B ⟨Spec (.of Ω), hX⟩ x
    (ZMod (ℓ ^ (0 + 1))) (ChowlaDraft.KummerBridge.signModule x ℓ h2 hG)
    (fun g => by rw [Subsingleton.elim g 1, map_one])
  let e := e₂.symm ≪≫ e₁ ≪≫ e₃
  haveI : Limits.HasLimitsOfSize.{0, u} (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1)))) :=
    ModuleCat.hasLimitsOfSize.{0, u, u + 1}
  haveI := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1))))
  have hu : IsIso ((constantSheafΓAdj (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1))))).unit.app (ChowlaDraft.KummerBridge.signModule x ℓ h2 hG).obj.obj.obj.V) := inferInstance
  have eG := (etaleModuleGlobalSections.{u, 0} (ZMod (ℓ ^ (0 + 1))) (Spec (.of Ω))).mapIso e
  have e4 : (ChowlaDraft.KummerBridge.signModule x ℓ h2 hG).obj.obj.obj.V ≅ _ := asIso ((constantSheafΓAdj (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (0 + 1))))).unit.app (ChowlaDraft.KummerBridge.signModule x ℓ h2 hG).obj.obj.obj.V)
  rw [(eG ≪≫ e4.symm).toLinearEquiv.finrank_eq]
  refine le_of_eq ?_
  simp [ChowlaDraft.KummerBridge.signModule, levelModule]
  haveI : Nontrivial (ZMod (ℓ ^ 1)) := ZMod.nontrivial_iff.2 (by
    rw [pow_one]; exact (Fact.out : ℓ.Prime).ne_one)
  have key : Module.finrank (ZMod (ℓ ^ 1)) (ULift.{u + 1} (Fin 1 → ZMod (ℓ ^ 1))) = 1 := by
    rw [ULift.moduleEquiv.finrank_eq, Module.finrank_fin_fun]
  exact key

end ChowlaAndTwinPrimeOverFqT

namespace ChowlaDraft
namespace Kummer

open ChowlaAndTwinPrimeOverFqT

variable (k : Type u) [Field k]

/-- The coordinate ring `k[1/1]` of `U_1` is `k`. -/
theorem bijective_algebraMap_one :
    Function.Bijective (algebraMap k (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k))) := by
  have h1 : Function.Bijective (algebraMap k (MvPolynomial (Fin 0) k)) :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.bijective
  have h2 : Function.Bijective (algebraMap (MvPolynomial (Fin 0) k)
      (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k))) := by
    set e := IsLocalization.atUnits (MvPolynomial (Fin 0) k)
      (Submonoid.powers (1 : MvPolynomial (Fin 0) k))
      (S := PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)) (by
        intro x hx
        obtain ⟨n, rfl⟩ := hx
        simp [IsUnit.mem_submonoid_iff])
    have : ⇑e = algebraMap (MvPolynomial (Fin 0) k)
        (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)) := funext fun x => by
      simpa using e.commutes x
    rw [← this]
    exact e.bijective
  have : algebraMap k (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)) =
      (algebraMap (MvPolynomial (Fin 0) k) _).comp (algebraMap k (MvPolynomial (Fin 0) k)) :=
    (IsScalarTower.algebraMap_eq _ _ _)
  rw [this]
  exact h2.comp h1


attribute [local instance] HasDerivedCategory.standard

/-- `toSpec` for the unit polynomial in zero variables is an isomorphism. -/
instance isIso_toSpec_one : IsIso (toSpec (1 : MvPolynomial (Fin 0) k)) :=
  inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso
    (RingEquiv.ofBijective (algebraMap k (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)))
      (bijective_algebraMap_one k))).hom))

variable {k} (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`H^i_c(Spec k, L_1)` for `k` algebraically closed**: `U_1 = Spec k`, `Hc` vanishes outside
degree `0` and has dimension `≤ 1` there. -/
theorem finrank_Hc_one_le [IsAlgClosed k] (hk : ringChar k ≠ 2) (i : ℤ) :
    Module.finrank (ZMod ℓ) (Hc k ℓ (1 : MvPolynomial (Fin 0) k) hk i) ≤
      if i = 0 then 1 else 0 := by
  classical
  set f := toSpec (1 : MvPolynomial (Fin 0) k) with hf
  let j := CompactificationOf.ofProper f
  let L := kummerSheaf k ℓ (1 : MvPolynomial (Fin 0) k) hk
  let e₁ := HcIsoOfCompactification ℓ (1 : MvPolynomial (Fin 0) k) hk i j
  by_cases hi : i < 0
  · have hz := isZero_compactlySupportedCohomologyGroup_single_of_neg k f j (ZMod ℓ) L i hi
    have : Subsingleton (Hc k ℓ (1 : MvPolynomial (Fin 0) k) hk i) :=
      ModuleCat.subsingleton_of_isZero (hz.of_iso e₁.symm)
    rw [Module.finrank_zero_of_subsingleton, if_neg hi.ne]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
  -- the coordinate ring is a (separably closed) field
  let A := PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)
  have hb := bijective_algebraMap_one k
  letI : Field A := (MulEquiv.isField (Field.toIsField k)
    (RingEquiv.ofBijective (algebraMap k A) hb).symm.toMulEquiv).toField
  haveI : IsAlgClosed A := IsAlgClosed.of_ringEquiv k A (RingEquiv.ofBijective (algebraMap k A) hb)
  haveI : CharP A (ringChar k) := charP_of_injective_algebraMap hb.1 (ringChar k)
  have hA2 : ringChar A ≠ 2 := by rw [ringChar.eq A (ringChar k)]; exact hk
  have hL : L = kummerSheafN ℓ (1 : A) :=
    congrArg (kummerSheafN ℓ) (map_one (algebraMap (MvPolynomial (Fin 0) k) A))
  have hP := finrank_globalSections_kummerSheafN_one_le.{u} A hA2 ℓ ℓ (by simp)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨e₂⟩ := nonempty_compactlySupportedCohomologyGroup_zero_iso k f j (ZMod ℓ) L
    let e₃ := (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (U k (1 : MvPolynomial (Fin 0) k))).mapIso
      ((etaleModuleExtensionByZeroIdIso (ZMod ℓ) (U k (1 : MvPolynomial (Fin 0) k))).app L)
    have := (e₁.symm ≪≫ e₂ ≪≫ e₃).toLinearEquiv.finrank_eq
    simp only [Nat.cast_zero, if_true]
    rw [this, hL]
    exact hP
  · haveI : Limits.HasLimitsOfSize.{0, u} (ModuleCat.{u + 1} (ZMod ℓ)) :=
      ModuleCat.hasLimitsOfSize.{0, u, u + 1}
    have hz := Functor.isZero_rightDerived_of_exact
      (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (U k (1 : MvPolynomial (Fin 0) k)))
      ((etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) j.immersion).obj L) n hn
    have : Subsingleton (Hc k ℓ (1 : MvPolynomial (Fin 0) k) hk (n : ℤ)) :=
      ModuleCat.subsingleton_of_isZero
        (hz.of_iso (e₁.symm ≪≫ compactlySupportedCohomologyGroupSingleIso (ZMod ℓ) k f j n L))
    rw [Module.finrank_zero_of_subsingleton, if_neg (by exact_mod_cast hn.ne')]

end Kummer
end ChowlaDraft
