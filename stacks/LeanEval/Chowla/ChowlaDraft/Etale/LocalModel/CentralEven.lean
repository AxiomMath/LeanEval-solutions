
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.CentralDescent

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The central fibre: even case and the final estimate

Third part of `LocalModel.Central`: `H_c(𝔾_m)` computations, `hc_central_of_even`, `hc_central`.
-/

section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial TensorProduct

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]


/-- If `M` embeds (as a vector space) into `X × Y` and `X` has finite rank bound, the finrank of `M` is bounded via the first projection. -/
theorem finrank_le_of_prod_fst {R M X Y : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Module.Finite R M]
    (e : M ≃ₗ[R] X × Y) [Subsingleton Y] : Module.finrank R M ≤ Module.finrank R X := by
  haveI : Module.Finite R (X × Y) := Module.Finite.equiv e
  haveI : Module.Finite R X :=
    Module.Finite.of_surjective (LinearMap.fst R X Y) (fun x => ⟨(x, 0), rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.fst R X Y) ∘ₗ e.toLinearMap) ?_
  intro a b h
  apply e.injective
  refine Prod.ext h (Subsingleton.elim _ _)

/-- Same as `finrank_le_of_prod_fst`, via the second projection. -/
theorem finrank_le_of_prod_snd {R M X Y : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Module.Finite R M]
    (e : M ≃ₗ[R] X × Y) [Subsingleton X] : Module.finrank R M ≤ Module.finrank R Y := by
  haveI : Module.Finite R (X × Y) := Module.Finite.equiv e
  haveI : Module.Finite R Y :=
    Module.Finite.of_surjective (LinearMap.snd R X Y) (fun y => ⟨(0, y), rfl⟩)
  refine LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.snd R X Y) ∘ₗ e.toLinearMap) ?_
  intro a b h
  apply e.injective
  refine Prod.ext (Subsingleton.elim _ _) h

/-- Localization of `R` away from `x` is also the localization away from any power `x^n` (`n ≥ 1`). -/
theorem isLocalization_away_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : R)
    [IsLocalization.Away x S] (d : ℕ) (hd : d ≠ 0) : IsLocalization.Away (x ^ d) S := by
  have h1 : ∀ n : ℕ, n ≤ d * n := fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)
  refine IsLocalization.Away.mk _ (by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit x).pow d) (fun z => ?_)
    (fun a b hab => ?_)
  · obtain ⟨n, a, h⟩ := IsLocalization.Away.surj x z
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (h1 n)
    refine ⟨n, a * x ^ r, ?_⟩
    have : (algebraMap R S (x ^ d)) ^ n = algebraMap R S x ^ n * algebraMap R S (x ^ r) := by
      rw [← map_pow, ← pow_mul, hr, pow_add, map_mul, map_pow]
    rw [this, ← mul_assoc, h, map_mul]
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := S) (x := x) hab
    refine ⟨n, ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (h1 n)
    rw [← pow_mul, hr, pow_add]
    calc x ^ n * x ^ r * a = x ^ r * (x ^ n * a) := by ring
      _ = x ^ r * (x ^ n * b) := by rw [hn]
      _ = _ := by ring

/-- At `t = 1` the fibre of the model norm form at `c = 0` is `x₀ ^ d`. -/
theorem fibrePoly_rootsNorm_one (αs : Multiset k) :
    fibrePoly (rootsNorm αs 1) 0 = (X 0 : MvPolynomial (Fin 1) k) ^ Multiset.card αs := by
  have h : fibrePoly (rootsNorm αs 1) 0 = (αs.map fun α => fibrePoly (linForm 1 α) 0).prod := by
    simp only [fibrePoly, rootsNorm, map_multiset_prod, Multiset.map_map, Function.comp_def]
  rw [h]
  have h1 : ∀ α : k, fibrePoly (linForm 1 α) 0 = (X 0 : MvPolynomial (Fin 1) k) := fun α => by
    have hl : (Fin.snoc (α := fun _ => MvPolynomial (Fin 1) k) (fun j => X j) 0 : Fin 2 → _) 1 =
        0 := Fin.snoc_last (α := fun _ => MvPolynomial (Fin 1) k) (0 : MvPolynomial (Fin 1) k) (fun j => X j)
    simp [fibrePoly, linForm, hl]
  simp [h1]

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
/-- If `G` is a square of a unit of `k[x][1/G]`, the cover `y² = G` of `U_G` is
split (`k[x][1/G][y]/(y² - G) ≅ k[x][1/G] × k[x][1/G]`, `2` invertible), hence
`L_G = coker (Λ ⟶ π_*π⁻¹Λ) = coker (Λ ⟶ Λ ⊕ Λ) ≅ Λ`. -/
theorem nonempty_kummerSheaf_iso_constSheaf_of_sq (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin n) k) (u : (PrincipalOpenRing k n G)ˣ)
    (hu : algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G =
      (u : PrincipalOpenRing k n G) ^ 2) :
    Nonempty (Kummer.kummerSheaf k ℓ G hk ≅ Kummer.constSheaf ℓ (Kummer.U k G)) :=
  Kummer.nonempty_kummerSheaf_iso_constSheaf_of_sq k ℓ hk G u hu

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- `H^i_c(U_G, Λ)` is invariant under `k`-algebra isomorphisms of the coordinate rings. -/
theorem nonempty_HcOf_constSheaf_iso_of_algEquiv {n m : ℕ} (G : MvPolynomial (Fin n) k)
    (G' : MvPolynomial (Fin m) k)
    (e : PrincipalOpenRing k n G ≃ₐ[k] PrincipalOpenRing k m G') (i : ℤ) :
    Nonempty (HcOf k ℓ G (Kummer.constSheaf ℓ (Kummer.U k G)) i ≅
      HcOf k ℓ G' (Kummer.constSheaf ℓ (Kummer.U k G')) i) := by
  have hf : Kummer.specIso G e ≫ Kummer.toSpec G = Kummer.toSpec G' := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    exact e.commutes a
  exact Kummer.nonempty_compactlySupportedCohomologyGroup_iso_of_iso ℓ (Fact.out : ℓ.Prime).pos
    (Kummer.specIso G e) (Kummer.toSpec G) (Kummer.toSpec G') hf (Kummer.compactification k G)
    (Kummer.compactification k G') _ _
    ((etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) (Kummer.specIso G e)).app _) i

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- `Γ(Spec k, Λ) ≅ Λ` for `k` algebraically closed. -/
theorem nonempty_globalSections_constSheaf_iso [IsAlgClosed k] :
    Nonempty ((etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj
        (Kummer.constSheaf ℓ (Spec (.of k))) ≅ ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))) := by
  haveI : Limits.HasLimitsOfSize.{0, u} (ModuleCat.{u + 1} (ZMod ℓ)) :=
    ModuleCat.hasLimitsOfSize.{0, u, u + 1}
  haveI := isEquivalence_globalSections_of_isSepClosed k (ModuleCat.{u + 1} (ZMod ℓ))
  haveI : IsIso ((constantSheafΓAdj (Spec (.of k)).smallEtaleTopology
    (ModuleCat.{u + 1} (ZMod ℓ))).unit.app (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) :=
    inferInstance
  exact ⟨(asIso ((constantSheafΓAdj (Spec (.of k)).smallEtaleTopology
    (ModuleCat.{u + 1} (ZMod ℓ))).unit.app (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))))).symm⟩

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- Over a separably closed field, `H^i(RΓ(Spec k, S⟦n⟧)) ≅ Γ(H^{i+n}(S))`. -/
noncomputable def homologyDerivedGlobalSectionsShiftIso [IsAlgClosed k]
    (S : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k)))) (n i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
      ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj (S⟦n⟧)) ≅
    (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj
      ((DerivedCategory.Plus.homologyFunctor _ (i + n)).obj S) :=
  etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed k (ZMod ℓ) (S⟦n⟧) i ≪≫
    (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso
      (((DerivedCategory.Plus.homologyFunctor _ 0).shiftIso n i (i + n) (add_comm n i)).app S)

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- `H^i(RΓ(Spec k, Λ⟦n⟧))`: zero unless `i + n = 0`, in which case `≅ Λ`. -/
theorem homologyDerivedGlobalSections_const_shift [IsAlgClosed k] (n i : ℤ) :
    (i + n = 0 → Nonempty ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
      ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj
        (((DerivedCategory.Plus.singleFunctor _ 0).obj
          (Kummer.constSheaf ℓ (Spec (.of k))))⟦n⟧)) ≅
        ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))) ∧
    (i + n ≠ 0 → IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i).obj
      ((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).obj
        (((DerivedCategory.Plus.singleFunctor _ 0).obj
          (Kummer.constSheaf ℓ (Spec (.of k))))⟦n⟧)))) := by
  set S := (DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))) 0).obj
    (Kummer.constSheaf ℓ (Spec (.of k)))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e⟩ := nonempty_globalSections_constSheaf_iso (k := k) (ℓ := ℓ)
    have h0 : (DerivedCategory.Plus.homologyFunctor _ (i + n)).obj S ≅
        Kummer.constSheaf ℓ (Spec (.of k)) := by
      rw [h]
      exact (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
    exact ⟨homologyDerivedGlobalSectionsShiftIso (ℓ := ℓ) S n i ≪≫
      (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).mapIso h0 ≪≫ e⟩
  · refine IsZero.of_iso ?_ (homologyDerivedGlobalSectionsShiftIso (ℓ := ℓ) S n i)
    refine Functor.map_isZero _ ?_
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact DerivedCategory.Plus.isZero_homology_of_isGE S 0 _ hlt
    · exact DerivedCategory.Plus.isZero_homology_of_isLE S 0 _ hgt

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Limits in
attribute [local instance] HasDerivedCategory.standard in
/-- `H^i_c(𝔾_m, Λ)`: zero for `i ∉ {1, 2}`, of dimension `≤ 1` for `i ∈ {1, 2}`
(`k` algebraically closed).  From `gmCohomologySplit` and `H^j(Spec k, Λ) = Λ` for `j = 0`,
`0` otherwise. -/
theorem HcOf_Gm_const [IsAlgClosed k] [NeZero (ℓ : k)] (i : ℤ) :
    (i ≠ 1 → i ≠ 2 →
      Subsingleton (HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k)
        (Kummer.constSheaf ℓ (Kummer.U k _)) i)) ∧
    ((i = 1 ∨ i = 2) →
      Module.finrank (ZMod ℓ) (HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k)
        (Kummer.constSheaf ℓ (Kummer.U k _)) i) ≤ 1) := by
  obtain ⟨e⟩ := gmCohomologySplit (k := k) (ℓ := ℓ)
  haveI : (etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k))).IsTriangulated := by
    haveI := Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
      (etaleModuleGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k)))
    exact Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus _
  let Φ := etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) i
  haveI : Φ.Additive := by
    dsimp [Φ]
    infer_instance
  haveI : Limits.PreservesFiniteBiproducts Φ := Functor.preservesFiniteBiproductsOfAdditive Φ
  haveI : Limits.PreservesBinaryBiproducts Φ := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBiproducts Φ
  let T := (DerivedCategory.Plus.singleFunctor (EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of k))) 0).obj
    (Kummer.constSheaf ℓ (Spec (.of k)))
  have e1 : HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k) (Kummer.constSheaf ℓ (Kummer.U k _)) i ≅
      Φ.obj (T⟦(-1 : ℤ)⟧) ⊞ Φ.obj (T⟦(-2 : ℤ)⟧) :=
    Φ.mapIso e ≪≫ Φ.mapBiprod _ _
  have e2 := e1 ≪≫ ModuleCat.biprodIsoProd _ _
  obtain ⟨hA1, hA2⟩ := homologyDerivedGlobalSections_const_shift (k := k) (ℓ := ℓ) (-1) i
  obtain ⟨hB1, hB2⟩ := homologyDerivedGlobalSections_const_shift (k := k) (ℓ := ℓ) (-2) i
  let L := e2.toLinearEquiv
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · have hA : Subsingleton (Φ.obj (T⟦(-1 : ℤ)⟧)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hA2 (by omega))
    have hB : Subsingleton (Φ.obj (T⟦(-2 : ℤ)⟧)) :=
      ModuleCat.isZero_iff_subsingleton.1 (hB2 (by omega))
    exact L.toEquiv.subsingleton
  · rcases h with rfl | rfl
    · have hB : Subsingleton (Φ.obj (T⟦(-2 : ℤ)⟧)) :=
        ModuleCat.isZero_iff_subsingleton.1 (hB2 (by omega))
      obtain ⟨f₀⟩ := hA1 (by omega)
      have f : Φ.obj (T⟦(-1 : ℤ)⟧) ≅ ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)) := f₀
      haveI : Unique (Φ.obj (T⟦(-2 : ℤ)⟧)) := uniqueOfSubsingleton 0
      rw [L.finrank_eq, (LinearEquiv.prodUnique (R := ZMod ℓ)).finrank_eq, f.toLinearEquiv.finrank_eq,
        ULift.moduleEquiv.finrank_eq, Module.finrank_self]
    · have hA : Subsingleton (Φ.obj (T⟦(-1 : ℤ)⟧)) :=
        ModuleCat.isZero_iff_subsingleton.1 (hA2 (by omega))
      obtain ⟨f₀⟩ := hB1 (by omega)
      have f : Φ.obj (T⟦(-2 : ℤ)⟧) ≅ ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)) := f₀
      haveI : Unique (Φ.obj (T⟦(-1 : ℤ)⟧)) := uniqueOfSubsingleton 0
      rw [L.finrank_eq, (LinearEquiv.uniqueProd (R := ZMod ℓ)).finrank_eq, f.toLinearEquiv.finrank_eq,
        ULift.moduleEquiv.finrank_eq, Module.finrank_self]

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology in
attribute [local instance] HasDerivedCategory.standard in
/-- **The central fibre for `t = 1`, `d` even** (the descent to `ℙ^{t-1} = ℙ⁰` degenerates: there is no
ramified arrangement on a point). Here `U'_0 = {h ∈ 𝔸¹ : h^d ≠ 0} = 𝔾_m` and `L` is the Kummer sheaf of
`∏_α (α^0 h) = h^d`, a square (`d` even), so `L ≅ Λ` and `H^i_c(𝔾_m, Λ) = Λ` for `i ∈ {1, 2}`, `0` otherwise
(`H_c(𝔸¹) = Λ[-2]`, `H_c(pt) = Λ`, excision). The bound is `binom(d-2, 0) = 1`. -/
theorem hc_central_of_even_one [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup)
    (htd : 1 ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) (i : ℤ) :
    (i ≠ (1 : ℕ) → i ≠ (1 : ℕ) + 1 → Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs 1) 0) hk i)) ∧
      ((i = (1 : ℕ) ∨ i = (1 : ℕ) + 1) →
        Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs 1) 0) hk i) ≤
          (Multiset.card αs - 2).choose (1 - 1)) := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  generalize hG0 : fibrePoly (rootsNorm αs 1) 0 = G
  have hGe : G = (X 0 : MvPolynomial (Fin 1) k) ^ Multiset.card αs :=
    hG0.symm.trans (fibrePoly_rootsNorm_one αs)
  have hX0 : IsUnit (algebraMap (MvPolynomial (Fin 1) k) (PrincipalOpenRing k 1 G)
      (X 0 : MvPolynomial (Fin 1) k)) := by
    have h := Kummer.isUnit_G G
    have e := congrArg (algebraMap (MvPolynomial (Fin 1) k) (PrincipalOpenRing k 1 G)) hGe
    rw [map_pow] at e
    rw [e] at h
    exact (isUnit_pow_iff (n := Multiset.card αs) (by omega)).1 h
  obtain ⟨u, hu⟩ := hX0
  have hGu : algebraMap (MvPolynomial (Fin 1) k) (PrincipalOpenRing k 1 G) G =
      ((u ^ m : (PrincipalOpenRing k 1 G)ˣ) : PrincipalOpenRing k 1 G) ^ 2 := by
    have h1 := congrArg (algebraMap (MvPolynomial (Fin 1) k) (PrincipalOpenRing k 1 G)) hGe
    rw [h1, map_pow, ← hu, Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1
    omega
  obtain ⟨eL⟩ := nonempty_kummerSheaf_iso_constSheaf_of_sq (ℓ := ℓ) hk G (u ^ m) hGu
  -- `Hc` of the Kummer sheaf is `Hc` of the constant sheaf
  have e1 : ∀ j : ℤ, Nonempty (Kummer.Hc k ℓ G hk j ≅
      HcOf k ℓ G (Kummer.constSheaf ℓ (Kummer.U k G)) j) := fun j =>
    ⟨(compactlySupportedCohomologyGroup k (Kummer.toSpec G) (Kummer.compactification k G)
      (ZMod ℓ) j).mapIso ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eL)⟩
  -- `U_G ≅ 𝔾_m`
  haveI : IsLocalization.Away G (PrincipalOpenRing k 1 (X 0 : MvPolynomial (Fin 1) k)) := by
    rw [hGe]; exact isLocalization_away_pow _ _ (by omega)
  let eR : PrincipalOpenRing k 1 G ≃ₐ[MvPolynomial (Fin 1) k]
      PrincipalOpenRing k 1 (X 0 : MvPolynomial (Fin 1) k) :=
    IsLocalization.algEquiv (Submonoid.powers G) _ _
  obtain ⟨e2⟩ := nonempty_HcOf_constSheaf_iso_of_algEquiv (ℓ := ℓ) G (X 0 : MvPolynomial (Fin 1) k)
    (eR.restrictScalars k) i
  obtain ⟨e1'⟩ := e1 i
  have eq : Kummer.Hc k ℓ G hk i ≅ HcOf k ℓ (X 0 : MvPolynomial (Fin 1) k)
      (Kummer.constSheaf ℓ (Kummer.U k _)) i := e1' ≪≫ e2
  obtain ⟨hA, hB⟩ := HcOf_Gm_const (k := k) (ℓ := ℓ) i
  have hcast : ((1 : ℕ) : ℤ) = 1 := rfl
  constructor
  · intro h1 h2
    haveI := hA (by simpa using h1) (by simpa using fun h => h2 (by simpa using h))
    exact eq.toLinearEquiv.toEquiv.subsingleton
  · intro h
    rw [Nat.sub_self, Nat.choose_zero_right, eq.toLinearEquiv.finrank_eq]
    exact hB (by simpa using h)


/-- **Even degree**: `H^i_c(U'_0, L) = 0` unless `i ∈ {t, t+1}`, of dimension
`≤ binom(d-2, t-1)` in those degrees (`1 ≤ t ≤ d`).  (Needs `ℓ ≠ 2` and `ℓ` invertible in `k`:
for `ℓ = 2` the sheaf `L_G` is constant, and for `ℓ = char k` the groups are not finite.) -/
theorem hc_central_of_even [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (heven : Even (Multiset.card αs)) (i : ℤ) :
    (i ≠ t → i ≠ t + 1 → Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i)) ∧
      ((i = t ∨ i = t + 1) →
        Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i) ≤
          (Multiset.card αs - 2).choose (t - 1)) := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  rcases Nat.lt_or_ge t 2 with ht1 | ht2
  · obtain rfl : t = 1 := by omega
    exact hc_central_of_even_one (ℓ := ℓ) hℓ2 hℓK hk hnd htd heven i
  obtain ⟨B, L, jc, hL, hB, hiso⟩ := exists_descent_even (ℓ := ℓ) hℓ2 hk hnd ht ht2 htd heven
  obtain ⟨e⟩ := hiso i
  have hz : ∀ j : ℤ, j ≠ ((t - 1 : ℕ) : ℤ) → Subsingleton (B.compactCohomology ℓ L jc j) :=
    fun j hj => ModuleCat.isZero_iff_subsingleton.1
      (GenPosArrangement.isZero_Hc_of_ne hℓ2 hℓK hL jc j hj)
  have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hbound := finrank_compactCohomology_vandermonde_le (ℓ := ℓ) F₀ hℓ2 hℓK hnd ht htd heven B hB
    L hL jc
  constructor
  · intro h1 h2
    haveI := hz (i - 1) (by omega)
    haveI := hz (i - 2) (by omega)
    exact e.toEquiv.subsingleton
  · intro h
    haveI : Module.Finite (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i) :=
      Kummer.finite_Hc _ _ _ _
    rcases h with h | h
    · haveI := hz (i - 2) (by omega)
      refine (finrank_le_of_prod_fst e).trans ?_
      have : i - 1 = ((t - 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hbound
    · haveI := hz (i - 1) (by omega)
      refine (finrank_le_of_prod_snd e).trans ?_
      have : i - 2 = ((t - 1 : ℕ) : ℤ) := by omega
      rw [this]; exact hbound

/-- Uniform form of the two cases: `H^i_c(U'_0)` vanishes for `i ∉ {t, t+1}` and has dimension
`≤ binom(d-2, t-1)` for `i ∈ {t,t+1}` (for `d` odd everything vanishes). -/
theorem hc_central [IsAlgClosed k] (F₀ : Type*) [Field F₀] [Finite F₀] [Algebra F₀ k] [Algebra.IsAlgebraic F₀ k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (i : ℤ) :
    (i ≠ t → i ≠ t + 1 → Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i)) ∧
      ((i = t ∨ i = t + 1) →
        Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 0) hk i) ≤
          (Multiset.card αs - 2).choose (t - 1)) := by
  haveI : NeZero (ℓ : k) := ⟨hℓK.ne_zero⟩
  rcases Nat.even_or_odd (Multiset.card αs) with he | ho
  · exact hc_central_of_even F₀ hℓ2 hℓK hk hnd ht htd he i
  · refine ⟨fun _ _ => hc_central_of_odd hℓ2 hk hnd ho i, fun _ => ?_⟩
    have := hc_central_of_odd hℓ2 (ℓ := ℓ) hk hnd ho i (t := t)
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

end LocalModel
end ChowlaDraft
