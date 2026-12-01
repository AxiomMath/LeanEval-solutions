module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Concentration
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ProjChart
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSchemeIsoTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Affine-chart and `ℙ^{t-1}` variants of the concentration theorem

Corollaries of `GenPosArrangement.isZero_Hc_of_ne` used by MON/LOC.

* **Affine chart.**  If the first form of `A` is `ℓ₀ = X₀` (the hyperplane at infinity) and the
  others are the homogenisations of affine functions `h_i` on `𝔸^t`, then
  `U ≅ Spec K[x₁,…,x_t][1/∏ h_i]` (`exists_iso_principalOpen`) as `K`-schemes,
  and `H^j_c` of a sheaf on `Spec K[x][1/∏h_i]` whose pullback to `U` is a Kummer sheaf vanishes
  for `j ≠ t` (`isZero_Hc_affine_of_ne`).  The transport of `H_c` along an isomorphism of
  `K`-schemes is `nonempty_compactCohomology_iso_of_iso`.
* **`ℙ^{t-1}`.**  The case `t - 1` of the theorem (`isZero_Hc_projective_of_ne`): `r ≥ t - 1`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

attribute [local instance] HasDerivedCategory.standard

/-- **Transport of `H_c` along an isomorphism of `k`-schemes** (independence of the
compactification, plus functoriality of the construction under isomorphisms). -/
theorem nonempty_compactCohomology_iso_of_iso (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fY] [QuasiCompact fY] [IsSeparated fY]
    (e : X ≅ Y) (he : e.hom ≫ fY = fX)
    (jcX : CompactificationOf (Over.mk fX)) (jcY : CompactificationOf (Over.mk fY))
    (L : EtaleModules.{u, 0} (ZMod ℓ) Y) (j : ℤ) :
    Nonempty ((compactlySupportedCohomologyGroup.{u, 0} k fY jcY (ZMod ℓ) j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L) ≅
      (compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((etaleModuleRestriction.{u, 0} (ZMod ℓ) e.hom).obj L))) := by
  subst he
  haveI : IsOpenImmersion e.hom := inferInstance
  haveI : Fintype (ZMod ℓ) := ZMod.fintype ℓ
  set M := (etaleModuleRestriction.{u, 0} (ZMod ℓ) e.hom).obj L
  -- step A: transport along the open immersion `e`
  let isoA : (derivedLowerShriek.{u, 0} (e.hom ≫ fY) (jcY.restrictOpen e.hom) (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≅
      (derivedLowerShriek.{u, 0} fY jcY (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L) :=
    ((derivedLowerShriekRestrictOpenIso.{u, 0} (ZMod ℓ) jcY e.hom).app _) ≪≫
      (derivedLowerShriek.{u, 0} fY jcY (ZMod ℓ)).mapIso
        (((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
          (etaleModuleExtensionByZero.{u, 0} (ZMod ℓ) e.hom) 0).app M).symm ≪≫
          (DerivedCategory.Plus.singleFunctor _ 0).mapIso
            ((etaleModuleRestrictionExtensionByZeroIsoOfIsIso.{u, 0} (ZMod ℓ) e.hom).app L))
  -- step B: independence of the compactification
  let isoB : (derivedLowerShriek.{u, 0} (e.hom ≫ fY) jcX (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M) ≅
      (derivedLowerShriek.{u, 0} (e.hom ≫ fY) (jcY.restrictOpen e.hom) (ZMod ℓ)).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj M) :=
    ((derivedLowerShriekCompactificationIso.{u} (e.hom ≫ fY) jcX (jcY.restrictOpen e.hom)
      (ZMod ℓ)).app ⟨_, isTorsionPlus_of_finite (ZMod ℓ) _ _⟩)
  exact ⟨((etaleModuleDerivedGlobalSections.{u, 0} (ZMod ℓ) (Spec (.of k)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} (ZMod ℓ)) j).mapIso
      (isoB ≪≫ isoA)).symm⟩

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

/-- The dehomogenisation (`X₀ ↦ 1`) of the `i`-th form, an affine function on `𝔸^t`. -/
noncomputable def affineForm (i : Fin (r + 1)) : MvPolynomial (Fin t) K :=
  MvPolynomial.C (A.form i 0) + ∑ j : Fin t, MvPolynomial.C (A.form i j.succ) * MvPolynomial.X j

/-- `G = ∏_{i ≥ 1} h_i`, the product of the affine hyperplane equations (the form `i = 0` is the
hyperplane at infinity). -/
noncomputable def affineProd : MvPolynomial (Fin t) K := ∏ i : Fin r, A.affineForm i.succ

lemma dehom_formPoly (i : Fin (r + 1)) :
    ProjChart.dehom K t (A.formPoly i) = A.affineForm i := by
  simp [formPoly, affineForm, Fin.sum_univ_succ]

/-- **Affine chart**: if `ℓ₀ = X₀`, then `U = D₊(X₀ ∏ ℓ_i) ≅ Spec K[x][1/∏ h_i]`
as `K`-schemes (dehomogenisation `D₊(X₀) ≅ 𝔸^t`, then the principal open `D(∏ h_i)`). -/
theorem exists_iso_principalOpen (hA : A.form 0 = Pi.single 0 1) (hr : t ≤ r) :
    ∃ e : A.U ≅ Spec (.of (PrincipalOpenRing K t A.affineProd)),
      e.hom ≫ specStructureMap K (PrincipalOpenRing K t A.affineProd) = A.toSpec := by
  classical
  let P : MvPolynomial (Fin (t + 1)) K := ∏ i : Fin r, A.formPoly i.succ
  have hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (t + 1)) K r := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin r => A.formPoly i.succ)
      (fun _ => 1) (fun i _ => A.formPoly_isHomogeneous i.succ)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using this
  have hX0 : A.formPoly 0 = MvPolynomial.X 0 := by
    simp [formPoly, hA, Pi.single_apply, Fin.sum_univ_succ]
  have hF : ∏ i, A.formPoly i = MvPolynomial.X 0 * P := by
    rw [Fin.prod_univ_succ, hX0]
  have hG : ProjChart.dehom K t P = A.affineProd := by
    simp only [P, map_prod, dehom_formPoly, affineProd]
  have key := ProjChart.exists_iso_basicOpen hP hF
  rw [hG] at key
  exact key

variable (ℓ : ℕ)
variable [Fact ℓ.Prime] [IsAlgClosed K] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : K))
include hℓ2 hℓK

/-- **Affine-chart concentration.**  Let `e : U ≅ Spec K[x][1/∏ h_i]` be an isomorphism of
`K`-schemes (`exists_iso_principalOpen`), `L'` a sheaf on the affine side whose pullback to `U` is
the Kummer sheaf of `A`.  Then `H^j_c(Spec K[x][1/∏h_i], L') = 0` for `j ≠ t`, for any
compactification. -/
theorem isZero_Hc_affine_of_ne
    (e : A.U ≅ Spec (.of (PrincipalOpenRing K t A.affineProd)))
    (he : e.hom ≫ specStructureMap K (PrincipalOpenRing K t A.affineProd) = A.toSpec)
    (L' : EtaleModules.{u, 0} (ZMod ℓ) (Spec (.of (PrincipalOpenRing K t A.affineProd))))
    (hL : A.IsKummerSheaf ℓ ((etaleModuleRestriction.{u, 0} (ZMod ℓ) e.hom).obj L'))
    (jc : CompactificationOf (Over.mk (specStructureMap K (PrincipalOpenRing K t A.affineProd))))
    (j : ℤ) (hj : j ≠ t) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} K
      (specStructureMap K (PrincipalOpenRing K t A.affineProd)) jc (ZMod ℓ) j).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj L')) := by
  obtain ⟨jcU⟩ : Nonempty (CompactificationOf (Over.mk A.toSpec)) := IsCofiltered.nonempty
  obtain ⟨iso⟩ := nonempty_compactCohomology_iso_of_iso K ℓ A.toSpec
    (specStructureMap K (PrincipalOpenRing K t A.affineProd)) e he jcU jc L' j
  exact IsZero.of_iso (isZero_Hc_of_ne hℓ2 hℓK hL jcU j hj) iso

/-- **`ℙ^{t-1}` version**: for an arrangement in `ℙ^{t-1}` (so `r ≥ t - 1`, `t ≥ 1`) the
complement has `H^j_c(U, L) = 0` for `j ≠ t - 1`.  (This is the theorem with `t - 1`.) -/
theorem isZero_Hc_projective_of_ne {t : ℕ} (ht : 1 ≤ t) (B : GenPosArrangement K (t - 1) r)
    {L : EtaleModules.{u, 0} (ZMod ℓ) B.U} (hL : B.IsKummerSheaf ℓ L)
    (jc : CompactificationOf (Over.mk B.toSpec)) (j : ℤ) (hj : j ≠ ((t - 1 : ℕ) : ℤ)) :
    IsZero (B.compactCohomology ℓ L jc j) :=
  isZero_Hc_of_ne hℓ2 hℓK hL jc j hj

end GenPosArrangement

end ChowlaDraft
