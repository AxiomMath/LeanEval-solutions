module

public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLerayGlobalSectionsAb
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusRestriction
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactMapDerivedPlusIsoApp
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SeparablyClosedFieldInvariance
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.StrictHenselizationSquareSiteChange
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULA
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.StrictHenselizationGlue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Independence of the Milnor-fibre cohomology of the choices

Split out of `MilnorFibre.lean` (so that `MainEstimate/MilnorLocal.lean` can use it): the
cohomology `Kummer.Hmil` of the Milnor fibre of the pencil at `x` does not depend on the
`MilnorChoice`.
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  VanishingCycles

attribute [local instance] HasDerivedCategory.standard

universe u

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- A point of the strict henselization of a scheme `S` at a geometric point whose local ring is a
discrete valuation ring and whose image `x` is not the generic point of `S`, and which lies over
the generic point of `S`, is the generic point (the zero prime) of the strict henselization. -/
theorem strictHenselization_eq_bot_of_generic (B : BigEtaleSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (s : GeometricPoint S)
    [IsNoetherianRing ↥(S.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))]
    [IsDomain ↥(S.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))]
    [IsDiscreteValuationRing ↥(S.presheaf.stalk (s.hom (IsLocalRing.closedPoint s.residueField)))]
    (hx : ¬ IsGenericPoint (s.hom (IsLocalRing.closedPoint s.residueField)) (Set.univ : Set S))
    (q : strictHenselization B S hS s)
    (hq : IsGenericPoint (strictHenselizationToBase B S hS s q) (Set.univ : Set S)) :
    q.asIdeal = ⊥ := by
  obtain ⟨hdom, hdvr⟩ := isDomain_and_isDiscreteValuationRing_etaleLocalRing B S hS s
  by_contra hne
  have hmax : q.asIdeal.IsMaximal := by
    exact q.isPrime.isMaximal_of_ne_bot hne
  have hq' : q = IsLocalRing.closedPoint ↥(etaleLocalRing B S hS s) :=
    PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)
  rw [hq', strictHenselizationToBase_closedPoint] at hq
  exact hx hq

/-- The prime of `k[T]` which is the image of the closed point `x` under the pencil is nonzero. -/
theorem pencilMap_closedPt_asIdeal_ne_bot {n : ℕ} (x : Fin (n + 1) → k) :
    (Kummer.pencilMap n k (Kummer.closedPt n x)).asIdeal ≠ ⊥ := by
  intro h
  have hmem : (Polynomial.X - Polynomial.C (x (Fin.last n)) : Polynomial k) ∈
      (Kummer.pencilMap n k (Kummer.closedPt n x)).asIdeal := by
    show _ ∈ Ideal.comap _ (RingHom.ker (MvPolynomial.eval x))
    simp [Ideal.mem_comap, RingHom.mem_ker]
  rw [h] at hmem
  exact Polynomial.X_sub_C_ne_zero _ (by simpa using hmem)

/-- For a nonzero prime `y` of `k[T]`, the stalk of `𝔸¹` at `y` is a Noetherian discrete valuation
ring, and `y` is not the generic point. -/
theorem affLine_stalk_dvr (y : Kummer.affLine k) (hy : y.asIdeal ≠ ⊥) :
    IsNoetherianRing ↥((Kummer.affLine k).presheaf.stalk y) ∧
    ∃ _ : IsDomain ↥((Kummer.affLine k).presheaf.stalk y),
      IsDiscreteValuationRing ↥((Kummer.affLine k).presheaf.stalk y) := by
  have := y.isPrime
  let e : Localization.AtPrime y.asIdeal ≃+* ↥((Kummer.affLine k).presheaf.stalk y) :=
    (Spec.stalkIso (CommRingCat.of (Polynomial k)) y).commRingCatIsoToRingEquiv.symm
  have hdom : IsDomain ↥((Kummer.affLine k).presheaf.stalk y) := e.symm.toMulEquiv.isDomain _
  have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (A := Polynomial k) hy (Localization.AtPrime y.asIdeal)
  exact ⟨isNoetherianRing_of_ringEquiv _ e, hdom, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩

/-- A point of `𝔸¹_k` whose prime ideal is non-zero is not the generic point (the generic point corresponds to the zero ideal). -/
theorem not_isGenericPoint_of_ne_bot (y : Kummer.affLine k) (hy : y.asIdeal ≠ ⊥) :
    ¬ IsGenericPoint y (Set.univ : Set (Kummer.affLine k)) := by
  intro h
  have h1 : (⟨⊥, Ideal.isPrime_bot⟩ : Kummer.affLine k) ∈ closure {y} := by
    rw [h.def]; trivial
  exact hy (le_bot_iff.mp ((PrimeSpectrum.le_iff_mem_closure _ _).2 h1))

/-- The strict henselization of `𝔸¹` at (the image of) a closed point has a unique point over the
generic point of `𝔸¹` (it is a discrete valuation ring, hence a domain with one generic point). -/
theorem strictHenselization_eq_of_generic {n : ℕ} {x : Fin (n + 1) → k}
    (m : Kummer.MilnorChoice n x)
    (q q' : strictHenselization m.B (Kummer.affLine k) m.hS (m.z.map (Kummer.pencilMap n k)))
    (hq : IsGenericPoint (strictHenselizationToBase m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k)) q) (Set.univ : Set (Kummer.affLine k)))
    (hq' : IsGenericPoint (strictHenselizationToBase m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k)) q') (Set.univ : Set (Kummer.affLine k))) : q = q' := by
  have hy : (m.z.map (Kummer.pencilMap n k)).hom (IsLocalRing.closedPoint _) =
      Kummer.pencilMap n k (Kummer.closedPt n x) := by
    have : (m.z.map (Kummer.pencilMap n k)).hom (IsLocalRing.closedPoint _) ∈
        Set.range ((m.z.map (Kummer.pencilMap n k)).hom) := ⟨_, rfl⟩
    have h2 : Set.range ((m.z.map (Kummer.pencilMap n k)).hom) =
        {Kummer.pencilMap n k (Kummer.closedPt n x)} := by
      have := congrArg (Set.image (Kummer.pencilMap n k)) m.hz
      rw [Set.image_singleton, ← Set.range_comp] at this
      exact this
    rw [h2] at this
    exact this
  have hne : ((m.z.map (Kummer.pencilMap n k)).hom (IsLocalRing.closedPoint _)).asIdeal ≠ ⊥ := by
    rw [hy]; exact pencilMap_closedPt_asIdeal_ne_bot x
  obtain ⟨h1, hdom, h3⟩ := affLine_stalk_dvr _ hne
  have hgen := fun q hq => strictHenselization_eq_bot_of_generic m.B (Kummer.affLine k) m.hS
    (m.z.map (Kummer.pencilMap n k)) (not_isGenericPoint_of_ne_bot _ hne) q hq
  exact PrimeSpectrum.ext ((hgen q hq).trans (hgen q' hq').symm)

open Stacks.EtaleCohomology VanishingCycles in
/-- Two field extensions `K → Ω`, `K → Ω'` with `Ω`, `Ω'` algebraically closed have a common
algebraically closed extension (algebraic closure of a residue field of `Ω ⊗_K Ω'`). -/
theorem exists_common_algClosed {K Ω Ω' : Type u} [Field K] [Field Ω] [Field Ω'] (f : K →+* Ω)
    (f' : K →+* Ω') :
    ∃ (Ω'' : Type u) (_ : Field Ω'') (_ : IsAlgClosed Ω'') (g : Ω →+* Ω'') (g' : Ω' →+* Ω''),
      g.comp f = g'.comp f' := by
  letI := f.toAlgebra
  letI := f'.toAlgebra
  haveI : Nontrivial (TensorProduct K Ω Ω') :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K Ω Ω'
      f'.injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (TensorProduct K Ω Ω')
  letI : Field ((TensorProduct K Ω Ω') ⧸ M) := Ideal.Quotient.field M
  refine ⟨AlgebraicClosure ((TensorProduct K Ω Ω') ⧸ M), inferInstance, inferInstance,
    (algebraMap _ _).comp ((Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := Ω) (B := Ω'))),
    (algebraMap _ _).comp ((Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := Ω')).toRingHom), ?_⟩
  ext x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 2
  change (f x) ⊗ₜ[K] (1 : Ω') = 1 ⊗ₜ (f' x)
  exact (Algebra.TensorProduct.algebraMap_apply (R := K) (S := K) (A := Ω) (B := Ω') x).symm.trans
    (Algebra.TensorProduct.algebraMap_apply' (R := K) (A := Ω) (B := Ω') x)

/-- Two geometric points of a scheme whose images agree have a common algebraically closed
extension: there is a geometric point `t''` together with morphisms `t''.source ⟶ t.source`,
`t''.source ⟶ t'.source` of spectra of algebraically closed fields compatible with the structure
maps.  (Take `Ω''` the algebraic closure of a quotient of `κ(t) ⊗_{κ(p)} κ(t')` by a maximal
ideal.) -/
theorem exists_common_geometricPoint {S : Scheme.{u}} (t t' : GeometricPoint S)
    (h : t'.hom default = t.hom default) :
    ∃ (t'' : GeometricPoint S) (v : t''.source ⟶ t.source) (v' : t''.source ⟶ t'.source),
      v ≫ t.hom = t''.hom ∧ v' ≫ t'.hom = t''.hom := by
  classical
  have key : ∀ s : GeometricPoint S, ∃ (x : S) (φ : S.residueField x ⟶ CommRingCat.of s.residueField),
      s.hom = Spec.map φ ≫ S.fromSpecResidueField x ∧ x = s.hom default := fun s =>
    ⟨_, _, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ S s.hom).symm,
      congrArg s.hom (Subsingleton.elim _ _)⟩
  obtain ⟨x, φ, hφ, hx⟩ := key t
  obtain ⟨x', ψ, hψ, hx'⟩ := key t'
  have h' : x = x' := by rw [hx, hx', h]
  set ψ' : _ ⟶ CommRingCat.of t'.residueField := (S.residueFieldCongr h').hom ≫ ψ
  have hψ' : Spec.map ψ' ≫ S.fromSpecResidueField x = t'.hom := by
    rw [hψ]
    simp only [ψ', Spec.map_comp, Category.assoc]
    rw [Scheme.residueFieldCongr_fromSpecResidueField]
  obtain ⟨Ω'', _, _, g, g', hg⟩ := exists_common_algClosed φ.hom ψ'.hom
  refine ⟨{ residueField := Ω'', hom := Spec.map (CommRingCat.ofHom (g.comp φ.hom)) ≫
      S.fromSpecResidueField x },
    Spec.map (CommRingCat.ofHom g), Spec.map (CommRingCat.ofHom g'), ?_, ?_⟩
  · rw [hφ, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [← hψ', ← Category.assoc, ← Spec.map_comp]
    show _ = Spec.map _ ≫ _
    congr 2
    ext y
    exact (congrArg (fun f => f y) hg).symm

open Stacks.EtaleCohomology VanishingCycles in
/-- A sheaf killed by a positive integer `n` which is a unit in `Γ(S, ⊤)` has torsion of orders
invertible on `S`. -/
theorem hasTorsionOrdersInvertibleOn_of_nsmul_id_eq_zero {S X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology Ab.{u + 1}) (n : ℕ) (hn : 0 < n)
    (hu : IsUnit ((n : ℕ) : Γ(S, ⊤))) (hF : n • 𝟙 F = 0) : HasTorsionOrdersInvertibleOn S F := by
  intro U x
  refine ⟨⊤, X.smallEtaleTopology.top_mem U, fun V f _ ↦ ⟨n, ⟨hn, hu⟩, ?_⟩⟩
  generalize F.obj.map f.op x = y
  have h := congrArg (fun g : F ⟶ F ↦ ((sheafToPresheaf _ _).map g).app (Opposite.op V) y) hF
  simp only [Functor.map_nsmul, Functor.map_zero, NatTrans.app_nsmul, NatTrans.app_zero] at h
  simpa using h

open Stacks.EtaleCohomology VanishingCycles in
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse in
/-- **Invariance of étale cohomology under extension of algebraically closed base field, core
case** (Stacks 0F0B (2) `isIso_derivedUnit_baseChange_of_isSepClosed`, SGA 4 XVI 1.6): `Y` is
qcqs over `Spec Ω` (`Ω` algebraically closed, `ℓ` invertible in `Ω`), `Y'' = Y ×_Ω Spec Ω''` with
`Ω''/Ω` algebraically closed, `ι : Y ⟶ X` a morphism to a scheme over `k` and `K ∈ D⁺(X)` killed
by `ℓ`.  Then `H^i(Y'', K|_{Y''}) ≅ H^i(Y, K|_Y)`.  Proof: with `E = ι⁻¹K ∈ D⁺(Y)` (stalks
`ℓ`-torsion, `ℓ` a unit in `Ω`), `E ≅ Rp_* p⁻¹E` by Stacks 0F0B (2) (the unit of the derived
adjunction), so `RΓ(Y, E) ≅ RΓ(Y, Rp_* p⁻¹E) ≅ RΓ(Y'', p⁻¹E)` (Leray, `DerivedLerayGlobalSectionsAb`
/ `smallEtaleDerivedPushforwardGlobalSectionsIso`) and `p⁻¹ι⁻¹ ≅ (p ≫ ι)⁻¹`.  The work is the glue
between `DerivedCategory.Plus` / `rightDerivedFunctorPlus` and the unbounded
`smallEtaleDerivedCategory`. -/
theorem nonempty_cohomologyGroup_pullback_baseChange_of_isUnit {X Y Y'' : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) (hℓK : IsUnit (ℓ : k))
    (K : smallEtaleDerivedCategory X) (hK : (ℓ : ℤ) • 𝟙 K = 0) (hK0 : K.IsGE 0)
    {Ω Ω'' : Type u} [Field Ω] [Field Ω''] [IsAlgClosed Ω] [IsAlgClosed Ω''] (a : Ω →+* Ω'')
    (fY : Y ⟶ Spec (CommRingCat.of Ω)) [QuasiCompact fY] [QuasiSeparated fY]
    (p : Y'' ⟶ Y) (fY'' : Y'' ⟶ Spec (CommRingCat.of Ω''))
    (sq : IsPullback p fY'' fY (Spec.map (CommRingCat.ofHom a))) (ι : Y ⟶ X) (i : ℤ) (hℓΩ : IsUnit (ℓ : Ω)) :
    Nonempty (cohomologyGroup Y'' ((smallEtaleDerivedPullbackAb (p ≫ ι)).obj K) i ≅
      cohomologyGroup Y ((smallEtaleDerivedPullbackAb ι).obj K) i) := by
  classical
  letI : Algebra Ω Ω'' := a.toAlgebra
  -- `E = ι⁻¹ K`, a bounded below complex with `ℓ`-torsion cohomology sheaves
  set E : smallEtaleDerivedCategory Y := (smallEtaleDerivedPullbackAb ι).obj K with hEdef
  have hE0 : E.IsGE 0 := (smallEtalePullbackAb ι).isGE_obj_mapDerivedCategory K 0 hK0
  let Ep : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology Ab.{u + 1}) := ⟨E, 0, hE0⟩
  have hEℓ : (ℓ : ℤ) • 𝟙 E = 0 := by
    have := congrArg (smallEtaleDerivedPullbackAb ι).map hK
    simpa [Functor.map_zsmul] using this
  have hu : IsUnit (((ℓ : ℕ) : ℕ) : Γ(Spec (CommRingCat.of Ω), ⊤)) := by
    have e := (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv
    have := hℓΩ.map e.symm.toRingHom
    simpa using this
  have hE : ∀ q : ℤ, HasTorsionOrdersInvertibleOn (Spec (.of Ω))
      ((DerivedCategory.Plus.homologyFunctor (Sheaf Y.smallEtaleTopology Ab.{u + 1}) q).obj Ep) := by
    intro q
    refine hasTorsionOrdersInvertibleOn_of_nsmul_id_eq_zero _ ℓ (Fact.out : ℓ.Prime).pos hu ?_
    have := congrArg (DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology Ab.{u + 1}) q).map hEℓ
    show ℓ • 𝟙 ((DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology Ab.{u + 1}) q).obj E) = 0
    simpa [Functor.map_zsmul, natCast_zsmul] using this
  have hIso := isIso_derivedUnit_baseChange_of_isSepClosed (k := Ω) (K := Ω'') fY p fY'' sq Ep hE
  have hres := Stacks.Cohomology.MayerVietoris.exists_quasiIso_isKInjective
    (Sheaf Y''.smallEtaleTopology Ab.{u + 1})
  let e1 : E ≅ DerivedCategory.Plus.ι.obj
      ((smallEtalePushforwardAb p).rightDerivedFunctorPlus.obj
        ((smallEtalePullbackAb p).rightDerivedFunctorPlus.obj Ep)) :=
    DerivedCategory.Plus.ι.mapIso (asIso ((smallEtaleAdjunctionAb p).rightDerivedFunctorPlus.unit.app Ep))
  let e2 := ((smallEtalePushforwardAb p).boundedDerivedIso (smallEtaleDerivedPushforwardAb p)
    (smallEtaleDerivedPushforwardAbUnit p) hres).app
      ((smallEtalePullbackAb p).rightDerivedFunctorPlus.obj Ep)
  let e3 : (smallEtaleDerivedPushforwardAb p).obj (DerivedCategory.Plus.ι.obj
      ((smallEtalePullbackAb p).rightDerivedFunctorPlus.obj Ep)) ≅
      (smallEtaleDerivedPushforwardAb p).obj ((smallEtaleDerivedPullbackAb p).obj E) :=
    (smallEtaleDerivedPushforwardAb p).mapIso (DerivedCategory.Plus.ι.mapIso
      ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso (smallEtalePullbackAb p)).symm.app Ep))
  let e4 := (smallEtaleDerivedGlobalSectionsPushforwardIsoAb p).app
    ((smallEtaleDerivedPullbackAb p).obj E)
  exact ⟨(DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    ((smallEtaleDerivedGlobalSections Y'').mapIso
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso p ι)).app K).symm) ≪≫
    ((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
      ((smallEtaleDerivedGlobalSections Y).mapIso (e1 ≪≫ e2 ≪≫ e3) ≪≫ e4)).symm⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- If `ℓ` is a unit on `Y` (via some map to a `k`-scheme) and zero on `Y` (via a map to the
spectrum of a field of nonzero characteristic-or-so in which it is not a unit), then `Y` is empty. -/
theorem isEmpty_of_unit_of_zero {Y : Scheme.{u}} {R S : Type u} [CommRing R] [Field S]
    (f : Y ⟶ Spec (CommRingCat.of R)) (h : Y ⟶ Spec (CommRingCat.of S)) (n : ℕ)
    (hR : IsUnit (n : R)) (hS : (n : S) = 0) : IsEmpty Y := by
  refine ⟨fun y => ?_⟩
  let φ : R →+* Γ(Y, ⊤) := ((f.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
  let ψ : S →+* Γ(Y, ⊤) := ((h.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom)
  have h1 : IsUnit ((n : Γ(Y, ⊤))) := by
    rw [← map_natCast φ n]; exact hR.map φ
  have h2 : ((n : Γ(Y, ⊤))) = 0 := by
    rw [← map_natCast ψ n, hS, map_zero]
  rw [h2] at h1
  have h3 : IsUnit (0 : Y.presheaf.stalk y) := by
    simpa using h1.map (Y.presheaf.germ ⊤ y trivial).hom
  exact not_isUnit_zero h3

/-- Sheaves on the small étale site of an empty scheme are all zero. -/
theorem isZero_sheaf_smallEtale_of_isEmpty (Y : Scheme.{u}) [IsEmpty Y]
    (F : Sheaf Y.smallEtaleTopology Ab.{u + 1}) : IsZero F := by
  have hJ : Y.smallEtaleTopology = ⊤ := by
    ext W S
    simp only [GrothendieckTopology.top_covering, iff_true]
    have hW : IsEmpty W.left := ⟨fun w => isEmptyElim (show Y from W.hom.base w)⟩
    have hbot : (⊥ : Sieve W) ∈ Y.smallEtaleTopology W := by
      have := (Scheme.ofArrows_mem_smallEtaleTopology_iff (X := Y) (W := W) (Z := fun i : PEmpty.{1} => W)
        (fun i => isEmptyElim i)).2 (by
          ext w; exact isEmptyElim (show Y from W.hom.base w))
      convert this using 1
      ext V g
      simp only [Sieve.ofArrows, Sieve.bot_apply, false_iff]
      rintro ⟨x, a, b, ⟨i⟩, _⟩
      exact isEmptyElim i
    exact GrothendieckTopology.superset_covering _ bot_le hbot
  exact (Sheaf.isTerminalOfEqTop hJ F).isZero


open Stacks.EtaleCohomology VanishingCycles in
/-- The cohomology groups of an empty scheme vanish. -/
theorem isZero_cohomologyGroup_of_isEmpty (Y : Scheme.{u}) [IsEmpty Y]
    (M : smallEtaleDerivedCategory Y) (i : ℤ) : IsZero (cohomologyGroup Y M i) := by
  have hM : IsZero M := by
    refine IsZero.of_iso ?_ (DerivedCategory.Q.objObjPreimageIso M).symm
    refine Functor.map_isZero _ ?_
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact (isZero_sheaf_smallEtale_of_isEmpty Y _).eq_of_src _ _
  exact Functor.map_isZero _ (Functor.map_isZero _ hM)

open Stacks.EtaleCohomology VanishingCycles in
/-- If `ℓ = 0` in `Ω` (and `ℓ` is invertible on `Y`, as `Y` maps to the `k`-scheme `X`) then `Y`
and `Y''` are empty, and all their cohomology groups vanish. -/
theorem nonempty_cohomologyGroup_pullback_baseChange_of_not_isUnit {X Y Y'' : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) (hℓK : IsUnit (ℓ : k))
    (K : smallEtaleDerivedCategory X) (hK : (ℓ : ℤ) • 𝟙 K = 0) (hK0 : K.IsGE 0)
    {Ω Ω'' : Type u} [Field Ω] [Field Ω''] [IsAlgClosed Ω] [IsAlgClosed Ω''] (a : Ω →+* Ω'')
    (fY : Y ⟶ Spec (CommRingCat.of Ω)) [QuasiCompact fY] [QuasiSeparated fY]
    (p : Y'' ⟶ Y) (fY'' : Y'' ⟶ Spec (CommRingCat.of Ω''))
    (sq : IsPullback p fY'' fY (Spec.map (CommRingCat.ofHom a))) (ι : Y ⟶ X) (i : ℤ) (hℓΩ : ¬ IsUnit (ℓ : Ω)) :
    Nonempty (cohomologyGroup Y'' ((smallEtaleDerivedPullbackAb (p ≫ ι)).obj K) i ≅
      cohomologyGroup Y ((smallEtaleDerivedPullbackAb ι).obj K) i) := by
  have hΩ : (ℓ : Ω) = 0 := by
    by_contra h; exact hℓΩ (IsUnit.mk0 _ h)
  have hY : IsEmpty Y := isEmpty_of_unit_of_zero (ι ≫ g) fY ℓ hℓK hΩ
  have hY'' : IsEmpty Y'' := ⟨fun y => isEmptyElim (p.base y)⟩
  exact ⟨(isZero_cohomologyGroup_of_isEmpty Y'' _ i).iso (isZero_cohomologyGroup_of_isEmpty Y _ i)⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- **Invariance of étale cohomology under extension of algebraically closed base field**
(Stacks 0F0B; SGA 4½ Th. finitude 1.9) in the form needed for vanishing-cycles fibres. -/
theorem nonempty_cohomologyGroup_pullback_baseChange {X Y Y'' : Scheme.{u}}
    (g : X ⟶ Spec (CommRingCat.of k)) (hℓK : IsUnit (ℓ : k))
    (K : smallEtaleDerivedCategory X) (hK : (ℓ : ℤ) • 𝟙 K = 0) (hK0 : K.IsGE 0)
    {Ω Ω'' : Type u} [Field Ω] [Field Ω''] [IsAlgClosed Ω] [IsAlgClosed Ω''] (a : Ω →+* Ω'')
    (fY : Y ⟶ Spec (CommRingCat.of Ω)) [QuasiCompact fY] [QuasiSeparated fY]
    (p : Y'' ⟶ Y) (fY'' : Y'' ⟶ Spec (CommRingCat.of Ω''))
    (sq : IsPullback p fY'' fY (Spec.map (CommRingCat.ofHom a))) (ι : Y ⟶ X) (i : ℤ) :
    Nonempty (cohomologyGroup Y'' ((smallEtaleDerivedPullbackAb (p ≫ ι)).obj K) i ≅
      cohomologyGroup Y ((smallEtaleDerivedPullbackAb ι).obj K) i) := by
  by_cases hℓΩ : IsUnit (ℓ : Ω)
  · exact nonempty_cohomologyGroup_pullback_baseChange_of_isUnit (ℓ := ℓ) g hℓK K hK hK0 a fY p
      fY'' sq ι i hℓΩ
  · exact nonempty_cohomologyGroup_pullback_baseChange_of_not_isUnit (ℓ := ℓ) g hℓK K hK hK0 a fY p
      fY'' sq ι i hℓΩ

open Stacks.EtaleCohomology VanishingCycles in
/-- **Invariance of the cohomology of a vanishing-cycles fibre under extension of the algebraically
closed field, general form** (the same argument as
`cohomologyGroup_vanishingCyclesFibre_comp`): for `f : X ⟶ S` with `X` over a field `k` in which
`ℓ` is invertible, `K ∈ D⁺(X)` killed by `ℓ`, and a morphism `v : t''.source ⟶ t.source` of
geometric points of the strict henselization of `S` with `v ≫ t.hom = t''.hom`, one has
`H^i(F_{t''}, K) ≅ H^i(F_t, K)`.  (`F_{t''} = F_t ×_Ω Ω''`, smooth base change plus continuity,
the fibre being qcqs; Stacks 09YQ, SGA 4½ Th. finitude 1.9.) -/
theorem cohomologyGroup_vanishingCyclesFibre_comp_general {X S : Scheme.{u}} (f : X ⟶ S)
    (B : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S) (x : GeometricPoint X)
    (g : X ⟶ Spec (CommRingCat.of k)) (hℓK : IsUnit (ℓ : k))
    (K : smallEtaleDerivedCategory X) (hK : (ℓ : ℤ) • 𝟙 K = 0) (hK0 : K.IsGE 0)
    (t t'' : GeometricPoint (strictHenselization B S hS (x.map f)))
    (v : t''.source ⟶ t.source) (hv : v ≫ t.hom = t''.hom) (i : ℤ) :
    Nonempty (cohomologyGroup (vanishingCyclesFibre B hX hS f x t'')
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hX hS f x t'')).obj K) i ≅
      cohomologyGroup (vanishingCyclesFibre B hX hS f x t)
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hX hS f x t)).obj K) i) := by
  obtain ⟨a, ha⟩ : ∃ a : t.residueField →+* t''.residueField,
      Spec.map (CommRingCat.ofHom a) = v :=
    ⟨(Spec.preimage v).hom, by simp⟩
  -- the comparison map of the fibres
  let p : vanishingCyclesFibre B hX hS f x t'' ⟶ vanishingCyclesFibre B hX hS f x t :=
    pullback.lift (vanishingCyclesFibreToGeometricPoint B hX hS f x t'' ≫ v)
      (vanishingCyclesFibreToStrictHenselization B hX hS f x t'') (by
        rw [Category.assoc, hv]; exact vanishingCyclesFibre_condition B hX hS f x t'')
  have hp1 : p ≫ vanishingCyclesFibreToGeometricPoint B hX hS f x t =
      vanishingCyclesFibreToGeometricPoint B hX hS f x t'' ≫ v := pullback.lift_fst _ _ _
  have hp2 : p ≫ vanishingCyclesFibreToStrictHenselization B hX hS f x t =
      vanishingCyclesFibreToStrictHenselization B hX hS f x t'' := pullback.lift_snd _ _ _
  have sq : IsPullback p (vanishingCyclesFibreToGeometricPoint B hX hS f x t'')
      (vanishingCyclesFibreToGeometricPoint B hX hS f x t) v := by
    have outer : IsPullback (vanishingCyclesFibreToStrictHenselization B hX hS f x t'')
        (vanishingCyclesFibreToGeometricPoint B hX hS f x t'')
        (strictHenselizationSquareMap B hX hS f x) (v ≫ t.hom) := by
      rw [hv]; exact (IsPullback.of_hasPullback _ _).flip
    have inner : IsPullback (vanishingCyclesFibreToStrictHenselization B hX hS f x t)
        (vanishingCyclesFibreToGeometricPoint B hX hS f x t)
        (strictHenselizationSquareMap B hX hS f x) t.hom :=
      (IsPullback.of_hasPullback _ _).flip
    exact IsPullback.of_right (by rw [hp2]; exact outer) hp1 inner
  have hι : vanishingCyclesFibreToSource B hX hS f x t'' =
      p ≫ vanishingCyclesFibreToSource B hX hS f x t := by
    rw [vanishingCyclesFibreToSource, vanishingCyclesFibreToSource, ← Category.assoc, hp2]
  rw [hι]
  subst ha
  exact nonempty_cohomologyGroup_pullback_baseChange (ℓ := ℓ) g hℓK K hK hK0 a
    (vanishingCyclesFibreToGeometricPoint B hX hS f x t) p
    (vanishingCyclesFibreToGeometricPoint B hX hS f x t'') sq _ i

open Stacks.EtaleCohomology VanishingCycles in
/-- **Invariance of the cohomology of the variety of vanishing cycles under extension of the
algebraically closed field** : if `v : t''.source ⟶ t.source` is a morphism of
spectra of algebraically closed fields with `v ≫ t.hom = t''.hom`, then
`H^i(F_{t''}, j_! L_G) ≅ H^i(F_t, j_! L_G)`.  This needs `ℓ ≠ char k`: for `ℓ = char k`
the invariance fails (Artin–Schreier), hence the hypothesis `[NeZero (ℓ : k)]`.
It is the case `K = j_! L_G` of `cohomologyGroup_vanishingCyclesFibre_comp_general`. -/
theorem cohomologyGroup_vanishingCyclesFibre_comp [IsAlgClosed k] [NeZero (ℓ : k)]
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m : Kummer.MilnorChoice n x)
    (t t'' : GeometricPoint (strictHenselization m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k))))
    (v : t''.source ⟶ t.source) (hv : v ≫ t.hom = t''.hom) (i : ℤ) :
    Nonempty (cohomologyGroup (vanishingCyclesFibre m.B m.hX m.hS (Kummer.pencilMap n k) m.z t'')
        ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z t'')).obj
          (Kummer.extByZeroKummer ℓ hk G)) i ≅
      cohomologyGroup (vanishingCyclesFibre m.B m.hX m.hS (Kummer.pencilMap n k) m.z t)
        ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z t)).obj
          (Kummer.extByZeroKummer ℓ hk G)) i) := by
  have hℓK : IsUnit (ℓ : k) := (NeZero.ne (ℓ : k)).isUnit
  have hK : (ℓ : ℤ) • 𝟙 (Kummer.extByZeroKummer ℓ hk G) = 0 := by
    have h1 : ℓ • 𝟙 ((etaleModuleForgetAb (ZMod ℓ) (Kummer.affSpace n k)).obj
        ((etaleModuleExtensionByZero (ZMod ℓ) (Kummer.openImm G)).obj
          (Kummer.kummerSheaf k ℓ G hk))) = 0 :=
      nsmul_id_forgetZMod_eq_zero ℓ _ _
    have := congrArg (DerivedCategory.singleFunctor _ 0).map h1
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero] at this
    unfold Kummer.extByZeroKummer
    rw [natCast_zsmul]; exact this
  have hK0 : (Kummer.extByZeroKummer ℓ hk G).IsGE 0 := by
    unfold Kummer.extByZeroKummer; infer_instance
  exact cohomologyGroup_vanishingCyclesFibre_comp_general (ℓ := ℓ) (Kummer.pencilMap n k)
    m.B m.hX m.hS m.z (Spec.map (CommRingCat.ofHom (algebraMap k _))) hℓK
    (Kummer.extByZeroKummer ℓ hk G) hK hK0 t t'' v hv i

/-- **Invariance of the Milnor-fibre cohomology under change of geometric point of the strict
henselization of the base** : if two geometric points `t, t'` of the strict henselization
`S^sh` of the base have the same image in `S^sh`, then the cohomologies of the corresponding
varieties of vanishing cycles with coefficients in `j_! L_G` are isomorphic.  (Common algebraically
closed extension `Ω''` of both residue fields; fibre over `Ω''` is the fibre over `Ω` base changed
to `Ω''`; cohomology is invariant under extension of algebraically closed fields by smooth base
change and continuity for the filtered colimit of smooth algebras `Ω''`, the fibre being qcqs.) -/
theorem cohomologyGroup_vanishingCyclesFibre_congr_geometricPoint [IsAlgClosed k] [NeZero (ℓ : k)]
    (hk : ringChar k ≠ 2) {n : ℕ} (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m : Kummer.MilnorChoice n x)
    (t' : GeometricPoint (strictHenselization m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k))))
    (h : t'.hom default = m.t.hom default) (i : ℤ) :
    Nonempty (Kummer.HmilAb ℓ hk G m i ≅
      cohomologyGroup (vanishingCyclesFibre m.B m.hX m.hS (Kummer.pencilMap n k) m.z t')
        ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource m.B m.hX m.hS (Kummer.pencilMap n k) m.z t')).obj
          (Kummer.extByZeroKummer ℓ hk G)) i) := by
  obtain ⟨t'', v, v', hv, hv'⟩ := exists_common_geometricPoint m.t t' h
  obtain ⟨e1⟩ := cohomologyGroup_vanishingCyclesFibre_comp (ℓ := ℓ) hk G m m.t t'' v hv i
  obtain ⟨e2⟩ := cohomologyGroup_vanishingCyclesFibre_comp (ℓ := ℓ) hk G m t' t'' v' hv' i
  exact ⟨e1.symm ≪≫ e2⟩

open Stacks.EtaleCohomology VanishingCycles in
/-- Cohomology of a pulled back complex along an isomorphism `θ : F ≅ F'` of schemes over `Y`
(`θ ≫ ι' = ι`). -/
noncomputable def cohomologyGroupIsoOfIsoOver {F F' Y : Scheme.{u}} (θ : F ≅ F') (ι : F ⟶ Y)
    (ι' : F' ⟶ Y) (h : θ.hom ≫ ι' = ι) (K : smallEtaleDerivedCategory Y) (i : ℤ) :
    cohomologyGroup F ((smallEtaleDerivedPullbackAb ι).obj K) i ≅
      cohomologyGroup F' ((smallEtaleDerivedPullbackAb ι').obj K) i := by
  let e1 : (smallEtaleDerivedPullbackAb ι).obj K ≅
      (smallEtaleDerivedPullbackAb θ.hom).obj ((smallEtaleDerivedPullbackAb ι').obj K) :=
    eqToIso (congrArg (fun m => (smallEtaleDerivedPullbackAb m).obj K) h.symm) ≪≫
      ((smallEtaleDerivedPullbackAbCompIsoQhLift (smallEtalePullbackAbCompIso θ.hom ι')).app K).symm
  have : IsIso (smallEtaleDerivedGlobalSectionsRestriction θ.hom) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction θ.hom
  exact (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    (((smallEtaleDerivedGlobalSections F).mapIso e1) ≪≫
      (asIso ((smallEtaleDerivedGlobalSectionsRestriction θ.hom).app
        ((smallEtaleDerivedPullbackAb ι').obj K))).symm)

open Stacks.EtaleCohomology VanishingCycles in
/-- **Vanishing-cycles fibres are compared along isomorphisms of strict henselizations**: if
`φX, φS` are isomorphisms of the strict henselizations (formed at possibly different sites and
geometric points) commuting with the square maps and `φX` with the maps to `X`, then the cohomology
of `K` on the fibre at `t₂` and on the fibre at `t₂.map φS` agree. -/
theorem nonempty_cohomologyGroup_fibre_iso {X S : Scheme.{u}} (f : X ⟶ S)
    (B₁ B₂ : BigEtaleSite.{u}) (hX₁ : B₁.Contains X) (hS₁ : B₁.Contains S)
    (hX₂ : B₂.Contains X) (hS₂ : B₂.Contains S) (x₁ x₂ : GeometricPoint X)
    (t₂ : GeometricPoint (strictHenselization B₂ S hS₂ (x₂.map f)))
    (t₁ : GeometricPoint (strictHenselization B₁ S hS₁ (x₁.map f)))
    (φX : strictHenselization B₂ X hX₂ x₂ ⟶ strictHenselization B₁ X hX₁ x₁)
    (φS : strictHenselization B₂ S hS₂ (x₂.map f) ⟶ strictHenselization B₁ S hS₁ (x₁.map f))
    [IsIso φX] [IsIso φS]
    (hsq : strictHenselizationSquareMap B₂ hX₂ hS₂ f x₂ ≫ φS =
      φX ≫ strictHenselizationSquareMap B₁ hX₁ hS₁ f x₁)
    (hbase : φX ≫ strictHenselizationToBase B₁ X hX₁ x₁ = strictHenselizationToBase B₂ X hX₂ x₂)
    (ht : t₂.map φS = t₁) (K : smallEtaleDerivedCategory X) (i : ℤ) :
    Nonempty (cohomologyGroup (vanishingCyclesFibre B₂ hX₂ hS₂ f x₂ t₂)
        ((smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B₂ hX₂ hS₂ f x₂ t₂)).obj K) i ≅
      cohomologyGroup (vanishingCyclesFibre B₁ hX₁ hS₁ f x₁ t₁)
        ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource B₁ hX₁ hS₁ f x₁ t₁)).obj K) i) := by
  subst ht
  obtain ⟨θ, hθ, hθs⟩ : ∃ θ : vanishingCyclesFibre B₂ hX₂ hS₂ f x₂ t₂ ⟶
      vanishingCyclesFibre B₁ hX₁ hS₁ f x₁ (t₂.map φS), IsIso θ ∧
      θ ≫ vanishingCyclesFibreToStrictHenselization B₁ hX₁ hS₁ f x₁ (t₂.map φS) =
        vanishingCyclesFibreToStrictHenselization B₂ hX₂ hS₂ f x₂ t₂ ≫ φX := by
    refine ⟨pullback.map _ _ _ _ (𝟙 _) φX φS (by simp) hsq, ?_, ?_⟩
    · exact pullback.map_isIso _ _ _ _ _ _ _ _ _
    · exact pullback.lift_snd _ _ _
  refine ⟨cohomologyGroupIsoOfIsoOver (asIso θ) _ _ ?_ K i⟩
  simp only [vanishingCyclesFibreToSource, asIso_hom]
  rw [← Category.assoc, hθs, Category.assoc, hbase]

/-- **Independence of the geometric generic point** (`LOC-i-a1a`): keeping the big site and
the geometric point `z` fixed, changing the geometric generic point `t` of the strict
henselization of the base (an arbitrary algebraically closed field over the generic point) does not
change `H^i(F_x, j_! L_G)`.  (Compare over a common algebraically closed field `Ω''`; the
cohomology of the fibre is invariant under extension of algebraically closed fields.) -/
theorem hmil_indep_geometricGeneric [IsAlgClosed k] [NeZero (ℓ : k)] (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m : Kummer.MilnorChoice n x) (T' : Scheme.{u}) (η' : T' ⟶ Kummer.affLine k)
    (hη' : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (T' ≅ Spec (.of Ω)) ∧
      ∀ p : T', IsGenericPoint (η' p) (Set.univ : Set (Kummer.affLine k)))
    (t' : GeometricPoint (strictHenselization m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k))))
    (e' : t'.source ≅ T')
    (he' : t'.hom ≫ strictHenselizationToBase m.B (Kummer.affLine k) m.hS
      (m.z.map (Kummer.pencilMap n k)) = e'.hom ≫ η') (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk G m i ≃ₗ[ZMod ℓ]
      Kummer.Hmil ℓ hk G { m with T := T', η := η', hη := hη', t := t', e := e', he := he' } i) := by
  have hgen : ∀ (T : Scheme.{u}) (η : T ⟶ Kummer.affLine k)
      (hη : ∀ p : T, IsGenericPoint (η p) (Set.univ : Set (Kummer.affLine k)))
      (t : GeometricPoint (strictHenselization m.B (Kummer.affLine k) m.hS
        (m.z.map (Kummer.pencilMap n k)))) (e : t.source ≅ T)
      (he : t.hom ≫ strictHenselizationToBase m.B (Kummer.affLine k) m.hS
        (m.z.map (Kummer.pencilMap n k)) = e.hom ≫ η),
      IsGenericPoint (strictHenselizationToBase m.B (Kummer.affLine k) m.hS
        (m.z.map (Kummer.pencilMap n k)) (t.hom default)) (Set.univ : Set (Kummer.affLine k)) := by
    intro T η hη t e he
    have := hη (e.hom default)
    rwa [← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply] at this
  obtain ⟨Ω, _, _, -, hη⟩ := id m.hη
  obtain ⟨Ω', _, _, -, hη''⟩ := id hη'
  have h := strictHenselization_eq_of_generic m _ _
    (hgen m.T m.η hη m.t m.e m.he) (hgen T' η' hη'' t' e' he')
  obtain ⟨e₀⟩ := cohomologyGroup_vanishingCyclesFibre_congr_geometricPoint (ℓ := ℓ) hk G m t'
    h.symm i
  let f : Kummer.Hmil ℓ hk G m i ≃+
      Kummer.Hmil ℓ hk G { m with T := T', η := η', hη := hη', t := t', e := e', he := he' } i :=
    e₀.addCommGroupIsoToAddEquiv
  exact ⟨{ toFun := f
           map_add' := f.map_add
           map_smul' := fun r a => by
             rw [RingHom.id_apply]; exact ZMod.map_smul f.toAddMonoidHom r a
           invFun := f.symm
           left_inv := f.left_inv
           right_inv := f.right_inv }⟩

/-- Mapping a geometric point along `g` and then `h` is the identity when `g ≫ h = 𝟙`. -/
theorem map_map_eq_self {S S' : Scheme.{u}} (t : GeometricPoint S) (g : S ⟶ S') (h : S' ⟶ S)
    (hgh : g ≫ h = 𝟙 S) : (t.map g).map h = t := by
  cases t
  simp only [GeometricPoint.map, Category.assoc, hgh, Category.comp_id]

open Stacks.EtaleCohomology VanishingCycles in
/-- **Strict henselizations at two geometric points over the same point with separably closed
residue field are canonically isomorphic** (compatibly with the maps to `X`, `S` and with the
canonical square): the étale local ring depends on the geometric point only through the
separable closure of the residue field of the underlying point in the residue field of the
geometric point, which is the whole (separably closed) residue field here; the isomorphism is
characterised by lifting against the ind-étale tower. -/
theorem exists_strictHenselization_iso_of_sepClosed {X S : Scheme.{u}} (B : BigEtaleSite.{u})
    (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) (x x' : GeometricPoint X) (p : X)
    (hx : x.LiesOver p) (hx' : x'.LiesOver p) (hp : IsSepClosed (X.residueField p)) :
    ∃ (φX : strictHenselization B X hX x' ≅ strictHenselization B X hX x)
      (φS : strictHenselization B S hS (x'.map f) ≅ strictHenselization B S hS (x.map f)),
      φX.hom ≫ strictHenselizationToBase B X hX x = strictHenselizationToBase B X hX x' ∧
      φS.hom ≫ strictHenselizationToBase B S hS (x.map f) =
        strictHenselizationToBase B S hS (x'.map f) ∧
      strictHenselizationSquareMap B hX hS f x' ≫ φS.hom =
        φX.hom ≫ strictHenselizationSquareMap B hX hS f x :=
  exists_strictHenselization_iso_of_sepClosed' B hX hS f x x' p hx hx' hp

/-- The residue field of the scheme point `closedPt n x` of `𝔸^{n+1}_k` is `k`, hence separably
closed for `k` algebraically closed. -/
theorem isSepClosed_residueField_closedPt [IsAlgClosed k] (n : ℕ) (x : Fin (n + 1) → k) :
    IsSepClosed ((Kummer.affSpace n k).residueField (Kummer.closedPt n x)) := by
  set p : PrimeSpectrum (MvPolynomial (Fin (n + 1)) k) := Kummer.closedPt n x with hp
  have hmax : p.asIdeal.IsMaximal := by
    have : p.asIdeal = RingHom.ker (MvPolynomial.eval x) := rfl
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨MvPolynomial.C a, by simp⟩)
  have e1 : (Kummer.affSpace n k).residueField p ≃+* p.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso (.of (MvPolynomial (Fin (n + 1)) k)) p).commRingCatIsoToRingEquiv
  have e2 : MvPolynomial (Fin (n + 1)) k ⧸ p.asIdeal ≃+* k :=
    RingHom.quotientKerEquivOfSurjective (f := MvPolynomial.eval x)
      (fun a => ⟨MvPolynomial.C a, by simp⟩)
  have e3 : MvPolynomial (Fin (n + 1)) k ⧸ p.asIdeal ≃+* p.asIdeal.ResidueField :=
    RingEquiv.ofBijective _ p.asIdeal.bijective_algebraMap_quotient_residueField
  haveI := IsAlgClosed.of_ringEquiv k _ ((e2.symm.trans e3).trans e1.symm)
  infer_instance

open Stacks.EtaleCohomology VanishingCycles in
/-- **Independence of the big site and of the geometric point over `x`** (`LOC-i-a1b`):
for any two choices `m, m'` at `x`, there is a choice of geometric generic point for the site and
geometric point `(B, z)` of `m'` whose `H^i` is isomorphic to that of `m`.  (The strict
henselizations at `z` for the two sites are canonically isomorphic, `etaleLocalRingEquivStrict
Henselization`; the residue field of `x` is the algebraically closed `k`, so `z, z'` differ by an
isomorphism; transport `t`.) -/
theorem hmil_indep_site [IsAlgClosed k] (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m m' : Kummer.MilnorChoice n x) (i : ℤ) :
    ∃ (T' : Scheme.{u}) (η' : T' ⟶ Kummer.affLine k)
      (hη' : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (T' ≅ Spec (.of Ω)) ∧
        ∀ p : T', IsGenericPoint (η' p) (Set.univ : Set (Kummer.affLine k)))
      (t' : GeometricPoint (strictHenselization m'.B (Kummer.affLine k) m'.hS
        (m'.z.map (Kummer.pencilMap n k))))
      (e' : t'.source ≅ T')
      (he' : t'.hom ≫ strictHenselizationToBase m'.B (Kummer.affLine k) m'.hS
        (m'.z.map (Kummer.pencilMap n k)) = e'.hom ≫ η'),
      Nonempty (Kummer.Hmil ℓ hk G m i ≃ₗ[ZMod ℓ]
        Kummer.Hmil ℓ hk G { m' with T := T', η := η', hη := hη', t := t', e := e', he := he' } i) := by
  classical
  set f := Kummer.pencilMap n k with hf
  -- Step A: change of site, keeping the geometric point `m.z`.
  let sX := strictHenselizationSiteChange m.B m'.B (Kummer.affSpace n k) m.hX m'.hX m.z
  let sS := strictHenselizationSiteChange m.B m'.B (Kummer.affLine k) m.hS m'.hS (m.z.map f)
  haveI : IsIso sX := inferInstance
  haveI : IsIso sS := inferInstance
  let t₁ : GeometricPoint (strictHenselization m'.B (Kummer.affLine k) m'.hS (m.z.map f)) :=
    m.t.map (inv sS)
  have ht₁ : t₁.map sS = m.t := map_map_eq_self m.t _ _ (IsIso.inv_hom_id sS)
  let m₁ : Kummer.MilnorChoice n x :=
    { B := m'.B, hX := m'.hX, hS := m'.hS, T := m.T, η := m.η, hη := m.hη, z := m.z, hz := m.hz,
      t := t₁, e := m.e,
      he := by
        have h1 := strictHenselizationSiteChange_comp m.B m'.B (Kummer.affLine k) m.hS m'.hS
          (m.z.map f)
        have h2 : t₁.hom ≫ strictHenselizationToBase m'.B (Kummer.affLine k) m'.hS (m.z.map f) =
            m.t.hom ≫ strictHenselizationToBase m.B (Kummer.affLine k) m.hS (m.z.map f) := by
          rw [← h1]
          show (m.t.hom ≫ inv sS) ≫ sS ≫ _ = _
          simp
        rw [h2]; exact m.he }
  have stepA : Nonempty (Kummer.HmilAb ℓ hk G m i ≅ Kummer.HmilAb ℓ hk G m₁ i) := by
    obtain ⟨e⟩ := nonempty_cohomologyGroup_fibre_iso f m.B m'.B m.hX m.hS m'.hX m'.hS m.z m.z
      t₁ m.t sX sS (Pencil.strictHenselizationSquareMap_siteChange f m.z m.B m'.B m.hX m.hS m'.hX m'.hS)
      (strictHenselizationSiteChange_comp m.B m'.B (Kummer.affSpace n k) m.hX m'.hX m.z) ht₁
      (Kummer.extByZeroKummer ℓ hk G) i
    exact ⟨e.symm⟩
  -- Step B: change of geometric point over `x`.
  have hz1 : m.z.LiesOver (Kummer.closedPt n x) := by
    have h := Set.mem_range_self (f := m.z.hom) default
    rw [m.hz] at h; exact h
  have hz2 : m'.z.LiesOver (Kummer.closedPt n x) := by
    have h := Set.mem_range_self (f := m'.z.hom) default
    rw [m'.hz] at h; exact h
  obtain ⟨φX, φS, hbX, hbS, hsq⟩ := exists_strictHenselization_iso_of_sepClosed m'.B m'.hX m'.hS f
    m.z m'.z (Kummer.closedPt n x) hz1 hz2 (isSepClosed_residueField_closedPt n x)
  let t'' : GeometricPoint (strictHenselization m'.B (Kummer.affLine k) m'.hS (m'.z.map f)) :=
    t₁.map φS.inv
  have ht'' : t''.map φS.hom = t₁ := map_map_eq_self t₁ _ _ φS.inv_hom_id
  have he'' : t''.hom ≫ strictHenselizationToBase m'.B (Kummer.affLine k) m'.hS (m'.z.map f) =
      m.e.hom ≫ m.η := by
    have h : φS.inv ≫ strictHenselizationToBase m'.B (Kummer.affLine k) m'.hS (m'.z.map f) =
        strictHenselizationToBase m'.B (Kummer.affLine k) m'.hS (m.z.map f) := by
      rw [← hbS]; simp
    show (t₁.hom ≫ φS.inv) ≫ _ = _
    rw [Category.assoc, h]; exact m₁.he
  refine ⟨m.T, m.η, m.hη, t'', m.e, he'', ?_⟩
  let m₂ : Kummer.MilnorChoice n x :=
    { m' with T := m.T, η := m.η, hη := m.hη, t := t'', e := m.e, he := he'' }
  have stepB : Nonempty (Kummer.HmilAb ℓ hk G m₁ i ≅ Kummer.HmilAb ℓ hk G m₂ i) := by
    obtain ⟨e⟩ := nonempty_cohomologyGroup_fibre_iso f m'.B m'.B m'.hX m'.hS m'.hX m'.hS m.z m'.z
      t'' t₁ φX.hom φS.hom hsq hbX ht'' (Kummer.extByZeroKummer ℓ hk G) i
    exact ⟨e.symm⟩
  obtain ⟨a⟩ := stepA
  obtain ⟨b⟩ := stepB
  let e₂ := (a ≪≫ b).addCommGroupIsoToAddEquiv
  exact ⟨LinearEquiv.ofBijective (e₂.toAddMonoidHom.toZModLinearMap ℓ) e₂.bijective⟩

/-- **Independence of the Milnor-fibre cohomology of the choices** (`MilnorChoice`): two choices
at the same point `x` give isomorphic `H^i(F_x, j_! L_G)`.  (Both Milnor fibres are the geometric
fibres of the same pencil at geometric points over `x`; they are compared through a common big
site/strict henselization, SGA 4½.)  Proved from `hmil_indep_site` and
`hmil_indep_geometricGeneric`. -/
theorem hmil_indep [IsAlgClosed k] [NeZero (ℓ : k)] (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m m' : Kummer.MilnorChoice n x) (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk G m i ≃ₗ[ZMod ℓ] Kummer.Hmil ℓ hk G m' i) := by
  obtain ⟨T', η', hη', t', e', he', ⟨e₁⟩⟩ := hmil_indep_site (ℓ := ℓ) hk G m m' i
  obtain ⟨e₂⟩ := hmil_indep_geometricGeneric (ℓ := ℓ) hk G m' T' η' hη' t' e' he' i
  exact ⟨e₁.trans e₂.symm⟩

/-- Independence of the Milnor fibre cohomology of the choice of geometric points
(`MilnorChoice`), at a fixed point `x`. -/
theorem hmil_choice_indep [IsAlgClosed k] [NeZero (ℓ : k)] (hk : ringChar k ≠ 2) {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) k) {x : Fin (n + 1) → k}
    (m m' : Kummer.MilnorChoice n x) (i : ℤ) :
    Nonempty (Kummer.Hmil ℓ hk G m i ≃ₗ[ZMod ℓ] Kummer.Hmil ℓ hk G m' i) := by
  exact hmil_indep (ℓ := ℓ) hk G m m' i


end LocalModel
end ChowlaDraft
