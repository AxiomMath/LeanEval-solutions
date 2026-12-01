module

public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.DerivedGlobalSectionsAdditive
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionUnboundedDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.DerivedProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ReducedExtensionByZeroStatements
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.SepClosedRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.StrictHenselizationBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.AffineBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleSiteComparison
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.SectionsPiStalk

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The specialization long exact sequence

Skeleton for the node `VC` of `BLUEPRINT-SS21.md` (SGA 7 XIII 2.1; Stacks Tags 0GJU, 0GJW).

Setup (`SpecializationSetup`): `f : X ⟶ S` proper, `S` the spectrum of a strictly henselian DVR,
`η : T ⟶ S` a geometric generic point, `ι : Z ⟶ X` the inclusion of the special fibre `X_s`.

* (c) `RΓ(X_s, RΨ K) ≅ RΓ(X_η̄, K)` (proper base change over the henselian base + Leray for `j̄`);
* (d) the distinguished triangle `RΓ(X_s, K) → RΓ(X_η̄, K) → RΓ(X_s, RΦ K) →`;
* the consequence: if `f` is locally acyclic rel. `K` away from a finite `C ⊂ X_s` and `K_x = 0`
  for `x ∈ C`, a long exact sequence
  `… → H^i(X_s,K) → H^i(X_η̄,K) → ∏_{x∈C} H^i(F_x,K) → H^{i+1}(X_s,K) → …`;
* the dimension corollary (proved here, purely algebraic): `LongExactAb.finrank_le_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace VanishingCycles

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-! ### Algebra: the long exact sequence and its dimension consequences -/

section Algebra

/-- A long exact sequence `… → A i → B i → D i → A (i+1) → …` of abelian groups, in the shape
`H^i(X_s) → H^i(X_η̄) → ⊕ H^i(F_x) → H^{i+1}(X_s)`. -/
structure LongExactAb (A B D : ℤ → Type*) [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (D i)] where
  a : ∀ i, A i →+ B i
  b : ∀ i, B i →+ D i
  d : ∀ i, D i →+ A (i + 1)
  exact_ab : ∀ i, Function.Exact (a i) (b i)
  exact_bd : ∀ i, Function.Exact (b i) (d i)
  exact_da : ∀ i, Function.Exact (d i) (a (i + 1))

variable {A B D : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, AddCommGroup (D i)]

/-- Linear-algebra core: in an exact sequence `A' → B → D` of vector spaces, with `A'`, `D`
finite dimensional, `dim B ≤ dim A' + dim D`. -/
theorem finrank_le_of_exact {k : Type*} [Field k] {A' B' D' : Type*} [AddCommGroup A']
    [AddCommGroup B'] [AddCommGroup D'] [Module k A'] [Module k B'] [Module k D']
    (f : A' →ₗ[k] B') (g : B' →ₗ[k] D') (h : Function.Exact f g)
    [FiniteDimensional k A'] [FiniteDimensional k D'] :
    FiniteDimensional k B' ∧ Module.finrank k B' ≤ Module.finrank k A' + Module.finrank k D' := by
  have h' : Function.Exact f g.rangeRestrict := by
    rw [LinearMap.exact_iff] at h ⊢
    rw [LinearMap.ker_rangeRestrict, h]
  have hB : FiniteDimensional k B' :=
    Module.Finite.of_exact h' (LinearMap.surjective_rangeRestrict g)
  refine ⟨hB, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : Module.finrank k (LinearMap.range g) ≤ Module.finrank k D' := Submodule.finrank_le _
  have h3 : Module.finrank k (LinearMap.ker g) ≤ Module.finrank k A' := by
    rw [LinearMap.exact_iff.1 h]
    exact LinearMap.finrank_range_le f
  omega

/-- The additive-group version for `ℓ`-torsion groups (all `ZMod ℓ`-module structures are
compatible with every additive map). -/
theorem finrank_le_of_exact_addMonoidHom (ℓ : ℕ) [Fact ℓ.Prime] {P Q R : Type*} [AddCommGroup P]
    [AddCommGroup Q] [AddCommGroup R] [Module (ZMod ℓ) P] [Module (ZMod ℓ) Q]
    [Module (ZMod ℓ) R] (f : P →+ Q) (g : Q →+ R) (h : Function.Exact f g)
    [FiniteDimensional (ZMod ℓ) P] [FiniteDimensional (ZMod ℓ) R] :
    FiniteDimensional (ZMod ℓ) Q ∧
      Module.finrank (ZMod ℓ) Q ≤ Module.finrank (ZMod ℓ) P + Module.finrank (ZMod ℓ) R :=
  finrank_le_of_exact (f.toZModLinearMap ℓ) (g.toZModLinearMap ℓ) h

variable (ℓ : ℕ) [Fact ℓ.Prime] [∀ i, Module (ZMod ℓ) (A i)] [∀ i, Module (ZMod ℓ) (B i)]
  [∀ i, Module (ZMod ℓ) (D i)]

namespace LongExactAb

variable {ℓ} (L : LongExactAb A B D)

include L

/-- **Dimension corollary, first inequality**:
`dim H^i(X_η̄) ≤ dim H^i(X_s) + dim ⊕_x H^i(F_x)`. -/
theorem finrank_B_le (i : ℤ) [FiniteDimensional (ZMod ℓ) (A i)]
    [FiniteDimensional (ZMod ℓ) (D i)] :
    FiniteDimensional (ZMod ℓ) (B i) ∧
      Module.finrank (ZMod ℓ) (B i) ≤ Module.finrank (ZMod ℓ) (A i) +
        Module.finrank (ZMod ℓ) (D i) :=
  finrank_le_of_exact_addMonoidHom ℓ (L.a i) (L.b i) (L.exact_ab i)

/-- **Dimension corollary, second inequality**:
`dim ⊕_x H^i(F_x) ≤ dim H^i(X_η̄) + dim H^{i+1}(X_s)`. -/
theorem finrank_D_le (i : ℤ) [FiniteDimensional (ZMod ℓ) (B i)]
    [FiniteDimensional (ZMod ℓ) (A (i + 1))] :
    FiniteDimensional (ZMod ℓ) (D i) ∧
      Module.finrank (ZMod ℓ) (D i) ≤ Module.finrank (ZMod ℓ) (B i) +
        Module.finrank (ZMod ℓ) (A (i + 1)) :=
  finrank_le_of_exact_addMonoidHom ℓ (L.b i) (L.d i) (L.exact_bd i)

/-- **Dimension corollary, third inequality** (the one used for `H^{i+1}(X_s)`):
`dim H^{i+1}(X_s) ≤ dim ⊕_x H^i(F_x) + dim H^{i+1}(X_η̄)`. -/
theorem finrank_A_succ_le (i : ℤ) [FiniteDimensional (ZMod ℓ) (D i)]
    [FiniteDimensional (ZMod ℓ) (B (i + 1))] :
    FiniteDimensional (ZMod ℓ) (A (i + 1)) ∧
      Module.finrank (ZMod ℓ) (A (i + 1)) ≤ Module.finrank (ZMod ℓ) (D i) +
        Module.finrank (ZMod ℓ) (B (i + 1)) :=
  finrank_le_of_exact_addMonoidHom ℓ (L.d i) (L.a (i + 1)) (L.exact_da i)

end LongExactAb

end Algebra


/-! ### Geometry -/

section Geometry

variable {X S T Z : Scheme.{u}}

/-- The setting of the specialization sequence: `S` is the spectrum of a strictly henselian DVR,
`η : T ⟶ S` a geometric generic point (`T = Spec Ω`, `Ω` algebraically closed, mapping to the
generic point), `ι : Z ⟶ X` the inclusion of the special fibre `X_s = X ×_S s`. -/
structure SpecializationSetup (f : X ⟶ S) (η : T ⟶ S) (ι : Z ⟶ X) : Prop where
  trait : ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : HenselianLocalRing R) (_ : IsSepClosed (IsLocalRing.ResidueField R)),
    Nonempty (S ≅ Spec R)
  generic : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (T ≅ Spec (.of Ω)) ∧
    ∀ p : T, IsGenericPoint (η p) (Set.univ : Set S)
  special : ∃ (k : Type u) (_ : Field k) (s : Spec (.of k) ⟶ S), IsClosedImmersion s ∧
    ∃ e : Z ≅ pullback f s, e.hom ≫ pullback.fst f s = ι

/-- `H^i(X, M) = H^i RΓ(X, M)`, an abelian group (cohomology of the small étale site). -/
noncomputable abbrev cohomologyGroup (Y : Scheme.{u}) (M : smallEtaleDerivedCategory Y) (i : ℤ) :
    Ab.{u + 1} :=
  (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj ((smallEtaleDerivedGlobalSections Y).obj M)

variable (f : X ⟶ S) (η : T ⟶ S) (ι : Z ⟶ X)

/-- A derived object killed by a positive integer has torsion cohomology sheaves. -/
theorem torsionCohomologyProperty_of_zsmul_id_eq_zero (Y : Scheme.{u})
    (M : smallEtaleDerivedCategory Y) (ℓ : ℕ) (hℓ : 0 < ℓ) (hM : (ℓ : ℤ) • 𝟙 M = 0) :
    Stacks.Torsion.torsionCohomologyProperty.{u + 1} Y.smallEtaleTopology M := fun i =>
  Stacks.Torsion.torsionSheafProperty_of_nsmul_id_eq_zero hℓ (by
    have hmap := congrArg (fun φ => (DerivedCategory.homologyFunctor _ i).map φ) hM
    simpa [Functor.map_zsmul, Functor.map_id] using hmap)

/-- The residue field data of the trait. If `φ : R → k` is a surjection onto a field from a local ring
with separably closed residue field, then `k` is separably closed and `φ` has kernel the maximal
ideal. -/
theorem isSepClosed_of_surjective {R k : Type u} [CommRing R] [IsLocalRing R] [Field k]
    [IsSepClosed (IsLocalRing.ResidueField R)] (φ : R →+* k) (hφ : Function.Surjective φ) :
    RingHom.ker φ = IsLocalRing.maximalIdeal R ∧ IsSepClosed k := by
  have hm : RingHom.ker φ = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hφ)
  refine ⟨hm, ?_⟩
  let e : IsLocalRing.ResidueField R ≃+* k :=
    (Ideal.quotEquivOfEq hm.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  exact IsSepClosed.of_ringEquiv e.symm

/-- **Proper base change step of (c)** (Stacks 0DDE over the strictly henselian trait `S`), for
bounded below `K` with torsion cohomology sheaves:
restriction `RΓ(X, M) ⟶ RΓ(X_s, ι⁻¹M)` is an isomorphism for `M = Rj̄_* j̄⁻¹ K`.
The geometric point used is the separably closed residue field `k` itself (see
`ChowlaDraft.VanishingCycles.isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange`). -/
theorem isIso_globalSectionsRestriction_nearbyCyclesAll_of_isGE [IsProper f]
    (h : SpecializationSetup f η ι) (K : smallEtaleDerivedCategory X) (m : ℤ) (hKm : K.IsGE m)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} X.smallEtaleTopology K) :
    IsIso ((smallEtaleDerivedGlobalSectionsRestriction ι).app ((nearbyCyclesAll f η).obj K)) := by
  obtain ⟨R, hD, hDVR, hH, hSC, ⟨e⟩⟩ := h.trait
  obtain ⟨Ω, hΩ, hΩc, ⟨eT⟩, hgen⟩ := h.generic
  obtain ⟨k, hk, s, hs, e', he'⟩ := h.special
  haveI : StrictlyHenselianLocalRing R := { toHenselianLocalRing := hH, toIsSepClosed := hSC }
  -- the closed point of the trait
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ e.hom)
  haveI : IsClosedImmersion (Spec.map φ) := by rw [hφ]; infer_instance
  have hφs : Function.Surjective φ.hom := by
    have h1 := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
    have h2 := Scheme.ΓSpecIso_naturality φ
    have h3 : φ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
      rw [Scheme.ΓSpecIso_naturality]; simp
    rw [h3]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso _).2.comp (h1.comp
      (ConcreteCategory.bijective_of_isIso _).2)
  obtain ⟨hker, hk'⟩ := isSepClosed_of_surjective φ.hom hφs
  have hx : (Spec.map φ) (default : Spec (.of k)) = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    show (RingHom.ker φ.hom) = _
    exact hker
  let p : X ⟶ Spec R := f ≫ e.hom
  haveI : IsIso e.hom := inferInstance
  haveI : IsProper p := inferInstance
  have hp : Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{u, 0} p :=
    Stacks.EtaleCohomology.cohomologyCommutesWithBaseChange_of_isProper p
  have sq1 : IsPullback (pullback.fst f s) (pullback.snd f s) f s := IsPullback.of_hasPullback f s
  have sq2 : IsPullback (𝟙 X) f p e.hom := IsPullback.of_horiz_isIso ⟨by simp [p]⟩
  have sq3 := sq1.paste_horiz sq2
  rw [Category.comp_id] at sq3
  have sq : IsPullback ι (e'.hom ≫ pullback.snd f s) p (Spec.map φ) := by
    rw [hφ]
    refine IsPullback.of_iso sq3 e'.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [← he']
  haveI : IsAffine T := IsAffine.of_isIso eT.hom
  haveI : IsAffine S := IsAffine.of_isIso e.hom
  have h1 : ((smallEtalePullbackAb (genericFibreToSource f η)).mapDerivedCategory.obj K).IsGE m :=
    (smallEtalePullbackAb (genericFibreToSource f η)).isGE_obj_mapDerivedCategory K m hKm
  have hM : ((nearbyCyclesAll f η).obj K).IsGE m :=
    Stacks.DerivedFunctor.isGE_totalRightDerived_obj
      (smallEtalePushforwardAb (genericFibreToSource f η)) _ m
  haveI : QuasiCompact (genericFibreToSource f η) := quasiCompact_pullback_fst_of_isAffine f η
  haveI : QuasiSeparated (genericFibreToSource f η) := quasiSeparated_pullback_fst_of_isAffine f η
  have hMt := torsionCohomologyProperty_smallEtaleDerivedPushforwardAb (genericFibreToSource f η) _ m
    h1 (torsionCohomologyProperty_smallEtaleDerivedPullbackAb _ K hKt)
  exact isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange
    (Spec.map φ) hx p ι _ hp sq _ m hM hMt

/-- **Proper base change step of (c)** (Stacks 0DDE over the strictly henselian trait `S`):
restriction `RΓ(X, M) ⟶ RΓ(X_s, ι⁻¹M)` is an isomorphism for `M = Rj̄_* j̄⁻¹ K`, `K` bounded below
and killed by a positive integer `ℓ`.

(Two hypotheses were added to the original skeleton statement: `0 < ℓ` — for `ℓ = 0` the
hypothesis `ℓ • 𝟙 K = 0` is void and proper base change fails for non-torsion coefficients — and
bounded-belowness of `K`; the unbounded case is the separate task for Stacks Tag 0F0C-style
finite cohomological dimension.) -/
theorem isIso_globalSectionsRestriction_nearbyCyclesAll [IsProper f]
    (h : SpecializationSetup f η ι) (K : smallEtaleDerivedCategory X) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hK : (ℓ : ℤ) • 𝟙 K = 0) (m : ℤ) (hKm : K.IsGE m) :
    IsIso ((smallEtaleDerivedGlobalSectionsRestriction ι).app ((nearbyCyclesAll f η).obj K)) :=
  isIso_globalSectionsRestriction_nearbyCyclesAll_of_isGE f η ι h K m hKm
    (torsionCohomologyProperty_of_zsmul_id_eq_zero X K ℓ hℓ hK)

/-- **(c) `RΓ(X_s, RΨ K) ≅ RΓ(X_η̄, K)`** (SGA 7 XIII 2.1.7 / SGA 4½ Th. finitude 2.?).
Proof: proper base change `RΓ(X_s, i⁻¹ M) = RΓ(X, M)` for `M = Rj̄_* j̄⁻¹ K` over the strictly
henselian `S` (Stacks `isIso_etaleModuleDerivedBaseChange_of_isProper`, 0DDE; the
`StrictlyHenselianFibreSections` files), then Leray `RΓ(X, Rj̄_* N) = RΓ(X_η̄, N)`
(`smallEtaleDerivedPushforwardGlobalSectionsIso`). -/
theorem exists_iso_globalSections_nearbyCycles [IsProper f] (h : SpecializationSetup f η ι)
    (K : smallEtaleDerivedCategory X) (ℓ : ℕ) (hℓ : 0 < ℓ) (hK : (ℓ : ℤ) • 𝟙 K = 0) (m : ℤ)
    (hKm : K.IsGE m) :
    Nonempty ((smallEtaleDerivedGlobalSections Z).obj (nearbyCycles f η ι K) ≅
      (smallEtaleDerivedGlobalSections (genericFibre f η)).obj
        ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K)) := by
  haveI := isIso_globalSectionsRestriction_nearbyCyclesAll f η ι h K ℓ hℓ hK m hKm
  exact ⟨(asIso ((smallEtaleDerivedGlobalSectionsRestriction ι).app
      ((nearbyCyclesAll f η).obj K))).symm ≪≫
    (smallEtaleDerivedPushforwardGlobalSectionsIso (genericFibreToSource f η)).app
      ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K)⟩

/-- **(d) the specialization triangle**
`RΓ(X_s, K) → RΓ(X_η̄, K) → RΓ(X_s, RΦ K) →`, where the first map is `RΓ(X_s, sp)` followed by
the iso of (c).  Proof: `RΓ(X_s, -)` applied to the triangle `K|_Z → RΨ K → RΦ K →`,
(`RΓ(Z, -)` is a triangulated functor), and (c). -/
theorem exists_distinguished_triangle_specialization [IsProper f] (h : SpecializationSetup f η ι)
    (K : smallEtaleDerivedCategory X) (ℓ : ℕ) (hℓ : 0 < ℓ) (hK : (ℓ : ℤ) • 𝟙 K = 0) (m : ℤ)
    (hKm : K.IsGE m) :
    ∃ (e : (smallEtaleDerivedGlobalSections Z).obj (nearbyCycles f η ι K) ≅
        (smallEtaleDerivedGlobalSections (genericFibre f η)).obj
          ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K))
      (g : (smallEtaleDerivedGlobalSections (genericFibre f η)).obj
          ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K) ⟶
        (smallEtaleDerivedGlobalSections Z).obj (vanishingCycles f η ι K))
      (δ : (smallEtaleDerivedGlobalSections Z).obj (vanishingCycles f η ι K) ⟶
        ((smallEtaleDerivedGlobalSections Z).obj ((smallEtaleDerivedPullbackAb ι).obj K))⟦(1 : ℤ)⟧),
      Triangle.mk ((smallEtaleDerivedGlobalSections Z).map (nearbyCyclesSpecialization f η ι K) ≫
          e.hom) g δ ∈ distTriang (DerivedCategory Ab.{u + 1}) := by
  obtain ⟨e⟩ := exists_iso_globalSections_nearbyCycles f η ι h K ℓ hℓ hK m hKm
  obtain ⟨gT, δT, hT⟩ := (distinguished_cocone_triangle
    (nearbyCyclesSpecialization f η ι K)).choose_spec
  haveI := isGrothendieckAbelian_sheaf_smallEtale_objectUniverse Z
  have : (smallEtaleDerivedGlobalSections Z).IsTriangulated :=
    Stacks.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
      (Stacks.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) _ (smallEtaleDerivedGlobalSections Z)
      (smallEtaleDerivedGlobalSectionsUnit Z)
  have h1 := (smallEtaleDerivedGlobalSections Z).map_distinguished _ hT
  refine ⟨e, e.inv ≫ (smallEtaleDerivedGlobalSections Z).map gT,
    (smallEtaleDerivedGlobalSections Z).map δT ≫
      ((smallEtaleDerivedGlobalSections Z).commShiftIso (1 : ℤ)).hom.app _, ?_⟩
  refine isomorphic_distinguished _ h1 _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_
  · simp [Functor.mapTriangle]
  · exact Category.comp_id _
  · simp [Functor.mapTriangle]
    exact (Category.id_comp (obj := DerivedCategory Ab.{u + 1}) _).symm
  

/-- The long exact cohomology sequence of a distinguished triangle in `D(Ab)`, with the third
term identified (additively) with `D i`, in the shape of `LongExactAb`. -/
theorem nonempty_longExactAb_of_distTriang (T : Triangle (DerivedCategory Ab.{u + 1}))
    (hT : T ∈ distTriang _) {D : ℤ → Type*} [∀ i, AddCommGroup (D i)]
    (e : ∀ i, (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj T.obj₃ ≃+ D i) :
    Nonempty (LongExactAb
      (fun i => (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj T.obj₁)
      (fun i => (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj T.obj₂) D) := by
  refine ⟨{
    a := fun i => ((DerivedCategory.homologyFunctor Ab.{u + 1} i).map T.mor₁).hom
    b := fun i => (e i).toAddMonoidHom.comp
      ((DerivedCategory.homologyFunctor Ab.{u + 1} i).map T.mor₂).hom
    d := fun i => ((DerivedCategory.HomologySequence.δ T i (i + 1)).hom).comp
      (e i).symm.toAddMonoidHom
    exact_ab := fun i => ?_
    exact_bd := fun i => ?_
    exact_da := fun i => ?_ }⟩
  · have := (ShortComplex.ab_exact_iff_function_exact _).1
      (DerivedCategory.HomologySequence.exact₂ T hT i)
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [← map_zero (e i), (e i).injective.eq_iff]
    exact this y
  · have := (ShortComplex.ab_exact_iff_function_exact _).1
      (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) rfl)
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [this ((e i).symm y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [← hx]; simp⟩
  · have := (ShortComplex.ab_exact_iff_function_exact _).1
      (DerivedCategory.HomologySequence.exact₁ T hT i (i + 1) rfl)
    intro y
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [this y]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(e i) x, by simpa using hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨(e i).symm x, hx⟩

/-- Data selecting the Milnor fibre at a point `c` of the special fibre: a geometric point `z` of
`Z` over `c` and a geometric point `t` of the strict henselization of `S` at `f(ι z)` mapping
to `η` (so that (a) applies). -/
structure MilnorFibreData (B : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S)
    (c : Z) where
  z : GeometricPoint Z
  hz : Set.range z.hom = {c}
  t : GeometricPoint (strictHenselization B S hS ((z.map ι).map f))
  e : t.source ≅ T
  he : t.hom ≫ strictHenselizationToBase B S hS ((z.map ι).map f) = e.hom ≫ η

/-- The Milnor fibre `F_c` attached to `MilnorFibreData`. -/
noncomputable abbrev MilnorFibreData.fibre {B : BigEtaleSite.{u}} {hX : B.Contains X}
    {hS : B.Contains S} {c : Z} (m : MilnorFibreData (f := f) (η := η) ι B hX hS c) : Scheme.{u} :=
  vanishingCyclesFibre B hX hS f (m.z.map ι) m.t

/-- `K` restricted to the Milnor fibre `F_c`. -/
noncomputable abbrev MilnorFibreData.restrict {B : BigEtaleSite.{u}} {hX : B.Contains X}
    {hS : B.Contains S} {c : Z} (m : MilnorFibreData (f := f) (η := η) ι B hX hS c)
    (K : smallEtaleDerivedCategory X) : smallEtaleDerivedCategory m.fibre :=
  (smallEtaleDerivedPullbackAb (vanishingCyclesFibreToSource B hX hS f (m.z.map ι) m.t)).obj K

/-- The cohomology groups of an `ℓ`-torsion object are `ℓ`-torsion. -/
theorem nsmul_eq_zero_cohomologyGroup (Y : Scheme.{u}) (M : smallEtaleDerivedCategory Y) (ℓ : ℕ)
    (hM : (ℓ : ℤ) • 𝟙 M = 0) (i : ℤ) (x : cohomologyGroup Y M i) : ℓ • x = 0 := by
  have h0 : (ℓ : ℤ) • 𝟙 (cohomologyGroup Y M i) = 0 := by
    have hmap : (DerivedCategory.homologyFunctor Ab.{u + 1} i).map
        ((smallEtaleDerivedGlobalSections Y).map ((ℓ : ℤ) • 𝟙 M)) = 0 := by
      rw [hM, Functor.map_zero, Functor.map_zero]
    rw [Functor.map_zsmul, Functor.map_zsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hmap
    exact hmap
  have := congrArg (fun φ => AddCommGrpCat.Hom.hom φ x) h0
  simpa using this

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The special fibre `Z` of a proper `f` over the strictly henselian trait is proper over a
separably closed field `k`: `Z → Spec k` is locally of finite type and quasi-compact. -/
theorem exists_sepClosed_locallyOfFiniteType_quasiCompact [IsProper f]
    (h : SpecializationSetup f η ι) :
    ∃ (k : Type u) (_ : Field k) (_ : IsSepClosed k) (g : Z ⟶ Spec (.of k)),
      LocallyOfFiniteType g ∧ QuasiCompact g := by
  obtain ⟨R, hD, hDVR, hH, hSC, ⟨e⟩⟩ := h.trait
  obtain ⟨k, hk, s, hs, e', he'⟩ := h.special
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (s ≫ e.hom)
  haveI : IsClosedImmersion (Spec.map φ) := by rw [hφ]; infer_instance
  have hφs : Function.Surjective φ.hom := by
    have h1 := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)).2
    have h3 : φ = (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom := by
      rw [Scheme.ΓSpecIso_naturality]; simp
    rw [h3]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso _).2.comp (h1.comp
      (ConcreteCategory.bijective_of_isIso _).2)
  haveI : IsSepClosed (IsLocalRing.ResidueField R) := hSC
  obtain ⟨-, hk'⟩ := isSepClosed_of_surjective φ.hom hφs
  have hfL : LocallyOfFiniteType f := IsProper.toLocallyOfFiniteType
  have hfU : UniversallyClosed f := IsProper.toUniversallyClosed
  have hfQ : QuasiCompact f := ⟨fun _ _ hU => f.isProperMap.isCompact_preimage hU⟩
  haveI : LocallyOfFiniteType (pullback.snd f s) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback f s) hfL
  haveI : QuasiCompact (pullback.snd f s) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback f s) hfQ
  haveI : LocallyOfFiniteType e'.hom := inferInstance
  haveI : QuasiCompact e'.hom := inferInstance
  exact ⟨k, hk, hk', e'.hom ≫ pullback.snd f s, inferInstance, inferInstance⟩

/-- In a Jacobson situation, a non-closed point `v` has closed specializations whose images avoid
any given finite set `C`, as long as `f v` is not closed. -/
theorem exists_isClosed_mem_closure_image_not_mem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [JacobsonSpace Y] [JacobsonSpace X] (C : Set Y) (hC : C.Finite)
    (v : X) (hv : ¬ IsClosed ({f v} : Set Y)) :
    ∃ u' : X, u' ∈ closure {v} ∧ IsClosed ({u'} : Set X) ∧ f u' ∉ C := by
  classical
  set Cc : Set Y := {x | x ∈ C ∧ IsClosed ({x} : Set Y)} with hCc
  have hCcfin : Cc.Finite := hC.subset (fun x hx => hx.1)
  have hCcclosed : IsClosed Cc := by
    have := hCcfin.isClosed_biUnion (f := fun x : Y => ({x} : Set Y)) (fun x hx => hx.2)
    rwa [Set.biUnion_of_singleton] at this
  have hOopen : IsOpen (f ⁻¹' Cc)ᶜ := (hCcclosed.preimage f.continuous).isOpen_compl
  have hvO : v ∈ (f ⁻¹' Cc)ᶜ := fun h => hv h.2
  obtain ⟨u', ⟨hu'cl, hu'O⟩, hu'closed⟩ := nonempty_inter_closedPoints
    (Z := closure {v} ∩ (f ⁻¹' Cc)ᶜ) ⟨v, subset_closure rfl, hvO⟩
    (isClosed_closure.isLocallyClosed.inter hOopen.isLocallyClosed)
  refine ⟨u', hu'cl, hu'closed, fun hmem => hu'O ⟨hmem, ?_⟩⟩
  exact Scheme.Hom.closePoints_subset_preimage_closedPoints f hu'closed

/-- A sheaf whose stalks vanish off a finite set `C` of points of a scheme locally of finite type
over a field has vanishing stalks at all non-closed points, including the non-closed points of
`C` (Jacobson: a section of the sheaf near a non-closed `c ∈ C` vanishes at a closed
specialization outside `C`, hence on an étale neighbourhood of it, hence at `c`). -/
theorem isZero_stalk_of_not_isClosed_of_isZero_stalk_off
    {k : Type u} [Field k] (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (F : Sheaf Z.smallEtaleTopology Ab.{u + 1}) (C : Set Z) (hC : C.Finite)
    (hF : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsZero ((smallEtaleStalkAb z.hom).obj F))
    (z : GeometricPoint Z) (hz : ¬ IsClosed (Set.range z.hom)) :
    IsZero ((smallEtaleStalkAb z.hom).obj F) := by
  classical
  have hJZ : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace g
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  suffices H : ∀ x : (smallEtaleStalkAb z.hom).obj F, x = 0 from (H a).trans (H b).symm
  intro x
  haveI : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{u + 1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} (forget Ab.{u + 1})
  obtain ⟨U, u, s, rfl⟩ := (Scheme.pointSmallEtale z.hom).toPresheafFiber_jointly_surjective x
  set c0 : Z := z.hom default with hc0
  have hrange : Set.range z.hom = {c0} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a default], fun h => ⟨default, h.symm⟩⟩
  have hc0nc : ¬ IsClosed ({c0} : Set Z) := hrange ▸ hz
  set ul : Spec (.of z.residueField) ⟶ U.left :=
    (show Over.mk z.hom ⟶ (Scheme.Etale.forget Z).obj U from u).left with hul
  have hulU : ul ≫ (U.left ↘ Z) = z.hom := by
    have := Over.w (show Over.mk z.hom ⟶ (Scheme.Etale.forget Z).obj U from u)
    simpa using this
  set v0 : U.left := ul default with hv0
  have hUv0 : (U.left ↘ Z) v0 = c0 := by
    rw [hv0, hc0, ← hulU]; rfl
  haveI : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace (U.left ↘ Z)
  obtain ⟨u', hu'cl, hu'closed, hu'C⟩ := exists_isClosed_mem_closure_image_not_mem
    (U.left ↘ Z) C hC v0 (hUv0 ▸ hc0nc)
  -- the geometric point at `u'`
  set t' : GeometricPoint U.left := GeometricPoint.ofPoint U.left u' with ht'
  have ht'lies : t'.hom default = u' := GeometricPoint.ofPoint_liesOver U.left u'
  have hdisj : Disjoint (Set.range (t'.hom ≫ (U.left ↘ Z))) C := by
    have : Set.range (t'.hom ≫ (U.left ↘ Z)) = {(U.left ↘ Z) u'} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨default, ?_⟩⟩
      · rw [← ha, Subsingleton.elim a default]; simp [ht'lies]
      · simp [ht'lies, h]
    rw [this, Set.disjoint_singleton_left]
    intro hmem
    exact hu'C hmem
  have hzero := hF (t'.map (U.left ↘ Z)) hdisj
  haveI hsub : Subsingleton ((smallEtaleStalkAb (t'.map (U.left ↘ Z)).hom).obj F) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 hzero
  let tt : (Scheme.pointSmallEtale (t'.map (U.left ↘ Z)).hom).fiber.obj U :=
    show Over.mk (t'.map (U.left ↘ Z)).hom ⟶ (Scheme.Etale.forget Z).obj U from
      Over.homMk t'.hom (by simp)
  have h1 : (Scheme.pointSmallEtale (t'.map (U.left ↘ Z)).hom).toPresheafFiber U tt F.obj s =
      (Scheme.pointSmallEtale (t'.map (U.left ↘ Z)).hom).toPresheafFiber U tt F.obj 0 :=
    Subsingleton.elim (α := (smallEtaleStalkAb (t'.map (U.left ↘ Z)).hom).obj F) _ _
  obtain ⟨Y, f, y, hy, hs⟩ :=
    ((Scheme.pointSmallEtale (t'.map (U.left ↘ Z)).hom).toPresheafFiber_eq_iff' U tt _ _).1 h1
  rw [map_zero] at hs
  -- `f.left` is étale, so its range is open and contains `u'`
  haveI : Etale f.left := inferInstance
  haveI : Flat f.left := inferInstance
  haveI : LocallyOfFinitePresentation f.left := inferInstance
  haveI : UniversallyOpen f.left := UniversallyOpen.of_flat f.left
  have hu'range : u' ∈ Set.range f.left := by
    have h := congrArg (fun w => (show Over.mk (t'.map (U.left ↘ Z)).hom ⟶
      (Scheme.Etale.forget Z).obj U from w).left) hy
    have h' : y.left ≫ f.left = t'.hom := h
    let yl : Spec (.of (t'.map (U.left ↘ Z)).residueField) ⟶ Y.left := y.left
    exact ⟨yl default, by
      rw [← ht'lies, ← h']; rfl⟩
  have hv0range : v0 ∈ Set.range f.left := by
    obtain ⟨o, ho, hmem⟩ := mem_closure_iff.1 hu'cl _ f.left.isOpenMap.isOpen_range hu'range
    rw [Set.mem_singleton_iff] at hmem
    exact hmem ▸ ho
  obtain ⟨w0, hw0⟩ := hv0range
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f.left ul w0 (by rw [hw0])
  let y1 : (Scheme.pointSmallEtale z.hom).fiber.obj Y :=
    show Over.mk z.hom ⟶ (Scheme.Etale.forget Z).obj Y from
      Over.homMk l (by
        have := MorphismProperty.Over.w f
        simp only [Functor.id_obj, Functor.const_obj_obj] at this
        simp [← hulU, ← hl, this])
  have hy1 : (Scheme.pointSmallEtale z.hom).fiber.map f y1 = u := by
    apply Over.OverMorphism.ext
    exact hl
  have := (Scheme.pointSmallEtale z.hom).toPresheafFiber_w f y1 F.obj
  rw [hy1] at this
  have h2 := congrArg (fun φ => φ s) this
  simp only [CategoryTheory.comp_apply] at h2
  refine h2.symm.trans ?_
  show (Scheme.pointSmallEtale z.hom).toPresheafFiber Y y1 F.obj (F.obj.map f.op s) = 0
  rw [hs, map_zero]

/-- The derived stalk commutes with cohomology sheaves: `(H^q M)_z ≅ H^q(M_z)`. -/
noncomputable def stalkHomologyIso (z : GeometricPoint Z) (M : smallEtaleDerivedCategory Z)
    (q : ℤ) :
    (smallEtaleStalkAb z.hom).obj ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) q).obj M) ≅
      (DerivedCategory.homologyFunctor Ab.{u + 1} q).obj
        ((smallEtaleDerivedStalkAb z.hom).obj M) :=
  (((smallEtaleStalkAb z.hom).mapDerivedCategoryHomologyIso q).app M).symm

/-- **Hypercohomology = sections of the cohomology sheaf (Tag 0BKZ + 0F1F).**  For `Z` of finite
type over a separably closed field and `M ∈ D(Z_ét)` with all cohomology sheaves supported at
closed points, `H^i(Z, M) ≃ Γ(Z, H^i M)`.  Bridge from
`AlgebraicGeometry.nonempty_hypercohomologyAbIsoΓHomology_of_supportSheaf_subset_closedPoints`
(Stacks, `ClosedPointSupportDetection.lean`), which is stated on `SmallEtale.topology B X hX`;
compare with `Scheme.smallEtaleTopology` via `SmallEtaleToposIndependence`. -/
theorem nonempty_addEquiv_cohomologyGroup_sections_of_isZero_stalk_not_closed
    {k : Type u} [Field k] [IsSepClosed k] (g : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [QuasiCompact g] (M : smallEtaleDerivedCategory Z)
    (hM : ∀ (z : GeometricPoint Z) (q : ℤ), ¬ IsClosed (Set.range z.hom) →
      IsZero ((smallEtaleStalkAb z.hom).obj ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) q).obj M)))
    (i : ℤ) :
    Nonempty (cohomologyGroup Z M i ≃+
      (Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).obj
        ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) i).obj M)) := by
  let B := BigEtaleSite.containing Z
  have hZ : B.Contains Z := BigEtaleSite.contains_containing Z
  let Q := (SmallEtale.sheafEquiv B Z hZ AddCommGrpCat.{u + 1}).inverse.mapDerivedCategory.obj M
  have hrange : ∀ z : GeometricPoint Z, Set.range z.hom = {z.hom default} := fun z => by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨y, hy⟩ => by rw [← hy, Subsingleton.elim y default], fun h => ⟨_, h.symm⟩⟩
  have hsupp : ∀ m : ℤ, supportSheaf B Z hZ ((DerivedCategory.homologyFunctor
      (Sheaf (SmallEtale.topology B Z hZ) AddCommGrpCat.{u + 1}) m).obj Q) ⊆
        {x : Z | IsClosed ({x} : Set Z)} := fun m =>
    supportSheaf_subset_closedPoints_of_forall_isZero_etaleStalk.{u, u + 1} B Z hZ _
      (fun p hp => (hM p m (by rwa [hrange])).of_iso
        (SmallEtale.etaleStalkHomologyIso B Z hZ p m M))
  obtain ⟨e⟩ := nonempty_hypercohomologyAbIsoΓHomology_of_supportSheaf_subset_closedPoints
    B Z hZ k g Q hsupp i
  exact ⟨((SmallEtale.hypercohomologyIso B Z hZ i M) ≪≫ e ≪≫
    (Sheaf.Γ (SmallEtale.topology B Z hZ) AddCommGrpCat.{u + 1}).mapIso
      (SmallEtale.homologySheafEquivInverseIso B Z hZ i M) ≪≫
    (SmallEtale.sheafEquivInverseCompΓIso B Z hZ).app _).addCommGroupIsoToAddEquiv⟩

/-- **Abelian-sheaf case (Tag 0F1F).**  If `F` is an abelian étale sheaf on `Z` (finite type
over a separably closed field) whose stalks vanish off a finite set `C` and at all non-closed
points, then `Γ(Z, F) ≃ ∏_{c∈C} F_{zc c}`.  Proof: `F` is globally generated
(`subsingleton_sheafH_and_epi_counit_of_supportSheaf_subset_closedPoints`); decompose
`F ≅ ⊕_c i_{c*} i_c^* F` (check on stalks) and use `Γ(Z, i_{c*} N) = N(κ(c)) = N_c` for
`κ(c)` separably closed. -/
theorem nonempty_addEquiv_sections_pi_stalk
    {k : Type u} [Field k] [IsSepClosed k] (g : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType g] [QuasiCompact g]
    (F : Sheaf Z.smallEtaleTopology Ab.{u + 1}) (C : Set Z) (hC : C.Finite)
    (hF : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsZero ((smallEtaleStalkAb z.hom).obj F))
    (hnc : ∀ z : GeometricPoint Z, ¬ IsClosed (Set.range z.hom) →
      IsZero ((smallEtaleStalkAb z.hom).obj F))
    (zc : ∀ c : C, GeometricPoint Z) (hzc : ∀ c : C, Set.range (zc c).hom = {c.1}) :
    Nonempty ((Sheaf.Γ Z.smallEtaleTopology Ab.{u + 1}).obj F ≃+
      ∀ c : C, (smallEtaleStalkAb (zc c).hom).obj F) :=
  nonempty_addEquiv_sections_pi_stalk_aux g F C hC hF hnc zc hzc

/-- **Finitely supported complexes on the special fibre.**  If `M ∈ D(Z_ét)` has vanishing stalks
at all geometric points off a finite set `C` of points of the special fibre `Z` (a scheme locally
of finite type over a separably closed field), then `H^i(Z, M) ≃ ∏_{c∈C} H^i(M_c)`, where `M_c` is
the stalk at a chosen geometric point `zc c` over `c`.
Proof: reduce to closed points (`isZero_stalk_of_not_isClosed_of_isZero_stalk_off`), then
`H^i(Z,M) = Γ(Z, H^i M)` and the abelian-sheaf case. -/
theorem nonempty_addEquiv_cohomologyGroup_of_isZero_stalk_off [IsProper f]
    (h : SpecializationSetup f η ι) (M : smallEtaleDerivedCategory Z)
    (C : Set Z) (hC : C.Finite)
    (hM : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsZero ((smallEtaleDerivedStalkAb z.hom).obj M))
    (zc : ∀ c : C, GeometricPoint Z) (hzc : ∀ c : C, Set.range (zc c).hom = {c.1}) (i : ℤ) :
    Nonempty (cohomologyGroup Z M i ≃+
      ∀ c : C, (DerivedCategory.homologyFunctor Ab.{u + 1} i).obj
        ((smallEtaleDerivedStalkAb (zc c).hom).obj M)) := by
  obtain ⟨k, _, _, g, _, _⟩ := exists_sepClosed_locallyOfFiniteType_quasiCompact f η ι h
  have hF : ∀ q : ℤ, ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsZero ((smallEtaleStalkAb z.hom).obj ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) q).obj M)) :=
    fun q z hz =>
      ((DerivedCategory.homologyFunctor Ab.{u + 1} q).map_isZero (hM z hz)).of_iso
        (stalkHomologyIso z M q)
  have hnc : ∀ q : ℤ, ∀ z : GeometricPoint Z, ¬ IsClosed (Set.range z.hom) →
      IsZero ((smallEtaleStalkAb z.hom).obj ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) q).obj M)) :=
    fun q z hz => isZero_stalk_of_not_isClosed_of_isZero_stalk_off g _ C hC (hF q) z hz
  obtain ⟨e₁⟩ := nonempty_addEquiv_cohomologyGroup_sections_of_isZero_stalk_not_closed g M
    (fun z q hz => hnc q z hz) i
  obtain ⟨e₂⟩ := nonempty_addEquiv_sections_pi_stalk g
    ((DerivedCategory.homologyFunctor (Sheaf Z.smallEtaleTopology Ab.{u + 1}) i).obj M) C hC (hF i) (fun z hz => hnc i z hz) zc hzc
  exact ⟨e₁.trans (e₂.trans (AddEquiv.piCongrRight fun c =>
    (stalkHomologyIso (zc c) M i).addCommGroupIsoToAddEquiv))⟩

section Transport

open Stacks.EtaleCohomology.SmoothBaseChange in
/-- An endomorphism of the strict henselization over the base fixing the canonical geometric point
is the identity. -/
theorem strictHenselization_endo_eq_id (B : BigEtaleSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
    (x : GeometricPoint X) (m : strictHenselization B X hX x ⟶ strictHenselization B X hX x)
    (h1 : m ≫ strictHenselizationToBase B X hX x = strictHenselizationToBase B X hX x)
    (h2 : geometricPointToStrictHenselization B X hX x ≫ m =
      geometricPointToStrictHenselization B X hX x) : m = 𝟙 _ := by
  have e : x.map (𝟙 X) = x := by simp [GeometricPoint.map]
  obtain ⟨m0, -, huniq⟩ := existsUnique_strictHenselizationSquareMap B hX hX (𝟙 X) x
  have hA : m ≫ eqToHom (congrArg (strictHenselization B X hX) e.symm) = 𝟙 _ ≫
      eqToHom (congrArg (strictHenselization B X hX) e.symm) := by
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨?_, ?_⟩).symm
    · rw [Category.assoc, eqToHom_strictHenselizationToBase e.symm, h1]; simp
    · rw [← Category.assoc, h2, geometricPointToStrictHenselization_eqToHom e.symm]
      simp
    · rw [Category.id_comp, eqToHom_strictHenselizationToBase e.symm]; simp
    · rw [← Category.assoc, Category.comp_id, geometricPointToStrictHenselization_eqToHom e.symm]
      simp
  exact (cancel_mono _).1 hA

/-- Contains is invariant under isomorphism. -/
theorem contains_of_iso (B : BigEtaleSite.{u}) {X S : Scheme.{u}} (g : X ≅ S) (hS : B.Contains S) :
    B.Contains X :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact g.hom hS

open Stacks.EtaleCohomology.SmoothBaseChange in
/-- The map of strict henselizations induced by an isomorphism is an isomorphism. -/
theorem isIso_strictHenselizationSquareMap_of_iso (B : BigEtaleSite.{u}) {X S : Scheme.{u}}
    (hX : B.Contains X) (hS : B.Contains S) (g : X ≅ S) (x : GeometricPoint X) :
    IsIso (strictHenselizationSquareMap B hX hS g.hom x) := by
  have e : (x.map g.hom).map g.inv = x := by simp [GeometricPoint.map]
  set y := x.map g.hom with hy
  set F := strictHenselizationSquareMap B hX hS g.hom x with hF
  set G := strictHenselizationSquareMap B hS hX g.inv y ≫
    eqToHom (congrArg (strictHenselization B X hX) e) with hG
  have hGb : G ≫ strictHenselizationToBase B X hX x = strictHenselizationToBase B S hS y ≫ g.inv := by
    rw [hG, Category.assoc, eqToHom_strictHenselizationToBase e,
      strictHenselizationSquareMap_comp]
  have hGp : geometricPointToStrictHenselization B S hS y ≫ G =
      geometricPointToStrictHenselization B X hX x := by
    rw [hG, ← Category.assoc, geometricPointToStrictHenselization_strictHenselizationSquareMap,
      geometricPointToStrictHenselization_eqToHom e]
    simp
  have hFb := strictHenselizationSquareMap_comp B hX hS g.hom x
  have hFp := geometricPointToStrictHenselization_strictHenselizationSquareMap B hX hS g.hom x
  refine ⟨G, ?_, ?_⟩
  · refine strictHenselization_endo_eq_id B hX x _ ?_ ?_
    · rw [Category.assoc, hGb, ← Category.assoc, hFb]; simp
    · rw [← Category.assoc, hFp, hGp]
  · refine strictHenselization_endo_eq_id B hS y _ ?_ ?_
    · rw [Category.assoc, hFb, ← Category.assoc, hGb]; simp
    · rw [← Category.assoc, hGp, hFp]

end Transport

/-- Over a strictly henselian trait, the strict henselization of `S` at (the image of) a geometric
point of the special fibre is `S` itself: `Spec 𝒪^{sh}_{S, f(z)} ⟶ S` is an isomorphism.
Proof: transport along `S ≅ Spec R` (`h.trait`) and apply Stacks'
`isIso_strictHenselizationToBase_of_strictlyHenselian` (EGA IV 18.8.8); `(z.map ι).map f` lies over
the closed point since `ι` factors through the closed fibre (`h.special`). -/
theorem isIso_strictHenselizationToBase_of_setup
    (h : SpecializationSetup f η ι) (B : BigEtaleSite.{u}) (hS : B.Contains S)
    (z : GeometricPoint Z) :
    IsIso (strictHenselizationToBase B S hS ((z.map ι).map f)) := by
  obtain ⟨R, hD, hDVR, hH, hSC, ⟨g⟩⟩ := h.trait
  obtain ⟨k, hk, s, hs, e', he'⟩ := h.special
  haveI : StrictlyHenselianLocalRing R := { toHenselianLocalRing := hH, toIsSepClosed := hSC }
  set y := (z.map ι).map f with hy
  have hS' : B.Contains (Spec R) := by
    have := contains_of_iso B g.symm hS
    exact this
  haveI := isIso_strictHenselizationSquareMap_of_iso B hS hS' g y
  -- `y` lies over the closed point
  have hlies : (y.map g.hom).LiesOver (IsLocalRing.closedPoint R) := by
    show g.hom.base (f.base (ι.base (z.hom.base default))) = _
    have hc : ι.base (z.hom.base default) = (pullback.fst f s).base (e'.hom.base (z.hom.base default)) := by
      rw [← he']; rfl
    have hcond := congrArg (fun m => m.base (e'.hom.base (z.hom.base default)))
      (pullback.condition (f := f) (g := s))
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at hcond
    rw [hc]
    change g.hom.base (((pullback.fst f s) ≫ f).base _) = _
    rw [pullback.condition]
    change g.hom.base (s.base ((pullback.snd f s).base (e'.hom.base (z.hom.base default)))) = _
    generalize (pullback.snd f s).base (e'.hom.base (z.hom.base default)) = a
    have ha : ∀ a : PrimeSpectrum k, IsClosed ({a} : Set (PrimeSpectrum k)) := by
      intro a
      have hu : ({a} : Set (PrimeSpectrum k)) = Set.univ :=
        Set.eq_univ_of_forall fun b => by
          rw [Set.mem_singleton_iff]
          exact PrimeSpectrum.ext
            (by rw [Ideal.eq_bot_of_prime b.asIdeal, Ideal.eq_bot_of_prime a.asIdeal])
      rw [hu]
      exact isClosed_univ
    have h1 : IsClosed {s.base a} := by
      have := hs.isClosedEmbedding.isClosed_iff_image_isClosed (s := {a})
      rw [Set.image_singleton] at this
      exact this.1 (ha a)
    have h2 : IsClosed {g.hom.base (s.base a)} := by
      have := (Scheme.homeoOfIso g).isClosedEmbedding.isClosed_iff_image_isClosed (s := {s.base a})
      rw [Set.image_singleton] at this
      exact this.1 h1
    have h3 := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 h2
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal h3)
  haveI := isIso_strictHenselizationToBase_of_strictlyHenselian B R hS' (y.map g.hom) hlies
  have hsq := strictHenselizationSquareMap_comp B hS hS' g.hom y
  have : strictHenselizationToBase B S hS y =
      strictHenselizationSquareMap B hS hS' g.hom y ≫
        strictHenselizationToBase B (Spec R) hS' (y.map g.hom) ≫ g.inv := by
    rw [← Category.assoc, hsq]; simp
  rw [this]
  infer_instance

/-- The geometric point of the strict henselization of `S` at a point of the special fibre,
lying over `η`: since `S` is strictly henselian, `η` itself lifts. -/
theorem exists_geometricPoint_strictHenselization_over_generic
    (h : SpecializationSetup f η ι) (B : BigEtaleSite.{u}) (hS : B.Contains S)
    (z : GeometricPoint Z) :
    ∃ (t : GeometricPoint (strictHenselization B S hS ((z.map ι).map f))) (e : t.source ≅ T),
      t.hom ≫ strictHenselizationToBase B S hS ((z.map ι).map f) = e.hom ≫ η := by
  haveI := isIso_strictHenselizationToBase_of_setup f η ι h B hS z
  obtain ⟨Ω, hF, hA, ⟨e0⟩, -⟩ := h.generic
  let t : GeometricPoint (strictHenselization B S hS ((z.map ι).map f)) :=
    { residueField := Ω
      hom := e0.inv ≫ η ≫ inv (strictHenselizationToBase B S hS ((z.map ι).map f)) }
  refine ⟨t, e0.symm, ?_⟩
  simp [t]

/-- The stalk of `ι⁻¹ K` at `z` is naturally the stalk of `K` at `z.map ι`. -/
noncomputable def stalkPullbackDerivedIso (z : GeometricPoint Z) :
    smallEtaleDerivedPullbackAb ι ⋙ smallEtaleDerivedStalkAb z.hom ≅
      smallEtaleDerivedStalkAb (z.map ι).hom :=
  (mapDerivedCategoryCompIso
      (smallEtalePullbackAb ι) (smallEtaleStalkAb z.hom)) ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (smallEtaleStalkPullbackAbIso ι z).symm

/-- In the specialization setup the projection `j̄ : X_η̄ ⟶ X` is quasi-compact and
quasi-separated (`S` and `T` are affine). -/
theorem qcqs_genericFibreToSource_of_setup (h : SpecializationSetup f η ι) :
    QuasiCompact (genericFibreToSource f η) ∧ QuasiSeparated (genericFibreToSource f η) := by
  obtain ⟨R, hD, hDVR, hH, hSC, ⟨e⟩⟩ := h.trait
  obtain ⟨Ω, hΩ, hΩc, ⟨eT⟩, hgen⟩ := h.generic
  haveI : IsAffine T := IsAffine.of_isIso eT.hom
  haveI : IsAffine S := IsAffine.of_isIso e.hom
  exact ⟨quasiCompact_pullback_fst_of_isAffine f η, quasiSeparated_pullback_fst_of_isAffine f η⟩

/-- The stalks of `RΦ K` vanish at geometric points of `Z` off `C`. -/
theorem isZero_stalk_vanishingCycles_of_disjoint
    (h : SpecializationSetup f η ι) (B : BigEtaleSite.{u}) (hX : B.Contains X)
    (hS : B.Contains S) (K : smallEtaleDerivedCategory X) (m₀ : ℤ) (hKm : K.IsGE m₀)
    (C : Set Z)
    (hloc : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsLocallyAcyclicAt B hX hS f K (z.map ι))
    (z : GeometricPoint Z) (hz : Disjoint (Set.range z.hom) C) :
    IsZero ((smallEtaleDerivedStalkAb z.hom).obj (vanishingCycles f η ι K)) := by
  haveI := (qcqs_genericFibreToSource_of_setup f η ι h).1
  haveI := (qcqs_genericFibreToSource_of_setup f η ι h).2
  obtain ⟨g, δ, hT⟩ := (distinguished_cocone_triangle
    (nearbyCyclesSpecialization f η ι K)).choose_spec
  have h1 := (smallEtaleDerivedStalkAb z.hom).map_distinguished _ hT
  refine (Triangle.isZero₃_iff_isIso₁ _ h1).2 ?_
  obtain ⟨t, e, he⟩ := exists_geometricPoint_strictHenselization_over_generic f η ι h B hS z
  have h0 := isZero_stalk_vanishingCyclesAll_of_isLocallyAcyclicAt f η B hX hS K (z.map ι)
    (hloc z hz) t e he (isIso_strictHenselizationToBase_of_setup f η ι h B hS z) m₀ hKm
  have h2 := (isIso_stalk_nearbyCyclesUnit_iff_isZero_stalk_vanishingCyclesAll f η K
    (z.map ι)).2 h0
  have nat := (stalkPullbackDerivedIso ι z).hom.naturality ((nearbyCyclesUnit f η).app K)
  haveI : IsIso ((stalkPullbackDerivedIso ι z).hom.app K) := inferInstance
  haveI : IsIso ((stalkPullbackDerivedIso ι z).hom.app ((nearbyCyclesAll f η).obj K)) :=
    inferInstance
  have : IsIso ((smallEtaleDerivedStalkAb z.hom).map
      ((smallEtaleDerivedPullbackAb ι).map ((nearbyCyclesUnit f η).app K))) := by
    have : (smallEtaleDerivedStalkAb z.hom).map
        ((smallEtaleDerivedPullbackAb ι).map ((nearbyCyclesUnit f η).app K)) =
        (stalkPullbackDerivedIso ι z).hom.app K ≫
          (smallEtaleDerivedStalkAb (z.map ι).hom).map ((nearbyCyclesUnit f η).app K) ≫
          (stalkPullbackDerivedIso ι z).inv.app ((nearbyCyclesAll f η).obj K) := by
      refine (cancel_mono ((stalkPullbackDerivedIso ι z).hom.app
        ((nearbyCyclesAll f η).obj K))).1 ?_
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      exact nat
    rw [this]
    infer_instance
  exact this

/-- **Skyscraper decomposition** `H^i(Z, RΦ K) ≅ ∏_{c∈C} H^i(F_c, K)`.
`RΦ K` is supported on the finite set `C` (by (b), its stalks vanish off `C`), hence is the finite
direct sum of the skyscrapers at the points of `C`, so `RΓ(Z, RΦ K) = ∏_{c∈C} (RΦ K)_c`; and
`(RΦ K)_c ≅ RΓ(F_c, K)` since `K_c = 0` (by (a): `(RΦ K)_c = cone(K_c → RΓ(F_c, K))`). -/
theorem nonempty_addEquiv_cohomologyGroup_vanishingCycles [IsProper f]
    (h : SpecializationSetup f η ι)
    (B : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S)
    (K : smallEtaleDerivedCategory X) (ℓ : ℕ) (hK : (ℓ : ℤ) • 𝟙 K = 0)
    (m₀ : ℤ) (hKm : K.IsGE m₀) (C : Set Z) (hC : C.Finite)
    (hloc : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsLocallyAcyclicAt B hX hS f K (z.map ι))
    (hzero : ∀ z : GeometricPoint Z, Set.range z.hom ⊆ C →
      IsZero ((smallEtaleDerivedStalkAb (z.map ι).hom).obj K))
    (m : ∀ c : C, MilnorFibreData (f := f) (η := η) ι B hX hS c.1) (i : ℤ) :
    Nonempty (cohomologyGroup Z (vanishingCycles f η ι K) i ≃+
      ∀ c : C, cohomologyGroup (m c).fibre (MilnorFibreData.restrict f η ι (m c) K) i) := by
  obtain ⟨e⟩ := nonempty_addEquiv_cohomologyGroup_of_isZero_stalk_off f η ι h
    (vanishingCycles f η ι K) C hC
    (isZero_stalk_vanishingCycles_of_disjoint f η ι h B hX hS K m₀ hKm C hloc)
    (fun c => (m c).z) (fun c => (m c).hz) i
  have key : ∀ c : C, Nonempty ((smallEtaleDerivedStalkAb (m c).z.hom).obj
      (vanishingCycles f η ι K) ≅ (smallEtaleDerivedPullbackAb
        (vanishingCyclesFibreToSource B hX hS f ((m c).z.map ι) (m c).t) ⋙
          smallEtaleDerivedGlobalSections (vanishingCyclesFibre B hX hS f ((m c).z.map ι)
            (m c).t)).obj K) := by
    intro c
    obtain ⟨g, δ, hT⟩ := (distinguished_cocone_triangle
      (nearbyCyclesSpecialization f η ι K)).choose_spec
    have h1 := (smallEtaleDerivedStalkAb (m c).z.hom).map_distinguished _ hT
    have h0 : IsZero ((smallEtaleDerivedStalkAb (m c).z.hom).obj
        ((smallEtaleDerivedPullbackAb ι).obj K)) :=
      IsZero.of_iso (hzero (m c).z (by rw [(m c).hz]; simpa using c.2))
        ((stalkPullbackDerivedIso ι (m c).z).app K)
    haveI : IsIso ((smallEtaleDerivedStalkAb (m c).z.hom).map g) :=
      (Triangle.isZero₁_iff_isIso₂ _ h1).1 h0
    haveI := (qcqs_genericFibreToSource_of_setup f η ι h).1
    haveI := (qcqs_genericFibreToSource_of_setup f η ι h).2
    obtain ⟨φ, hφ, -⟩ := exists_stalk_nearbyCycles_iso_vanishingCyclesFibre f η B hX hS K
      ((m c).z.map ι) (m c).t (m c).e (m c).he
      (isIso_strictHenselizationToBase_of_setup f η ι h B hS (m c).z) m₀ hKm
    haveI := hφ
    exact ⟨(asIso ((smallEtaleDerivedStalkAb (m c).z.hom).map g)).symm ≪≫
      (stalkPullbackDerivedIso ι (m c).z).app _ ≪≫ asIso φ⟩
  exact ⟨e.trans (AddEquiv.piCongrRight fun c =>
    Iso.addCommGroupIsoToAddEquiv
      ((DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso (Classical.choice (key c))))⟩

/-- **The specialization long exact sequence** (the consequence of VC used in N1).

Let `f : X ⟶ S` be proper over a strictly henselian trait, `K` torsion in `D(X_ét)`, `C ⊂ X_s`
finite such that `f` is locally acyclic relative to `K` at all points off `C` and `K_x = 0` for
`x ∈ C`.  Then there is a long exact sequence
`… → H^i(X_s, K) → H^i(X_η̄, K) → ∏_{x∈C} H^i(F_x, K) → H^{i+1}(X_s, K) → …`
(the product over the finite set `C` is the direct sum).

Proof (SGA 7 XIII 2.1): by (d) and the long exact cohomology sequence of the triangle, it
remains to see `RΓ(X_s, RΦ K) ≅ ⊕_{x∈C} (RΦ K)_x` — `RΦ K` is supported on `C` (by (b) its
stalks vanish off `C`), hence a finite sum of skyscrapers — and `(RΦ K)_x ≅ RΓ(F_x, K)` since
`K_x = 0` (by (a): `(RΦ K)_x = cone(K_x → RΓ(F_x,K))`). -/
theorem exists_longExactAb_specialization [IsProper f] (h : SpecializationSetup f η ι)
    (B : BigEtaleSite.{u}) (hX : B.Contains X) (hS : B.Contains S)
    (K : smallEtaleDerivedCategory X) (ℓ : ℕ) (hℓ : 0 < ℓ) (hK : (ℓ : ℤ) • 𝟙 K = 0)
    (m₀ : ℤ) (hKm : K.IsGE m₀)
    (C : Set Z) (hC : C.Finite)
    (hloc : ∀ z : GeometricPoint Z, Disjoint (Set.range z.hom) C →
      IsLocallyAcyclicAt B hX hS f K (z.map ι))
    (hzero : ∀ z : GeometricPoint Z, Set.range z.hom ⊆ C →
      IsZero ((smallEtaleDerivedStalkAb (z.map ι).hom).obj K))
    (m : ∀ c : C, MilnorFibreData (f := f) (η := η) ι B hX hS c.1) :
    Nonempty (LongExactAb
      (fun i => (cohomologyGroup Z ((smallEtaleDerivedPullbackAb ι).obj K) i))
      (fun i => (cohomologyGroup (genericFibre f η)
        ((smallEtaleDerivedPullbackAb (genericFibreToSource f η)).obj K) i))
      (fun i => ∀ c : C, cohomologyGroup (m c).fibre (MilnorFibreData.restrict f η ι (m c) K) i)) := by
  obtain ⟨e, g, δ, hT⟩ := exists_distinguished_triangle_specialization f η ι h K ℓ hℓ hK m₀ hKm
  exact nonempty_longExactAb_of_distTriang _ hT fun i =>
    (Classical.choice (nonempty_addEquiv_cohomologyGroup_vanishingCycles f η ι h B hX hS K ℓ hK m₀ hKm C
      hC hloc hzero m i))

end Geometry

end VanishingCycles
end ChowlaDraft
