module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImage
public import StacksFrontier.AlgebraicGeometry.NagataCompactification.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModulesZModTorsion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDiscreteValuation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibleHomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ProperSmoothCurveNoetherian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.EtaleModuleFunctoriality
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.Specialization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The quadratic Kummer sheaf `L_G` and `H^i_c(U_G, L_G)`

Over a field `k` with `char k ≠ 2` and `Λ = ZMod ℓ`, for `G ∈ k[x₁,…,x_n]` let
`U_G = Spec k[x][1/G]` and `π : Y ⟶ U_G` the double cover `y² = G`
(`ChowlaDraft.QuadraticCover.cover`).  The quadratic Kummer sheaf is
`L_G := coker (Λ ⟶ π_* π⁻¹ Λ)`, the `(-1)`-eigensheaf of `π_*Λ` (since `2` is invertible,
`π_*Λ = Λ ⊕ L_G`).  `Hc` is the compactly supported cohomology `H^i_c(U_G, L_G)` computed with the
Nagata compactification of `U_G ⟶ Spec k` (Stacks 0F7I: independent of the choice).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace Kummer

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `U_G = Spec k[x₁,…,x_n][1/G]`. -/
abbrev U {n : ℕ} (G : MvPolynomial (Fin n) k) : Scheme.{u} := Spec (.of (PrincipalOpenRing k n G))

/-- The constant sheaf `Λ` of `ZMod ℓ`-modules on the small étale site of `X`. -/
abbrev constSheaf (X : Scheme.{u}) : EtaleModules.{u, 0} (ZMod ℓ) X :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ZMod ℓ))).obj
    (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))

variable {k} {n : ℕ} (G : MvPolynomial (Fin n) k)

/-- `G` as a unit of `k[x][1/G]`. -/
theorem isUnit_G : IsUnit (algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G) :=
  IsLocalization.Away.algebraMap_isUnit G

variable (k) in
/-- If `char k ≠ 2` then `2` is a unit in the principal open ring. -/
theorem isUnit_two (hk : ringChar k ≠ 2) : IsUnit (2 : PrincipalOpenRing k n G) := by
  have h : IsUnit (2 : k) := (Ring.two_ne_zero hk).isUnit
  have := h.map (algebraMap k (PrincipalOpenRing k n G))
  rwa [map_ofNat] at this

variable (k) in
/-- The Kummer double cover `y² = G` of `U_G` as a scheme over `U_G`. -/
def cover (hk : ringChar k ≠ 2) : FiniteEtaleOver (U k G) :=
  QuadraticCover.cover (algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n G) G)
    (isUnit_two k G hk) (isUnit_G G)

variable (k) in
/-- **The quadratic Kummer sheaf** `L_G := coker (Λ ⟶ π_* π⁻¹ Λ)` on `U_G`. -/
def kummerSheaf (hk : ringChar k ≠ 2) : EtaleModules.{u, 0} (ZMod ℓ) (U k G) :=
  Limits.cokernel (((etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (cover k G hk).hom).unit).app
    (constSheaf ℓ (U k G)))

/-- The structure morphism `U_G ⟶ Spec k`. -/
abbrev toSpec : U k G ⟶ Spec (.of k) := specStructureMap k (PrincipalOpenRing k n G)

variable (k) in
/-- A (Nagata) compactification of `U_G` over `Spec k`. -/
def compactification : CompactificationOf (Over.mk (toSpec G)) :=
  (hasCompactification_of_compactSpace_quasiSeparatedSpace (toSpec G)).choose

attribute [local instance] HasDerivedCategory.standard

variable (k) in
/-- **`H^i_c(U_G, L_G)`**, a `ZMod ℓ`-module, computed through the Nagata compactification. -/
def Hc (hk : ringChar k ≠ 2) (i : ℤ) : ModuleCat.{u + 1} (ZMod ℓ) :=
  (compactlySupportedCohomologyGroup k (toSpec G) (compactification k G) (ZMod ℓ) i).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (kummerSheaf k ℓ G hk))

/-- **The Kummer sheaf is constructible on a big étale site**: in characteristic `≠ 2`, the Kummer sheaf with `ZMod ℓ` coefficients on `U = {G ≠ 0}` is a constructible étale module for a suitable big étale site containing `U`. -/
theorem exists_site_constructible (hk : ringChar k ≠ 2) :
    ∃ (B : BigEtaleSite.{u}) (hU : B.Contains (U k G)),
      IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod ℓ) (kummerSheaf k ℓ G hk) := by
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small.{u}
    ({U k G, (cover k G hk).left} : Set Scheme.{u})
  have hU : B.Contains (U k G) := hB _ (by simp)
  have hY : B.Contains (cover k G hk).left := hB _ (by simp)
  refine ⟨B, hU, ?_⟩
  have : CompactSpace (B.obj _ hU).obj := inferInstanceAs (CompactSpace (U k G))
  have : QuasiSeparatedSpace (B.obj _ hU).obj := inferInstanceAs (QuasiSeparatedSpace (U k G))
  have hS := isWeakSerreClass_isBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod ℓ)
  have hc : IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod ℓ) (constSheaf ℓ (U k G)) :=
    isConstructibleEtaleModule_constantSheaf_of_finite B (B.obj _ hU) (ZMod ℓ) _ 
      (inferInstanceAs (Module.Finite (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))))
  let f : B.obj _ hY ⟶ B.obj _ hU := ObjectProperty.homMk (cover k G hk).hom
  have hi := isConstructibleEtaleModule_inverseImage B (ZMod ℓ) f hc
  have : IsFinite (B.inclusion.map f) := inferInstanceAs (IsFinite (cover k G hk).hom)
  have : LocallyOfFinitePresentation (B.inclusion.map f) :=
    inferInstanceAs (LocallyOfFinitePresentation (cover k G hk).hom)
  have hpi := isConstructibleEtaleModule_directImage_of_isFinite B (ZMod ℓ) f hi
  exact (IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod ℓ)).prop_cokernel _ hc hpi


/-- **Stacks 0GKV** (Tag 0GKV): for a proper smooth geometrically connected morphism `f : X ⟶ S` of
relative dimension `≤ 1` with `S` noetherian, the sheaves `R^q f_* Λ` (`Λ = ZMod ℓ`) are
constructible.  This is the input `h0GKV` of
`Stacks.EtaleCohomology.TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod`;
proved in Stacks as `isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian`. -/
theorem stacks_0GKV (B : BigEtaleSite.{u}) :
    ∀ (X S : B.Scheme) (f : X.obj ⟶ S.obj) [IsProper f] [Smooth f]
      [GeometricallyConnected f], (∀ s, topologicalKrullDim (f.fiber s) ≤ 1) →
      ∀ [IsNoetherian S.obj] (ℓ : ℕ) [Fact ℓ.Prime] (q : ℕ),
        IsBigSiteConstructibleEtaleModule B S (ZMod ℓ) (rightDerivedConstantUnit f q (ZMod ℓ)) :=
  fun _ _ f _ _ _ hdim _ ℓ _ q =>
    Stacks.EtaleCohomology.isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian
      B f hdim ℓ q

/-- `H^i_c(U_G, L_G)` is finite dimensional (Stacks 0GLH).  This needs `k` algebraically closed:
for `k = ℚ`, `ℓ = 2`, `n = 0`, `G = 1` one gets `H^1(Spec ℚ, ℤ/2)`, which is infinite. -/
instance finite_Hc [IsAlgClosed k] (hk : ringChar k ≠ 2) (i : ℤ) :
    Module.Finite (ZMod ℓ) (Hc k ℓ G hk i) := by
  obtain ⟨B, hU, hc⟩ := exists_site_constructible ℓ G hk
  have key : ∀ N : ℕ, N = ℓ ^ 1 → ∀ F : EtaleModules.{u, 0} (ZMod N) (U k G),
      IsBigSiteConstructibleEtaleModule B (B.obj _ hU) (ZMod N) F →
      IsTorsionEtaleModule (ZMod N) (U k G) F →
      Module.Finite (ZMod N) ((compactlySupportedCohomologyGroup.{u, 0} k (toSpec G)
        (compactification k G) (ZMod N) i).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
    intro N hN
    subst hN
    exact fun F hF hT => TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod
      B (B.obj _ hU) (toSpec G) (compactification k G) ℓ 1 (stacks_0GKV B) F hF hT i
  rw [pow_one] at key
  exact key ℓ rfl _ hc (isTorsionEtaleModule_of_natCast_eq_zero (ZMod ℓ) ℓ
    (Fact.out : ℓ.Prime).pos (ZMod.natCast_self ℓ) _)

/-! ### Milnor fibres of the pencil `U_G ⊂ 𝔸^{n+1} → 𝔸¹` -/

section Milnor

open VanishingCycles

/-- `𝔸^{n+1} = Spec k[x₀,…,x_n]`. -/
abbrev affSpace (n : ℕ) (k : Type u) [Field k] : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin (n + 1)) k))

/-- `𝔸¹ = Spec k[c]`. -/
abbrev affLine (k : Type u) [Field k] : Scheme.{u} := Spec (.of (Polynomial k))

/-- The affine line has topological Krull dimension at most one. -/
theorem topologicalKrullDim_affLine (k : Type u) [Field k] :
    topologicalKrullDim (affLine k) ≤ 1 := by
  have h := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k)
  have h2 : topologicalKrullDim (PrimeSpectrum (Polynomial k)) ≤ 1 := by
    rw [h, Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; simp
  exact h2

/-- The pencil `𝔸^{n+1} → 𝔸¹`, `c = x_n` (last coordinate). -/
def pencilMap (n : ℕ) (k : Type u) [Field k] : affSpace n k ⟶ affLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (MvPolynomial.X (Fin.last n)) :
    Polynomial k →ₐ[k] MvPolynomial (Fin (n + 1)) k).toRingHom)

/-- The closed point `x ∈ k^{n+1}` of `𝔸^{n+1}`. -/
def closedPt (n : ℕ) (x : Fin (n + 1) → k) : affSpace n k :=
  (⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial (Fin (n + 1)) k))

/-- The open immersion `U_G ⊂ 𝔸^{n+1}`. -/
def openImm (G : MvPolynomial (Fin (n + 1)) k) : U k G ⟶ affSpace n k :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin (n + 1)) k)
    (PrincipalOpenRing k (n + 1) G)))

/-- The inclusion `openImm G` of the principal open `{G ≠ 0}` is an open immersion. -/
instance (G : MvPolynomial (Fin (n + 1)) k) : IsOpenImmersion (openImm G) :=
  IsOpenImmersion.of_isLocalization G

/-- `K_G = j_! L_G` on `𝔸^{n+1}` (an abelian étale sheaf, in the derived category). -/
def extByZeroKummer (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin (n + 1)) k) :
    smallEtaleDerivedCategory (affSpace n k) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((etaleModuleForgetAb (ZMod ℓ) (affSpace n k)).obj
      ((etaleModuleExtensionByZero (ZMod ℓ) (openImm G)).obj (kummerSheaf k ℓ G hk)))

/-- The choices needed to speak of *the* Milnor fibre of the pencil `G` at the point `x`: a big
étale site containing `𝔸^{n+1}`, `𝔸¹`, a geometric generic point `η` of `𝔸¹`, a geometric point
`z` of `𝔸^{n+1}` over `x`, and a geometric point `t` of the strict henselization of `𝔸¹` at
`pencilMap z` lying over `η`.  (The cohomology of the Milnor fibre does not depend on these
choices.) -/
structure MilnorChoice (n : ℕ) (x : Fin (n + 1) → k) where
  B : BigEtaleSite.{u}
  hX : B.Contains (affSpace n k)
  hS : B.Contains (affLine k)
  T : Scheme.{u}
  η : T ⟶ affLine k
  hη : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (T ≅ Spec (.of Ω)) ∧
    ∀ p : T, IsGenericPoint (η p) (Set.univ : Set (affLine k))
  z : GeometricPoint (affSpace n k)
  hz : Set.range z.hom = {closedPt n x}
  t : GeometricPoint (strictHenselization B (affLine k) hS (z.map (pencilMap n k)))
  e : t.source ≅ T
  he : t.hom ≫ strictHenselizationToBase B (affLine k) hS (z.map (pencilMap n k)) = e.hom ≫ η

/-- A geometric point of `X` lying over `x`: an algebraic closure of the residue field. -/
def geometricPointOver (X : Scheme.{u}) (x : X) : GeometricPoint X where
  residueField := AlgebraicClosure (X.residueField x)
  hom := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x

/-- The geometric point `geometricPointOver X x` maps to the point `x`. -/
theorem geometricPointOver_apply (X : Scheme.{u}) (x : X) (p : (geometricPointOver X x).source) :
    (geometricPointOver X x).hom p = x := by
  show (Spec.map _ ≫ X.fromSpecResidueField x) p = x
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

/-- Some point of the strict henselization of an integral scheme lies over the generic point. -/
theorem exists_isGenericPoint_strictHenselization (B : BigEtaleSite.{u}) (S : Scheme.{u})
    [IsIntegral S] (hS : B.Contains S) (s : GeometricPoint S) :
    ∃ q : strictHenselization B S hS s,
      IsGenericPoint (strictHenselizationToBase B S hS s q) (Set.univ : Set S) := by
  set x := s.hom (IsLocalRing.closedPoint s.residueField)
  set f := structureSheafStalkFromLocalRing B S hS s
  have hinj : Function.Injective f := structureSheafStalkFromLocalRing_injective B S hS s
  let M : Submonoid ↥(etaleLocalRing B S hS s) := (nonZeroDivisors ↥(S.presheaf.stalk x)).map f
  have h0 : Disjoint (((⊥ : Ideal ↥(etaleLocalRing B S hS s)) : Ideal _) : Set ↥(etaleLocalRing B S hS s)) (M : Set ↥(etaleLocalRing B S hS s)) := by
    rw [Set.disjoint_left]
    rintro a (ha : a = 0) ⟨r, hr, rfl⟩
    have : r = 0 := hinj (by rw [map_zero]; exact ha)
    exact nonZeroDivisors.ne_zero hr this
  obtain ⟨q, hq, -, hdisj⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal ↥(etaleLocalRing B S hS s)) M h0
  have hcomap : q.comap f = ⊥ := by
    refine bot_unique fun r hr => ?_
    by_contra hr0
    exact Set.disjoint_left.1 hdisj hr
      ⟨r, mem_nonZeroDivisors_of_ne_zero (by simpa using hr0), rfl⟩
  refine ⟨⟨q, hq⟩, ?_⟩
  have h1 : Spec.map (CommRingCat.ofHom f) (⟨q, hq⟩ : PrimeSpectrum _) =
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ↥(S.presheaf.stalk x)) :=
    PrimeSpectrum.ext hcomap
  obtain ⟨w, hw⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec S).specializes (Set.mem_univ x)
  have hsp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ↥(S.presheaf.stalk x)) ⤳ w :=
    (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  have hsp' := hw ▸ hsp.map (S.fromSpecStalk x).continuous
  have e : strictHenselizationToBase B S hS s ⟨q, hq⟩ =
      S.fromSpecStalk x (Spec.map (CommRingCat.ofHom f) ⟨q, hq⟩) := rfl
  rw [e, h1]
  have : S.fromSpecStalk x ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint S :=
    (hsp'.antisymm ((genericPoint_spec S).specializes (Set.mem_univ _))).eq
  rw [this]
  exact genericPoint_spec S

/-- Milnor-fibre choices exist at every point `x ∈ k^{n+1}` (`k` algebraically closed or not:
big étale site containing both schemes, generic geometric point, strict henselization). -/
theorem nonempty_milnorChoice (n : ℕ) (x : Fin (n + 1) → k) : Nonempty (MilnorChoice n x) := by
  have : Small.{u} ({affSpace n k, affLine k} : Set Scheme.{u}) := inferInstance
  obtain ⟨B, hB⟩ := BigEtaleSite.exists_contains_of_small ({affSpace n k, affLine k} : Set Scheme.{u})
  have hX : B.Contains (affSpace n k) := hB _ (by simp)
  have hS : B.Contains (affLine k) := hB _ (by simp)
  let z : GeometricPoint (affSpace n k) := geometricPointOver _ (closedPt n x)
  obtain ⟨q, hq⟩ := exists_isGenericPoint_strictHenselization B (affLine k) hS
    (z.map (pencilMap n k))
  let t := geometricPointOver _ q
  refine ⟨⟨B, hX, hS, t.source,
    t.hom ≫ strictHenselizationToBase B (affLine k) hS (z.map (pencilMap n k)),
    ⟨t.residueField, inferInstance, inferInstance, ⟨Iso.refl _⟩, fun p => ?_⟩,
    z, ?_, t, Iso.refl _, by simp⟩⟩
  · rw [Scheme.Hom.comp_apply, geometricPointOver_apply]; exact hq
  · ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨p, hp⟩ => hp ▸ geometricPointOver_apply _ _ p,
      fun h => ⟨default, by rw [geometricPointOver_apply, h]⟩⟩

variable {x : Fin (n + 1) → k}

/-- The Milnor fibre `F_{x,t}` of the pencil at `x`. -/
abbrev MilnorChoice.fibre (m : MilnorChoice n x) : Scheme.{u} :=
  vanishingCyclesFibre m.B m.hX m.hS (pencilMap n k) m.z m.t

/-- The cohomology `H^i(F_x, K|_{F_x})` of the Milnor fibre of the pencil at `x` with coefficients
in the restriction of a complex `K` on `𝔸^{n+1}`. -/
def milnorCohomologyAb (m : MilnorChoice n x) (K : smallEtaleDerivedCategory (affSpace n k))
    (i : ℤ) : Ab.{u + 1} :=
  cohomologyGroup m.fibre ((smallEtaleDerivedPullbackAb
    (vanishingCyclesFibreToSource m.B m.hX m.hS (pencilMap n k) m.z m.t)).obj K) i

/-- `milnorCohomologyAb` is functorial in isomorphisms of coefficient complexes. -/
def milnorCohomologyAbIso (m : MilnorChoice n x) {K K' : smallEtaleDerivedCategory (affSpace n k)}
    (e : K ≅ K') (i : ℤ) : milnorCohomologyAb m K i ≅ milnorCohomologyAb m K' i :=
  (DerivedCategory.homologyFunctor Ab.{u + 1} i).mapIso
    ((smallEtaleDerivedGlobalSections m.fibre).mapIso
      ((smallEtaleDerivedPullbackAb
        (vanishingCyclesFibreToSource m.B m.hX m.hS (pencilMap n k) m.z m.t)).mapIso e))

/-- **`H^i(F_x, j_! L_G)`**: the cohomology of the Milnor fibre of the pencil `G ↦ x_n` at `x`,
as an abelian group. -/
def HmilAb (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin (n + 1)) k) (m : MilnorChoice n x)
    (i : ℤ) : Ab.{u + 1} :=
  milnorCohomologyAb m (extByZeroKummer ℓ hk G) i

/-- `H^i(F_x, j_! L_G)` is killed by `ℓ`. -/
theorem HmilAb_torsion (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin (n + 1)) k)
    (m : MilnorChoice n x) (i : ℤ) (a : HmilAb ℓ hk G m i) : ℓ • a = 0 := by
  have h1 : ℓ • 𝟙 ((etaleModuleForgetAb (ZMod ℓ) (affSpace n k)).obj
      ((etaleModuleExtensionByZero (ZMod ℓ) (openImm G)).obj (kummerSheaf k ℓ G hk))) = 0 :=
    nsmul_id_forgetZMod_eq_zero ℓ _ _
  have h2 : ℓ • 𝟙 (extByZeroKummer ℓ hk G) = 0 := by
    have := congrArg (DerivedCategory.singleFunctor _ 0).map h1
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at this
    exact this
  have h3 : ℓ • 𝟙 (HmilAb ℓ hk G m i) = 0 := by
    have := congrArg (fun f => (DerivedCategory.homologyFunctor Ab.{u + 1} i).map
      ((smallEtaleDerivedGlobalSections m.fibre).map
        ((smallEtaleDerivedPullbackAb
          (vanishingCyclesFibreToSource m.B m.hX m.hS (pencilMap n k) m.z m.t)).map f))) h2
    simp only [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] at this
    exact this
  simpa using congrArg (fun f => (ConcreteCategory.hom f) a) h3

/-- `H^i(F_x, j_! L_G)` as a type. -/
abbrev Hmil (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin (n + 1)) k) (m : MilnorChoice n x)
    (i : ℤ) : Type (u + 1) := HmilAb ℓ hk G m i

/-- The local Milnor cohomology groups `Hmil` are `ZMod ℓ`-modules. -/
instance (hk : ringChar k ≠ 2) (G : MvPolynomial (Fin (n + 1)) k) (m : MilnorChoice n x) (i : ℤ) :
    Module (ZMod ℓ) (Hmil ℓ hk G m i) :=
  AddCommGroup.zmodModule (HmilAb_torsion ℓ hk G m i)

/- LEAD 22:35: the finiteness of `H^i(F_x, j_! L_G)` (Deligne's Th. finitude) is NOT needed: in every
long exact sequence `A → B → D → A[1]` used downstream, finite-dimensionality of the Milnor term `D`
follows from that of the two `H_c` terms (`LongExactAb.finrank_D_le`). The former `finite_HmilAb` /
`finite_Hmil` and `VanishingCycles/Finitude.lean` were removed. -/

end Milnor

end Kummer
end ChowlaDraft
