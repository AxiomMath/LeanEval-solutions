module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.TensorProduct.Quotient

set_option maxSynthPendingDepth 3

/-!
# Uniformizers in the stalks of the special fibre of a flat morphism to a Dedekind scheme

If `f : X ⟶ Spec A` is flat, `A` Dedekind, and the scheme-theoretic fibre of `f` over a closed point
`s = f x` is integral, then the maximal ideal of `𝒪_{X,x}` contains a nonzero `π` with `(π)` prime
(`exists_uniformizer_stalk_of_fiber`).
-/

@[expose] public section

open TensorProduct

theorem Ideal.isPrime_map_of_isDomain_fiber (A C : Type*) [CommRing A] [CommRing C] [Algebra A C]
    (P : Ideal A) [P.IsMaximal] (h : IsDomain (P.Fiber C)) :
    (P.map (algebraMap A C)).IsPrime := by
  have e1 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot C P
  let e2 : C ⊗[A] (A ⧸ P) ≃ₐ[A] P.Fiber C :=
    (Algebra.TensorProduct.comm A C (A ⧸ P)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ P) P.ResidueField)
        P.bijective_algebraMap_quotient_residueField) AlgEquiv.refl)
  have : IsDomain (C ⧸ P.map (algebraMap A C)) := by
    refine (e1.toRingEquiv.trans e2.toRingEquiv).toMulEquiv.isDomain
  exact Ideal.Quotient.isDomain_iff_prime _ |>.1 this

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem isIntegral_fiber_comp_of_isOpenImmersion {X Y U : Scheme.{u}} (f : X ⟶ Y) (ι : U ⟶ X)
    [IsOpenImmersion ι] (y : Y) (hy : y ∈ Set.range (ι ≫ f))
    [AlgebraicGeometry.IsIntegral (f.fiber y)] :
    AlgebraicGeometry.IsIntegral ((ι ≫ f).fiber y) := by
  let k := Y.fromSpecResidueField y
  obtain ⟨m, hm1, hm2⟩ : ∃ m : pullback (ι ≫ f) k ⟶ pullback f k,
      m ≫ pullback.snd f k = pullback.snd (ι ≫ f) k ∧
      m ≫ pullback.fst f k = pullback.fst (ι ≫ f) k ≫ ι :=
    ⟨pullback.lift (pullback.fst (ι ≫ f) k ≫ ι) (pullback.snd (ι ≫ f) k) (by simp
      [pullback.condition]), pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have hpb : IsPullback m (pullback.fst (ι ≫ f) k) (pullback.fst f k) ι := by
    refine IsPullback.of_right (h₁₁ := m) (h₁₂ := pullback.snd f k) (h₂₂ := f) ?_ hm2
      (IsPullback.of_hasPullback f k).flip
    rw [hm1]; simpa using (IsPullback.of_hasPullback (ι ≫ f) k).flip
  have hm : IsOpenImmersion m := MorphismProperty.of_isPullback hpb.flip inferInstance
  haveI : Nonempty ↑(pullback (ι ≫ f) k) := by
    refine not_isEmpty_iff.1 fun hne => ?_
    have := (Scheme.isEmpty_pullback_iff (f := ι ≫ f) (g := k)).1 hne
    simp only [k, Scheme.range_fromSpecResidueField] at this
    exact Set.disjoint_singleton_right.1 this hy
  haveI : AlgebraicGeometry.IsIntegral (pullback f k) := inferInstanceAs
    (AlgebraicGeometry.IsIntegral (f.fiber y))
  haveI : Nonempty ↑((ι ≫ f).fiber y) := ‹Nonempty ↑(pullback (ι ≫ f) k)›
  exact @isIntegral_of_isOpenImmersion _ _ m hm _ _

theorem isDomain_fiber_of_openImmersion {X : Scheme.{u}} {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (f : X ⟶ Spec (.of A)) (ι : Spec (.of C) ⟶ X) [IsOpenImmersion ι]
    (h : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A C))) (p : PrimeSpectrum A)
    (hp : p ∈ Set.range (ι ≫ f)) [AlgebraicGeometry.IsIntegral (f.fiber p)] :
    IsDomain (p.asIdeal.Fiber C) := by
  haveI := isIntegral_fiber_comp_of_isOpenImmersion f ι p hp
  have e := Spec.fiberToSpecResidueFieldIso A C p
  let e1 : (Spec.map (CommRingCat.ofHom (algebraMap A C))).fiber p ≅
      Spec (.of (p.asIdeal.Fiber C)) := Arrow.leftFunc.mapIso e
  haveI : AlgebraicGeometry.IsIntegral ((Spec.map (CommRingCat.ofHom (algebraMap A C))).fiber p) := by
    rw [← h]; assumption
  haveI : AlgebraicGeometry.IsIntegral (Spec (.of (p.asIdeal.Fiber C))) :=
    IsIntegral.of_isIso e1.hom
  exact (affine_isIntegral_iff _).1 this

theorem Ideal.exists_gen_of_dedekind {A : Type*} [CommRing A] [IsDomain A] [IsDedekindDomain A]
    (P : Ideal A) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ π0 ∈ P, ∀ p ∈ P, ∃ a b : A, b ∉ P ∧ p * b = π0 * a := by
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP0
    (Localization.AtPrime P)
  haveI : IsPrincipalIdealRing (Localization.AtPrime P) := inferInstance
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal
    (IsLocalRing.maximalIdeal (Localization.AtPrime P))).principal
  obtain ⟨⟨π0, s⟩, hs⟩ := IsLocalization.surj P.primeCompl g
  have hg_mem : g ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [hg]; exact Submodule.mem_span_singleton_self g
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime P)) :=
    IsLocalization.injective _ (primeCompl_le_nonZeroDivisors P)
  refine ⟨π0, ?_, fun p hp => ?_⟩
  · rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P, ← hs]
    exact Ideal.mul_mem_right _ _ hg_mem
  · have hpm : algebraMap A (Localization.AtPrime P) p ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P p).2 hp
    rw [hg, Submodule.mem_span_singleton] at hpm
    obtain ⟨r, hr⟩ := hpm
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl r
    refine ⟨a, b * s, P.primeCompl.mul_mem b.2 s.2, hinj ?_⟩
    simp only [map_mul]
    have : algebraMap A (Localization.AtPrime P) π0 =
        g * algebraMap A (Localization.AtPrime P) s := hs.symm
    rw [this, ← hab, ← hr]
    simp only [smul_eq_mul]
    ring

theorem exists_uniformizer_stalk_of_fiber {A : Type u} [CommRing A] [IsDomain A]
    [IsDedekindDomain A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [Flat f] (x : X)
    (hx : (f x).asIdeal ≠ ⊥) [AlgebraicGeometry.IsIntegral (f.fiber (f x))] :
    ∃ π ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), π ≠ 0 ∧ (Ideal.span {π}).IsPrime := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  letI : Algebra A Γ(X, U) := ψ.hom.toAlgebra
  have h : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U))) := hψ.symm
  let q : PrimeSpectrum Γ(X, U) := hU.primeIdealOf ⟨x, hxU⟩
  let q' : Spec (CommRingCat.of Γ(X, U)) := q
  have hqx : hU.fromSpec q' = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hpq : f x = PrimeSpectrum.comap (algebraMap A Γ(X, U)) q := by
    rw [← hqx]
    have := congrArg (fun g => g q') h
    exact this
  have hPq : (f x).asIdeal = q.asIdeal.comap (algebraMap A Γ(X, U)) := by rw [hpq]; rfl
  haveI : (f x).asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hx (f x).isPrime
  have hdom : IsDomain ((f x).asIdeal.Fiber Γ(X, U)) :=
    isDomain_fiber_of_openImmersion f hU.fromSpec h (f x) ⟨q', (Scheme.Hom.comp_apply _ _ _).trans (congrArg f hqx)⟩
  have hI := Ideal.isPrime_map_of_isDomain_fiber A Γ(X, U) (f x).asIdeal hdom
  letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set Γ(X, U))
      (Ideal.map (algebraMap A Γ(X, U)) (f x).asIdeal : Set Γ(X, U)) := by
    rw [Set.disjoint_left]
    intro c hc hc'
    have : Ideal.map (algebraMap A Γ(X, U)) (f x).asIdeal ≤ q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, ← hPq]
    exact hc (this hc')
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl
    (X.presheaf.stalk x) _ hI hdisj
  -- flatness
  have hflat : (algebraMap A Γ(X, U)).Flat := by
    haveI : Flat (hU.fromSpec ≫ f) := inferInstance
    rw [h] at this
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).1 this
  obtain ⟨π0, hπ0P, hπ0⟩ := Ideal.exists_gen_of_dedekind (f x).asIdeal hx
  set φ : A →+* (X.presheaf.stalk x) := (algebraMap Γ(X, U) (X.presheaf.stalk x)).comp (algebraMap A Γ(X, U)) with hφ
  have hunit : ∀ b : A, b ∉ (f x).asIdeal → IsUnit (φ b) := by
    intro b hb
    by_contra hnu
    apply hb
    rw [hPq]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) q.asIdeal _).1 (by
      simpa [hφ] using hnu)
  have hmap : Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) (Ideal.map (algebraMap A Γ(X, U)) (f x).asIdeal) =
      Ideal.span {φ π0} := by
    rw [Ideal.map_map]
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hπ0P))
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    obtain ⟨a, b, hb, hpb⟩ := hπ0 p hp
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    have := congrArg φ hpb
    simp only [map_mul] at this
    exact (IsUnit.dvd_mul_right (hunit b hb)).1 ⟨φ a, this⟩
  refine ⟨φ π0, ?_, ?_, ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) q.asIdeal _).2 (by have := hπ0P; rw [hPq] at this; exact this)
  · letI : Algebra A (X.presheaf.stalk x) := φ.toAlgebra
    haveI : IsScalarTower A Γ(X, U) (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Module.Flat A Γ(X, U) := RingHom.flat_algebraMap_iff.1 hflat
    haveI : Module.Flat Γ(X, U) (X.presheaf.stalk x) := IsLocalization.flat (X.presheaf.stalk x) q.asIdeal.primeCompl
    haveI : Module.Flat A (X.presheaf.stalk x) := Module.Flat.trans A Γ(X, U) (X.presheaf.stalk x)
    have hπ00 : π0 ≠ 0 := by
      rintro rfl
      apply hx
      rw [eq_bot_iff]
      intro p hp
      obtain ⟨a, b, hb, hpb⟩ := hπ0 p hp
      have : p * b = 0 := by simpa using hpb
      exact (mul_eq_zero.1 this).resolve_right (fun h0 => hb (h0 ▸ Ideal.zero_mem _))
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := (X.presheaf.stalk x))
      (mem_nonZeroDivisors_of_ne_zero hπ00)
    intro h0
    have : π0 • (1 : (X.presheaf.stalk x)) = π0 • (0 : (X.presheaf.stalk x)) := by
      rw [smul_zero, Algebra.smul_def, mul_one]; exact h0
    exact one_ne_zero (hreg this)
  · rw [← hmap]; exact hprime
