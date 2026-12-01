module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG1c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_FamAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux

set_option maxSynthPendingDepth 3

/-!
# Spreading a field point of an abelian scheme to a family over a regular domain

A field point `y ∈ 𝒥(ψ)` of an abelian scheme over a regular domain `A` is the specialization of
a point `σ ∈ 𝒥(D)` over a finitely generated regular `A`-domain `D ⊇ A`, namely the tautological
point of an affine open of `𝒥` containing the image of `y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.Neron.Spec (PtsAt EssFT)

/-- A field-valued point of a scheme locally of finite type over `Spec A` factors through an
affine open `Spec R` with `R` a finitely generated `A`-algebra (variant of `exists_affine_factor`
recording that the chart is an open immersion). -/
theorem exists_affine_chart {A M : Type u} [CommRing A] [Field M] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType q] (ψ : A →+* M)
    (b : Spec (CommRingCat.of M) ⟶ X) (hb : b ≫ q = Spec.map (CommRingCat.ofHom ψ)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R), Algebra.FiniteType A R ∧
      ∃ (θ : R →+* M) (j : Spec (CommRingCat.of R) ⟶ X),
        IsOpenImmersion j ∧ θ.comp (algebraMap A R) = ψ ∧
          j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A R)) ∧
          b = Spec.map (CommRingCat.ofHom θ) ≫ j := by
  obtain ⟨i, y, hy⟩ := X.affineCover.exists_eq (b (IsLocalRing.closedPoint M))
  set W := X.affineCover.X i with hW
  set f := X.affineCover.f i with hf
  have hrange : Set.range b ⊆ Set.range f := by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = IsLocalRing.closedPoint M := Subsingleton.elim _ _
    exact ⟨_, hy⟩
  let g : Spec (CommRingCat.of M) ⟶ W := IsOpenImmersion.lift f b hrange
  have hg : g ≫ f = b := IsOpenImmersion.lift_fac f b hrange
  obtain ⟨θ', hθ'⟩ := Spec.map_surjective (g ≫ W.isoSpec.hom)
  obtain ⟨α, hα⟩ := Spec.map_surjective (W.isoSpec.inv ≫ f ≫ q)
  have hLFT : LocallyOfFiniteType (Spec.map α) := by rw [hα]; infer_instance
  have hft : α.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLFT
  letI : Algebra A Γ(W, ⊤) := α.hom.toAlgebra
  refine ⟨Γ(W, ⊤), inferInstance, inferInstance, hft, θ'.hom, W.isoSpec.inv ≫ f, inferInstance, ?_, ?_, ?_⟩
  · have h1 : Spec.map (α ≫ θ') = Spec.map (CommRingCat.ofHom ψ) := by
      rw [Spec.map_comp, hθ', hα, ← hb, ← hg]; simp
    have h2 := Spec.map_injective h1
    exact congrArg (fun m => m.hom) h2
  · have e : CommRingCat.ofHom (algebraMap A Γ(W, ⊤)) = α := rfl
    rw [e, hα]; simp
  · have e : Spec.map (CommRingCat.ofHom θ'.hom) = Spec.map θ' := rfl
    rw [e, hθ', ← hg]; simp

open KLOS.Neron.Spec.R2.L4Aux in
/-- A field point of a smooth algebra over a regular domain factors through a regular domain of
finite type, receiving an injective structure map. -/
theorem exists_domain_factor_smooth {A₀ : Type u} [CommRing A₀] [IsDomain A₀] [IsRegularRing A₀]
    (R : Type u) [CommRing R] [Algebra A₀ R] [Algebra.Smooth A₀ R] {L : Type u} [Field L]
    (γ : R →+* L) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsRegularRing D) (_ : Algebra A₀ D)
      (_ : Algebra.FiniteType A₀ D) (q : R →ₐ[A₀] D) (γ' : D →+* L),
      Function.Surjective q ∧ γ'.comp q.toRingHom = γ ∧ Function.Injective (algebraMap A₀ D) := by
  haveI : IsRegularRing R := Algebra.isRegularRing_of_smooth A₀ R
  haveI : (RingHom.ker γ).IsPrime := RingHom.ker_isPrime γ
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ RingHom.ker γ)
  haveI : 𝔭.IsPrime := h𝔭.1.1
  haveI : Algebra.FiniteType A₀ R := inferInstance
  have hflat : Module.Flat A₀ R := inferInstance
  have hcomap : 𝔭.comap (algebraMap A₀ R) = ⊥ := by
    haveI : 𝔭.LiesOver (𝔭.under A₀) := ⟨rfl⟩
    obtain ⟨P, hP, hPp, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := A₀) (S := R)
      (p := ⊥) (q := 𝔭.under A₀) 𝔭 bot_le
    have h2 : 𝔭 ≤ P := h𝔭.2 ⟨hPp, (bot_le : (⊥ : Ideal R) ≤ P)⟩ hP
    have h3 : P.under A₀ = ⊥ := hPo.over.symm
    exact le_bot_iff.1 (h3 ▸ Ideal.comap_mono h2)
  refine ⟨R ⧸ 𝔭, inferInstance, Ideal.Quotient.isDomain 𝔭, isRegularRing_quotient_minimalPrime R 𝔭 h𝔭,
    inferInstance, Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A₀ 𝔭) Ideal.Quotient.mk_surjective,
    Ideal.Quotient.mkₐ A₀ 𝔭, Ideal.Quotient.lift 𝔭 γ (fun x hx => hle hx), Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · ext x
    exact Ideal.Quotient.lift_mk (I := 𝔭) (f := γ) (H := fun x hx => hle hx) (a := x)
  · intro x y hxy
    have : algebraMap A₀ R (x - y) ∈ 𝔭 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.2 hxy
    have h4 : x - y ∈ 𝔭.comap (algebraMap A₀ R) := this
    rw [hcomap] at h4
    exact sub_eq_zero.1 h4

/-- **Spreading out a field point.** -/
theorem exists_spread_point {A : Type u} [CommRing A] [IsDomain A] [IsRegularRing A]
    (𝒥 : Over (Spec (CommRingCat.of A))) [GrpObj 𝒥] [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    {L : Type u} [Field L] (ψ : A →+* L) (y : PtsAt 𝒥 ψ) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsRegularRing D) (_ : Algebra A D)
      (_ : Algebra.FiniteType A D), Function.Injective (algebraMap A D) ∧
      ∃ (γ : D →+* L) (hγ : γ.comp (algebraMap A D) = ψ) (σ : PtsAt 𝒥 (algebraMap A D)),
        PtsAt.map 𝒥 γ hγ σ = y := by
  haveI : Smooth 𝒥.hom := KLOS.Neron.Spec.G.R2.L4Aux.abelianScheme_smooth 𝒥
  haveI : LocallyOfFiniteType 𝒥.hom := inferInstance
  have hb : y.left ≫ 𝒥.hom = Spec.map (CommRingCat.ofHom ψ) := by
    simpa using Over.w y
  obtain ⟨R, _, _, hR, θ, j, hjo, hθ, hj, hbj⟩ := exists_affine_chart 𝒥.hom ψ y.left hb
  haveI := hjo
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap A R))) := by
    rw [← hj]; infer_instance
  haveI : Algebra.Smooth A R := by
    have h2 : RingHom.Smooth (algebraMap A R) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp this
    have e : (algebraMap A R).toAlgebra = ‹Algebra A R› := Algebra.algebra_ext _ _ (fun _ => rfl)
    unfold RingHom.Smooth at h2
    rwa [e] at h2
  obtain ⟨D, _, _, _, _, hD, q, γ', hq, hγ', hinj⟩ := exists_domain_factor_smooth (A₀ := A) R θ
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hinj, γ', ?_,
    Over.homMk (Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j) ?_, ?_⟩
  · have : γ'.comp (algebraMap A D) = γ'.comp (q.toRingHom.comp (algebraMap A R)) := by
      rw [← q.comp_algebraMap]; rfl
    rw [this, ← RingHom.comp_assoc, hγ', hθ]
  · simp only [Over.mk_hom, Category.assoc, hj, ← Spec.map_comp]
    congr 1
    ext x
    exact q.commutes x
  · apply Over.OverMorphism.ext
    have e : γ'.comp q.toRingHom = θ := hγ'
    show Spec.map (CommRingCat.ofHom γ') ≫ Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j = y.left
    rw [← Category.assoc, ← Spec.map_comp, hbj]
    congr 2
    ext x
    exact congrArg (fun m => m x) e

end KLOS.Neron.Spec.G.R2.Export

end
