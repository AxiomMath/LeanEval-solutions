module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.RS06.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Closure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Normal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Resolve
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron route, node L2: a regular projective model over `ℙ¹`

Let `k` be algebraically closed of characteristic `0` and let `π : T ⟶ U` be as in
`KLOS.Neron.Setting` (`U ⊊ ℙ¹_k` open, `π` smooth projective of relative dimension one with
geometrically connected fibres).  `exists_regularProjectiveModel` produces a regular integral
projective `k`-surface `S`, a morphism `p : S ⟶ ℙ¹_k` with `p_* 𝒪_S = 𝒪_{ℙ¹}` and an open
immersion `ι : T ⟶ S` identifying `T` with `p⁻¹(U)`.

## Plan

* **(L2.a)** `T` is integral (smooth over integral `U` with connected fibres).
* **(L2.b)** `π` projective gives `T ↪ ℙᴺ_U ↪ ℙᴺ_k × ℙ¹`; `S₀` := scheme-theoretic closure of the
  image: integral, projective over `k`, `T = S₀ ×_{ℙ¹} U` open in `S₀`, `p₀ = pr₂`.
* **(L2.c)** `S₁` := normalisation of `S₀` (finite birational; unchanged over `U` since `T` is
  smooth hence normal).  `S₁` is `NPVar`: normal, projective, `k` algebraically closed in `K(S₁)`
  (generic fibre of `T → U` is geometrically connected & geometrically integral).
* **(L2.d)** `exists_surfaceResolutionData` resolves `S₁` by `S` (smooth projective, iso over the
  regular locus ⊇ `T`) so `T ⊆ S` open, `S` regular.
* **(L2.e)** `p_* 𝒪_S = 𝒪_{ℙ¹}`: `p_*𝒪_S` is a finite birational `𝒪_{ℙ¹}`-algebra inside
  `K(S)`, hence equals the integral closure of `𝒪_{ℙ¹}` in `K(S)`, and `k(t)` is algebraically
  closed in `K(S) = K(T)`.  Over a normal base this is `𝒪_{ℙ¹}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

section Leaves

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **Leaf L2.2 (steps (a)-(c) of the plan).** A *normal* projective model `S₁` of `T` over `ℙ¹`
containing `T` as `p₁⁻¹(U)`, with `p₁_* 𝒪_{S₁} = 𝒪_{ℙ¹}`. -/
theorem exists_normalModel (h : GSetting k Cb U T cb j π) :
    ∃ (S₁ : Scheme.{u}) (f₁ : S₁ ⟶ Spec (.of k)) (p₁ : S₁ ⟶ Cb) (ι₁ : T ⟶ S₁)
      (_ : NPVar S₁ k f₁),
      p₁ ≫ cb = f₁ ∧ IsOpenImmersion ι₁ ∧ IsPullback ι₁ π p₁ j ∧
      (∀ V : Cb.Opens, Function.Bijective (p₁.app V).hom) ∧
      topologicalKrullDim S₁ = 2 := by
  obtain ⟨S₀, f₀, p₀, ι₀, hI, hproj, hp₀, hι₀, hpb, hD, hdim⟩ := exists_projectiveCompactification h
  haveI := hI
  haveI := hι₀
  haveI := hD
  obtain ⟨S₁, f₁, p₁, ι₁, hS, h1, h2, h3, h4, h5⟩ :=
    exists_normalModel_of_compactification h hproj hp₀ hpb hdim
  exact ⟨S₁, f₁, p₁, ι₁, hS, h1, h2, h3, h4, h5⟩

/-- **Leaf L2.5.** A smooth `k`-scheme is regular. -/
theorem isRegular_of_smooth {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] :
    AlgebraicGeometry.IsRegular X :=
  isRegular_of_smooth_over_field f

end Leaves

/-- **Node L2.** A regular projective model over `ℙ¹` of a smooth projective family of curves. -/
theorem exists_regularProjectiveModel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U} (h : GSetting k Cb U T cb j π) :
    ∃ (S : Scheme.{u}) (f : S ⟶ Spec (.of k)) (p : S ⟶ Cb) (ι : T ⟶ S),
      IsIntegral S ∧ AlgebraicGeometry.IsRegular S ∧
      KLOS.LeanEvalDefs.IsProjectiveHom f ∧
      p ≫ cb = f ∧ IsOpenImmersion ι ∧ IsPullback ι π p j ∧ Flat p ∧
      ∀ V : Cb.Opens, Function.Bijective (p.app V).hom := by
  obtain ⟨S₁, f₁, p₁, ι₁, hS, hp₁, hι₁, hpb, hbij, hdim₁⟩ := exists_normalModel h
  obtain ⟨Xt, π', hres⟩ := exists_isResolution hS hdim₁
  haveI := hι₁
  haveI := hres.isIntegral
  haveI := hres.smooth
  have hOreg := isRegular_opensRange h ι₁
  set O := ι₁.opensRange with hO
  haveI : IsIso (π' ∣_ O) := hres.iso_over_regular _ hOreg
  let e : T ≅ O.toScheme := ι₁.isoOpensRange
  have he : e.hom ≫ O.ι = ι₁ := Scheme.Hom.isoOpensRange_hom_ι ι₁
  let g : (π' ⁻¹ᵁ O).toScheme ⟶ O.toScheme := π' ∣_ O
  have hg : g ≫ O.ι = (π' ⁻¹ᵁ O).ι ≫ π' := by simp [g]
  let ι : T ⟶ Xt := e.hom ≫ inv g ≫ (π' ⁻¹ᵁ O).ι
  have hιπ : ι ≫ π' = ι₁ := by
    simp only [ι, Category.assoc]
    rw [← hg]; simp [he]
  have hpb' : IsPullback ι (𝟙 T) π' ι₁ := by
    refine (isPullback_morphismRestrict π' O).flip.of_iso
      ((asIso g).trans e.symm) (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [ι]
    · simp [g]
    · simp
    · simp [← he]
  have hpb'' : IsPullback ι π (π' ≫ p₁) j := by
    simpa using hpb'.paste_vert hpb
  have hreg : AlgebraicGeometry.IsRegular Xt := isRegular_of_smooth (π' ≫ f₁)
  haveI : IsIntegral Xt := hres.isIntegral
  refine ⟨Xt, π' ≫ f₁, π' ≫ p₁, ι, hres.isIntegral, hreg, hres.projective, ?_, inferInstance,
    hpb'', ?_, ?_⟩
  · rw [Category.assoc, hp₁]
  · haveI : IsDominant (π' ≫ p₁) := isDominant_of_isPullback h _ ι hpb''
    exact flat_of_isDominant_curve h _
  · intro V
    rw [Scheme.Hom.comp_app]
    exact (bijective_app_resolution hS hres _).comp (hbij V)

end KLOS.Descent.Lnt

end
