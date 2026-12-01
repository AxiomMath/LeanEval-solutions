module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L5
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_FamAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux

set_option maxSynthPendingDepth 3

/-!
# Leaf L4 of route R2: invariance of the classifying maps under the cover

`RelPicR2.poincare_galois_invariance` (L4) says that the classifying maps `cls_β`, `cls_β'` of the
Poincaré bundle agree for two field points `β, β' : B → L` of the cover over the same `A'`-point.

**Reduction proved here.**  Put `R = B ⊗_{A'_a} B` (finite étale over `A'_a`; it contains the
diagonal component `Δ` and the "conjugate" component `Y'`), `i₁, i₂ : B → R` the two inclusions.
A pair `(β, β')` over the same `A'`-point is the same thing as a field point `γ : R → L`
(`β = γ ∘ i₁`, `β' = γ ∘ i₂`).  So L4 (even with `s' = 1`) follows from the single geometric leaf
`cls_eq_of_generic_pair`, which is the "generic ⟹ everywhere" statement for the two pullbacks
`i₁^*PB`, `i₂^*PB` on the étale (hence regular) base `Spec R`; the diagonal component `Δ` needs no
separate treatment.

**The leaf.**  `R` is étale over the Dedekind ring `A'_a`, so every minimal prime `𝔭` of `R`
lies over the generic point and `R/𝔭` is a regular domain; `𝒥_{R/𝔭}` is then integral and regular
(`𝒥` abelian scheme), and `N = i₁^*PB ⊗ i₂^*PB^{-1}` on `T_R ×_R 𝒥_R → 𝒥_R` is trivial on the
generic fibre (hypothesis, at the tautological point of `𝒥(κ(ζ))`, `ζ` the generic point of
`𝒥_{R/𝔭}`).  By the generalisation of `pic_trivial_on_fibres` to the regular integral base
`𝒥_{R/𝔭}` (vertical divisors are pulled back from Weil divisors of the base, which is locally
factorial), `N` is trivial on every fibre, i.e. `cls_{γ∘i₁} = cls_{γ∘i₂}` at every field point `γ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

section L4

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(L4-core, NAMED LEAF) generic ⟹ everywhere for two pullbacks of the Poincaré bundle.**
See the module docstring.  `R` is étale over `A'_a` with two `A'_a`-algebra maps
`i₁, i₂ : B → R`; if the classifying maps of `PB` along `γ ∘ i₁` and `γ ∘ i₂` agree at every
*generic* (`ψ` injective, essentially finite type) field point `γ : R → L`, they agree at every
field point. -/
theorem cls_eq_of_generic_pair (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    (R : Type u) [CommRing R] [Algebra (Localization.Away P.cov.a) R]
    [Algebra.Etale (Localization.Away P.cov.a) R]
    (i₁ i₂ : P.cov.B →ₐ[Localization.Away P.cov.a] R)
    (hgen : ∀ {L : Type u} [Field L] (γ : R →+* L) (ψ : Ab' →+* L)
        (hβ : (γ.comp (i₁ : P.cov.B →+* R)).comp
          (algebraMap (Ab') P.cov.B) = ψ)
        (hβ' : (γ.comp (i₂ : P.cov.B →+* R)).comp
          (algebraMap (Ab') P.cov.B) = ψ),
        Function.Injective ψ → EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 P.PB (γ.comp (i₁ : P.cov.B →+* R)) ψ hβ b =
            clsFor c' π 𝒥 P.PB (γ.comp (i₂ : P.cov.B →+* R)) ψ hβ' b)
    {L : Type u} [Field L] (γ : R →+* L) (ψ : Ab' →+* L)
    (hβ : (γ.comp (i₁ : P.cov.B →+* R)).comp (algebraMap (Ab') P.cov.B) = ψ)
    (hβ' : (γ.comp (i₂ : P.cov.B →+* R)).comp (algebraMap (Ab') P.cov.B) = ψ)
    (b : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 P.PB (γ.comp (i₁ : P.cov.B →+* R)) ψ hβ b =
      clsFor c' π 𝒥 P.PB (γ.comp (i₂ : P.cov.B →+* R)) ψ hβ' b := by
  haveI : IsDomain (Localization.Away P.cov.a) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors P.cov.ha)
  haveI : IsRegularRing (Localization.Away P.cov.a) :=
    isRegularRing_of_isLocalization Ab' (Submonoid.powers P.cov.a) _
  obtain ⟨D, _, _, _, _, _, q, γ', hq, hγ, hinjD⟩ := KLOS.Neron.Spec.R2.L6.exists_domain_factor_reg
    (A₀ := Localization.Away P.cov.a) R γ
  subst hγ
  letI : Algebra (Ab') D := ((algebraMap (Localization.Away P.cov.a) D).comp
    (algebraMap (Ab') (Localization.Away P.cov.a))).toAlgebra
  haveI : IsScalarTower (Ab') (Localization.Away P.cov.a) D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType (Ab') (Localization.Away P.cov.a) :=
    inferInstance
  haveI : Algebra.FiniteType (Ab') D :=
    Algebra.FiniteType.trans (S := Localization.Away P.cov.a) ‹_› ‹_›
  have hinj : Function.Injective (algebraMap (Ab') D) :=
    hinjD.comp (IsLocalization.injective (Localization.Away P.cov.a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors P.cov.ha))
  exact L4Aux.core c' 𝒥 h P.PB hinj
    ((q.comp i₁).restrictScalars (Ab'))
    ((q.comp i₂).restrictScalars (Ab'))
    (fun {L'} _ γ'' ψ' hβ₁ hβ₂ hi he b' => hgen (γ''.comp q.toRingHom) ψ' hβ₁ hβ₂ hi he b')
    γ' ψ hβ hβ' b

/-- **(L4) proved from `cls_eq_of_generic_pair`** (with `s' = 1`).  Same statement as
`RelPicR2.poincare_galois_invariance` (plus the `Setting` hypothesis, without which it is false),
which cannot be used there because this file imports that one. -/
theorem poincare_galois_invariance (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥) :
    ∃ s' : Ab', s' ≠ 0 ∧
      ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L)
        (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
        (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
        β (algebraMap (Ab') P.cov.B s') ≠ 0 →
        β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
        ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro L _ β β' ψ hβ hβ' _ _ b
  have key : ∃ γ : P.cov.B ⊗[Localization.Away P.cov.a] P.cov.B →+* L,
      γ.comp (Algebra.TensorProduct.includeLeft : P.cov.B →ₐ[Localization.Away P.cov.a] _).toRingHom
        = β ∧
      γ.comp (Algebra.TensorProduct.includeRight : P.cov.B →ₐ[Localization.Away P.cov.a] _).toRingHom
        = β' := by
    letI : Algebra (Localization.Away P.cov.a) L :=
      (β.comp (algebraMap (Localization.Away P.cov.a) P.cov.B)).toAlgebra
    have hββ' : β.comp (algebraMap (Localization.Away P.cov.a) P.cov.B) =
        β'.comp (algebraMap (Localization.Away P.cov.a) P.cov.B) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers P.cov.a)
      rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      rw [hβ, hβ']
    let β₁ : P.cov.B →ₐ[Localization.Away P.cov.a] L :=
      { toRingHom := β, commutes' := fun _ => rfl }
    let β₂ : P.cov.B →ₐ[Localization.Away P.cov.a] L :=
      { toRingHom := β', commutes' := fun x => by
          change β' (algebraMap _ P.cov.B x) = β (algebraMap _ P.cov.B x)
          exact (RingHom.congr_fun hββ' x).symm }
    let γ : P.cov.B ⊗[Localization.Away P.cov.a] P.cov.B →ₐ[Localization.Away P.cov.a] L :=
      Algebra.TensorProduct.lift β₁ β₂ (fun _ _ => Commute.all _ _)
    refine ⟨γ, ?_, ?_⟩
    · ext x; simp [γ, β₁]
    · ext x; simp [γ, β₂]
  obtain ⟨γ, h1, h2⟩ := key
  subst h1 h2
  haveI : Algebra.Etale (Localization.Away P.cov.a) (P.cov.B ⊗[Localization.Away P.cov.a] P.cov.B) :=
    Algebra.Etale.comp (Localization.Away P.cov.a) P.cov.B _
  refine cls_eq_of_generic_pair h P (P.cov.B ⊗[Localization.Away P.cov.a] P.cov.B)
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight ?_ γ ψ hβ hβ' b
  intro L' _ γ' ψ' hβ₁ hβ₁' hinj hess b'
  exact P.genericInv _ _ ψ' hβ₁ hβ₁' hinj hess b'

end L4

end KLOS.Neron.Spec.G.R2

end
