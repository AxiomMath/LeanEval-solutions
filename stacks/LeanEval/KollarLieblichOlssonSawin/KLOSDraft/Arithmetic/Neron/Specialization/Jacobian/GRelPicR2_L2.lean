module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Cls
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L2Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PoincareSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Bridge

set_option maxSynthPendingDepth 3

/-!
# L2: `exists_poincareData` — assembly

Given a cover `cov` with section (L1), the generic Poincaré bundle `PB_K` on `X_{B_K}`
(`B_K = B ⊗_{A'} K`, EXTERNAL `exists_generic_poincare`) is spread out to `X_{B[1/t]}` by
`exists_spread_picard` (EXTERNAL, EGA IV 8.5.2) and the cover is replaced by `B[1/t]`
(`shrink_ring`).  The generic conditions for `B[1/t]` follow from those for `B_K` by the
naturality of the classifying maps (`clsFor_natural`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

section Generic

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- `B_K = B ⊗_{A'} Frac A'`, the generic fibre of a cover. -/
abbrev BK {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {p : U ⟶ Spec (CommRingCat.of k)} {c : Chart p Ab} (cov : CoverData c π) : Type u :=
  Localization (Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab)))

/-- **(EXTERNAL) The generic Poincaré bundle** on the generic fibre `X_{B_K} = T_{B_K} ×_{B_K} 𝒥_{B_K}`
of a cover with section.  `B_K` is a finite étale `K`-algebra, `T_{B_K}` has the section `σ_K`, and
`𝒥_{B_K}` is (via `E`, `GenericIso`) the base change of the Jacobian `G.J = Pic⁰_{T_K/K}`, which
represents the point-free degree-zero Picard functor (`Pless`, PIC-1): the universal bundle,
rigidified along `σ_K`, is a line bundle `PBK` on `X_{B_K}` whose classifying maps `cls_β`
(`β : B_K → L`, `L/K` ess. fin. type) satisfy `aj_β ∘ cls_β = id_{𝒥(L)}` for the Abel–Jacobi map `aj`
of `G` — hence are group isomorphisms onto `Pic⁰(T_L)` (injectivity of `aj`, surjectivity since `T_L`
has the point `σ ∘ β`) and are independent of `β` over a given `K`-point `ψ` (injectivity of `aj`).
Needs: `𝒥_K ≅ G.J` as schemes (Yoneda on ess. f.t. field points of abelian varieties). -/
theorem exists_generic_poincare [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) (cov : CoverData c' π) :
    ∃ PBK : (prodScheme c' π 𝒥 (BK cov)).picardGroup,
      (∀ {L : Type u} [Field L] (β : BK cov →+* L),
        EssFT (β.comp (algebraMap (Ab') (BK cov))) → GoodAt c' π 𝒥 PBK β) ∧
      (∀ {L : Type u} [Field L] (β β' : BK cov →+* L) (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap (Ab') (BK cov)) = ψ)
        (hβ' : β'.comp (algebraMap (Ab') (BK cov)) = ψ),
        EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 PBK β ψ hβ b = clsFor c' π 𝒥 PBK β' ψ hβ' b) :=
  Gen.exists_generic_poincare_cov h c G c' g hg hc 𝒥 E cov

/-- `exists_generic_poincare` together with the AJ-compatibility `aj_G ∘ cls_β = E` of the bundle. -/
theorem exists_generic_poincare_compat [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) (cov : CoverData c' π) :
    ∃ PBK : (prodScheme c' π 𝒥 (BK cov)).picardGroup,
      Gen.AJCompat c c' π g hc G 𝒥 E PBK ∧
      (∀ {L : Type u} [Field L] (β : BK cov →+* L),
        EssFT (β.comp (algebraMap (Ab') (BK cov))) → GoodAt c' π 𝒥 PBK β) ∧
      (∀ {L : Type u} [Field L] (β β' : BK cov →+* L) (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap (Ab') (BK cov)) = ψ)
        (hβ' : β'.comp (algebraMap (Ab') (BK cov)) = ψ),
        EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
          clsFor c' π 𝒥 PBK β ψ hβ b = clsFor c' π 𝒥 PBK β' ψ hβ' b) :=
  Gen.exists_generic_poincare_cov_compat h c G c' g hg hc 𝒥 E cov

end Generic

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  {L : Type u} [Field L]

/-- `GoodAt` as a condition on the function `b ↦ cls_β(b)` only (with `ψ = β ∘ ψ₀`). -/
def GoodFun (ψ : Ab →+* L) (F : PtsAt 𝒥 ψ → (baseFibre c π ψ).picardGroup) :
    Prop :=
  (∀ b, F b ∈ picDegZero (baseFibreπ c π ψ)) ∧ (∀ b b', F (b * b') = F b + F b') ∧
  Function.Injective F ∧ ∀ x ∈ picDegZero (baseFibreπ c π ψ), ∃ b, F b = x

theorem goodAt_iff {R : Type u} [CommRing R] [Algebra (Ab) R]
    (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* L) :
    GoodAt c π 𝒥 PB β ↔
      GoodFun c π 𝒥 (β.comp (algebraMap (Ab) R)) (cls c π 𝒥 PB β) :=
  Iff.rfl

theorem goodFun_congr {ψ : Ab →+* L}
    {F F' : PtsAt 𝒥 ψ → (baseFibre c π ψ).picardGroup} (h : ∀ b, F b = F' b) :
    GoodFun c π 𝒥 ψ F → GoodFun c π 𝒥 ψ F' := by
  have : F = F' := funext h
  subst this; exact id

/-- transport of `GoodFun` along `ψ = ψ'` is trivial: `GoodAt` for two points `β₁, β₂` over the same
`ψ` with the same classifying function. -/
theorem goodAt_of_clsFor_eq {R₁ R₂ : Type u} [CommRing R₁] [Algebra (Ab) R₁]
    [CommRing R₂] [Algebra (Ab) R₂]
    (PB₁ : (prodScheme c π 𝒥 R₁).picardGroup) (PB₂ : (prodScheme c π 𝒥 R₂).picardGroup)
    (β₁ : R₁ →+* L) (β₂ : R₂ →+* L) (ψ : Ab →+* L)
    (h₁ : β₁.comp (algebraMap (Ab) R₁) = ψ)
    (h₂ : β₂.comp (algebraMap (Ab) R₂) = ψ)
    (h : ∀ b, clsFor c π 𝒥 PB₁ β₁ ψ h₁ b = clsFor c π 𝒥 PB₂ β₂ ψ h₂ b)
    (H : GoodAt c π 𝒥 PB₂ β₂) : GoodAt c π 𝒥 PB₁ β₁ := by
  have key2 : ∀ (ψ : Ab →+* L)
      (h₂ : β₂.comp (algebraMap (Ab) R₂) = ψ),
      GoodFun c π 𝒥 ψ (clsFor c π 𝒥 PB₂ β₂ ψ h₂) := by
    intro ψ h₂; subst h₂; exact H
  have key1 : ∀ (ψ : Ab →+* L)
      (h₁ : β₁.comp (algebraMap (Ab) R₁) = ψ),
      GoodFun c π 𝒥 ψ (clsFor c π 𝒥 PB₁ β₁ ψ h₁) → GoodAt c π 𝒥 PB₁ β₁ := by
    intro ψ h₁; subst h₁; exact id
  exact key1 ψ h₁ (goodFun_congr c π 𝒥 (fun b => (h b).symm) (key2 ψ h₂))

end Main

section Transfer

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  {R R' : Type u} [CommRing R] [Algebra (Ab) R] [CommRing R']
  [Algebra (Ab) R'] (ρ : R →+* R')
  (hρ : ρ.comp (algebraMap (Ab) R) = algebraMap (Ab) R')

/-- **Transfer of the generic conditions** along a base change `ρ : R → R'` (`R'` plays the role of
`B_K`, `R` of `B[1/t]`) under which every generic point of `R` factors. -/
theorem transfer_generic (N : (prodScheme c π 𝒥 R).picardGroup)
    (PBK : (prodScheme c π 𝒥 R').picardGroup)
    (hN : pullbackPicardHom (prodMap c π 𝒥 ρ hρ) N = PBK)
    (hgood : ∀ {L : Type u} [Field L] (β : R' →+* L),
      EssFT (β.comp (algebraMap (Ab) R')) → GoodAt c π 𝒥 PBK β)
    (hinv : ∀ {L : Type u} [Field L] (β β' : R' →+* L) (ψ : Ab →+* L)
      (hβ : β.comp (algebraMap (Ab) R') = ψ)
      (hβ' : β'.comp (algebraMap (Ab) R') = ψ),
      EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
        clsFor c π 𝒥 PBK β ψ hβ b = clsFor c π 𝒥 PBK β' ψ hβ' b)
    (factor : ∀ {L : Type u} [Field L] (β : R →+* L),
      Function.Injective (β.comp (algebraMap (Ab) R)) →
        ∃ βt : R' →+* L, βt.comp ρ = β) :
    (∀ {L : Type u} [Field L] (β : R →+* L),
      Function.Injective (β.comp (algebraMap (Ab) R)) →
      EssFT (β.comp (algebraMap (Ab) R)) → GoodAt c π 𝒥 N β) ∧
    (∀ {L : Type u} [Field L] (β β' : R →+* L) (ψ : Ab →+* L)
      (hβ : β.comp (algebraMap (Ab) R) = ψ)
      (hβ' : β'.comp (algebraMap (Ab) R) = ψ),
      Function.Injective ψ → EssFT ψ → ∀ b : PtsAt 𝒥 ψ,
        clsFor c π 𝒥 N β ψ hβ b = clsFor c π 𝒥 N β' ψ hβ' b) := by
  have e : ∀ {L : Type u} [Field L] (βt : R' →+* L),
      (βt.comp ρ).comp (algebraMap (Ab) R) =
        βt.comp (algebraMap (Ab) R') := by
    intro L _ βt; rw [RingHom.comp_assoc, hρ]
  refine ⟨?_, ?_⟩
  · intro L _ β hinj hess
    obtain ⟨βt, rfl⟩ := factor β hinj
    have hess' : EssFT (βt.comp (algebraMap (Ab) R')) := by
      rw [← e]; exact hess
    refine goodAt_of_clsFor_eq c π 𝒥 N PBK (βt.comp ρ) βt _ rfl (e βt).symm ?_ (hgood βt hess')
    intro b
    rw [clsFor_natural c π 𝒥 ρ hρ βt _ rfl (e βt).symm b N, hN]
  · intro L _ β β' ψ hβ hβ' hinj hess b
    obtain ⟨βt, rfl⟩ := factor β (hβ ▸ hinj)
    obtain ⟨βt', rfl⟩ := factor β' (hβ' ▸ hinj)
    rw [clsFor_natural c π 𝒥 ρ hρ βt ψ hβ (hβ.symm ▸ (e βt).symm) b N,
      clsFor_natural c π 𝒥 ρ hρ βt' ψ hβ' (hβ'.symm ▸ (e βt').symm) b N, hN]
    exact hinv βt βt' ψ (hβ.symm ▸ (e βt).symm) (hβ'.symm ▸ (e βt').symm) hess b

end Transfer

section TransferCompat

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  [IsDomain (Ab)] (c : Chart p Ab) (c' : Chart p Ab') (π : T ⟶ U)
  (g : Ab →+* Ab')
  (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
  (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
    (FractionRing (Ab)))))
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
  (E : GenericIso c π G g 𝒥)
  {R R' : Type u} [CommRing R] [Algebra (Ab') R] [CommRing R'] [Algebra (Ab') R']
  (ρ : R →+* R') (hρ : ρ.comp (algebraMap (Ab') R) = algebraMap (Ab') R')

/-- Transfer of the AJ-compatibility along a base change `ρ : R → R'` under which every generic
point of `R` factors. -/
theorem transfer_compat (N : (prodScheme c' π 𝒥 R).picardGroup)
    (PBK : (prodScheme c' π 𝒥 R').picardGroup)
    (hN : pullbackPicardHom (prodMap c' π 𝒥 ρ hρ) N = PBK)
    (hcompat : Gen.AJCompat c c' π g hc G 𝒥 E PBK)
    (factor : ∀ {L : Type u} [Field L] (β : R →+* L),
      Function.Injective (β.comp (algebraMap (Ab') R)) →
        ∃ βt : R' →+* L, βt.comp ρ = β) :
    Gen.AJCompat c c' π g hc G 𝒥 E N := by
  intro L _ β hinj ψ hβ φ hφ hφE b
  obtain ⟨βt, rfl⟩ := factor β hinj
  have e : (βt.comp ρ).comp (algebraMap (Ab') R) = βt.comp (algebraMap (Ab') R') := by
    rw [RingHom.comp_assoc, hρ]
  have hψ' : βt.comp (algebraMap (Ab') R') = ψ := e.symm.trans hβ
  obtain ⟨hmem, heq⟩ := hcompat βt (by rw [← e]; exact hinj) ψ hψ' φ hφ hφE b
  have hcls : clsFor c' π 𝒥 N (βt.comp ρ) ψ hβ b = clsFor c' π 𝒥 PBK βt ψ hψ' b := by
    rw [clsFor_natural c' π 𝒥 ρ hρ βt ψ hβ hψ' b N, hN]
  rw [hcls]
  exact ⟨hmem, heq⟩

end TransferCompat

section Fp

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {p : U ⟶ Spec (CommRingCat.of k)} (c : Chart p Ab)
  (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  (R : Type u) [CommRing R] [Algebra (Ab) R]

theorem pR_fp (hπ : SmoothOfRelativeDimension 1 π) (hproj : IsProjectiveMorphism π)
    [IsAbelianScheme 𝒥] :
    LocallyOfFinitePresentation (pR c π 𝒥 R) ∧ QuasiCompact (pR c π 𝒥 R) ∧
      QuasiSeparated (pR c π 𝒥 R) := by
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π hproj
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI : QuasiCompact π := inferInstance
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  have l1 : LocallyOfFinitePresentation (relπ c π (algebraMap (Ab) R)) :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π _))
  have q1 : QuasiCompact (relπ c π (algebraMap (Ab) R)) :=
    inferInstanceAs (QuasiCompact (pullback.snd π _))
  have s1 : QuasiSeparated (relπ c π (algebraMap (Ab) R)) :=
    inferInstanceAs (QuasiSeparated (pullback.snd π _))
  have l2 : LocallyOfFinitePresentation (restrictGrpObj R 𝒥).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd 𝒥.hom _))
  have q2 : QuasiCompact (restrictGrpObj R 𝒥).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd 𝒥.hom _))
  have s2 : QuasiSeparated (restrictGrpObj R 𝒥).hom :=
    inferInstanceAs (QuasiSeparated (pullback.snd 𝒥.hom _))
  have l3 : LocallyOfFinitePresentation
      (pullback.snd (relπ c π (algebraMap (Ab) R)) (restrictGrpObj R 𝒥).hom) :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  have q3 : QuasiCompact
      (pullback.snd (relπ c π (algebraMap (Ab) R)) (restrictGrpObj R 𝒥).hom) :=
    inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have s3 : QuasiSeparated
      (pullback.snd (relπ c π (algebraMap (Ab) R)) (restrictGrpObj R 𝒥).hom) :=
    inferInstanceAs (QuasiSeparated (pullback.snd _ _))
  rw [pR_eq]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end Fp

end KLOS.Neron.Spec.G.R2.L2

end
