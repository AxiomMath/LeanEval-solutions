module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDefs
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.FamilyGenusConstant
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.ProjectiveLineEulerBound

set_option maxSynthPendingDepth 3

/-!
# Constancy of the genus of the fibres of `π` (leaf (b) of `RelPicL3cJac`)

Route (adapting `AlgebraicGeometry.genus_eq_of_isPullback_of_smooth_of_isProper`, which needs
algebraically closed `K_i` and integral fibres, to arbitrary fields and geometrically connected
fibres):
1. `Y = T ×_U Spec A' → Spec A'` is proper, smooth and flat (base change of `π`); `Spec A'` is
   connected as `A'` is a domain.
2. `s ↦ χ(Y_s, 𝒪)` is locally constant (`isLocallyConstant_fibreEulerCharacteristic` /
   `DerivedFibreBetti.isLocallyConstant_chiDerivedFibre`), hence constant on `Spec A'`, and
   `χ(𝒪_{T_ψ}) = χ(Y_s, 𝒪)` at `s = ψ(pt)` (`chiDerivedFibre_eq_eulerSum`).
3. For a smooth proper geometrically connected curve `Z → Spec M`, `H⁰(𝒪) = M`
   (`isIso_globalSections_tfae_geometricallyConnected_irreducible_integral`, Stacks 0FD3) so
   `χ(𝒪_Z) = 1 - genus Z` (`eulerSum_unit_eq_one_sub_genus_of_isIso_globalSections`).
4. `baseFibre c π ψ` is the base change `Y ×_{Spec A'} Spec M` (pasting of pullbacks).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

open ProperFlatFibreEulerCharacteristic in
/-- Generalisation of `AlgebraicGeometry.genus_eq_of_isPullback_of_smooth_of_isProper` to arbitrary
fields and geometrically connected fibres. -/
theorem genus_eq_of_isPullback_geomConnected {S Y : Scheme.{u}} [PreconnectedSpace S]
    (p : Y ⟶ S) [IsProper p] [Smooth p]
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    (x₁ : Spec (.of K₁) ⟶ S) (x₂ : Spec (.of K₂) ⟶ S)
    {Z₁ Z₂ : Scheme.{u}} (q₁ : Z₁ ⟶ Y) (g₁ : Z₁ ⟶ Spec (.of K₁)) (sq₁ : IsPullback q₁ g₁ p x₁)
    (q₂ : Z₂ ⟶ Y) (g₂ : Z₂ ⟶ Spec (.of K₂)) (sq₂ : IsPullback q₂ g₂ p x₂)
    [GeometricallyConnected g₁] [GeometricallyConnected g₂]
    (hdim₁ : topologicalKrullDim Z₁ ≤ 1) (hdim₂ : topologicalKrullDim Z₂ ≤ 1) :
    genus g₁ = genus g₂ := by
  have hp₁ : IsProper g₁ := MorphismProperty.of_isPullback sq₁ ‹IsProper p›
  have hp₂ : IsProper g₂ := MorphismProperty.of_isPullback sq₂ ‹IsProper p›
  have hs₁ : Smooth g₁ := MorphismProperty.of_isPullback sq₁ ‹Smooth p›
  have hs₂ : Smooth g₂ := MorphismProperty.of_isPullback sq₂ ‹Smooth p›
  have hfp : FinitePresentation p := FinitePresentation.mk inferInstance inferInstance inferInstance
  let F := SheafOfModules.unit Y.ringCatSheaf
  have hF : F.IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit Y
  have hflat : IsFlatOver p.toLRSHom.toShHom F := isFlatOver_unit_of_flat p
  have h₁ := chiDerivedFibre_eq_eulerSum p hfp F hF hflat K₁ x₁ q₁ g₁ sq₁
    (IsLocalRing.closedPoint K₁)
  have h₂ := chiDerivedFibre_eq_eulerSum p hfp F hF hflat K₂ x₂ q₂ g₂ sq₂
    (IsLocalRing.closedPoint K₂)
  have hc := DerivedFibreBetti.isLocallyConstant_chiDerivedFibre S _
    (perfectDerivedPushforward_of_baseChange baseChangeDerivedPushforward p hfp inferInstance F hF
      hflat)
  have heq : eulerSum K₁ g₁ ((Scheme.Modules.pullback q₁).obj F) =
      eulerSum K₂ g₂ ((Scheme.Modules.pullback q₂).obj F) := by
    rw [← h₁, ← h₂]
    exact hc.apply_eq_of_preconnectedSpace _ _
  have i₁ : (Scheme.Modules.pullback q₁).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit Z₁.ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso q₁.toLRSHom.toShHom
  have i₂ : (Scheme.Modules.pullback q₂).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit Z₂.ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso q₂.toLRSHom.toShHom
  rw [eulerSum_congr K₁ g₁ i₁, eulerSum_congr K₂ g₂ i₂] at heq
  have hiso₁ : IsIso ((Scheme.ΓSpecIso (.of K₁)).inv ≫ g₁.appTop) :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral K₁ g₁
      (isGeometricallyNormal_of_smooth g₁)).out 1 2).mpr ‹_›
  have hiso₂ : IsIso ((Scheme.ΓSpecIso (.of K₂)).inv ≫ g₂.appTop) :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral K₂ g₂
      (isGeometricallyNormal_of_smooth g₂)).out 1 2).mpr ‹_›
  have e₁ := eulerSum_unit_eq_one_sub_genus_of_isIso_globalSections K₁ g₁ hdim₁
  have e₂ := eulerSum_unit_eq_one_sub_genus_of_isIso_globalSections K₂ g₂ hdim₂
  have : (1 : ℤ) - genus g₁ = 1 - genus g₂ := by rwa [e₁, e₂] at heq
  exact_mod_cast (sub_right_injective this)


section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {π : T ⟶ U} {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
  {p₀ : U ⟶ Spec (CommRingCat.of k)} (c' : Chart p₀ Ab')

/-- The family `T ×_U Spec A' → Spec A'`, `A' = k[X]_{f'}`. -/
abbrev famA (π : T ⟶ U) : pullback π c'.ι ⟶ Spec (CommRingCat.of (Ab')) :=
  pullback.snd π c'.ι

/-- `T_ψ` is the base change of `T ×_U Spec A' → Spec A'` along `Spec ψ`. -/
theorem baseFibre_isPullback {M : Type u} [Field M] (ψ : Ab' →+* M) :
    IsPullback (pullback.lift (baseFibreι c' π ψ) (baseFibreπ c' π ψ ≫
      Spec.map (CommRingCat.ofHom ψ)) (by rw [Category.assoc]; exact pullback.condition))
      (baseFibreπ c' π ψ) (famA c' π) (Spec.map (CommRingCat.ofHom ψ)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst π c'.ι) (h₂₂ := c'.ι) (v₁₂ := pullback.snd π c'.ι)
    (v₁₃ := π) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π c'.ι)
  rw [pullback.lift_fst]
  exact IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι)

variable {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb}

theorem famA_isProper (h : GSetting k Cb U T cb j π) : IsProper (famA c' π) := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback π c'.ι) ‹_›

theorem famA_smooth (h : GSetting k Cb U T cb j π) : Smooth (famA c' π) := by
  haveI : Smooth π := h.smooth.smooth
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback π c'.ι) ‹_›

theorem baseFibre_geometricallyConnected (h : GSetting k Cb U T cb j π)
    {M : Type u} [Field M] (ψ : Ab' →+* M) :
    GeometricallyConnected (baseFibreπ c' π ψ) := by
  refine ⟨fun _ _ y Z fst snd hZ => ?_⟩
  have hbig : IsPullback (fst ≫ baseFibreι c' π ψ) snd π
      (y ≫ Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι) :=
    hZ.paste_horiz (IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι))
  haveI : ConnectedSpace ((pullback π (y ≫ (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι)) : Scheme.{u}) :
      Type u) := h.connected _ _
  let e := Scheme.homeoOfIso hbig.isoPullback
  exact (Homeomorph.surjective e.symm).connectedSpace e.symm.continuous


/-- Leaf (b) modulo the dimension bound `dim T_ψ ≤ 1` (leaf (d)). -/
theorem genus_baseFibre_const_of_dim (h : GSetting k Cb U T cb j π)
    {M₁ M₂ : Type u} [Field M₁] [Field M₂] (ψ₁ : Ab' →+* M₁)
    (ψ₂ : Ab' →+* M₂)
    (hd₁ : topologicalKrullDim (baseFibre c' π ψ₁) ≤ 1)
    (hd₂ : topologicalKrullDim (baseFibre c' π ψ₂) ≤ 1) :
    genus (baseFibreπ c' π ψ₁) = genus (baseFibreπ c' π ψ₂) := by
  haveI := famA_isProper c' h
  haveI := famA_smooth c' h
  haveI := baseFibre_geometricallyConnected c' h ψ₁
  haveI := baseFibre_geometricallyConnected c' h ψ₂
  exact genus_eq_of_isPullback_geomConnected (famA c' π) _ _ _ _ (baseFibre_isPullback c' ψ₁)
    _ _ (baseFibre_isPullback c' ψ₂) hd₁ hd₂

end Setup

end KLOS.Neron.Spec.G.R2

end
