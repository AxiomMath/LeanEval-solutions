module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic

set_option maxSynthPendingDepth 3

/-!
# Geometry for `exists_large_ratioTrdeg`: an immersion into `ℙ^N_k` gives an injective map on
spectra of the chart rings
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.ProjectiveFromSections

universe u

namespace KLOS.HP647.Leaf

theorem inj_comap_of_inj {Y : Scheme.{u}} [IsAffine Y] {R : CommRingCat.{u}} (h : Y ⟶ Spec R)
    (hinj : Function.Injective h) :
    Function.Injective (PrimeSpectrum.comap ((Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appTop h).hom) := by
  have key : h = Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ Scheme.Hom.appTop h) := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality h]
    simp
  have hsurj : Function.Surjective Y.toSpecΓ := by
    have : IsIso Y.toSpecΓ := inferInstance
    exact (Scheme.Hom.homeomorph (asIso Y.toSpecΓ).hom).surjective
  intro x y hxy
  obtain ⟨x', rfl⟩ := hsurj x
  obtain ⟨y', rfl⟩ := hsurj y
  have : h x' = h y' := by
    rw [key]
    exact hxy
  rw [hinj this]

section

variable {k : Type u} [Field k] {Y : Scheme.{u}} {M : Y.Modules}
  [Stacks.Ample.IsInvertibleModule Y M] {N : ℕ} (t : Fin (N + 1) → Γ(M, ⊤))
  (hs : GeneratesStalks t) (g : Y ⟶ Spec (CommRingCat.of k))

open Stacks.ProjectiveSpaceChartRatio in
theorem comap_chartPullback_injective
    (himm : IsImmersion (toProjectiveSpaceOver t hs g)) (i : Fin (N + 1))
    (V : Y.Opens) (hV : IsAffineOpen V) (hVle : V ≤ nvCover t i) :
    Function.Injective (PrimeSpectrum.comap
      ((Y.presheaf.map (homOfLE hVle).op).hom.comp (chartPullback t hs g i))) := by
  haveI : IsAffine V.toScheme := hV
  set P := toPolynomialModel t hs g with hPdef
  have hP : IsImmersion P := by
    rw [hPdef, toPolynomialModel]
    infer_instance
  set D := AlgebraicGeometry.Proj.basicOpen (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
    (MvPolynomial.X i) with hD
  have e0 := nvCover_le_preimage_basicOpen_toPolynomialModel t hs g i
  have e : V ≤ P ⁻¹ᵁ D := hVle.trans e0
  set r := P.resLE D V e with hr
  have hrinj : Function.Injective r := by
    have h1 : r ≫ D.ι = V.ι ≫ P := Scheme.Hom.resLE_comp_ι P e
    have h2 : Function.Injective (r ≫ D.ι) := by
      rw [h1]
      exact (Scheme.Hom.injective P).comp (Scheme.Hom.injective V.ι)
    exact Function.Injective.of_comp (f := ⇑D.ι) (g := ⇑r) h2
  let φ := AlgebraicGeometry.Proj.basicOpenIsoSpec
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N) (MvPolynomial.X i)
    (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one k N i) one_pos
  have hφ : Function.Injective φ.hom := (Scheme.Hom.homeomorph φ.hom).injective
  have hinj := inj_comap_of_inj (r ≫ φ.hom) (hφ.comp hrinj)
  set ρ := (Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop (r ≫ φ.hom) with hρ
  have key : ∀ p, V.topIso.inv.hom ((Y.presheaf.map (homOfLE hVle).op).hom (chartPullback t hs g i p)) =
      ρ.hom (Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv k N i p) := by
    intro p
    set a := Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv k N i p with ha
    have h1 : chartPullback t hs g i p = (P.appLE D (nvCover t i) e0).hom
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a) := rfl
    rw [h1]
    have h2 : (Y.presheaf.map (homOfLE hVle).op).hom ((P.appLE D (nvCover t i) e0).hom
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a)) = (P.appLE D V e).hom
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a) := by
      have := ConcreteCategory.congr_hom (Scheme.Hom.appLE_map P e0 (homOfLE hVle).op)
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a)
      exact this
    rw [h2]
    have h3 : ρ.hom a = V.topIso.inv.hom ((P.appLE D V e).hom
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a)) := by
      rw [hρ]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h4 : φ.hom.appTop = (Scheme.ΓSpecIso _).hom ≫
          AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
            (MvPolynomial.X i) ≫ D.topIso.inv :=
        AlgebraicGeometry.Proj.basicOpenToSpec_app_top _ _
      rw [h4]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.inv_hom_id_apply, ConcreteCategory.comp_apply]
      have h5 := ConcreteCategory.congr_hom (Stacks.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop P e)
        ((AlgebraicGeometry.Proj.awayToSection (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k N)
          (MvPolynomial.X i)).hom a)
      exact h5
    rw [h3]
  set E := Stacks.AlgebraicGeometry.ProjPolyChart.chartEquiv k N i with hE
  let T : Γ(Y, V) ≃+* Γ(V.toScheme, ⊤) := (CategoryTheory.Iso.commRingCatIsoToRingEquiv V.topIso.symm)
  have hcomp : T.toRingHom.comp
      ((Y.presheaf.map (homOfLE hVle).op).hom.comp (chartPullback t hs g i)) =
      ρ.hom.comp E.toRingHom := RingHom.ext key
  have hEinj : Function.Injective (PrimeSpectrum.comap E.toRingHom) := by
    intro x y hxy
    have := congrArg (PrimeSpectrum.comap E.symm.toRingHom) hxy
    simpa [← PrimeSpectrum.comap_comp_apply] using this
  have h1 : Function.Injective (PrimeSpectrum.comap (ρ.hom.comp E.toRingHom)) := by
    rw [PrimeSpectrum.comap_comp]
    exact hEinj.comp hinj
  rw [← hcomp, PrimeSpectrum.comap_comp] at h1
  have hTs : Function.Surjective (PrimeSpectrum.comap T.toRingHom) := by
    intro x
    refine ⟨PrimeSpectrum.comap T.symm.toRingHom x, ?_⟩
    simp [← PrimeSpectrum.comap_comp_apply]
  intro x y hxy
  obtain ⟨x', rfl⟩ := hTs x
  obtain ⟨y', rfl⟩ := hTs y
  have := h1 (a₁ := x') (a₂ := y') hxy
  rw [this]

end
