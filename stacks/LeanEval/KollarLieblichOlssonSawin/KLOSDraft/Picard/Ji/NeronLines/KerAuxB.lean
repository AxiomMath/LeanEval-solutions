module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.KerAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict

set_option maxSynthPendingDepth 3

/-!
# Open sets and torsion kernel for restriction
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Ji

section

variable (k : Type u) [Field k] (n : ℕ) {U T : Scheme.{u}} (j : U ⟶ Pn k (n + 1)) (π : T ⟶ U)

/-- A nonzero `h` gives an open `V' ⊆ U` with `π⁻¹V'` the image of `q⁻¹ D(h)`. -/
theorem exists_open_of_basic [IsOpenImmersion j] (hne : Nonempty (gU1 k n j))
    (h : MvPolynomial (Fin n) k) (hh : h ≠ 0) :
    ∃ V' : U.Opens, Nonempty V' ∧
      Set.range ((gq k n j π ⁻¹ᵁ (PrimeSpectrum.basicOpen h :
        (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens)).ι ≫
          pullback.fst π (gU0 k n j).ι).base = π.base ⁻¹' (V' : Set U) := by
  set D : (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens := PrimeSpectrum.basicOpen h
  set g := gj0 k n j ≫ specPr (MvPolynomial (Fin n) k) with hg
  refine ⟨(gU0 k n j).ι ''ᵁ (g ⁻¹ᵁ D), ?_, ?_⟩
  · obtain ⟨z⟩ := hne
    set w := pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) z
    refine ⟨⟨(gU0 k n j).ι w, w, ?_, rfl⟩⟩
    show g w ∈ D
    have hc : g w = (specGen (MvPolynomial (Fin n) k)).base
        ((specPrK (MvPolynomial (Fin n) k)).base
          ((pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k))).base z)) := by
      have h1 := congrArg (fun φ => φ.base z)
        (pullback.condition (f := gj0 k n j) (g := specFK (MvPolynomial (Fin n) k)))
      have h2 := congrArg (fun φ => φ.base
        ((pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k))).base z))
        (isPullback_specFK (MvPolynomial (Fin n) k)).w
      exact (congrArg (fun x => (specPr (MvPolynomial (Fin n) k)).base x) h1).trans h2
    rw [hc]
    set p := (specPrK (MvPolynomial (Fin n) k)).base
          ((pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k))).base z)
    show (specGen (MvPolynomial (Fin n) k)).base p ∈ PrimeSpectrum.basicOpen h
    have hp : (p.asIdeal) = ⊥ := by
      have := p.isPrime
      exact Ideal.eq_bot_of_prime (K := FractionRing (MvPolynomial (Fin n) k)) p.asIdeal
    change h ∉ (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k))) p).asIdeal
    intro hmem
    change algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) h ∈
      p.asIdeal at hmem
    rw [hp, Ideal.mem_bot, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hmem
    exact hh hmem
  · ext t'
    simp only [Set.mem_range, Set.mem_preimage, Scheme.Hom.coe_image, Scheme.Hom.comp_apply,
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨pullback.snd π (gU0 k n j).ι y.1, y.2, ?_⟩
      exact (congrArg (fun φ : gT0 k n j π ⟶ U => φ.base y.1)
        (pullback.condition (f := π) (g := (gU0 k n j).ι))).symm
    · rintro ⟨w, hw, hwe⟩
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback t' w hwe.symm
      refine ⟨⟨z, ?_⟩, hz1⟩
      show gq k n j π z ∈ D
      simp only [gq, Scheme.Hom.comp_apply, hz2] at *
      exact hw

/-- Torsion kernel for restriction to the preimage of a nonempty open, in terms of an arbitrary
open immersion with the right range. -/
theorem pic_restrict_of_range {m : ℕ} (hm : 1 ≤ m) {U T : Scheme.{u}} {k : Type u} [Field k]
    {j : U ⟶ Pn k m} {π : T ⟶ U} (hs : SettingPn k m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) {Y : Scheme.{u}} (f : Y ⟶ T)
    [IsOpenImmersion f] (V' : U.Opens) [Nonempty V'] (hr : Set.range f.base = π.base ⁻¹' V') :
    ∀ x : T.picardGroup, pullbackPicardHom f x = 0 → IsOfFinAddOrder x := by
  intro x hx
  refine pic_restrict_ker_torsion hm hs hPic V' x ?_
  let e := IsOpenImmersion.isoOfRangeEq f (π ⁻¹ᵁ V').ι (by
    rw [Scheme.Opens.range_ι]; exact hr)
  have hf : f = e.hom ≫ (π ⁻¹ᵁ V').ι := (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).symm
  rw [hf, pullbackPicardHom_comp_apply] at hx
  have := congrArg (pullbackPicardHom e.inv) hx
  rw [← pullbackPicardHom_comp_apply, e.inv_hom_id, pullbackPicardHom_id] at this
  exact this.trans (map_zero _)

end

end KLOS.Ji

end
