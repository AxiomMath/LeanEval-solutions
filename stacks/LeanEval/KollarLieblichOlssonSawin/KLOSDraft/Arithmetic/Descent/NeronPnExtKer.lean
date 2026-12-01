module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Abstract form of `genericLine_ker_torsion`

The proof of `KLOS.Ji.genericLine_ker_torsion` does not use the charts: it only needs an open
`U₀ ⊆ U` with a quasi-compact quasi-separated morphism `g : U₀ ⟶ Spec R` to a domain `R` whose
generic fibre is nonempty.  This is stated here over an arbitrary base field `F`, so that it can be
applied to the base change of the family to the extension `K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

/-- (adapted from `Ji.exists_open_of_basic`) A nonzero `h` gives an open `V' ⊆ U` with
`π⁻¹V'` the image of `q⁻¹ D(h)`. -/
theorem exists_open_of_basic_gen {U T : Scheme.{u}} (π : T ⟶ U) (U0 : U.Opens) {R : Type u}
    [CommRing R] [IsDomain R] (g : (U0 : Scheme.{u}) ⟶ Spec (CommRingCat.of R))
    (hne : Nonempty (pullback g (Ji.specGen R) : Scheme.{u})) (h : R) (hh : h ≠ 0) :
    ∃ V' : U.Opens, Nonempty V' ∧
      Set.range (((pullback.snd π U0.ι ≫ g) ⁻¹ᵁ (PrimeSpectrum.basicOpen h :
        (Spec (CommRingCat.of R)).Opens)).ι ≫ pullback.fst π U0.ι).base = π.base ⁻¹' (V' : Set U) := by
  set D : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen h
  refine ⟨U0.ι ''ᵁ (g ⁻¹ᵁ D), ?_, ?_⟩
  · obtain ⟨z⟩ := hne
    set w := pullback.fst g (Ji.specGen R) z
    refine ⟨⟨U0.ι w, w, ?_, rfl⟩⟩
    show g w ∈ D
    have hc : g w = (Ji.specGen R).base ((pullback.snd g (Ji.specGen R)).base z) := by
      have h1 := congrArg (fun φ => φ.base z) (pullback.condition (f := g) (g := specGen R))
      exact h1
    rw [hc]
    set p := (pullback.snd g (Ji.specGen R)).base z
    show (Ji.specGen R).base p ∈ PrimeSpectrum.basicOpen h
    have hp : (p.asIdeal) = ⊥ := by
      have := p.isPrime
      exact Ideal.eq_bot_of_prime (K := FractionRing R) p.asIdeal
    change h ∉ (PrimeSpectrum.comap (algebraMap R (FractionRing R)) p).asIdeal
    intro hmem
    change algebraMap R (FractionRing R) h ∈ p.asIdeal at hmem
    rw [hp, Ideal.mem_bot, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hmem
    exact hh hmem
  · ext t'
    simp only [Set.mem_range, Set.mem_preimage, Scheme.Hom.coe_image, Scheme.Hom.comp_apply,
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨pullback.snd π U0.ι y.1, y.2, ?_⟩
      exact (congrArg (fun φ : pullback π U0.ι ⟶ U => φ.base y.1)
        (pullback.condition (f := π) (g := U0.ι))).symm
    · rintro ⟨w, hw, hwe⟩
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback t' w hwe.symm
      refine ⟨⟨z, ?_⟩, hz1⟩
      show (pullback.snd π U0.ι ≫ g) z ∈ D
      simp only [Scheme.Hom.comp_apply, hz2] at *
      exact hw


/-- **Abstract leaf B**: let `π : T ⟶ U` be a `SettingPn` family with `Pic U` torsion, `U₀ ⊆ U`
open, and `g : U₀ ⟶ Spec R` a qcqs morphism to a domain with nonempty generic fibre.  A class on `T`
which is trivial on the generic fibre `T₀ ×_R Frac R` of `T₀ = T ×_U U₀ ⟶ Spec R` is torsion. -/
theorem ker_gen {F : Type u} [Field F] {m : ℕ} (hm : 1 ≤ m) {U T : Scheme.{u}}
    {j : U ⟶ Pn F m} {π : T ⟶ U} (h : SettingPn F m U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) (U0 : U.Opens) {R : Type u} [CommRing R]
    [IsDomain R] (g : (U0 : Scheme.{u}) ⟶ Spec (CommRingCat.of R)) [QuasiCompact g]
    [QuasiSeparated g] (hne : Nonempty (pullback g (Ji.specGen R) : Scheme.{u}))
    (x : T.picardGroup)
    (hx : pullbackPicardHom (pullback.fst (pullback.snd π U0.ι ≫ g) (Ji.specGen R) ≫
      pullback.fst π U0.ι) x = 0) : IsOfFinAddOrder x := by
  classical
  haveI := h.isOpenImmersion
  have hf := h.fam
  have hpr := isProper_of_isProjectiveMorphism π hf.projective
  haveI : QuasiCompact (pullback.snd π U0.ι) := inferInstance
  haveI : QuasiSeparated π :=
    ⟨by
      have hc := (inferInstance : IsSeparated π).isClosedImmersion_diagonal
      have ha : IsAffineHom (pullback.diagonal π) := inferInstance
      exact quasiCompact_iff_forall_isAffineOpen.mpr fun _ hU ↦ (hU.preimage _).isCompact⟩
  haveI : QuasiSeparated (pullback.snd π U0.ι) := inferInstance
  haveI : QuasiCompact (pullback.snd π U0.ι ≫ g) := inferInstance
  haveI : QuasiSeparated (pullback.snd π U0.ι ≫ g) := inferInstance
  obtain ⟨hh, hh0, hv⟩ := Ji.exists_open_pic_vanish R (pullback.snd π U0.ι ≫ g)
    (pullback.fst (pullback.snd π U0.ι ≫ g) (Ji.specGen R))
    (pullback.snd (pullback.snd π U0.ι ≫ g) (Ji.specGen R))
    (IsPullback.of_hasPullback _ _) (pullbackPicardHom (pullback.fst π U0.ι) x) (by
      rw [← pullbackPicardHom_comp_apply]; exact hx)
  obtain ⟨V', hV', hr⟩ := exists_open_of_basic_gen π U0 g hne hh hh0
  exact Ji.pic_restrict_of_range hm h hPic
    (((pullback.snd π U0.ι ≫ g) ⁻¹ᵁ (PrimeSpectrum.basicOpen hh :
      (Spec (CommRingCat.of R)).Opens)).ι ≫ pullback.fst π U0.ι) V' hr x (by
      rw [pullbackPicardHom_comp_apply]; exact hv)

end KLOS.Descent.PnExt

end
