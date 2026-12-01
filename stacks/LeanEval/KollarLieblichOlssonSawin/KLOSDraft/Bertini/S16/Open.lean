module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Factorization
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ClosedImmersionIdealSheaves

set_option maxSynthPendingDepth 3

/-!
# Zero schemes and restriction (Bertini 10.1.16)

* `exists_iso_sup_zero`: `(A ⊔ Z(s)).subscheme ≅ Z(ι_A^* s)` inside `A.subscheme`, over `P`.
* `exists_iso_comap_open`: for an open `V ⊆ P`, `(I.comap V.ι).subscheme ≅ I.subschemeι⁻¹ V`, over `P`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow
  Stacks.Chow.SectionZeroScheme

universe u

namespace KLOS.Bertini.S16

variable {P : Scheme.{u}}

/-- The open complement `X ∖ W` of a closed subscheme. -/
abbrev openOff (W : P.IdealSheafData) : P.Opens := W.support.compl

theorem exists_iso_sup_zero (A : P.IdealSheafData) (M : P.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r] (s : Γ(M, ⊤)) :
    ∃ e : (A ⊔ zeroSchemeOfSection P M s).subscheme ≅
        (zeroSchemeOfSection A.subscheme ((Scheme.Modules.pullback A.subschemeι).obj M)
          (pullbackGlobalSections A.subschemeι M s)).subscheme,
      e.hom ≫ (zeroSchemeOfSection A.subscheme ((Scheme.Modules.pullback A.subschemeι).obj M)
          (pullbackGlobalSections A.subschemeι M s)).subschemeι ≫ A.subschemeι =
        (A ⊔ zeroSchemeOfSection P M s).subschemeι := by
  have h := zeroSchemeOfSection_pullback A.subschemeι M r s
  rw [h]
  have hP := Scheme.IdealSheafData.isPullback_subscheme_sup P A (zeroSchemeOfSection P M s)
  refine ⟨hP.isoPullback ≪≫ ((zeroSchemeOfSection P M s).comapIso A.subschemeι).symm, ?_⟩
  simp

theorem exists_iso_comap_open (I : P.IdealSheafData) (V : P.Opens) :
    ∃ e : (I.comap V.ι).subscheme ≅ ↑(I.subschemeι ⁻¹ᵁ V),
      e.hom ≫ (I.subschemeι ⁻¹ᵁ V).ι ≫ I.subschemeι = (I.comap V.ι).subschemeι ≫ V.ι := by
  refine ⟨(I.comapIso V.ι) ≪≫ pullbackSymmetry _ _ ≪≫ pullbackRestrictIsoRestrict I.subschemeι V, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, pullbackRestrictIsoRestrict_hom_ι_assoc,
    pullbackSymmetry_hom_comp_fst_assoc]
  rw [← pullback.condition, ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]

theorem exists_iso_of_eq {I J : P.IdealSheafData} (h : I = J) :
    ∃ e : I.subscheme ≅ J.subscheme, e.hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by simp⟩

/-- The open part off `W` of `(Z ⊔ Z(s))` is the zero scheme of the restriction of `s` to the closed
subscheme `Z ∩ (X ∖ W)` of `X ∖ W`. -/
theorem exists_iso_offBase_zero (W Z : P.IdealSheafData) (M : P.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r] (s : Γ(M, ⊤)) :
    ∃ e : offBase (Z ⊔ zeroSchemeOfSection P M s) W ≅
        (zeroSchemeOfSection (Z.comap (openOff W).ι).subscheme
          ((Scheme.Modules.pullback (Z.comap (openOff W).ι).subschemeι).obj
            ((Scheme.Modules.pullback (openOff W).ι).obj M))
          (pullbackGlobalSections (Z.comap (openOff W).ι).subschemeι _
            (pullbackGlobalSections (openOff W).ι M s))).subscheme,
      e.hom ≫ (zeroSchemeOfSection (Z.comap (openOff W).ι).subscheme
          ((Scheme.Modules.pullback (Z.comap (openOff W).ι).subschemeι).obj
            ((Scheme.Modules.pullback (openOff W).ι).obj M))
          (pullbackGlobalSections (Z.comap (openOff W).ι).subschemeι _
            (pullbackGlobalSections (openOff W).ι M s))).subschemeι ≫
          (Z.comap (openOff W).ι).subschemeι ≫ (openOff W).ι =
        (((Z ⊔ zeroSchemeOfSection P M s).subschemeι ⁻¹ᵁ (openOff W))).ι ≫
          (Z ⊔ zeroSchemeOfSection P M s).subschemeι := by
  set U : P.Opens := openOff W with hU
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} ((Scheme.Modules.pullback U.ι).obj M) r :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback U.ι M r
  set D := Z ⊔ zeroSchemeOfSection P M s with hD
  obtain ⟨eQ, hQ⟩ := exists_iso_comap_open D U
  have hsup : D.comap U.ι = Z.comap U.ι ⊔
      zeroSchemeOfSection U.toScheme ((Scheme.Modules.pullback U.ι).obj M)
        (pullbackGlobalSections U.ι M s) := by
    rw [hD, Scheme.IdealSheafData.comap_sup, zeroSchemeOfSection_pullback U.ι M r s]
  obtain ⟨eC, hC⟩ := exists_iso_of_eq hsup
  obtain ⟨eP, hP⟩ := exists_iso_sup_zero (Z.comap U.ι) ((Scheme.Modules.pullback U.ι).obj M) r
    (pullbackGlobalSections U.ι M s)
  refine ⟨eQ.symm ≪≫ eC ≪≫ eP, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hP, reassoc_of% hC, Iso.inv_comp_eq]
  exact hQ.symm.trans rfl

theorem zeroScheme_zero_eq_bot (M : P.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r] :
    zeroSchemeOfSection P M 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  obtain ⟨g, hg⟩ := (pullbackGlobalSections_eq_zero_iff_factorsThrough M r 0
    (𝟙 P)).1 (map_zero _)
  have := (factorsThrough_ideal_iff_ideal_le_ker _ _).1 ⟨g, hg⟩
  simpa using this

end KLOS.Bertini.S16

end
