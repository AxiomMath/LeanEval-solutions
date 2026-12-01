module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux

set_option maxSynthPendingDepth 3

/-!
# `PicH4Int`: bookkeeping for the intersection multiplicities in `H4`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

theorem length_quotient_sup_ker_equiv {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (φ : A ≃+* B) (ψ : B →+* R) (dA : Ideal A) (dB : Ideal B) (hd : dA.map φ = dB) :
    Module.length A (A ⧸ (dA ⊔ RingHom.ker (ψ.comp φ.toRingHom))) =
      Module.length B (B ⧸ (dB ⊔ RingHom.ker ψ)) := by
  have hsurj : Function.Surjective φ.toRingHom := φ.surjective
  have h1 := length_quotient_sup_ker φ.toRingHom hsurj (dA ⊔ RingHom.ker (ψ.comp φ.toRingHom))
  have hk : RingHom.ker φ.toRingHom = ⊥ := by
    rw [RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    exact φ.injective (by simpa using hx)
  have hker : RingHom.ker (ψ.comp φ.toRingHom) = (RingHom.ker ψ).comap φ.toRingHom := by
    rw [← RingHom.comap_ker]
  have hmap : ((RingHom.ker ψ).comap φ.toRingHom).map φ.toRingHom = RingHom.ker ψ :=
    Ideal.map_comap_of_surjective _ hsurj _
  rw [hk, sup_bot_eq] at h1
  rw [h1, Ideal.map_sup, hker, hmap]
  have : dA.map φ.toRingHom = dB := hd
  rw [this]

/-- The ring isomorphism between the stalk of `S` at `V.ι y` and the stalk of the open subscheme `V` at `y`. -/
def opensStalkEquiv {S : Scheme.{u}} (V : S.Opens) (y : V.toScheme) :
    S.presheaf.stalk (V.ι y) ≃+* V.toScheme.presheaf.stalk y :=
  (V.stalkIso y).symm.commRingCatIsoToRingEquiv

theorem opensStalkEquiv_toRingHom {S : Scheme.{u}} (V : S.Opens) (y : V.toScheme) :
    (opensStalkEquiv V y).toRingHom = (V.ι.stalkMap y).hom := by
  ext x
  show ((V.stalkIso y).inv).hom x = _
  exact congrArg (fun f => f.hom x) (Scheme.Opens.stalkIso_inv V y)

/-- Local intersection multiplicities do not change when composing with an open immersion
`V.ι : V ⟶ S` (the stalk maps of `V.ι` are isomorphisms). -/
theorem intersMult_comp_opens_ι {S : Scheme.{u}} (V : S.Opens) {C : Scheme.{u}}
    (g : C ⟶ V.toScheme) (c : C) (x : V.toScheme) :
    KLOS.intersMult (g ≫ V.ι) c (V.ι x) = KLOS.intersMult g c x := by
  have hsp : V.ι x ⤳ V.ι (g c) ↔ x ⤳ g c :=
    V.ι.isOpenEmbedding.isInducing.specializes_iff
  unfold KLOS.intersMult
  by_cases h : x ⤳ g c
  · rw [dif_pos (show V.ι x ⤳ (g ≫ V.ι) c from hsp.2 h), dif_pos h]
    unfold KLOS.locIntersectionMult KLOS.subschemeIdealAt
    set e := opensStalkEquiv V (g c) with he
    have hφ : e.toRingHom = (V.ι.stalkMap (g c)).hom := opensStalkEquiv_toRingHom V (g c)
    have key := length_quotient_sup_ker_equiv e (g.stalkMap c).hom
      (KLOS.divisorIdealAt (V.ι (g c)) (V.ι x) (hsp.2 h)) (KLOS.divisorIdealAt (g c) x h) ?_
    · rw [hφ] at key
      have hcomp : (g ≫ V.ι).stalkMap c = V.ι.stalkMap (g c) ≫ g.stalkMap c := by
        rw [Scheme.Hom.stalkMap_comp]
      rw [hcomp]
      exact key
    · have hnat := Scheme.Hom.stalkSpecializes_stalkMap V.ι x (g c) h
      have hrh : (V.toScheme.presheaf.stalkSpecializes h).hom.comp (V.ι.stalkMap (g c)).hom =
          (V.ι.stalkMap x).hom.comp
            (S.presheaf.stalkSpecializes (V.ι.base.hom.map_specializes h)).hom := by
        have := congrArg CommRingCat.Hom.hom hnat
        simp only [CommRingCat.hom_comp] at this
        exact this.symm
      have hloc : Ideal.comap (V.ι.stalkMap x).hom (IsLocalRing.maximalIdeal _) =
          IsLocalRing.maximalIdeal (S.presheaf.stalk (V.ι x)) :=
        IsLocalRing.maximalIdeal_comap _
      have hdA : KLOS.divisorIdealAt (V.ι (g c)) (V.ι x) (hsp.2 h) =
          Ideal.comap e.toRingHom (KLOS.divisorIdealAt (g c) x h) := by
        unfold KLOS.divisorIdealAt
        rw [Ideal.comap_comap, hφ, hrh, ← Ideal.comap_comap, hloc]
      rw [hdA]
      exact Ideal.map_comap_of_surjective _ e.surjective _
  · rw [dif_neg (show ¬ V.ι x ⤳ (g ≫ V.ι) c from fun h' => h (hsp.1 h')), dif_neg h]

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- `memberToV` is a closed immersion (its composite with the open immersion `V.ι` is the closed
immersion `C_u ⟶ S`; open immersions are separated). -/
instance memberToV_isClosedImmersion (u : K)
    (h : Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V) :
    IsClosedImmersion (memberToV L s₀ s₁ V u h) := by
  have hfac : memberToV L s₀ s₁ V u h ≫ V.ι = (pencilZ L s₀ s₁ u gS).subschemeι :=
    IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (memberToV L s₀ s₁ V u h ≫ V.ι) := by
    rw [hfac]; infer_instance
  exact IsClosedImmersion.of_comp (memberToV L s₀ s₁ V u h) V.ι

theorem GraphModel.ψW_πW (P : GraphModel L s₀ s₁ gS r p V G J B hG) (u) :
    P.ψW u ≫ P.πW = memberToV L s₀ s₁ V (P.par u) (hG _ (P.par_mem u)).2.2.2 := by
  rw [GraphModel.ψW, GraphModel.πW, Category.assoc, Iso.hom_inv_id_assoc, P.ψ_π₁]

theorem GraphModel.ψW_graphOverToS (P : GraphModel L s₀ s₁ gS r p V G J B hG) (u) :
    P.ψW u ≫ graphOverToS L s₀ s₁ gS P.Uo = (pencilZ L s₀ s₁ (P.par u) gS).subschemeι := by
  rw [← GraphModel.πW_ι, ← Category.assoc, P.ψW_πW u]
  exact IsOpenImmersion.lift_fac _ _ _

end

end KLOS.Lsim

end
