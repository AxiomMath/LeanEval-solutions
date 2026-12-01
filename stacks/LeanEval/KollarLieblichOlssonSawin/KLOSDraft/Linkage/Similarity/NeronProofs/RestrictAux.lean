module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs

set_option maxSynthPendingDepth 3

/-!
# Intersection multiplicities and open immersions (helpers for `Restrict.lean`)

The local intersection multiplicity `KLOS.intersMult` is computed in a local ring, so it is
unchanged when the ambient scheme is replaced by an open subscheme containing the curve.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

/-- The length of a cyclic module `R ⧸ I` is invariant under a ring isomorphism. -/
theorem length_quotient_comap_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (J : Ideal S) :
    Module.length R (R ⧸ J.comap e) = Module.length S (S ⧸ J) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_orderIso e.idealComapOrderIso J

/-- **`intersMult` is local:** it is unchanged under composing with an open immersion. -/
theorem intersMult_comp_openImmersion {X Y C : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (g : C ⟶ Y) (c : C) (y : Y) :
    KLOS.intersMult (g ≫ j) c (j y) = KLOS.intersMult g c y := by
  have hspec : j y ⤳ (g ≫ j) c ↔ y ⤳ g c := j.isOpenEmbedding.isInducing.specializes_iff
  unfold KLOS.intersMult
  by_cases h : y ⤳ g c
  · have h1 : j y ⤳ (g ≫ j) c := hspec.mpr h
    rw [dif_pos h1, dif_pos h]
    unfold KLOS.locIntersectionMult
    let e : X.presheaf.stalk (j (g c)) ≃+* Y.presheaf.stalk (g c) :=
      (asIso (j.stalkMap (g c))).commRingCatIsoToRingEquiv
    have he : (e : X.presheaf.stalk (j (g c)) →+* Y.presheaf.stalk (g c)) =
        (j.stalkMap (g c)).hom := rfl
    have hdiv : divisorIdealAt ((g ≫ j) c) (j y) h1 =
        (divisorIdealAt (g c) y h).comap e := by
      ext a
      change X.presheaf.stalkSpecializes h1 a ∈ IsLocalRing.maximalIdeal _ ↔
        Y.presheaf.stalkSpecializes h (j.stalkMap (g c) a) ∈ IsLocalRing.maximalIdeal _
      rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply j y (g c) h a]
      simp only [IsLocalRing.mem_maximalIdeal]
      exact (map_mem_nonunits_iff (j.stalkMap y).hom _).symm
    have hsub : subschemeIdealAt (g ≫ j) c = (subschemeIdealAt g c).comap e := by
      ext a
      change (g ≫ j).stalkMap c a = 0 ↔ g.stalkMap c (j.stalkMap (g c) a) = 0
      rw [Scheme.Hom.stalkMap_comp]
      rfl
    have hsup : divisorIdealAt ((g ≫ j) c) (j y) h1 ⊔ subschemeIdealAt (g ≫ j) c =
        (divisorIdealAt (g c) y h ⊔ subschemeIdealAt g c).comap e := by
      rw [hdiv, hsub]
      exact (e.idealComapOrderIso.map_sup _ _).symm
    rw [hsup]
    exact length_quotient_comap_ringEquiv e _
  · rw [dif_neg (fun h1 => h (hspec.mp h1)), dif_neg h]

/-- If `g ≫ j = ι` and the image of `ι` is not contained in `closure {j p}`, then the image of the
generic point of `C` under `g` is not in `closure {p}`. -/
theorem genericPoint_not_mem_closure_of_comp {X Y C : Scheme.{u}} [IrreducibleSpace C]
    (j : Y ⟶ X) (g : C ⟶ Y) (ι : C ⟶ X) (hfac : g ≫ j = ι) (p : Y)
    (hp : ¬ Set.range ι ⊆ closure {j p}) : g (genericPoint C) ∉ closure {p} := by
  intro hmem
  apply hp
  rintro _ ⟨c, rfl⟩
  have h1 : j p ⤳ j (g (genericPoint C)) :=
    (specializes_iff_mem_closure.mpr hmem).map j.continuous
  have h2 : j (g (genericPoint C)) = ι (genericPoint C) := by rw [← hfac]; rfl
  rw [h2] at h1
  exact specializes_iff_mem_closure.mp (h1.trans ((genericPoint_specializes c).map ι.continuous))

end KLOS.Lsim

end
