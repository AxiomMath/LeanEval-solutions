module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# S2 proofs: `g` is a morphism over `Spec k`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

theorem eq_toSpecΓ_comp {X : Scheme.{u}} {R : CommRingCat.{u}} (h : X ⟶ Spec R) :
    h = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ h.appTop) := by
  have h1 := Scheme.toSpecΓ_naturality h
  rw [← SpecMap_ΓSpecIso_hom] at h1
  have h4 : Spec.map (Scheme.ΓSpecIso R).hom ≫ Spec.map (Scheme.ΓSpecIso R).inv = 𝟙 _ := by
    rw [← Spec.map_comp]; simp
  calc h = (h ≫ Spec.map (Scheme.ΓSpecIso R).hom) ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
        rw [Category.assoc, h4, Category.comp_id]
    _ = _ := by rw [h1, Category.assoc, ← Spec.map_comp]

theorem Pencil.g_comp_toSpec (P : Pencil L m₁) :
    P.g fC ≫ AffLine.toSpec k = P.U.ι ≫ fC := by
  rw [eq_toSpecΓ_comp (P.U.ι ≫ fC)]
  unfold Pencil.g AffLine.toSpec
  rw [Category.assoc]
  erw [← Spec.map_comp]
  congr 2
  ext a
  simp [algGamma]
  change (C.presheaf.map (eqToHom _)).hom
    (Polynomial.eval₂ (@algebraMap k _ _ _ (algGamma fC P.U)) P.f (Polynomial.C a)) = _
  erw [Polynomial.eval₂_C]
  change (C.presheaf.map (eqToHom _)).hom
    (((Scheme.ΓSpecIso (.of k)).inv ≫ fC.appTop ≫ C.presheaf.map (homOfLE le_top).op).hom a) = _
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem Pencil.Yg_comp_toSpec' (P : Pencil L m₁) (c : C) :
    P.Yg fC c ≫ AffLine.toSpec k = P.Yf fC c := by
  have h := Pencil.g_comp_toSpec (fC := fC) P
  have h2 := morphismRestrict_ι (Stacks.Chow.integralComponentAt c).subschemeι P.U
  unfold Pencil.Yg Pencil.Yf Pencil.Y
  rw [Category.assoc, h, ← Category.assoc, h2, Category.assoc]

end KLOS.S893

end
