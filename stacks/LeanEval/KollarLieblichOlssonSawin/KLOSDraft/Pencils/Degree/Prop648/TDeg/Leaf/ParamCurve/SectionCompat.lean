module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.StalkCompat

set_option maxSynthPendingDepth 3

/-!
# Compatibility of `g^#` with `ι` on sections
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

variable {X Γ : Scheme.{u}} [IsIntegral X] [IsIntegral Γ]

theorem germ_compat (U : X.Opens) (g : U.toScheme ⟶ Γ) (ιf : Γ.functionField →+* X.functionField)
    (hcompat : ∀ w : U.toScheme,
      ∃ ρ : Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk (U.ι w),
        (∀ a, algebraMap (X.presheaf.stalk (U.ι w)) X.functionField (ρ.hom a) =
          ιf (algebraMap (Γ.presheaf.stalk (g w)) Γ.functionField a)) ∧
        ∀ hx : U.ι w ∈ U, U.fromSpecStalkOfMem (U.ι w) hx ≫ g = Spec.map ρ ≫ Γ.fromSpecStalk (g w))
    (V : Γ.Opens) (w₀ : U.toScheme) (hw₀ : g w₀ ∈ V) (r : Γ(Γ, V)) :
    haveI : Nonempty (U.ι ''ᵁ (g ⁻¹ᵁ V)) := ⟨⟨U.ι w₀, w₀, hw₀, rfl⟩⟩
    haveI : Nonempty V := ⟨⟨g w₀, hw₀⟩⟩
    X.germToFunctionField (U.ι ''ᵁ (g ⁻¹ᵁ V)) (show Γ(X, U.ι ''ᵁ (g ⁻¹ᵁ V)) from g.app V r) =
      ιf (Γ.germToFunctionField V r) := by
  haveI : Nonempty (U.ι ''ᵁ (g ⁻¹ᵁ V)) := ⟨⟨U.ι w₀, w₀, hw₀, rfl⟩⟩
  haveI : Nonempty V := ⟨⟨g w₀, hw₀⟩⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := hcompat w₀
  have hmem : U.ι w₀ ∈ U.ι ''ᵁ (g ⁻¹ᵁ V) := ⟨w₀, hw₀, rfl⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X (U := U.ι ''ᵁ (g ⁻¹ᵁ V)) (x := U.ι w₀) hmem,
    ← Scheme.algebraMap_germ_eq_germToFunctionField Γ (U := V) (x := g w₀) hw₀, ← hρ1]
  congr 1
  have hw : w₀ ∈ g ⁻¹ᵁ V := hw₀
  have e1 := ConcreteCategory.congr_hom
    (Scheme.Opens.germ_stalkIso_hom U (V := g ⁻¹ᵁ V) w₀ hw) (g.app V r)
  have e2 := ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap g V w₀ hw₀) r
  have e3 := stalkMap_eq_of_spec_eq' U g w₀ (by exact w₀.2) ρ (hρ2 _)
    (Γ.presheaf.germ V (g w₀) hw₀ r)
  have e4 := Scheme.Opens.stalkIso_inv U w₀
  simp only [ConcreteCategory.comp_apply] at e1 e2
  refine e1.symm.trans ?_
  rw [← e2, ← e3, ← e4]
  exact (U.stalkIso w₀).inv_hom_id_apply _

end KLOS.Pencil.ParamCurve

end
