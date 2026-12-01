module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected

set_option maxSynthPendingDepth 3

/-!
# Leaf E, algebraic part: `Γ(T, 𝒪) = K` at a rational point

A proper, geometrically reduced, geometrically connected scheme `T` over a field `K` (Stacks 0BUG (7)
gives `K ≅ Γ(T, 𝒪)`) has bijective evaluation `Γ(T, 𝒪) → κ(w)` at every `K`-rational point `w`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Link.Res

theorem gammaEval_bijective_of_section {K : Type u} [Field K] {T : Scheme.{u}}
    (g : T ⟶ Spec (.of K)) [IsProper g] [GeometricallyReduced g] [GeometricallyConnected g]
    (σ : Spec (.of K) ⟶ T) (hσ : σ ≫ g = 𝟙 _) (w : T) (hw : w ∈ Set.range σ) :
    Function.Bijective (T.Γevaluation w) := by
  obtain ⟨x, rfl⟩ := hw
  have hiso := Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K g
  have h1 : Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hiso
  haveI : IsClosedImmersion (σ ≫ g) := by rw [hσ]; infer_instance
  haveI : IsClosedImmersion σ := IsClosedImmersion.of_comp σ g
  haveI : IsPreimmersion σ := inferInstance
  have hnat := Scheme.Γevaluation_naturality σ x
  have hres := residueFieldMap_bijective σ x
  have hev : Function.Bijective ((Spec (.of K)).Γevaluation x) := by
    haveI : IsIntegral (Spec (.of K)) := inferInstance
    haveI : Subsingleton (Spec (.of K)) := inferInstance
    exact gammaEvaluation_bijective _ x
  have hid : ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop) ≫ σ.appTop =
      (Scheme.ΓSpecIso (.of K)).inv := by
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hσ]; simp
  have hσ' : Function.Bijective σ.appTop := by
    have h2 : Function.Bijective (σ.appTop ∘ ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop)) := by
      have e : (σ.appTop ∘ ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop)) =
          (Scheme.ΓSpecIso (.of K)).inv := by
        ext a; exact congrArg (fun φ => φ.hom a) hid
      rw [e]; exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    refine ⟨?_, h2.2.of_comp⟩
    intro a b hab
    obtain ⟨a', rfl⟩ := h1.2 a
    obtain ⟨b', rfl⟩ := h1.2 b
    exact congrArg _ (h2.1 hab)
  have hR : Function.Bijective ((σ.appTop ≫ (Spec (.of K)).Γevaluation x).hom) :=
    hev.comp hσ'
  have hL : (T.Γevaluation (σ x) ≫ σ.residueFieldMap x).hom = (σ.appTop ≫ (Spec (.of K)).Γevaluation x).hom := by
    rw [hnat]
  rw [← hL] at hR
  have hinj := hres.1
  refine ⟨?_, ?_⟩
  · exact (show Function.Injective ((σ.residueFieldMap x).hom ∘ (T.Γevaluation (σ x)).hom) from hR.1).of_comp
  · intro b
    obtain ⟨a, ha⟩ := hR.2 ((σ.residueFieldMap x).hom b)
    exact ⟨a, hinj (by simpa using ha)⟩

end KLOS.Link.Res

end
