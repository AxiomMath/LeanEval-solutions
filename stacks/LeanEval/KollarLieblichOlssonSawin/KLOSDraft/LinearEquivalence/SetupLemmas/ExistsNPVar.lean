module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ConstantField

set_option maxSynthPendingDepth 3

/-!
# Reduction to the constant field `Γ(X, 𝒪_X)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

section
variable {X : Scheme.{u}} {K : Type u} [Field K]

theorem comp_toSpecΓ_eq (f : X ⟶ Spec (.of K)) :
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom)) = f := by
  have h := Scheme.toSpecΓ_naturality f
  rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, ← h]
  simp

theorem finite_constantField [IsIntegral X] (f : X ⟶ Spec (.of K)) [IsProper f] :
    letI : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
    Module.Finite K Γ(X, ⊤) := by
  letI : Algebra K Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  rw [← RingHom.finite_algebraMap]
  exact (finite_appTop_of_universallyClosed K f).comp
      (RingHom.Finite.of_surjective ((Scheme.ΓSpecIso (.of K)).inv.hom)
        (fun x => ⟨(Scheme.ΓSpecIso (.of K)).hom.hom x, by simp⟩))

theorem isProjectiveHom_of_comp_field {k' : Type u} [Field k'] (φ : K →+* k')
    (f' : X ⟶ Spec (.of k')) (f : X ⟶ Spec (.of K))
    (h : f' ≫ Spec.map (CommRingCat.ofHom φ) = f) (hf : IsProjectiveHom f) :
    IsProjectiveHom f' := by
  apply isProjectiveHom_of_isProjectiveMorphism
  apply IsProjectiveMorphism.of_comp f' (Spec.map (CommRingCat.ofHom φ))
  rw [h]
  exact isProjectiveMorphism_of_isProjectiveHom hf

end

end KLOS

end
