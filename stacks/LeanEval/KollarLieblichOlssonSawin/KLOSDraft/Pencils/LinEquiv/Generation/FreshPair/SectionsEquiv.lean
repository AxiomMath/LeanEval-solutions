module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.VeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.ZeroIso

set_option maxSynthPendingDepth 3

/-!
# Transport of global sections along an isomorphism with a sheaf model
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {κ : Type u} [Field κ]
  [Algebra κ X.functionField]

/-- The `κ`-linear isomorphism between the global sections of a module `T ≅ Mm.M` and `L κ E`. -/
def sectionsEquiv (S : KStr X κ) {E : Div X} (Mm : SheafModel S E) {T : X.Modules} (β : T ≅ Mm.M) :
    Stacks.Bertini.globalSections κ S.g T ≃ₗ[κ] L κ E :=
  let φ : Γ(T, ⊤) ≃+ Γ(Mm.M, ⊤) :=
    { toFun := Scheme.Modules.Hom.app β.hom ⊤
      invFun := Scheme.Modules.Hom.app β.inv ⊤
      left_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]; simp [Scheme.Modules.Hom.id_app]
      right_inv := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]; simp [Scheme.Modules.Hom.id_app]
      map_add' := fun x y => by simp }
  { φ.trans Mm.e.symm with
    map_smul' := fun c x => by
      apply Mm.e.injective
      rw [RingHom.id_apply, Mm.e_smul]
      show Mm.e (Mm.e.symm (φ (c • x))) = _
      rw [Mm.e.apply_symm_apply]
      show _ = S.alg κ c • Mm.e (Mm.e.symm (φ x))
      rw [Mm.e.apply_symm_apply]
      exact Scheme.Modules.Hom.app_smul β.hom (S.alg κ c)
        (show Γ(T, ⊤) from x) }

theorem e_sectionsEquiv (S : KStr X κ) {E : Div X} (Mm : SheafModel S E) {T : X.Modules}
    (β : T ≅ Mm.M) (x : Stacks.Bertini.globalSections κ S.g T) :
    Mm.e (sectionsEquiv S Mm β x) = Scheme.Modules.Hom.app β.hom ⊤ (show Γ(T, ⊤) from x) :=
  Mm.e.apply_symm_apply _

end KLOS.FreshPair

end
