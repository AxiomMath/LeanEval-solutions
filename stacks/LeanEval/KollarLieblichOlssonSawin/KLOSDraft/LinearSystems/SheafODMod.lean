module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODSheaf

set_option maxSynthPendingDepth 3



/-!
# `𝒪(D)` as an object of `X.Modules`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (D : Div X)

theorem odRes_smul {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (g : odGroup D U) :
    odRes D h (a • g) = (X.presheaf.map (homOfLE h).op a) • odRes D h g := by
  apply Subtype.ext
  by_cases hV : (V : Set X).Nonempty
  · have : Nonempty V := ⟨⟨hV.some, hV.some_mem⟩⟩
    have : Nonempty U := ⟨⟨hV.some, h hV.some_mem⟩⟩
    rw [odRes_val_of_nonempty D h hV, odSMul_val, odSMul_val, odRes_val_of_nonempty D h hV,
      odGerm_of_nonempty, odGerm_of_nonempty, Scheme.germToFunctionField_res]
  · rw [odRes_of_empty D h hV, odRes_of_empty D h hV]
    simp [odSMul_val]

instance odModuleAt (U : (Opens X)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) ((odPresheaf D).obj U) :=
  odModule D U.unop

theorem odPresheaf_map_smul ⦃U V : (Opens X)ᵒᵖ⦄ (f : U ⟶ V) (r : X.ringCatSheaf.obj.obj U)
    (m : (odPresheaf D).obj U) :
    (odPresheaf D).map f (r • m) = X.ringCatSheaf.obj.map f r • (odPresheaf D).map f m :=
  odRes_smul D (leOfHom f.unop) r m

/-- `𝒪(D)` as a presheaf of modules. -/
def odPreMod : PresheafOfModules X.ringCatSheaf.obj :=
  PresheafOfModules.ofPresheaf (odPresheaf D) (odPresheaf_map_smul D)

/-- **`𝒪(D)`** as an `𝒪_X`-module. -/
def OD : X.Modules where
  val := odPreMod D
  isSheaf := odPresheaf_isSheaf D

end KLOS

end
