module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PrimeTopCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.KStrEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivIdeal

set_option maxSynthPendingDepth 3

/-!
# Ratios of sections as ratios of functions
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem germ_mul_eq [IsNormal X] (hc : IsConstantField X κ) (Mo : SheafModel S E)
    (U : X.Opens) (hη : genericPoint X ∈ U) (f₁ f₂ : L κ E) (g : Γ(X, U))
    (h : g • Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₁) =
      Mo.M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Mo.e f₂)) :
    X.presheaf.germ U (genericPoint X) hη g * (f₁ : X.functionField) = (f₂ : X.functionField) := by
  have h1 := congrArg (fun m => (Mo.isoOD.hom.val.app (op U)).hom m) h
  erw [(Mo.isoOD.hom.val.app (op U)).hom.map_smul] at h1
  rw [ν_res hc Mo U f₁, ν_res hc Mo U f₂] at h1
  have h2 := congrArg Subtype.val h1
  have hne : (U : Set X).Nonempty := ⟨_, hη⟩
  erw [odSMul_val, odRes_val_of_nonempty E (le_top : U ≤ ⊤) hne,
    odRes_val_of_nonempty E (le_top : U ≤ ⊤) hne] at h2
  haveI : Nonempty U := ⟨⟨_, hη⟩⟩
  rw [odGerm_of_nonempty] at h2
  exact h2

end KLOS.HP647.Leaf

end
