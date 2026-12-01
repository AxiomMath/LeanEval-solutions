module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODSections
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare

set_option maxSynthPendingDepth 3

/-!
# `𝒪(E)` is invertible and coherent when `E` is locally principal
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- `E` is locally principal: near every point `E = -div g`. -/
def Div.IsLocPrincipal (E : Div X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ g : X.functionField, g ≠ 0 ∧
    ∀ Z : CodimOne X, Z.1 ∈ U → E Z + X.ord g Z.1 = 0

theorem OD_isLocallyTrivial {E : Div X} (hE : E.IsLocPrincipal) :
    Stacks.SheafOfModules.Invertible.IsLocallyTrivial (R := X.ringCatSheaf) (OD E) := by
  choose U hxU g hg0 hg using hE
  refine ⟨X, U, ?_, fun x => ?_⟩
  · rw [Opens.coversTop_iff]
    exact top_unique fun y _ => Opens.mem_iSup.mpr ⟨y, hxU y⟩
  · exact ⟨odOverIso E ⟨x, hxU x⟩ (hg x) (hg0 x)⟩

theorem OD_isInvertibleStacks {E : Div X} (hE : E.IsLocPrincipal) :
    Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (OD E) := by
  haveI := OD_isLocallyTrivial hE
  have h := Stacks.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial
    (OD E)
  exact Stacks.SheafOfModules.Invertible.isInvertible_of_isFiniteLocallyFreeOfRank_one' (OD E) h

theorem OD_isInvertible {E : Div X} (hE : E.IsLocPrincipal) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (OD E) :=
  (OD_isInvertibleStacks hE).toAlgebraicGeometry

theorem OD_isInvertibleModule {E : Div X} (hE : E.IsLocPrincipal) :
    Stacks.Ample.IsInvertibleModule X (OD E) :=
  OD_isInvertible hE

theorem OD_isCoherent {E : Div X} (hE : E.IsLocPrincipal) : (OD E).IsCoherent :=
  haveI := OD_isInvertible hE
  Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X (OD E)

end KLOS

end
