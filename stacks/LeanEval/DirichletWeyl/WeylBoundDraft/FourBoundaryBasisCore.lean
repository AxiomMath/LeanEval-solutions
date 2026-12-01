module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorRows
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRows
public import Mathlib.Data.Fin.VecNotation

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.FourBoundaryBasisCore
open Complex BoundaryFourTensorRows

/-- The three literal original modulus-four boundary rows, in zero/unit/middle order. -/
noncomputable def row (r : Fin 3) : ZMod 4×ZMod 4→ℂ :=
  ![(fun cd=>zeroRow cd.1 cd.2),(fun cd=>unitRow cd.1 cd.2),(fun cd=>middleRow cd.1 cd.2)] r

/-- Their exact counting masses. -/
def mass (r : Fin 3) : ℝ := ![2,8,2] r

/-- The concrete finite supports of the three distinct original rows. -/
def support (r : Fin 3) (c d : ZMod 4) : Bool :=
  if r=0 then decide (c=0 ∧ IsUnit d) else if r=1 then decide (IsUnit c)
  else decide (c=2 ∧ IsUnit d)

/-- Each literal row is exactly the indicator of its finite support. -/
theorem row_indicator (r : Fin 3) (c d : ZMod 4) :
    row r (c,d)=if support r c d then 1 else 0 := by
  fin_cases r
  · change (if c=0 then (if IsUnit d then (1:ℂ) else 0) else 0)=
      if decide (c=0 ∧ IsUnit d)=true then 1 else 0
    simp only [decide_eq_true_eq,ite_and]
  · change (if IsUnit c then (1:ℂ) else 0)=if decide (IsUnit c)=true then 1 else 0
    simp only [decide_eq_true_eq]
  · change (if c=2 then (if IsUnit d then (1:ℂ) else 0) else 0)=
      if decide (c=2 ∧ IsUnit d)=true then 1 else 0
    simp only [decide_eq_true_eq,ite_and]

/-- The finite support is invariant under the original upper unipotent action. -/
theorem support_unipotent (r : Fin 3) (c d b : ZMod 4) :
    support r c (c*b+d)=support r c d := by
  have H : ∀ (r : Fin 3) (c d b : ZMod 4),support r c (c*b+d)=support r c d := by decide +kernel
  exact H r c d b

/-- Unit diagonal action preserves each of the three supports. -/
theorem support_diagonal (r : Fin 3) (u : (ZMod 4)ˣ) (c d : ZMod 4) :
    support r ((u⁻¹:(ZMod 4)ˣ)*c) ((u:ZMod 4)*d)=support r c d := by
  have H : ∀ (r : Fin 3) (u : (ZMod 4)ˣ) (c d : ZMod 4),
    support r ((u⁻¹:(ZMod 4)ˣ)*c) ((u:ZMod 4)*d)=support r c d := by decide +kernel
  exact H r u c d

/-- Every scalar, including nonunits, has exactly the principal-character support action. -/
theorem support_scalar (r : Fin 3) (a c d : ZMod 4) :
    support r (a*c) (a*d)=(decide (IsUnit a) && support r c d) := by
  have H : ∀ (r : Fin 3) (a c d : ZMod 4),
    support r (a*c) (a*d)=(decide (IsUnit a) && support r c d) := by decide +kernel
  exact H r a c d

/-- Every point in the actual support has a determinant-one top-row fiber. -/
theorem support_primitive (r : Fin 3) (c d : ZMod 4) (h : support r c d=true) :
    Nonempty (FiniteTopRows.Row c d) := by
  have H : ∀ (r : Fin 3) (c d : ZMod 4),support r c d=true→IsUnit c ∨ IsUnit d := by decide +kernel
  rcases H r c d h with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨⟨(0,-(u⁻¹:(ZMod 4)ˣ)),by simp⟩⟩
  · exact ⟨⟨((u⁻¹:(ZMod 4)ˣ),0),by simp⟩⟩

end DirichletWeylBound.FourBoundaryBasisCore
