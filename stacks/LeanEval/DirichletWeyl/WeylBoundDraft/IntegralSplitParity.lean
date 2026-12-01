module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IntegralSplitParity
open Matrix TernaryTraceZero
open scoped MatrixGroups

/-- The genuine integral lattice whose reduction modulo two is a scalar matrix. -/
def selected (v : Fin 3→ℤ) : Prop := (2:ℤ)∣v 1 ∧ (2:ℤ)∣v 2

lemma selected_conjugate (g : SL(2,ℤ)) (v : Fin 3→ℤ) (hv : selected v) :
    selected (conjugate g v) := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := hv
  constructor
  · refine ⟨g 0 0^2*b-g 0 0*g 0 1*v 0-g 0 1^2*c,?_⟩
    simp only [conjugate,Matrix.cons_val_one,Matrix.cons_val_zero]
    rw [hb,hc]
    ring
  · refine ⟨g 1 1^2*c+g 1 0*g 1 1*v 0-g 1 0^2*b,?_⟩
    change g 1 1^2*v 2+2*g 1 0*g 1 1*v 0-g 1 0^2*v 1=_
    rw [hb,hc]
    ring

lemma selected_conjugate_iff (g : SL(2,ℤ)) (v : Fin 3→ℤ) :
    selected (conjugate g v) ↔ selected v := by
  constructor
  · intro h
    have hi := selected_conjugate g⁻¹ (conjugate g v) h
    rwa [←conjugate_mul,inv_mul_cancel,conjugate_one] at hi
  · exact selected_conjugate g v

lemma selected_diagonal : selected ![1,0,0] := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
lemma not_selected_second : ¬selected ![1,1,0] := by norm_num [selected]

/-- At norm one the actual local parity condition singles out exactly the diagonal integral class. -/
lemma selected_iff_diagonal (v : Fin 3→ℤ) (hv : quadratic v=1) :
    selected v ↔ ∃g : SL(2,ℤ),conjugate g ![1,0,0]=v := by
  constructor
  · intro hs
    obtain ⟨g,e,he,hg⟩ := IntegralSplitConjugacy.two_classes v hv
    rcases he with rfl|rfl
    · exact ⟨g,hg⟩
    · rw [←hg,selected_conjugate_iff] at hs
      exact False.elim (not_selected_second hs)
  · rintro ⟨g,rfl⟩
    exact selected_conjugate g _ selected_diagonal

end DirichletWeylBound.IntegralSplitParity
