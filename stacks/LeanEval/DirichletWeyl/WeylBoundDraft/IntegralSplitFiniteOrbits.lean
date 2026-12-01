module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IntegralSplitConjugacy

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IntegralSplitFiniteOrbits
open Matrix TernaryTraceZero
open scoped MatrixGroups

/-- All integral trace-zero norm-one matrices, before imposing the original level lattice. -/
def UnitFiber := {v : Fin 3→ℤ // quadratic v=1}

instance unitFiberAction : MulAction SL(2,ℤ) UnitFiber where
  smul g v := ⟨conjugate g v.val,(quadratic_conjugate g v.val).trans v.property⟩
  one_smul v := Subtype.ext (conjugate_one v.val)
  mul_smul g h v := Subtype.ext (conjugate_mul g h v.val)

def representative (e : Fin 2) : UnitFiber := ⟨![1,(e.val:ℤ),0],by simp [quadratic]⟩

lemma representative_surjective : Function.Surjective
    (fun e : Fin 2=>Quotient.mk (MulAction.orbitRel SL(2,ℤ) UnitFiber) (representative e)) := by
  intro o
  induction o using Quotient.inductionOn with
  | h v =>
    obtain ⟨g,e,he,hg⟩ := IntegralSplitConjugacy.two_classes v.val v.property
    rcases he with rfl|rfl
    · refine ⟨0,?_⟩
      symm
      apply Quotient.sound
      exact ⟨g,Subtype.ext hg⟩
    · refine ⟨1,?_⟩
      symm
      apply Quotient.sound
      exact ⟨g,Subtype.ext hg⟩

instance finite_orbits : Finite (MulAction.orbitRel.Quotient SL(2,ℤ) UnitFiber) :=
  Finite.of_surjective _ representative_surjective

/-- Any finite-index arithmetic subgroup has only finitely many integral norm-one orbits. -/
lemma finite_subgroup_orbits (H : Subgroup SL(2,ℤ)) [H.FiniteIndex] :
    Finite (MulAction.orbitRel.Quotient H UnitFiber) := inferInstance

end DirichletWeylBound.IntegralSplitFiniteOrbits
