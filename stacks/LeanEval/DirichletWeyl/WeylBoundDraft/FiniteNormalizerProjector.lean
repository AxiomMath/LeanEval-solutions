module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationProjector

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteNormalizerProjector
open FinitePermutationProjector
variable {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R)) (e : Equiv.Perm R)
variable (he : ∀k : H,e⁻¹*k.val*e∈H)

/-- Injective conjugation on a finite actual subgroup is automatically bijective. -/
def conjugation (k : H) : H := ⟨e⁻¹*k.val*e,he k⟩

omit [Fintype R] in
lemma conjugation_injective : Function.Injective (conjugation H e he) := by
  intro k l hkl
  apply Subtype.ext
  exact mul_left_cancel (mul_right_cancel (congrArg Subtype.val hkl))

def equivalence : H ≃ H := Equiv.ofBijective (conjugation H e he)
  ⟨conjugation_injective H e he,Finite.surjective_of_injective (conjugation_injective H e he)⟩

lemma equivalence_apply (k : H) (r : R) :
    (equivalence H e he k).val r=e.symm (k.val (e r)) := rfl

include he in
/-- Actual finite source averaging commutes with every proved normalizing permutation. -/
lemma project_pull (U : R→ℂ) (r : R) :
    project H (fun s=>U (e s)) r=project H U (e r) := by
  unfold project
  congr 1
  rw [←Equiv.sum_comp (equivalence H e he) (fun k : H=>U (e (k.val r)))]
  simp only [equivalence_apply,Equiv.apply_symm_apply]

include he in
lemma project_left_coset (k : H) (U : R→ℂ) (r : R) :
    project H (fun s=>U (k.val (e s))) r=project H U (e r) := by
  rw [project_pull H e he (fun s=>U (k.val s))]
  exact congrFun (FinitePermutationProjector.project_pull H U k) (e r)

end DirichletWeylBound.FiniteNormalizerProjector
