module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleOrthogonality
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFiniteAtoms
open Classical Complex BoundaryFixedScalarExpansion BoundaryCompatibleNormalForm
open scoped ComplexConjugate

/-- Actual fixed-character atoms are a finite family of functions, even though they admit
arbitrarily nested CRT tensor presentations. Distinct atoms have disjoint nonempty supports. -/
theorem finite {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q) :
    Finite {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} := by
  let α := {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}
  have hex (A : α) : ∃ x,A.val x≠0 := by
    simpa only [Pi.zero_apply] using Function.ne_iff.mp
      (BoundaryCompatibleNorm.atom_ne_zero ho χ A.val A.property.1)
  let point (A : α) := Classical.choose (hex A)
  have hp (A : α) : A.val (point A)≠0 := Classical.choose_spec (hex A)
  apply Finite.of_injective point
  intro A B hab
  by_contra hn
  have hv : A.val≠B.val := fun h => hn (Subtype.ext h)
  have hh := BoundaryCompatibleOrthogonality.equal_or_cross_zero χ A.val B.val
    (of_atom A.property.1 ho) (of_atom B.property.1 ho)
  have hz := (hh.resolve_left hv) (point A)
  have hB : B.val (point A)≠0 := by rw [hab];exact hp B
  exact (mul_ne_zero (hp A) (by simpa only [map_ne_zero] using hB)) hz

/-- A concrete finite indexing type of distinct genuine fixed-character atoms. -/
@[instance_reducible]
def fintype {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q) :
    Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} := by
  letI := finite ho χ ψ
  exact Fintype.ofFinite _

/-- Every member of this finite family has strictly positive counting-measure mass. -/
theorem positive {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}) :
    0<BoundaryFiniteNorm.squared A.val :=
  BoundaryCompatibleNorm.hasForm_positive χ A.val (of_atom A.property.1 ho)

end DirichletWeylBound.BoundaryFiniteAtoms
