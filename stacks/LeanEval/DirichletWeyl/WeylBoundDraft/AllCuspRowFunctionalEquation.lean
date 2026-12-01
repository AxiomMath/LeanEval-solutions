module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowFunctionalEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspRowFunctionalEquation
open Complex AllCuspLogPackets AllCuspFiniteRowKernel AllCuspMellinSeries AllCuspFiniteCells
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The exact Fourier-transformed arithmetic expression for the original scattering entry. -/
def transformed (i j : SingularCusp χ) (s : ℂ) : ℂ :=
  (Real.sqrt Real.pi:ℂ)*Gamma (s-1/2)/Gamma s *
    ((scale χ i j:ℂ)^(-(2*s))*(AllCuspPrimitiveRows.multiplicity χ i j*
      (FiniteRowFunctionalEquation.factor ⟨q,NeZero.pos q⟩ s*
        FiniteRowFunctionalEquation.transformed ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) s)))

/-- Actual entrywise arithmetic FE, with the original finite-row and width normalizations. -/
lemma continued_eq (i j : SingularCusp χ) (s : ℂ)
    (hs : ∀ n : ℕ,2-2*s≠-(n:ℂ)) (hs1 : 2-2*s≠1) :
    AllCuspScatteringContinuation.continued χ i j s=transformed χ i j s := by
  unfold AllCuspScatteringContinuation.continued transformed
  rw [FiniteRowFunctionalEquation.continued_eq ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j)
    (AllCuspFiniteRowParity.row_even χ i j) s hs hs1]

lemma critical_eq (i j : SingularCusp χ) {t : ℝ} (ht : t≠0) :
    AllCuspBoundaryMatrix.patched χ i j ((1/2:ℂ)+I*t)=transformed χ i j ((1/2:ℂ)+I*t) := by
  have hs : (1/2:ℂ)+I*t≠1/2 := by
    intro he
    apply ht
    have hi := congrArg Complex.im he
    simpa using hi
  rw [AllCuspBoundaryMatrix.patched_eq χ i j hs]
  exact continued_eq χ i j _ (FiniteRowFunctionalEquation.critical_nonexceptional ht).1
    (FiniteRowFunctionalEquation.critical_nonexceptional ht).2

/-- Same literal transpose convention as the frozen L² scattering multiplier. -/
lemma matrix_eq {t : ℝ} (ht : t≠0) (i j : SingularCusp χ) :
    AllCuspBoundaryMatrix.matrix χ t i j=transformed χ j i ((1/2:ℂ)+I*t) :=
  critical_eq χ j i ht

end DirichletWeylBound.AllCuspRowFunctionalEquation
