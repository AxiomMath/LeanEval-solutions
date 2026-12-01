module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetRegularity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenIndexed
open UpperHalfPlane Complex
open TernaryThetaLattice TernaryThetaAffineEvenFinite
variable {q : ℕ} [NeZero q]

/-- Reindex the SAME lattice by its genuine integral parameter equivalence. -/
def indexedTerm (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) : ℂ :=
  term χ z τ (parameter (q*q) w)

lemma indexed_formula (χ : DirichletCharacter ℂ q) (z τ : ℍ) (w : Fin 3→ℤ) :
    indexedTerm χ z τ w=TernaryThetaAffineFinite.indexed χ w*TernaryThetaCosetKernel.term (q*q) 0 z τ w := by
  rw [TernaryThetaCosetRegularity.term_zero]
  rw [indexedTerm,term_eq]
  rfl

lemma raw_eq (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ z τ=∑'w : Fin 3→ℤ,indexedTerm χ z τ w :=
  ((tripleEquiv (q*q)).tsum_eq (term χ z τ)).symm

lemma summable_indexed (χ : DirichletCharacter ℂ q) (z τ : ℍ) : Summable (indexedTerm χ z τ) :=
  (summable_term χ z τ).comp_injective (tripleEquiv (q*q)).injective

omit [NeZero q] in
lemma continuous_indexed (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    Continuous (fun p : ℍ×ℍ=>indexedTerm χ p.1 p.2 w) :=
  continuous_term χ (parameter (q*q) w)

end DirichletWeylBound.TernaryThetaAffineEvenIndexed
