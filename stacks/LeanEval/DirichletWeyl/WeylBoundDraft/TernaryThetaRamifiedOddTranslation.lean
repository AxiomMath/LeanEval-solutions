module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddParity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddTranslation
open UpperHalfPlane Complex TernaryThetaLattice TernaryGaussianLattice TernaryTraceZero
open TernaryThetaRamifiedOddFinite TernaryThetaOddSchwartz TernaryThetaCosetTranslation

lemma integral_quadratic (N : ℕ) (v : Lattice N) :
    quadratic (real v.val)=(quadratic v.val:ℤ) := by simp [quadratic,real]

variable {q : ℕ}

/-- Integral quadratic values give genuine unit target translation without an auxiliary phase. -/
lemma term_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) (v : Lattice (q*q)) :
    term χ z (translate τ) v=term χ z τ v := by
  simp only [term,test_apply,translate_re,translate_im,scalarTerm_translate,integral_quadratic,e_int,one_mul]

lemma raw_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    raw χ z (translate τ)=raw χ z τ := by
  unfold raw
  exact tsum_congr (term_translate χ z τ)

lemma normalized_translate (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    normalized χ z (translate τ)=normalized χ z τ := by
  rw [normalized,translate_im,raw_translate,normalized]

end DirichletWeylBound.TernaryThetaRamifiedOddTranslation
