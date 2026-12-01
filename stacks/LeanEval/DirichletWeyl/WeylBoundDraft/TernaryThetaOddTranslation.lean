module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTranslation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddTranslation
open UpperHalfPlane TernaryThetaLattice TernaryThetaOddFinite TernaryThetaOddSchwartz
open TernaryThetaCosetTranslation TernaryGaussianLattice

lemma phase_integral (v : Fin 3 → ℤ) : e (TernaryTraceZero.quadratic (real v))=1 := by
  have h : TernaryTraceZero.quadratic (real v)=((TernaryTraceZero.quadratic v:ℤ):ℝ) := by
    simp [TernaryTraceZero.quadratic,real]
  rw [h,e_int]

lemma test_translate (z τ : ℍ) (v : Fin 3 → ℤ) :
    test z (translate τ) (real v)=test z τ (real v) := by
  simp only [test_apply,translate_re,translate_im,scalarTerm_translate,phase_integral,one_mul]

lemma term_translate {N : ℕ} (z τ : ℍ) (v : Lattice N) : term z (translate τ) v=term z τ v := by
  simp only [term,test_translate]

lemma raw_translate (N : ℕ) (z τ : ℍ) :
    TernaryThetaOddFinite.raw N z (translate τ)=TernaryThetaOddFinite.raw N z τ := by
  simp only [TernaryThetaOddFinite.raw,term_translate]

lemma normalized_translate (N : ℕ) (z τ : ℍ) :
    TernaryThetaOddFinite.normalized N z (translate τ)=TernaryThetaOddFinite.normalized N z τ := by
  simp only [TernaryThetaOddFinite.normalized,translate_im,raw_translate]

end DirichletWeylBound.TernaryThetaOddTranslation
