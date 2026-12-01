module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRectangularEvenKernel
open UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaEuclidean TernaryThetaRectangularLattice

lemma gaussian_vector (z τ : ℍ) (w : Fin 3→ℝ) :
    TernaryThetaEuclidean.gaussian z τ (vector w)=TernaryThetaSchwartz.gaussian z τ w := by
  rw [TernaryThetaEuclidean.gaussian_vector,TernaryThetaSchwartz.gaussian_apply]

/-- Genuine even Gaussian on the SAME rectangular discriminant point. -/
def term (M N : ℕ) (r : Residues M N) (z τ : ℍ) (w : Fin 3→ℤ) : ℂ :=
  TernaryThetaSchwartz.gaussian z τ (point M N r w)

lemma term_euclidean (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N)
    (z τ : ℍ) (w : Fin 3→ℤ) :
    term M N r z τ w=TernaryThetaEuclidean.gaussian z τ
      (vector (realParameter M N (TernaryThetaRectangularCosetArithmetic.representative M N r))+
        vector ![(M:ℝ)*(w 0:ℝ),(w 1:ℝ),(N:ℝ)*(w 2:ℝ)]) := by
  rw [term,point_eq_shift,←gaussian_vector]
  rfl

lemma summable (M N : ℕ) [NeZero M] [NeZero N] (r : Residues M N) (z τ : ℍ) :
    Summable (term M N r z τ) := by
  have h := (integerEquiv M N).summable_iff.mpr
    (LatticePoisson.summable_periodisation (TernaryThetaRectangularLattice.lattice M N)
      (TernaryThetaEuclidean.gaussian z τ)
      (vector (realParameter M N (TernaryThetaRectangularCosetArithmetic.representative M N r))))
  simp only [Function.comp_def,integerEquiv_coe] at h
  exact h.congr (fun w=>(term_euclidean M N r z τ w).symm)

def raw (M N : ℕ) (r : Residues M N) (z τ : ℍ) : ℂ := ∑'w,term M N r z τ w

/-- Signature-(2,1) even normalization; no odd polynomial or negative-half-weight factor. -/
def normalized (M N : ℕ) (r : Residues M N) (z τ : ℍ) : ℂ := (Real.sqrt τ.im:ℂ)*raw M N r z τ

end DirichletWeylBound.TernaryThetaRectangularEvenKernel
