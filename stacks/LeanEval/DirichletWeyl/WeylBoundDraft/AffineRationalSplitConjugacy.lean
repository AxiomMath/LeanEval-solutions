module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineSplitSelector
public import LeanEval.DirichletWeyl.WeylBoundDraft.ParitySelectedRationalTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineRationalSplitConjugacy
open UpperHalfPlane Matrix CongruenceSubgroup
open TernaryThetaEffectiveOrbits TernaryThetaFiniteSplitOrbits TernaryThetaRationalSplitConjugacy
open scoped MatrixGroups
variable {q : ℕ}

lemma parity_zero (w : Fiber (q*q) 0 1) (hw : AffineSplitSelector.selected (q*q) (embedding w).val) :
    parity w=0 :=
  (ParitySelectedRationalTransfer.selected_iff w).mp (AffineSplitSelector.parity _ _ hw)

lemma integral_mem (w : Fiber (q*q) 0 1) (hw : AffineSplitSelector.selected (q*q) (embedding w).val) :
    integral w∈Gamma0 (q*q) := by
  apply (AffineSplitSelector.diagonal_conjugate_iff (q*q) (integral w)).mp
  have h := integral_conjugate w
  rw [parity_zero w hw] at h
  rwa [h]

lemma inverse_integral_mem (w : Fiber (q*q) 0 1)
    (hw : AffineSplitSelector.selected (q*q) (embedding w).val) :
    (integral w)⁻¹∈Gamma0 (q*q) := (Gamma0 (q*q)).inv_mem (integral_mem w hw)

lemma real_factorization (w : Fiber (q*q) 0 1) :
    real w=TernaryThetaInvariant.realMatrix (integral w)*
      Matrix.SpecialLinearGroup.map (Rat.castHom ℝ) (upper (-(parity w:ℚ)/2)) := by
  unfold real rational
  rw [map_mul]
  congr 1

lemma real_eq (w : Fiber (q*q) 0 1) (hw : AffineSplitSelector.selected (q*q) (embedding w).val) :
    real w=TernaryThetaInvariant.realMatrix (integral w) := by
  rw [real_factorization,parity_zero w hw]
  simp only [Int.cast_zero,neg_zero,zero_div]
  have hu : upper 0=1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [upper]
  rw [hu,map_one,mul_one]

/-- Every contributing actual rational pullback lies in the actual source invariance group. -/
lemma source_pullback (F : ℍ→ℂ) (hF : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z)
    (w : Fiber (q*q) 0 1) (hw : AffineSplitSelector.selected (q*q) (embedding w).val) (z : ℍ) :
    F (real w • z)=F z := by
  rw [real_eq w hw,TernaryThetaInvariant.realMatrix_smul]
  exact hF ⟨integral w,integral_mem w hw⟩ z

lemma inverse_source_pullback (F : ℍ→ℂ) (hF : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z)
    (w : Fiber (q*q) 0 1) (hw : AffineSplitSelector.selected (q*q) (embedding w).val) (z : ℍ) :
    F ((real w)⁻¹ • z)=F z := by
  have H := source_pullback F hF w hw ((real w)⁻¹ • z)
  simpa only [smul_inv_smul] using H.symm

end DirichletWeylBound.AffineRationalSplitConjugacy
