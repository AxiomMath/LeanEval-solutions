module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeRationalAffine
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.RationalTranslation
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane FrickeRationalAffine MeasureTheory
open scoped MatrixGroups

def matrix (r : ℚ) : GL (Fin 2) ℚ :=
  .mkOfDetNeZero !![1,r;0,1] (by simp [Matrix.det_fin_two_of])

lemma determinant (r : ℚ) : (matrix r).val.det=1 := by
  change (!![1,r;0,1]:Matrix (Fin 2) (Fin 2) ℚ).det=1
  simp [Matrix.det_fin_two_of]

lemma positive (r : ℚ) : 0<(matrix r).val.det := by rw [determinant];norm_num

lemma point (r : ℚ) (z : ℍ) : real (matrix r)•z=(r:ℝ)+ᵥz := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (real_pos _ (positive r)),coe_vadd]
  simp [num,denom,real,matrix,GeneralLinearGroup.map_apply,add_comm]

lemma measure_preserving (r : ℚ) : MeasurePreserving (fun z : ℍ => (r:ℝ)+ᵥz) volume volume := by
  simpa only [point] using measurePreserving_smul (real (matrix r)) (volume : Measure ℍ)

lemma ae_translate (r : ℚ) {F G : ℍ→ℂ} (h : F=ᵐ[volume] G) :
    (fun z => F ((r:ℝ)+ᵥz))=ᵐ[volume](fun z => G ((r:ℝ)+ᵥz)) :=
  (measure_preserving r).quasiMeasurePreserving.ae h

end DirichletWeylBound.RationalTranslation
