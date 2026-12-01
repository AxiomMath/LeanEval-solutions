module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDiagonalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNormalizedMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffCuspScalarKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLeftPeriodization
open Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspKernelTerms AllCuspStabilizer
open HyperbolicQuotient CuspScaling EffectiveNebentypus Complex MeasureTheory
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma sum_cutoff (x : ℝ) : (∑' n : ℤ, (HorizontalMeanPartition.cutoff (x+n):ℂ))=1 := by
  have h := AllCuspDiagonalKernel.sum_cutoff (x-⌊x⌋) ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  rw [← (Equiv.addLeft ⌊x⌋).tsum_eq (fun n : ℤ => (HorizontalMeanPartition.cutoff (x-⌊x⌋+n):ℂ))] at h
  simpa only [Equiv.coe_addLeft,Int.cast_add,←add_assoc,sub_add_cancel] using h

/-- The genuine height seed obtained by removing only the compact horizontal cutoff. -/
def uncut (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (x r : ℝ) : ℂ :=
  (character χ a)⁻¹ * (Real.exp (Real.log (transition χ i j a x r).im/2):ℂ) *
    g.val (Real.log (transition χ i j a x r).im)

lemma term_eq_cutoff (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (x r : ℝ) :
    term χ i j g a x r = (HorizontalMeanPartition.cutoff (transition χ i j a x r).re:ℂ) *
      uncut χ i j g a x r := by unfold term uncut; ring

lemma transition_left (i j : SingularCusp χ) (a : effectiveGamma0 q) (n : ℤ) (x r : ℝ) :
    transition χ i j (translation χ j n*a) x r = (n:ℝ)+ᵥ transition χ i j a x r := by
  unfold transition
  rw [mul_smul]
  have h : a • point χ i x r = scaling q (RationalCuspAtlas.matrix j.val) •
      ((scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • point χ i x r)) := by simp
  conv_lhs => rw [h]
  exact translation_action χ j n _

lemma term_left (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (n : ℤ) (x r : ℝ) :
    term χ i j g (translation χ j n*a) x r =
      (HorizontalMeanPartition.cutoff ((transition χ i j a x r).re+n):ℂ) * uncut χ i j g a x r := by
  rw [term,transition_left,map_mul,character_translation,one_mul]
  simp only [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  unfold uncut
  rw [add_comm (n:ℝ)]
  ring

/-- The actual target stabilizer partition removes the original horizontal cutoff. -/
theorem left_sum (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) (x r : ℝ) :
    (∑' n : ℤ, term χ i j g (translation χ j n*a) x r)=uncut χ i j g a x r := by
  simp_rw [term_left]
  rw [tsum_mul_right,sum_cutoff,one_mul]

/-- The conjugated full-line kernel has character rho, including the inverse from the seed. -/
theorem fullLine_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (b : CongruenceSubgroup.Gamma0 q) (hb : ¬AllCuspOrbitTransport.Linked χ i j (gamma0Projection q b)) (r : ℝ) :
    (Real.exp (-r/2):ℂ) * (∫ x : ℝ, conj (uncut χ i j g (gamma0Projection q b) x r)) =
      character χ (gamma0Projection q b) *
        OffCuspScalarKernel.kernel g.val (AllCuspNormalizedMatrix.matrix χ i j b 1 0) r := by
  have hc := AllCuspNormalizedMatrix.lowerLeft_ne_zero χ i j b hb
  rw [← OffCuspScalarKernel.fullLine_eq_kernel g.val hc (AllCuspNormalizedMatrix.matrix χ i j b 1 1) r]
  unfold OffCuspScalarKernel.fullLine
  simp only [uncut, map_mul, Complex.inv_eq_conj (norm_character χ _), conj_conj, Complex.conj_ofReal]
  simp_rw [AllCuspNormalizedMatrix.transition_im]
  change (Real.exp (-r/2):ℂ) * (∫ x : ℝ, (character χ (gamma0Projection q b) *
    (Real.exp (Real.log (OffCuspScalarKernel.height (AllCuspNormalizedMatrix.matrix χ i j b 1 0)
      (AllCuspNormalizedMatrix.matrix χ i j b 1 1) x r)/2):ℂ)) *
      conj (g.val (Real.log (OffCuspScalarKernel.height (AllCuspNormalizedMatrix.matrix χ i j b 1 0)
      (AllCuspNormalizedMatrix.matrix χ i j b 1 1) x r)))) = _
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring

end DirichletWeylBound.AllCuspLeftPeriodization
