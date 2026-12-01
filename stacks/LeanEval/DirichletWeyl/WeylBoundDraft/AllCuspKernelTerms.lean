module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspComplexSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspKernelTerms
open Complex MeasureTheory AllCuspLogPackets CompactLogCuspTests EffectiveNebentypus
open WeightedCompactPoincare CompactPoincareSeries
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma heightTest_exp (g : CompactLogCuspTests.Test) (r : ℝ) :
    OriginalIncompleteEisenstein.heightTest (toHeight g) (Real.exp r)=
      (Real.exp (r/2):ℂ) * (g.val r:ℂ) := by
  have h := height_exp g r
  have he : Real.exp r * Real.exp (-r/2)=Real.exp (r/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold OriginalIncompleteEisenstein.heightTest
  rw [pow_two,mul_assoc,h,← mul_assoc,he,Complex.ofReal_mul]

lemma real_seed_formula (i : SingularCusp χ) (g : CompactLogCuspTests.Test)
    (z : UpperHalfPlane) :
    (AllCuspLogPackets.seed χ i g).val z =
      (HorizontalMeanPartition.cutoff ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).re:ℂ) *
      (Real.exp (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).im/2):ℂ) *
      (g.val (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).im):ℂ) := by
  let w := (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z
  unfold AllCuspLogPackets.seed OriginalIncompleteEisenstein.seed
  rw [TransportedSmoothSeed.seed_coe]
  change (HorizontalMeanPartition.cutoff w.re:ℂ) *
    OriginalIncompleteEisenstein.heightTest (toHeight g) w.im = _
  have h := heightTest_exp g (Real.log w.im)
  rw [Real.exp_log w.im_pos] at h
  rw [h,mul_assoc]

/-- Exact compact seed formula with the original cutoff and logarithmic half-density. -/
theorem seed_formula (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (z : UpperHalfPlane) :
    (AllCuspComplexLogPackets.seed χ i g).val z =
      (HorizontalMeanPartition.cutoff ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).re:ℂ) *
      (Real.exp (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).im/2):ℂ) *
      g.val (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).im) := by
  change (AllCuspLogPackets.seed χ i (AllCuspComplexLogPackets.realPart g)).val z +
    I * (AllCuspLogPackets.seed χ i (AllCuspComplexLogPackets.imagPart g)).val z = _
  rw [real_seed_formula,real_seed_formula]
  simp only [AllCuspComplexLogPackets.realPart,AllCuspComplexLogPackets.imagPart]
  conv_rhs => rw [← Complex.re_add_im (g.val (Real.log ((CuspScaling.scaling q (RationalCuspAtlas.matrix i.val))⁻¹ • z).im))]
  ring

/-- The actual normalized observation point at cusp i and logarithmic height r. -/
def point (i : SingularCusp χ) (x r : ℝ) : UpperHalfPlane :=
  CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) •
    (⟨⟨x,Real.exp r⟩,Real.exp_pos r⟩ : UpperHalfPlane)

/-- The genuine group transporter between two normalized cusp coordinates. -/
def transition (i j : SingularCusp χ) (a : HyperbolicQuotient.effectiveGamma0 q)
    (x r : ℝ) : UpperHalfPlane :=
  (CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • point χ i x r)

/-- A literal summand of the actual transformed Poincare series. -/
def term (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) (x r : ℝ) : ℂ :=
  (character χ a)⁻¹ * (HorizontalMeanPartition.cutoff (transition χ i j a x r).re:ℂ) *
    (Real.exp (Real.log (transition χ i j a x r).im/2):ℂ) *
    g.val (Real.log (transition χ i j a x r).im)

lemma term_eq (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) (x r : ℝ) :
    term χ i j g a x r = wterm (character χ) (AllCuspComplexLogPackets.seed χ j g).val a
      (point χ i x r) := by
  rw [wterm,CompactPoincareSeries.term,seed_formula]
  unfold term transition
  ring

/-- The actual transformed complex packet is this full effective-group scalar sum. -/
theorem series_point (i j : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) (x r : ℝ) :
    AllCuspComplexSeries.series χ j g (point χ i x r)=∑' a, term χ i j g a x r := by
  simp only [term_eq,AllCuspComplexSeries.series,wseries]

end DirichletWeylBound.AllCuspKernelTerms
