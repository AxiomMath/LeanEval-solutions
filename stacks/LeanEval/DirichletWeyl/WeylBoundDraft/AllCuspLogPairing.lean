module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspLogPackets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLogPairing
open Complex MeasureTheory CompactQuotientL2 AllCuspLogPackets CompactLogCuspTests
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal density-normalized conjugated mean in the genuine cusp logarithmic coordinate. -/
def logMean (F : DomainL2 q) (i : SingularCusp χ) (r : ℝ) : ℂ :=
  (Real.exp (-r/2):ℂ) * HorizontalMeanPairing.mean
    (fun z => CuspidalZeroMode.representative χ F
      (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) • z)) (Real.exp r)

lemma integrand (F : DomainL2 q) (i : SingularCusp χ) (g : Test) (r : ℝ) :
    Real.exp r • ((toHeight g).val (Real.exp r) •
      HorizontalMeanPairing.mean (fun z => CuspidalZeroMode.representative χ F
        (CuspScaling.scaling q (RationalCuspAtlas.matrix i.val) • z)) (Real.exp r)) =
      g.val r • logMean χ F i r := by
  rw [smul_smul, height_exp]
  simp only [logMean, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- Exact convergent logarithmic unfolding, with all actual Jacobian and half-density factors. -/
theorem inner_packet (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    inner ℂ F (packet χ i g)=∫ r : ℝ, g.val r • logMean χ F i r := by
  rw [AllCuspLogPackets.inner_packet]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioi (0:ℝ)) (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((toHeight g).property.2.2 h)),zero_smul])]
  rw [← integral_comp_exp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (integrand χ F i g)

lemma integrable_pair (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    Integrable (fun r : ℝ => g.val r • logMean χ F i r) := by
  have h := (integrable_comp_exp _).mpr (AllCuspLogPackets.integrable_pair χ F i g).integrableOn
  simp only [integrand] at h
  exact h

end DirichletWeylBound.AllCuspLogPairing
