module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedIContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLWholelineIConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLLowTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedSmallPolynomial
open Complex MeasureTheory

lemma synthesis_eq_I {T x : ℝ} (hT : 1≤T) (hx : 0<x) :
    KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x=
      (I/Real.pi:ℂ)*HorizontalContourShift.line (LowSeedIContour.integrand T x) (-5/4) := by
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hi : Integrable (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)*(t:ℂ)*BesselI.besseli (I*t) x) := by
    simpa only [LowSeedIContour.integrand,ofReal_zero,zero_mul,add_zero] using
      LowSeedIContour.integrable_line hT hx (show (0:ℝ)∈Set.Icc (-5/4:ℝ) 0 by norm_num)
  rw [KLWholelineIConnection.synthesis_eq_I _ (OriginalKLLowTest.packet_even T)
    (LowTestSchwartzPacket.weightedProfile T hTp) (OriginalKLLowTest.weighted_eq T hTp) hx hi]
  have he : (∫t : ℝ,LowTestSquareRootPacket.packet T (t:ℂ)*(t:ℂ)*BesselI.besseli (I*t) x)=
      HorizontalContourShift.line (LowSeedIContour.integrand T x) 0 := by
    simp [HorizontalContourShift.line,LowSeedIContour.integrand]
  rw [he,LowSeedIContour.shift hT hx]

/-- Genuine small-axis polynomial bound for the original low-test synthesis. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T → ∀ x : ℝ, 0<x →
    ‖KLCompactIsometry.synthesis (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) x‖ ≤
      C*T^4*Real.exp x*x^(5/4:ℝ) := by
  obtain ⟨C,hC,hb⟩ := LowSeedIContour.exists_line_bound
  refine ⟨C/Real.pi,by positivity,?_⟩
  intro T hT x hx
  rw [synthesis_eq_I hT hx,norm_mul,norm_div,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have h := hb T hT x hx (-5/4) (by norm_num)
  norm_num only [neg_div,neg_neg] at h ⊢
  have hp : (x/2)^(5/4:ℝ)≤x^(5/4:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  calc
    _ ≤ (1/Real.pi)*(C*T^4*Real.exp x*(x/2)^(5/4:ℝ)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (1/Real.pi)*(C*T^4*Real.exp x*x^(5/4:ℝ)) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.LowSeedSmallPolynomial
