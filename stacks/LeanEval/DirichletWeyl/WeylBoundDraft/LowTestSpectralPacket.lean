module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSquareRootPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSchwartzPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowTestSpectralPacket
open MeasureTheory Set Complex PositiveWeightedL2Core KLHilbertMeasures
open scoped SchwartzMap ContDiff

/-- The actual low-test packet belongs to the original KL spectral Hilbert space. -/
theorem memLp {T : ℝ} (hT : 1≤T) :
    MemLp (fun t : Positive => LowTestSquareRootPacket.packet T (t:ℝ)) 2 spectral := by
  have hm : AEStronglyMeasurable (fun t : Positive => LowTestSquareRootPacket.packet T (t:ℝ)) spectral :=
    ((LowTestSquareRootPacket.continuous_real T).comp continuous_subtype_val).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  rw [spectral,integrable_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
    (fun t : ℝ => ‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2)]
  have he : (fun t : ℝ => spectralWeight t • ‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2) =
      fun t : ℝ => (2/Real.pi^2)*(‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) := by
    funext t
    simp only [spectralWeight,smul_eq_mul]
    ring
  rw [he]
  exact ((LowTestSquareRootPacket.integrable_spectral_weight hT).const_mul _).integrableOn

/-- A concrete packet and weighted Schwartz function satisfy the full original low-test
normalization requirements, with no square-root or desired-packet premise. -/
theorem exists_packet {T : ℝ} (hT : 1≤T) :
    ∃h : ℝ→ℂ,∃W : 𝓢(ℝ,ℂ),
      (∀t,h t=LowTestSquareRootPacket.packet T (t:ℂ)) ∧
      ContDiff ℝ ∞ h ∧ Function.Even h ∧
      (∀t,W t=h t*(t*Real.sinh (Real.pi*t):ℝ)) ∧ W 0=0 ∧
      (∀t,Real.cosh (Real.pi*t)*‖h t‖^2=(SpectralTest.lowTest T (t:ℂ)).re) ∧
      MemLp (fun t : Positive => h t) 2 spectral := by
  have hT0 : 0<T := by linarith
  refine ⟨(fun t => LowTestSquareRootPacket.packet T (t:ℂ)),LowTestSchwartzPacket.weightedProfile T hT0,
    (fun _ => rfl),LowTestSquareRootPacket.smooth_real T,?_,
    LowTestSchwartzPacket.weightedProfile_apply T hT0,LowTestSchwartzPacket.weightedProfile_zero T hT0,
    LowTestSquareRootPacket.normalization T,memLp hT⟩
  intro t
  change LowTestSquareRootPacket.packet T ((-t:ℝ):ℂ)=LowTestSquareRootPacket.packet T (t:ℂ)
  rw [ofReal_neg,LowTestSquareRootPacket.even]

end DirichletWeylBound.LowTestSpectralPacket
