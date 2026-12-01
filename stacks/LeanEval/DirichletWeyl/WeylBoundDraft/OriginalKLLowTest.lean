module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLWholelinePacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSquareRootPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestSchwartzPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLLowTest
open Complex Set MeasureTheory
open scoped SchwartzMap

lemma weighted_eq (T : ℝ) (hT : 0<T) (t : ℝ) :
    LowTestSchwartzPacket.weightedProfile T hT t=
      LowTestSquareRootPacket.packet T (t:ℂ)*(KLSpectralPacketLimit.weight t:ℂ) :=
  LowTestSchwartzPacket.weightedProfile_apply T hT t

lemma packet_even (T : ℝ) : Function.Even (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ)) := by
  intro t
  simpa only [Complex.ofReal_neg] using LowTestSquareRootPacket.even T (t:ℂ)

/-- Actual original vertical seed of the noncompact holomorphic low-test square root. -/
def seed (T : ℝ) : ℝ → ℂ :=
  OriginalKLSynthesisSeed.seed (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ))

def profile (T : ℝ) (hT : 0<T) : 𝓢(ℝ,ℂ) :=
  OriginalKLWholelinePacket.scaledProfile (2*Real.pi)
    (fun t : ℝ => LowTestSquareRootPacket.packet T (t:ℂ))
    (LowTestSchwartzPacket.weightedProfile T hT) (weighted_eq T hT)

theorem seed_eq (T : ℝ) (hT : 0<T) : seed T=LogSchwartzSeed.seed (profile T hT) :=
  OriginalKLWholelinePacket.original_seed_eq _ (packet_even T) _ (weighted_eq T hT)

/-- Exact all-real original spectral transform of the actual low-test seed, including order zero. -/
theorem transform (T : ℝ) (hT : 0<T) (t : ℝ) :
    OriginalPoincareBessel.transform (I*t) 1 (seed T)=LowTestSquareRootPacket.packet T (t:ℂ) := by
  change OriginalPoincareBessel.transform (I*t) 1
    (OriginalKLSynthesisSeed.seed (fun s : ℝ => LowTestSquareRootPacket.packet T (s:ℂ)))=_
  rw [OriginalKLWholelinePacket.transform_synthesis _ (LowTestSquareRootPacket.continuous_real T)
    (packet_even T) _ (weighted_eq T hT)]
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht),Complex.ofReal_neg,LowTestSquareRootPacket.even]

/-- The transform's squared norm gives the original lowTest multiplier with its exact cosh factor. -/
theorem normalization (T : ℝ) (hT : 0<T) (t : ℝ) :
    Real.cosh (Real.pi*t)*‖OriginalPoincareBessel.transform (I*t) 1 (seed T)‖^2=
      (SpectralTest.lowTest T (t:ℂ)).re := by
  rw [transform T hT]
  exact LowTestSquareRootPacket.normalization T t

theorem isometry (T : ℝ) (hT : 0<T) :
    IntegrableOn (fun y : ℝ => ‖seed T y‖^2/y^2) (Ioi 0) ∧
    (∫y:ℝ in Ioi 0,‖seed T y‖^2/y^2)=
      (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖LowTestSquareRootPacket.packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) :=
  OriginalKLWholelinePacket.isometry _ (LowTestSquareRootPacket.continuous_real T) _ (weighted_eq T hT)

end DirichletWeylBound.OriginalKLLowTest
