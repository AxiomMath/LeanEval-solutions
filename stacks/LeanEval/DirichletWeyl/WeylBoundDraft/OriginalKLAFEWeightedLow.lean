module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLAFEWeightedLow
open Complex MeasureTheory Set
open scoped SchwartzMap

lemma weighted_eq {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (t : ℝ) :
    AFEWeightedLowSchwartz.profile T hT χ j hj x hx t=
      AFEWeightedLowPacket.packet T χ j x t*(KLSpectralPacketLimit.weight t:ℂ) :=
  AFEWeightedLowSchwartz.profile_apply T hT χ j hj x hx t

/-- The actual inverse-KL spatial seed carrying the spectral-parameter-dependent AFE weight. -/
def seed {q : ℕ} (T : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (x : ℝ) : ℝ→ℂ :=
  OriginalKLSynthesisSeed.seed (AFEWeightedLowPacket.packet T χ j x)

def profile {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : 𝓢(ℝ,ℂ) :=
  OriginalKLWholelinePacket.scaledProfile (2*Real.pi) (AFEWeightedLowPacket.packet T χ j x)
    (AFEWeightedLowSchwartz.profile T hT χ j hj x hx) (weighted_eq T hT χ j hj x hx)

lemma seed_eq {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    seed T χ j x=LogSchwartzSeed.seed (profile T hT χ j hj x hx) :=
  OriginalKLWholelinePacket.original_seed_eq _ (AFEWeightedLowPacket.even T χ j x) _
    (weighted_eq T hT χ j hj x hx)

/-- Pointwise original transform inversion, including the central spectral order zero. -/
theorem transform {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed T χ j x)=
      AFEWeightedLowPacket.packet T χ j x t := by
  change OriginalPoincareBessel.transform (I*(t:ℂ)) 1
    (OriginalKLSynthesisSeed.seed (AFEWeightedLowPacket.packet T χ j x))=_
  rw [OriginalKLWholelinePacket.transform_synthesis _ (AFEWeightedLowPacket.continuous T χ j hj hx)
    (AFEWeightedLowPacket.even T χ j x) _ (weighted_eq T hT χ j hj x hx)]
  by_cases ht : 0≤t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht),AFEWeightedLowPacket.even]

/-- True finite original vertical energy and the exact spectral norm. -/
theorem isometry {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) :
    IntegrableOn (fun y : ℝ => ‖seed T χ j x y‖^2/y^2) (Ioi 0) ∧
    (∫y : ℝ in Ioi 0,‖seed T χ j x y‖^2/y^2)=
      (2/Real.pi^2)*(∫t : ℝ in Ioi 0,‖AFEWeightedLowPacket.packet T χ j x t‖^2*t*Real.sinh (Real.pi*t)) :=
  OriginalKLWholelinePacket.isometry _ (AFEWeightedLowPacket.continuous T χ j hj hx) _
    (weighted_eq T hT χ j hj x hx)

lemma measurable_seed {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x) : Measurable (seed T χ j x) := by
  rw [seed_eq T hT χ j hj x hx]
  exact LogSchwartzSeed.measurable (profile T hT χ j hj x hx).continuous.measurable

end DirichletWeylBound.OriginalKLAFEWeightedLow
