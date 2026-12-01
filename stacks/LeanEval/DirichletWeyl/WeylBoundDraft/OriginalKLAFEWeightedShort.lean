module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEComplexExceptionalWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLAFEWeightedShort
open Complex Set MeasureTheory
open scoped ComplexConjugate

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

/-- The literal original seed at the conventional scale two pi. -/
def seed (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) : ℝ→ℂ := PoincareKLSeed.seed (2*Real.pi) (AFEWeightedShortSynthesis.seed T Δ χ j ξ)
/-- The actual logarithmic profile; Schwartz regularity is a separate obligation. -/
def profile (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ r : ℝ) : ℂ := AFEWeightedShortSynthesis.seed T Δ χ j ξ ((2*Real.pi)*Real.exp r)

lemma seed_eq (T Δ : ℝ) {y : ℝ} (hy : 0<y) :
    seed T Δ χ j ξ y=(Real.sqrt y:ℂ)*profile T Δ χ j ξ (Real.log y) := by
  simp only [seed,PoincareKLSeed.seed,profile,Real.exp_log hy]

include hj hξ in
lemma continuous_profile {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) : Continuous (profile T Δ χ j ξ) :=
  PositiveAxisLogMoment.continuous_profile (AFEWeightedShortInversion.continuous_seed χ j hj ξ hξ hΔ hT) (by positivity)

include hj hξ in
lemma profile_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖profile T Δ χ j ξ r‖) := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AFEWeightedShortSeedBounds.exists_global_bounds χ j hj ξ hξ hΔ hT
  exact PositiveAxisLogMoment.integrable_profile (AFEWeightedShortInversion.continuous_seed χ j hj ξ hξ hΔ hT)
    hA.le hB.le (by positivity) hs hl

include hj hξ in
lemma profile_envelope {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0≤C ∧ ∀r : ℝ,‖profile T Δ χ j ξ r‖≤C*Real.exp r := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AFEWeightedShortSeedBounds.exists_global_bounds χ j hj ξ hξ hΔ hT
  have hb:=PositiveAxisLogMoment.profile_bounds (by positivity : 0<2*Real.pi) hs hl
  refine ⟨A*(2*Real.pi)^(5/4:ℝ)+B,by positivity,?_⟩
  exact LogExponentialMoment.global_bound (by positivity) hB.le hb.1 hb.2

include hj hξ in
lemma transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    OriginalPoincareBessel.transform (I*z) 1 (seed T Δ χ j ξ)=AFEWeightedShortPacket.complexPacket T Δ χ j ξ (conj z) := by
  rw [seed,OriginalKLExceptional.transform_eq]
  exact AFEWeightedShortInversion.inversion χ j hj ξ hξ hΔ hT (by simpa using hz)

include hj hξ in
lemma integrable_transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    IntegrableOn (fun y : ℝ => seed T Δ χ j ξ y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*z) 1 y)) (Ioi 0) :=
  OriginalKLExceptional.integrable_transform (AFEWeightedShortInversion.continuous_seed χ j hj ξ hξ hΔ hT)
    (AFEWeightedShortInversion.spatial_moment χ j hj ξ hξ hΔ hT) hz

include hj hξ in
lemma real_transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed T Δ χ j ξ)=AFEWeightedShortPacket.packet T Δ χ j ξ t := by
  simpa only [conj_ofReal,AFEWeightedShortPacket.complexPacket_real] using transform χ j hj ξ hξ hΔ hT (z:=(t:ℂ)) (by simp)

include hj hξ in
lemma exceptional_transform {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (seed T Δ χ j ξ)=AdmissibleShortRoot.root T Δ (I*(ν:ℂ))*ExceptionalAFEWeight.weight χ j ν ξ := by
  rw [seed,OriginalKLExceptional.transform_real_order]
  rw [AFEWeightedShortInversion.inversion χ j hj ξ hξ hΔ hT (by simpa using hν),
    AFEWeightedShortPacket.complexPacket,AFEComplexExceptionalWeight.weight]

include hj hξ in
lemma exceptional_integrable {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1) :
    IntegrableOn (fun y : ℝ => seed T Δ χ j ξ y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (ν:ℂ) 1 y)) (Ioi 0) := by
  have h:=integrable_transform χ j hj ξ hξ hΔ hT (z:=-I*(ν:ℂ)) (by simpa using hν)
  have he : I*(-I*(ν:ℂ))=(ν:ℂ) := by simp [←mul_assoc]
  simpa only [he] using h

end DirichletWeylBound.OriginalKLAFEWeightedShort
