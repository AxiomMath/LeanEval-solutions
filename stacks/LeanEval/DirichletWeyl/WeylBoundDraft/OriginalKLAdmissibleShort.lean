module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortInversion
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLExceptional

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLAdmissibleShort
open Complex Set MeasureTheory
open scoped ComplexConjugate

/-- The literal original seed at the conventional scale two pi. -/
def seed (T Δ : ℝ) : ℝ→ℂ := PoincareKLSeed.seed (2*Real.pi) (AdmissibleShortSynthesis.seed T Δ)
/-- The actual logarithmic profile; Schwartz regularity is a separate obligation. -/
def profile (T Δ r : ℝ) : ℂ := AdmissibleShortSynthesis.seed T Δ ((2*Real.pi)*Real.exp r)

lemma seed_eq (T Δ : ℝ) {y : ℝ} (hy : 0<y) :
    seed T Δ y=(Real.sqrt y:ℂ)*profile T Δ (Real.log y) := by
  simp only [seed,PoincareKLSeed.seed,profile,Real.exp_log hy]

lemma continuous_profile {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) : Continuous (profile T Δ) :=
  PositiveAxisLogMoment.continuous_profile (AdmissibleShortInversion.continuous_seed hΔ hT) (by positivity)

lemma profile_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖profile T Δ r‖) := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AdmissibleShortSeedBounds.exists_global_bounds hΔ hT
  exact PositiveAxisLogMoment.integrable_profile (AdmissibleShortInversion.continuous_seed hΔ hT)
    hA.le hB.le (by positivity) hs hl

lemma profile_envelope {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ∃C : ℝ,0≤C ∧ ∀r : ℝ,‖profile T Δ r‖≤C*Real.exp r := by
  obtain ⟨A,B,hA,hB,hs,hl⟩ := AdmissibleShortSeedBounds.exists_global_bounds hΔ hT
  have hb:=PositiveAxisLogMoment.profile_bounds (by positivity : 0<2*Real.pi) hs hl
  refine ⟨A*(2*Real.pi)^(5/4:ℝ)+B,by positivity,?_⟩
  exact LogExponentialMoment.global_bound (by positivity) hB.le hb.1 hb.2

lemma transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    OriginalPoincareBessel.transform (I*z) 1 (seed T Δ)=AdmissibleShortRoot.root T Δ (conj z) := by
  rw [seed,OriginalKLExceptional.transform_eq]
  exact AdmissibleShortInversion.inversion hΔ hT (by simpa using hz)

lemma integrable_transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) {z : ℂ} (hz : |z.im|<1) :
    IntegrableOn (fun y : ℝ => seed T Δ y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*z) 1 y)) (Ioi 0) :=
  OriginalKLExceptional.integrable_transform (AdmissibleShortInversion.continuous_seed hΔ hT)
    (AdmissibleShortInversion.spatial_moment hΔ hT) hz

lemma real_transform {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed T Δ)=AdmissibleShortRoot.root T Δ (t:ℂ) := by
  simpa using transform hΔ hT (z:=(t:ℂ)) (by simp)

lemma real_normalization {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (t : ℝ) :
    Real.cosh (Real.pi*t)*‖OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed T Δ)‖^2=
      (AdmissibleShortTest.test T Δ (t:ℂ)).re := by
  rw [real_transform hΔ hT]
  exact AdmissibleShortRoot.normalization T Δ t

lemma exceptional_transform {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (seed T Δ)=AdmissibleShortRoot.root T Δ (I*(ν:ℂ)) := by
  rw [seed,OriginalKLExceptional.transform_real_order]
  exact AdmissibleShortInversion.inversion hΔ hT (by simpa using hν)

lemma exceptional_integrable {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1) :
    IntegrableOn (fun y : ℝ => seed T Δ y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (ν:ℂ) 1 y)) (Ioi 0) := by
  have h:=integrable_transform hΔ hT (z:=-I*(ν:ℂ)) (by simpa using hν)
  have he : I*(-I*(ν:ℂ))=(ν:ℂ) := by simp [←mul_assoc]
  simpa only [he] using h

lemma exceptional_positive {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1/2) :
    (OriginalPoincareBessel.transform (ν:ℂ) 1 (seed T Δ)).im=0 ∧
      0<(OriginalPoincareBessel.transform (ν:ℂ) 1 (seed T Δ)).re := by
  rw [exceptional_transform hΔ hT (hν.trans (by norm_num))]
  exact ⟨AdmissibleShortRoot.exceptional_im hΔ T (hν.trans (by norm_num)),
    AdmissibleShortRoot.exceptional_pos hΔ T (hν.trans (by norm_num))⟩

lemma exceptional_normalization {T Δ ν : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hν : |ν|<1/2) :
    Real.cos (Real.pi*ν)*‖OriginalPoincareBessel.transform (ν:ℂ) 1 (seed T Δ)‖^2=
      (AdmissibleShortTest.test T Δ (I*(ν:ℂ))).re := by
  rw [exceptional_transform hΔ hT (hν.trans (by norm_num))]
  exact AdmissibleShortRoot.exceptional_normalization hΔ T hν

end DirichletWeylBound.OriginalKLAdmissibleShort
