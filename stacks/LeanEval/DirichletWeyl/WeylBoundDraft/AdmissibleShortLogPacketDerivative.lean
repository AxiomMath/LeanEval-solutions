module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLogPacketDerivative
open ShortPacketJoint AdmissibleShortLogPacket AdmissibleShortPacketEnvelope

def differential (Δ : ℝ) (p : Domain) : Domain →L[ℝ] Domain :=
  ((Real.exp p.1) • coord1).prod (((Real.exp p.2.1) • coord2).prod ((Δ⁻¹) • coord3))

lemma hasFDerivAt_point (Δ : ℝ) (p : Domain) :
    HasFDerivAt (point Δ) (differential Δ p) p := by
  have h₁ := (Real.hasDerivAt_exp p.1).hasFDerivAt.comp p coord1.hasFDerivAt
  have h₂ := (Real.hasDerivAt_exp p.2.1).hasFDerivAt.comp p coord2.hasFDerivAt
  have h₃ := (coord3.hasFDerivAt (x := p)).const_mul Δ⁻¹
  refine ((h₁.prodMk (h₂.prodMk h₃)).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · ext <;> simp [differential,coord1,coord2,coord3,smul_eq_mul,mul_comm]
  · simp [point,coord2,coord3,div_eq_mul_inv,mul_comm]

lemma hasFDerivAt_weight (l m : ℕ) (p : Domain) :
    HasFDerivAt (weight l m)
      (derivativeMap ((l:ℂ)*weight l m p) ((m:ℂ)*weight l m p) 0) p := by
  have ha := ((coord1.hasFDerivAt (x := p)).const_mul (l:ℝ)).add ((coord2.hasFDerivAt (x := p)).const_mul (m:ℝ))
  have h := (Complex.ofRealCLM.hasFDerivAt.comp p ha).cexp
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · apply ContinuousLinearMap.ext
    intro z
    simp [weight,derivativeMap,coord1,coord2,coord3,smul_eq_mul]
    ring
  · simp [weight,coord1,coord2]

lemma weight_succ_left (l m : ℕ) (p : Domain) :
    weight (l+1) m p=(Real.exp p.1:ℂ)*weight l m p := by
  rw [weight_eq,weight_eq,pow_succ]
  ring

lemma weight_succ_right (l m : ℕ) (p : Domain) :
    weight l (m+1) p=(Real.exp p.2.1:ℂ)*weight l m p := by
  rw [weight_eq,weight_eq,pow_succ]
  ring

/-- Uniform-coordinate recurrence: no T or Delta appears in the derivative coefficients. -/
theorem hasFDerivAt_logJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) (p : Domain) :
    HasFDerivAt (logJet χ j l m s T Δ b)
      (derivativeMap ((l:ℂ)*logJet χ j l m s T Δ b p+logJet χ j (l+1) m s T Δ b p)
        ((m:ℂ)*logJet χ j l m s T Δ b p+logJet χ j l (m+1) s T Δ b p)
        (logJet χ (j+1) l m s T Δ b p)) p := by
  have hw := (hasFDerivAt_weight l m p).mul_const ((Δ:ℂ)^j)⁻¹
  have hj := (AdmissibleShortPacketJoint.hasFDerivAt_jet χ j l m hs hΔ hDT hb
    (point_mem Δ p)).comp p (hasFDerivAt_point Δ p)
  have h := hw.mul hj
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · apply ContinuousLinearMap.ext
    intro z
    simp [logJet,point,derivativeMap,differential,coord1,coord2,coord3,smul_eq_mul,
      weight_succ_left,weight_succ_right,pow_succ]
    have hΔc : (Δ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp
    ring
  · simp only [logJet,div_eq_mul_inv,Pi.mul_apply,Function.comp_def]

end DirichletWeylBound.AdmissibleShortLogPacketDerivative
