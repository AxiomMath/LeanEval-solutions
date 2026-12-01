module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGlobalPhaseJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierShapePhaseJets
open AdmissibleShortTransverseGeometry CarrierTransversePhaseJets

/-- The exact quadratic vanishing of the residual is retained in every logarithmic phase jet. -/
theorem exists_bound {K : Set Space} (hK : IsCompact K) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀σ x v : ℝ,σ^2=1 → ∀n≤N,∀z∈K,
    ‖iteratedFDeriv ℝ n (phase σ x v) z‖≤C*(1+|x| *CoshResidualPhase.shape v)^n := by
  obtain ⟨D,hD,hb⟩ := CarrierTransversePhaseJets.exists_bound hK 1 1 N
  let c := CoshResidualPhase.shape 1
  have hc : 0<c := CoshResidualPhase.shape_pos (by norm_num)
  have hscale : 1≤1+1/c := by linarith [show 0≤1/c by positivity]
  refine ⟨D*(1+1/c)^N,by positivity,?_⟩
  intro σ x v hσ n hn z hz
  have hv : 0≤CoshResidualPhase.shape v := CoshResidualPhase.shape_nonneg v
  have hx : |x*CoshResidualPhase.shape v/c|=|x| *CoshResidualPhase.shape v/c := by
    rw [abs_div,abs_mul,abs_of_pos hc,abs_of_nonneg hv]
  have hfreq : 1+|x*CoshResidualPhase.shape v/c|≤(1+1/c)*(1+|x| *CoshResidualPhase.shape v) := by
    have hp : 0≤1/c := by positivity
    have he : |x| *CoshResidualPhase.shape v/c=(|x| *CoshResidualPhase.shape v) * (1/c) := by ring
    rw [he] at hx
    nlinarith [mul_nonneg (abs_nonneg x) hv]
  rw [CarrierGlobalPhaseJets.phase_eq σ x v]
  have hh := hb σ (x*CoshResidualPhase.shape v/c) 1 hσ (by simp) n hn z hz
  apply hh.trans
  calc
    _ ≤ D*((1+1/c)*(1+|x| *CoshResidualPhase.shape v))^n := by gcongr
    _ = D*(1+1/c)^n*(1+|x| *CoshResidualPhase.shape v)^n := by rw [mul_pow];ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.CarrierShapePhaseJets
