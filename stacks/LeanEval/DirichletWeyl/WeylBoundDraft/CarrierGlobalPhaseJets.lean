module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransversePhaseJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.CarrierGlobalPhaseJets
open AdmissibleShortTransverseGeometry CarrierTransversePhaseJets

/-- Exact reparameterization of the residual phase at a fixed nonzero reference v. -/
lemma phase_eq (σ x v : ℝ) :
    phase σ x v=phase σ (x*CoshResidualPhase.shape v/CoshResidualPhase.shape 1) 1 := by
  have hc := (CoshResidualPhase.shape_pos (by norm_num : (1:ℝ)≠0)).ne'
  funext z
  unfold phase CoshResidualPhase.factor
  apply congrArg (fun t : ℝ => Complex.exp (I*(t:ℂ)))
  field_simp

/-- Actual residual-phase transverse jets are uniformly bounded for every v.
The genuine shape lies in [0,1], so exact reference-point reparameterization has bounded scale. -/
theorem exists_bound {K : Set Space} (hK : IsCompact K) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀σ x v : ℝ,σ^2=1 → ∀n≤N,∀z∈K,
    ‖iteratedFDeriv ℝ n (phase σ x v) z‖≤C*(1+|x|)^n := by
  obtain ⟨D,hD,hb⟩ := CarrierTransversePhaseJets.exists_bound hK 1 1 N
  let c := CoshResidualPhase.shape 1
  have hc : 0<c := CoshResidualPhase.shape_pos (by norm_num)
  have hscale : 1≤1+1/c := by linarith [show 0≤1/c by positivity]
  refine ⟨D*(1+1/c)^N,by positivity,?_⟩
  intro σ x v hσ n hn z hz
  have hv : 0≤CoshResidualPhase.shape v := CoshResidualPhase.shape_nonneg v
  have hv1 : CoshResidualPhase.shape v≤1 := (CoshResidualPhase.shape_lt_one v).le
  have hx : |x*CoshResidualPhase.shape v/c|≤|x|/c := by
    rw [abs_div,abs_mul,abs_of_pos hc,abs_of_nonneg hv]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) hv1
  have hfreq : 1+|x*CoshResidualPhase.shape v/c|≤(1+1/c)*(1+|x|) := by
    have hp : 0≤1/c := by positivity
    have he : |x|/c=|x| * (1/c) := by ring
    rw [he] at hx
    nlinarith [abs_nonneg x]
  rw [phase_eq σ x v]
  have hh := hb σ (x*CoshResidualPhase.shape v/c) 1 hσ (by simp) n hn z hz
  apply hh.trans
  calc
    _ ≤ D*((1+1/c)*(1+|x|))^n := by gcongr
    _ = D*(1+1/c)^n*(1+|x|)^n := by rw [mul_pow];ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.CarrierGlobalPhaseJets
