module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierNonstationaryIBP
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapePhaseJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierJointPhase
open Complex Real Set
open scoped ContDiff
open AdmissibleShortTransverseGeometry

/-- The exact rescaled physical phase, with the original carrier unchanged. -/
def phase (σ x b r : ℝ)(p : Space×ℝ) : ℝ :=
  CarrierResidualPhase.phase σ (x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) b (r*p.2)

lemma smooth (σ x b r : ℝ) : ContDiff ℝ ∞ (phase σ x b r) := by
  have hg := CarrierTransversePhaseJets.contDiff_geometry.comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd : ContDiff ℝ ∞ (fun p : Space×ℝ=>r*p.2)))
  have he : phase σ x b r=fun p=>σ*x*CarrierTransversePhaseJets.geometry (p.1,r*p.2)-2*b*(r*p.2) := by
    funext p
    unfold phase CarrierResidualPhase.phase CarrierTransversePhaseJets.geometry
    ring
  rw [he]
  exact (contDiff_const.mul hg).sub (by fun_prop)

lemma reciprocal_identity {H : ℝ}(hH : 0<H)(σ x b r : ℝ)(p : Space×ℝ)
    (hgap : H/2≤|CarrierResidualPhase.slope σ (x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) b (r*p.2)|) :
    CarrierJointReciprocal.coefficient r (4*Real.pi*σ*x*r/H) (-2*b/H) p*
      ((deriv (fun u=>phase σ x b r (p.1,u)) p.2:ℝ):ℂ)=(H*r:ℝ) := by
  let ξ := x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)
  have he : (4*Real.pi*σ*x*r/H)*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)=4*Real.pi*σ*ξ*r/H := by dsimp [ξ];ring
  have hg : 1/2≤|(4*Real.pi*σ*ξ*r/H)*CarrierScaledReciprocal.kernel r p.2+(-2*b/H)| := by
    rw [CarrierNonstationaryIBP.normalized_slope hH.ne',abs_div,abs_of_pos hH]
    exact (le_div_iff₀ hH).mpr (by linarith)
  have hi := CarrierScaledReciprocal.coefficient_identity hg
  rw [CarrierNonstationaryIBP.normalized_slope hH.ne'] at hi
  unfold CarrierJointReciprocal.coefficient phase
  rw [he]
  change CarrierScaledReciprocal.coefficient r (4*Real.pi*σ*ξ*r/H) (-2*b/H) p.2*
    ((deriv (fun u=>CarrierResidualPhase.phase σ ξ b (r*u)) p.2:ℝ):ℂ)=(H*r:ℝ)
  rw [CarrierNonstationaryIBP.deriv_scaled_phase,Complex.ofReal_mul]
  have hh : (H:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hH.ne'
  push_cast at hi ⊢
  field_simp at hi
  simp only [neg_mul,neg_div] at hi ⊢
  linear_combination (r:ℂ)*hi

/-- Logarithmic derivatives of the original carrier retain only the residual quadratic shape loss. -/
theorem exists_bound {K : Set Space}(hK : IsCompact K)(N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀σ x b r u : ℝ,σ^2=1 → ∀n≤N,∀z∈K,
    ‖iteratedFDeriv ℝ n (fun z=>Complex.exp (I*(phase σ x b r (z,u):ℂ))) z‖≤
      C*(1+|x| *CoshResidualPhase.shape (r*u))^n := by
  obtain ⟨C,hC,hb⟩ := CarrierShapePhaseJets.exists_bound hK N
  refine ⟨C,hC,?_⟩
  intro σ x b r u hσ n hn z hz
  have he : (fun z=>Complex.exp (I*(phase σ x b r (z,u):ℂ)))=
      fun z=>Complex.exp (I*((-2*b*(r*u):ℝ):ℂ))*CarrierTransversePhaseJets.phase σ x (r*u) z := by
    funext z
    unfold phase CarrierResidualPhase.phase CarrierTransversePhaseJets.phase CoshResidualPhase.factor
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hf₀ := (CarrierTransversePhaseJets.contDiff_joint_phase σ x).comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : Space=>r*u)))
  have hf : ContDiff ℝ ∞ (CarrierTransversePhaseJets.phase σ x (r*u)) := by
    simpa only [Function.comp_def,id_eq] using hf₀
  rw [he]
  change ‖iteratedFDeriv ℝ n (fun z=>Complex.exp (I*((-2*b*(r*u):ℝ):ℂ)) • CarrierTransversePhaseJets.phase σ x (r*u) z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul,
    Complex.norm_exp_I_mul_ofReal,one_mul]
  exact hb σ x (r*u) hσ n hn z hz

end DirichletWeylBound.CarrierJointPhase
