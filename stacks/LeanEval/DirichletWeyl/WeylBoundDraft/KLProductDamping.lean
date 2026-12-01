module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKProductMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLProductDamping
open Complex MeasureTheory Set GammaProbabilityKernel

/-- Positive Mellin damping makes the actual imaginary-order K product absolutely integrable. -/
theorem integrable {e : ℝ} (he : 0<e) (t r : ℝ) :
    IntegrableOn (fun x:ℝ => (x:ℂ)^(2*(e:ℂ)-1)*BesselK.K (I*t) x*BesselK.K (I*r) x) (Ioi 0) := by
  apply BesselKProductMellin.integrable
  simpa using (by linarith : (0:ℝ)<2*e)

/-- The genuine four-Gamma formula is exactly a Gamma probability kernel in half the order difference. -/
theorem integral {e : ℝ} (he : 0<e) (t r : ℝ) :
    (∫x:ℝ in Ioi 0,(x:ℂ)^(2*(e:ℂ)-1)*BesselK.K (I*t) x*BesselK.K (I*r) x)=
      (Real.pi/4:ℂ)*(‖Gamma ((e:ℂ)+I*((t+r)/2))‖^2:ℝ)*(kappa e ((t-r)/2):ℂ) := by
  rw [BesselKProductMellin.integral (by simpa using (by linarith : (0:ℝ)<2*e))]
  have ha : (2*(e:ℂ)+I*t+I*r)/2=(e:ℂ)+I*((t+r)/2) := by ring
  have hb : (2*(e:ℂ)+I*t-I*r)/2=(e:ℂ)+I*((t-r)/2) := by ring
  have hc : (2*(e:ℂ)-I*t+I*r)/2=(e:ℂ)-I*((t-r)/2) := by ring
  have hd : (2*(e:ℂ)-I*t-I*r)/2=(e:ℂ)-I*((t+r)/2) := by ring
  rw [ha,hb,hc,hd]
  have hp := gamma_product e ((t+r)/2)
  have hm := gamma_product e ((t-r)/2)
  push_cast at hp hm
  have hpair : Gamma ((e:ℂ)+I*((t+r)/2))*Gamma ((e:ℂ)+I*((t-r)/2))*
      Gamma ((e:ℂ)-I*((t-r)/2))*Gamma ((e:ℂ)-I*((t+r)/2))=
      (‖Gamma ((e:ℂ)+I*((t+r)/2))‖^2:ℂ)*(‖Gamma ((e:ℂ)+I*((t-r)/2))‖^2:ℂ) := by
    rw [←hp,←hm]; ring
  have hh := congrArg (fun z : ℂ => (2:ℂ)^(2*(e:ℂ)-3)/Gamma (2*(e:ℂ))*z) hpair
  simp only [←mul_assoc] at hh
  rw [hh]
  rw [Complex.cpow_sub _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_ofNat]
  have hpow : (2:ℂ)^(2*(e:ℂ))=(((2:ℝ)^(2*e):ℝ):ℂ) := by
    rw [show 2*(e:ℂ)=((2*e:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_cpow (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [hpow,show 2*(e:ℂ)=((2*e:ℝ):ℂ) by push_cast; rfl,Complex.Gamma_ofReal]
  unfold kappa coefficient
  push_cast
  field_simp
  ring

end DirichletWeylBound.KLProductDamping
