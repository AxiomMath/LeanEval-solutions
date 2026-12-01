module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpectralPacketLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLPacketFubini
open Complex Set Filter MeasureTheory

/-- Unnormalized synthesis from an actual compact spectral amplitude. -/
def packet (f : ℝ → ℂ) (x : ℝ) : ℂ := ∫t:ℝ,f t*BesselK.K (I*t) x

def kernel (e : ℝ) (f : ℝ → ℂ) (x : ℝ) (p : ℝ×ℝ) : ℂ :=
  (x:ℂ)^(2*(e:ℂ)-1)*(f p.1*BesselK.K (I*p.1) x)*
    (starRingEnd ℂ (f p.2)*BesselK.K (I*p.2) x)

lemma measurable_kernel (e : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    Measurable (Function.uncurry (kernel e f)) := by
  unfold Function.uncurry kernel
  have hK1 : Measurable (fun p:ℝ×(ℝ×ℝ) => BesselK.K (I*p.2.1) p.1) :=
    KLSpatialKernel.measurable_K.comp (f := fun p:ℝ×(ℝ×ℝ) => (p.2.1,p.1)) (by fun_prop)
  have hK2 : Measurable (fun p:ℝ×(ℝ×ℝ) => BesselK.K (I*p.2.2) p.1) :=
    KLSpatialKernel.measurable_K.comp (f := fun p:ℝ×(ℝ×ℝ) => (p.2.2,p.1)) (by fun_prop)
  have hpow : Measurable (fun p:ℝ×(ℝ×ℝ) => (p.1:ℂ)^(2*(e:ℂ)-1)) := by fun_prop
  exact (hpow.mul ((hf.measurable.comp (measurable_fst.comp measurable_snd)).mul hK1)).mul
    ((Complex.continuous_conj.measurable.comp (hf.measurable.comp (measurable_snd.comp measurable_snd))).mul hK2)

lemma integrable_kernel {e : ℝ} (he : 0<e) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (Function.uncurry (kernel e f)) ((volume.restrict (Ioi 0)).prod volume) := by
  have hfi := hf.integrable_of_hasCompactSupport (μ := volume) hfc
  have hp : Integrable (fun p:ℝ×ℝ => ‖f p.1‖*‖f p.2‖) := by
    rw [Measure.volume_eq_prod]
    exact hfi.norm.mul_prod hfi.norm
  have hK0 : Measurable (fun x:ℝ => BesselK.K 0 x) := by
    have h := KLSpatialKernel.measurable_K.comp (f := fun x:ℝ => ((0:ℝ),x)) (by fun_prop)
    simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero] using h
  apply ((KLSpatialKernel.integrable_majorant he).mul_prod hp).mono' (measurable_kernel e hf).aestronglyMeasurable
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (measurable_kernel e hf).norm (by fun_prop))]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  apply Eventually.of_forall
  intro p
  simp only [Function.uncurry,kernel,norm_mul,RCLike.norm_conj,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  norm_num
  calc
    _ ≤ x^(2*e-1)*(‖f p.1‖*‖BesselK.K 0 x‖)*(‖f p.2‖*‖BesselK.K 0 x‖) := by
      have hxpow : 0≤x^(2*e-1) := Real.rpow_nonneg hx.le _
      gcongr <;> first | positivity | exact KLSpatialKernel.norm_K_le_zero _ hx
    _ = _ := by ring

lemma integral_plane (e : ℝ) (f : ℝ → ℂ) {x : ℝ} (_hx : 0<x) :
    (∫p:ℝ×ℝ,kernel e f x p)=(x:ℂ)^(2*(e:ℂ)-1)*((‖packet f x‖^2:ℝ):ℂ) := by
  have heq (p:ℝ×ℝ) : kernel e f x p=(x:ℂ)^(2*(e:ℂ)-1)*
      ((f p.1*BesselK.K (I*p.1) x)*(starRingEnd ℂ (f p.2)*BesselK.K (I*p.2) x)) := by
    unfold kernel; ring
  simp_rw [heq]
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul
    (fun t:ℝ => f t*BesselK.K (I*t) x) (fun r:ℝ => starRingEnd ℂ (f r)*BesselK.K (I*r) x)]
  have hc : (∫r:ℝ,starRingEnd ℂ (f r)*BesselK.K (I*r) x)=starRingEnd ℂ (packet f x) := by
    rw [packet,←integral_conj]
    congr 1
    funext r
    rw [map_mul,KLSpatialKernel.real_K]
  rw [hc]
  change (x:ℂ)^(2*(e:ℂ)-1)*(packet f x*starRingEnd ℂ (packet f x))=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma integral_x {e : ℝ} (he : 0<e) (f : ℝ → ℂ) (p : ℝ×ℝ) :
    (∫x:ℝ in Ioi 0,kernel e f x p)=
      f p.1*starRingEnd ℂ (f p.2)*((Real.pi/4:ℂ)*
        (KLCompactGamma.factor e ((p.1+p.2)/2):ℂ)*(GammaProbabilityKernel.kappa e ((p.1-p.2)/2):ℂ)) := by
  have heq (x:ℝ) : kernel e f x p=f p.1*starRingEnd ℂ (f p.2)*
      ((x:ℂ)^(2*(e:ℂ)-1)*BesselK.K (I*p.1) x*BesselK.K (I*p.2) x) := by unfold kernel; ring
  simp_rw [heq]
  rw [integral_const_mul,KLProductDamping.integral he]
  simp only [KLCompactGamma.factor,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]

lemma integrable_packet_complex {e : ℝ} (he : 0<e) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun x:ℝ => (x:ℂ)^(2*(e:ℂ)-1)*((‖packet f x‖^2:ℝ):ℂ)) (Ioi 0) := by
  apply (integrable_kernel he hf hfc).integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact integral_plane e f hx

/-- Actual absolute Fubini identifies the spatial square with its normalized two-variable Gamma kernel. -/
theorem integral_packet_complex {e : ℝ} (he : 0<e) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫x:ℝ in Ioi 0,(x:ℂ)^(2*(e:ℂ)-1)*((‖packet f x‖^2:ℝ):ℂ))=
      (Real.pi/4:ℂ)*∫t:ℝ,f t*KLSpectralKernel.slice e t (fun r => starRingEnd ℂ (f r)) := by
  have hi := integrable_kernel he hf hfc
  have hip := hi.integral_prod_right
  have hh := integral_integral_swap hi
  have hplane : (∫x:ℝ in Ioi 0,∫p:ℝ×ℝ,kernel e f x p)=
      ∫x:ℝ in Ioi 0,(x:ℂ)^(2*(e:ℂ)-1)*((‖packet f x‖^2:ℝ):ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => integral_plane e f hx)
  rw [hplane] at hh
  simp only [Function.uncurry] at hip
  simp_rw [integral_x he] at hh hip
  rw [Measure.volume_eq_prod] at hip hh
  rw [integral_prod _ hip] at hh
  rw [hh]
  have heq (t r:ℝ) : f t*starRingEnd ℂ (f r)*((Real.pi/4:ℂ)*
      (KLCompactGamma.factor e ((t+r)/2):ℂ)*(GammaProbabilityKernel.kappa e ((t-r)/2):ℂ))=
      (Real.pi/4:ℂ)*(f t*((GammaProbabilityKernel.kappa e ((t-r)/2):ℂ)*
        (KLCompactGamma.factor e ((t+r)/2):ℂ)*starRingEnd ℂ (f r))) := by ring
  simp_rw [heq,integral_const_mul]
  rfl

lemma integrand_coe (e : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0<x) :
    (x:ℂ)^(2*(e:ℂ)-1)*((‖packet f x‖^2:ℝ):ℂ)=
      ((x^(2*e-1)*‖packet f x‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.le]
  congr 2
  push_cast
  rfl

lemma integrable_packet_real {e : ℝ} (he : 0<e) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun x:ℝ => x^(2*e-1)*‖packet f x‖^2) (Ioi 0) := by
  have hi := (integrable_packet_complex he hf hfc).norm
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [integrand_coe e f hx,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (sq_nonneg _))]

lemma integral_packet_coe {e : ℝ} (he : 0<e) {f : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (((∫x:ℝ in Ioi 0,x^(2*e-1)*‖packet f x‖^2):ℝ):ℂ)=
      (Real.pi/4:ℂ)*∫t:ℝ,f t*KLSpectralKernel.slice e t (fun r => starRingEnd ℂ (f r)) := by
  rw [←integral_complex_ofReal]
  rw [←integral_packet_complex he hf hfc]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => (integrand_coe e f hx).symm)

end DirichletWeylBound.KLPacketFubini
