module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactKLSpectralProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKSinhBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianBesselK

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactKIntegral
open Complex MeasureTheory Set PositiveWeightedL2Core CompactKLSpectralProduct
open scoped ComplexConjugate Topology

def kernel (f g : core) (x t : ℝ) : ℂ :=
  (t:ℂ)*(BesselK.K (I*(2*t:ℝ)) x*(Real.sinh (Real.pi*t):ℂ))*
    (Real.cosh (Real.pi*t):ℂ)*forward f t*conj (forward g t)
def value (f g : core) (x : ℝ) : ℂ := ∫t : ℝ,kernel f g x t

lemma measurable_kernel (f g : core) : Measurable (Function.uncurry (kernel f g)) := by
  have hk := KLSpatialKernel.measurable_K.comp (f:=fun z : ℝ×ℝ => (2*z.2,z.1)) (by fun_prop)
  unfold Function.uncurry kernel
  exact (((((Complex.measurable_ofReal.comp measurable_snd).mul
    (hk.mul (by fun_prop))).mul (by fun_prop)).mul
    ((continuous_forward f).measurable.comp measurable_snd)).mul
    (Complex.continuous_conj.measurable.comp ((continuous_forward g).measurable.comp measurable_snd)))
lemma norm_kernel_le (f g : core) {x : ℝ} (hx : 0<x) (t : ℝ) :
    ‖kernel f g x t‖≤(Real.pi*Real.exp x)*(|t| *Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖) := by
  have h := BesselKSinhBound.norm_K_sinh_le t hx
  rw [kernel,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
  calc
    _≤|t| *(Real.pi*Real.exp x)*Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖ := by gcongr
    _=_ := by ring
lemma integrable_kernel (f g : core) {x : ℝ} (hx : 0<x) : Integrable (kernel f g x) := by
  apply ((integrable_product f g).const_mul (Real.pi*Real.exp x)).mono'
    ((measurable_kernel f g).comp (f:=fun t : ℝ => (x,t)) (by fun_prop)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_kernel_le f g hx)
lemma continuousOn_value (f g : core) : ContinuousOn (value f g) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_of_dominated
    (bound:=fun t : ℝ => (Real.pi*Real.exp (x+1))*(|t| *Real.cosh (Real.pi*t)*‖forward f t‖*‖forward g t‖))
  · exact Filter.Eventually.of_forall (fun y => ((measurable_kernel f g).comp
      (f:=fun t : ℝ => (y,t)) (by fun_prop)).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhds hx (lt_add_one x)] with y hy
    apply Filter.Eventually.of_forall
    intro t
    exact (norm_kernel_le f g hy.1 t).trans (by gcongr;exact hy.2.le)
  · exact (integrable_product f g).const_mul _
  · apply Filter.Eventually.of_forall
    intro t
    have hk := (BesselK.hasDerivAt_K_x (I*(2*t:ℝ)) hx).continuousAt
    exact ((((continuousAt_const.mul (hk.mul continuousAt_const)).mul continuousAt_const).mul
      continuousAt_const).mul continuousAt_const)

lemma integrable_joint (f g : core) {p : ℝ} (hp : 0<p) :
    Integrable (fun z : ℝ×ℝ => (Real.exp (-p*z.1^2):ℂ)*kernel f g z.1 z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hi := (((GaussianCosineIntegration.integrable_exp_bound hp).integrableOn (s:=Ioi (0:ℝ))).mul_prod
    (integrable_product f g)).const_mul Real.pi
  apply hi.mono' (((by fun_prop : Measurable (fun z : ℝ×ℝ => (Real.exp (-p*z.1^2):ℂ))).mul
    (measurable_kernel f g)).aestronglyMeasurable)
  have hae : ∀ᵐ z : ℝ×ℝ ∂(volume.restrict (Ioi (0:ℝ))).prod volume,0<z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ae_of_all _ (fun _ => hx)
  filter_upwards [hae] with z hz
  change ‖(Real.exp (-p*z.1^2):ℂ)*kernel f g z.1 z.2‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (norm_kernel_le f g hz z.2) (Real.exp_pos (-p*z.1^2)).le
  apply h.trans
  have he : Real.exp z.1≤Real.exp (1+|z.1|) := Real.exp_le_exp.mpr (by linarith [le_abs_self z.1])
  calc
    _=(Real.pi*(Real.exp (-p*z.1^2)*Real.exp z.1))*(|z.2| *Real.cosh (Real.pi*z.2)*‖forward f z.2‖*‖forward g z.2‖) := by ring
    _≤(Real.pi*(Real.exp (-p*z.1^2)*Real.exp (1+|z.1|)))*(|z.2| *Real.cosh (Real.pi*z.2)*‖forward f z.2‖*‖forward g z.2‖) := by gcongr
    _=_ := by ring

lemma integrable_gaussian (f g : core) {p : ℝ} (hp : 0<p) :
    IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*value f g x) (Ioi 0) := by
  change Integrable _ _
  simpa only [value,integral_const_mul] using (integrable_joint f g hp).integral_prod_left

def base (f g : core) (d t : ℝ) : ℂ :=
  (t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*BesselK.K (I*t) d*forward f t*conj (forward g t)
lemma base_even (f g : core) (d t : ℝ) : base f g d (-t)=base f g d t := by
  simp only [base,Complex.ofReal_neg,mul_neg,Real.sinh_neg,BesselK.K_neg_order,forward_even]
  ring
lemma integrable_base (f g : core) {d : ℝ} (hd : 0<d) : Integrable (base f g d) := by
  have hm : Measurable (base f g d) := by
    have hk := KLSpatialKernel.measurable_K.comp (f:=fun t : ℝ => (t,d)) (by fun_prop)
    exact ((((by fun_prop : Measurable (fun t : ℝ => (t:ℂ)*(Real.sinh (Real.pi*t):ℂ))).mul hk).mul
      (continuous_forward f).measurable).mul (continuous_forward g).star.measurable)
  apply ((integrable_product f g).const_mul ‖BesselK.K 0 d‖).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  have hs : |Real.sinh (Real.pi*t)|≤Real.cosh (Real.pi*t) := by
    nlinarith [Real.cosh_pos (Real.pi*t),Real.cosh_sq_sub_sinh_sq (Real.pi*t),sq_abs (Real.sinh (Real.pi*t))]
  simp only [base,norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs]
  have hk := KLSpatialKernel.norm_K_le_zero t hd
  calc
    _≤|t| *Real.cosh (Real.pi*t)*‖BesselK.K 0 d‖*‖forward f t‖*‖forward g t‖ := by gcongr
    _=_ := by ring
lemma full_base (f g : core) {d : ℝ} (hd : 0<d) :
    (∫t : ℝ,base f g d t)=2*∫t : ℝ in Ioi 0,base f g d t := by
  have hi := integrable_base f g hd
  have hn := integral_comp_neg_Ioi 0 (base f g d)
  simp only [neg_zero,base_even] at hn
  have h := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn] at h
  rw [←h]
  ring
lemma integral_argument (f g : core) {p : ℝ} (hp : 0<p) (t : ℝ) :
    (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*kernel f g x t)=
      ((Real.sqrt (Real.pi/p)/4*Real.exp (1/(8*p)):ℝ):ℂ)*base f g (1/(8*p)) t := by
  have he (x : ℝ) : (Real.exp (-p*x^2):ℂ)*kernel f g x t=
      ((Real.exp (-p*x^2):ℂ)*BesselK.K (I*(2*t:ℝ)) x)*
        ((t:ℂ)*(Real.sinh (Real.pi*t):ℂ)*(Real.cosh (Real.pi*t):ℂ)*forward f t*conj (forward g t)) := by unfold kernel;ring
  simp_rw [he,integral_mul_const]
  rw [GaussianBesselK.integral hp t]
  unfold base
  have hc := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (Real.pi*t)).ne'
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp
/-- Full-real Gaussian evaluation converted to its exact half-line coefficient. -/
theorem gaussian_transform (f g : core) {p : ℝ} (hp : 0<p) :
    (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*value f g x)=
      ((Real.sqrt (Real.pi/p)/2*Real.exp (1/(8*p)):ℝ):ℂ)*∫t : ℝ in Ioi 0,base f g (1/(8*p)) t := by
  have h := integral_integral_swap (f:=fun x t : ℝ => (Real.exp (-p*x^2):ℂ)*kernel f g x t) (integrable_joint f g hp)
  simp_rw [integral_const_mul,integral_argument f g hp] at h
  rw [integral_const_mul,full_base f g (by positivity)] at h
  change _=_ at h
  change (∫x : ℝ in Ioi 0,(Real.exp (-p*x^2):ℂ)*(∫t : ℝ,kernel f g x t))=_
  rw [h]
  push_cast
  ring

end DirichletWeylBound.CompactKIntegral
