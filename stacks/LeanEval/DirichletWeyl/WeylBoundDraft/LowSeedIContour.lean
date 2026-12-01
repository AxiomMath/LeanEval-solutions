module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedPacketStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIShortStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialGaussianMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalContourShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedIContour
open Complex Set MeasureTheory Filter
open scoped Topology

def integrand (T x : ℝ) (z : ℂ) : ℂ :=
  LowTestSquareRootPacket.packet T z*z*BesselI.besseli (I*z) x

lemma holomorphic (T : ℝ) {x : ℝ} (hx : 0<x) :
    DifferentiableOn ℂ (integrand T x) {z : ℂ | z.im∈Icc (-5/4 : ℝ) 0} := by
  intro z hz
  have hu : z∈LowTestGammaProduct.strip := by
    change |z.im|<3/2
    rw [abs_lt]; constructor <;> linarith [hz.1,hz.2]
  exact (((LowTestSquareRootPacket.analyticAt T hu).differentiableAt.mul
    differentiableAt_id).mul ((BesselIOrder.differentiableAt_besseli_order
      (by simp; linarith [hz.2]) hx).comp z (by fun_prop))).differentiableWithinAt

lemma norm_coordinate {z : ℂ} (hz : |z.im|≤5/4) : ‖z‖≤2*(1+|z.re|) := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  linarith [abs_nonneg z.re]

/-- The Gamma and I-order hyperbolic factors cancel before absolute integration. -/
theorem exists_integrand_bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T →
    ∀ x : ℝ, 0<x → ∀ z : ℂ, z.im∈Icc (-5/4 : ℝ) 0 →
    ‖integrand T x z‖ ≤ C/T*Real.exp x*(x/2)^(-z.im)*
      PolynomialGaussianMoment.weight T 4 z.re := by
  obtain ⟨A,hA,hp⟩ := LowSeedPacketStrip.exists_packet_bound
  obtain ⟨B,hB,hi⟩ := BesselIShortStrip.exists_bound
  refine ⟨2*A*B,by positivity,?_⟩
  intro T hT x hx z hz
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hzim : |z.im|≤5/4 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have he : I*z=((-z.im : ℝ):ℂ)+I*(z.re:ℂ) := by apply Complex.ext <;> simp
  have hi' := hi (-z.im) z.re (by linarith [hz.2]) (by linarith [hz.1]) x hx
  rw [←he] at hi'
  rw [integrand,norm_mul,norm_mul]
  calc
    _ ≤ (A/T*(1+|z.re|)^3*Real.exp (-z.re^2/(2*T^2))/Real.sqrt (Real.cosh (Real.pi*z.re)))*
        (2*(1+|z.re|))*(B*Real.exp x*(x/2)^(-z.im)*Real.sqrt (Real.cosh (Real.pi*z.re))) := by
      exact mul_le_mul (mul_le_mul (hp T hT z hzim) (norm_coordinate hzim) (norm_nonneg _) (by positivity))
        hi' (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold PolynomialGaussianMoment.weight
      have hc : Real.sqrt (Real.cosh (Real.pi*z.re))≠0 := (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
      field_simp

lemma rpow_le_max {u c : ℝ} (hu : 0<u) (hc : 0≤c) (hc' : c≤5/4) :
    u^c ≤ max 1 (u^(5/4:ℝ)) := by
  by_cases h : 1≤u
  · exact (Real.rpow_le_rpow_of_exponent_le h hc').trans (le_max_right _ _)
  · exact (Real.rpow_le_one hu.le (le_of_not_ge h) hc).trans (le_max_left _ _)

/-- The actual I-Bessel contour may be shifted to imaginary height -5/4. -/
theorem shift {T x : ℝ} (hT : 1≤T) (hx : 0<x) :
    HorizontalContourShift.line (integrand T x) 0 =
      HorizontalContourShift.line (integrand T x) (-5/4) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound
  let D : ℝ := C/T*Real.exp x*max 1 ((x/2)^(5/4:ℝ))
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hD : 0≤D := by dsimp [D]; positivity
  have he : uIcc (0:ℝ) (-5/4)=Icc (-5/4 : ℝ) 0 := by rw [uIcc_of_ge]; norm_num
  have ht : Tendsto (PolynomialGaussianMoment.weight T 4) (cocompact ℝ) (𝓝 0) := by
    convert PolynomialGaussianMoment.tends_zero (show 0<1/(2*T^2) by positivity) 4 using 1
    ext t
    unfold PolynomialGaussianMoment.weight
    congr 2
    ring
  apply HorizontalContourShift.line_eq_of_majorant (integrand T x) 0 (-5/4)
    (by simpa only [he] using holomorphic T hx) (fun t => D*PolynomialGaussianMoment.weight T 4 t)
    ((PolynomialGaussianMoment.integrable_weight hTp 4).const_mul D)
  · intro y hy t
    rw [he] at hy
    have hz : ((t:ℂ)+(y:ℂ)*I).im∈Icc (-5/4 : ℝ) 0 := by simpa using hy
    have h := hb T hT x hx ((t:ℂ)+(y:ℂ)*I) hz
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,
      add_im,mul_im,zero_add,mul_one] at h
    apply h.trans
    dsimp [D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_max (by positivity) (by linarith [hy.2]) (by linarith [hy.1]))
      (by positivity)) (by unfold PolynomialGaussianMoment.weight; positivity)
  · simpa using (ht.mono_left atTop_le_cocompact).const_mul D
  · simpa using (ht.mono_left atBot_le_cocompact).const_mul D

lemma integrable_line {T x y : ℝ} (hT : 1≤T) (hx : 0<x)
    (hy : y∈Icc (-5/4 : ℝ) 0) :
    Integrable (fun t : ℝ => integrand T x ((t:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hc : Continuous (fun t : ℝ => integrand T x ((t:ℂ)+(y:ℂ)*I)) :=
    (holomorphic T hx).continuousOn.comp_continuous (by fun_prop) (fun t => by simpa using hy)
  apply ((PolynomialGaussianMoment.integrable_weight hTp 4).const_mul
    (C/T*Real.exp x*(x/2)^(-y))).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  simpa using hb T hT x hx ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)

/-- Polynomial T control of every shifted line, with its exact small-x power. -/
theorem exists_line_bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T →
    ∀ x : ℝ, 0<x → ∀ y : ℝ, y∈Icc (-5/4 : ℝ) 0 →
    ‖HorizontalContourShift.line (integrand T x) y‖ ≤ C*T^4*Real.exp x*(x/2)^(-y) := by
  obtain ⟨A,hA,hb⟩ := exists_integrand_bound
  obtain ⟨B,hB,hg⟩ := PolynomialGaussianMoment.exists_uniform_bound 4
  refine ⟨A*B,by positivity,?_⟩
  intro T hT x hx y hy
  have hTp : 0<T := lt_of_lt_of_le zero_lt_one hT
  have hi := (PolynomialGaussianMoment.integrable_weight hTp 4).const_mul (A/T*Real.exp x*(x/2)^(-y))
  have hh : ‖HorizontalContourShift.line (integrand T x) y‖ ≤
      ∫ t : ℝ,(A/T*Real.exp x*(x/2)^(-y))*PolynomialGaussianMoment.weight T 4 t := by
    apply norm_integral_le_of_norm_le hi
    exact Eventually.of_forall fun t => by
      simpa using hb T hT x hx ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)
  apply hh.trans
  rw [integral_const_mul]
  calc
    _ ≤ (A/T*Real.exp x*(x/2)^(-y))*(B*T^(4+1)) :=
      mul_le_mul_of_nonneg_left (hg T hT) (by positivity)
    _ = _ := by field_simp

end DirichletWeylBound.LowSeedIContour
