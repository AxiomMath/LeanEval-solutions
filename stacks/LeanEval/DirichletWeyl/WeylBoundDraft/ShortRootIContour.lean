module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortRootStripBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIShortStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalContourShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortRootIContour
open Complex Set MeasureTheory Filter CenteredExponentialMoments
open scoped Topology

def integrand (T Δ x : ℝ) (z : ℂ) : ℂ :=
  AdmissibleShortRoot.root T Δ z*z*BesselI.besseli (I*z) x

lemma holomorphic {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {x : ℝ} (hx : 0<x) :
    DifferentiableOn ℂ (integrand T Δ x) {z : ℂ | z.im∈Icc (-5/4:ℝ) 0} := by
  intro z hz
  have hu : z∈LowTestGammaProduct.strip := by
    change |z.im|<3/2
    rw [abs_lt];constructor <;> linarith [hz.1,hz.2]
  have hr := (AdmissibleShortRoot.holomorphic hΔ T).differentiableAt
    (LowTestGammaProduct.isOpen_strip.mem_nhds hu)
  exact ((hr.mul differentiableAt_id).mul ((BesselIOrder.differentiableAt_besseli_order
    (by simp;linarith [hz.2]) hx).comp z (by fun_prop))).differentiableWithinAt

lemma integrable_tail {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (paired T (2*Δ) n) := by
  have hDT:=AdmissibleShortL2.parameter_le hΔ hT
  have hTp : 0<T := by linarith
  have hi (b : ℝ) (hb : |b|≤2*T) : Integrable (packet b (2*Δ) n) :=
    integrable_packet (by linarith : 1≤2*T) (by linarith : 0<2*Δ) (by linarith) hb n
  exact (hi T (by rw [abs_of_pos hTp];linarith)).add
    (hi (-T) (by rw [abs_neg,abs_of_pos hTp];linarith))

lemma tail_tends_zero {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Tendsto (paired T (2*Δ) n) atTop (𝓝 0) ∧ Tendsto (paired T (2*Δ) n) atBot (𝓝 0) := by
  have hDT:=AdmissibleShortL2.parameter_le hΔ hT
  have hTp : 0<T := by linarith
  have hp : |T|≤2*T := by rw [abs_of_pos hTp];linarith
  have hm : |-T|≤2*T := by rw [abs_neg];exact hp
  constructor
  · exact (show Tendsto (fun t => packet T (2*Δ) n t+packet (-T) (2*Δ) n t) atTop (𝓝 0) from by
      simpa using (tendsto_packet_atTop (T:=2*T) (by linarith) (by linarith) (by linarith) hp n).add
        (tendsto_packet_atTop (T:=2*T) (by linarith) (by linarith) (by linarith) hm n))
  · exact (show Tendsto (fun t => packet T (2*Δ) n t+packet (-T) (2*Δ) n t) atBot (𝓝 0) from by
      simpa using (tendsto_packet_atBot (T:=2*T) (by linarith) (by linarith) (by linarith) hp n).add
        (tendsto_packet_atBot (T:=2*T) (by linarith) (by linarith) (by linarith) hm n))

lemma exists_integrand_bound : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → ∀x : ℝ,0<x →
    ∀z : ℂ,z.im∈Icc (-5/4:ℝ) 0 → ‖integrand T Δ x z‖≤
      C*Real.exp x*(x/2)^(-z.im)*paired T (2*Δ) 4 z.re := by
  obtain ⟨A,hA,hr⟩ := ShortRootStripBounds.exists_root_bound
  obtain ⟨B,hB,hi⟩ := BesselIShortStrip.exists_bound
  refine ⟨2*A*B,by positivity,?_⟩
  intro T Δ hΔ x hx z hz
  have hzim : |z.im|≤5/4 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hn : ‖z‖≤2*(1+|z.re|) := by
    have h:=Complex.norm_le_abs_re_add_abs_im z
    linarith [abs_nonneg z.re]
  have he : I*z=((-z.im:ℝ):ℂ)+I*(z.re:ℂ) := by apply Complex.ext <;> simp
  have hi':=hi (-z.im) z.re (by linarith [hz.2]) (by linarith [hz.1]) x hx
  rw [←he] at hi'
  rw [integrand,norm_mul,norm_mul]
  calc
    _ ≤ (A*(1+|z.re|)^3/Real.sqrt (Real.cosh (Real.pi*z.re))*
        (Real.exp (-|(z.re-T)/(2*Δ)|)+Real.exp (-|(z.re+T)/(2*Δ)|)))*
        (2*(1+|z.re|))*(B*Real.exp x*(x/2)^(-z.im)*Real.sqrt (Real.cosh (Real.pi*z.re))) :=
      mul_le_mul (mul_le_mul (hr T Δ hΔ z hzim) hn (norm_nonneg _) (by positivity)) hi' (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold paired packet
      simp only [sub_neg_eq_add]
      have hc : Real.sqrt (Real.cosh (Real.pi*z.re))≠0 := (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
      field_simp

lemma rpow_le_max {u c : ℝ} (hu : 0<u) (hc : 0≤c) (hc' : c≤5/4) :
    u^c≤max 1 (u^(5/4:ℝ)) := by
  by_cases h : 1≤u
  · exact (Real.rpow_le_rpow_of_exponent_le h hc').trans (le_max_right _ _)
  · exact (Real.rpow_le_one hu.le (le_of_not_ge h) hc).trans (le_max_left _ _)

lemma shift {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    HorizontalContourShift.line (integrand T Δ x) 0=
      HorizontalContourShift.line (integrand T Δ x) (-5/4) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound
  let D : ℝ := C*Real.exp x*max 1 ((x/2)^(5/4:ℝ))
  have he : uIcc (0:ℝ) (-5/4)=Icc (-5/4:ℝ) 0 := by rw [uIcc_of_ge];norm_num
  have ht:=tail_tends_zero hΔ hT 4
  apply HorizontalContourShift.line_eq_of_majorant (integrand T Δ x) 0 (-5/4)
    (by simpa only [he] using holomorphic hΔ T hx) (fun t => D*paired T (2*Δ) 4 t)
    ((integrable_tail hΔ hT 4).const_mul D)
  · intro y hy t
    rw [he] at hy
    have h:=hb T Δ hΔ x hx ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)
    simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,sub_zero,add_zero,
      add_im,mul_im,zero_add,mul_one] at h
    apply h.trans
    dsimp [D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_max (by positivity) (by linarith [hy.2]) (by linarith [hy.1])) (by positivity))
      (paired_nonneg _ _ _ _)
  · simpa using ht.1.const_mul D
  · simpa using ht.2.const_mul D

lemma integrable_line {T Δ x y : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x)
    (hy : y∈Icc (-5/4:ℝ) 0) :
    Integrable (fun t : ℝ => integrand T Δ x ((t:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨C,hC,hb⟩ := exists_integrand_bound
  have hc : Continuous (fun t : ℝ => integrand T Δ x ((t:ℂ)+(y:ℂ)*I)) :=
    (holomorphic hΔ T hx).continuousOn.comp_continuous (by fun_prop) (fun t => by simpa using hy)
  apply ((integrable_tail hΔ hT 4).const_mul (C*Real.exp x*(x/2)^(-y))).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  simpa using hb T Δ hΔ x hx ((t:ℂ)+(y:ℂ)*I) (by simpa using hy)

end DirichletWeylBound.ShortRootIContour
