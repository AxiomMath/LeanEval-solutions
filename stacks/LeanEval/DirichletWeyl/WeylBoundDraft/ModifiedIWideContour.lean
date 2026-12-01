module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModifiedIContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.WideBesselScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModifiedIWideContour
open Complex MeasureTheory Set Filter LowPlusBessel BesselIOrder ModifiedIContour WideBesselScalar
open scoped Topology

/-- The same regularized K-to-I kernel is holomorphic across the canceled half-integer pole. -/
lemma differentiableOn_rotatedKernel {T x : ℝ} (hx : 0<x) :
    DifferentiableOn ℂ (ModifiedIContour.rotatedKernel T x) {w : ℂ | w.re∈Icc (0:ℝ) (3/4)} := by
  intro w hw
  have hj := (differentiableAt_dampedI_order (ν:=2*w) (by norm_num;linarith [hw.1]) hx).comp w
    (show DifferentiableAt ℂ (fun z : ℂ => 2*z) w by fun_prop)
  have hq := differentiableAt_canceledRatio (w:=w) (by rw [abs_of_nonneg hw.1];linarith [hw.2])
  exact ((((hj.mul (by fun_prop)).mul (by fun_prop)).mul hq).div_const _).differentiableWithinAt

lemma norm_dampedI_wide_le {M : ℝ} (hM : 1≤M)
    (hΓ : ∀a u : ℝ, a∈Icc (1/2:ℝ) (5/2) →
      ‖Gamma ((a:ℂ)+I*(u:ℂ))‖⁻¹≤M*Real.exp (12*|u|))
    {x c : ℝ} (hx : 0<x) (hx1 : x≤1) (hc : c∈Icc (0:ℝ) (3/4)) (u : ℝ) :
    ‖dampedI (2*((c:ℂ)+(u:ℂ)*I)) x‖≤(M*Real.pi/Real.sqrt Real.pi)*Real.exp (24*|u|) := by
  have hΓ' := hΓ (2*c+1/2) (2*u) (by constructor <;> linarith [hc.1,hc.2])
  have he : 2*((c:ℂ)+(u:ℂ)*I)+1/2=((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ) := by push_cast;ring
  have hi := norm_dampedAngular_le (ν:=2*((c:ℂ)+(u:ℂ)*I)) (by simp;linarith [hc.1]) x
  rw [dampedI_eq,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  have hre : (2*((c:ℂ)+(u:ℂ)*I)).re=2*c := by simp
  rw [hre]
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hΓ'
  rw [show 12*(2*|u|)=24*|u| by ring] at hΓ'
  have hp : (x/2)^(2*c)≤1 := Real.rpow_le_one (by positivity) (by linarith) (by linarith [hc.1])
  calc
    _ = ((x/2)^(2*c)*‖Gamma (((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖dampedAngular (2*((c:ℂ)+(u:ℂ)*I)) x‖ := by ring
    _ ≤ (1*(M*Real.exp (24*|u|))/Real.sqrt Real.pi)*Real.pi := by gcongr
    _ = _ := by ring

lemma exists_strip_exponential_bound {T x : ℝ} (hT : 1≤T) (hx : 0<x) (hx1 : x≤1) :
    ∃A : ℝ, 0<A ∧ ∀c∈Icc (0:ℝ) (3/4), ∀u : ℝ,
      ‖ModifiedIContour.rotatedKernel T x ((c:ℂ)+(u:ℂ)*I)‖≤A*(1+|u|)*Real.exp (48*|u|-(u/T)^2) := by
  obtain ⟨M,hM,hΓ⟩ := exists_gamma_wide_bound
  let A : ℝ := (M*Real.pi/Real.sqrt Real.pi)*(M^2/Real.pi)*Real.exp (9/16)/T^2
  have hT0 : 0<T := by linarith
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro c hc u
  have hj := norm_dampedI_wide_le hM (fun a u ha => (hΓ a u ha).2) hx hx1 hc u
  have hq := norm_canceledRatio_wide_le hM (fun a u ha => (hΓ a u ha).1) hc u
  have he := norm_rotated_gaussian_wide_le hT hc u
  have hw : ‖(c:ℂ)+(u:ℂ)*I‖≤1+|u| := by
    have hh := norm_add_le (c:ℂ) ((u:ℂ)*I)
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at hh
    linarith [hc.2]
  rw [ModifiedIContour.rotatedKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,
    norm_neg,norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ (((M*Real.pi/Real.sqrt Real.pi)*Real.exp (24*|u|))*(1+|u|)*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))*(M^2/Real.pi*Real.exp (24*|u|)))/T^2 := by gcongr
    _ = _ := by
      dsimp [A]
      rw [show 48*|u|-(u/T)^2=24*|u|+(24*|u|+(-(u/T)^2)) by ring,Real.exp_add,Real.exp_add]
      ring

lemma exists_strip_gaussian_majorant {T x : ℝ} (hT : 1≤T) (hx : 0<x) (hx1 : x≤1) :
    ∃g : ℝ→ℝ, Integrable g ∧
      (∀c∈Icc (0:ℝ) (3/4), ∀u : ℝ, ‖ModifiedIContour.rotatedKernel T x ((c:ℂ)+(u:ℂ)*I)‖≤g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := exists_strip_exponential_bound hT hx hx1
  have hT0 : 0<T := by linarith
  let g : ℝ→ℝ := fun u => (A*Real.exp ((49*T)^2))*Real.exp (-(1/(2*T^2))*u^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0<1/(2*T^2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0<1/(2*T^2)) 0
    simp only [Real.rpow_zero,one_mul] at h
    simpa only [mul_zero] using h.const_mul (A*Real.exp ((49*T)^2))
  refine ⟨g,hg,?_,hl.mono_left atTop_le_cocompact,hl.mono_left atBot_le_cocompact⟩
  intro c hc u
  calc
    _ ≤ A*((1+|u|)*Real.exp (48*|u|-(u/T)^2)) := by simpa only [mul_assoc] using hb c hc u
    _ ≤ A*(Real.exp ((49*T)^2)*Real.exp (-(1/(2*T^2))*u^2)) :=
      mul_le_mul_of_nonneg_left (height_exp_gaussian_le hT0 u) hA.le
    _ = g u := by dsimp [g];ring

lemma exists_dampedI_line_mul_norm_bound : ∃C : ℝ, 0<C ∧ ∀x u : ℝ, 0<x →
    ‖dampedI (2*((3/4:ℂ)+(u:ℂ)*I)) x‖*‖(3/4:ℂ)+(u:ℂ)*I‖ ≤
      C*x^(3/2:ℝ)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
  obtain ⟨C,hC,hΓ⟩ := exists_inverse_Gamma_two_bound
  refine ⟨2*C*Real.pi/Real.sqrt Real.pi,by positivity,?_⟩
  intro x u hx
  have hg := hΓ (2*u)
  have hn : 0<‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖ := norm_pos_iff.mpr (half_add_imaginary_ne_zero _)
  have hw : ‖(3/4:ℂ)+(u:ℂ)*I‖≤2*‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    simp only [Complex.sq_norm,Complex.normSq_apply]
    norm_num
    nlinarith [sq_nonneg u]
  have hi := norm_dampedAngular_le (ν:=2*((3/4:ℂ)+(u:ℂ)*I)) (by norm_num) x
  rw [dampedI_eq,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have he : 2*((3/4:ℂ)+(u:ℂ)*I)+1/2=(2:ℂ)+I*((2*u:ℝ):ℂ) := by push_cast;ring
  rw [he]
  have hre : (2*((3/4:ℂ)+(u:ℂ)*I)).re=(3/2:ℝ) := by norm_num
  rw [hre]
  calc
    _ = ((x/2)^(3/2:ℝ)*‖Gamma ((2:ℂ)+I*((2*u:ℝ):ℂ))‖⁻¹/Real.sqrt Real.pi)*
        ‖dampedAngular (2*((3/4:ℂ)+(u:ℂ)*I)) x‖*‖(3/4:ℂ)+(u:ℂ)*I‖ := by ring
    _ ≤ (x^(3/2:ℝ)*(C*Real.sqrt (Real.cosh (Real.pi*(2*u)))/‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖)/Real.sqrt Real.pi)*
        Real.pi*(2*‖(1/2:ℂ)+I*((2*u:ℝ):ℂ)‖) := by gcongr;linarith
    _ = _ := by
      have hn' : ‖(1/2:ℂ)+I*((u*2:ℝ):ℂ)‖≠0 := by simpa only [mul_comm] using hn.ne'
      field_simp [hn.ne',hn']
      ring_nf
      exact mul_inv_cancel₀ hn'

lemma exists_rotatedKernel_line_bound : ∃C : ℝ, 0<C ∧ ∀T x : ℝ, 1≤T → 0<x → ∀u : ℝ,
    ‖ModifiedIContour.rotatedKernel T x ((3/4:ℂ)+(u:ℂ)*I)‖≤
      (C*x^(3/2:ℝ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^2) := by
  obtain ⟨C,hC,hI⟩ := exists_dampedI_line_mul_norm_bound
  have hcos : 0 < |Real.cos (Real.pi*(3/4))| := abs_pos.mpr (ne_of_lt cos_three_quarters_neg)
  refine ⟨C*(2/|Real.cos (Real.pi*(3/4))|)*Real.exp (9/16),by positivity,?_⟩
  intro T x hT hx u
  have hj := hI x u hx
  have hq := norm_canceledRatio_three_quarters_mul_sqrt_le u
  have he := norm_rotated_gaussian_wide_le hT (c:=3/4) (by constructor <;> norm_num) u
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at he
  change ‖ModifiedIContour.rotatedKernel T x ((3/4:ℂ)+(u:ℂ)*I)‖≤_
  rw [ModifiedIContour.rotatedKernel,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,one_mul,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ = (‖dampedI (2*((3/4:ℂ)+(u:ℂ)*I)) x‖*‖(3/4:ℂ)+(u:ℂ)*I‖*‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖)*
        ‖Complex.exp ((((3/4:ℂ)+(u:ℂ)*I)/(T:ℂ))^2)‖/T^2 := by ring
    _ ≤ (C*x^(3/2:ℝ)*(‖canceledRatio ((3/4:ℂ)+(u:ℂ)*I)‖*Real.sqrt (Real.cosh (Real.pi*(2*u)))))*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))/T^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg T)
      apply mul_le_mul _ he (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans_eq (by ring)
    _ ≤ (C*x^(3/2:ℝ)*((2/|Real.cos (Real.pi*(3/4))|)*(1+|u|)^2))*
        (Real.exp (9/16)*Real.exp (-(u/T)^2))/T^2 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.ModifiedIWideContour
