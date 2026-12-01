module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIShortSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSeedBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortRootIJet
open Complex Set Filter MeasureTheory CenteredExponentialMoments BesselTransformSmooth
open scoped Topology ContDiff

def point (t : ℝ) : ℂ := (t:ℂ)+((-5/4:ℝ):ℂ)*I
lemma point_re (t : ℝ) : (point t).re=t := by simp [point]
lemma point_im (t : ℝ) : (point t).im=-5/4 := by simp [point]
lemma order (t : ℝ) : I*point t=((5/4:ℝ):ℂ)+I*(t:ℂ) := by apply Complex.ext <;> norm_num [point]

def kernelJet (T Δ : ℝ) (k : ℕ) (x t : ℝ) : ℂ :=
  AdmissibleShortRoot.root T Δ (point t)*point t*iteratedDeriv k (BesselI.besseli (((5/4:ℝ):ℂ)+I*(t:ℂ))) x

def jet (T Δ : ℝ) (k : ℕ) (x : ℝ) : ℂ := (I/Real.pi:ℂ)*∫t : ℝ,kernelJet T Δ k x t

lemma continuous_kernelJet {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Continuous (kernelJet T Δ k x) := by
  have hr : Continuous (fun t => AdmissibleShortRoot.root T Δ (point t)) :=
    (AdmissibleShortRoot.holomorphic hΔ T).continuousOn.comp_continuous (by unfold point;fun_prop)
      (fun t => by change |(point t).im|<3/2;rw [point_im];norm_num)
  exact (hr.mul (by unfold point;fun_prop)).mul
    (BesselISmooth.continuous_iteratedDeriv_I_line (by norm_num : (0:ℝ)≤5/4) k hx)

lemma exists_kernelJet_bound (k : ℕ) : ∃ C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ →
    ∀x : ℝ,0<x → ∀t : ℝ,x^k*‖kernelJet T Δ k x t‖≤
      C*Real.exp x*x^(5/4:ℝ)*(2+x)^k*paired T (2*Δ) (k+4) t := by
  obtain ⟨A,hA,hr⟩ := ShortRootStripBounds.exists_root_bound
  obtain ⟨B,hB,hi⟩ := BesselIShortSmooth.exists_derivative_bound k
  refine ⟨2*A*B,by positivity,?_⟩
  intro T Δ hΔ x hx t
  have hroot := hr T Δ hΔ (point t) (by rw [point_im];norm_num)
  rw [point_re] at hroot
  have hn : ‖point t‖≤2*(1+|t|) := by
    have h:=Complex.norm_le_abs_re_add_abs_im (point t)
    rw [point_re,point_im] at h
    norm_num at h
    linarith [abs_nonneg t]
  have hI := hi (5/4) t (by norm_num) le_rfl x hx
  have hp : (2+|t|+x)^k≤(2+x)^k*(1+|t|)^k := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [abs_nonneg t]
  rw [kernelJet,norm_mul,norm_mul]
  calc
    _ = (‖AdmissibleShortRoot.root T Δ (point t)‖*‖point t‖)*
        (x^k*‖iteratedDeriv k (BesselI.besseli (((5/4:ℝ):ℂ)+I*(t:ℂ))) x‖) := by ring
    _ ≤ (A*(1+|t|)^3/Real.sqrt (Real.cosh (Real.pi*t))*
        (Real.exp (-|(t-T)/(2*Δ)|)+Real.exp (-|(t+T)/(2*Δ)|)))*(2*(1+|t|))*
        (B*Real.exp x*x^(5/4:ℝ)*Real.sqrt (Real.cosh (Real.pi*t))*(2+|t|+x)^k) :=
      mul_le_mul (mul_le_mul hroot hn (norm_nonneg _) (by positivity)) hI (by positivity) (by positivity)
    _ ≤ (A*(1+|t|)^3/Real.sqrt (Real.cosh (Real.pi*t))*
        (Real.exp (-|(t-T)/(2*Δ)|)+Real.exp (-|(t+T)/(2*Δ)|)))*(2*(1+|t|))*
        (B*Real.exp x*x^(5/4:ℝ)*Real.sqrt (Real.cosh (Real.pi*t))*((2+x)^k*(1+|t|)^k)) := by
      gcongr
    _ = _ := by
      unfold paired packet
      simp only [sub_neg_eq_add]
      rw [pow_add]
      have hc : Real.sqrt (Real.cosh (Real.pi*t))≠0 := (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
      field_simp

lemma local_bound (k : ℕ) {C : ℝ} (hpos : 0≤C)
    (hC : ∀T Δ : ℝ,1≤Δ → ∀x : ℝ,0<x → ∀t : ℝ,x^k*‖kernelJet T Δ k x t‖≤
      C*Real.exp x*x^(5/4:ℝ)*(2+x)^k*paired T (2*Δ) (k+4) t)
    {T Δ a b x : ℝ} (hΔ : 1≤Δ) (ha : 0<a) (hx : a≤x) (hxb : x≤b) (t : ℝ) :
    ‖kernelJet T Δ k x t‖≤(C*Real.exp b*b^(5/4:ℝ)*(2+b)^k/a^k)*paired T (2*Δ) (k+4) t := by
  have hxp : 0<x := ha.trans_le hx
  have hbp : 0<b := hxp.trans_le hxb
  have htail := paired_nonneg T (2*Δ) (k+4) t
  have hp := hC T Δ hΔ x hxp t
  have hb : a^k*‖kernelJet T Δ k x t‖≤C*Real.exp b*b^(5/4:ℝ)*(2+b)^k*paired T (2*Δ) (k+4) t := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hx k) (norm_nonneg _)).trans
    apply hp.trans
    gcongr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  linarith [hb]

lemma integrable_kernelJet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Integrable (kernelJet T Δ k x) := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound k
  exact ((ShortRootIContour.integrable_tail hΔ hT (k+4)).const_mul
    (C*Real.exp x*x^(5/4:ℝ)*(2+x)^k/x^k)).mono'
    (continuous_kernelJet hΔ T k hx).aestronglyMeasurable
    (Eventually.of_forall (local_bound k hC.le hb hΔ hx le_rfl le_rfl))

lemma hasDerivAt_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) (t : ℝ) :
    HasDerivAt (fun y => kernelJet T Δ k y t) (kernelJet T Δ (k+1) x t) x :=
  (hasDerivAt_iteratedDeriv (BesselISmooth.contDiffOn_besseli (by norm_num)) k hx).const_mul _

lemma hasDerivAt_jet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (jet T Δ k) (jet T Δ (k+1) x) x := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound (k+1)
  have hn : Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (kernelJet T Δ k y) volume := by
    filter_upwards [hn] with y hy
    exact (continuous_kernelJet hΔ T k (lt_trans (by positivity) hy.1)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ,∀y∈Ioo (x/2) (2*x),‖kernelJet T Δ (k+1) y t‖≤
      (C*Real.exp (2*x)*(2*x)^(5/4:ℝ)*(2+2*x)^(k+1)/(x/2)^(k+1))*paired T (2*Δ) (k+1+4) t :=
    Eventually.of_forall fun t y hy => local_bound (k+1) hC.le hb hΔ (by positivity) hy.1.le hy.2.le t
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_kernelJet hΔ hT k hx) (continuous_kernelJet hΔ T (k+1) hx).aestronglyMeasurable hbound
    ((ShortRootIContour.integrable_tail hΔ hT (k+1+4)).const_mul _)
    (Eventually.of_forall fun t y hy => hasDerivAt_kernelJet T Δ k (lt_trans (by positivity) hy.1) t)).2).const_mul _

lemma jet_zero {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    jet T Δ 0 x=AdmissibleShortSynthesis.seed T Δ x := by
  rw [AdmissibleShortSeedBounds.synthesis_eq_I hΔ hT hx]
  unfold jet HorizontalContourShift.line
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simp only [kernelJet,iteratedDeriv_zero,ShortRootIContour.integrand,←order,point]

lemma iteratedDeriv_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x=jet T Δ k x := by
  have he : AdmissibleShortSynthesis.seed T Δ =ᶠ[𝓝 x] jet T Δ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (jet_zero hΔ hT hy).symm
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (jet T Δ) (fun k x hx => hasDerivAt_jet hΔ hT k hx) k hx

lemma exists_small_derivative_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀x : ℝ,0<x → x≤1 →
      x^k*‖iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x‖≤C*x^(5/4:ℝ) := by
  obtain ⟨A,hA,hb⟩ := exists_kernelJet_bound k
  let M := ∫t : ℝ,paired T (2*Δ) (k+4) t
  have hM : 0≤M := integral_nonneg (paired_nonneg _ _ _)
  refine ⟨(A*Real.exp 1*3^k/Real.pi)*(M+1),by positivity,?_⟩
  intro x hx hx1
  have hbound : ∀ᵐ t : ℝ,‖(x:ℂ)^k*kernelJet T Δ k x t‖≤
      (A*Real.exp 1*x^(5/4:ℝ)*3^k)*paired T (2*Δ) (k+4) t := by
    apply Eventually.of_forall
    intro t
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    have htail := paired_nonneg T (2*Δ) (k+4) t
    apply (hb T Δ hΔ x hx t).trans
    gcongr
    linarith
  have hi := norm_integral_le_of_norm_le
    ((ShortRootIContour.integrable_tail hΔ hT (k+4)).const_mul (A*Real.exp 1*x^(5/4:ℝ)*3^k)) hbound
  rw [integral_const_mul,integral_const_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hi
  rw [iteratedDeriv_seed hΔ hT k hx,jet,norm_mul,norm_div,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have h := mul_le_mul_of_nonneg_left hi (show 0≤1/Real.pi by positivity)
  have h' : x^k*(1/Real.pi*‖∫t : ℝ,kernelJet T Δ k x t‖)≤
      (A*Real.exp 1*3^k/Real.pi)*M*x^(5/4:ℝ) := by
    convert h using 1 <;> first | rfl | (try dsimp [M]) <;> ring
  exact h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : M≤M+1) (by positivity)) (by positivity))

end DirichletWeylBound.ShortRootIJet
