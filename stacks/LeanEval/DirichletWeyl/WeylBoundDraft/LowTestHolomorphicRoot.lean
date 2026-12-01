module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HolomorphicSquareRoot
public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestGammaProduct

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LowTestHolomorphicRoot
open Complex Set LowTestGammaProduct

lemma exists_raw : ∃g : ℂ→ℂ,DifferentiableOn ℂ g strip ∧ (∀z∈strip,g z≠0) ∧
    (∀z,g z^2=product z) :=
  HolomorphicSquareRoot.exists_square_root simplyConnected_strip isOpen_strip holomorphic (fun _ => nonzero)

def raw : ℂ→ℂ := Classical.choose exists_raw
lemma raw_holomorphic : DifferentiableOn ℂ raw strip := (Classical.choose_spec exists_raw).1
lemma raw_nonzero {z : ℂ} (hz : z∈strip) : raw z≠0 := (Classical.choose_spec exists_raw).2.1 z hz
lemma raw_sq (z : ℂ) : raw z^2=product z := (Classical.choose_spec exists_raw).2.2 z

/-- The branch is normalized at zero and set to zero outside the strip. -/
def root (z : ℂ) : ℂ := by
  classical
  exact if z∈strip then raw z/(2*raw 0) else 0
lemma root_eq {z : ℂ} (hz : z∈strip) : root z=raw z/(2*raw 0) := by simp [root,hz]
lemma denominator_nonzero : 2*raw 0≠0 := mul_ne_zero (by norm_num) (raw_nonzero (real_mem 0))
lemma denominator_sq : (2*raw 0)^2=1 := by rw [mul_pow,raw_sq,LowTestGammaProduct.zero]; norm_num
lemma square {z : ℂ} (hz : z∈strip) : root z^2=product z := by
  rw [root_eq hz,div_pow,denominator_sq,div_one,raw_sq]
lemma nonzero {z : ℂ} (hz : z∈strip) : root z≠0 := by
  rw [root_eq hz]
  exact div_ne_zero (raw_nonzero hz) denominator_nonzero
lemma zero : root 0=1/2 := by
  rw [root_eq (show (0:ℂ)∈strip by simpa using real_mem 0)]
  have := raw_nonzero (show (0:ℂ)∈strip by simpa using real_mem 0)
  field_simp
lemma holomorphic : DifferentiableOn ℂ root strip := by
  apply (raw_holomorphic.div_const (2*raw 0)).congr
  intro z hz
  exact root_eq hz
lemma continuousOn : ContinuousOn root strip := holomorphic.continuousOn
lemma even_on {z : ℂ} (hz : z∈strip) : root (-z)=root z := by
  have hc : ContinuousOn (fun z : ℂ => root (-z)) strip :=
    continuousOn.comp (by fun_prop) (fun _ => neg_mem)
  apply HolomorphicSquareRoot.eqOn_of_sq_eq convex_strip.isPreconnected hc continuousOn
    (fun _ => nonzero) (fun w hw => by rw [square (neg_mem hw),square hw,LowTestGammaProduct.even])
    (real_mem 0) (by simp) hz
lemma even (z : ℂ) : root (-z)=root z := by
  by_cases hz : z∈strip
  · exact even_on hz
  · have hn : -z∉strip := fun h => hz (by simpa using neg_mem h)
    simp [root,hz,hn]
lemma continuous_real : Continuous (fun t : ℝ => root (t:ℂ)) :=
  continuousOn.comp_continuous Complex.continuous_ofReal real_mem

lemma positive_ratio (t : ℝ) : 0<(t^2+1/4)/Real.cosh (Real.pi*t) := by positivity
lemma real_eq_sqrt (t : ℝ) : root (t:ℂ)=
    (Real.sqrt ((t^2+1/4)/Real.cosh (Real.pi*t)):ℂ) := by
  have hc : Continuous (fun t : ℝ => (Real.sqrt ((t^2+1/4)/Real.cosh (Real.pi*t)):ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply Real.continuous_sqrt.comp
    exact (by fun_prop : Continuous (fun t : ℝ => t^2+1/4)).div (by fun_prop)
      (fun t => (Real.cosh_pos _).ne')
  have hn (s : ℝ) : (Real.sqrt ((s^2+1/4)/Real.cosh (Real.pi*s)):ℂ)≠0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 (positive_ratio s)).ne'
  have hs (s : ℝ) : root (s:ℂ)^2=(Real.sqrt ((s^2+1/4)/Real.cosh (Real.pi*s)):ℂ)^2 := by
    rw [square (real_mem s),real_eq,←ofReal_pow,Real.sq_sqrt (positive_ratio s).le]
  have h0 : root ((0:ℝ):ℂ)=(Real.sqrt (((0:ℝ)^2+1/4)/Real.cosh (Real.pi*0)):ℂ) := by
    rw [ofReal_zero,zero]
    have h4 : Real.sqrt (4:ℝ)=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num [h4]
  exact HolomorphicSquareRoot.eqOn_of_sq_eq isPreconnected_univ continuous_real.continuousOn
    hc.continuousOn (fun s _ => hn s) (fun s _ => hs s) (mem_univ (0:ℝ)) h0 (mem_univ t)
lemma real_im (t : ℝ) : (root (t:ℂ)).im=0 := by rw [real_eq_sqrt]; rfl
lemma real_re_pos (t : ℝ) : 0<(root (t:ℂ)).re := by rw [real_eq_sqrt,ofReal_re]; exact Real.sqrt_pos.2 (positive_ratio t)
lemma norm_real_sq (t : ℝ) : ‖root (t:ℂ)‖^2=(t^2+1/4)/Real.cosh (Real.pi*t) := by
  rw [real_eq_sqrt,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (positive_ratio t).le]

lemma bounded_on_substrip {σ : ℝ} (hσ : 0≤σ) (hσlt : σ<3/2) :
    ∃B : ℝ,0<B ∧ ∀z : ℂ,|z.im|≤σ→‖root z‖≤B := by
  obtain ⟨C,hC,hb⟩ := LowTestGammaProduct.bounded_on_substrip hσ hσlt
  refine ⟨Real.sqrt C,Real.sqrt_pos.2 hC,?_⟩
  intro z hz
  have hzU : z∈strip := hz.trans_lt hσlt
  have hs : ‖root z‖^2=‖product z‖ := by rw [←norm_pow,square hzU]
  have hsq := Real.sq_sqrt hC.le
  nlinarith [hb z hz,norm_nonneg (root z),Real.sqrt_nonneg C]

end DirichletWeylBound.LowTestHolomorphicRoot
