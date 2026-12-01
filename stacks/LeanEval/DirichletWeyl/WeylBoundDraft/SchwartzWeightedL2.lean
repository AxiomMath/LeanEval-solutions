module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzAngularEnergy
import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCompactGraph
import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SchwartzWeightedL2
open Complex MeasureTheory SchwartzAngularEnergy SchwartzCompactCutoff Filter
open scoped FourierTransform Topology
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

def weight (t : ℝ) : ℝ := (1+|t|)^8

def function (g : SchwartzMap ℝ ℂ) (t : ℝ) : ℂ := (weight t:ℂ)*transform g t

lemma norm_function_sq (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    ‖function g t‖^2=(1+|t|)^16*‖transform g t‖^2 := by
  rw [function,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤weight t by unfold weight; positivity),weight,mul_pow,←pow_mul]

lemma memLp (g : SchwartzMap ℝ ℂ) : MemLp (function g) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold function weight transform; fun_prop)).mpr
  simpa only [norm_function_sq] using integrable_weighted g

def value (g : SchwartzMap ℝ ℂ) : H := (memLp g).toLp (function g)

lemma value_ae (g : SchwartzMap ℝ ℂ) : (value g : ℝ→ℂ)=ᵐ[volume] function g := (memLp g).coeFn_toLp

lemma norm_value_sq (g : SchwartzMap ℝ ℂ) : ‖value g‖^2=energy g := by
  rw [←L2MassControl.integral_sq_norm]
  apply integral_congr_ae
  filter_upwards [value_ae g] with t ht
  rw [ht,norm_function_sq]

lemma function_add (g h : SchwartzMap ℝ ℂ) : function (g+h)=function g+function h := by
  funext t
  have he := (SchwartzMap.fourierTransformCLM ℂ).map_add g h
  change 𝓕 (g+h)=𝓕 g+𝓕 h at he
  simp only [function,transform,he,add_apply,Pi.add_apply,mul_add]

lemma function_smul (c : ℂ) (g : SchwartzMap ℝ ℂ) : function (c•g)=c•function g := by
  funext t
  have he := (SchwartzMap.fourierTransformCLM ℂ).map_smul c g
  change 𝓕 (c•g)=c•𝓕 g at he
  simp only [function,transform,he,smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The genuine weighted angular transform as a linear map into actual Lebesgue L2. -/
def linear : SchwartzMap ℝ ℂ→ₗ[ℂ] H where
  toFun := value
  map_add' g h := by
    apply Lp.ext
    filter_upwards [value_ae (g+h),value_ae g,value_ae h,Lp.coeFn_add (value g) (value h)] with t hgh hg hh hs
    rw [hgh,hs,Pi.add_apply,hg,hh,function_add,Pi.add_apply]
  map_smul' c g := by
    change value (c•g)=c•value g
    apply Lp.ext
    filter_upwards [value_ae (c•g),value_ae g,Lp.coeFn_smul c (value g)] with t hcg hg hs
    rw [hcg,hs,Pi.smul_apply,hg,function_smul,Pi.smul_apply]

lemma jet_sub (k : ℕ) (g h : SchwartzMap ℝ ℂ) : jet k (g-h)=jet k g-jet k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change FourierLogLaplacian.D (jet k (g-h))=_
    rw [ih]
    exact map_sub (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap ℝ ℂ) (1:ℝ)) (jet k g) (jet k h)

lemma toLp_sub (g h : SchwartzMap ℝ ℂ) : (g-h).toLp 2 volume=g.toLp 2 volume-h.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub g h

/-- The actual compact cutoff converges in the weighted Fourier L2 norm needed by the matrix Gram. -/
lemma tendsto_approx (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n=>value (approx g n).val) atTop (𝓝 (value g)) := by
  have h0 := ((SchwartzCompactGraph.tendsto_function g).sub (tendsto_const_nhds (x:=g.toLp 2 volume))).norm.pow 2
  have h8 := ((SchwartzCompactGraph.tendsto_jet 8 g).sub (tendsto_const_nhds (x:=(jet 8 g).toLp 2 volume))).norm.pow 2
  simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h0 h8
  have hb := (h0.add h8).const_mul ((2:ℝ)^16*(2*Real.pi))
  simp only [zero_add,mul_zero] at hb
  have hn : Tendsto (fun n=>‖value ((approx g n).val-g)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>sq_nonneg _) _ hb
    intro n
    rw [norm_value_sq]
    simpa only [jet_sub,toLp_sub] using energy_le ((approx g n).val-g)
  have he (n : ℕ) : value ((approx g n).val-g)=value (approx g n).val-value g :=
    linear.map_sub (approx g n).val g
  simp_rw [he] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hn.sqrt

end DirichletWeylBound.SchwartzWeightedL2
