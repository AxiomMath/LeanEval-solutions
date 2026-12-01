module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzGaussianMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzWeightedL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzL2Dominated

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SchwartzGaussianConvergence
open Classical Complex Filter MeasureTheory SchwartzCompactCutoff
open scoped Topology ContDiff

def parameter (n : ℕ) : ℝ := scale n^2
lemma parameter_pos (n : ℕ) : 0<parameter n := sq_pos_of_pos (scale_pos n)

def approx (g : SchwartzMap ℝ ℂ) (n : ℕ) : SchwartzMap ℝ ℂ :=
  SchwartzGaussianMultiplier.smooth (parameter n) (parameter_pos n) g

def profile : SchwartzMap ℝ ℂ := SchwartzGaussianMultiplier.gaussian 1 zero_lt_one

def cut (n : ℕ) (x : ℝ) : ℂ := profile (scale n*x)

lemma cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) := (profile.smooth ⊤).comp (contDiff_const.mul contDiff_id)

lemma approx_apply (g : SchwartzMap ℝ ℂ) (n : ℕ) (x : ℝ) : approx g n x=cut n x*g x := by
  rw [approx,SchwartzGaussianMultiplier.smooth_apply,cut,profile,SchwartzGaussianMultiplier.gaussian_apply]
  congr 3
  unfold parameter
  ring

lemma derivative_cut (k n : ℕ) (x : ℝ) :
    iteratedDeriv k (cut n) x=scale n^k • jet k profile (scale n*x) := by
  change iteratedDeriv k (fun x=>profile (scale n*x)) x=_
  rw [iteratedDeriv_comp_const_smul ((profile.smooth ⊤).of_le (by simp)),jet_apply]

lemma derivative_cut_bound (k n : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (cut n) x‖≤SchwartzMap.seminorm ℂ 0 k profile := by
  rw [derivative_cut,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (scale_pos n).le k)]
  have hk : ‖jet k profile (scale n*x)‖≤SchwartzMap.seminorm ℂ 0 k profile := by
    simpa only [jet_apply,pow_zero,one_mul] using SchwartzMap.le_seminorm' ℂ 0 k profile (scale n*x)
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (scale_pos n).le (scale_le_one n)) (norm_nonneg _)).trans (by simpa only [one_mul] using hk)

lemma tendsto_scale : Tendsto scale atTop (𝓝 (0:ℝ)) := by
  change Tendsto (fun n : ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 (0:ℝ))
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

lemma profile_zero : profile 0=1 := by rw [profile,SchwartzGaussianMultiplier.gaussian_apply];simp

lemma tendsto_derivative_cut (k : ℕ) (x : ℝ) :
    Tendsto (fun n : ℕ=>iteratedDeriv k (cut n) x) atTop (𝓝 (if k=0 then (1:ℂ) else 0)) := by
  have hx : Tendsto (fun n : ℕ=>scale n*x) atTop (𝓝 (0:ℝ)) := by simpa using tendsto_scale.mul_const x
  have hd := (tendsto_scale.pow k).smul ((jet k profile).continuous.continuousAt.tendsto.comp hx)
  simp_rw [derivative_cut]
  cases k with
  | zero => simpa only [Function.comp_def,pow_zero,one_smul,jet,profile_zero,ite_true] using hd
  | succ k => simpa only [Function.comp_def,zero_pow (Nat.succ_ne_zero k),zero_smul,Nat.succ_ne_zero,ite_false] using hd

lemma exists_majorant (k : ℕ) (g : SchwartzMap ℝ ℂ) : ∃ A : ℝ→ℝ,
    MemLp A 2 volume ∧ ∀ n x, ‖jet k (approx g n) x‖≤A x := by
  refine ⟨fun x=>∑ i ∈ Finset.range (k+1),(k.choose i:ℝ)*SchwartzMap.seminorm ℂ 0 i profile*‖jet (k-i) g x‖,?_,?_⟩
  · exact memLp_finsetSum _ (fun i _=>((jet (k-i) g).memLp 2 volume).norm.const_mul _)
  · intro n x
    rw [jet_apply]
    rw [show (approx g n : ℝ→ℂ)=fun x=>cut n x*g x from funext (approx_apply g n)]
    have h := norm_iteratedFDeriv_mul_le (cut_smooth n) (g.smooth ⊤) x (n:=k) (by simp)
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
    apply h.trans
    apply Finset.sum_le_sum
    intro i hi
    rw [jet_apply]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (derivative_cut_bound i n x) (Nat.cast_nonneg _)) (norm_nonneg _)

lemma tendsto_jet_pointwise (k : ℕ) (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    Tendsto (fun n : ℕ=>jet k (approx g n) x) atTop (𝓝 (jet k g x)) := by
  have h := tendsto_finsetSum (Finset.range (k+1)) (fun i hi=>
    ((tendsto_derivative_cut i x).const_mul (k.choose i:ℂ)).mul_const (iteratedDeriv (k-i) g x))
  have he (n : ℕ) : jet k (approx g n) x=
      ∑ i ∈ Finset.range (k+1),(k.choose i:ℂ)*iteratedDeriv i (cut n) x*iteratedDeriv (k-i) g x := by
    rw [jet_apply,show (approx g n : ℝ→ℂ)=fun x=>cut n x*g x from funext (approx_apply g n)]
    exact iteratedDeriv_fun_mul ((cut_smooth n).of_le (by simp)).contDiffAt ((g.smooth ⊤).of_le (by simp)).contDiffAt
  simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul] at h
  simpa only [←he,Finset.sum_ite_eq',Finset.mem_range,Nat.zero_lt_succ,ite_true,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,jet_apply] using h

lemma tendsto_jet (k : ℕ) (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n : ℕ=>(jet k (approx g n)).toLp 2 volume) atTop (𝓝 ((jet k g).toLp 2 volume)) := by
  obtain ⟨A,hA,hb⟩ := exists_majorant k g
  exact SchwartzL2Dominated.tendsto_toLp _ _ A hA hb (tendsto_jet_pointwise k g)

/-- Gaussian physical regularization converges in the genuine weighted Fourier L2 norm. -/
lemma tendsto_weighted (g : SchwartzMap ℝ ℂ) :
    Tendsto (fun n : ℕ=>SchwartzWeightedL2.value (approx g n)) atTop (𝓝 (SchwartzWeightedL2.value g)) := by
  have h0 := ((tendsto_jet 0 g).sub (tendsto_const_nhds (x:=g.toLp 2 volume))).norm.pow 2
  have h8 := ((tendsto_jet 8 g).sub (tendsto_const_nhds (x:=(jet 8 g).toLp 2 volume))).norm.pow 2
  simp only [jet,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h0
  simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h8
  have hb := (h0.add h8).const_mul ((2:ℝ)^16*(2*Real.pi))
  simp only [zero_add,mul_zero] at hb
  have hn : Tendsto (fun n : ℕ=>‖SchwartzWeightedL2.value (approx g n-g)‖^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n=>sq_nonneg _) _ hb
    intro n
    rw [SchwartzWeightedL2.norm_value_sq]
    simpa only [SchwartzWeightedL2.jet_sub,SchwartzWeightedL2.toLp_sub] using SchwartzAngularEnergy.energy_le (approx g n-g)
  have he (n : ℕ) : SchwartzWeightedL2.value (approx g n-g)=
      SchwartzWeightedL2.value (approx g n)-SchwartzWeightedL2.value g :=
    SchwartzWeightedL2.linear.map_sub (approx g n) g
  simp_rw [he] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hn.sqrt

end DirichletWeylBound.SchwartzGaussianConvergence
