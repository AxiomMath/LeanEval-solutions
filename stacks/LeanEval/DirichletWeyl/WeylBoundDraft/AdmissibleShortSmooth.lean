module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLKernelDerivativeEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmooth
open Complex Set Filter MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open AdmissibleShortRoot KLSpectralEnvelope BesselTransformSmooth BesselMinusSmooth
open scoped Topology ContDiff

lemma memLp_polynomial {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    MemLp (fun t : Positive => (1+|(t:ℝ)|)^n*‖root T Δ (t:ℝ)‖) 2 spectral := by
  have hc : Continuous (fun t : Positive => (1+|(t:ℝ)|)^n*‖root T Δ (t:ℝ)‖) :=
    (by fun_prop : Continuous (fun t : Positive => (1+|(t:ℝ)|)^n)).mul
      ((continuous_real T Δ).comp continuous_subtype_val).norm
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (AdmissibleShortL2.integrable_spectral_moment hΔ hT (n*2)).congr
  filter_upwards [] with t
  rw [Real.norm_eq_abs,sq_abs,mul_pow,←pow_mul]

def moment (T Δ : ℝ) (n : ℕ) (t : Positive) : ℝ :=
  ‖root T Δ (t:ℝ)‖*(1+|(t:ℝ)|)^n*Real.exp (-Real.pi*|(t:ℝ)|/2)

lemma moment_nonneg (T Δ : ℝ) (n : ℕ) (t : Positive) : 0≤moment T Δ n t := by
  unfold moment
  positivity

lemma integrable_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (moment T Δ n) spectral := by
  apply ((memLp_polynomial hΔ hT (n+2)).integrable_mul memLp_dual).congr
  filter_upwards [] with t
  change ((1+|(t:ℝ)|)^(n+2)*‖root T Δ (t:ℝ)‖)*dual t=moment T Δ n t
  unfold moment dual
  rw [pow_add]
  have hp : 1+|(t:ℝ)|≠0 := by positivity
  field_simp

def kernelJet (T Δ : ℝ) (k : ℕ) (x : ℝ) (t : Positive) : ℂ :=
  root T Δ (t:ℝ)*iteratedDeriv k (BesselK.K (I*(t:ℝ))) x

def jet (T Δ : ℝ) (k : ℕ) (x : ℝ) : ℂ := ∫t : Positive,kernelJet T Δ k x t ∂spectral

lemma continuous_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Continuous (kernelJet T Δ k x) :=
  ((continuous_real T Δ).comp continuous_subtype_val).mul
    ((continuous_iteratedDeriv_K_imaginary k hx).comp continuous_subtype_val)

lemma kernelJet_bound (T Δ : ℝ) (k : ℕ) {a x : ℝ} (ha : 0<a) (hx : a≤x) (t : Positive) :
    ‖kernelJet T Δ k x t‖≤kDerivativeConstant a k*moment T Δ (k+1) t := by
  rw [kernelJet,norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_iteratedDeriv_K_imaginary_abs_le t k ha hx)
    (norm_nonneg _)).trans_eq (by unfold moment;ring)

lemma integrable_kernelJet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Integrable (kernelJet T Δ k x) spectral :=
  ((integrable_moment hΔ hT (k+1)).const_mul (kDerivativeConstant x k)).mono'
    (continuous_kernelJet T Δ k hx).aestronglyMeasurable
    (Eventually.of_forall (kernelJet_bound T Δ k hx le_rfl))

lemma hasDerivAt_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) (t : Positive) :
    HasDerivAt (fun y => kernelJet T Δ k y t) (kernelJet T Δ (k+1) x t) x :=
  (hasDerivAt_iteratedDeriv (BesselSmooth.contDiffOn_K _) k hx).const_mul _

lemma hasDerivAt_jet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (jet T Δ k) (jet T Δ (k+1) x) x := by
  have hn : Ioi (x/2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (kernelJet T Δ k y) spectral := by
    filter_upwards [hn] with y hy
    exact (continuous_kernelJet T Δ k (lt_trans (by positivity) hy)).aestronglyMeasurable
  have hb : ∀ᵐ t : Positive ∂spectral,∀y∈Ioi (x/2),‖kernelJet T Δ (k+1) y t‖≤
      kDerivativeConstant (x/2) (k+1)*moment T Δ (k+1+1) t :=
    Eventually.of_forall fun t y hy => kernelJet_bound T Δ (k+1) (by positivity) hy.le t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_kernelJet hΔ hT k hx)
    (continuous_kernelJet T Δ (k+1) hx).aestronglyMeasurable hb
    ((integrable_moment hΔ hT (k+1+1)).const_mul _)
    (Eventually.of_forall fun t y hy => hasDerivAt_kernelJet T Δ k (lt_trans (by positivity) hy) t)).2

lemma jet_zero (T Δ : ℝ) {x : ℝ} (hx : 0<x) : jet T Δ 0 x=AdmissibleShortSynthesis.seed T Δ x := by
  rw [AdmissibleShortSynthesis.seed_eq_raw T Δ ⟨x,hx⟩]
  rfl

lemma iteratedDeriv_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x=jet T Δ k x := by
  have he : AdmissibleShortSynthesis.seed T Δ =ᶠ[𝓝 x] jet T Δ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (jet_zero T Δ hy).symm
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (jet T Δ) (fun k x hx => hasDerivAt_jet hΔ hT k hx) k hx

lemma smooth_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContDiffOn ℝ ∞ (AdmissibleShortSynthesis.seed T Δ) (Ioi 0) := by
  have hf : ContDiffOn ℝ ∞ (jet T Δ 0) (Ioi 0) := by
    rw [contDiffOn_infty]
    intro n
    exact contDiffOn_sequence (jet T Δ) (fun k x hx => hasDerivAt_jet hΔ hT k hx) n 0
  exact hf.congr (fun x hx => (jet_zero T Δ hx).symm)

lemma exists_large_derivative_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀x : ℝ,0<x →
      x^k*‖iteratedDeriv k (AdmissibleShortSynthesis.seed T Δ) x‖≤C*x^(-(1/2:ℝ)) := by
  let A := Real.exp 1*(k.factorial:ℝ)*4^k*Real.sqrt (2*Real.pi)
  let M := ∫t : Positive,moment T Δ (k+1) t ∂spectral
  have hA : 0<A := by dsimp [A];positivity
  have hM : 0≤M := integral_nonneg (moment_nonneg T Δ (k+1))
  refine ⟨A*M+1,by positivity,?_⟩
  intro x hx
  have hi := integrable_kernelJet hΔ hT k hx
  have hb : ∀ᵐ t : Positive ∂spectral,‖(x:ℂ)^k*kernelJet T Δ k x t‖≤
      (A*x^(-(1/2:ℝ)))*moment T Δ (k+1) t := by
    apply Eventually.of_forall
    intro t
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,kernelJet,norm_mul]
    have h := mul_le_mul_of_nonneg_left (KLKernelDerivativeEnvelope.bound t hx k) (norm_nonneg (root T Δ (t:ℝ)))
    dsimp [A,moment]
    nlinarith [h]
  have hb' := norm_integral_le_of_norm_le ((integrable_moment hΔ hT (k+1)).const_mul (A*x^(-(1/2:ℝ)))) hb
  rw [integral_const_mul,integral_const_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hb'
  rw [iteratedDeriv_seed hΔ hT k hx]
  change x^k*‖∫t : Positive,kernelJet T Δ k x t ∂spectral‖≤_
  exact hb'.trans (by dsimp [M];nlinarith [Real.rpow_pos_of_pos hx (-(1/2:ℝ))])

end DirichletWeylBound.AdmissibleShortSmooth
