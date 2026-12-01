module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortSmooth
open Complex Set Filter MeasureTheory PositiveWeightedL2Core KLHilbertMeasures
open KLSpectralEnvelope BesselTransformSmooth BesselMinusSmooth
open scoped Topology ContDiff

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

include hj hξ in
lemma memLp_polynomial {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    MemLp (fun t : Positive => (1+|(t:ℝ)|)^n*‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)‖) 2 spectral := AFEWeightedShortPacket.memLp_polynomial hΔ hT χ j hj hξ n

def moment (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) (n : ℕ) (t : Positive) : ℝ :=
  ‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)‖*(1+|(t:ℝ)|)^n*Real.exp (-Real.pi*|(t:ℝ)|/2)

include hj hξ in
lemma moment_nonneg (T Δ : ℝ) (n : ℕ) (t : Positive) : 0≤moment T Δ χ j ξ n t := by
  unfold moment
  positivity

include hj hξ in
lemma integrable_moment {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (n : ℕ) :
    Integrable (moment T Δ χ j ξ n) spectral := by
  apply ((memLp_polynomial χ j hj ξ hξ hΔ hT (n+2)).integrable_mul memLp_dual).congr
  filter_upwards [] with t
  change ((1+|(t:ℝ)|)^(n+2)*‖AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)‖)*dual t=moment T Δ χ j ξ n t
  unfold moment dual
  rw [pow_add]
  have hp : 1+|(t:ℝ)|≠0 := by positivity
  field_simp

def kernelJet (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) (k : ℕ) (x : ℝ) (t : Positive) : ℂ :=
  AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)*iteratedDeriv k (BesselK.K (I*(t:ℝ))) x

def jet (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) (k : ℕ) (x : ℝ) : ℂ := ∫t : Positive,kernelJet T Δ χ j ξ k x t ∂spectral

include hj hξ in
lemma continuous_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Continuous (kernelJet T Δ χ j ξ k x) :=
  ((AFEWeightedShortPacket.continuous T Δ χ j hj hξ).comp continuous_subtype_val).mul
    ((continuous_iteratedDeriv_K_imaginary k hx).comp continuous_subtype_val)

include hj hξ in
lemma kernelJet_bound (T Δ : ℝ) (k : ℕ) {a x : ℝ} (ha : 0<a) (hx : a≤x) (t : Positive) :
    ‖kernelJet T Δ χ j ξ k x t‖≤kDerivativeConstant a k*moment T Δ χ j ξ (k+1) t := by
  rw [kernelJet,norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_iteratedDeriv_K_imaginary_abs_le t k ha hx)
    (norm_nonneg _)).trans_eq (by unfold moment;ring)

include hj hξ in
lemma integrable_kernelJet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Integrable (kernelJet T Δ χ j ξ k x) spectral :=
  ((integrable_moment χ j hj ξ hξ hΔ hT (k+1)).const_mul (kDerivativeConstant x k)).mono'
    (continuous_kernelJet χ j hj ξ hξ T Δ k hx).aestronglyMeasurable
    (Eventually.of_forall (kernelJet_bound χ j hj ξ hξ T Δ k hx le_rfl))

include hj hξ in
lemma hasDerivAt_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) (t : Positive) :
    HasDerivAt (fun y => kernelJet T Δ χ j ξ k y t) (kernelJet T Δ χ j ξ (k+1) x t) x :=
  (hasDerivAt_iteratedDeriv (BesselSmooth.contDiffOn_K _) k hx).const_mul _

include hj hξ in
lemma hasDerivAt_jet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (jet T Δ χ j ξ k) (jet T Δ χ j ξ (k+1) x) x := by
  have hn : Ioi (x/2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (kernelJet T Δ χ j ξ k y) spectral := by
    filter_upwards [hn] with y hy
    exact (continuous_kernelJet χ j hj ξ hξ T Δ k (lt_trans (by positivity) hy)).aestronglyMeasurable
  have hb : ∀ᵐ t : Positive ∂spectral,∀y∈Ioi (x/2),‖kernelJet T Δ χ j ξ (k+1) y t‖≤
      kDerivativeConstant (x/2) (k+1)*moment T Δ χ j ξ (k+1+1) t :=
    Eventually.of_forall fun t y hy => kernelJet_bound χ j hj ξ hξ T Δ (k+1) (by positivity) hy.le t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_kernelJet χ j hj ξ hξ hΔ hT k hx)
    (continuous_kernelJet χ j hj ξ hξ T Δ (k+1) hx).aestronglyMeasurable hb
    ((integrable_moment χ j hj ξ hξ hΔ hT (k+1+1)).const_mul _)
    (Eventually.of_forall fun t y hy => hasDerivAt_kernelJet χ j hj ξ hξ T Δ k (lt_trans (by positivity) hy) t)).2

include hj hξ in
lemma jet_zero (T Δ : ℝ) {x : ℝ} (hx : 0<x) : jet T Δ χ j ξ 0 x=AFEWeightedShortSynthesis.seed T Δ χ j ξ x := by
  rw [AFEWeightedShortSynthesis.seed_eq_raw T Δ χ j ξ ⟨x,hx⟩]
  rfl

include hj hξ in
lemma iteratedDeriv_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x=jet T Δ χ j ξ k x := by
  have he : AFEWeightedShortSynthesis.seed T Δ χ j ξ =ᶠ[𝓝 x] jet T Δ χ j ξ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (jet_zero χ j hj ξ hξ T Δ hy).symm
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (jet T Δ χ j ξ) (fun k x hx => hasDerivAt_jet χ j hj ξ hξ hΔ hT k hx) k hx

include hj hξ in
lemma smooth_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    ContDiffOn ℝ ∞ (AFEWeightedShortSynthesis.seed T Δ χ j ξ) (Ioi 0) := by
  have hf : ContDiffOn ℝ ∞ (jet T Δ χ j ξ 0) (Ioi 0) := by
    rw [contDiffOn_infty]
    intro n
    exact contDiffOn_sequence (jet T Δ χ j ξ) (fun k x hx => hasDerivAt_jet χ j hj ξ hξ hΔ hT k hx) n 0
  exact hf.congr (fun x hx => (jet_zero χ j hj ξ hξ T Δ hx).symm)

include hj hξ in
lemma exists_large_derivative_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀x : ℝ,0<x →
      x^k*‖iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x‖≤C*x^(-(1/2:ℝ)) := by
  let A := Real.exp 1*(k.factorial:ℝ)*4^k*Real.sqrt (2*Real.pi)
  let M := ∫t : Positive,moment T Δ χ j ξ (k+1) t ∂spectral
  have hA : 0<A := by dsimp [A];positivity
  have hM : 0≤M := integral_nonneg (moment_nonneg χ j hj ξ hξ T Δ (k+1))
  refine ⟨A*M+1,by positivity,?_⟩
  intro x hx
  have hi := integrable_kernelJet χ j hj ξ hξ hΔ hT k hx
  have hb : ∀ᵐ t : Positive ∂spectral,‖(x:ℂ)^k*kernelJet T Δ χ j ξ k x t‖≤
      (A*x^(-(1/2:ℝ)))*moment T Δ χ j ξ (k+1) t := by
    apply Eventually.of_forall
    intro t
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,kernelJet,norm_mul]
    have h := mul_le_mul_of_nonneg_left (KLKernelDerivativeEnvelope.bound t hx k) (norm_nonneg (AFEWeightedShortPacket.packet T Δ χ j ξ (t:ℝ)))
    dsimp [A,moment]
    nlinarith [h]
  have hb' := norm_integral_le_of_norm_le ((integrable_moment χ j hj ξ hξ hΔ hT (k+1)).const_mul (A*x^(-(1/2:ℝ)))) hb
  rw [integral_const_mul,integral_const_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hb'
  rw [iteratedDeriv_seed χ j hj ξ hξ hΔ hT k hx]
  change x^k*‖∫t : Positive,kernelJet T Δ χ j ξ k x t ∂spectral‖≤_
  exact hb'.trans (by dsimp [M];nlinarith [Real.rpow_pos_of_pos hx (-(1/2:ℝ))])

end DirichletWeylBound.AFEWeightedShortSmooth
