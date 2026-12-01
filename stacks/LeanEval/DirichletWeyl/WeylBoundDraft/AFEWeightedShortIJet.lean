module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSeedBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedShortIJet
open Complex Set Filter MeasureTheory CenteredExponentialMoments BesselTransformSmooth
open scoped Topology ContDiff
open ShortRootIJet

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j) (ξ : ℝ) (hξ : 0<ξ)

def kernelJet (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) (k : ℕ) (x t : ℝ) : ℂ :=
  ShortRootIJet.kernelJet T Δ k x t*GL2ComplexWeight.weight χ j (point t) ξ

def jet (T Δ : ℝ) (χ : DirichletCharacter ℂ q) (j : ℕ) (ξ : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (I/Real.pi:ℂ)*∫t : ℝ,kernelJet T Δ χ j ξ k x t

include hj hξ in
lemma continuous_kernelJet {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Continuous (kernelJet T Δ χ j ξ k x) := by
  have hw : Continuous (fun t => GL2ComplexWeight.weight χ j (point t) ξ) :=
    (GL2ExtendedHolomorphy.analytic_weight χ j hj hξ).continuousOn.comp_continuous
      (by unfold point;fun_prop) (fun t => by change |(point t).im|<3/2;rw [point_im];norm_num)
  exact (ShortRootIJet.continuous_kernelJet hΔ T k hx).mul hw

include hj hξ in
lemma exists_kernelJet_bound (k : ℕ) : ∃ C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ →
    ∀x : ℝ,0<x → ∀t : ℝ,x^k*‖kernelJet T Δ χ j ξ k x t‖≤
      C*Real.exp x*x^(5/4:ℝ)*(2+x)^k*paired T (2*Δ) (k+4+2*j) t := by
  obtain ⟨A,hA,hb⟩ := ShortRootIJet.exists_kernelJet_bound k
  obtain ⟨B,hB,hw⟩ := GL2ExtendedWeightBound.exists_scaledJet_bound j hj 0
  refine ⟨A*B*ξ^(-2:ℝ),by positivity,?_⟩
  intro T Δ hΔ x hx t
  have hs : point t∈GL2ExtendedWeightBound.closedStrip := by
    change |(point t).im|≤3/2;rw [point_im];norm_num
  have hweight:=hw χ (point t) hs ξ hξ
  rw [point_re] at hweight
  rw [kernelJet,norm_mul,←mul_assoc]
  calc
    _ ≤ (A*Real.exp x*x^(5/4:ℝ)*(2+x)^k*paired T (2*Δ) (k+4) t)*
        (B*(1+|t|)^(2*j)*ξ^(-2:ℝ)) :=
      mul_le_mul (hb T Δ hΔ x hx t) hweight (norm_nonneg _)
        (by have ht:=paired_nonneg T (2*Δ) (k+4) t;positivity)
    _ = _ := by
      unfold paired packet
      simp only [sub_neg_eq_add,pow_add]
      ring

include hj hξ in
lemma local_bound (k : ℕ) {C : ℝ} (hpos : 0≤C)
    (hC : ∀T Δ : ℝ,1≤Δ → ∀x : ℝ,0<x → ∀t : ℝ,x^k*‖kernelJet T Δ χ j ξ k x t‖≤
      C*Real.exp x*x^(5/4:ℝ)*(2+x)^k*paired T (2*Δ) (k+4+2*j) t)
    {T Δ a b x : ℝ} (hΔ : 1≤Δ) (ha : 0<a) (hx : a≤x) (hxb : x≤b) (t : ℝ) :
    ‖kernelJet T Δ χ j ξ k x t‖≤(C*Real.exp b*b^(5/4:ℝ)*(2+b)^k/a^k)*paired T (2*Δ) (k+4+2*j) t := by
  have hxp : 0<x := ha.trans_le hx
  have hbp : 0<b := hxp.trans_le hxb
  have htail := paired_nonneg T (2*Δ) (k+4+2*j) t
  have hp := hC T Δ hΔ x hxp t
  have hb : a^k*‖kernelJet T Δ χ j ξ k x t‖≤C*Real.exp b*b^(5/4:ℝ)*(2+b)^k*paired T (2*Δ) (k+4+2*j) t := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hx k) (norm_nonneg _)).trans
    apply hp.trans
    gcongr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  linarith [hb]

include hj hξ in
lemma integrable_kernelJet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    Integrable (kernelJet T Δ χ j ξ k x) := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound χ j hj ξ hξ k
  exact ((ShortRootIContour.integrable_tail hΔ hT (k+4+2*j)).const_mul
    (C*Real.exp x*x^(5/4:ℝ)*(2+x)^k/x^k)).mono'
    (continuous_kernelJet χ j hj ξ hξ hΔ T k hx).aestronglyMeasurable
    (Eventually.of_forall (local_bound χ j hj ξ hξ k hC.le hb hΔ hx le_rfl le_rfl))

include hj hξ in
lemma hasDerivAt_kernelJet (T Δ : ℝ) (k : ℕ) {x : ℝ} (hx : 0<x) (t : ℝ) :
    HasDerivAt (fun y => kernelJet T Δ χ j ξ k y t) (kernelJet T Δ χ j ξ (k+1) x t) x :=
  (ShortRootIJet.hasDerivAt_kernelJet T Δ k hx t).mul_const _

include hj hξ in
lemma hasDerivAt_jet {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (jet T Δ χ j ξ k) (jet T Δ χ j ξ (k+1) x) x := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound χ j hj ξ hξ (k+1)
  have hn : Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hm : ∀ᶠ y in 𝓝 x,AEStronglyMeasurable (kernelJet T Δ χ j ξ k y) volume := by
    filter_upwards [hn] with y hy
    exact (continuous_kernelJet χ j hj ξ hξ hΔ T k (lt_trans (by positivity) hy.1)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ,∀y∈Ioo (x/2) (2*x),‖kernelJet T Δ χ j ξ (k+1) y t‖≤
      (C*Real.exp (2*x)*(2*x)^(5/4:ℝ)*(2+2*x)^(k+1)/(x/2)^(k+1))*paired T (2*Δ) (k+1+4+2*j) t :=
    Eventually.of_forall fun t y hy => local_bound χ j hj ξ hξ (k+1) hC.le hb hΔ (by positivity) hy.1.le hy.2.le t
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_kernelJet χ j hj ξ hξ hΔ hT k hx) (continuous_kernelJet χ j hj ξ hξ hΔ T (k+1) hx).aestronglyMeasurable hbound
    ((ShortRootIContour.integrable_tail hΔ hT (k+1+4+2*j)).const_mul _)
    (Eventually.of_forall fun t y hy => hasDerivAt_kernelJet χ j hj ξ hξ T Δ k (lt_trans (by positivity) hy.1) t)).2).const_mul _

include hj hξ in
lemma jet_zero {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    jet T Δ χ j ξ 0 x=AFEWeightedShortSynthesis.seed T Δ χ j ξ x := by
  rw [AFEWeightedShortSeedBounds.synthesis_eq_I χ j hj ξ hξ hΔ hT hx]
  unfold jet HorizontalContourShift.line
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simp only [kernelJet,ShortRootIJet.kernelJet,iteratedDeriv_zero,AFEWeightedShortContour.integrand,
    AFEWeightedShortPacket.complexPacket,←order,point]
  ring

include hj hξ in
lemma iteratedDeriv_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) {x : ℝ} (hx : 0<x) :
    iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x=jet T Δ χ j ξ k x := by
  have he : AFEWeightedShortSynthesis.seed T Δ χ j ξ =ᶠ[𝓝 x] jet T Δ χ j ξ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (jet_zero χ j hj ξ hξ hΔ hT hy).symm
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_sequence (jet T Δ χ j ξ) (fun k x hx => hasDerivAt_jet χ j hj ξ hξ hΔ hT k hx) k hx

include hj hξ in
lemma exists_small_derivative_bound {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (k : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀x : ℝ,0<x → x≤1 →
      x^k*‖iteratedDeriv k (AFEWeightedShortSynthesis.seed T Δ χ j ξ) x‖≤C*x^(5/4:ℝ) := by
  obtain ⟨A,hA,hb⟩ := exists_kernelJet_bound χ j hj ξ hξ k
  let M := ∫t : ℝ,paired T (2*Δ) (k+4+2*j) t
  have hM : 0≤M := integral_nonneg (paired_nonneg _ _ _)
  refine ⟨(A*Real.exp 1*3^k/Real.pi)*(M+1),by positivity,?_⟩
  intro x hx hx1
  have hbound : ∀ᵐ t : ℝ,‖(x:ℂ)^k*kernelJet T Δ χ j ξ k x t‖≤
      (A*Real.exp 1*x^(5/4:ℝ)*3^k)*paired T (2*Δ) (k+4+2*j) t := by
    apply Eventually.of_forall
    intro t
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    have htail := paired_nonneg T (2*Δ) (k+4+2*j) t
    apply (hb T Δ hΔ x hx t).trans
    gcongr
    linarith
  have hi := norm_integral_le_of_norm_le
    ((ShortRootIContour.integrable_tail hΔ hT (k+4+2*j)).const_mul (A*Real.exp 1*x^(5/4:ℝ)*3^k)) hbound
  rw [integral_const_mul,integral_const_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hi
  rw [iteratedDeriv_seed χ j hj ξ hξ hΔ hT k hx,jet,norm_mul,norm_div,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have h := mul_le_mul_of_nonneg_left hi (show 0≤1/Real.pi by positivity)
  have h' : x^k*(1/Real.pi*‖∫t : ℝ,kernelJet T Δ χ j ξ k x t‖)≤
      (A*Real.exp 1*3^k/Real.pi)*M*x^(5/4:ℝ) := by
    calc x^k*(1/Real.pi*‖∫t : ℝ,kernelJet T Δ χ j ξ k x t‖) = 1/Real.pi*(x^k*‖∫t : ℝ,kernelJet T Δ χ j ξ k x t‖) := by ring
      _ ≤ _ := h
      _ = _ := by (try dsimp [M]); ring
  exact h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : M≤M+1) (by positivity)) (by positivity))

end DirichletWeylBound.AFEWeightedShortIJet
