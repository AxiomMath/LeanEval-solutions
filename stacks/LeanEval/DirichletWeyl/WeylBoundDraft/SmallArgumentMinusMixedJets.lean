module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselISmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallArgumentMinusYJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SmallArgumentMinusMixedJets

open Complex MeasureTheory Set Filter Finset BesselTransformSmooth CoupledPlusMixedJets BesselISmooth
open scoped Topology ContDiff

noncomputable def kernelJet (T : ℝ) (k : ℕ) (x : ℝ) (w : ℂ) : ℂ :=
  iteratedDeriv k (BesselI.besseli (2*w)) x * kernelFactor T w

lemma kernelJet_zero (T x : ℝ) (w : ℂ) :
    kernelJet T 0 x w = (Real.exp |x| : ℂ)*ModifiedIContour.rotatedKernel T x w := by
  rw [kernelJet,iteratedDeriv_zero,← BesselIOrder.exp_mul_dampedI (2*w) x]
  unfold kernelFactor ModifiedIContour.rotatedKernel
  ring

lemma exists_kernelJet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T x : ℝ), 1 ≤ T → 0 < x → ∀ u : ℝ,
      x^k*‖kernelJet T k x (((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I)‖ ≤
        (C*Real.exp |x| *x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)*(1+|u|+x)^k) := by
  obtain ⟨C,hC,hb⟩ := exists_normalization_factor_bound hδ hδ'
  have hD := derivativeConstant_pos k
  refine ⟨derivativeConstant k*2^k*C,mul_pos (mul_pos (derivativeConstant_pos k) (by positivity)) hC,?_⟩
  intro T x hT hx u
  let w : ℂ := ((1/2-δ : ℝ) : ℂ)+(u : ℂ)*I
  have he : 2*w = ((1-2*δ : ℝ) : ℂ)+I*((2*u : ℝ) : ℂ) := by dsimp [w]; push_cast; ring
  have hj := norm_iteratedDeriv_I_strip_le (r := 1-2*δ) ⟨by linarith,by linarith⟩ (2*u) k hx
  rw [← he] at hj
  have hp : (1+|2*u|+x)^k ≤ 2^k*(1+|u|+x)^k := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  change x^k*‖kernelJet T k x w‖ ≤ _
  rw [kernelJet,norm_mul]
  calc
    _ = (x^k*‖iteratedDeriv k (BesselI.besseli (2*w)) x‖)*‖kernelFactor T w‖ := by ring
    _ ≤ (derivativeConstant k*(‖BesselJ.normalization (2*w) x‖*(Real.exp |x| *Real.pi))*(1+|2*u|+x)^k)*‖kernelFactor T w‖ :=
      mul_le_mul_of_nonneg_right hj (norm_nonneg _)
    _ = (derivativeConstant k*Real.exp |x|)*((‖BesselJ.normalization (2*w) x‖*Real.pi)*‖kernelFactor T w‖)*(1+|2*u|+x)^k := by ring
    _ ≤ (derivativeConstant k*Real.exp |x|)*((C*x^(1-2*δ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^(2+2*δ)))*(2^k*(1+|u|+x)^k) := by
      apply mul_le_mul _ hp (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (hb T x hT hx u) (by positivity)
    _ = _ := by ring

lemma continuous_kernelJet {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun u : ℝ => kernelJet T k x (line δ u)) := by
  unfold kernelJet
  simp_rw [order_line]
  apply Continuous.mul ((continuous_iteratedDeriv_I_line (by linarith : 0 ≤ 1-2*δ) k hx).comp (by fun_prop))
  unfold kernelFactor LowPlusBessel.canceledRatio line
  apply Continuous.div_const
  apply Continuous.mul
  · fun_prop
  · apply Continuous.div_const
    apply Continuous.mul
    · apply continuous_iff_continuousAt.mpr
      intro u
      apply ContinuousAt.comp
      · exact (LowPlusBessel.differentiableAt_Gamma_of_re_pos (by simp; linarith)).continuousAt
      · fun_prop
    · apply continuous_iff_continuousAt.mpr
      intro u
      apply ContinuousAt.comp
      · exact (LowPlusBessel.differentiableAt_Gamma_of_re_pos (by simp; linarith)).continuousAt
      · fun_prop

lemma hasDerivAt_kernelJet {δ : ℝ} (hδ' : δ < 1/2) (T : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun x => kernelJet T k x (line δ u)) (kernelJet T (k+1) x (line δ u)) x := by
  apply HasDerivAt.mul_const
  exact hasDerivAt_iteratedDeriv (contDiffOn_besseli (ν := 2*line δ u) (by simp [line]; linarith)) k hx

noncomputable def jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) (k l m : ℕ)
    (T y₁ y₂ x u : ℝ) : ℂ :=
  kernelJet T k x (line δ u)*GL2ComplexWeight.scaledJet χ 1 l (-I*line δ u) y₁ *
    GL2ComplexWeight.scaledJet χ 2 m (-I*line δ u) y₂

noncomputable def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (δ : ℝ) (k l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ := ((Real.pi : ℂ)*I/2)*∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u

lemma continuous_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ) (T : ℝ)
    {δ y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Continuous (jetIntegrand χ δ k l m T y₁ y₂ x) :=
  ((continuous_kernelJet hδ hδ' T k hx).mul (continuous_scaledJet_line χ 1 (by norm_num) l hδ hδ' hy₁)).mul
    (continuous_scaledJet_line χ 2 (by norm_num) m hδ hδ' hy₂)

lemma exists_jetIntegrand_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → ∀ u : ℝ,
      x^k*‖jetIntegrand χ δ k l m T y₁ y₂ x u‖ ≤
        (C*Real.exp |x| *x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound hδ hδ' k
  obtain ⟨C₁,hC₁,hb₁⟩ := CoupledPlusInterior.exists_scaledJet_bound hδ hδ' 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := CoupledPlusInterior.exists_scaledJet_bound hδ hδ' 2 (by norm_num) m
  refine ⟨C*C₁*C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx u
  have hw : (line δ u).re ∈ Set.Icc 0 (1/2-δ) := by simp [line]; linarith
  have hz := CoupledPlusInterior.rotated_mem_closedStrip hw
  rw [jetIntegrand,norm_mul,norm_mul]
  calc
    _ = (x^k*‖kernelJet T k x (line δ u)‖)*‖GL2ComplexWeight.scaledJet χ 1 l (-I*line δ u) y₁‖*
        ‖GL2ComplexWeight.scaledJet χ 2 m (-I*line δ u) y₂‖ := by ring
    _ ≤ ((C*Real.exp |x| *x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u)*C₁*C₂ := by
      apply mul_le_mul _ (hb₂ χ _ hz y₂ hy₂) (norm_nonneg _) (by unfold envelope; positivity)
      exact mul_le_mul (hb T x hT hx u) (hb₁ χ _ hz y₁ hy₁) (norm_nonneg _) (by unfold envelope; positivity)
    _ = _ := by ring

lemma exists_local_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ a b : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (ha : 0 < a) (hb : 0 < b) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ z ∈ Set.Icc a b, ∀ u : ℝ,
      ‖jetIntegrand χ δ k l m T y₁ y₂ z u‖ ≤ g u := by
  obtain ⟨C,hC,hbnd⟩ := exists_jetIntegrand_bound hδ hδ' k l m
  obtain ⟨M,hM,hm⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨fun u => ((C*Real.exp b*b^(1-2*δ)/T^2)/a^k)*envelope T b (2+2*δ) k u,((hm T b hT hb).1).const_mul _,?_⟩
  intro z hz u
  have hz0 : 0 < z := ha.trans_le hz.1
  have hen : envelope T z (2+2*δ) k u ≤ envelope T b (2+2*δ) k u := by
    unfold envelope
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hz.2]) k) (by positivity)
  have h : ‖jetIntegrand χ δ k l m T y₁ y₂ z u‖*a^k ≤
      (C*Real.exp b*b^(1-2*δ)/T^2)*envelope T b (2+2*δ) k u := by
    calc
      _ ≤ z^k*‖jetIntegrand χ δ k l m T y₁ y₂ z u‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hz.1 k) (norm_nonneg _)
      _ ≤ (C*Real.exp |z| *z^(1-2*δ)/T^2)*envelope T z (2+2*δ) k u := hbnd χ T y₁ y₂ z hT hy₁ hy₂ hz0 u
      _ ≤ _ := by
        apply mul_le_mul _ hen (envelope_nonneg hz0.le T _ k u) (by positivity)
        rw [abs_of_pos hz0]
        gcongr
        all_goals linarith [hz.2]
  have hd := (le_div_iff₀ (pow_pos ha k)).mpr h
  refine hd.trans_eq ?_
  ring

lemma integrable_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (jetIntegrand χ δ k l m T y₁ y₂ x) := by
  obtain ⟨g,hg,hb⟩ := exists_local_majorant χ k l m hδ hδ' hT hy₁ hy₂ hx hx
  exact hg.mono' (continuous_jetIntegrand χ k l m T hδ hδ' hy₁ hy₂ hx).aestronglyMeasurable
    (Eventually.of_forall (hb x ⟨le_rfl,le_rfl⟩))

lemma hasDerivAt_jetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ) (T y₁ y₂ : ℝ)
    {δ x : ℝ} (hδ' : δ < 1/2) (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun x => jetIntegrand χ δ k l m T y₁ y₂ x u)
      (jetIntegrand χ δ (k+1) l m T y₁ y₂ x u) x :=
  ((hasDerivAt_kernelJet hδ' T k hx u).mul_const _).mul_const _

lemma hasDerivAt_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    HasDerivAt (fun x => jet χ δ k l m T y₁ y₂ x) (jet χ δ (k+1) l m T y₁ y₂ x) x := by
  have hn : Set.Ioo (x/2) (2*x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨g,hg,hb⟩ := exists_local_majorant χ (k+1) l m hδ hδ' hT hy₁ hy₂ (by positivity : 0 < x/2) (by positivity : 0 < 2*x)
  have hm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (jetIntegrand χ δ k l m T y₁ y₂ z) volume := by
    filter_upwards [hn] with z hz
    exact (continuous_jetIntegrand χ k l m T hδ hδ' hy₁ hy₂ (lt_trans (by positivity) hz.1)).aestronglyMeasurable
  have hb' : ∀ᵐ u : ℝ, ∀ z ∈ Set.Ioo (x/2) (2*x), ‖jetIntegrand χ δ (k+1) l m T y₁ y₂ z u‖ ≤ g u :=
    Eventually.of_forall (fun u z hz => hb z ⟨hz.1.le,hz.2.le⟩ u)
  have hd : ∀ᵐ u : ℝ, ∀ z ∈ Set.Ioo (x/2) (2*x), HasDerivAt
      (fun x => jetIntegrand χ δ k l m T y₁ y₂ x u) (jetIntegrand χ δ (k+1) l m T y₁ y₂ z u) z :=
    Eventually.of_forall (fun u z hz => hasDerivAt_jetIntegrand χ k l m T y₁ y₂ hδ' (lt_trans (by positivity) hz.1) u)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_jetIntegrand χ k l m hδ hδ' hT hy₁ hy₂ hx)
    (continuous_jetIntegrand χ (k+1) l m T hδ hδ' hy₁ hy₂ hx).aestronglyMeasurable hb' hg hd).2).const_mul ((Real.pi : ℂ)*I/2)

lemma jet_zero_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    jet χ δ 0 l m T y₁ y₂ x = (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledMinusDerivative.jet χ T 0 l m x y₁ y₂ := by
  rw [SmallArgumentMinusYJets.normalized_jet_eq_shift χ l m hδ hδ' hT hy₁ hy₂ hx]
  unfold jet VerticalContour.verticalIntegral
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    rw [jetIntegrand,kernelJet_zero]
    unfold SmallArgumentMinus.rotatedJet line
    ring

lemma normalized_iteratedDeriv_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv k (fun x => CoupledMinusDerivative.jet χ T 0 l m x y₁ y₂) x =
      jet χ δ k l m T y₁ y₂ x := by
  have he : (fun z => (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledMinusDerivative.jet χ T 0 l m z y₁ y₂) =ᶠ[𝓝 x]
      (fun z => jet χ δ 0 l m T y₁ y₂ z) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (jet_zero_eq χ l m hδ hδ' hT hy₁ hy₂ hz).symm
  have h := BesselTransformSmooth.iteratedDeriv_sequence (fun k z => jet χ δ k l m T y₁ y₂ z)
    (fun k z hz => hasDerivAt_jet χ k l m hδ hδ' hT hy₁ hy₂ hz) k hx
  rw [← he.iteratedDeriv_eq] at h
  simpa only [iteratedDeriv_const_mul_field] using h

lemma normalized_actual_jet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledMinusDerivative.jet χ T k l m x y₁ y₂ = jet χ δ k l m T y₁ y₂ x := by
  have he := BesselTransformSmooth.iteratedDeriv_sequence
    (fun k z => CoupledMinusDerivative.jet χ T k l m z y₁ y₂)
    (fun k z hz => CoupledMinusDerivative.hasDerivAt_jet_x χ hT k l m hz hy₁ hy₂) k hx
  rw [← he]
  exact normalized_iteratedDeriv_realJet χ k l m hδ hδ' hT hy₁ hy₂ hx

lemma normalized_iteratedDeriv_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
      iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) x =
        jet χ δ k l m T y₁ y₂ x := by
  have he : (fun z => iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ z) y₁) y₂) =ᶠ[𝓝 x]
      (fun z => CoupledMinusDerivative.jet χ T 0 l m z y₁ y₂) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simpa only [iteratedDeriv_zero] using CoupledMinusDerivative.iteratedDeriv_transform_mixed χ hT 0 l m hz hy₁ hy₂
  rw [he.iteratedDeriv_eq]
  exact normalized_iteratedDeriv_realJet χ k l m hδ hδ' hT hy₁ hy₂ hx

lemma exists_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x^k*‖jet χ δ k l m T y₁ y₂ x‖ ≤ C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_jetIntegrand_bound hδ hδ' k l m
  obtain ⟨M,hM,hm⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨(Real.pi/2)*C*M,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0 < T := by linarith
  have hi := integrable_jetIntegrand χ k l m hδ hδ' hT hy₁ hy₂ hx
  obtain ⟨henv,hm⟩ := hm T x hT hx
  have hb' : x^k*‖∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u‖ ≤
      C*M*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
    calc
      _ ≤ x^k*(∫ u : ℝ, ‖jetIntegrand χ δ k l m T y₁ y₂ x u‖) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (pow_nonneg hx.le k)
      _ = ∫ u : ℝ, x^k*‖jetIntegrand χ δ k l m T y₁ y₂ x u‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ u : ℝ, (C*Real.exp |x| *x^(1-2*δ)/T^2)*envelope T x (2+2*δ) k u :=
        integral_mono (hi.norm.const_mul _) (henv.const_mul _) (hb χ T y₁ y₂ x hT hy₁ hy₂ hx)
      _ = (C*Real.exp |x| *x^(1-2*δ)/T^2)*(∫ u : ℝ, envelope T x (2+2*δ) k u) := integral_const_mul _ _
      _ ≤ (C*Real.exp |x| *x^(1-2*δ)/T^2)*(M*T^((2+2*δ)+1)*(T+x)^k) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by
        rw [show (2+2*δ)+1 = (1+2*δ)+2 by ring,Real.rpow_add hT0,Real.rpow_two]
        field_simp
  rw [jet,norm_mul]
  norm_num only [norm_div,norm_mul,norm_ofNat,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,mul_one]
  calc
    _ = (Real.pi/2)*(x^k*‖∫ u : ℝ, jetIntegrand χ δ k l m T y₁ y₂ x u‖) := by ring
    _ ≤ (Real.pi/2)*(C*M*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ)*(T+x)^k) := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = _ := by ring

/-- Full normalized ordinary mixed derivatives of the original coupled minus transform. -/
theorem exists_mixed_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x^k*y₁^l*y₂^m*‖iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) x‖ ≤
          C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound hδ hδ' k l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have he := congrArg norm (normalized_iteratedDeriv_transform χ k l m hδ hδ' hT hy₁ hy₂ hx)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂] at he
  calc
    _ = x^k*‖jet χ δ k l m T y₁ y₂ x‖ := by rw [← he]; ring
    _ ≤ _ := hb χ T y₁ y₂ x hT hy₁ hy₂ hx

lemma hasDerivAt_mixed_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (k l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    HasDerivAt (fun x => iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
      iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) x)
      (iteratedDeriv (k+1) (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) x) x := by
  have hc : (y₁ : ℂ)^l*(y₂ : ℂ)^m ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy₁.ne')) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy₂.ne'))
  have he (j : ℕ) {z : ℝ} (hz : 0 < z) :
      iteratedDeriv j (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) z =
          jet χ δ j l m T y₁ y₂ z/((y₁ : ℂ)^l*(y₂ : ℂ)^m) := by
    apply (eq_div_iff hc).mpr
    rw [mul_comm]
    exact normalized_iteratedDeriv_transform χ j l m hδ hδ' hT hy₁ hy₂ hz
  rw [he (k+1) hx]
  apply ((hasDerivAt_jet χ k l m hδ hδ' hT hy₁ hy₂ hx).div_const _).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with z hz
  exact he k hz

/-- The original ordering of the genuine K spectral mixed derivatives has the same bound. -/
theorem exists_original_mixed_derivative_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      x^k*y₁^l*y₂^m*‖iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ =>
        iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x) y₁) y₂‖ ≤
          C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound hδ hδ' k l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [CoupledMinusDerivative.iteratedDeriv_transform_mixed χ hT k l m hx hy₁ hy₂]
  have he := congrArg norm (normalized_actual_jet_eq χ k l m hδ hδ' hT hy₁ hy₂ hx)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂] at he
  calc
    _ = x^k*‖jet χ δ k l m T y₁ y₂ x‖ := by rw [← he]; ring
    _ ≤ _ := hb χ T y₁ y₂ x hT hy₁ hy₂ hx

/-- On the small-argument range the exponential is a uniform constant. -/
theorem exists_mixed_derivative_small_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x → x ≤ 1 →
      x^k*y₁^l*y₂^m*‖iteratedDeriv k (fun x => iteratedDeriv m (fun y₂ =>
        iteratedDeriv l (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂) x‖ ≤
          C*x^(1-2*δ)*T^(1+2*δ)*(T+x)^k := by
  obtain ⟨C,hC,hb⟩ := exists_mixed_derivative_bound hδ hδ' k l m
  refine ⟨C*Real.exp 1,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx1
  apply (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).trans
  gcongr
  simpa only [abs_of_pos hx] using hx1

end DirichletWeylBound.SmallArgumentMinusMixedJets
