module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallArgumentMinusMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledSmallMinusJets

open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open RescaledMinusJets RescaledPlusJets SmallArgumentMinusMixedJets
open CoupledPlusMixedJets (line envelope exists_envelope_moment continuous_scaledJet_line)
open scoped Topology ContDiff

/-- Actual fixed-box minus kernel; both GL2 factors remain inside the spectral transform. -/
def unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ) * CoupledMinusDecay.transform χ T (Y₁*u 0) (Y₂*(u 1*u 2))
    (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))

def extendedKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ) * CoupledMinusDecay.transform χ T (Y₁*first u) (Y₂*second u) (X*bessel u)

theorem unitKernel_eq_extended {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) :
    unitKernel χ T Y₁ Y₂ X = extendedKernel χ T Y₁ Y₂ X := by
  funext u
  by_cases hu : DyadicRescale.profile u = 0
  · simp [unitKernel,extendedKernel,hu]
  · simp only [unitKernel,extendedKernel,first,second,bessel,coord_eq hu]
    congr 2
    ring

lemma contDiffOn_spectral {δ : ℝ} (hδ' : δ < 1/2) (T t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => kernelJet T 0 x (line δ t)) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  exact BesselTransformSmooth.contDiffOn_sequence (fun k x => kernelJet T k x (line δ t))
    (fun k _ hx => hasDerivAt_kernelJet hδ' T k hx t) n 0

lemma iteratedDeriv_spectral {δ : ℝ} (hδ' : δ < 1/2) (T t : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun x => kernelJet T 0 x (line δ t)) x = kernelJet T k x (line δ t) :=
  BesselTransformSmooth.iteratedDeriv_sequence (fun k x => kernelJet T k x (line δ t))
    (fun k _ hx => hasDerivAt_kernelJet hδ' T k hx t) k hx

lemma contDiffOn_rescaled_spectral {δ X : ℝ} (hδ' : δ < 1/2) (T t : ℝ) (hX : 0 < X) :
    ContDiffOn ℝ ∞ (fun z : ℝ => kernelJet T 0 (X*z) (line δ t)) (Ioi 0) :=
  (contDiffOn_spectral hδ' T t).comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ hz => mul_pos hX hz)

lemma rescaled_spectral_deriv_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t X z b : ℝ), 1 ≤ T → 0 < X → X < 1 → 1 ≤ z → z ≤ b →
      ‖iteratedFDeriv ℝ i (fun z : ℝ => kernelJet T 0 (X*z) (line δ t)) z‖ ≤
        C*Real.exp b*b^(1-2*δ)*b^i*(1+|t|+X)^i*RescaledPlusJets.spectralEnvelope δ T X t := by
  obtain ⟨C,hC,hb⟩ := exists_kernelJet_bound hδ hδ' i
  refine ⟨C,hC,?_⟩
  intro T t X z b hT hX hXlt hz hzb
  have hz0 : 0 < z := by linarith
  have hb0 : 0 < b := hz0.trans_le hzb
  have hb1 : 1 ≤ b := hz.trans hzb
  have hT0 : 0 < T := by linarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_dilate (contDiffOn_spectral hδ' T t) hX hz0,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hX i),iteratedDeriv_spectral hδ' T t i (mul_pos hX hz0)]
  have hpoly : 1+|t|+X*z ≤ b*(1+|t|+X) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (abs_nonneg t),mul_le_mul_of_nonneg_left hzb hX.le]
  calc
    _ ≤ (X*z)^i*‖kernelJet T i (X*z) (line δ t)‖ := by gcongr; nlinarith
    _ ≤ (C*Real.exp |X*z| *(X*z)^(1-2*δ)/T^2)*(Real.exp (-(t/T)^2)*(1+|t|)^(2+2*δ)*(1+|t|+X*z)^i) := hb T (X*z) hT (mul_pos hX hz0) t
    _ ≤ (C*Real.exp b*(X*b)^(1-2*δ)/T^2)*(Real.exp (-(t/T)^2)*(1+|t|)^(2+2*δ)*(b*(1+|t|+X))^i) := by
      rw [abs_of_pos (mul_pos hX hz0)]
      gcongr
      · nlinarith
      · linarith
    _ = _ := by rw [Real.mul_rpow hX.le hb0.le,mul_pow]; unfold RescaledPlusJets.spectralEnvelope; ring

/-- Composition keeps the additive spectral and spatial scale, including arbitrarily small X. -/
lemma spectral_comp_bound {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hlower : ∀ u, 1 ≤ f u) {b : ℝ} (hb1 : 1 ≤ b)
    (hupper : ∀ u ∈ K, f u ≤ b) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t X : ℝ), 1 ≤ T → 0 < X → X < 1 → ∀ k ≤ n, ∀ u ∈ K,
      ‖iteratedFDeriv ℝ k (fun u => kernelJet T 0 (X*f u) (line δ t)) u‖ ≤
        C*(1+|t|+X)^k*RescaledPlusJets.spectralEnvelope δ T X t := by
  choose C hC hb using (fun i => rescaled_spectral_deriv_bound hδ hδ' i)
  obtain ⟨D,hD,hfD⟩ := compact_jet_bound hK hf n
  let W : ℝ := 1 + ∑ i ∈ Finset.range (n+1), C i
  have hW : 0 < W := by
    have hs := Finset.sum_nonneg (s := Finset.range (n+1)) (f := C) (fun i _ => (hC i).le)
    dsimp [W]; linarith
  have hw (i : ℕ) (hi : i ≤ n) : C i ≤ W := by
    have h := Finset.single_le_sum (f := C) (fun i _ => (hC i).le)
      (show i ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [W]; linarith
  refine ⟨(n.factorial : ℝ)*W*Real.exp b*b^(1-2*δ)*b^n*D^n,by positivity,?_⟩
  intro T t X hT hX hXlt k hk u hu
  have hp : 1 ≤ 1+|t|+X := by linarith [abs_nonneg t]
  have hpos (v : Space) : 0 < f v := lt_of_lt_of_le zero_lt_one (hlower v)
  have he := RescaledPlusJets.spectralEnvelope_nonneg δ T hX.le t
  have h := norm_iteratedFDeriv_comp_le' (f := f)
    (g := fun z : ℝ => kernelJet T 0 (X*z) (line δ t)) (n := k) (N := ∞) (t := Ioi 0)
    (by rintro _ ⟨v,rfl⟩; exact hpos v) isOpen_Ioi.uniqueDiffOn
    (contDiffOn_rescaled_spectral hδ' T t hX) hf (by simp) u
    (C := W*Real.exp b*b^(1-2*δ)*b^n*(1+|t|+X)^k*RescaledPlusJets.spectralEnvelope δ T X t) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos u)]
      exact (hb i T t X (f u) b hT hX hXlt (hlower u) (hupper u hu)).trans (by
        gcongr
        · exact hw i (hi.trans hk)
        · exact hi.trans hk))
    (fun i hi hin => (hfD i (hin.trans hk) u hu).trans (by simpa using (pow_le_pow_right₀ hD hi)))
  apply h.trans
  calc
    _ = ((k.factorial : ℝ)*W*Real.exp b*b^(1-2*δ)*b^n*D^k)*(1+|t|+X)^k*RescaledPlusJets.spectralEnvelope δ T X t := by ring
    _ ≤ _ := by gcongr

/-- The actual spectral integrand in fixed clipped coordinates. -/
def unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (δ T Y₁ Y₂ X t : ℝ) (u : Space) : ℂ :=
  (((Real.pi : ℂ)*I/2)*(DyadicRescale.profile u : ℂ)) *
    (GL2ComplexWeight.weight χ 1 (-I*line δ t) (Y₁*first u) *
      GL2ComplexWeight.weight χ 2 (-I*line δ t) (Y₂*second u) * kernelJet T 0 (X*bessel u) (line δ t))

theorem contDiff_weight_comp {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) {Y : ℝ} (hY : 0 < Y) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ u, 0 < f u) :
    ContDiff ℝ ∞ (fun u => GL2ComplexWeight.weight χ j (-I*line δ t) (Y*f u)) :=
  (contDiffOn_rescaled_weight χ j hj t hδ hδ' hY).comp_contDiff hf hp

theorem contDiff_unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    {Y₁ Y₂ X : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) :
    ContDiff ℝ ∞ (unitIntegrand χ δ T Y₁ Y₂ X t) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile)).mul
    (((contDiff_weight_comp χ 1 (by norm_num) t hδ hδ' hY₁ contDiff_first first_pos).mul
      (contDiff_weight_comp χ 2 (by norm_num) t hδ hδ' hY₂ contDiff_second second_pos)).mul
        ((contDiffOn_rescaled_spectral hδ' T t hX).comp_contDiff contDiff_bessel
          (fun u => lt_of_lt_of_le zero_lt_one (bessel_lower u))))

theorem unitKernel_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q)
    {δ T Y₁ Y₂ X : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (u : Space) :
    unitKernel χ T Y₁ Y₂ X u = ∫ t : ℝ, unitIntegrand χ δ T Y₁ Y₂ X t u := by
  rw [unitKernel_eq_extended,extendedKernel]
  have he := SmallArgumentMinusMixedJets.jet_zero_eq χ 0 0 hδ hδ' hT
    (mul_pos hY₁ (first_pos u)) (mul_pos hY₂ (second_pos u))
    (mul_pos hX (lt_of_lt_of_le zero_lt_one (bessel_lower u)))
  simp only [pow_zero,mul_one,one_mul,CoupledMinusDerivative.jet_zero] at he
  rw [← he,SmallArgumentMinusMixedJets.jet,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [unitIntegrand,SmallArgumentMinusMixedJets.jetIntegrand,GL2ComplexWeight.weight]
    ring

lemma bessel_tsupport_upper {u : Space} (hu : u ∈ tsupport DyadicRescale.profile) :
    bessel u ≤ 12*Real.pi := by
  have hc : IsClosed {u : Space | bessel u ≤ 12*Real.pi} :=
    isClosed_le contDiff_bessel.continuous continuous_const
  apply closure_minimal (t := {u : Space | bessel u ≤ 12*Real.pi}) ?_ hc hu
  intro v hv
  rcases profile_support hv 0 with ⟨h0l,h0u⟩
  rcases profile_support hv 1 with ⟨h1l,h1u⟩
  rcases profile_support hv 2 with ⟨h2l,h2u⟩
  have hp0 : 0 ≤ v 0*v 1*v 2 := by positivity
  have hp : v 0*v 1*v 2 ≤ (2:ℝ)*2*2 := by gcongr
  have hs := Real.sq_sqrt hp0
  have hr : Real.sqrt (v 0*v 1*v 2) ≤ 3 := by nlinarith [Real.sqrt_nonneg (v 0*v 1*v 2)]
  change bessel v ≤ _
  simp only [bessel,coord_eq hv]
  nlinarith [Real.pi_pos]

/-- Uniform Fréchet bounds for the actual spectral integrand on the compact support. -/
theorem unitIntegrand_compact_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → X < 1 → ∀ k ≤ n, ∀ u ∈ tsupport DyadicRescale.profile,
      ‖iteratedFDeriv ℝ k (unitIntegrand χ δ T Y₁ Y₂ X t) u‖ ≤
        C * (1+|t|+X)^k * RescaledPlusJets.spectralEnvelope δ T X t := by
  have hK : IsCompact (tsupport DyadicRescale.profile) := DyadicRescale.compact_profile
  have hφ : ContDiff ℝ ∞ (fun u => ((Real.pi : ℂ)*I/2)*(DyadicRescale.profile u : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile)
  obtain ⟨C₀,hC₀,hφB⟩ := compact_jet_bound hK hφ n
  obtain ⟨C₁,hC₁,hW₁⟩ := weight_comp_bound hK contDiff_first first_pos (by norm_num : (0:ℝ)<1/4)
    (fun u _ => coord_lower 0 u) hδ hδ' 1 (by norm_num) n
  have hsecond (u : Space) : (1/16:ℝ) ≤ second u := by
    have h1 := (coord_pos 1 u).le
    unfold second
    calc
      _ = (1/4:ℝ)*(1/4) := by norm_num
      _ ≤ _ := by gcongr <;> exact coord_lower _ u
  obtain ⟨C₂,hC₂,hW₂⟩ := weight_comp_bound hK contDiff_second second_pos (by norm_num : (0:ℝ)<1/16)
    (fun u _ => hsecond u) hδ hδ' 2 (by norm_num) n
  obtain ⟨C₃,hC₃,hS⟩ := spectral_comp_bound hK contDiff_bessel bessel_lower (b := 12*Real.pi)
    (by nlinarith [Real.pi_gt_three]) (fun u hu => bessel_tsupport_upper hu) hδ hδ' n
  let P : ℝ := 2^n*C₁*C₂
  let Q : ℝ := 2^n*P*C₃
  refine ⟨2^n*C₀*Q,by dsimp [P,Q]; positivity,?_⟩
  intro q χ T t Y₁ Y₂ X hT hY₁ hY₂ hX hXlt k hk u hu
  have hX0 : 0 < X := hX
  have hp : 1 ≤ 1+|t|+X := by linarith [abs_nonneg t]
  have he := RescaledPlusJets.spectralEnvelope_nonneg δ T hX.le t
  have h1 := contDiff_weight_comp χ 1 (by norm_num) t hδ hδ' hY₁ contDiff_first first_pos
  have h2 := contDiff_weight_comp χ 2 (by norm_num) t hδ hδ' hY₂ contDiff_second second_pos
  have h3 := (contDiffOn_rescaled_spectral hδ' T t hX0).comp_contDiff contDiff_bessel
    (fun u => lt_of_lt_of_le zero_lt_one (bessel_lower u))
  have hpair (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2ComplexWeight.weight χ 1 (-I*line δ t) (Y₁*first u)*
        GL2ComplexWeight.weight χ 2 (-I*line δ t) (Y₂*second u)) u‖ ≤ P := by
    have h := mul_jet_bound h1 h2 l u hC₁.le hC₂.le (p := 1) (e := 1) le_rfl zero_le_one
      (fun i hi => hW₁ q χ t Y₁ hY₁ i (hi.trans hl) u hu)
      (fun i hi => by simpa using hW₂ q χ t Y₂ hY₂ i (hi.trans hl) u hu)
    simp only [one_pow,mul_one] at h
    exact h.trans (by dsimp [P]; gcongr; norm_num)
  have hamp (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2ComplexWeight.weight χ 1 (-I*line δ t) (Y₁*first u)*
        GL2ComplexWeight.weight χ 2 (-I*line δ t) (Y₂*second u)*kernelJet T 0 (X*bessel u) (line δ t)) u‖ ≤
          Q*(1+|t|+X)^l*RescaledPlusJets.spectralEnvelope δ T X t := by
    have h := mul_jet_bound (h1.mul h2) h3 l u (by dsimp [P]; positivity) hC₃.le hp he
      (fun i hi => hpair i (hi.trans hl))
      (fun i hi => hS T t X hT hX hXlt i (hi.trans hl) u hu)
    exact h.trans (by dsimp [Q]; gcongr; norm_num)
  have h := mul_jet_bound hφ ((h1.mul h2).mul h3) k u (by linarith) (by dsimp [Q,P]; positivity) hp he
    (fun i hi => hφB i (hi.trans hk) u hu) (fun i hi => hamp i (hi.trans hk))
  exact h.trans (by gcongr; norm_num)

theorem unitIntegrand_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (δ T Y₁ Y₂ X t : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (unitIntegrand χ δ T Y₁ Y₂ X t) u = 0 := by
  have hs : Function.support (unitIntegrand χ δ T Y₁ Y₂ X t) ⊆ tsupport DyadicRescale.profile := by
    intro v hv
    apply subset_closure
    intro h0
    exact hv (by simp [unitIntegrand,h0])
  have ht : tsupport (unitIntegrand χ δ T Y₁ Y₂ X t) ⊆ tsupport DyadicRescale.profile :=
    closure_minimal hs isClosed_closure
  by_contra hn
  exact hu (ht (support_iteratedFDeriv_subset k hn))

/-- The cutoff extends the compact Fréchet bound to every point of Euclidean space. -/
theorem unitIntegrand_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → X < 1 → ∀ u : Space,
      ‖iteratedFDeriv ℝ k (unitIntegrand χ δ T Y₁ Y₂ X t) u‖ ≤
        C * (1+|t|+X)^k * RescaledPlusJets.spectralEnvelope δ T X t := by
  obtain ⟨C,hC,hb⟩ := unitIntegrand_compact_bound hδ hδ' k
  refine ⟨C,hC,?_⟩
  intro q χ T t Y₁ Y₂ X hT hY₁ hY₂ hX hXlt u
  by_cases hu : u ∈ tsupport DyadicRescale.profile
  · exact hb q χ T t Y₁ Y₂ X hT hY₁ hY₂ hX hXlt k le_rfl u hu
  · rw [unitIntegrand_deriv_zero χ δ T Y₁ Y₂ X t k hu,norm_zero]
    exact mul_nonneg (by positivity) (RescaledPlusJets.spectralEnvelope_nonneg δ T hX.le t)

theorem measurable_unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ)
    {δ Y₁ Y₂ X : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (u : Space) :
    Measurable (fun t => unitIntegrand χ δ T Y₁ Y₂ X t u) := by
  have hb : 0 < X*bessel u := mul_pos hX (lt_of_lt_of_le zero_lt_one (bessel_lower u))
  exact (continuous_const.mul (((continuous_scaledJet_line χ 1 (by norm_num) 0 hδ hδ'
    (mul_pos hY₁ (first_pos u))).mul (continuous_scaledJet_line χ 2 (by norm_num) 0 hδ hδ'
      (mul_pos hY₂ (second_pos u)))).mul (continuous_kernelJet hδ hδ' T 0 hb))).measurable

theorem unitIntegrand_dominated {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (hXlt : X < 1) :
    DominatedJets (unitIntegrand χ δ T Y₁ Y₂ X) := by
  have hm (k : ℕ) (u : Space) : AEStronglyMeasurable
      (fun t => iteratedFDeriv ℝ k (unitIntegrand χ δ T Y₁ Y₂ X t) u) :=
    (stronglyMeasurable_iteratedFDeriv _
      (fun u => (measurable_unitIntegrand χ T hδ hδ' hY₁ hY₂ hX u).stronglyMeasurable)
      (fun t => contDiff_unitIntegrand χ T t hδ hδ' hY₁ hY₂ hX) k u).aestronglyMeasurable
  refine ⟨hm,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := unitIntegrand_bound hδ hδ' k
  obtain ⟨M,hM,hint⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨fun t => (C*X^(1-2*δ)/T^2)*envelope T X (2+2*δ) k t,
    ((hint T X hT hX).1).const_mul _,?_⟩
  intro t u
  apply (hb q χ T t Y₁ Y₂ X hT hY₁ hY₂ hX hXlt u).trans_eq
  rw [mul_assoc,envelope_eq]
  ring

theorem contDiff_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (hXlt : X < 1) :
    ContDiff ℝ ∞ (unitKernel χ T Y₁ Y₂ X) := by
  have hδ : (0 : ℝ) < 1/4 := by norm_num
  have hδ' : (1/4 : ℝ) < 1/2 := by norm_num
  have hJ := unitIntegrand_dominated χ hδ hδ' hT hY₁ hY₂ hX hXlt
  have he : unitKernel χ T Y₁ Y₂ X = fun u => ∫ t : ℝ, unitIntegrand χ (1/4) T Y₁ Y₂ X t u :=
    funext (unitKernel_eq_integral χ hδ hδ' hT hY₁ hY₂ hX)
  rw [he]
  exact (hasFTaylorSeries_integral_of_dominated_jets _
    (fun t => contDiff_unitIntegrand χ T t hδ hδ' hY₁ hY₂ hX) hJ.1 hJ.2).contDiff

/-- These are actual joint Frechet derivatives of the original coupled transform. -/
theorem iteratedFDeriv_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (hXlt : X < 1)
    (k : ℕ) (u : Space) :
    iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u =
      ∫ t : ℝ, iteratedFDeriv ℝ k (unitIntegrand χ δ T Y₁ Y₂ X t) u := by
  have he : unitKernel χ T Y₁ Y₂ X = fun u => ∫ t : ℝ, unitIntegrand χ δ T Y₁ Y₂ X t u :=
    funext (unitKernel_eq_integral χ hδ hδ' hT hY₁ hY₂ hX)
  rw [he]
  exact iteratedFDeriv_integral_of_dominated_jets _
    (fun t => contDiff_unitIntegrand χ T t hδ hδ' hY₁ hY₂ hX)
    (unitIntegrand_dominated χ hδ hδ' hT hY₁ hY₂ hX hXlt) k u

/-- Uniform all-order spatial jets, for 0<X<1 and every fixed interior shift. -/
theorem exists_unitKernel_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → X < 1 → ∀ u : Space,
      ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖ ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k := by
  obtain ⟨C,hC,hb⟩ := unitIntegrand_bound hδ hδ' k
  obtain ⟨M,hM,hint⟩ := exists_envelope_moment (p := 2+2*δ) (by linarith) (by linarith) k
  refine ⟨C*M,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX hXlt u
  have hT0 : 0 < T := by linarith
  rw [iteratedFDeriv_unitKernel χ hδ hδ' hT hY₁ hY₂ hX hXlt]
  have hi := norm_integral_le_of_norm_le (((hint T X hT hX).1).const_mul (C*X^(1-2*δ)/T^2))
    (Eventually.of_forall (fun t => (hb q χ T t Y₁ Y₂ X hT hY₁ hY₂ hX hXlt u).trans_eq (by
      rw [mul_assoc,envelope_eq]; ring)))
  rw [integral_const_mul] at hi
  calc
    _ ≤ (C*X^(1-2*δ)/T^2)*(M*T^((2+2*δ)+1)*(T+X)^k) :=
      hi.trans (mul_le_mul_of_nonneg_left (hint T X hT hX).2 (by positivity))
    _ = _ := by
      rw [show (2+2*δ)+1 = (1+2*δ)+2 by ring,Real.rpow_add hT0,Real.rpow_two]
      field_simp

theorem support_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) :
    Function.support (unitKernel χ T Y₁ Y₂ X) ⊆ Function.support DyadicRescale.profile := by
  intro u hu h0
  exact hu (by simp [unitKernel,h0])

theorem tsupport_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) :
    tsupport (unitKernel χ T Y₁ Y₂ X) ⊆ tsupport DyadicRescale.profile :=
  closure_mono (support_unitKernel χ T Y₁ Y₂ X)

theorem compact_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) :
    HasCompactSupport (unitKernel χ T Y₁ Y₂ X) :=
  HasCompactSupport.of_support_subset_isCompact DyadicRescale.compact_profile
    ((support_unitKernel χ T Y₁ Y₂ X).trans subset_closure)

def unitSchwartz {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (hXlt : X < 1) : SchwartzMap Space ℂ :=
  (compact_unitKernel χ T Y₁ Y₂ X).toSchwartzMap (contDiff_unitKernel χ hT hY₁ hY₂ hX hXlt)

theorem unitKernel_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u = 0 := by
  by_contra hn
  exact hu (tsupport_unitKernel χ T Y₁ Y₂ X (support_iteratedFDeriv_subset k hn))

end DirichletWeylBound.RescaledSmallMinusJets
