module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicRescale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDerivative

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RescaledMinusJets

open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open BesselTransformSmooth CoupledMinusDerivative LowMinusDecay
open scoped Topology ContDiff

/-- Actual fixed-box minus kernel; both GL2 factors remain inside the spectral transform. -/
def unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ) * CoupledMinusDecay.transform χ T (Y₁*u 0) (Y₂*(u 1*u 2))
    (4*Real.pi*X*Real.sqrt (u 0*u 1*u 2))

/-- Smooth fixed clipping, equal to the original coordinates on the profile support. -/
def coord (i : Fin 3) (u : Space) : ℝ := positiveClip (1/2) (u i)

def first (u : Space) : ℝ := coord 0 u

def second (u : Space) : ℝ := coord 1 u * coord 2 u

def bessel (u : Space) : ℝ := 4*Real.pi*Real.sqrt (coord 0 u*coord 1 u*coord 2 u)

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (coord i) :=
  (contDiff_positiveClip _).comp (contDiff_coordinate i)

theorem coord_lower (i : Fin 3) (u : Space) : 1/4 ≤ coord i u := by
  convert positiveClip_lower (a := 1/2) (by norm_num) (u i) using 1 <;> norm_num [coord]

theorem coord_pos (i : Fin 3) (u : Space) : 0 < coord i u :=
  lt_of_lt_of_le (by norm_num) (coord_lower i u)

theorem first_pos (u : Space) : 0 < first u := coord_pos 0 u

theorem second_pos (u : Space) : 0 < second u := mul_pos (coord_pos 1 u) (coord_pos 2 u)

theorem bessel_lower (u : Space) : 1 ≤ bessel u := by
  have h0 := (coord_pos 0 u).le
  have h1 := (coord_pos 1 u).le
  have h2 := (coord_pos 2 u).le
  have hp : (1/64 : ℝ) ≤ coord 0 u*coord 1 u*coord 2 u := by
    calc
      _ = (1/4:ℝ)*(1/4)*(1/4) := by norm_num
      _ ≤ _ := by gcongr <;> exact coord_lower _ u
  have hs : (1/8 : ℝ) ≤ Real.sqrt (coord 0 u*coord 1 u*coord 2 u) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hp
  have hpi := Real.pi_gt_three
  unfold bessel
  nlinarith [Real.sqrt_nonneg (coord 0 u*coord 1 u*coord 2 u)]

theorem contDiff_first : ContDiff ℝ ∞ first := contDiff_coord 0

theorem contDiff_second : ContDiff ℝ ∞ second := (contDiff_coord 1).mul (contDiff_coord 2)

theorem contDiff_bessel : ContDiff ℝ ∞ bessel := by
  have hp (u : Space) : 0 < coord 0 u*coord 1 u*coord 2 u :=
    mul_pos (mul_pos (coord_pos 0 u) (coord_pos 1 u)) (coord_pos 2 u)
  exact contDiff_const.mul (((contDiff_coord 0).mul (contDiff_coord 1) |>.mul
    (contDiff_coord 2)).sqrt (fun u => (hp u).ne'))

theorem profile_support {u : Space} (hu : DyadicRescale.profile u ≠ 0) (i : Fin 3) :
    u i ∈ Icc (1/2 : ℝ) 2 := by
  have hv : DyadicPoisson.value DyadicRescale.unitScale u ≠ 0 := (mul_ne_zero_iff.mp hu).1
  have hi := DyadicPoisson.value_support DyadicRescale.unitScale hv i
  fin_cases i <;> simpa [DyadicPoisson.scales,DyadicPoisson.indices,DyadicRescale.unitScale] using hi

theorem coord_eq {u : Space} (hu : DyadicRescale.profile u ≠ 0) (i : Fin 3) : coord i u = u i :=
  positiveClip_eq (by norm_num) (profile_support hu i).1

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

/-- Dilation of actual ordinary derivatives on the positive half-line. -/
theorem iteratedDeriv_dilate {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {a z : ℝ} (ha : 0 < a) (hz : 0 < z) (k : ℕ) :
    iteratedDeriv k (fun z => f (a*z)) z = a^k • iteratedDeriv k f (a*z) := by
  have hd (j : ℕ) (v : ℝ) (hv : 0 < v) :
      HasDerivAt (fun z => a^j • iteratedDeriv j f (a*z))
        (a^(j+1) • iteratedDeriv (j+1) f (a*v)) v := by
    have hi : HasDerivAt (fun z : ℝ => a*z) a v := by
      simpa using (hasDerivAt_id v).const_mul a
    have h := ((hasDerivAt_iteratedDeriv hf j (mul_pos ha hv)).scomp v hi).const_smul (a^j)
    have e : (a ^ (j + 1) • iteratedDeriv (j + 1) f (a * v)) =
        a ^ j • (a • iteratedDeriv (j + 1) f (a * v)) := by
      rw [pow_succ, mul_smul]
    rw [e]
    exact h
  simpa only [pow_zero,one_smul,iteratedDeriv_zero] using
    iteratedDeriv_sequence (fun j z => a^j • iteratedDeriv j f (a*z)) hd k hz

/-- Rescaling a GL2 variable cancels its normalized derivative factor exactly. -/
theorem rescaled_weight_deriv_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (t : ℝ) {Y a z : ℝ} (hY : 0 < Y) (ha : 0 < a) (hz : a ≤ z) :
    ‖iteratedFDeriv ℝ k (fun z : ℝ => GL2AFEWeight.weight χ j t (Y*z)) z‖ ≤
      weightConstant j hj k / a^k := by
  have hz0 := ha.trans_le hz
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_dilate (GL2AFEWeightDerivative.contDiffOn_weight χ j hj t) hY hz0,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hY k)]
  apply (le_div_iff₀ (pow_pos ha k)).mpr
  have hb := normalized_weight_le χ j hj k t (mul_pos hY hz0)
  calc
    _ = (Y*a)^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) (Y*z)‖ := by rw [mul_pow]; ring
    _ ≤ (Y*z)^k * ‖iteratedDeriv k (GL2AFEWeight.weight χ j t) (Y*z)‖ := by gcongr
    _ ≤ _ := hb

theorem contDiffOn_rescaled_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ContDiffOn ℝ ∞ (fun z : ℝ => GL2AFEWeight.weight χ j t (Y*z)) (Ioi 0) :=
  (GL2AFEWeightDerivative.contDiffOn_weight χ j hj t).comp
    (contDiff_const.mul contDiff_id).contDiffOn (fun _ hz => mul_pos hY hz)

/-- Arbitrarily many derivatives after a fixed positive smooth change of variable are uniform in Y. -/
theorem weight_comp_bound {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hpos : ∀ u, 0 < f u) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ u ∈ K, a ≤ f u) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t Y : ℝ), 0 < Y →
      ∀ k ≤ n, ∀ u ∈ K,
        ‖iteratedFDeriv ℝ k (fun u => GL2AFEWeight.weight χ j t (Y*f u)) u‖ ≤ C := by
  let W : ℝ := 1 + ∑ i ∈ Finset.range (n+1), weightConstant j hj i/a^i
  have hW : 0 < W := by
    have : 0 ≤ ∑ i ∈ Finset.range (n+1), weightConstant j hj i/a^i :=
      Finset.sum_nonneg (fun i _ => (div_pos (weightConstant_pos j hj i) (pow_pos ha i)).le)
    dsimp [W]
    linarith
  have hw (i : ℕ) (hi : i ≤ n) : weightConstant j hj i/a^i ≤ W := by
    have h := Finset.single_le_sum (f := fun i => weightConstant j hj i/a^i)
      (fun i _ => (div_pos (weightConstant_pos j hj i) (pow_pos ha i)).le)
      (show i ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [W]
    linarith
  obtain ⟨D,hD,hfD⟩ := compact_jet_bound hK hf n
  refine ⟨(n.factorial : ℝ)*W*D^n,by positivity,?_⟩
  intro q χ t Y hY k hk u hu
  have h := norm_iteratedFDeriv_comp_le' (f := f)
    (g := fun z : ℝ => GL2AFEWeight.weight χ j t (Y*z)) (n := k) (N := ∞) (t := Ioi 0)
    (by rintro _ ⟨v,rfl⟩; exact hpos v) isOpen_Ioi.uniqueDiffOn
    (contDiffOn_rescaled_weight χ j hj t hY) hf (by simp) u (C := W) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos u)]
      exact (rescaled_weight_deriv_bound χ j hj i t hY ha (hlower u hu)).trans (hw i (hi.trans hk)))
    (fun i hi hin => (hfD i (hin.trans hk) u hu).trans
      (by simpa using (pow_le_pow_right₀ hD hi)))
  exact h.trans (by gcongr)

theorem contDiffOn_spectral (T t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => spectralJet T 0 x t) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_sequence (fun k x => spectralJet T k x t)
    (fun k _ hx => BesselMinusSmooth.hasDerivAt_minusKernelJet _ k hx t) n 0

theorem iteratedDeriv_spectral (T t : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun x => spectralJet T 0 x t) x = spectralJet T k x t :=
  iteratedDeriv_sequence (fun k x => spectralJet T k x t)
    (fun k _ hx => BesselMinusSmooth.hasDerivAt_minusKernelJet _ k hx t) k hx

/-- A common envelope retaining the essential exponential Bessel decay. -/
def spectralEnvelope (T X t : ℝ) : ℝ :=
  ‖SpectralTest.lowTest T (t : ℂ)‖ * (1+|t|)^2 * Real.exp (-X/(8*(1+|t|)))

theorem spectralEnvelope_nonneg (T X t : ℝ) : 0 ≤ spectralEnvelope T X t := by
  unfold spectralEnvelope
  positivity

theorem rescaled_spectral_deriv_bound (T t : ℝ) (k : ℕ) {X z : ℝ} (hX : 1 ≤ X) (hz : 1 ≤ z) :
    ‖iteratedFDeriv ℝ k (fun z : ℝ => spectralJet T 0 (X*z) t) z‖ ≤
      (2^(k+1)*BesselMinusSmooth.kDerivativeConstant 1 k) * (X*(1+|t|))^k * spectralEnvelope T X t := by
  have hX0 : 0 < X := by linarith
  have hz0 : 0 < z := by linarith
  have hprod : 1 ≤ X*z := by nlinarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_dilate (contDiffOn_spectral T t) hX0 hz0,
    iteratedDeriv_spectral T t k (mul_pos hX0 hz0),norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hX0 k)]
  have hc := (BesselMinusSmooth.kDerivativeConstant_pos (by norm_num : (0:ℝ)<1) k).le
  have he : Real.exp (-(X*z)/(8*(1+|t|))) ≤ Real.exp (-X/(8*(1+|t|))) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  calc
    _ ≤ X^k * ((2^(k+1)*BesselMinusSmooth.kDerivativeConstant (X*z) k) *
        (‖SpectralTest.lowTest T (t : ℂ)‖*(1+|t|)^(k+2))*Real.exp (-(X*z)/(8*(1+|t|)))) :=
      mul_le_mul_of_nonneg_left (norm_spectralJet_exp_le T k (mul_pos hX0 hz0) t) (by positivity)
    _ ≤ X^k * ((2^(k+1)*BesselMinusSmooth.kDerivativeConstant 1 k) *
        (‖SpectralTest.lowTest T (t : ℂ)‖*(1+|t|)^(k+2))*Real.exp (-X/(8*(1+|t|)))) := by
      gcongr
      exact kDerivativeConstant_le_one k hprod
    _ = _ := by unfold spectralEnvelope; rw [pow_add,mul_pow]; ring

theorem contDiffOn_rescaled_spectral (T t : ℝ) {X : ℝ} (hX : 0 < X) :
    ContDiffOn ℝ ∞ (fun z : ℝ => spectralJet T 0 (X*z) t) (Ioi 0) :=
  (contDiffOn_spectral T t).comp (contDiff_const.mul contDiff_id).contDiffOn
    (fun _ hz => mul_pos hX hz)

/-- Fixed geometric composition preserves the derivative scale and exponential envelope. -/
theorem spectral_comp_bound {K : Set Space} (hK : IsCompact K) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hlower : ∀ u, 1 ≤ f u) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t X : ℝ), 1 ≤ X → ∀ k ≤ n, ∀ u ∈ K,
      ‖iteratedFDeriv ℝ k (fun u => spectralJet T 0 (X*f u) t) u‖ ≤
        C * (X*(1+|t|))^k * spectralEnvelope T X t := by
  let W : ℝ := 1 + ∑ i ∈ Finset.range (n+1), 2^(i+1)*BesselMinusSmooth.kDerivativeConstant 1 i
  have hW : 0 < W := by
    have : 0 ≤ ∑ i ∈ Finset.range (n+1), 2^(i+1)*BesselMinusSmooth.kDerivativeConstant 1 i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity)
        (BesselMinusSmooth.kDerivativeConstant_pos (by norm_num) i).le)
    dsimp [W]
    linarith
  have hw (i : ℕ) (hi : i ≤ n) : 2^(i+1)*BesselMinusSmooth.kDerivativeConstant 1 i ≤ W := by
    have h := Finset.single_le_sum (f := fun i => 2^(i+1)*BesselMinusSmooth.kDerivativeConstant 1 i)
      (fun i _ => mul_nonneg (by positivity) (BesselMinusSmooth.kDerivativeConstant_pos (by norm_num) i).le)
      (show i ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
    dsimp [W]
    linarith
  obtain ⟨D,hD,hfD⟩ := compact_jet_bound hK hf n
  refine ⟨(n.factorial : ℝ)*W*D^n,by positivity,?_⟩
  intro T t X hX k hk u hu
  have hp : 1 ≤ X*(1+|t|) := by nlinarith [abs_nonneg t]
  have hpos (v : Space) : 0 < f v := lt_of_lt_of_le zero_lt_one (hlower v)
  have h := norm_iteratedFDeriv_comp_le' (f := f)
    (g := fun z : ℝ => spectralJet T 0 (X*z) t) (n := k) (N := ∞) (t := Ioi 0)
    (by rintro _ ⟨v,rfl⟩; exact hpos v) isOpen_Ioi.uniqueDiffOn
    (contDiffOn_rescaled_spectral T t (by linarith)) hf (by simp) u
    (C := W*(X*(1+|t|))^k*spectralEnvelope T X t) (D := D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hpos u)]
      apply (rescaled_spectral_deriv_bound T t i hX (hlower u)).trans
      have henv := spectralEnvelope_nonneg T X t
      gcongr
      exact hw i (hi.trans hk))
    (fun i hi hin => (hfD i (hin.trans hk) u hu).trans
      (by simpa using (pow_le_pow_right₀ hD hi)))
  apply h.trans
  have henv := spectralEnvelope_nonneg T X t
  calc
    _ = ((k.factorial : ℝ)*W*D^k)*(X*(1+|t|))^k*spectralEnvelope T X t := by ring
    _ ≤ _ := by gcongr

/-- Leibniz bound with a single derivative scale and an undisturbed decay envelope. -/
theorem mul_jet_bound {f g : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (u : Space) {C D p e : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 1 ≤ p) (he : 0 ≤ e)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f u‖ ≤ C)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g u‖ ≤ D*p^i*e) :
    ‖iteratedFDeriv ℝ n (fun u => f u*g u) u‖ ≤ (2^n*C*D)*p^n*e := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*‖iteratedFDeriv ℝ i f u‖*
        ‖iteratedFDeriv ℝ (n-i) g u‖ := norm_iteratedFDeriv_mul_le hf hg u (by simp)
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*C*(D*p^n*e) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hfb i (by have := Finset.mem_range.mp hi; omega))
        (by positivity)) _ (norm_nonneg _) (by positivity)
      exact (hgb (n-i) (by omega)).trans (by gcongr; exact Nat.sub_le n i)
    _ = _ := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul]
      have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) = 2^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hs]

/-- The actual spectral integrand in fixed clipped coordinates. -/
def unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X t : ℝ) (u : Space) : ℂ :=
  (DyadicRescale.profile u : ℂ) *
    (GL2AFEWeight.weight χ 1 t (Y₁*first u) *
      GL2AFEWeight.weight χ 2 t (Y₂*second u) * spectralJet T 0 (X*bessel u) t)

theorem contDiff_weight_comp {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j)
    (t : ℝ) {Y : ℝ} (hY : 0 < Y) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ u, 0 < f u) :
    ContDiff ℝ ∞ (fun u => GL2AFEWeight.weight χ j t (Y*f u)) :=
  (contDiffOn_rescaled_weight χ j hj t hY).comp_contDiff hf hp

theorem contDiff_unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T t : ℝ)
    {Y₁ Y₂ X : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) :
    ContDiff ℝ ∞ (unitIntegrand χ T Y₁ Y₂ X t) :=
  (Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile).mul
    (((contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos).mul
      (contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos)).mul
        ((contDiffOn_rescaled_spectral T t hX).comp_contDiff contDiff_bessel
          (fun u => lt_of_lt_of_le zero_lt_one (bessel_lower u))))

theorem unitKernel_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) :
    unitKernel χ T Y₁ Y₂ X u = ∫ t : ℝ, unitIntegrand χ T Y₁ Y₂ X t u := by
  rw [unitKernel_eq_extended,extendedKernel,CoupledMinusDecay.transform,← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp [unitIntegrand,CoupledMinusDecay.integrand,spectralJet,BesselMinusSmooth.minusKernelJet,
    MinusBesselTransform.integrand]
  simp only [iteratedDeriv_zero]
  ring

/-- Uniform Fréchet bounds for the actual spectral integrand on the compact support. -/
theorem unitIntegrand_compact_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t Y₁ Y₂ X : ℝ),
    0 < Y₁ → 0 < Y₂ → 1 ≤ X → ∀ k ≤ n, ∀ u ∈ tsupport DyadicRescale.profile,
      ‖iteratedFDeriv ℝ k (unitIntegrand χ T Y₁ Y₂ X t) u‖ ≤
        C * (X*(1+|t|))^k * spectralEnvelope T X t := by
  have hK : IsCompact (tsupport DyadicRescale.profile) := DyadicRescale.compact_profile
  have hφ : ContDiff ℝ ∞ (fun u => (DyadicRescale.profile u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp DyadicRescale.contDiff_profile
  obtain ⟨C₀,hC₀,hφB⟩ := compact_jet_bound hK hφ n
  obtain ⟨C₁,hC₁,hW₁⟩ := weight_comp_bound hK contDiff_first first_pos (by norm_num : (0:ℝ)<1/4)
    (fun u _ => coord_lower 0 u) 1 (by norm_num) n
  have hsecond (u : Space) : (1/16:ℝ) ≤ second u := by
    have h1 := (coord_pos 1 u).le
    unfold second
    calc
      _ = (1/4:ℝ)*(1/4) := by norm_num
      _ ≤ _ := by gcongr <;> exact coord_lower _ u
  obtain ⟨C₂,hC₂,hW₂⟩ := weight_comp_bound hK contDiff_second second_pos (by norm_num : (0:ℝ)<1/16)
    (fun u _ => hsecond u) 2 (by norm_num) n
  obtain ⟨C₃,hC₃,hS⟩ := spectral_comp_bound hK contDiff_bessel bessel_lower n
  let P : ℝ := 2^n*C₁*C₂
  let Q : ℝ := 2^n*P*C₃
  refine ⟨2^n*C₀*Q,by dsimp [P,Q]; positivity,?_⟩
  intro q χ T t Y₁ Y₂ X hY₁ hY₂ hX k hk u hu
  have hX0 : 0 < X := by linarith
  have hp : 1 ≤ X*(1+|t|) := by nlinarith [abs_nonneg t]
  have he := spectralEnvelope_nonneg T X t
  have h1 := contDiff_weight_comp χ 1 (by norm_num) t hY₁ contDiff_first first_pos
  have h2 := contDiff_weight_comp χ 2 (by norm_num) t hY₂ contDiff_second second_pos
  have h3 := (contDiffOn_rescaled_spectral T t hX0).comp_contDiff contDiff_bessel
    (fun u => lt_of_lt_of_le zero_lt_one (bessel_lower u))
  have hpair (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2AFEWeight.weight χ 1 t (Y₁*first u)*
        GL2AFEWeight.weight χ 2 t (Y₂*second u)) u‖ ≤ P := by
    have h := mul_jet_bound h1 h2 l u hC₁.le hC₂.le (p := 1) (e := 1) le_rfl zero_le_one
      (fun i hi => hW₁ q χ t Y₁ hY₁ i (hi.trans hl) u hu)
      (fun i hi => by simpa using hW₂ q χ t Y₂ hY₂ i (hi.trans hl) u hu)
    simp only [one_pow,mul_one] at h
    exact h.trans (by dsimp [P]; gcongr; norm_num)
  have hamp (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l (fun u => GL2AFEWeight.weight χ 1 t (Y₁*first u)*
        GL2AFEWeight.weight χ 2 t (Y₂*second u)*spectralJet T 0 (X*bessel u) t) u‖ ≤
          Q*(X*(1+|t|))^l*spectralEnvelope T X t := by
    have h := mul_jet_bound (h1.mul h2) h3 l u (by dsimp [P]; positivity) hC₃.le hp he
      (fun i hi => hpair i (hi.trans hl))
      (fun i hi => hS T t X hX i (hi.trans hl) u hu)
    exact h.trans (by dsimp [Q]; gcongr; norm_num)
  have h := mul_jet_bound hφ ((h1.mul h2).mul h3) k u (by linarith) (by dsimp [Q,P]; positivity) hp he
    (fun i hi => hφB i (hi.trans hk) u hu) (fun i hi => hamp i (hi.trans hk))
  exact h.trans (by gcongr; norm_num)

theorem unitIntegrand_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X t : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (unitIntegrand χ T Y₁ Y₂ X t) u = 0 := by
  have hs : Function.support (unitIntegrand χ T Y₁ Y₂ X t) ⊆ tsupport DyadicRescale.profile := by
    intro v hv
    apply subset_closure
    intro h0
    exact hv (by simp [unitIntegrand,h0])
  have ht : tsupport (unitIntegrand χ T Y₁ Y₂ X t) ⊆ tsupport DyadicRescale.profile :=
    closure_minimal hs isClosed_closure
  by_contra hn
  exact hu (ht (support_iteratedFDeriv_subset k hn))

/-- The cutoff extends the compact Fréchet bound to every point of Euclidean space. -/
theorem unitIntegrand_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t Y₁ Y₂ X : ℝ),
    0 < Y₁ → 0 < Y₂ → 1 ≤ X → ∀ u : Space,
      ‖iteratedFDeriv ℝ k (unitIntegrand χ T Y₁ Y₂ X t) u‖ ≤
        C * (X*(1+|t|))^k * spectralEnvelope T X t := by
  obtain ⟨C,hC,hb⟩ := unitIntegrand_compact_bound k
  refine ⟨C,hC,?_⟩
  intro q χ T t Y₁ Y₂ X hY₁ hY₂ hX u
  by_cases hu : u ∈ tsupport DyadicRescale.profile
  · exact hb q χ T t Y₁ Y₂ X hY₁ hY₂ hX k le_rfl u hu
  · rw [unitIntegrand_deriv_zero χ T Y₁ Y₂ X t k hu,norm_zero]
    exact mul_nonneg (by positivity) (spectralEnvelope_nonneg T X t)

theorem measurable_unitIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Y₁ Y₂ X : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) (u : Space) :
    Measurable (fun t => unitIntegrand χ T Y₁ Y₂ X t u) := by
  have hb : 0 < X*bessel u := mul_pos hX (lt_of_lt_of_le zero_lt_one (bessel_lower u))
  have h := (measurable_const : Measurable (fun _ : ℝ => (DyadicRescale.profile u : ℂ))).mul (measurable_jetIntegrand χ T 0 0 0 hb
    (mul_pos hY₁ (first_pos u)) (mul_pos hY₂ (second_pos u)))
  convert h using 1
  funext t
  simp only [Pi.mul_apply,unitIntegrand,jetIntegrand,iteratedDeriv_zero]
  ring

/-- Actual all-order differentiation of a dominated smooth spectral family. -/
theorem hasFTaylorSeries_integral_of_dominated_jets (F : ℝ → Space → ℂ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hmeas : ∀ (k : ℕ) (x : Space), AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x))
    (hbound : ∀ k : ℕ, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ (t : ℝ) (x : Space), ‖iteratedFDeriv ℝ k (F t) x‖ ≤ g t) :
    HasFTaylorSeriesUpTo ∞ (fun x => ∫ t : ℝ, F t x)
      (fun x k => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) x) := by
  have hi (k : ℕ) (x : Space) : Integrable (fun t => iteratedFDeriv ℝ k (F t) x) := by
    obtain ⟨g,hg,hgF⟩ := hbound k
    exact hg.mono' (hmeas k x) (Eventually.of_forall (fun t => hgF t x))
  have hd (k : ℕ) (x : Space) :
      HasFDerivAt (fun y => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) y)
        (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x).curryLeft x := by
    let L : (Space [×(k+1)]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space [×k]→L[ℝ] ℂ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Space) ℂ
    obtain ⟨g,hg,hgF⟩ := hbound (k+1)
    have hc : AEStronglyMeasurable (fun t => L (iteratedFDeriv ℝ (k+1) (F t) x)) :=
      L.continuous.comp_aestronglyMeasurable (hmeas (k+1) x)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F := fun y t => iteratedFDeriv ℝ k (F t) y)
      (F' := fun y t => L (iteratedFDeriv ℝ (k+1) (F t) y))
      (Filter.univ_mem) (Eventually.of_forall (hmeas k)) (hi k x) hc
      (Eventually.of_forall (fun t y _ => (L.norm_map _).trans_le (hgF t y))) hg
      (Eventually.of_forall (fun t y _ => (hF t).ftaylorSeries.fderiv k (by exact_mod_cast ENat.natCast_lt_top k) y))
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := volume)
      (E := Space [×(k+1)]→L[ℝ] ℂ) (F := Space →L[ℝ] Space [×k]→L[ℝ] ℂ)
      L.toLinearIsometry (fun t : ℝ => iteratedFDeriv ℝ (k+1) (F t) x)
    change (∫ t : ℝ, L (iteratedFDeriv ℝ (k+1) (F t) x)) =
      L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x) at hcomm
    change HasFDerivAt _ (L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x)) x
    rw [← hcomm]
    exact hd
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply,ContinuousMultilinearMap.integral_apply (hi 0 x)]
    simp
  · intro k _ x
    exact hd k x
  · intro k _
    have hdiff : Differentiable ℝ (fun x => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) x) :=
      fun x => (hd k x).differentiableAt
    exact hdiff.continuous

/-- Exact derivative integral, with measurable domination discharged separately. -/
theorem iteratedFDeriv_integral_of_dominated_jets (F : ℝ → Space → ℂ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t)) (hJ : DominatedJets F) (k : ℕ) (u : Space) :
    iteratedFDeriv ℝ k (fun u => ∫ t : ℝ, F t u) u = ∫ t : ℝ, iteratedFDeriv ℝ k (F t) u :=
  ((hasFTaylorSeries_integral_of_dominated_jets F hF hJ.1 hJ.2).eq_iteratedFDeriv (by simp) u).symm

/-- The exponential spectral envelope trades for arbitrary scaled X/T decay. -/
theorem envelope_trade (k n : ℕ) {T X : ℝ} (hT : 1 ≤ T) (hX : 1 ≤ X) (t : ℝ) :
    (X*(1+|t|))^k * spectralEnvelope T X t ≤
      ((X*T)^k * decayTradeConstant n / (1+X/T)^n) * scaledLowMomentIntegrand T (n+k) t := by
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have he : Real.exp (-X/(8*(1+|t|))) ≤ decayTradeConstant n*(1+|t|/T)^n/(1+X/T)^n := by
    apply (le_div_iff₀ (by positivity : 0 < (1+X/T)^n)).mpr
    simpa only [mul_comm] using scaled_weight_exp_trade n hT hX0.le (abs_nonneg t)
  have hh : 1+|t| ≤ T*(1+|t|/T) := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ hT0.ne']
    linarith
  unfold spectralEnvelope
  calc
    _ ≤ (X*(T*(1+|t|/T)))^k * (‖SpectralTest.lowTest T (t : ℂ)‖ * (1+|t|)^2 *
        (decayTradeConstant n*(1+|t|/T)^n/(1+X/T)^n)) := by gcongr
    _ = _ := by unfold scaledLowMomentIntegrand; rw [pow_add]; simp only [mul_pow]; ring

theorem unitIntegrand_dominated {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 1 ≤ X) :
    DominatedJets (unitIntegrand χ T Y₁ Y₂ X) := by
  have hX0 : 0 < X := by linarith
  have hm (k : ℕ) (u : Space) : AEStronglyMeasurable
      (fun t => iteratedFDeriv ℝ k (unitIntegrand χ T Y₁ Y₂ X t) u) :=
    (stronglyMeasurable_iteratedFDeriv _
      (fun u => (measurable_unitIntegrand χ T hY₁ hY₂ hX0 u).stronglyMeasurable)
      (fun t => contDiff_unitIntegrand χ T t hY₁ hY₂ hX0) k u).aestronglyMeasurable
  refine ⟨hm,?_⟩
  intro k
  obtain ⟨C,hC,hb⟩ := unitIntegrand_bound k
  refine ⟨fun t => (C*(X*T)^k*decayTradeConstant 0)*scaledLowMomentIntegrand T k t,
    (integrable_scaledLowMomentIntegrand hT k).const_mul _,?_⟩
  intro t u
  apply (hb q χ T t Y₁ Y₂ X hY₁ hY₂ hX u).trans
  have h := mul_le_mul_of_nonneg_left (envelope_trade k 0 hT hX t) hC.le
  simpa only [zero_add,pow_zero,div_one,mul_assoc] using h

/-- Joint smoothness is proved by differentiating the genuine coupled spectral integral. -/
theorem contDiff_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 1 ≤ X) :
    ContDiff ℝ ∞ (unitKernel χ T Y₁ Y₂ X) := by
  have hJ := unitIntegrand_dominated χ hT hY₁ hY₂ hX
  have he : unitKernel χ T Y₁ Y₂ X = fun u => ∫ t : ℝ, unitIntegrand χ T Y₁ Y₂ X t u :=
    funext (unitKernel_eq_integral χ T Y₁ Y₂ X)
  rw [he]
  exact (hasFTaylorSeries_integral_of_dominated_jets _
    (fun t => contDiff_unitIntegrand χ T t hY₁ hY₂ (by linarith)) hJ.1 hJ.2).contDiff

/-- Every Fréchet derivative equals the absolutely convergent differentiated spectral integral. -/
theorem iteratedFDeriv_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 1 ≤ X) (k : ℕ) (u : Space) :
    iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u =
      ∫ t : ℝ, iteratedFDeriv ℝ k (unitIntegrand χ T Y₁ Y₂ X t) u := by
  have he : unitKernel χ T Y₁ Y₂ X = fun u => ∫ t : ℝ, unitIntegrand χ T Y₁ Y₂ X t u :=
    funext (unitKernel_eq_integral χ T Y₁ Y₂ X)
  rw [he]
  exact iteratedFDeriv_integral_of_dominated_jets _
    (fun t => contDiff_unitIntegrand χ T t hY₁ hY₂ (by linarith))
    (unitIntegrand_dominated χ hT hY₁ hY₂ hX) k u

/-- Uniform all-order Fréchet derivative decay for the actual fixed-box minus kernel. -/
theorem exists_unitKernel_jet_decay (k : ℕ) (A : ℝ) (_hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
    1 ≤ T → 0 < Y₁ → 0 < Y₂ → 1 ≤ X → ∀ u : Space,
      ‖iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u‖ ≤
        C*T^3*(1+X*T)^k*(1+X/T)^(-A) := by
  obtain ⟨n,hn⟩ := exists_nat_ge A
  obtain ⟨C,hC,hb⟩ := unitIntegrand_bound k
  refine ⟨C*decayTradeConstant n*lowMomentConstant (n+k),
    mul_pos (mul_pos hC (decayTradeConstant_pos n)) (lowMomentConstant_pos (n+k)),?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX u
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hD := (decayTradeConstant_pos n).le
  have hM := (lowMomentConstant_pos (n+k)).le
  rw [iteratedFDeriv_unitKernel χ hT hY₁ hY₂ hX]
  have hi := norm_integral_le_of_norm_le
    ((integrable_scaledLowMomentIntegrand hT (n+k)).const_mul
      (C*(X*T)^k*decayTradeConstant n/(1+X/T)^n))
    (Eventually.of_forall (fun t => (hb q χ T t Y₁ Y₂ X hY₁ hY₂ hX u).trans (by
      have h := mul_le_mul_of_nonneg_left (envelope_trade k n hT hX t) hC.le
      convert h using 1 <;> ring)))
  rw [integral_const_mul] at hi
  have hr : (1+X/T)^(-(n:ℝ)) ≤ (1+X/T)^(-A) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)
  calc
    _ ≤ (C*(X*T)^k*decayTradeConstant n/(1+X/T)^n)*(lowMomentConstant (n+k)*T^3) :=
      hi.trans (mul_le_mul_of_nonneg_left (integral_scaledLowMoment_le hT (n+k)) (by positivity))
    _ = (C*decayTradeConstant n*lowMomentConstant (n+k))*T^3*(X*T)^k*(1+X/T)^(-(n:ℝ)) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1+X/T),Real.rpow_natCast]
      ring
    _ ≤ _ := by gcongr; linarith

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
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 1 ≤ X) : SchwartzMap Space ℂ :=
  (compact_unitKernel χ T Y₁ Y₂ X).toSchwartzMap (contDiff_unitKernel χ hT hY₁ hY₂ hX)

theorem unitKernel_deriv_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ)
    (k : ℕ) {u : Space} (hu : u ∉ tsupport DyadicRescale.profile) :
    iteratedFDeriv ℝ k (unitKernel χ T Y₁ Y₂ X) u = 0 := by
  by_contra hn
  exact hu (tsupport_unitKernel χ T Y₁ Y₂ X (support_iteratedFDeriv_subset k hn))

end DirichletWeylBound.RescaledMinusJets
