module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2ComplexWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2InteriorGamma

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2InteriorWeight

open Complex MeasureTheory Set Filter Metric GL2InteriorGamma
open scoped Topology

def closedStrip (δ : ℝ) : Set ℂ := {z | |z.im| ≤ 1/2-δ}

lemma closedStrip_subset {δ : ℝ} (hδ : 0 < δ) : closedStrip δ ⊆ GL2ComplexWeight.strip := by
  intro z hz
  change |z.im| < 1
  change |z.im| ≤ 1/2-δ at hz
  linarith

noncomputable def parityPoint {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℝ :=
  GammaFactorShift.parityBase χ+x-1/2

lemma parityPoint_bounds {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    x ≤ parityPoint χ x ∧ parityPoint χ x ≤ x+1 := by
  have h := GammaFactorShift.parityBase_bounds χ
  unfold parityPoint
  constructor <;> linarith

lemma gammaFactor_base {q : ℕ} (χ : DirichletCharacter ℂ q) (x t : ℝ) :
    χ.gammaFactor ((x : ℂ)+I*t) = Gammaℝ ((parityPoint χ x : ℂ)+I*t) := by
  have h := GammaFactorShift.gammaFactor_eq_GammaReal χ (x-1/2) t
  simpa only [show 1/2+(x-1/2) = x by ring, parityPoint, add_sub_assoc] using h

lemma gammaFactor_vertical_shift {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t v : ℝ) :
    ‖χ.gammaFactor ((x : ℂ)+I*((t+v : ℝ) : ℂ))‖ ≤
      Real.exp ((6+δ⁻¹)*|v|)*‖χ.gammaFactor ((x : ℂ)+I*t)‖ := by
  rw [gammaFactor_base, gammaFactor_base]
  exact GammaReal_vertical_shift hδ (hx.trans (parityPoint_bounds χ x).1) t v

lemma exists_gammaFactor_integer_shift {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x t v : ℝ),
      δ ≤ x → x ≤ 1 → ‖χ.gammaFactor (((x+2*m : ℝ) : ℂ)+I*((t+v : ℝ) : ℂ))‖ ≤
        C*(1+|t|)^m*(1+|v|)^m*Real.exp ((6+δ⁻¹)*|v|)*‖χ.gammaFactor ((x : ℂ)+I*t)‖ := by
  obtain ⟨C,hC,hb⟩ := exists_GammaReal_integer_shift 2 m
  refine ⟨C,hC,?_⟩
  intro q χ x t v hx hx'
  have hpar := parityPoint_bounds χ x
  have h := hb (parityPoint χ x) (t+v) (hδ.trans_le (hx.trans hpar.1)) (by linarith)
  have hv := gammaFactor_vertical_shift hδ hx χ t v
  have hh : (1+|t+v|)^m ≤ (1+|t|)^m*(1+|v|)^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [abs_add_le t v, mul_nonneg (abs_nonneg t) (abs_nonneg v)]
  rw [gammaFactor_base] at hv ⊢
  have he : parityPoint χ (x+2*m) = parityPoint χ x+2*m := by unfold parityPoint; ring
  rw [he]
  calc
    _ ≤ C*(1+|t+v|)^m*‖Gammaℝ ((parityPoint χ x : ℂ)+I*((t+v : ℝ) : ℂ))‖ := h
    _ ≤ (C*((1+|t|)^m*(1+|v|)^m))*(Real.exp ((6+δ⁻¹)*|v|)*‖χ.gammaFactor ((x : ℂ)+I*t)‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh hC.le) hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma exists_gammaFactor_negative_shift {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (x t v : ℝ),
      δ ≤ x → x ≤ 1 → ‖χ.gammaFactor (((x-δ/2 : ℝ) : ℂ)+I*((t+v : ℝ) : ℂ))‖ ≤
        C*(1+|t|)^(-δ/4)*Real.exp ((6+(δ/2)⁻¹)*|v|)*‖χ.gammaFactor ((x : ℂ)+I*t)‖ := by
  obtain ⟨C,hC,hb⟩ := exists_GammaReal_negative_shift (δ/2) 2 (by positivity)
  refine ⟨C,hC,?_⟩
  intro q χ x t v hx hx'
  have hp := parityPoint_bounds χ x
  have h := hb (parityPoint χ x) (δ/2) t (by linarith) (by linarith) (by positivity) (by linarith)
  have hv := GammaReal_vertical_shift (x0 := δ/2) (by positivity)
    (by linarith : δ/2 ≤ parityPoint χ x-δ/2) t v
  rw [gammaFactor_base, gammaFactor_base]
  have he : parityPoint χ (x-δ/2) = parityPoint χ x-δ/2 := by unfold parityPoint; ring
  rw [he]
  calc
    _ ≤ Real.exp ((6+(δ/2)⁻¹)*|v|)*‖Gammaℝ (((parityPoint χ x-δ/2 : ℝ) : ℂ)+I*t)‖ := hv
    _ ≤ Real.exp ((6+(δ/2)⁻¹)*|v|)*(C*(1+|t|)^(-(δ/2)/2)*‖Gammaℝ ((parityPoint χ x : ℂ)+I*t)‖) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [show -(δ/2)/2 = -δ/4 by ring]; ring

lemma point_re_bounds {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) :
    δ ≤ (GL2ComplexWeight.point z).re ∧ (GL2ComplexWeight.point z).re ≤ 1 := by
  have h := abs_le.mp (show |z.im| ≤ 1/2-δ from hz)
  simp only [GL2ComplexWeight.point, add_re, div_ofNat_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  constructor <;> linarith

lemma neg_mem_closedStrip {δ : ℝ} {z : ℂ} (hz : z ∈ closedStrip δ) : -z ∈ closedStrip δ := by
  change |(-z).im| ≤ 1/2-δ
  simpa only [neg_im, abs_neg] using (show |z.im| ≤ 1/2-δ from hz)

lemma point_eq (z : ℂ) : GL2ComplexWeight.point z = (((1/2-z.im : ℝ) : ℂ)+I*z.re) := by
  apply Complex.ext <;> simp [GL2ComplexWeight.point, sub_eq_add_neg]

lemma point_im (z : ℂ) : (GL2ComplexWeight.point z).im = z.re := by simp [GL2ComplexWeight.point]

noncomputable def scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    (z : ℂ) (y : ℝ) (s : ℂ) : ℂ :=
  GL2AFEWeightDerivative.multiplier k s * ((y : ℂ)^(-s)*(GL2ComplexWeight.pairRatio χ z s)^j*exp (((2*j : ℕ) : ℂ)*s^2))

lemma scaledIntegrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ) (y : ℝ) (s : ℂ) :
    GL2ComplexWeight.scaledIntegrand χ j k z y s = scaledNumerator χ j k z y s/s := by
  unfold GL2ComplexWeight.scaledIntegrand GL2ComplexWeight.integrand scaledNumerator
  ring

lemma scaledIntegrand_eq_fun {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ) (y : ℝ) :
    GL2ComplexWeight.scaledIntegrand χ j k z y = fun s => scaledNumerator χ j k z y s/s :=
  funext (scaledIntegrand_eq χ j k z y)

lemma differentiableAt_scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y : ℝ} (hy : 0 < y)
    {s : ℂ} (hs : -δ < s.re) : DifferentiableAt ℂ (scaledNumerator χ j k z y) s := by
  have hp := (point_re_bounds hδ hz).1
  have hn := (point_re_bounds hδ (neg_mem_closedStrip hz)).1
  have hg (w : ℂ) (hw : δ ≤ (GL2ComplexWeight.point w).re) :
      DifferentiableAt ℂ (fun s => χ.gammaFactor (GL2ComplexWeight.point w+s)) s := by
    apply DifferentiableAt.comp s (g := χ.gammaFactor) (f := fun s => GL2ComplexWeight.point w+s)
    · exact AFEWeight.differentiableAt_gammaFactor χ (by simp only [add_re]; linarith)
    · fun_prop
  have hr : DifferentiableAt ℂ (fun s => GL2ComplexWeight.pairRatio χ z s) s :=
    ((hg z hp).mul_const _).mul ((hg (-z) hn).mul_const _)
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  exact (GL2AFEWeightDerivative.differentiable_multiplier k s).mul
    ((((differentiableAt_id.neg).const_cpow (Or.inl hy0)).mul (hr.pow j)).mul (by fun_prop))

lemma continuous_line_scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y c : ℝ} (hy : 0 < y) (hc : -δ < c) :
    Continuous (fun v : ℝ => scaledNumerator χ j k z y (AFEWeight.line c v)) := by
  apply ContinuousOn.comp_continuous (s := {s : ℂ | -δ < s.re})
    (fun s hs => (differentiableAt_scaledNumerator χ j k hδ hz hy hs).continuousAt.continuousWithinAt)
    (by unfold AFEWeight.line; fun_prop)
  intro v
  simpa [AFEWeight.line] using hc

lemma continuous_line_scaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y c : ℝ} (hy : 0 < y) (hc : -δ < c) (hc0 : c ≠ 0) :
    Continuous (fun v : ℝ => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) := by
  simp only [scaledIntegrand_eq_fun]
  apply (continuous_line_scaledNumerator χ j k hδ hz hy hc).div (by unfold AFEWeight.line; fun_prop)
  intro v he
  have := congrArg Complex.re he
  simp [AFEWeight.line] at this
  exact hc0 this

lemma exists_gammaFactor_strip_bound (a b : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ),
      a ≤ s.re → s.re ≤ b → ‖χ.gammaFactor s‖ ≤ K := by
  have hc : ContinuousOn Real.Gamma (Icc (a/2) ((b+1)/2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; change 0 < x; linarith [hx.1])
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro q χ s hs hs'
  have hb (w : ℂ) (hw : a ≤ w.re) (hw' : w.re ≤ b+1) : ‖Gammaℝ w‖ ≤ max 1 K := by
    calc
      _ ≤ Real.Gamma (w.re/2) := CompletedKernelGrowth.norm_GammaReal_le (by linarith)
      _ ≤ ‖Real.Gamma (w.re/2)‖ := le_abs_self _
      _ ≤ K := hK _ ⟨by linarith, by linarith⟩
      _ ≤ _ := le_max_right _ _
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hb s hs (by linarith)
  · apply hb (s+1) <;> simp only [add_re, one_re] <;> linarith

lemma norm_scaledNumerator {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ) (z : ℂ)
    {y : ℝ} (hy : 0 < y) (c v : ℝ) :
    ‖scaledNumerator χ j k z y (AFEWeight.line c v)‖ =
      ‖GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v)‖ *
      (y^(-c)*‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖^j*Real.exp (2*(j : ℝ)*(c^2-v^2))) := by
  rw [scaledNumerator, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.norm_exp]
  congr 3
  · simp [AFEWeight.line]
  · simp [AFEWeight.line, pow_two]

lemma exists_scaledNumerator_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y a b : ℝ} (hy : 0 < y) (ha : -δ < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖scaledNumerator χ j k z y (AFEWeight.line c v)‖ ≤ A*GL2AFEWeight.envelope j k v := by
  obtain ⟨K,hK,hgamma⟩ := exists_gammaFactor_strip_bound (δ+a) (1+b) (by linarith)
  have hcont : Continuous (fun c : ℝ => y^(-c)*Real.exp (2*(j : ℝ)*c^2)) :=
    ((Real.continuous_const_rpow hy.ne').comp continuous_neg).mul (by fun_prop)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hcont.continuousOn
  let D := K^2*(‖GL2ComplexWeight.inversePair χ z‖+1)
  let L := max |a| |b|
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 ≤ L := (abs_nonneg a).trans (le_max_left _ _)
  have hLC := GL2AFEWeightDerivative.lineConstant_pos k L
  refine ⟨GL2AFEWeightDerivative.lineConstant k L*(|M|+1)*D^j, by positivity, ?_⟩
  intro c hc v
  have hpair : ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖ ≤ D := by
    have hg (w : ℂ) (hw : w ∈ closedStrip δ) : ‖χ.gammaFactor (GL2ComplexWeight.point w+AFEWeight.line c v)‖ ≤ K := by
      have hp := point_re_bounds hδ hw
      apply hgamma χ _ <;> simp only [AFEWeight.line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_self, add_zero] <;> linarith [hc.1,hc.2]
    rw [GL2ComplexWeight.pairRatio_eq, norm_mul, norm_mul]
    calc
      _ ≤ (K*K)*(‖GL2ComplexWeight.inversePair χ z‖+1) :=
        mul_le_mul (mul_le_mul (hg z hz) (hg (-z) (neg_mem_closedStrip hz)) (norm_nonneg _) hK.le) (by linarith) (norm_nonneg _) (by positivity)
      _ = D := by dsimp [D]; ring
  have hm : ‖GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v)‖ ≤
      GL2AFEWeightDerivative.lineConstant k L*(1+|v|)^k := by
    apply (GL2AFEWeightDerivative.norm_multiplier_line_le k c v).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply GL2AFEWeightFullDerivative.lineConstant_le
    rw [abs_of_nonneg hL]
    apply abs_le.mpr
    constructor
    · have := le_max_left |a| |b|; have := neg_abs_le a; dsimp [L]; linarith [hc.1]
    · exact hc.2.trans ((le_abs_self b).trans (le_max_right _ _))
  have hf : y^(-c)*Real.exp (2*(j : ℝ)*c^2) ≤ |M|+1 := by
    calc
      _ ≤ ‖y^(-c)*Real.exp (2*(j : ℝ)*c^2)‖ := le_abs_self _
      _ ≤ M := hM c hc
      _ ≤ _ := by linarith [le_abs_self M]
  have he : Real.exp (-2*(j : ℝ)*v^2) ≤ Real.exp (12*(j : ℝ)*|v|-2*(j : ℝ)*v^2) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 12*(j : ℝ)*|v| := by positivity
    linarith
  rw [norm_scaledNumerator χ j k z hy, show 2*(j : ℝ)*(c^2-v^2) = 2*(j : ℝ)*c^2+(-2*(j : ℝ)*v^2) by ring, Real.exp_add]
  calc
    _ = ‖GL2AFEWeightDerivative.multiplier k (AFEWeight.line c v)‖ *
      ((y^(-c)*Real.exp (2*(j : ℝ)*c^2))*‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖^j*Real.exp (-2*(j : ℝ)*v^2)) := by ring
    _ ≤ (GL2AFEWeightDerivative.lineConstant k L*(1+|v|)^k)*
      ((|M|+1)*D^j*Real.exp (12*(j : ℝ)*|v|-2*(j : ℝ)*v^2)) := by gcongr
    _ = _ := by unfold GL2AFEWeight.envelope; ring

lemma integrable_scaled_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y c : ℝ} (hy : 0 < y) (hc : -δ < c) (hc0 : c ≠ 0) :
    Integrable (fun v : ℝ => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) := by
  obtain ⟨A,hA,hb⟩ := exists_scaledNumerator_strip_majorant χ j k hδ hz (b := c) hy hc
  apply ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A/|c|)).mono'
    (continuous_line_scaledIntegrand χ j k hδ hz hy hc hc0).aestronglyMeasurable
  apply Eventually.of_forall
  intro v
  have hn : |c| ≤ ‖AFEWeight.line c v‖ := by simpa [AFEWeight.line] using abs_re_le_norm (AFEWeight.line c v)
  rw [scaledIntegrand_eq, norm_div]
  calc
    _ ≤ (A*GL2AFEWeight.envelope j k v)/|c| :=
      div_le_div₀ (mul_nonneg hA.le (GL2AFEWeight.envelope_nonneg j k v)) (hb c ⟨le_rfl,le_rfl⟩ v) (abs_pos.mpr hc0) hn
    _ = _ := by ring

lemma positive_line_independent {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y a b : ℝ} (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) a =
      VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) b := by
  suffices h : ∀ a b : ℝ, 0 < a → a ≤ b →
      VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) a =
        VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) b by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro a b ha hab
  obtain ⟨A,hA,hbound⟩ := exists_scaledNumerator_strip_majorant χ j k hδ hz (b := b) hy (by linarith : -δ < a)
  have ht : Tendsto (fun v : ℝ => (A/a)*GL2AFEWeight.envelope j k v) (cocompact ℝ) (𝓝 0) := by
    simpa using (GL2AFEWeight.envelope_tendsto j k hj).const_mul (A/a)
  apply VerticalContour.vertical_integral_eq_of_majorant _ a b ?_ _
    ((GL2AFEWeight.integrable_envelope j k hj).const_mul (A/a)) ?_
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  · intro s hs
    change s.re ∈ uIcc a b at hs
    rw [uIcc_of_le hab] at hs
    have hspos : 0 < s.re := ha.trans_le hs.1
    have hs0 : s ≠ 0 := by intro he; simp [he] at hspos
    simp only [scaledIntegrand_eq_fun]
    exact ((differentiableAt_scaledNumerator χ j k hδ hz hy (by linarith)).div differentiableAt_id hs0).differentiableWithinAt
  · intro c hc v
    rw [uIcc_of_le hab] at hc
    have hn : a ≤ ‖AFEWeight.line c v‖ := hc.1.trans (AFEWeight.realPart_le_norm_line c v)
    change ‖GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)‖ ≤ _
    rw [scaledIntegrand_eq,norm_div]
    calc
      _ ≤ (A*GL2AFEWeight.envelope j k v)/a :=
        div_le_div₀ (mul_nonneg hA.le (GL2AFEWeight.envelope_nonneg j k v)) (hbound c hc v) ha hn
      _ = _ := by ring

lemma scaledJet_eq_positive_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
    GL2ComplexWeight.scaledJet χ j k z y = (((2*Real.pi)⁻¹ : ℝ) : ℂ)*
      VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) c := by
  change (((2*Real.pi)⁻¹ : ℝ) : ℂ)*VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) 2 = _
  rw [positive_line_independent χ j hj k hδ hz hy (by norm_num : (0 : ℝ) < 2) hc]

lemma horizontal_scaledIntegrand_tendsto {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y : ℝ} (hy : 0 < y)
    {l : Filter ℝ} (habs : Tendsto (fun v : ℝ => |v|) l atTop)
    (henv : Tendsto (GL2AFEWeight.envelope j k) l (𝓝 0)) :
    Tendsto (VerticalContour.horizontalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) (-(δ/2)) (δ/2)) l (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := exists_scaledNumerator_strip_majorant χ j k hδ hz (b := δ/2) hy (by linarith : -δ < -(δ/2))
  apply squeeze_zero_norm'
  · filter_upwards [habs.eventually (eventually_ge_atTop (1 : ℝ))] with v hv
    apply VerticalContour.norm_horizontalIntegral_le _ (-(δ/2)) (δ/2) v (fun v => A*GL2AFEWeight.envelope j k v)
    intro c hc
    rw [uIcc_of_le (by linarith : -(δ/2) ≤ δ/2)] at hc
    have hn : 1 ≤ ‖AFEWeight.line c v‖ := hv.trans (by simpa [AFEWeight.line] using abs_im_le_norm (AFEWeight.line c v))
    change ‖GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)‖ ≤ _
    rw [scaledIntegrand_eq,norm_div]
    exact (div_le_self (norm_nonneg _) hn).trans (hb c hc v)
  · simpa using (henv.const_mul A).mul_const |δ/2 - -(δ/2)|

lemma scaledNumerator_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) (y : ℝ) :
    scaledNumerator χ j k z y 0 = GL2AFEWeightDerivative.multiplier k 0 := by
  have hp := gammaFactor_ne_zero_of_re_pos χ (hδ.trans_le (point_re_bounds hδ hz).1)
  have hn := gammaFactor_ne_zero_of_re_pos χ (hδ.trans_le (point_re_bounds hδ (neg_mem_closedStrip hz)).1)
  simp [scaledNumerator, GL2ComplexWeight.pairRatio, GL2ComplexWeight.reciprocalGammaFactor, hp, hn]

/-- The only crossed singularity is the genuine Mellin pole at zero. -/
lemma scaledJet_sub_multiplier_eq_negative_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {y : ℝ} (hy : 0 < y) :
    GL2ComplexWeight.scaledJet χ j k z y - GL2AFEWeightDerivative.multiplier k 0 =
      (((2*Real.pi)⁻¹ : ℝ) : ℂ)*VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) (-(δ/2)) := by
  have hF : DifferentiableOn ℂ (scaledNumerator χ j k z y) {s : ℂ | s.re ∈ uIcc (-(δ/2)) (δ/2)} := by
    intro s hs
    rw [mem_ofPred_eq,uIcc_of_le (by linarith : -(δ/2) ≤ δ/2)] at hs
    exact (differentiableAt_scaledNumerator χ j k hδ hz hy (by linarith [hs.1])).differentiableWithinAt
  have hp := integrable_scaled_line χ j hj k hδ hz hy (by linarith : -δ < δ/2) (by positivity : δ/2 ≠ 0)
  have hn := integrable_scaled_line χ j hj k hδ hz hy (by linarith : -δ < -(δ/2)) (neg_ne_zero.mpr (by positivity : δ/2 ≠ 0))
  have he := GL2AFEWeight.envelope_tendsto j k hj
  have hr := GL2AFEWeightResidue.vertical_residue_formula_on (scaledNumerator χ j k z y) (δ/2) (by positivity) hF
    (by simpa only [scaledIntegrand_eq_fun,AFEWeight.line] using hp)
    (by simpa only [scaledIntegrand_eq_fun,AFEWeight.line,ofReal_neg] using hn)
    (by simpa only [scaledIntegrand_eq_fun] using horizontal_scaledIntegrand_tendsto χ j k hδ hz hy tendsto_abs_atTop_atTop (he.mono_left atTop_le_cocompact))
    (by simpa only [scaledIntegrand_eq_fun] using horizontal_scaledIntegrand_tendsto χ j k hδ hz hy tendsto_abs_atBot_atTop (he.mono_left atBot_le_cocompact))
  rw [scaledNumerator_zero χ j k hδ hz y] at hr
  have hr' : VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) (δ/2) -
      VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) (-(δ/2)) =
        (2*Real.pi : ℂ)*GL2AFEWeightDerivative.multiplier k 0 := by simpa only [scaledIntegrand_eq_fun] using hr
  rw [scaledJet_eq_positive_line χ j hj k hδ hz hy (by positivity : 0 < δ/2)]
  have hn : (((2*Real.pi)⁻¹ : ℝ) : ℂ)*(2*Real.pi : ℂ) = 1 := by
    push_cast
    field_simp
  linear_combination (((2*Real.pi)⁻¹ : ℝ) : ℂ)*hr' + GL2AFEWeightDerivative.multiplier k 0*hn

lemma point_eq_re (z : ℂ) : GL2ComplexWeight.point z = ((GL2ComplexWeight.point z).re : ℂ)+I*z.re := by
  apply Complex.ext <;> simp [GL2ComplexWeight.point]

lemma point_line (z : ℂ) (c v : ℝ) : GL2ComplexWeight.point z+AFEWeight.line c v =
    ((((GL2ComplexWeight.point z).re+c : ℝ) : ℂ)+I*((z.re+v : ℝ) : ℂ)) := by
  conv_lhs => rw [point_eq_re z]
  unfold AFEWeight.line
  push_cast
  ring

lemma norm_pairRatio_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) (s : ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ‖χ.gammaFactor (GL2ComplexWeight.point z+s)‖ ≤ B*‖χ.gammaFactor (GL2ComplexWeight.point z)‖)
    (hn : ‖χ.gammaFactor (GL2ComplexWeight.point (-z)+s)‖ ≤ B*‖χ.gammaFactor (GL2ComplexWeight.point (-z))‖) :
    ‖GL2ComplexWeight.pairRatio χ z s‖ ≤ B*B := by
  have hdp : 0 < ‖χ.gammaFactor (GL2ComplexWeight.point z)‖ :=
    norm_pos_iff.mpr (gammaFactor_ne_zero_of_re_pos χ (hδ.trans_le (point_re_bounds hδ hz).1))
  have hdn : 0 < ‖χ.gammaFactor (GL2ComplexWeight.point (-z))‖ :=
    norm_pos_iff.mpr (gammaFactor_ne_zero_of_re_pos χ (hδ.trans_le (point_re_bounds hδ (neg_mem_closedStrip hz)).1))
  simp only [GL2ComplexWeight.pairRatio,GL2ComplexWeight.reciprocalGammaFactor,← div_eq_mul_inv,norm_mul,norm_div]
  exact mul_le_mul ((div_le_iff₀ hdp).mpr hp) ((div_le_iff₀ hdn).mpr hn) (by positivity) hB

lemma pair_shift_of_gamma_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ∈ closedStrip δ) {c C μ K : ℝ} (hC : 0 ≤ C)
    (hgamma : ∀ w ∈ closedStrip δ, ∀ v : ℝ,
      ‖χ.gammaFactor (GL2ComplexWeight.point w+AFEWeight.line c v)‖ ≤
        C*(1+|w.re|)^μ*(1+|v|)^m*Real.exp (K*|v|)*‖χ.gammaFactor (GL2ComplexWeight.point w)‖) (v : ℝ) :
    ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖^j ≤
      C^(2*j)*(1+|z.re|)^(μ*((2*j : ℕ) : ℝ))*(1+|v|)^(2*j*m)*Real.exp (2*(j : ℝ)*K*|v|) := by
  have hp := norm_pairRatio_le χ hδ hz (AFEWeight.line c v)
    (B := C*(1+|z.re|)^μ*(1+|v|)^m*Real.exp (K*|v|)) (by positivity)
    (hgamma z hz v) (by simpa only [neg_re,abs_neg] using hgamma (-z) (neg_mem_closedStrip hz) v)
  calc
    _ ≤ ((C*(1+|z.re|)^μ*(1+|v|)^m*Real.exp (K*|v|))*(C*(1+|z.re|)^μ*(1+|v|)^m*Real.exp (K*|v|)))^j :=
      pow_le_pow_left₀ (norm_nonneg _) hp j
    _ = (C*(1+|z.re|)^μ*(1+|v|)^m*Real.exp (K*|v|))^(2*j) := by rw [← pow_two, pow_mul]
    _ = _ := by
      rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+|z.re|),← pow_mul,← Real.exp_nat_mul]
      rw [show m*(2*j) = 2*j*m by ring]
      congr 1
      congr 1
      push_cast
      ring

lemma exists_pair_integer_shift {δ : ℝ} (hδ : 0 < δ) (j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ v : ℝ,
      ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line (2*(m : ℝ)) v)‖^j ≤
        C*(1+|z.re|)^((j : ℝ)*(2*(m : ℝ)))*(1+|v|)^(2*j*m)*Real.exp (2*(j : ℝ)*(6+δ⁻¹)*|v|) := by
  obtain ⟨C,hC,hb⟩ := exists_gammaFactor_integer_shift hδ m
  refine ⟨C^(2*j),by positivity,?_⟩
  intro q χ z hz v
  have hg (w : ℂ) (hw : w ∈ closedStrip δ) (u : ℝ) :
      ‖χ.gammaFactor (GL2ComplexWeight.point w+AFEWeight.line (2*(m : ℝ)) u)‖ ≤
        C*(1+|w.re|)^(m : ℝ)*(1+|u|)^m*Real.exp ((6+δ⁻¹)*|u|)*‖χ.gammaFactor (GL2ComplexWeight.point w)‖ := by
    have h := hb χ (GL2ComplexWeight.point w).re w.re u (point_re_bounds hδ hw).1 (point_re_bounds hδ hw).2
    rw [← point_line w (2*(m : ℝ)) u, ← point_eq_re w] at h
    simpa only [Real.rpow_natCast] using h
  have h := pair_shift_of_gamma_shift χ j m hδ hz hC.le hg v
  have hexp : (m : ℝ)*((2*j : ℕ) : ℝ) = (j : ℝ)*(2*(m : ℝ)) := by push_cast; ring
  simpa only [hexp] using h

lemma exists_pair_negative_shift {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ v : ℝ,
      ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line (-(δ/2)) v)‖^j ≤
        C*(1+|z.re|)^(-(j : ℝ)*(δ/2))*Real.exp (2*(j : ℝ)*(6+(δ/2)⁻¹)*|v|) := by
  obtain ⟨C,hC,hb⟩ := exists_gammaFactor_negative_shift hδ hδ'
  refine ⟨C^(2*j),by positivity,?_⟩
  intro q χ z hz v
  have hg (w : ℂ) (hw : w ∈ closedStrip δ) (u : ℝ) :
      ‖χ.gammaFactor (GL2ComplexWeight.point w+AFEWeight.line (-(δ/2)) u)‖ ≤
        C*(1+|w.re|)^(-δ/4)*(1+|u|)^0*Real.exp ((6+(δ/2)⁻¹)*|u|)*‖χ.gammaFactor (GL2ComplexWeight.point w)‖ := by
    have h := hb χ (GL2ComplexWeight.point w).re w.re u (point_re_bounds hδ hw).1 (point_re_bounds hδ hw).2
    rw [sub_eq_add_neg, ← point_line w (-(δ/2)) u, ← point_eq_re w] at h
    simpa only [pow_zero,mul_one] using h
  have h := pair_shift_of_gamma_shift χ j 0 hδ hz hC.le hg v
  simp only [mul_zero,pow_zero,mul_one] at h
  have hexp : (-δ/4)*((2*j : ℕ) : ℝ) = -(j : ℝ)*(δ/2) := by push_cast; ring
  simpa only [hexp] using h

noncomputable def envelope (j k : ℕ) (K v : ℝ) : ℝ :=
  (1+|v|)^k * Real.exp (K*|v|-2*(j : ℝ)*v^2)

lemma envelope_nonneg (j k : ℕ) (K : ℝ) (v : ℝ) : 0 ≤ envelope j k K v := by unfold envelope; positivity

lemma envelope_le_gaussian (j k : ℕ) (K : ℝ) (hj : 1 ≤ j) (v : ℝ) :
    envelope j k K v ≤ Real.exp (((k : ℝ) + K) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (1 + |v|) ^ k ≤ Real.exp ((k : ℝ) * |v|) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
      (by simpa [add_comm] using Real.add_one_le_exp |v|) k
    simpa only [← Real.exp_nat_mul] using h
  have he : (k : ℝ) * |v| + (K * |v| - 2 * (j : ℝ) * v ^ 2) ≤
      ((k : ℝ) + K) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|v| - ((k : ℝ) + K)), sq_abs v,
      mul_nonneg (show 0 ≤ 2 * (j : ℝ) - 1 by linarith) (sq_nonneg v)]
  calc
    envelope j k K v ≤ Real.exp ((k : ℝ) * |v|) *
        Real.exp (K * |v| - 2 * (j : ℝ) * v ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * |v| + (K * |v| - 2 * (j : ℝ) * v ^ 2)) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp (((k : ℝ) + K) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2) := Real.exp_le_exp.mpr he
    _ = _ := by simp only [Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv]

lemma integrable_envelope (j k : ℕ) (K : ℝ) (hj : 1 ≤ j) : Integrable (envelope j k K) := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (((k : ℝ) + K) ^ 2 / 2))).mono'
    (by apply Continuous.aestronglyMeasurable; unfold envelope; fun_prop)
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (envelope_nonneg j k K v)]
    exact envelope_le_gaussian j k K hj v

noncomputable def lineBound (j k n : ℕ) (c C K : ℝ) : ℝ :=
  (2*Real.pi)⁻¹ * GL2AFEWeightDerivative.lineConstant k c * C * Real.exp (2*(j : ℝ)*c^2) / |c| *
    (|∫ v : ℝ, envelope j (k+n) K v|+1)

lemma lineBound_pos (j k n : ℕ) {c C : ℝ} (hc : c ≠ 0) (hC : 0 < C) (K : ℝ) :
    0 < lineBound j k n c C K := by
  have := GL2AFEWeightDerivative.lineConstant_pos k c
  have := abs_pos.mpr hc
  unfold lineBound
  positivity

lemma norm_scaled_line_le_of_pair {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k n : ℕ)
    (z : ℂ) {y c C μ K : ℝ} (hy : 0 < y) (hc : c ≠ 0) (hC : 0 ≤ C)
    (hpair : ∀ v : ℝ, ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line c v)‖^j ≤
      C*(1+|z.re|)^μ*(1+|v|)^n*Real.exp (K*|v|)) :
    ‖(((2*Real.pi)⁻¹ : ℝ) : ℂ)*VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) c‖ ≤
      lineBound j k n c C K*(1+|z.re|)^μ*y^(-c) := by
  let D := GL2AFEWeightDerivative.lineConstant k c * y^(-c) * C * (1+|z.re|)^μ * Real.exp (2*(j : ℝ)*c^2) / |c|
  have hLC := GL2AFEWeightDerivative.lineConstant_pos k c
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb (v : ℝ) : ‖GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)‖ ≤ D*envelope j (k+n) K v := by
    have hn : |c| ≤ ‖AFEWeight.line c v‖ := by simpa [AFEWeight.line] using abs_re_le_norm (AFEWeight.line c v)
    rw [scaledIntegrand_eq,norm_div,norm_scaledNumerator χ j k z hy]
    calc
      _ ≤ (GL2AFEWeightDerivative.lineConstant k c*(1+|v|)^k)*
          (y^(-c)*(C*(1+|z.re|)^μ*(1+|v|)^n*Real.exp (K*|v|))*Real.exp (2*(j : ℝ)*(c^2-v^2))) / |c| := by
        apply div_le_div₀ (by positivity) _ (abs_pos.mpr hc) hn
        exact mul_le_mul (GL2AFEWeightDerivative.norm_multiplier_line_le k c v)
          (by gcongr; exact hpair v) (by positivity) (by positivity)
      _ = _ := by
        dsimp [D,envelope]
        rw [pow_add,show 2*(j : ℝ)*(c^2-v^2) = 2*(j : ℝ)*c^2+(-2*(j : ℝ)*v^2) by ring,
          show K*|v|-2*(j : ℝ)*v^2 = K*|v|+(-2*(j : ℝ)*v^2) by ring,Real.exp_add,Real.exp_add]
        ring
  have hi : ‖VerticalContour.verticalIntegral (GL2ComplexWeight.scaledIntegrand χ j k z y) c‖ ≤
      D*(∫ v : ℝ, envelope j (k+n) K v) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_envelope j (k+n) K hj).const_mul D) (Eventually.of_forall hb)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)]
  calc
    _ ≤ (2*Real.pi)⁻¹*(D*(∫ v : ℝ, envelope j (k+n) K v)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ (2*Real.pi)⁻¹*(D*(|∫ v : ℝ, envelope j (k+n) K v|+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hD
      linarith [le_abs_self (∫ v : ℝ, envelope j (k+n) K v)]
    _ = _ := by dsimp [D,lineBound]; ring

lemma exists_scaledJet_large {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (hj : 1 ≤ j) (k m : ℕ) (hm : 1 ≤ m) :
    ∃ D : ℝ, 0 < D ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ y : ℝ, 0 < y →
      ‖GL2ComplexWeight.scaledJet χ j k z y‖ ≤ D*(y/(1+|z.re|)^j)^(-(2*(m : ℝ))) := by
  obtain ⟨C,hC,hpair⟩ := exists_pair_integer_shift hδ j m
  have hc : 0 < 2*(m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨lineBound j k (2*j*m) (2*(m : ℝ)) C (2*(j : ℝ)*(6+δ⁻¹)), lineBound_pos _ _ _ hc.ne' hC _, ?_⟩
  intro q χ z hz y hy
  rw [scaledJet_eq_positive_line χ j hj k hδ hz hy hc]
  have h := norm_scaled_line_le_of_pair χ j hj k (2*j*m) z hy hc.ne' hC.le (hpair χ z hz)
  rw [GL2AFEWeightResidue.scaled_rpow (by positivity : 0 < 1+|z.re|) hy j (-(2*(m : ℝ)))]
  simpa only [neg_mul_neg, mul_assoc] using h

lemma exists_scaledJet_subscale {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ y : ℝ, 0 < y →
      ‖GL2ComplexWeight.scaledJet χ j k z y-GL2AFEWeightDerivative.multiplier k 0‖ ≤
        C*(y/(1+|z.re|)^j)^(δ/2) := by
  obtain ⟨C,hC,hpair⟩ := exists_pair_negative_shift hδ hδ' j
  have hc : -(δ/2) ≠ 0 := neg_ne_zero.mpr (by positivity : δ/2 ≠ 0)
  refine ⟨lineBound j k 0 (-(δ/2)) C (2*(j : ℝ)*(6+(δ/2)⁻¹)),lineBound_pos _ _ _ hc hC _,?_⟩
  intro q χ z hz y hy
  rw [scaledJet_sub_multiplier_eq_negative_line χ j hj k hδ hz hy]
  have hb : ∀ v : ℝ, ‖GL2ComplexWeight.pairRatio χ z (AFEWeight.line (-(δ/2)) v)‖^j ≤
      C*(1+|z.re|)^(-(j : ℝ)*(δ/2))*(1+|v|)^0*Real.exp ((2*(j : ℝ)*(6+(δ/2)⁻¹))*|v|) := by
    intro v
    simpa only [pow_zero,mul_one] using hpair χ z hz v
  have h := norm_scaled_line_le_of_pair χ j hj k 0 z hy hc hC.le hb
  rw [GL2AFEWeightResidue.scaled_rpow (by positivity : 0 < 1+|z.re|) hy j (δ/2)]
  simpa only [neg_neg,mul_assoc] using h

lemma norm_multiplier_zero_le (k : ℕ) : ‖GL2AFEWeightDerivative.multiplier k 0‖ ≤ 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp [GL2AFEWeightDerivative.multiplier_zero]
  · rw [GL2AFEWeightFullDerivative.multiplier_at_zero k hk]
    simp

/-- Uniform full-y decay on every closed interior spectral strip. -/
lemma exists_scaledJet_full_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ y : ℝ, 0 < y →
      ‖GL2ComplexWeight.scaledJet χ j k z y‖ ≤ C*(1+y/(1+|z.re|)^j)^(-A) := by
  obtain ⟨C,hC,hsmall⟩ := exists_scaledJet_subscale hδ hδ' j hj k
  obtain ⟨n,hn⟩ := exists_nat_gt A
  let m : ℕ := n+1
  have hm : 1 ≤ m := by omega
  have hAm : A ≤ 2*(m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨D,hD,hlarge⟩ := exists_scaledJet_large hδ j hj k m hm
  refine ⟨max (1+C) D*2^A,by positivity,?_⟩
  intro q χ z hz y hy
  have hs : ‖GL2ComplexWeight.scaledJet χ j k z y‖ ≤ 1+C*(y/(1+|z.re|)^j)^(δ/2) := by
    have h := norm_le_norm_sub_add (GL2ComplexWeight.scaledJet χ j k z y) (GL2AFEWeightDerivative.multiplier k 0)
    linarith [hsmall χ z hz y hy,norm_multiplier_zero_le k]
  exact GL2AFEWeightResidue.full_decay_of_two_bounds (by positivity) hC.le hD.le (by positivity) hA.le hAm hs (hlarge χ z hz y hy)

/-- Actual normalized derivatives inherit the uniform interior-strip estimate. -/
lemma exists_iteratedDeriv_full_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ), z ∈ closedStrip δ → ∀ y : ℝ, 0 < y →
      y^k*‖iteratedDeriv k (GL2ComplexWeight.weight χ j z) y‖ ≤ C*(1+y/(1+|z.re|)^j)^(-A) := by
  obtain ⟨C,hC,hb⟩ := exists_scaledJet_full_decay hδ hδ' j hj k A hA
  refine ⟨C,hC,?_⟩
  intro q χ z hz y hy
  have h := hb χ z hz y hy
  rw [GL2ComplexWeight.scaledJet_eq_iteratedDeriv χ j hj k (closedStrip_subset hδ hz) hy,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] at h
  exact h

lemma exists_shifted_iteratedDeriv_full_decay {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (j : ℕ) (hj : 1 ≤ j)
    (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (v y : ℝ), 0 < y →
      y^k*‖iteratedDeriv k (GL2ComplexWeight.weight χ j ((v : ℂ)-I*((1/2-δ : ℝ) : ℂ))) y‖ ≤
        C*(1+y/(1+|v|)^j)^(-A) := by
  obtain ⟨C,hC,hb⟩ := exists_iteratedDeriv_full_decay hδ hδ' j hj k A hA
  refine ⟨C,hC,?_⟩
  intro q χ v y hy
  have hz : ((v : ℂ)-I*((1/2-δ : ℝ) : ℂ)) ∈ closedStrip δ := by
    change |((v : ℂ)-I*((1/2-δ : ℝ) : ℂ)).im| ≤ 1/2-δ
    simp only [sub_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add,zero_sub,abs_neg]
    rw [abs_of_pos (by linarith : 0 < 1/2-δ)]
  simpa using hb χ _ hz y hy

end DirichletWeylBound.GL2InteriorWeight
