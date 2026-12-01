module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalGammaBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2AFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ExceptionalAFEWeight
open Complex MeasureTheory Filter Set
open scoped Topology

/-- The exact real-order central points; no imaginary-order coercion occurs. -/
def centralPoint (ν : ℝ) : ℂ := 1/2+(ν:ℂ)

def pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (z : ℂ) : ℂ :=
  (χ.gammaFactor (centralPoint ν+z)/χ.gammaFactor (centralPoint ν))*
    (χ.gammaFactor (centralPoint (-ν)+z)/χ.gammaFactor (centralPoint (-ν)))

def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν y : ℝ) (z : ℂ) : ℂ :=
  (y:ℂ)^(-z)*pairRatio χ ν z^j*exp (((2*j:ℕ):ℂ)*z^2)/z

/-- The genuine exceptional V_j weight on the standard positive Mellin line. -/
def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν y : ℝ) : ℂ :=
  (((2*Real.pi)⁻¹:ℝ):ℂ)*VerticalContour.verticalIntegral (integrand χ j ν y) 2

lemma central_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {ν : ℝ} (hν : |ν|<1/2) :
    χ.gammaFactor (centralPoint ν)≠0 :=
  (ExceptionalGammaBounds.central_ne_zero χ hν).1

lemma central_re (ν : ℝ) : (centralPoint ν).re=1/2+ν := by simp [centralPoint]

lemma differentiableAt_pairRatio {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ)
    (hν : |ν|<1/2) {z : ℂ} (hz : 0<z.re) : DifferentiableAt ℂ (pairRatio χ ν) z := by
  have hg (u : ℝ) (hu : |u|<1/2) := (AFEWeight.differentiableAt_gammaFactor χ
    (s := centralPoint u+z) (by rw [add_re,central_re]; linarith [(abs_lt.mp hu).1])).comp z
      ((differentiableAt_const (centralPoint u)).add differentiableAt_id)
  exact ((hg ν hν).div_const _).mul ((hg (-ν) (by simpa using hν)).div_const _)

lemma differentiableAt_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (ν : ℝ) (hν : |ν|<1/2) {y : ℝ} (hy : 0<y) {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (integrand χ j ν y) z := by
  have hz0 : z≠0 := by intro he; simp [he] at hz
  have hy0 : (y:ℂ)≠0 := by exact_mod_cast hy.ne'
  exact ((((differentiableAt_id.neg).const_cpow (Or.inl hy0)).mul
    ((differentiableAt_pairRatio χ ν hν hz).pow j)).mul
    (((differentiableAt_id.pow 2).const_mul ((2*j:ℕ):ℂ)).cexp)).div differentiableAt_id hz0

lemma holomorphic_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (ν : ℝ) (hν : |ν|<1/2) {y : ℝ} (hy : 0<y) :
    DifferentiableOn ℂ (integrand χ j ν y) {z | 0<z.re} :=
  fun _ hz => (differentiableAt_integrand χ j ν hν hy hz).differentiableWithinAt

lemma continuous_line_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    (ν : ℝ) (hν : |ν|<1/2) {y c : ℝ} (hy : 0<y) (hc : 0<c) :
    Continuous (fun v : ℝ => integrand χ j ν y (AFEWeight.line c v)) := by
  apply (holomorphic_integrand χ j ν hν hy).continuousOn.comp_continuous
    (by unfold AFEWeight.line; fun_prop)
  intro v
  simpa [AFEWeight.line] using hc

lemma norm_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (ν : ℝ)
    {y : ℝ} (hy : 0<y) (c v : ℝ) :
    ‖integrand χ j ν y (AFEWeight.line c v)‖=
      y^(-c)*‖pairRatio χ ν (AFEWeight.line c v)‖^j*
        Real.exp (2*(j:ℝ)*(c^2-v^2))/‖AFEWeight.line c v‖ := by
  rw [integrand,norm_div,norm_mul,norm_mul,norm_pow,
    Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.norm_exp]
  congr 2
  · simp [AFEWeight.line]
  · congr 1
    simp [AFEWeight.line,pow_two]

/-- A compact positive Mellin strip bounds the real-order Gamma ratio, with order dependence explicit. -/
lemma exists_pair_strip_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ)
    (hν : |ν|<1/2) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0<B ∧ ∀ c ∈ Icc a b, ∀ v : ℝ, ‖pairRatio χ ν (AFEWeight.line c v)‖≤B := by
  obtain ⟨K,hK,hgamma⟩ := ExceptionalGammaBounds.exists_gammaFactor_bound (b := b+1) ha
  have hp : 0<‖χ.gammaFactor (centralPoint ν)‖ := norm_pos_iff.mpr (central_ne_zero χ hν)
  have hm : 0<‖χ.gammaFactor (centralPoint (-ν))‖ :=
    norm_pos_iff.mpr (central_ne_zero χ (by simpa using hν))
  refine ⟨(K/‖χ.gammaFactor (centralPoint ν)‖)*(K/‖χ.gammaFactor (centralPoint (-ν))‖),by positivity,?_⟩
  intro c hc v
  have hg (u : ℝ) (hu : |u|<1/2) : ‖χ.gammaFactor (centralPoint u+AFEWeight.line c v)‖≤K := by
    apply hgamma χ <;> simp only [add_re,central_re,AFEWeight.line,ofReal_re,mul_re,I_re,I_im,ofReal_im,
      zero_mul] <;> linarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2,hc.1,hc.2]
  rw [pairRatio,norm_mul,norm_div,norm_div]
  exact mul_le_mul (div_le_div_of_nonneg_right (hg ν hν) hp.le)
    (div_le_div_of_nonneg_right (hg (-ν) (by simpa using hν)) hm.le)
    (by positivity) (by positivity)

lemma exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (_hj : 1≤j)
    (ν : ℝ) (hν : |ν|<1/2) {y a b : ℝ} (hy : 0<y) (ha : 0<a) (_hab : a≤b) :
    ∃ A : ℝ, 0<A ∧ ∀ c ∈ Icc a b, ∀ v : ℝ,
      ‖integrand χ j ν y (AFEWeight.line c v)‖≤A*GL2AFEWeight.envelope j 0 v := by
  obtain ⟨B,hB,hpair⟩ := exists_pair_strip_bound χ ν hν (b := b) ha
  have hcont : ContinuousOn (fun c : ℝ => y^(-c)*Real.exp (2*(j:ℝ)*c^2)/c) (Icc a b) := by
    apply ContinuousOn.div
      (((Real.continuous_const_rpow hy.ne').comp continuous_neg).mul (by fun_prop)).continuousOn continuousOn_id
    intro c hc
    exact ne_of_gt (ha.trans_le hc.1)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(|M|+1)*B^j,by positivity,?_⟩
  intro c hc v
  have hc0 : 0<c := ha.trans_le hc.1
  have hf : y^(-c)*Real.exp (2*(j:ℝ)*c^2)/c≤|M|+1 := by
    calc
      _ ≤ ‖y^(-c)*Real.exp (2*(j:ℝ)*c^2)/c‖ := le_abs_self _
      _ ≤ M := hM c hc
      _ ≤ _ := by linarith [le_abs_self M]
  have he : Real.exp (-2*(j:ℝ)*v^2)≤GL2AFEWeight.envelope j 0 v := by
    simp only [GL2AFEWeight.envelope,pow_zero,one_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (abs_nonneg v)]
  rw [norm_integrand χ j ν hy]
  calc
    _ ≤ y^(-c)*B^j*Real.exp (2*(j:ℝ)*(c^2-v^2))/‖AFEWeight.line c v‖ := by gcongr; exact hpair c hc v
    _ ≤ y^(-c)*B^j*Real.exp (2*(j:ℝ)*(c^2-v^2))/c :=
      div_le_div_of_nonneg_left (by positivity) hc0 (AFEWeight.realPart_le_norm_line c v)
    _ = (y^(-c)*Real.exp (2*(j:ℝ)*c^2)/c)*B^j*Real.exp (-2*(j:ℝ)*v^2) := by
      rw [show 2*(j:ℝ)*(c^2-v^2)=2*(j:ℝ)*c^2+(-2*(j:ℝ)*v^2) by ring,Real.exp_add]
      ring
    _ ≤ (|M|+1)*B^j*GL2AFEWeight.envelope j 0 v := by gcongr

lemma integrable_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    (ν : ℝ) (hν : |ν|<1/2) {y c : ℝ} (hy : 0<y) (hc : 0<c) :
    Integrable (fun v : ℝ => integrand χ j ν y (AFEWeight.line c v)) := by
  obtain ⟨A,hA,hbound⟩ := exists_strip_majorant χ j hj ν hν hy hc le_rfl
  apply ((GL2AFEWeight.integrable_envelope j 0 hj).const_mul A).mono'
    (continuous_line_integrand χ j ν hν hy hc).aestronglyMeasurable
  exact Eventually.of_forall (hbound c ⟨le_rfl,le_rfl⟩)

lemma positive_line_independent {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    (ν : ℝ) (hν : |ν|<1/2) {y a b : ℝ} (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    VerticalContour.verticalIntegral (integrand χ j ν y) a=
      VerticalContour.verticalIntegral (integrand χ j ν y) b := by
  suffices h : ∀ a b : ℝ, 0<a → a≤b →
      VerticalContour.verticalIntegral (integrand χ j ν y) a=
        VerticalContour.verticalIntegral (integrand χ j ν y) b by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · exact (h b a hb hba).symm
  intro a b ha hab
  obtain ⟨A,hA,hbound⟩ := exists_strip_majorant χ j hj ν hν hy ha hab
  have ht : Tendsto (fun v : ℝ => A*GL2AFEWeight.envelope j 0 v) (cocompact ℝ) (𝓝 0) := by
    simpa using (GL2AFEWeight.envelope_tendsto j 0 hj).const_mul A
  apply VerticalContour.vertical_integral_eq_of_majorant _ a b ?_ _
    ((GL2AFEWeight.integrable_envelope j 0 hj).const_mul A) ?_
    (ht.mono_left atTop_le_cocompact) (ht.mono_left atBot_le_cocompact)
  · apply (holomorphic_integrand χ j ν hν hy).mono
    intro z hz
    change z.re∈uIcc a b at hz
    rw [uIcc_of_le hab] at hz
    exact ha.trans_le hz.1
  · intro c hc v
    rw [uIcc_of_le hab] at hc
    exact hbound c hc v

lemma weight_eq_line {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1≤j)
    (ν : ℝ) (hν : |ν|<1/2) {y c : ℝ} (hy : 0<y) (hc : 0<c) :
    weight χ j ν y=(((2*Real.pi)⁻¹:ℝ):ℂ)*
      VerticalContour.verticalIntegral (integrand χ j ν y) c := by
  rw [weight,positive_line_independent χ j hj ν hν hy (by norm_num : (0:ℝ)<2) hc]

end DirichletWeylBound.ExceptionalAFEWeight
