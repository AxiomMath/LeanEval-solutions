module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoupled
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusBesselTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIKConnection
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSinhSpectralBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortTransform
open Complex MeasureTheory Filter AdmissibleShortCoupled

/-- The actual full-line K integrand, with the original two AFE weights. -/
def minusIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x t : ℝ) : ℂ :=
  MinusBesselTransform.integrand (fun t => AdmissibleShortTest.test T Δ (t:ℂ)) x t*
    GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂

/-- Original short-transform sign constants: PLUS 2i and MINUS 2/pi. -/
def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  if b then (2/(Real.pi:ℂ))*(∫t : ℝ,minusIntegrand χ T Δ y₁ y₂ x t)
  else (2*I)*(∫t : ℝ,integrand χ false T Δ y₁ y₂ x t)

lemma plus_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    transform χ false T Δ y₁ y₂ x=(2*I)*
      VerticalContour.verticalIntegral (rotated χ false 0 0 T Δ y₁ y₂ x) (3/4) := by
  simp only [transform,Bool.false_eq_true,ite_false]
  rw [←contour_shift χ false 0 0 hΔ hDT hy₁ hy₂ hx,
    VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotated_zero]

lemma minus_integrand_connection {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ : ℝ)
    {x : ℝ} (hx : 0<x) (t : ℝ) :
    minusIntegrand χ T Δ y₁ y₂ x t=((Real.pi:ℂ)/(4*I)*(Real.exp |x|:ℂ))*
      (-integrand χ true T Δ y₁ y₂ x (-t)-integrand χ true T Δ y₁ y₂ x t) := by
  have he : I*((2*(-t):ℝ):ℂ)=-(I*((2*t:ℝ):ℂ)) := by push_cast;ring
  unfold minusIntegrand MinusBesselTransform.integrand
  rw [BesselIKConnection.imaginary_connection t hx,
    ←BesselIOrder.exp_mul_dampedI (-(I*(2*t:ℝ))) x,
    ←BesselIOrder.exp_mul_dampedI (I*(2*t:ℝ)) x]
  unfold integrand AdmissibleShortKernel.kernel ShortBesselPolynomial.bessel
  rw [he]
  simp only [ite_true,GL2AFEWeight.weight_neg,mul_neg,Real.cosh_neg,Complex.ofReal_neg,AdmissibleShortTest.even]
  ring

lemma integrable_minus {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    Integrable (minusIntegrand χ T Δ y₁ y₂ x) := by
  have hi := integrable_integrand χ true hΔ hDT hy₁ hy₂ hx
  change Integrable (fun t => minusIntegrand χ T Δ y₁ y₂ x t)
  simp_rw [minus_integrand_connection χ T Δ y₁ y₂ hx]
  exact (hi.comp_neg.neg.sub hi).const_mul _

/-- The original MINUS normalization makes the coefficient i exp(|x|). -/
lemma minus_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    transform χ true T Δ y₁ y₂ x=I*(Real.exp |x|:ℂ)*
      VerticalContour.verticalIntegral (rotated χ true 0 0 T Δ y₁ y₂ x) (3/4) := by
  have hi := integrable_integrand χ true hΔ hDT hy₁ hy₂ hx
  simp only [transform,ite_true]
  simp_rw [minus_integrand_connection χ T Δ y₁ y₂ hx]
  have hn : Integrable (fun t : ℝ => -integrand χ true T Δ y₁ y₂ x (-t)) := hi.comp_neg.neg
  rw [integral_const_mul,integral_sub hn hi,integral_neg,integral_neg_eq_self,
    ←contour_shift χ true 0 0 hΔ hDT hy₁ hy₂ hx,VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotated_zero]
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : I⁻¹=-I := by simp
  field_simp
  simp [I_sq]
  ring

/-- A global PLUS bound, retaining the full line, AFE scales, and x^(3/2). -/
theorem exists_plus_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (T Δ y₁ y₂ x : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<x →
    ‖transform χ false T Δ y₁ y₂ x‖≤C*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_line_bound 0 0
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx
  rw [plus_eq_shift χ hΔ hDT hy₁ hy₂ hx,norm_mul]
  norm_num only [norm_mul,norm_ofNat,norm_I,mul_one]
  exact (mul_le_mul_of_nonneg_left (hb χ false T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx) (by norm_num)).trans_eq (by ring)

/-- The contour bound for MINUS is used only at small argument. -/
theorem exists_minus_small_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (T Δ y₁ y₂ x : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<x → x≤1 →
    ‖transform χ true T Δ y₁ y₂ x‖≤C*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_line_bound 0 0
  refine ⟨Real.exp 1*C,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx hx1
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  rw [minus_eq_shift χ hΔ hDT hy₁ hy₂ hx,norm_mul,norm_mul,norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp 1*(C*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ)) := by
      apply mul_le_mul _ (hb χ true T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx) (by positivity) (by positivity)
      exact Real.exp_le_exp.mpr (by rwa [abs_of_pos hx])
    _ = _ := by ring

lemma exists_real_pair_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (y₁ y₂ t : ℝ),0<y₁ → 0<y₂ →
    ‖GL2AFEWeight.weight χ 1 t y₁‖*‖GL2AFEWeight.weight χ 2 t y₂‖≤
      C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|t|)^6 := by
  obtain ⟨C,hC,hb⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound 0 0
  refine ⟨C,hC,?_⟩
  intro q χ y₁ y₂ t hy₁ hy₂
  have h := hb χ 0 t y₁ y₂ (by constructor <;> norm_num) hy₁ hy₂
  have he : -I*((0:ℂ)+(t:ℂ)*I)=(t:ℂ) := by ring_nf;simp
  rw [Complex.ofReal_zero,he] at h
  change ‖GL2ComplexWeight.weight χ 1 (t:ℂ) y₁‖*‖GL2ComplexWeight.weight χ 2 (t:ℂ) y₂‖≤_ at h
  simpa only [GL2ComplexWeight.weight_real] using h

/-- The direct K bound avoids exponential growth in the large-x range. -/
theorem exists_minus_direct_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (T Δ y₁ y₂ x : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<x →
    ‖transform χ true T Δ y₁ y₂ x‖≤C*Δ*T^8*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(-(1/2):ℝ) := by
  obtain ⟨A,hA,ha⟩ := exists_real_pair_bound
  obtain ⟨B,hB,hb⟩ := AdmissibleShortTest.exists_weighted_moment 8
  let K : ℝ := 2*(Real.exp 1*Real.sqrt Real.pi)
  refine ⟨(2/Real.pi)*K*A*B,by dsimp [K];positivity,?_⟩
  intro q χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  obtain ⟨hi,hh⟩ := hb T Δ hΔ hDT
  let D := K*A*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(-(1/2):ℝ)
  have hd (t : ℝ) : ‖minusIntegrand χ T Δ y₁ y₂ x t‖≤
      D*((1+|t|)^8*‖AdmissibleShortTest.test T Δ (t:ℂ)‖) := by
    have hp := ha χ y₁ y₂ t hy₁ hy₂
    have hk := BesselSinhSpectralBound.norm_multiplier_le hx
      (by positivity : (0:ℝ)≤Real.pi/2) le_rfl t
    rw [BesselSinhSpectralBound.multiplier_boundary] at hk
    dsimp only [BesselSinhSpectralBound.boundConstant] at hk
    change ‖BesselK.K (I*(2*t:ℝ)) x*(Real.sinh (Real.pi*t):ℂ)‖≤K*x^(-(1/2):ℝ)*(1+|t|) at hk
    unfold minusIntegrand MinusBesselTransform.integrand
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ = ‖BesselK.K (I*(2*t:ℝ)) x*(Real.sinh (Real.pi*t):ℂ)‖*|t| *
        ‖AdmissibleShortTest.test T Δ (t:ℂ)‖*(‖GL2AFEWeight.weight χ 1 t y₁‖*‖GL2AFEWeight.weight χ 2 t y₂‖) := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];ring
      _ ≤ (K*x^(-(1/2):ℝ)*(1+|t|))*(1+|t|)*‖AdmissibleShortTest.test T Δ (t:ℂ)‖*
        (A*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|t|)^6) := by
          have hK : 0<K := by dsimp [K];positivity
          gcongr
          linarith
      _ = _ := by dsimp [D];ring
  simp only [transform,ite_true,norm_mul]
  have hn : ‖(2/(Real.pi:ℂ))‖=2/Real.pi := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [hn]
  calc
    _ ≤ (2/Real.pi)*(∫t : ℝ,D*((1+|t|)^8*‖AdmissibleShortTest.test T Δ (t:ℂ)‖)) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi.const_mul D) (Eventually.of_forall hd)) (by positivity)
    _ = (2/Real.pi)*(D*(∫t : ℝ,(1+|t|)^8*‖AdmissibleShortTest.test T Δ (t:ℂ)‖)) := by rw [integral_const_mul]
    _ ≤ (2/Real.pi)*(D*(B*Δ*T^8)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hh (by dsimp [D,K];positivity)
    _ = _ := by dsimp [D];ring

/-- Both actual sign transforms have a global x^(3/2) bound with explicit polynomial losses. -/
theorem exists_bound : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ y₁ y₂ x : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<x →
    ‖transform χ b T Δ y₁ y₂ x‖≤C*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨A,hA,ha⟩ := exists_plus_bound
  obtain ⟨B,hB,hb⟩ := exists_minus_small_bound
  obtain ⟨C,hC,hc⟩ := exists_minus_direct_bound
  refine ⟨A+B+C,by positivity,?_⟩
  intro q χ b T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx
  have hT : 1≤T := hΔ.trans hDT
  cases b
  · apply (ha χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx).trans
    gcongr;linarith
  · by_cases hx1 : x≤1
    · apply (hb χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx hx1).trans
      gcongr;linarith
    · have hx' : 1≤x := (lt_of_not_ge hx1).le
      have hp : x^(-(1/2):ℝ)≤x^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
      apply (hc χ T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx).trans
      gcongr
      · linarith
      · norm_num

end DirichletWeylBound.AdmissibleShortTransform
