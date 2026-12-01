module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalKernelDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInteriorConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NormalizedNaturalDecay
open Complex MeasureTheory CoupledPoissonWeight

lemma normalized_minus_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (x : Space) :
    NormalizedDyadicWeight.minus χ T d c n x =
      ((DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) : ℝ) : ℂ)*
        CoupledMinusDecay.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x) := by
  rw [NormalizedDyadicWeight.minus,NormalizedDyadicWeight.integrated_eq_div_sqrt]
  change DyadicPoisson.minus χ T d c n x / _ = _
  rw [DyadicMinusBound.minus_eq,Complex.ofReal_div]
  ring

lemma norm_pair_le_transforms {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) {x : Space} (hx : ∀i, 1≤x i) :
    ‖NormalizedDyadicWeight.plus χ T d c n x‖+‖NormalizedDyadicWeight.minus χ T d c n x‖ ≤
      ‖CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖+
      ‖CoupledMinusDecay.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖ := by
  have hp : 1≤x 0*x 1*x 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hx 0) (hx 1)) (hx 2)
  have hs : 1≤Real.sqrt (x 0*x 1*x 2) := (Real.one_le_sqrt).mpr hp
  have hs0 : 0<Real.sqrt (x 0*x 1*x 2) := by linarith
  have hv : 0≤DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) :=
    div_nonneg (DyadicMinusBound.value_nonneg n x) hs0.le
  have hv1 : DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) ≤ 1 :=
    (div_le_one hs0).mpr ((DyadicMinusBound.value_le_one n x).trans hs)
  have he := congrArg norm (CoupledPlusInteriorConsumer.normalized_plus_eq χ T d c n x)
  simp only [norm_mul,norm_ofNat,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv] at he
  have hplus : ‖NormalizedDyadicWeight.plus χ T d c n x‖ ≤
      ‖CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖ := by
    have h := mul_le_of_le_one_left (norm_nonneg (CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x))) hv1
    nlinarith [norm_nonneg (NormalizedDyadicWeight.plus χ T d c n x)]
  apply add_le_add hplus
  rw [normalized_minus_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  exact mul_le_of_le_one_left (norm_nonneg _) hv1

/-- The original normalized spatial weights, with the exact square-root coefficient retained. -/
theorem exists_pair_d_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale) (x : Space),
    1≤T → 0<d → 0<c → (∀i,1≤x i) →
      ‖NormalizedDyadicWeight.plus χ T d c n x‖+‖NormalizedDyadicWeight.minus χ T d c n x‖ ≤
        C*T^3*(1+c)*((q : ℝ)*T)^(2*A)/d^(2*A) := by
  obtain ⟨C,hC,hb⟩ := NaturalKernelDecay.exists_pair_decay A
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n x hT hd hc hx
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT0 : 0<T := by linarith
  have hx0 : x∈positive := fun i => zero_lt_one.trans_le (hx i)
  have hy₁ := firstVariable_pos (q:=q) hx0
  have hy₂ := secondVariable_pos (q:=q) hd hx0
  have hxB := besselArgument_pos hc hx0
  have hp : 1≤x 0*x 1*x 2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hx 0) (hx 1)) (hx 2)
  have hs : 1≤Real.sqrt (x 0*x 1*x 2) := Real.one_le_sqrt.mpr hp
  have hinv : 1/besselArgument c x ≤ c := by
    apply (div_le_iff₀ hxB).mpr
    unfold besselArgument
    rw [mul_div_cancel₀ _ hc.ne']
    nlinarith [Real.pi_gt_three]
  have hy : d^2/((q : ℝ)*T)^2 ≤ secondVariable q d x/T^2 := by
    unfold secondVariable
    have hp12 := one_le_mul_of_one_le_of_one_le (hx 1) (hx 2)
    calc
      _ = (d^2/(q : ℝ)^2)/T^2 := by ring
      _ ≤ _ := by gcongr; nlinarith [mul_le_mul_of_nonneg_left hp12 (sq_nonneg d)]
  have hden : (d^2/((q : ℝ)*T)^2)^A ≤
      (1+firstVariable q x/T)^A*(1+secondVariable q d x/T^2)^A := by
    have hleft : 1≤(1+firstVariable q x/T)^A := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have hright : (d^2/((q : ℝ)*T)^2)^A ≤ (1+secondVariable q d x/T^2)^A := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    exact hright.trans (le_mul_of_one_le_left (by positivity) hleft)
  calc
    _ ≤ ‖CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖+
        ‖CoupledMinusDecay.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)‖ :=
      norm_pair_le_transforms χ T d c n hx
    _ ≤ C*T^3*(1+1/besselArgument c x)/((1+firstVariable q x/T)^A*(1+secondVariable q d x/T^2)^A) :=
      hb q χ T _ _ _ hT hy₁ hy₂ hxB
    _ ≤ C*T^3*(1+c)/(d^2/((q : ℝ)*T)^2)^A := by
      apply div_le_div₀ (by positivity) _ (by positivity) hden
      gcongr
    _ = _ := by simp only [div_pow,← pow_mul];field_simp

end DirichletWeylBound.NormalizedNaturalDecay
