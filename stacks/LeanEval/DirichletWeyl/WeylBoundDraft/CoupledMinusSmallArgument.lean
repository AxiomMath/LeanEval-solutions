module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusWideContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedNaturalDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledMinusSmallArgument
open Complex MeasureTheory CoupledPoissonWeight WideBesselScalar

/-- Genuine coupled K-Bessel small-argument decay of exponent 3/2, with every scale loss explicit. -/
theorem exists_transform_bound : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x → x≤1 →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖≤C*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := CoupledMinusWideContour.exists_rotatedJet_line_bound 0 0
  refine ⟨(Real.pi/2)*Real.exp 1*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx hx1
  rw [CoupledMinusWideContour.transform_eq_shifted_line χ hT hy₁ hy₂ hx hx1,norm_mul,norm_mul]
  have hn : ‖(Real.pi:ℂ)*I/2‖=Real.pi/2 := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le]
  rw [hn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (Real.pi/2*Real.exp 1)*(C*x^(3/2:ℝ)*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ)) := by
      apply mul_le_mul _ (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (norm_nonneg _) (by positivity)
      gcongr
      simpa only [abs_of_pos hx] using hx1
    _ = _ := by ring

/-- The actual normalized minus weight gains c^(-3/2); cutoff and square-root coefficient are retained. -/
theorem exists_normalized_bound : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale) (x : Space), 1≤T → 0<d → 0<c → x∈positive →
      besselArgument c x≤1 →
      ‖NormalizedDyadicWeight.minus χ T d c n x‖ ≤
        C*T^7*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ)*
          (x 0*x 1*x 2)^(1/4:ℝ)/c^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_transform_bound
  refine ⟨C*(4*Real.pi)^(3/2:ℝ),by positivity,?_⟩
  intro q _ χ T d c n x hT hd hc hx harg
  have hy₁ := firstVariable_pos (q:=q) hx
  have hy₂ := secondVariable_pos (q:=q) hd hx
  have hb0 := besselArgument_pos hc hx
  have hp : 0<x 0*x 1*x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  have hs : 0<Real.sqrt (x 0*x 1*x 2) := Real.sqrt_pos.mpr hp
  rw [NormalizedNaturalDecay.normalized_minus_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (DyadicMinusBound.value_nonneg n x) hs.le)]
  calc
    _ ≤ (1/Real.sqrt (x 0*x 1*x 2))*
        (C*T^7*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ)*(besselArgument c x)^(3/2:ℝ)) :=
      mul_le_mul (div_le_div_of_nonneg_right (DyadicMinusBound.value_le_one n x) hs.le)
        (hb χ T _ _ _ hT hy₁ hy₂ hb0 harg) (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold besselArgument
      have he := normalization_power hp hc
      calc
        _ = (C*T^7*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ))*
            ((1/Real.sqrt (x 0*x 1*x 2))*(4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c)^(3/2:ℝ)) := by ring
        _ = _ := by rw [he];ring

lemma exists_large_transform_bound : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 1≤x →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖≤C*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := NaturalKernelDecay.exists_pair_decay 2
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx1
  have hT0 : 0<T := by linarith
  have hx : 0<x := by linarith
  have hi : 1+1/x≤2 := by have h := (div_le_one hx).mpr hx1;linarith
  have hden : (y₁/T)^2*(y₂/T^2)^2≤(1+y₁/T)^2*(1+y₂/T^2)^2 := by gcongr <;> linarith
  calc
    _ ≤ ‖CoupledPlusInterior.transform χ T y₁ y₂ x‖+‖CoupledMinusDecay.transform χ T y₁ y₂ x‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    _ ≤ C*T^3*(1+1/x)/((1+y₁/T)^2*(1+y₂/T^2)^2) := hb q χ T y₁ y₂ x hT hy₁ hy₂ hx
    _ ≤ (C*T^3*2)/((y₁/T)^2*(y₂/T^2)^2) := div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
    _ = _ := by rw [Real.rpow_neg hy₁.le,Real.rpow_neg hy₂.le,Real.rpow_two,Real.rpow_two];field_simp

/-- Global actual K-transform bound. This includes the entire modulus range, with explicit T^9 loss. -/
theorem exists_transform_global_bound : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledMinusDecay.transform χ T y₁ y₂ x‖≤C*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := exists_transform_bound
  obtain ⟨C₂,hC₂,hb₂⟩ := exists_large_transform_bound
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  by_cases hx1 : x≤1
  · apply (hb₁ χ T y₁ y₂ x hT hy₁ hy₂ hx hx1).trans
    gcongr <;> linarith
  · have hx' : 1≤x := (lt_of_not_ge hx1).le
    have hp : 1≤x^(3/2:ℝ) := Real.one_le_rpow hx' (by norm_num)
    calc
      _ ≤ C₂*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ) := hb₂ χ T y₁ y₂ x hT hy₁ hy₂ hx'
      _ = C₂*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*1 := by ring
      _ ≤ _ := by gcongr;linarith

/-- Global literal normalized weight bound, preserving the original dyadic value exactly. -/
theorem exists_normalized_global_bound : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale) (x : Space), 1≤T → 0<d → 0<c → x∈positive →
      ‖NormalizedDyadicWeight.minus χ T d c n x‖ ≤
        C*T^9*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ)*
          DyadicPoisson.value n x*(x 0*x 1*x 2)^(1/4:ℝ)/c^(3/2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_transform_global_bound
  refine ⟨C*(4*Real.pi)^(3/2:ℝ),by positivity,?_⟩
  intro q _ χ T d c n x hT hd hc hx
  have hy₁ := firstVariable_pos (q:=q) hx
  have hy₂ := secondVariable_pos (q:=q) hd hx
  have hb0 := besselArgument_pos hc hx
  have hp : 0<x 0*x 1*x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
  have hs : 0<Real.sqrt (x 0*x 1*x 2) := Real.sqrt_pos.mpr hp
  have hv := DyadicMinusBound.value_nonneg n x
  rw [NormalizedNaturalDecay.normalized_minus_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hv hs.le)]
  calc
    _ ≤ (DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2))*
        (C*T^9*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ)*(besselArgument c x)^(3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (hb χ T _ _ _ hT hy₁ hy₂ hb0) (by positivity)
    _ = _ := by
      unfold besselArgument
      have he := normalization_power hp hc
      calc
        _ = (C*T^9*(firstVariable q x)^(-2:ℝ)*(secondVariable q d x)^(-2:ℝ)*DyadicPoisson.value n x)*
            ((1/Real.sqrt (x 0*x 1*x 2))*(4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c)^(3/2:ℝ)) := by ring
        _ = _ := by rw [he];ring

end DirichletWeylBound.CoupledMinusSmallArgument
