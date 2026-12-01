module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicNumerology
open Real

/-- Exact conductor cancellation from the Annals §13 outer factor and shifted H product.
The surviving dyadic epsilon loss and U/V factor are retained explicitly. -/
theorem conductor_cancellation {q C M : ℝ} (hq : 0<q) (hC : 0<C) (hM : 0<M)
    (Δ T U V δ ε : ℝ) :
    (Δ*T/(q*sqrt C*sqrt M))*((M*C/q)^(1/2+δ)*q^(3/2+ε)*U^(1+ε)/V)=
      Δ*T*(M*C/q)^δ*q^ε*(U^(1+ε)/V) := by
  have hMC : 0<M*C/q := by positivity
  rw [Real.rpow_add hMC,Real.rpow_add hq,
    show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq,Real.rpow_one,
    ←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,Real.sqrt_div (mul_nonneg hM.le hC.le),
    Real.sqrt_mul hM.le]
  have hsC : sqrt C≠0 := (Real.sqrt_pos.mpr hC).ne'
  have hsM : sqrt M≠0 := (Real.sqrt_pos.mpr hM).ne'
  have hsq : sqrt q≠0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp

/-- The literal choice V=T,U=T²/X has its advertised gain in the actual oscillatory range. -/
theorem UV_gain {T X Δ : ℝ} (hT : 0<T) (hX : 0<X) (hΔ : 0<Δ)
    (δ : ℝ) (hXrange : Δ^(1-δ)*T≤X) :
    (T^2/X)/T≤Δ^(-1+δ) := by
  have hp : 0<Δ^(1-δ) := Real.rpow_pos_of_pos hΔ _
  have he : Δ^(-1+δ)=(Δ^(1-δ))⁻¹ := by
    rw [show (-1+δ)=-(1-δ) by ring,Real.rpow_neg hΔ.le]
  rw [he]
  calc
    (T^2/X)/T=T/X := by field_simp
    _ ≤ (Δ^(1-δ))⁻¹ := by
      rw [←one_div,div_le_div_iff₀ hX hp]
      nlinarith

/-- The user-specified short width lies between one and sqrt(T), including epsilon0=1/2. -/
theorem short_width {T ε0 : ℝ} (hT : 1≤T) (hε0 : 0<ε0) (hε01 : ε0≤1/2) :
    1≤T^ε0 ∧ T^ε0≤sqrt T := by
  refine ⟨Real.one_le_rpow hT hε0.le,?_⟩
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hT hε01

/-- Taking the actual width Delta=T^epsilon0 makes the UV gain exactly a T power. -/
theorem width_gain {T X ε0 : ℝ} (hT : 1≤T) (hX : 0<X) (δ : ℝ)
    (hXrange : (T^ε0)^(1-δ)*T≤X) :
    (T^2/X)/T≤T^(ε0*(-1+δ)) := by
  have hT0 : 0<T := by linarith
  have h := UV_gain hT0 hX (Real.rpow_pos_of_pos hT0 _) δ hXrange
  rwa [←Real.rpow_mul hT0.le] at h

end DirichletWeylBound.AnisotropicNumerology
