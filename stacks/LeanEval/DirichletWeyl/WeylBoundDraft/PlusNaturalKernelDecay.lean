module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalKernelScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshNaturalDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshRepresentation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlusNaturalKernelDecay
open Complex MeasureTheory Set Filter

/-- Natural-y decay and an integrable v-majorant hold simultaneously for the actual amplitude. -/
lemma exists_amplitude_joint_decay (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖PlusCoshAmplitude.amplitude χ T y₁ y₂ v‖ ≤
        C/((1+y₁/T)^A*(1+y₂/T^2)^A)*Real.exp (-|v|/4) := by
  obtain ⟨C₁,hC₁,hb₁⟩ := PlusCoshNaturalDecay.exists_jet_decay (2*A) 0 0 0
  obtain ⟨C₂,hC₂,hb₂⟩ := PlusCoshAmplitude.exists_jet_bound 0 0 0
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  have hT0 : 0<T := by linarith
  have h₁ := hb₁ q χ T y₁ y₂ v hT hy₁ hy₂
  have h₂ := hb₂ χ T y₁ y₂ v hT hy₁ hy₂
  rw [← PlusCoshAmplitude.amplitude_eq_jet χ hT hy₁ hy₂] at h₁ h₂
  simp only [pow_zero,mul_one] at h₁ h₂
  let D : ℝ := (1+y₁/T)^A*(1+y₂/T^2)^A
  have hD : 0<D := by dsimp [D];positivity
  have hn : ‖PlusCoshAmplitude.amplitude χ T y₁ y₂ v‖*D^2 ≤ C₁ := by
    have he : D^2=(1+y₁/T)^(2*A)*(1+y₂/T^2)^(2*A) := by
      dsimp [D];rw [mul_pow,← pow_mul,← pow_mul];congr 1 <;> congr 1 <;> omega
    rw [he]
    apply (le_div_iff₀ (by positivity : 0<(1+y₁/T)^(2*A)*(1+y₂/T^2)^(2*A))).mp
    simpa only [div_div] using h₁
  have he : Real.exp (-|v|/2)=(Real.exp (-|v|/4))^2 := by
    rw [← Real.exp_nat_mul];congr 1;push_cast;ring
  rw [he] at h₂
  have hh := NaturalKernelScalar.interpolate (norm_nonneg _) hD.le (Real.exp_pos _).le hC₁.le hC₂.le hn h₂
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hD).mpr hh

/-- The actual positive-2I full-real spectral transform has natural GL2 decay, uniformly in x>0. -/
theorem exists_transform_decay (A : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
    1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x‖ ≤
        C*T^2/((1+y₁/T)^A*(1+y₂/T^2)^A) := by
  obtain ⟨C,hC,hb⟩ := exists_amplitude_joint_decay A
  refine ⟨16/Real.pi*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0<T := by linarith
  have hd : 0<(1+y₁/T)^A*(1+y₂/T^2)^A := by positivity
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1/4 : ℝ)<0) 0).const_mul
    (C/((1+y₁/T)^A*(1+y₂/T^2)^A))
  have hn := norm_integral_le_of_norm_le hi (show ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(Real.cos (x*Real.cosh v) : ℂ)*PlusCoshAmplitude.amplitude χ T y₁ y₂ v‖ ≤
        C/((1+y₁/T)^A*(1+y₂/T^2)^A)*Real.exp ((-1/4)*v) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ 1*‖PlusCoshAmplitude.amplitude χ T y₁ y₂ v‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul,abs_of_pos (show 0<v from hv),show -v/4=(-1/4 : ℝ)*v by ring] using hb q χ T y₁ y₂ v hT hy₁ hy₂)
  rw [integral_const_mul] at hn
  have he : (∫ v in Ioi (0 : ℝ), Real.exp ((-1/4 : ℝ)*v))=4 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-1/4 : ℝ)<0)]
    norm_num
  rw [he] at hn
  rw [PlusCoshRepresentation.transform_eq_cosh χ hT hy₁ hy₂ hx,norm_mul,norm_mul,
    norm_div,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
  calc
    _ ≤ (4/Real.pi)*T^2*(C/((1+y₁/T)^A*(1+y₂/T^2)^A)*4) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end DirichletWeylBound.PlusNaturalKernelDecay
