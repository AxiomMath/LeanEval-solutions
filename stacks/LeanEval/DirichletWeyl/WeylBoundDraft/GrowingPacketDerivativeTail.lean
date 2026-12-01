module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketCauchy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketDerivativeTail
open Complex Real MeasureTheory Set Filter GrowingPacketCauchy CenteredExponentialMoments
open scoped Topology

/-- This is a restriction of actual derivatives, not a derivative of a sharp cutoff. -/
def remote (T Δ : ℝ) : Set ℝ := {u : ℝ | T/(2*Δ) < |u|}

lemma measurableSet_remote (T Δ : ℝ) : MeasurableSet (remote T Δ) :=
  (isOpen_lt continuous_const continuous_abs).measurableSet

lemma width_absorb (n : ℕ) {Δ R : ℝ} (hΔ : 0≤Δ) (hR : Δ≤R) :
    Δ^n*Real.exp (-R/4)≤8^n*(n.factorial:ℝ)*Real.exp (-R/8) := by
  have hR0 : 0≤R := hΔ.trans hR
  have hf : (0:ℝ)<n.factorial := by positivity
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (R/8) (by positivity) n)
  have hb : Δ^n*Real.exp (-R/8)≤8^n*(n.factorial:ℝ) := by
    calc
      _ ≤ R^n*Real.exp (-R/8) := by gcongr
      _ = 8^n*((R/8)^n*Real.exp (-R/8)) := by rw [div_pow];field_simp
      _ ≤ 8^n*((Real.exp (R/8)*(n.factorial:ℝ))*Real.exp (-R/8)) := by gcongr
      _ = _ := by
        have he : Real.exp (R/8)*Real.exp (-R/8)=1 := by rw [← Real.exp_add,show R/8 + -R/8=0 by ring,Real.exp_zero]
        calc
          _ = 8^n*(n.factorial:ℝ)*(Real.exp (R/8)*Real.exp (-R/8)) := by ring
          _ = _ := by rw [he,mul_one]
  calc
    _ = (Δ^n*Real.exp (-R/8))*Real.exp (-R/8) := by rw [mul_assoc,← Real.exp_add];congr 2;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

lemma exists_remote_derivative_mass (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ : ℝ),
      1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      (∫ u : ℝ,‖(remote T Δ).indicator
        (iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ))) u‖)≤
          C*Δ^(j+n)*Real.exp (-T/(4*Δ)) := by
  obtain ⟨C,hC,hbound⟩ := exists_complex_derivative_bound n j l m
  let M := (∫ u : ℝ,base (j+1) u)+1
  have hM : 0<M := by
    have h0 : (0:ℝ)≤∫ u : ℝ,base (j+1) u := MeasureTheory.integral_nonneg (base_nonneg _)
    dsimp [M]
    linarith
  refine ⟨C*2^(j+1)*2*M,by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0<Δ := by linarith
  obtain ⟨D,hD,hDb⟩ := exists_derivative_mass n j l m
  have hi := (hDb χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂).1.indicator (measurableSet_remote T Δ)
  let K := C*Δ^(j+n)*2^(j+1)*Real.exp (-T/(4*Δ))
  have hK : 0≤K := by dsimp [K];positivity
  have hpoint (u : ℝ) : ‖(remote T Δ).indicator
      (iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ))) u‖≤K*base (j+1) (u/2) := by
    by_cases hu : u∈remote T Δ
    · rw [Set.indicator_of_mem hu,iteratedDeriv_restrict_real χ n j l m T Δ b hΔ hy₁ hy₂]
      apply (hbound χ T Δ b y₁ y₂ u hΔ hΔT hb hy₁ hy₂).trans
      apply (mul_le_mul_of_nonneg_left (GrowingPacketMajorant.base_remote_le (j+1) hu.le)
        (by positivity : 0≤C*Δ^(j+n))).trans_eq
      dsimp [K]
      rw [show -(T/(2*Δ))/2= -T/(4*Δ) by ring]
      ring
    · rw [Set.indicator_of_notMem hu,norm_zero]
      exact mul_nonneg hK (base_nonneg _ _)
  calc
    _ ≤ ∫ u : ℝ,K*base (j+1) (u/2) :=
      integral_mono hi.norm (((integrable_base (j+1)).comp_div (by norm_num : (2:ℝ)≠0)).const_mul K) hpoint
    _ = K*(2*∫ u : ℝ,base (j+1) u) := by rw [integral_const_mul,Measure.integral_comp_div];norm_num
    _ ≤ K*(2*M) := by apply mul_le_mul_of_nonneg_left _ hK;apply mul_le_mul_of_nonneg_left _ (by norm_num);dsimp [M];linarith
    _ = _ := by dsimp [K];ring

/-- Under Delta²≤T every remote scaled spectral derivative has the correct Delta^j scale,
with a genuine exponentially small height/width remainder. -/
theorem exists_sublinear_remote_mass (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ : ℝ),
      1≤Δ →Δ^2≤T →|b|≤T →0<y₁ →0<y₂ →
      (∫ u : ℝ,‖(remote T Δ).indicator
        (iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ))) u‖)≤
          C*Δ^j*Real.exp (-T/(8*Δ)) := by
  obtain ⟨C,hC,hbound⟩ := exists_remote_derivative_mass n j l m
  refine ⟨C*(8^n*(n.factorial:ℝ)),by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0<Δ := by linarith
  have hDT : Δ≤T := by nlinarith
  have hR : Δ≤T/Δ := (le_div_iff₀ hΔ0).mpr (by nlinarith)
  have hh := width_absorb n hΔ0.le hR
  rw [show -(T/Δ)/4= -T/(4*Δ) by ring,show -(T/Δ)/8= -T/(8*Δ) by ring] at hh
  apply (hbound χ T Δ b y₁ y₂ hΔ hDT hb hy₁ hy₂).trans
  rw [pow_add]
  calc
    _ = (C*Δ^j)*(Δ^n*Real.exp (-T/(4*Δ))) := by ring
    _ ≤ (C*Δ^j)*((8^n*(n.factorial:ℝ))*Real.exp (-T/(8*Δ))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end DirichletWeylBound.GrowingPacketDerivativeTail
