module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusWideHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCoupled
open Complex Set MeasureTheory Filter CenteredExponentialMoments
open scoped Topology

/-- Actual cubic AFE weights, with the new admissible short J or damped-I kernel. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ y₁ y₂ x t : ℝ) : ℂ :=
  AdmissibleShortKernel.kernel b T Δ x t*GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂

def rotated {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (l m : ℕ)
    (T Δ y₁ y₂ x : ℝ) (w : ℂ) : ℂ :=
  AdmissibleShortKernel.rotated b T Δ x w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂

lemma rotated_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ y₁ y₂ x u : ℝ) :
    rotated χ b 0 0 T Δ y₁ y₂ x ((0:ℂ)+(u:ℂ)*I)=integrand χ b T Δ y₁ y₂ x u := by
  have he : -I*((0:ℂ)+(u:ℂ)*I)=(u:ℂ) := by ring_nf;simp
  simp only [rotated,he,AdmissibleShortKernel.rotated_zero,integrand]
  change _*GL2ComplexWeight.weight χ 1 (u:ℂ) y₁*GL2ComplexWeight.weight χ 2 (u:ℂ) y₂=_
  rw [GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]

lemma holomorphic {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (l m : ℕ)
    {T Δ y₁ y₂ x : ℝ} (hΔ : 1≤Δ) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    DifferentiableOn ℂ (rotated χ b l m T Δ y₁ y₂ x) {w : ℂ | w.re∈Icc (0:ℝ) (3/4)} := by
  intro w hw
  have hz := GL2WideWeight.closedStrip_subset (CoupledPlusWideHolomorphy.rotated_mem_closedStrip hw)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w (by fun_prop)
  exact (((AdmissibleShortKernel.differentiableOn_rotated b hΔ hx) w hw).mul h₁.differentiableWithinAt).mul h₂.differentiableWithinAt

/-- AFE y-decay and full reciprocal-cosh spectral tails on one genuine wide strip. -/
theorem exists_bound (l m : ℕ) : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ y₁ y₂ x c u : ℝ),1≤Δ → 0<y₁ → 0<y₂ → 0<x → c∈Icc (0:ℝ) (3/4) →
    ‖rotated χ b l m T Δ y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖≤
      C*x^(2*c)/(T^2+1/4)*y₁^(-2:ℝ)*y₂^(-2:ℝ)*paired T Δ 11 u := by
  obtain ⟨A,hA,hk⟩ := AdmissibleShortKernel.exists_rotated_bound
  obtain ⟨B,hB,hw⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound l m
  refine ⟨A*B,by positivity,?_⟩
  intro q χ b T Δ y₁ y₂ x c u hΔ hy₁ hy₂ hx hc
  have h1 := hk b T Δ c u x hΔ hc hx
  have h2 := hw χ c u y₁ y₂ hc hy₁ hy₂
  rw [rotated,norm_mul,norm_mul]
  calc
    _ = ‖AdmissibleShortKernel.rotated b T Δ x ((c:ℂ)+(u:ℂ)*I)‖*
      (‖GL2ComplexWeight.scaledJet χ 1 l (-I*((c:ℂ)+(u:ℂ)*I)) y₁‖*
       ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((c:ℂ)+(u:ℂ)*I)) y₂‖) := by ring
    _ ≤ (A*x^(2*c)/(T^2+1/4)*paired T Δ 5 u)*(B*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6) := by
      exact mul_le_mul h1 h2 (by positivity) (by unfold paired packet;positivity)
    _ = _ := by unfold paired packet;ring

lemma xpower_le {x c : ℝ} (hx : 0<x) (hc : c∈Icc (0:ℝ) (3/4)) : x^(2*c)≤1+x^2 := by
  by_cases h : x≤1
  · exact (Real.rpow_le_one hx.le h (by linarith [hc.1])).trans (by nlinarith [sq_nonneg x])
  · have hx1 : 1≤x := (lt_of_not_ge h).le
    have hp : x^(2*c)≤x^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hc.2])
    rw [Real.rpow_two] at hp
    linarith

/-- A true integrable majorant for every horizontal contour edge, vanishing at both ends. -/
theorem exists_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (l m : ℕ)
    {T Δ y₁ y₂ x : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    ∃g : ℝ→ℝ,Integrable g ∧
      (∀c∈Icc (0:ℝ) (3/4),∀u : ℝ,‖rotated χ b l m T Δ y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖≤g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := exists_bound l m
  obtain ⟨K,hK,hp⟩ := exists_paired_moment 11
  have hT : 1≤T := hΔ.trans hDT
  have hD : 0<Δ := zero_lt_one.trans_le hΔ
  let A := C*(1+x^2)/(T^2+1/4)*y₁^(-2:ℝ)*y₂^(-2:ℝ)
  obtain ⟨ht,hbot⟩ := tendsto_paired hT hD hDT 11
  refine ⟨fun u => A*paired T Δ 11 u,(hp T Δ hT hD hDT).1.const_mul A,?_,?_,?_⟩
  · intro c hc u
    exact (hb χ b T Δ y₁ y₂ x c u hΔ hy₁ hy₂ hx hc).trans (by
      dsimp [A]
      have hp : 0≤paired T Δ 11 u := by unfold paired packet;positivity
      gcongr
      exact xpower_le hx hc)
  · simpa using ht.const_mul A
  · simpa using hbot.const_mul A

/-- Exact Cauchy contour shift for the new test; the half-order point is genuinely removable. -/
theorem contour_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool) (l m : ℕ)
    {T Δ y₁ y₂ x : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    VerticalContour.verticalIntegral (rotated χ b l m T Δ y₁ y₂ x) 0=
      VerticalContour.verticalIntegral (rotated χ b l m T Δ y₁ y₂ x) (3/4) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_majorant χ b l m hΔ hDT hy₁ hy₂ hx
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤3/4)] using holomorphic χ b l m hΔ hy₁ hy₂ hx
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤3/4)] using hb

/-- Original real-line J/damped-I integrands are truly integrable. -/
lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (b : Bool)
    {T Δ y₁ y₂ x : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    Integrable (integrand χ b T Δ y₁ y₂ x) := by
  obtain ⟨g,hg,hb,_,_⟩ := exists_majorant χ b 0 0 hΔ hDT hy₁ hy₂ hx
  have hc : Continuous (fun u : ℝ => rotated χ b 0 0 T Δ y₁ y₂ x ((0:ℂ)+(u:ℂ)*I)) := by
    apply (holomorphic χ b 0 0 hΔ hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  have hi := hg.mono' hc.aestronglyMeasurable (Eventually.of_forall (hb 0 (by norm_num)))
  simpa only [rotated_zero] using hi

/-- The fixed shifted line supplies genuine x^(3/2) decay and explicit polynomial losses. -/
theorem exists_line_bound (l m : ℕ) : ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)
    (b : Bool)(T Δ y₁ y₂ x : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<x →
    ‖VerticalContour.verticalIntegral (rotated χ b l m T Δ y₁ y₂ x) (3/4)‖≤
      C*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ) := by
  obtain ⟨A,hA,hb⟩ := exists_bound l m
  obtain ⟨K,hK,hp⟩ := exists_paired_moment 11
  refine ⟨A*K,by positivity,?_⟩
  intro q χ b T Δ y₁ y₂ x hΔ hDT hy₁ hy₂ hx
  have hT : 1≤T := hΔ.trans hDT
  have hD : 0<Δ := zero_lt_one.trans_le hΔ
  obtain ⟨hi,hh⟩ := hp T Δ hT hD hDT
  let B := A*x^(3/2:ℝ)/(T^2+1/4)*y₁^(-2:ℝ)*y₂^(-2:ℝ)
  have hbound (u : ℝ) : ‖rotated χ b l m T Δ y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)‖≤B*paired T Δ 11 u := by
    simpa only [show (2:ℝ)*(3/4)=3/2 by norm_num,Complex.ofReal_div,Complex.ofReal_ofNat] using
      hb χ b T Δ y₁ y₂ x (3/4) u hΔ hy₁ hy₂ hx (by constructor <;> norm_num)
  rw [VerticalContour.verticalIntegral]
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat]
  calc
    _ ≤ ∫u : ℝ,B*paired T Δ 11 u := norm_integral_le_of_norm_le (hi.const_mul B) (Eventually.of_forall hbound)
    _ = B*(∫u : ℝ,paired T Δ 11 u) := integral_const_mul _ _
    _ ≤ B*(K*Δ*T^11) := mul_le_mul_of_nonneg_left hh (by dsimp [B];positivity)
    _ = ((A*K)*Δ*T^9*y₁^(-2:ℝ)*y₂^(-2:ℝ)*x^(3/2:ℝ))*(T^2/(T^2+1/4)) := by dsimp [B];ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

end DirichletWeylBound.AdmissibleShortCoupled
