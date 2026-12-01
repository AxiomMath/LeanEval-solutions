module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortGammaPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.ModifiedIWideContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.WidePlusBessel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortBesselPolynomial
open Complex Set LowPlusBessel BesselIOrder WideBesselScalar

def bessel (b : Bool) (ν : ℂ) (x : ℝ) : ℂ := if b then dampedI ν x else BesselJ.J ν x

def angular (b : Bool) (ν : ℂ) (x : ℝ) : ℂ := if b then dampedAngular ν x else BesselJ.poissonIntegral ν x

lemma bessel_eq (b : Bool) (ν : ℂ) (x : ℝ) :
    bessel b ν x=BesselJ.normalization ν x*angular b ν x := by
  cases b
  · rfl
  · exact dampedI_eq ν x

lemma norm_angular_le (b : Bool) {ν : ℂ} (hν : 0≤ν.re) (x : ℝ) : ‖angular b ν x‖≤Real.pi := by
  cases b
  · exact norm_poissonIntegral_le_pi hν x
  · exact norm_dampedAngular_le hν x

lemma differentiableAt_bessel (b : Bool) {ν : ℂ} (hν : -(1/2:ℝ)<ν.re) {x : ℝ} (hx : 0<x) :
    DifferentiableAt ℂ (fun μ => bessel b μ x) ν := by
  cases b
  · exact differentiableAt_J_order hν hx
  · exact differentiableAt_dampedI_order hν hx

/-- Uniform strip growth with its exact sqrt-cosh factor, sufficient for true exponential tails. -/
theorem exists_bessel_bound : ∃C : ℝ,0<C ∧ ∀(b : Bool)(c u x : ℝ),
    c∈Icc (0:ℝ) (3/4) → 0<x →
    ‖bessel b (2*((c:ℂ)+(u:ℂ)*I)) x‖≤C*x^(2*c)*Real.sqrt (Real.cosh (Real.pi*(2*u))) := by
  obtain ⟨C,hC,hΓ⟩ := ShortGammaPolynomial.exists_inverse_bound
  refine ⟨C*Real.pi/Real.sqrt Real.pi,by positivity,?_⟩
  intro b c u x hc hx
  have hg := hΓ (2*c+1/2) (2*u) (by constructor <;> linarith [hc.1,hc.2])
  have hi := norm_angular_le b (ν:=2*((c:ℂ)+(u:ℂ)*I)) (by simp;linarith [hc.1]) x
  have he : 2*((c:ℂ)+(u:ℂ)*I)+1/2=((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ) := by push_cast;ring
  rw [bessel_eq,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  have hre : (2*((c:ℂ)+(u:ℂ)*I)).re=2*c := by simp
  rw [hre]
  calc
    _ = ((x/2)^(2*c)*‖Gamma (((2*c+1/2:ℝ):ℂ)+I*((2*u:ℝ):ℂ))‖⁻¹/Real.sqrt Real.pi)*
      ‖angular b (2*((c:ℂ)+(u:ℂ)*I)) x‖ := by ring
    _ ≤ (x^(2*c)*(C*Real.sqrt (Real.cosh (Real.pi*(2*u))))/Real.sqrt Real.pi)*Real.pi := by
      gcongr
      · linarith [hc.1]
      · exact div_le_self hx.le (by norm_num : (1:ℝ)≤2)
    _ = _ := by ring

lemma norm_point_le {c : ℝ} (hc : c∈Icc (0:ℝ) (3/4)) (u : ℝ) :
    ‖(c:ℂ)+(u:ℂ)*I‖≤1+|u| := by
  have h := norm_add_le (c:ℂ) ((u:ℂ)*I)
  simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1] at h
  linarith [hc.2]

/-- The Bessel and canceled-Gamma exponential factors cancel across the entire wide strip. -/
theorem exists_canceled_bessel_bound : ∃C : ℝ,0<C ∧ ∀(b : Bool)(c u x : ℝ),
    c∈Icc (0:ℝ) (3/4) → 0<x →
    ‖bessel b (2*((c:ℂ)+(u:ℂ)*I)) x‖*‖(c:ℂ)+(u:ℂ)*I‖*
      ‖canceledRatio ((c:ℂ)+(u:ℂ)*I)‖≤C*x^(2*c)*(1+|u|)^5 := by
  obtain ⟨A,hA,hb⟩ := exists_bessel_bound
  obtain ⟨B,hB,hc⟩ := ShortGammaPolynomial.exists_canceled_bound
  refine ⟨2*A*B,by positivity,?_⟩
  intro b c u x hc' hx
  have hJ := hb b c u x hc' hx
  have hQ := hc c u hc'
  have hw := norm_point_le hc' u
  calc
    _ ≤ (A*x^(2*c)*Real.sqrt (Real.cosh (Real.pi*(2*u))))*(1+|u|)*
      (B*(1+|u|)^4/Real.cosh (Real.pi*u)) := by gcongr
    _ ≤ (A*x^(2*c)*(2*Real.cosh (Real.pi*u)))*(1+|u|)*
      (B*(1+|u|)^4/Real.cosh (Real.pi*u)) := by gcongr;exact sqrt_cosh_two_le u
    _ = _ := by field_simp

end DirichletWeylBound.ShortBesselPolynomial
