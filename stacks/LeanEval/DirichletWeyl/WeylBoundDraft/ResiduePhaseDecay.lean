module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ResidueSpectralGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseLowerTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpatialJets
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ResiduePhaseDecay
open Complex Real MeasureTheory Set ProductMellin PrincipalResidueStrata PhaseIntegralShear
open CubicPhaseMellin ResidueSpectralGeometry
open scoped ContDiff

/-- Algebraic trace majorant: a fixed spectral coordinate controls the scalar shift. -/
lemma product_majorant (m N : ℕ) {A V U W D E B s z : ℝ}
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hU : 0 < U) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hUW : U ≤ W) (hVup : V ≤ D*W) (hscalar : A*s ≤ E*U^N)
    (hbare : W^(m+N+2)*z ≤ B) :
    A*V^m*s*z ≤ D^m*B*E/U^2 := by
  apply (le_div_iff₀ (pow_pos hU 2)).mpr
  calc
    _ = V^m*(A*s)*U^2*z := by ring
    _ ≤ (D*W)^m*(E*U^N)*U^2*z := by gcongr
    _ = D^m*E*(U^(N+2)*W^m*z) := by rw [mul_pow,pow_add]; ring
    _ ≤ D^m*E*(W^(N+2)*W^m*z) := by gcongr
    _ = D^m*E*(W^(m+N+2)*z) := by rw [show m+N+2=m+(N+2) by omega,pow_add]; ring
    _ ≤ D^m*E*B := mul_le_mul_of_nonneg_left hbare (by positivity)
    _ = _ := by ring

/-- The one-dimensional trace kernel is genuinely integrable. -/
lemma integrable_kernel : Integrable (fun t : ℝ => 1/(1+|t|)^2) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < ((2:ℕ):ℝ))
  simpa only [Real.norm_eq_abs,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using h

/-- Quantitative genuine lower-dimensional Mellin trace decay on each nonempty residue stratum.
The hypotheses are actual scalar and bare Mellin bounds, never support claims. -/
theorem exists_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}, Continuous G →
      (∀ i, 0 < a i) → Function.support G ⊆ box a b →
    ∀ {η : ℝ → ℂ} {l r : ℝ}, ContDiff ℝ ∞ η → 0 < l → Function.support η ⊆ Icc l r →
      (∀ x ∈ Function.support G, η (ratio x) = 1) →
    ∀ (P : ℝ) (N : ℕ) (σ : Fin 4 → ℝ) (S : Finset (Fin 4)), S.Nonempty →
    ∀ B E : ℝ, 0 ≤ B → 0 ≤ E →
      (∀ t : ℝ, |P|^N*‖OneDimensionalMellin.spectrum (phaseProfile η P) t‖ ≤ E*(1+|t|)^N) →
      (∀ v : Space 4, (1+‖v‖)^(m+N+2)*‖verticalSpectrum G (realParts S σ) v‖ ≤ B) →
    ∀ y : Remaining S,
      |P|^N*(1+‖imaginary S y‖)^m*‖mellin (fun x => phase P x*G x) (line S σ y)‖ ≤ C*B*E := by
  let K : ℝ := ∫ t : ℝ, 1/(1+|t|)^2
  have hK : 0 ≤ K := integral_nonneg (fun _ => by positivity)
  let D : ℝ := 1+‖direction‖
  have hD : 0 < D := by dsimp [D]; positivity
  let c : ℝ := ‖(2*π:ℂ)⁻¹‖
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨(1+c)*D^m*(K+1),by positivity,?_⟩
  intro G a b hG ha hs η l r hη hl hηs hone P N σ S hS B E hB hE hscalar hbare y
  let A : ℝ := |P|^N*(1+‖imaginary S y‖)^m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp (t : ℝ) :
      ‖(A:ℂ)*(OneDimensionalMellin.spectrum (phaseProfile η P) t * mellin G (shift (line S σ y) t))‖ ≤
        (D^m*B*E)/(1+|t|)^2 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
    rw [line,shift_verticalLine]
    change A*(_*‖verticalSpectrum G (realParts S σ) (translate (imaginary S y) t)‖) ≤ _
    dsimp only [A]
    have h := product_majorant m N (by positivity : 0 ≤ |P|^N) (by positivity : 0 ≤ 1+‖imaginary S y‖)
      (by positivity : 0 < 1+|t|) (by positivity : 0 ≤ 1+‖translate (imaginary S y) t‖)
      hD.le hE (norm_nonneg _) (norm_nonneg _)
      (by linarith [residue_parameter_le S hS y t]) (residue_ambient_norm_le S hS y t)
      (hscalar t) (hbare (translate (imaginary S y) t))
    convert h using 1; ring
  have hi : Integrable (fun t : ℝ => (D^m*B*E)/(1+|t|)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using integrable_kernel.const_mul (D^m*B*E)
  have hint := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hp)
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hint
  have he : (∫ t : ℝ, (D^m*B*E)/(1+|t|)^2) = D^m*B*E*K := by
    simp only [div_eq_mul_inv,integral_const_mul,K,one_mul]
  rw [he] at hint
  rw [mellin_phase hG ha hs hη hl hηs hone P,norm_mul]
  calc
    _ = c*(A*‖∫ t : ℝ, OneDimensionalMellin.spectrum (phaseProfile η P) t*mellin G (shift (line S σ y) t)‖) := by
      dsimp [c,A]
      ring
    _ ≤ c*(D^m*B*E*K) := mul_le_mul_of_nonneg_left hint hc
    _ ≤ (1+c)*(D^m*B*E*(K+1)) := by gcongr <;> linarith
    _ = _ := by ring

end DirichletWeylBound.ResiduePhaseDecay
