module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierScaledReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSupportIBP
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierNonstationaryIBP
open CarrierResidualPhase CarrierScaledReciprocal

lemma normalized_slope {R H : ℝ} (_hH : H≠0) (σ ξ b u : ℝ) :
    (4*Real.pi*σ*ξ*R/H)*kernel R u+(-2*b/H)=CarrierResidualPhase.slope σ ξ b (R*u)/H := by
  rw [show (4*Real.pi*σ*ξ*R/H)*kernel R u=(4*Real.pi*σ*ξ/H)*(R*kernel R u) by ring,
    kernel_identity]
  unfold CarrierResidualPhase.slope
  ring

lemma deriv_scaled_phase (σ ξ b R u : ℝ) :
    deriv (fun u => phase σ ξ b (R*u)) u=R*CarrierResidualPhase.slope σ ξ b (R*u) := by
  have h := (hasDerivAt_phase σ ξ b (R*u)).comp u ((hasDerivAt_id u).const_mul R)
  change HasDerivAt (fun u : ℝ => phase σ ξ b (R*u))
    (CarrierResidualPhase.slope σ ξ b (R*u)*(R*1)) u at h
  simpa only [mul_one,mul_comm] using h.deriv

lemma rescale (a : ℝ → ℂ) (σ ξ b : ℝ) {R : ℝ} (hR : 0<R) :
    (∫ v : ℝ, a v*osc σ ξ b v)=
      (R:ℂ)*∫ u : ℝ, a (R*u)*osc σ ξ b (R*u) := by
  have h := Measure.integral_comp_mul_left (fun v => a v*osc σ ξ b v) R
  rw [abs_of_pos (inv_pos.mpr hR),Complex.real_smul] at h
  rw [h,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hR.ne',Complex.ofReal_one,one_mul]

/-- Arbitrarily many genuine integrations by parts on the actual physical phase.
Only finitely many actual amplitude derivatives are assumed; reciprocal derivatives are proved
uniformly. Every physical rescaling factor and the exact oscillation H*R are retained. -/
theorem exists_bound (n : ℕ) (B : ℝ) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → ∀ R H σ ξ b Δ M : ℝ,
    0<R → R≤1 → 0<H → 0≤Δ → 0≤M →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (Function.support a ⊆ Icc (-2*R) (2*R)) →
    (∀ v∈tsupport a, H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    (∀ j≤n, ∀ v∈Icc (-2*R) (2*R), ‖iteratedDeriv j a v‖≤M*Δ^j) →
    ‖∫ v : ℝ, a v*osc σ ξ b v‖≤C*M*R*((1+Δ*R)/(H*R))^n := by
  obtain ⟨D,hD,hDb⟩ := exists_derivative_bound n B
  let C := 6*CompactPartialIBP.jetConstant n 0 D+1
  have hD0 : 0≤D := by linarith
  have hC : 0<C := by dsimp [C]; linarith [CompactPartialIBP.jetConstant_nonneg n 0 hD0]
  refine ⟨C,hC,?_⟩
  intro a ha R H σ ξ b Δ M hR hR1 hH hΔ hM hr hc hs hgap hj
  let w : ℝ → ℂ := coefficient R (4*Real.pi*σ*ξ*R/H) (-2*b/H)
  let ar : ℝ → ℂ := fun u => a (R*u)
  let φ : ℝ → ℝ := fun u => phase σ ξ b (R*u)
  have hw : ContDiff ℝ ∞ w := smooth_coefficient _ _ _
  have har : ContDiff ℝ ∞ ar := ha.comp (by fun_prop)
  have hφ : ContDiff ℝ ∞ φ := (smooth_phase σ ξ b).comp (by fun_prop)
  have hsar : Function.support ar ⊆ Icc (-2:ℝ) 2 := by
    intro u hu
    have h := hs hu
    constructor <;> nlinarith [h.1,h.2]
  have hcomp : tsupport ar ⊆ (fun u : ℝ => R*u) ⁻¹' tsupport a := by
    apply closure_minimal _ ((isClosed_tsupport a).preimage (by fun_prop))
    intro u hu
    exact subset_closure hu
  have hid (u : ℝ) (hu : u∈tsupport ar) : w u*(deriv φ u : ℝ)=(H*R:ℝ) := by
    have hg := hgap (R*u) (hcomp hu)
    have hg' : 1/2≤|(4*Real.pi*σ*ξ*R/H)*kernel R u+(-2*b/H)| := by
      rw [normalized_slope hH.ne',abs_div,abs_of_pos hH]
      exact (le_div_iff₀ hH).mpr (by linarith)
    have hi := coefficient_identity hg'
    rw [normalized_slope hH.ne'] at hi
    change w u*((CarrierResidualPhase.slope σ ξ b (R*u)/H:ℝ):ℂ)=1 at hi
    dsimp [φ]
    rw [deriv_scaled_phase,Complex.ofReal_mul]
    have hh : (H:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hH.ne'
    push_cast at hi ⊢
    field_simp at hi
    linear_combination (R:ℂ)*hi
  have hwB (j : ℕ) (hj : j≤n) (u : ℝ) (hu : u∈Icc (-2:ℝ) 2) : ‖iteratedDeriv j w u‖≤D :=
    hDb R _ _ (by rw [abs_of_pos hR];exact hR1) hr hc j hj u (abs_le.mpr hu)
  have haB (j : ℕ) (hjn : j≤n) (u : ℝ) (hu : u∈Icc (-2:ℝ) 2) :
      ‖iteratedDeriv j ar u‖≤M*(1+Δ*R)^n := by
    change ‖iteratedDeriv j (fun u => a (R*u)) u‖≤_
    rw [iteratedDeriv_comp_const_smul (ha.of_le (by simp)) R,norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hR]
    calc
      _ ≤ R^j*(M*Δ^j) := mul_le_mul_of_nonneg_left (hj j hjn (R*u) (by constructor <;> nlinarith [hu.1,hu.2])) (by positivity)
      _ = M*(Δ*R)^j := by rw [mul_pow]; ring
      _ ≤ M*(1+Δ*R)^n := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact (pow_le_pow_left₀ (by positivity) (by linarith : Δ*R≤1+Δ*R) j).trans
          (pow_le_pow_right₀ (by nlinarith [mul_nonneg hΔ hR.le] : 1≤1+Δ*R) hjn)
  have h := CarrierSupportIBP.norm_integral_le n 1 (H*R) D (M*(1+Δ*R)^n)
    (by norm_num : (-2:ℝ)≤2) hφ hw har hsar hD0 (by positivity) hwB haB hid (by positivity)
  have he : CompactPartialIBP.J 0 1 φ w ar=∫ u : ℝ, ar u*osc σ ξ b (R*u) := by
    unfold CompactPartialIBP.J CompactPartialIBP.jet CompactPartialIBP.osc φ osc
    simp only [Complex.ofReal_one,mul_one]
    congr 1
    funext u
    ring
  rw [he] at h
  rw [rescale a σ ξ b hR,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  calc
    _ ≤ R*((2-(-2)+2)*CompactPartialIBP.jetConstant n 0 D*(M*(1+Δ*R)^n)/|1*(H*R)|^n) :=
      mul_le_mul_of_nonneg_left h hR.le
    _ = (6*CompactPartialIBP.jetConstant n 0 D)*M*R*((1+Δ*R)/(H*R))^n := by
      rw [one_mul,abs_of_pos (mul_pos hH hR),div_pow]
      ring
    _ ≤ C*M*R*((1+Δ*R)/(H*R))^n := by
      dsimp [C]
      gcongr
      linarith

/-- The cutoff derivative cost is explicit: at R=T/X and H=T, the gain is Δ/T+X/T². -/
lemma natural_gain {T X : ℝ} (hT : T≠0) (hX : X≠0) (Δ : ℝ) :
    (1+Δ*(T/X))/(T*(T/X))=Δ/T+X/T^2 := by
  field_simp
  ring

end DirichletWeylBound.CarrierNonstationaryIBP
