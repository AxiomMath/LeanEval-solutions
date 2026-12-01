module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Set
namespace DirichletWeylBound.CarrierSlopeBounds

/-- One explicit fixed physical radius, independent of all conductor and spectral parameters. -/
def radius : ℝ := 1/(4*Real.cosh 1)

def lower (α : ℝ) : ℝ := 4*Real.pi*α/(Real.cosh 1)^3
def upper (β : ℝ) : ℝ := 4*Real.pi*β*Real.cosh 1

lemma radius_pos : 0<radius := by unfold radius; positivity
lemma radius_le_one : radius≤1 := by
  unfold radius
  apply (div_le_one (by positivity : 0<4*Real.cosh 1)).mpr
  linarith [Real.one_le_cosh 1]

lemma abs_sinh_upper {v : ℝ} (hv : |v|≤1) : |Real.sinh v|≤Real.cosh 1*|v| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x∈Icc (-1:ℝ) 1) => Real.differentiable_sinh x)
    (fun x (hx : x∈Icc (-1:ℝ) 1) => show ‖deriv Real.sinh x‖≤Real.cosh 1 from by
      rw [Real.deriv_sinh,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
      exact Real.cosh_le_cosh.mpr (by simpa using abs_le.mpr hx))
    (convex_Icc (-1:ℝ) 1) (x:=0) (y:=v) (by norm_num) (abs_le.mp hv)
  simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs] using h

lemma abs_sinh_lower (v : ℝ) : |v|≤|Real.sinh v| := by
  rw [Real.abs_sinh]
  exact Real.self_le_sinh_iff.mpr (abs_nonneg _)

lemma kernel_bounds {v : ℝ} (hv : |v|≤1) :
    |v|/(Real.cosh 1)^3≤|Real.sinh v/(Real.cosh v)^3| ∧
    |Real.sinh v/(Real.cosh v)^3|≤Real.cosh 1*|v| := by
  rw [abs_div,abs_pow,abs_of_pos (Real.cosh_pos v)]
  have hc : Real.cosh v≤Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hv)
  constructor
  · exact div_le_div₀ (by positivity) (abs_sinh_lower v) (by positivity)
      (pow_le_pow_left₀ (Real.cosh_pos v).le hc 3)
  · exact (div_le_self (abs_nonneg _) (one_le_pow₀ (Real.one_le_cosh v))).trans (abs_sinh_upper hv)

lemma lower_pos {α : ℝ} (hα : 0<α) : 0<lower α := by unfold lower; positivity
lemma upper_pos {β : ℝ} (hβ : 0<β) : 0<upper β := by unfold upper; positivity

/-- Both sides of the true physical residual slope are linear in X|v| on the fixed chart. -/
lemma main_bounds {α β X ξ σ v : ℝ} (hα : 0<α) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hv : |v|≤1) :
    lower α*(X*|v|)≤|4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3| ∧
    |4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3|≤upper β*(X*|v|) := by
  have hξ : 0<ξ := lt_of_lt_of_le (mul_pos hα hX) hξlo
  have hβ : 0<β := by nlinarith
  have hs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have he : |4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3|=
      4*Real.pi*ξ*|Real.sinh v/(Real.cosh v)^3| := by
    rw [show 4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3=
      (4*Real.pi*ξ)*σ*(Real.sinh v/(Real.cosh v)^3) by ring,
      abs_mul,abs_mul,hs,abs_of_pos (by positivity : 0<4*Real.pi*ξ),mul_one]
  rw [he]
  obtain ⟨hl,hu⟩ := kernel_bounds hv
  constructor
  · calc
      _ = (4*Real.pi*(α*X))*(|v|/(Real.cosh 1)^3) := by unfold lower; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hξlo (by positivity)) hl (by positivity) (by positivity)
  · calc
      _ ≤ (4*Real.pi*(β*X))*(Real.cosh 1*|v|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hξhi (by positivity)) hu (by positivity) (by positivity)
      _ = _ := by unfold upper; ring

/-- No stationary point can occur in the central region below the physical T/X scale. -/
lemma slope_low {α β X ξ σ b T v : ℝ} (hα : 0<α) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hv : |v|≤1)
    (hb : |b|=T) (hlow : upper β*(X*|v|)≤T) :
    T≤|CarrierResidualPhase.slope σ ξ b v| := by
  have hm := (main_bounds hα hX hξlo hξhi hσ hv).2
  have h := abs_sub (4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3)
    (CarrierResidualPhase.slope σ ξ b v)
  rw [CarrierResidualPhase.slope,sub_sub_cancel,abs_mul,hb] at h
  norm_num at h
  unfold CarrierResidualPhase.slope
  linarith

/-- Above the physical T/X scale, the nonlinear slope dominates both original carriers. -/
lemma slope_high {α β X ξ σ b T v : ℝ} (hα : 0<α) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hv : |v|≤1)
    (hb : |b|=T) (hhigh : 4*T≤lower α*(X*|v|)) :
    lower α*(X*|v|)/2≤|CarrierResidualPhase.slope σ ξ b v| := by
  have hm := (main_bounds hα hX hξlo hξhi hσ hv).1
  have h := abs_add_le (CarrierResidualPhase.slope σ ξ b v) (2*b)
  rw [CarrierResidualPhase.slope,sub_add_cancel,abs_mul,hb] at h
  norm_num at h
  unfold CarrierResidualPhase.slope
  linarith

end DirichletWeylBound.CarrierSlopeBounds
