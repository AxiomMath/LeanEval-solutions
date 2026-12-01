module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSlopeBounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Set
namespace DirichletWeylBound.CarrierSlopeLocalization
open CarrierSlopeBounds CarrierResidualPhase

/-- A positive uniform slope constant depending only on the compact stationary chart. -/
def constant (α β : ℝ) : ℝ := min (upper β/(upper β+1)) (2*lower α/(lower α+4))

lemma constant_pos {α β : ℝ} (hα : 0<α) (hβ : 0<β) : 0<constant α β := by
  unfold constant
  exact lt_min (div_pos (upper_pos hβ) (by linarith [upper_pos hβ]))
    (div_pos (by linarith [lower_pos hα]) (by linarith [lower_pos hα]))

/-- Exact quantitative T+X|v| nonstationarity outside an explicit T/X annulus. -/
lemma slope_off_annulus {α β X ξ σ b T v : ℝ} (hα : 0<α) (hβ : 0<β) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hv : |v|≤1)
    (hb : |b|=T)
    (hoff : |v|≤T/(upper β*X) ∨ 4*T/(lower α*X)≤|v|) :
    constant α β*(T+X*|v|)≤|slope σ ξ b v| := by
  have hT : 0≤T := hb ▸ abs_nonneg b
  have hY : 0≤X*|v| := mul_nonneg hX.le (abs_nonneg _)
  have hL := lower_pos hα
  have hU := upper_pos hβ
  rcases hoff with hlo|hhi
  · have hu : upper β*(X*|v|)≤T := by
      have := (le_div_iff₀ (mul_pos hU hX)).mp hlo
      nlinarith
    have hs := slope_low hα hX hξlo hξhi hσ hv hb hu
    calc
      _ ≤ (upper β/(upper β+1))*(T+X*|v|) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg hT hY)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith : 0<upper β+1)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hs hU.le]
  · have hl : 4*T≤lower α*(X*|v|) := by
      have := (div_le_iff₀ (mul_pos hL hX)).mp hhi
      nlinarith
    have hs := slope_high hα hX hξlo hξhi hσ hv hb hl
    calc
      _ ≤ (2*lower α/(lower α+4))*(T+X*|v|) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg hT hY)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by linarith : 0<lower α+4)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hl hL.le,
          mul_le_mul_of_nonneg_left hs hL.le]

lemma no_stationary_off_annulus {α β X ξ σ b T v : ℝ}
    (hα : 0<α) (hβ : 0<β) (hX : 0<X) (hT : 0<T)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hv : |v|≤1) (hb : |b|=T)
    (hoff : |v|≤T/(upper β*X) ∨ 4*T/(lower α*X)≤|v|) : deriv (phase σ ξ b) v≠0 := by
  rw [deriv_phase]
  have h := slope_off_annulus hα hβ hX hξlo hξhi hσ hv hb hoff
  exact abs_pos.mp ((mul_pos (constant_pos hα hβ) (by positivity)).trans_le h)

/-- On the fixed radius the exact hyperbolic curvature is uniformly positive. -/
lemma curvature_core {v : ℝ} (hv : |v|≤radius) :
    7/8≤(Real.cosh v)^2-3*(Real.sinh v)^2 := by
  have hs := abs_sinh_upper (hv.trans radius_le_one)
  have hc := Real.cosh_pos 1
  have hsmall : |Real.sinh v|≤1/4 := by
    have h := mul_le_mul_of_nonneg_left hv hc.le
    have he : Real.cosh 1*radius=1/4 := by unfold radius; field_simp
    rw [he] at h
    exact hs.trans h
  nlinarith [Real.cosh_sq_sub_sinh_sq v,sq_abs (Real.sinh v),mul_nonneg (sub_nonneg.mpr hsmall) (show 0≤1/4+|Real.sinh v| by positivity)]

/-- The sign of the actual residual contribution is exactly the sign of σv. -/
lemma sign_transport {σ v : ℝ} (hσ : σ^2=1) :
    (0≤σ*Real.sinh v ↔ 0≤σ*v) ∧ (σ*Real.sinh v≤0 ↔ σ*v≤0) := by
  have hs : σ=1 ∨ σ= -1 := sq_eq_one_iff.mp hσ
  rcases hs with rfl|rfl
  · simpa only [one_mul] using And.intro Real.sinh_nonneg_iff Real.sinh_nonpos_iff
  · simp only [neg_mul,one_mul,neg_nonneg,neg_nonpos]
    exact ⟨Real.sinh_nonpos_iff,Real.sinh_nonneg_iff⟩

/-- Opposite sectors of the positive carrier have no stationary point anywhere. -/
lemma positive_carrier_wrong_sector {σ ξ T v : ℝ} (hσ : σ^2=1) (hξ : 0<ξ)
    (hv : σ*v≤0) (hT : 0≤T) : 2*T≤|slope σ ξ T v| := by
  have hs := (sign_transport hσ).2.mpr hv
  have hm : 4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3≤0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0≤4*Real.pi*ξ by positivity) hs
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith
  unfold CarrierResidualPhase.slope
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Opposite sectors of the negative carrier have no stationary point anywhere. -/
lemma negative_carrier_wrong_sector {σ ξ T v : ℝ} (hσ : σ^2=1) (hξ : 0<ξ)
    (hv : 0≤σ*v) (hT : 0≤T) : 2*T≤|slope σ ξ (-T) v| := by
  have hs := (sign_transport hσ).1.mpr hv
  have hm : 0≤4*Real.pi*σ*ξ*Real.sinh v/(Real.cosh v)^3 := by
    have h := mul_nonneg (show 0≤4*Real.pi*ξ by positivity) hs
    apply div_nonneg _ (by positivity)
    nlinarith
  unfold CarrierResidualPhase.slope
  rw [abs_of_nonneg (by linarith)]
  linarith

end DirichletWeylBound.CarrierSlopeLocalization
