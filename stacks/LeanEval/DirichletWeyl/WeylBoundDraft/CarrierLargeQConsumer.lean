module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeQScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGaussianConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierLargeQConsumer
open CarrierSlopeBounds

/-- The genuine normalized off-annulus cutoff gives a T/2 slope gap at R=T/X. -/
lemma natural_slope {κ : ℝ → ℂ} (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    {α β X ξ σ b T v : ℝ} (hα : 0<α) (hβ : 0<β) (hT : 0<T) (hX : 2*T≤X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hb : |b|=T)
    (hoff : ∀ u∈tsupport κ, |u|≤1/upper β ∨ 4/lower α≤|u|)
    (hvκ : v/(T/X)∈tsupport κ) : T/2≤|CarrierResidualPhase.slope σ ξ b v| := by
  have hX0 : 0<X := by linarith
  have hR : 0<T/X := div_pos hT hX0
  have hscale : X*|v|=T*|v/(T/X)| := by
    rw [abs_div,abs_of_pos hR]
    field_simp
  have huv : |v/(T/X)|≤2 := abs_le.mpr ((closure_minimal hs isClosed_Icc) hvκ)
  have hv : |v|≤1 := by nlinarith
  rcases hoff _ hvκ with hlo|hhi
  · have hu : upper β*|v/(T/X)|≤1 := by
      have := (le_div_iff₀ (upper_pos hβ)).mp hlo
      nlinarith
    have hslope := slope_low hα hX0 hξlo hξhi hσ hv hb (by rw [hscale];nlinarith)
    linarith
  · have hl : 4≤lower α*|v/(T/X)| := by
      have := (div_le_iff₀ (lower_pos hα)).mp hhi
      nlinarith
    have hhigh : 4*T≤lower α*(X*|v|) := by rw [hscale];nlinarith
    have hslope := slope_high hα hX0 hξlo hξhi hσ hv hb hhigh
    linarith

/-- A literal compact off-annulus Gaussian carrier has arbitrary Q-saving in the large-U
regime. No amplitude derivative estimate or transformed-error estimate is assumed. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ u∈tsupport κ, |u|≤1/upper β ∨ 4/lower α≤|u|) :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ Q T Δ X ξ σ b Y₁ Y₂ : ℝ, ∀ a : Fin 3 → ℝ,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → 1≤X → 2*T≤X → Q^θ≤T^2/X →
    α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S →
    ‖∫v : ℝ, κ (v/(T/X))*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*X^(-3/2:ℝ)*(T/X)*Q^(-M) := by
  obtain ⟨n,hn⟩ := CarrierLargeQScale.exists_order_bound hθ M
  obtain ⟨C,hC,hb⟩ := CarrierGaussianConsumer.exists_fixed_cutoff_bound n (4*Real.pi*β+2) hS j l m κ hκ hs
  refine ⟨C*2^n,by positivity,?_⟩
  intro q χ Q T Δ X ξ σ b Y₁ Y₂ a hQ hT hΔ hDT hX hXT hU hξlo hξhi hσ hbt ha
  have hT0 : 0<T := by linarith
  have hX0 : 0<X := by linarith
  have hξ0 : 0<ξ := (mul_pos hα hX0).trans_le hξlo
  have hR : 0<T/X := div_pos hT0 hX0
  have hR1 : T/X≤1 := (div_le_one hX0).mpr (by linarith)
  have habs : |σ|=1 := by
    rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;> norm_num
  have hr : |4*Real.pi*σ*ξ*(T/X)/T|≤4*Real.pi*β+2 := by
    have he : 4*Real.pi*σ*ξ*(T/X)/T=4*Real.pi*σ*(ξ/X) := by field_simp
    rw [he,abs_mul,abs_mul,abs_of_pos (by positivity : 0<4*Real.pi),habs,
      abs_of_pos (div_pos hξ0 hX0),mul_one]
    have := (div_le_iff₀ hX0).mpr hξhi
    nlinarith [Real.pi_pos]
  have hc : |-2*b/T|≤4*Real.pi*β+2 := by
    rw [abs_div,abs_mul,abs_of_pos hT0,hbt]
    norm_num
    rw [mul_div_cancel_right₀ 2 hT0.ne']
    nlinarith [mul_pos Real.pi_pos hβ]
  have hgap (v : ℝ) (hv : v/(T/X)∈tsupport κ) : T/2≤|CarrierResidualPhase.slope σ ξ b v| :=
    natural_slope hs hα hβ hT0 hXT hξlo hξhi hσ hbt hoff hv
  have hh := hb χ (T/X) T σ ξ T Δ b Y₁ Y₂ X a hR hR1 hT0 hσ hΔ hDT hbt hX ha hr hc hgap
  have he : (1+Δ*(T/X))/(T*(T/X))=Δ/T+X/T^2 := by field_simp;ring
  rw [he] at hh
  apply hh.trans
  have hn' := hn Q T Δ X hQ hT (by linarith) hX hDT hU
  exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0≤C*X^(-3/2:ℝ)*(T/X))).trans_eq (by ring)

end DirichletWeylBound.CarrierLargeQConsumer
