module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGaussianConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierLowScaled
open CarrierSlopeBounds

/-- The genuine low carrier estimate at the smaller scale d*T/X. This includes the middle
X comparable to T band, since only d*T/X<=1/2 is required. -/
theorem exists_bound {α β d : ℝ} (hα : 0<α) (hβ : 0<β) (hd : 0<d)
    (hlow : 2*upper β*d≤1) (n : ℕ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ ψ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support κ⊆Icc (-2:ℝ) 2) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀R₀ X Xp ξ σ T Δ b Y₁ Y₂ : ℝ,∀a : Fin 3 → ℝ,
    0<R₀ → d*R₀≤1/2 → X*R₀=T → 0<X → 1≤Xp → 1≤T → 1≤Δ → Δ^2≤T →
    α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S →
    ‖∫v : ℝ,(κ (v/(d*R₀))*ψ v)*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)‖≤
      C*Xp^(-3/2:ℝ)*R₀*(Δ/T+(1/d)*X/T^2)^n := by
  obtain ⟨C,hC,hb⟩ := CarrierGaussianConsumer.exists_bound n (4*Real.pi*β*d+2) hS j l m
  obtain ⟨A,hA,ha⟩ := CarrierShellCutoff.exists_bound hκ hψ hs n
  refine ⟨C*A*d,by positivity,?_⟩
  intro q χ R₀ X Xp ξ σ T Δ b Y₁ Y₂ a hR₀ hRh hscale hX hXp hT hΔ hDT hξlo hξhi hσ hbt haS
  have hR : 0<d*R₀ := by positivity
  have hT0 : 0<T := by linarith
  have hξ : 0<ξ := (mul_pos hα hX).trans_le hξlo
  have hσabs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have hr : |4*Real.pi*σ*ξ*(d*R₀)/T|≤4*Real.pi*β*d+2 := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hT0,abs_of_pos hR,abs_of_pos hξ,
      hσabs,abs_of_pos (by positivity : 0<4*Real.pi),mul_one]
    have hh : ξ*(d*R₀)≤β*d*T := by
      calc
        _ ≤ (β*X)*(d*R₀) := mul_le_mul_of_nonneg_right hξhi hR.le
        _ = β*d*T := by rw [←hscale];ring
    have hh' : 4*Real.pi*ξ*(d*R₀)/T≤4*Real.pi*β*d := by
      apply (div_le_iff₀ hT0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤4*Real.pi by positivity)]
    linarith
  have hc : |-2*b/T|≤4*Real.pi*β*d+2 := by
    rw [abs_div,abs_mul,abs_of_pos hT0,hbt]
    norm_num
    rw [mul_div_cancel_right₀ _ hT0.ne']
    have : 0≤4*Real.pi*β*d := by positivity
    linarith
  have hgap (v : ℝ) (hv : v/(d*R₀)∈tsupport (CarrierShellCutoff.cutoff κ ψ (d*R₀))) :
      T/2≤|CarrierResidualPhase.slope σ ξ b v| := by
    have hu := closure_minimal hs isClosed_Icc (CarrierShellCutoff.tsupport_subset κ ψ (d*R₀) hv)
    have hav : |v|≤2*(d*R₀) := by
      have hh := abs_le.mpr hu
      rw [abs_div,abs_of_pos hR] at hh
      exact (div_le_iff₀ hR).mp hh
    have hv1 : |v|≤1 := by linarith
    have hlo : upper β*(X*|v|)≤T := by
      calc
        _ ≤ upper β*(X*(2*(d*R₀))) := by gcongr;exact (upper_pos hβ).le
        _ = (2*upper β*d)*T := by rw [←hscale];ring
        _ ≤ T := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlow hT0.le
    exact (by linarith : T/2≤T).trans (slope_low hα hX hξlo hξhi hσ hv1 hbt hlo)
  have hh := hb χ (CarrierShellCutoff.cutoff κ ψ (d*R₀)) (CarrierShellCutoff.smooth hκ hψ _)
    ((CarrierShellCutoff.support κ ψ _).trans hs) (d*R₀) T σ ξ T Δ b Y₁ Y₂ Xp A a
    hR (by linarith) hT0 hσ hΔ hDT hbt hXp hA.le haS hr hc hgap (ha _ ⟨hR.le,by linarith⟩)
  rw [show ((1+Δ*(d*R₀))/(T*(d*R₀)))=Δ/T+(1/d)*X/T^2 by rw [←hscale];field_simp;ring] at hh
  simpa only [CarrierShellCutoff.scaled κ ψ hR.ne',mul_assoc,mul_left_comm,mul_comm] using hh

end DirichletWeylBound.CarrierLowScaled
