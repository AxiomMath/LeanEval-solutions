module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLocalizedAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeUScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSmoothPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierPacketConsumer
open AdmissibleShortGaussianPhysical

/-- The literal residual factor and original carrier equal the actual physical oscillator. -/
lemma factor_carrier (σ ξ b v : ℝ) :
    CoshResidualPhase.factor (σ*ξ) v*ShortPacketIdentity.centerPhase (-1) b v=
      CarrierResidualPhase.osc σ ξ b v := by
  unfold CoshResidualPhase.factor ShortPacketIdentity.centerPhase CarrierResidualPhase.osc CarrierResidualPhase.phase
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Actual packet application. Only the finite genuine physical-amplitude jet envelope remains
conditional here; the nonlinear phase, reciprocal, partition cutoff and repeated IBP are proved. -/
theorem exists_bound (n : ℕ) (B : ℝ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (κ : ℝ → ℂ),
    ContDiff ℝ ∞ κ → Function.support κ ⊆ Icc (-2:ℝ) 2 →
    ∀ R H σ ξ T Δ b Y₁ Y₂ X A M : ℝ, ∀ a : Fin 3 → ℝ,
    0<R → R≤1 → 0<H → 1≤Δ → Δ^2≤T → |b|=T → 0<X → 0≤A → 0≤M →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    (∀ k≤n, ∀ u : ℝ, ‖iteratedDeriv k κ u‖≤A) →
    (∀ k≤n, ∀ v∈Icc (-2*R) (2*R),
      ‖iteratedDeriv k (physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a) v‖≤M*X^(-3/2:ℝ)*Δ^k) →
    ‖∫ v : ℝ, κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
        (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*A*M*X^(-3/2:ℝ)*R*((1+Δ*R)/(H*R))^n := by
  obtain ⟨C,hC,hb⟩ := CarrierLocalizedAmplitude.exists_bound n B
  refine ⟨C,hC,?_⟩
  intro q χ j l m κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X A M a hR hR1 hH hΔ hDT hbt hX hA hM hr hc hgap hk hj
  have hDT' : Δ≤T := by nlinarith
  have hp := contDiff_physical χ j l m σ (by norm_num : (-1:ℝ)^2=1) hΔ hDT' hbt.le hX Y₁ Y₂ a
  have h := hb κ (physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a) hκ hp hs
    R H σ ξ b Δ A (M*X^(-3/2:ℝ)) hR hR1 hH (by linarith) hA (by positivity) hr hc hgap hk hj
  have he (v : ℝ) : κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)=
      κ (v/R)*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v*CarrierResidualPhase.osc σ ξ b v := by
    rw [←factor_carrier]
    ring
  simp_rw [he]
  exact h.trans_eq (by ring)

/-- The first actual physical derivative is already available: this literal one-step packet bound
has no amplitude-estimate premise. Higher orders use the explicit finite-jet interface above. -/
theorem exists_first_bound (B : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (κ : ℝ → ℂ),
    ContDiff ℝ ∞ κ → Function.support κ ⊆ Icc (-2:ℝ) 2 →
    ∀ R H σ ξ T Δ b Y₁ Y₂ X A : ℝ, ∀ a : Fin 3 → ℝ,
    0<R → R≤1 → 0<H → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → 0≤A → a∈S →
    |4*Real.pi*σ*ξ*R/H|≤B → |-2*b/H|≤B →
    (∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v|) →
    (∀ k≤1, ∀ u : ℝ, ‖iteratedDeriv k κ u‖≤A) →
    ‖∫ v : ℝ, κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
        (ShortPacketIdentity.centerPhase (-1) b v*physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a v)‖≤
      C*A*X^(-3/2:ℝ)*R*((1+Δ*R)/(H*R)) := by
  obtain ⟨C,hC,hb⟩ := exists_bound 1 B
  obtain ⟨D,hD,hp⟩ := AdmissibleShortGaussianPhysical.exists_bound (-2) 2 hS 0 j l m
  refine ⟨C*D,by positivity,?_⟩
  intro q χ κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X A a hR hR1 hH hσ hΔ hDT hbt hX hA ha hr hc hgap hk
  have hj (k : ℕ) (hk : k≤1) (v : ℝ) (hv : v∈Icc (-2*R) (2*R)) :
      ‖iteratedDeriv k (physical χ j l m σ (-1) T Δ b Y₁ Y₂ X a) v‖≤D*X^(-3/2:ℝ)*Δ^k := by
    have hv' : v∈Icc (-2:ℝ) 2 := ⟨by nlinarith [hv.1],by nlinarith [hv.2]⟩
    have h := hp χ σ (-1) T Δ b Y₁ Y₂ X a hσ (by norm_num) hΔ hDT hbt hX ha v hv'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · simpa only [iteratedDeriv_zero,pow_zero,mul_one,div_one] using h.1
    · simpa only [iteratedDeriv_one,pow_one,pow_zero,div_one,mul_assoc,mul_comm,mul_left_comm] using h.2
  have h := hb χ j l m κ hκ hs R H σ ξ T Δ b Y₁ Y₂ X A D a
    hR hR1 hH hΔ hDT hbt (by linarith) hA hD.le hr hc hgap hk hj
  exact h.trans_eq (by rw [pow_one];ring)

/-- Geometric cutoff support discharges the slope hypothesis from the actual annulus theorem. -/
lemma geometric_slope {κ : ℝ → ℂ} (hκ : Function.support κ ⊆ Icc (-2:ℝ) 2)
    {α β X ξ σ b T R H : ℝ} (hα : 0<α) (hβ : 0<β) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hb : |b|=T)
    (hR : 0<R) (hRhalf : R≤1/2)
    (hH : H≤2*CarrierSlopeLocalization.constant α β*T)
    (hoff : ∀ u∈tsupport κ,
      |R*u|≤T/(CarrierSlopeBounds.upper β*X) ∨ 4*T/(CarrierSlopeBounds.lower α*X)≤|R*u|) :
    ∀ v : ℝ, v/R∈tsupport κ → H/2≤|CarrierResidualPhase.slope σ ξ b v| := by
  intro v hv
  have hs : tsupport κ ⊆ Icc (-2:ℝ) 2 := closure_minimal hκ isClosed_Icc
  have hu := abs_le.mpr (hs hv)
  rw [abs_div,abs_of_pos hR] at hu
  have hv1 : |v|≤1 := by have := (div_le_iff₀ hR).mp hu;nlinarith
  have he : R*(v/R)=v := mul_div_cancel₀ v hR.ne'
  have hf := hoff (v/R) hv
  rw [he] at hf
  have hh := CarrierSlopeLocalization.slope_off_annulus hα hβ hX hξlo hξhi hσ hv1 hb hf
  have hp := mul_nonneg (CarrierSlopeLocalization.constant_pos hα hβ).le (mul_nonneg hX.le (abs_nonneg v))
  nlinarith

end DirichletWeylBound.CarrierPacketConsumer
