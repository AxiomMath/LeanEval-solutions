module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGaussianConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeQScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierHighShell
open CarrierSlopeBounds

/-- A genuine shell above the stationary annulus has slope on its own XR scale. -/
lemma slope {α β X ξ σ b T R v : ℝ} (hα : 0<α) (hX : 0<X)
    (hξlo : α*X≤ξ) (hξhi : ξ≤β*X) (hσ : σ^2=1) (hb : |b|=T)
    (hR : 0<R) (hRh : R≤1/2) (hv : 1/2≤|v/R| ∧ |v/R|≤2)
    (hhigh : 4*T≤(lower α/2)*(X*R)) :
    (lower α/2)*(X*R)/2≤|CarrierResidualPhase.slope σ ξ b v| := by
  have hL := (lower_pos hα).le
  have he : |v/R|=|v|/R := by rw [abs_div,abs_of_pos hR]
  have hvlo : R/2≤|v| := by have := hv.1;rw [he,le_div_iff₀ hR] at this;nlinarith
  have hvhi : |v|≤2*R := (div_le_iff₀ hR).mp (he ▸ hv.2)
  have hh : (lower α/2)*(X*R)≤lower α*(X*|v|) := by
    have h := mul_le_mul_of_nonneg_left hvlo (mul_nonneg hL hX.le)
    nlinarith
  exact (div_le_div_of_nonneg_right hh (by norm_num)).trans
    (slope_high hα hX hξlo hξhi hσ (by linarith) hb (hhigh.trans hh))

/-- Exact shell gain improves by T/(XR) relative to the natural T/X scale. -/
lemma gain {L X R T Δ : ℝ} (hL : 0<L) (hX : 0<X) (hR : 0<R) (hT : 0<T)
    (hTR : T≤X*R) :
    (1+Δ*R)/((L*(X*R))*R)≤(T/(X*R)/L)*(Δ/T+X/T^2) := by
  have h : 0≤X*R-T := by linarith
  have he : (T/(X*R)/L)*(Δ/T+X/T^2)-(1+Δ*R)/((L*(X*R))*R)=
      (X*R-T)/(L*X*T*R^2) := by field_simp;ring
  have hn : 0≤(X*R-T)/(L*X*T*R^2) := by positivity
  linarith

/-- Actual high-shell Gaussian bound with the geometric shell factor explicit.
All Gaussian, carrier and fixed cutoff jets are constructed; phase/spatial scales stay distinct. -/
theorem exists_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β) (N : ℕ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hinner : ∀w∈tsupport κ,1/2≤|w|) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ R X Xp ξ σ T Δ b Y₁ Y₂ : ℝ,∀a : Fin 3 → ℝ,
    0<R → R≤1/2 → 0<X → 1≤Xp → 1≤T → 1≤Δ → Δ^2≤T →
    T≤X*R → 4*T≤(lower α/2)*(X*R) → α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S →
    ‖∫v : ℝ,κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)‖≤
      C*Xp^(-3/2:ℝ)*R*(T/(X*R))^N*(Δ/T+X/T^2)^N := by
  have hL : 0<lower α/2 := by have := lower_pos hα;positivity
  obtain ⟨C,hC,hb⟩ := CarrierGaussianConsumer.exists_fixed_cutoff_bound N
    (4*Real.pi*β/(lower α/2)+1) hS j l m κ hκ hs
  refine ⟨C/((lower α/2))^N,by positivity,?_⟩
  intro q χ R X Xp ξ σ T Δ b Y₁ Y₂ a hR hRh hX hXp hT hΔ hDT hTR hhigh hξlo hξhi hσ hbt ha
  have hT0 : 0<T := by linarith
  have hH : 0<(lower α/2)*(X*R) := by positivity
  have hξ : 0<ξ := (mul_pos hα hX).trans_le hξlo
  have habs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have hr : |4*Real.pi*σ*ξ*R/((lower α/2)*(X*R))|≤4*Real.pi*β/(lower α/2)+1 := by
    have he : 4*Real.pi*σ*ξ*R/((lower α/2)*(X*R))=4*Real.pi*σ*(ξ/X)/(lower α/2) := by field_simp
    rw [he,abs_div,abs_mul,abs_mul,abs_of_pos hL,abs_of_pos (by positivity : 0<4*Real.pi),habs,
      abs_of_pos (div_pos hξ hX),mul_one]
    have hh := (div_le_iff₀ hX).mpr hξhi
    have hh' : 4*Real.pi*(ξ/X)/(lower α/2)≤4*Real.pi*β/(lower α/2) := by gcongr
    linarith
  have hc : |-2*b/((lower α/2)*(X*R))|≤4*Real.pi*β/(lower α/2)+1 := by
    rw [abs_div,abs_mul,abs_of_pos hH,hbt]
    norm_num
    have hh : 2*T/((lower α/2)*(X*R))≤1 := (div_le_one hH).mpr (by linarith)
    have hp : 0≤4*Real.pi*β/(lower α/2) := by positivity
    linarith
  have hgap (v : ℝ) (hv : v/R∈tsupport κ) : (lower α/2)*(X*R)/2≤|CarrierResidualPhase.slope σ ξ b v| := by
    have hh : v/R∈Icc (-2:ℝ) 2 := closure_minimal hs isClosed_Icc hv
    exact slope hα hX hξlo hξhi hσ hbt hR hRh ⟨hinner _ hv,abs_le.mpr hh⟩ hhigh
  have hh := hb χ R ((lower α/2)*(X*R)) σ ξ T Δ b Y₁ Y₂ Xp a
    hR (by linarith) hH hσ hΔ hDT hbt hXp ha hr hc hgap
  apply hh.trans
  have hg := gain hL hX hR hT0 hTR (Δ:=Δ)
  calc
    _ ≤ C*Xp^(-3/2:ℝ)*R*((T/(X*R)/(lower α/2))*(Δ/T+X/T^2))^N := by gcongr
    _ = _ := by rw [mul_pow,div_pow];ring

end DirichletWeylBound.CarrierHighShell
