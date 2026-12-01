module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShell

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierHighShellUniform
open CarrierSlopeBounds CarrierHighShell

/-- High-shell bound with a genuine finite cutoff seminorm interface, uniform in the cutoff. -/
theorem exists_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β) (N : ℕ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    : ∃ C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ →
    Function.support κ ⊆ Icc (-2:ℝ) 2 → (∀w∈tsupport κ,1/2≤|w|) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ R X Xp ξ σ T Δ b Y₁ Y₂ A : ℝ,∀a : Fin 3 → ℝ,
    0<R → R≤1/2 → 0<X → 1≤Xp → 1≤T → 1≤Δ → Δ^2≤T →
    T≤X*R → 4*T≤(lower α/2)*(X*R) → α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S → 0≤A → (∀k≤N,∀u : ℝ,‖iteratedDeriv k κ u‖≤A) →
    ‖∫v : ℝ,κ (v/R)*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)‖≤
      C*A*Xp^(-3/2:ℝ)*R*(T/(X*R))^N*(Δ/T+X/T^2)^N := by
  have hL : 0<lower α/2 := by have := lower_pos hα;positivity
  obtain ⟨C,hC,hb⟩ := CarrierGaussianConsumer.exists_bound N
    (4*Real.pi*β/(lower α/2)+1) hS j l m
  refine ⟨C/((lower α/2))^N,by positivity,?_⟩
  intro κ hκ hs hinner q χ R X Xp ξ σ T Δ b Y₁ Y₂ A a hR hRh hX hXp hT hΔ hDT hTR hhigh hξlo hξhi hσ hbt ha hA hjet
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
  have hh := hb χ κ hκ hs R ((lower α/2)*(X*R)) σ ξ T Δ b Y₁ Y₂ Xp A a
    hR (by linarith) hH hσ hΔ hDT hbt hXp hA ha hr hc hgap hjet
  apply hh.trans
  have hg := gain hL hX hR hT0 hTR (Δ:=Δ)
  calc
    _ ≤ C*A*Xp^(-3/2:ℝ)*R*((T/(X*R)/(lower α/2))*(Δ/T+X/T^2))^N := by gcongr
    _ = _ := by rw [mul_pow,div_pow];ring

end DirichletWeylBound.CarrierHighShellUniform
