module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketSpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketContour
open Complex MeasureTheory Set Filter CenteredExponentialMoments GrowingPacketSpectral
open scoped Topology

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T Δ b y₁ y₂ v : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (spectral χ j l m T Δ b y₁ y₂ v) 0

lemma exists_contour_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ b y₁ y₂ v : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hv : 0≤v) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0:ℝ) (1/4), ∀ t : ℝ, ‖spectral χ j l m T Δ b y₁ y₂ v ((c:ℂ)+(t:ℂ)*I)‖≤g t) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := exists_spectral_bound j l m
  have ht := GrowingPacketMajorant.tendsto_scaled (j+1) b (show 0<Δ by linarith)
  refine ⟨fun t => C*(Δ^j/Δ)*base (j+1) ((t-b)/Δ),(GrowingPacketMajorant.integrable_scaled (j+1) b (show 0<Δ by linarith)).const_mul (C*(Δ^j/Δ)),?_,?_,?_⟩
  · intro c hc t
    apply (hbound χ T Δ b y₁ y₂ v c t hΔ hΔT hb hy₁ hy₂ (by rw [abs_of_nonneg hc.1];exact hc.2)).trans
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (base_nonneg _ _))
      (Real.exp_le_one_iff.mpr (by nlinarith [hc.1]))
  · simpa only [mul_zero] using ht.1.const_mul (C*(Δ^j/Δ))
  · simpa only [mul_zero] using ht.2.const_mul (C*(Δ^j/Δ))

/-- The shift uses the actual holomorphic density and vanishing horizontal edges. -/
lemma jet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T Δ b y₁ y₂ v : ℝ} (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hv : 0≤v) :
    jet χ j l m T Δ b y₁ y₂ v =
      VerticalContour.verticalIntegral (spectral χ j l m T Δ b y₁ y₂ v) (1/4) := by
  obtain ⟨g,hg,hbound,ht,hbot⟩ := exists_contour_majorant χ j l m hΔ hΔT hb hy₁ hy₂ hv
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · apply (differentiableOn_spectral χ j l m T Δ b v hΔ hy₁ hy₂).mono
    intro w hw
    rw [mem_ofPred_eq,uIcc_of_le (by norm_num : (0:ℝ)≤1/4)] at hw
    change |w.re|≤1/4
    rw [abs_of_nonneg hw.1]
    exact hw.2
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1/4)] using hbound

lemma exists_jet_bound_nonneg (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ v : ℝ),
      1≤Δ → Δ≤T → |b|≤T → 0<y₁ → 0<y₂ → 0≤v →
      ‖jet χ j l m T Δ b y₁ y₂ v‖≤C*Δ^j*Real.exp (-v/2) := by
  obtain ⟨C,hC,hbound⟩ := exists_spectral_bound j l m
  let M := (∫ t : ℝ, base (j+1) t)+1
  have hM : 0<M := by
    have h0 : (0:ℝ)≤∫ t : ℝ,base (j+1) t := MeasureTheory.integral_nonneg (fun t => base_nonneg (j+1) t)
    dsimp [M]
    linarith
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro q χ T Δ b y₁ y₂ v hΔ hΔT hb hy₁ hy₂ hv
  rw [jet_eq_shift χ j l m hΔ hΔT hb hy₁ hy₂ hv,VerticalContour.verticalIntegral]
  have hh := norm_integral_le_of_norm_le ((GrowingPacketMajorant.integrable_scaled (j+1) b (show 0<Δ by linarith)).const_mul (C*(Δ^j/Δ)*Real.exp (-v/2)))
    (Eventually.of_forall (fun t => (hbound χ T Δ b y₁ y₂ v (1/4) t hΔ hΔT hb hy₁ hy₂ (by norm_num)).trans_eq (by
      rw [show -2*(1/4:ℝ)*v = -v/2 by ring];ring)))
  rw [integral_const_mul,integral_rescaled_base (show 0<Δ by linarith)] at hh
  calc
    _ ≤ (C*(Δ^j/Δ)*Real.exp (-v/2))*(Δ*M) := hh.trans (mul_le_mul_of_nonneg_left (by apply mul_le_mul_of_nonneg_left _ (by linarith);dsimp [M];linarith) (by positivity))
    _ = _ := by
      have hΔ0 : Δ≠0 := by linarith
      field_simp

end DirichletWeylBound.GrowingPacketContour
