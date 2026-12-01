module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitPacketSpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UnitPacketContour
open Complex MeasureTheory Set Filter CenteredExponentialMoments UnitPacketSpectral
open scoped Topology

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (T b y₁ y₂ v : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (spectral χ j l m T b y₁ y₂ v) 0

lemma exists_contour_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T b y₁ y₂ v : ℝ} (hT : 1≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hv : 0≤v) :
    ∃ g : ℝ → ℝ, Integrable g ∧
      (∀ c ∈ Icc (0:ℝ) (1/4), ∀ t : ℝ, ‖spectral χ j l m T b y₁ y₂ v ((c:ℂ)+(t:ℂ)*I)‖≤g t) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := exists_spectral_bound j l m
  have ht := UnitPacketMajorant.tendsto_centered (j+1) b
  refine ⟨fun t => C*base (j+1) (t-b),(UnitPacketMajorant.integrable_centered (j+1) b).const_mul C,?_,?_,?_⟩
  · intro c hc t
    apply (hbound χ T b y₁ y₂ v c t hT hb hy₁ hy₂ hc).trans
    exact mul_le_of_le_one_right (mul_nonneg hC.le (base_nonneg _ _))
      (Real.exp_le_one_iff.mpr (by nlinarith [hc.1]))
  · simpa only [mul_zero] using ht.1.const_mul C
  · simpa only [mul_zero] using ht.2.const_mul C

/-- The shift uses the actual holomorphic density and vanishing horizontal edges. -/
lemma jet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {T b y₁ y₂ v : ℝ} (hT : 1≤T) (hb : |b|≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hv : 0≤v) :
    jet χ j l m T b y₁ y₂ v =
      VerticalContour.verticalIntegral (spectral χ j l m T b y₁ y₂ v) (1/4) := by
  obtain ⟨g,hg,hbound,ht,hbot⟩ := exists_contour_majorant χ j l m hT hb hy₁ hy₂ hv
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1/4)] using differentiableOn_spectral χ j l m T b v hy₁ hy₂
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1/4)] using hbound

lemma exists_jet_bound_nonneg (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T b y₁ y₂ v : ℝ),
      1≤T → |b|≤T → 0<y₁ → 0<y₂ → 0≤v →
      ‖jet χ j l m T b y₁ y₂ v‖≤C*Real.exp (-v/2) := by
  obtain ⟨C,hC,hbound⟩ := exists_spectral_bound j l m
  let M := (∫ t : ℝ, base (j+1) t)+1
  have hM : 0<M := by
    have h0 : (0:ℝ)≤∫ t : ℝ,base (j+1) t := MeasureTheory.integral_nonneg (fun t => base_nonneg (j+1) t)
    dsimp [M]
    linarith
  refine ⟨C*M,mul_pos hC hM,?_⟩
  intro q χ T b y₁ y₂ v hT hb hy₁ hy₂ hv
  rw [jet_eq_shift χ j l m hT hb hy₁ hy₂ hv,VerticalContour.verticalIntegral]
  have hh := norm_integral_le_of_norm_le ((UnitPacketMajorant.integrable_centered (j+1) b).const_mul (C*Real.exp (-v/2)))
    (Eventually.of_forall (fun t => (hbound χ T b y₁ y₂ v (1/4) t hT hb hy₁ hy₂ ⟨by norm_num,le_rfl⟩).trans_eq (by
      rw [show -2*(1/4:ℝ)*v = -v/2 by ring];ring)))
  rw [integral_const_mul,UnitPacketMajorant.integral_centered] at hh
  calc
    _ ≤ (C*Real.exp (-v/2))*M := hh.trans (mul_le_mul_of_nonneg_left (by dsimp [M];linarith) (by positivity))
    _ = _ := by ring

end DirichletWeylBound.UnitPacketContour
