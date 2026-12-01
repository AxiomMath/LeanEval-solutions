module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpatialJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinScaling
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinWeightedL1
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

/-- A radial seminorm of order n+d+1 controls the actual weighted L1 norm in dimension d. -/
theorem exists_radial_bound (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Space d → ℂ), AEStronglyMeasurable W →
      ∀ B : ℝ, 0 ≤ B → (∀ u, (1+‖u‖)^(n+d+1)*‖W u‖ ≤ B) →
      Integrable (fun u : Space d => (1+‖u‖)^n*‖W u‖) ∧
      (∫ u : Space d, (1+‖u‖)^n*‖W u‖) ≤ C*B := by
  let v : Space d → ℝ := fun u => (1+‖u‖)^(-((d+1 : ℕ) : ℝ))
  have hv : Integrable v := integrable_one_add_norm
    (by simp : (Module.finrank ℝ (Space d) : ℝ) < ((d+1 : ℕ) : ℝ))
  have hvn : 0 ≤ ∫ u, v u := integral_nonneg (fun u => by dsimp [v]; positivity)
  refine ⟨1+∫ u, v u,by positivity,?_⟩
  intro W hW B hB hb
  have hp (u : Space d) : (1+‖u‖)^n*‖W u‖ ≤ B*v u := by
    dsimp [v]
    rw [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+‖u‖)^(d+1))).mpr
    calc
      _ = (1+‖u‖)^(n+d+1)*‖W u‖ := by rw [show n+d+1=n+(d+1) by omega,pow_add]; ring
      _ ≤ B := hb u
  have hm : AEStronglyMeasurable (fun u : Space d => (1+‖u‖)^n*‖W u‖) :=
    ((continuous_const.add continuous_norm).pow n).aestronglyMeasurable.mul hW.norm
  have hi := (hv.const_mul B).mono' hm (Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_of_nonneg (by positivity)]; exact hp u))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u : Space d, B*v u := integral_mono hi (hv.const_mul B) hp
    _ = B*(∫ u, v u) := integral_const_mul _ _
    _ ≤ (1+∫ u, v u)*B := by nlinarith

/-- Constants precede the profile: finite spatial derivatives control weighted Mellin L1 uniformly on compact real parts. -/
theorem exists_spatial_bound {d : ℕ} (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Space d → ℂ), ContDiff ℝ ∞ f →
      Function.support f ⊆ box a b → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ n+d+1, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ σ ∈ K, Integrable (fun u : Space d => (1+‖u‖)^n*‖verticalSpectrum f σ u‖) ∧
      (∫ u : Space d, (1+‖u‖)^n*‖verticalSpectrum f σ u‖) ≤ C*B := by
  obtain ⟨D,hD,hsp⟩ := MellinSpatialJets.exists_vertical_bound a b ha hK (n+d+1)
  obtain ⟨J,hJ,hrad⟩ := exists_radial_bound d n
  refine ⟨J*D,mul_pos hJ hD,?_⟩
  intro f hf hs B hB hb σ hσ
  obtain ⟨hi,hbnd⟩ := hrad (verticalSpectrum f σ)
    (integrable_verticalSpectrum hf ha hs σ).aestronglyMeasurable (D*B) (by positivity)
    (hsp f hf hs B hB hb σ hσ)
  exact ⟨hi,by simpa only [mul_assoc] using hbnd⟩

/-- Positive anisotropic dilation contributes exactly the product of real scale powers. -/
theorem exists_scaled_spatial_bound {d : ℕ} (a b : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Fin d → ℝ), (∀ i, 0 < L i) →
      ∀ (f : Space d → ℂ), ContDiff ℝ ∞ f →
      Function.support f ⊆ box a b → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ n+d+1, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      ∀ σ ∈ K, Integrable (fun u : Space d => (1+‖u‖)^n*‖verticalSpectrum (MellinScaling.dilate L f) σ u‖) ∧
      (∫ u : Space d, (1+‖u‖)^n*‖verticalSpectrum (MellinScaling.dilate L f) σ u‖) ≤
        C*B*∏ i, L i^(σ i) := by
  obtain ⟨C,hC,hbnd⟩ := exists_spatial_bound a b ha hK n
  refine ⟨C,hC,?_⟩
  intro L hL f hf hs B hB hb σ hσ
  obtain ⟨hi,hint⟩ := hbnd f hf hs B hB hb σ hσ
  have he (u : Space d) : (1+‖u‖)^n*‖verticalSpectrum (MellinScaling.dilate L f) σ u‖ =
      (∏ i, L i^(σ i))*((1+‖u‖)^n*‖verticalSpectrum f σ u‖) := by
    rw [MellinScaling.norm_vertical_dilate L hL f σ u]
    ring
  simp_rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (∏ i, L i^(σ i))*(C*B) := mul_le_mul_of_nonneg_left hint (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _))
    _ = _ := by ring

end DirichletWeylBound.MellinWeightedL1
