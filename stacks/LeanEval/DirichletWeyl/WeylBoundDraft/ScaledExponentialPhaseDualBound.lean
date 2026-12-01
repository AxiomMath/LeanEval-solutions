module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseMellinBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicRatioCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScaledExponentialPhaseDualBound
open Complex Real MeasureTheory Set ProductMellin CubicPhaseScaling
open scoped ContDiff

/-- Actual scaled phase-weighted nonprincipal integral. Both the Mellin scale product
and the normalized cubic phase P*(L0*L1*L2/L3) are retained exactly. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K)
    {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (L : Fin 4 → ℝ), (∀ i, 0 < L i) → ∀ (G : Space 4 → ℂ), ContDiff ℝ ∞ G →
      Function.support G ⊆ box a b → ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η →
      Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
      (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
      ∀ (P : ℝ) (σ : Fin 4 → ℝ), σ ∈ K → (∀ i, r ≤ σ i) → ∀ B E : ℝ,
      0 ≤ B → 0 ≤ E →
      (∀ j ≤ 7, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (ExponentialPhaseMellin.logAmplitude η) u‖ ≤ E) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) σ v*
        SignedHDual.nonprincipal χ w (verticalLine σ v)‖ ≤
          C*E*B*(∏ i, L i^(σ i))*(q : ℝ)^(3/2+ε)*(1+|P*ratioScale L|)^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := PhaseMellinBound.exists_bound hA hprime r ε hr hε hε1
  obtain ⟨J,hJ,hsp⟩ := MellinWeightedL1.exists_scaled_spatial_bound a b ha hK 2
  obtain ⟨V,hV,hphase⟩ := ExponentialPhaseMellin.exists_signed_spectrum_envelope hu
  refine ⟨D*V*J,by positivity,?_⟩
  intro q _ hq χ hχ w L hL G hG hs η hη hηs hηone P σ hσK hσ B E hB hE hb he
  let κ := ratioScale L
  have hκ : 0 < κ := ratioScale_pos hL
  let ηd : ℝ → ℂ := fun y => η (y/κ)
  have hηd : ContDiff ℝ ∞ ηd := hη.comp (contDiff_id.div_const κ)
  have hηds : Function.support ηd ⊆ Icc (κ*Real.exp u₀) (κ*Real.exp u₁) := by
    intro y hy
    have hz := hηs hy
    change Real.exp u₀ ≤ y/κ ∧ y/κ ≤ Real.exp u₁ at hz
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hκ).mp hz.1,
      by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hz.2⟩
  have hone : ∀ x ∈ Function.support (MellinScaling.dilate L G), ηd (CubicPhaseMellin.ratio x) = 1 := by
    intro x hx
    have h := hηone (MellinScaling.scalePoint L x) hx
    simpa only [ratio_scalePoint,ηd,κ] using h
  obtain ⟨hi,hint⟩ := hsp L hL G hG hs B hB hb σ hσK
  have hgb (t : ℝ) : ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile ηd P) (-t)‖ ≤
      (V*E/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+|P*κ|))^4 := by
    rw [norm_phase_spectrum_dilate κ P hκ η]
    exact hphase η hη hηs (P*κ) t E hE he
  have hprod : 0 ≤ ∏ i, L i^(σ i) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  have h := hdual q hq χ hχ w (MellinScaling.dilate L G)
    (fun i => L i*a i) (fun i => L i*b i) (MellinScaling.contDiff_dilate L hG)
    (fun i => mul_pos (hL i) (ha i)) (MellinScaling.support_dilate L hL hs)
    ηd (κ*Real.exp u₀) (κ*Real.exp u₁) hηd (mul_pos hκ (Real.exp_pos _)) hηds hone P σ hσ
    (J*B*∏ i, L i^(σ i)) (V*E) (1+|P*κ|) (by positivity) (by positivity) (by linarith [abs_nonneg (P*κ)]) hi hint hgb
  convert h using 1; ring

/-- The phase cutoff is constructed from the fixed box, so the final constant has
no dependence on an auxiliary cutoff or its derivative norms. -/
theorem exists_fixed_box_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2 < r) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (L : Fin 4 → ℝ), (∀ i, 0 < L i) → ∀ (G : Space 4 → ℂ), ContDiff ℝ ∞ G →
      Function.support G ⊆ box a b → ∀ (P : ℝ) (σ : Fin 4 → ℝ), σ ∈ K →
      (∀ i, r ≤ σ i) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 7, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) σ v*
        SignedHDual.nonprincipal χ w (verticalLine σ v)‖ ≤
          C*B*(∏ i, L i^(σ i))*(q : ℝ)^(3/2+ε)*(1+|P*ratioScale L|)^(1/2+ε) := by
  obtain ⟨u₀,u₁,η,E,hu,hE,hη,hηs,hηone,he⟩ := CubicRatioCutoff.exists_cutoff a b ha hab
  obtain ⟨D,hD,hbnd⟩ := exists_bound hA hprime r ε hr hε hε1 a b ha hK hu
  refine ⟨D*E,mul_pos hD hE,?_⟩
  intro q _ hq χ hχ w L hL G hG hs P σ hσK hσ B hB hb
  exact hbnd q hq χ hχ w L hL G hG hs η hη hηs
    (fun x hx => hηone x (hs hx)) P σ hσK hσ B E hB hE.le hb he

end DirichletWeylBound.ScaledExponentialPhaseDualBound
