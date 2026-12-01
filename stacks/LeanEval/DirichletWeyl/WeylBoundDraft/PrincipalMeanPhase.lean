module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMeanMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShiftedPrincipalMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinWeightedL1
public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicRatioCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalMeanPhase
open Complex Real MeasureTheory Set ProductMellin CubicPhaseScaling
open scoped ContDiff

/-- Actual scaled phase-weighted principal integral. Both the Mellin scale product
and the normalized cubic phase P*(L0*L1*L2/L3) are retained exactly. -/
theorem exists_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i)
    {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (L : Fin 4 → ℝ), (∀ i, 0 < L i) → ∀ (G : Space 4 → ℂ), ContDiff ℝ ∞ G →
      Function.support G ⊆ box a b → ∀ (η : ℝ → ℂ), ContDiff ℝ ∞ η →
      Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
      (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
      ∀ (P : ℝ), ∀ B E : ℝ,
      0 ≤ B → 0 ≤ E →
      (∀ j ≤ 7, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      (∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (ExponentialPhaseMellin.logAmplitude η) u‖ ≤ E) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) (fun _ => 1-c) v*
        DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) v)‖ ≤
          C*E*B*(∏ i, L i^(1-c))*(q : ℝ)^(c+ε)*(1+|P*ratioScale L|)^(1/2+ε:ℝ) := by
  obtain ⟨Z,hZ,hdual⟩ := PrincipalMeanMellin.exists_bound c ε hc hc2 hε hε1
  obtain ⟨J,hJ,hsp⟩ := MellinWeightedL1.exists_scaled_spatial_bound a b ha (isCompact_singleton (x := fun _ : Fin 4 => 1-c)) 2
  obtain ⟨V,hV,hphase⟩ := ExponentialPhaseMellin.exists_signed_spectrum_envelope hu
  refine ⟨Z*V*J,by positivity,?_⟩
  intro q _ hq χ hχ L hL G hG hs η hη hηs hηone P B E hB hE hb he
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
  obtain ⟨hi,hint⟩ := hsp L hL G hG hs B hB hb (fun _ => 1-c) (mem_singleton _)
  have hgb (t : ℝ) : ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile ηd P) (-t)‖ ≤
      (V*E/(1+|t|)^(1/2 : ℝ))/(1+|t|/(1+|P*κ|))^4 := by
    rw [norm_phase_spectrum_dilate κ P hκ η]
    exact hphase η hη hηs (P*κ) t E hE he
  have hprod : 0 ≤ ∏ i, L i^(1-c) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  have h := hdual q hq χ hχ (MellinScaling.contDiff_dilate L hG)
    (fun i => mul_pos (hL i) (ha i)) (MellinScaling.support_dilate L hL hs)
    hηd (mul_pos hκ (Real.exp_pos _)) hηds hone P
    (J*B*∏ i, L i^(1-c)) (V*E) (1+|P*κ|) (by positivity) (by positivity)
    (by linarith [abs_nonneg (P*κ)]) hi hint hgb
  convert h using 1; ring

/-- The phase cutoff is constructed from the fixed box, so the final constant has
no dependence on an auxiliary cutoff or its derivative norms. -/
theorem exists_fixed_box_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (L : Fin 4 → ℝ), (∀ i, 0 < L i) → ∀ (G : Space 4 → ℂ), ContDiff ℝ ∞ G →
      Function.support G ⊆ box a b → ∀ (P : ℝ), ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 7, ∀ x ∈ box a b, ‖iteratedFDeriv ℝ j G x‖ ≤ B) →
      ‖∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*MellinScaling.dilate L G x) (fun _ => 1-c) v*
        DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) v)‖ ≤
          C*B*(∏ i, L i^(1-c))*(q : ℝ)^(c+ε)*(1+|P*ratioScale L|)^(1/2+ε:ℝ) := by
  obtain ⟨u₀,u₁,η,E,hu,hE,hη,hηs,hηone,he⟩ := CubicRatioCutoff.exists_cutoff a b ha hab
  obtain ⟨D,hD,hbnd⟩ := exists_bound c ε hc hc2 hε hε1 a b ha hu
  refine ⟨D*E,mul_pos hD hE,?_⟩
  intro q _ hq χ hχ L hL G hG hs P B hB hb
  exact hbnd q hq χ hχ L hL G hG hs η hη hηs
    (fun x hx => hηone x (hs hx)) P B E hB hE.le hb he

end DirichletWeylBound.PrincipalMeanPhase
