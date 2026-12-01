module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShiftedPrincipalMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhaseSeparatedDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.EnvelopedDualIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalMeanMellin
open Complex Real MeasureTheory Set ProductMellin
open scoped ContDiff

/-- Exact full principal phase separation on a fixed pole-free line. The polynomial
bound is used only for Fubini; the quantitative estimate below uses true zeta means. -/
theorem phase_identity {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 1/2)
    {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hG : ContDiff ℝ ∞ G) (ha : ∀ i, 0 < a i) (hs : Function.support G ⊆ box a b)
    {η : ℝ → ℂ} {l r : ℝ} (hη : ContDiff ℝ ∞ η) (hl : 0 < l)
    (hηs : Function.support η ⊆ Icc l r)
    (hone : ∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) (P : ℝ) :
    (∫ v : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) (fun _ => 1-c) v*
      DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) v)) =
      (2*π : ℂ)⁻¹ * ∫ u : Space 4, verticalSpectrum G (fun _ => 1-c) u *
        ∫ t : ℝ, OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)*
          DualAllPrimes.principal χ (DualLProduct.verticalSlice (fun _ => 1-c) u.ofLp t) := by
  obtain ⟨D,hD,hb⟩ := ShiftedPrincipalMultiplier.exists_bound c 1 hc hc2 (by norm_num)
  have hpoly (u : Space 4) : ‖DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) u)‖ ≤
      (D*(q:ℝ)^(c+1))*(1+‖u‖)^4 := by
    apply (hb q hq χ hχ u).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by norm_num; linarith)
  rw [CubicPhaseMellin.phase_mul_eq η P hone]
  simpa only [PhaseSeparatedDual.translate_verticalSlice] using PhaseSeparatedDual.integral_mul_ratio
    hG ha hs (CubicPhaseMellin.contDiff_phaseProfile hη P) hl
    ((CubicPhaseMellin.support_phaseProfile η P).trans hηs) (fun _ => 1-c)
    (ShiftedPrincipalMultiplier.continuous_line hq χ hχ c hc hc2) (by positivity) 4 hpoly

/-- The actual phase Mellin integral costs q^(c+epsilon), one sharp scalar mass,
and two powers of free Mellin offsets. Both scalar tails are retained. -/
theorem exists_bound (c ε : ℝ) (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ {G : Space 4 → ℂ} {a b : Fin 4 → ℝ}, ContDiff ℝ ∞ G →
      (∀ i, 0 < a i) → Function.support G ⊆ box a b →
      ∀ {η : ℝ → ℂ} {l r : ℝ}, ContDiff ℝ ∞ η → 0 < l → Function.support η ⊆ Icc l r →
      (∀ x ∈ Function.support G, η (CubicPhaseMellin.ratio x) = 1) →
      ∀ P B M R : ℝ, 0 ≤ B → 0 ≤ M → 1 ≤ R →
      Integrable (fun u : Space 4 => (1+‖u‖)^2*‖verticalSpectrum G (fun _ => 1-c) u‖) →
      (∫ u : Space 4, (1+‖u‖)^2*‖verticalSpectrum G (fun _ => 1-c) u‖) ≤ B →
      (∀ t, ‖OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)‖ ≤
        (M/(1+|t|)^(1/2:ℝ))/(1+|t|/R)^4) →
      ‖∫ u : Space 4, verticalSpectrum (fun x => CubicPhaseMellin.phase P x*G x) (fun _ => 1-c) u*
        DualAllPrimes.principal χ (verticalLine (fun _ => 1-c) u)‖ ≤
        C*M*B*(q:ℝ)^(c+ε)*R^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := PrincipalEnvelope.exists_envelope_bound c ε hc hc2 hε hε1
  refine ⟨(1+‖(2*π:ℂ)⁻¹‖)*25*D,by positivity,?_⟩
  intro q _ hq χ hχ G a b hG ha hs η l r hη hl hηs hone P B M R hB hM hR hwi hwB hgb
  let g : ℝ → ℂ := fun t => OneDimensionalMellin.spectrum (CubicPhaseMellin.phaseProfile η P) (-t)
  have hg : AEStronglyMeasurable g :=
    ((OneDimensionalMellin.integrable_spectrum (CubicPhaseMellin.contDiff_phaseProfile hη P)
      hl ((CubicPhaseMellin.support_phaseProfile η P).trans hηs)).comp_neg).aestronglyMeasurable
  let V : ℝ := 25*D*M*(q:ℝ)^(c+ε)*R^(1/2+ε)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hin (u : Space 4) :
      ‖∫ t : ℝ, g t*DualAllPrimes.principal χ (DualLProduct.verticalSlice (fun _ => 1-c) u.ofLp t)‖ ≤
        V*(1+‖u‖)^2 := by
    obtain ⟨hi,hb⟩ := hdual q hq χ hχ u.ofLp R hR
    obtain ⟨_,h⟩ := PrincipalEnvelope.integral_norm_le hq χ hχ c hc hc2 u.ofLp hM hi hb hg hgb
    calc
      _ ≤ M*(D*(q:ℝ)^(c+ε)*(1+∑ i : Fin 4, |u i|)^(1+ε)*R^(1/2+ε)) :=
        (norm_integral_le_integral_norm _).trans h
      _ ≤ M*(D*(q:ℝ)^(c+ε)*(25*(1+‖u‖)^2)*R^(1/2+ε)) := by
        gcongr
        exact EnvelopedDualIntegral.offset_bound hε.le hε1 u
      _ = _ := by dsimp [V]; ring
  rw [phase_identity hq χ hχ c hc hc2 hG ha hs hη hl hηs hone P,norm_mul]
  have hout : ‖∫ u : Space 4, verticalSpectrum G (fun _ => 1-c) u * ∫ t : ℝ,
      g t*DualAllPrimes.principal χ (DualLProduct.verticalSlice (fun _ => 1-c) u.ofLp t)‖ ≤ V*B := by
    calc
      _ ≤ ∫ u : Space 4, V*((1+‖u‖)^2*‖verticalSpectrum G (fun _ => 1-c) u‖) :=
        norm_integral_le_of_norm_le (hwi.const_mul V) (Filter.Eventually.of_forall (fun u => by
          rw [norm_mul]
          calc
            _ ≤ ‖verticalSpectrum G (fun _ => 1-c) u‖*(V*(1+‖u‖)^2) :=
              mul_le_mul_of_nonneg_left (hin u) (norm_nonneg _)
            _ = _ := by ring))
      _ = V*(∫ u : Space 4, (1+‖u‖)^2*‖verticalSpectrum G (fun _ => 1-c) u‖) := integral_const_mul _ _
      _ ≤ V*B := mul_le_mul_of_nonneg_left hwB hV
  calc
    _ ≤ ‖(2*π:ℂ)⁻¹‖*(V*B) := mul_le_mul_of_nonneg_left hout (norm_nonneg _)
    _ ≤ (1+‖(2*π:ℂ)⁻¹‖)*(V*B) := by gcongr; linarith [norm_nonneg ((2*π:ℂ)⁻¹)]
    _ = _ := by dsimp [V]; ring

end DirichletWeylBound.PrincipalMeanMellin
