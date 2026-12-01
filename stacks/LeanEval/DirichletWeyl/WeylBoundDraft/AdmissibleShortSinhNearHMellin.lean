module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearHMellin
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearCompactIdentity
open AdmissibleShortSinhNearHSpectrum

def size (q : ℕ) (n : DyadicSeries.Scale) (R : ℝ) (e : Signs) (k : PhysicalProfileDyadic.Index 4) : ℝ :=
  1+SinhNearPhaseCoefficients.scale R (cubicScale q e (PhysicalProfileDyadic.scales k))
    (AdmissibleShortSinhNearHProfile.normalizedFrequency q n e (base (PhysicalProfileDyadic.scales k)))

/-- The actual two-center carrier has uniform Mellin decay with its full original
coefficient dependence; the middle-band premise concerns the physical base argument. -/
theorem exists_carrier_bound (ρ : Fin 4→ℝ) (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L s : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L → s^2=1 →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space 4,
      (1+‖t‖)^N*‖CompactLogMellin.transform (carrier χ T Δ R L s M v e k) (verticalLine ρ t)‖≤
        C*(size q v.2 R e k)^N := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearCompactMellin.exists_bound ρ N
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ R L s M v e k hΔ hDT hR hRT hL hs hTX t
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  exact hb χ T Δ _ _ s _ R _ L _ _ hΔ hDT h1 h2 hs
    (center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)) hR hRT hTX hL t

/-- Quantitative Mellin decay of the literal original low H profile. Every arithmetic
prefactor and all four physical dilation powers remain explicit. -/
theorem exists_bound (ρ : Fin 4→ℝ) (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space 4,
      (1+‖t‖)^N*‖verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*(size q v.2 R e k)^N := by
  obtain ⟨C,hC,hb⟩ := exists_carrier_bound ρ N
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T Δ R L M v e k hΔ hDT hR hRT hL hTX t
  have hpos := hb χ T Δ R L 1 M v e k hΔ hDT hR hRT hL (by norm_num) hTX t
  have hneg := hb χ T Δ R L (-1) M v e k hΔ hDT hR hRT hL (by norm_num) hTX t
  rw [spectrum_eq χ hΔ hDT hR L M v e k ρ t,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)) (by positivity)).trans
  simp only [norm_mul,MellinScaling.norm_factor _ (PhysicalProfileDyadic.scales_pos k)]
  calc
    _ = (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i)))*
      ((1+‖t‖)^N*‖CompactLogMellin.transform (carrier χ T Δ R L 1 M v e k) (verticalLine ρ t)‖+
       (1+‖t‖)^N*‖CompactLogMellin.transform (carrier χ T Δ R L (-1) M v e k) (verticalLine ρ t)‖) := by ring
    _ ≤ (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i)))*
      (C*(size q v.2 R e k)^N+C*(size q v.2 R e k)^N) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hpos hneg)
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _=>
            Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)))
    _ = _ := by ring
end DirichletWeylBound.AdmissibleShortSinhNearHMellin
