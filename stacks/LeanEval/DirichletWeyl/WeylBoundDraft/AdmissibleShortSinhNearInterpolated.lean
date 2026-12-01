module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearAFEMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLowMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.NearMellinInterpolation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearInterpolated
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson AFEParameterDecay
open AdmissibleShortHGaussianNormalized

/-- Genuine low-H spectrum with integrable transverse decay and the needed AFE saving. -/
theorem exists_bound (ρ : Fin 4→ℝ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ^2≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space 4,
      (1+‖t‖)^5*‖verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*(AdmissibleShortSinhNearCubicScale.bound R L)^5*
          Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)) := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSinhNearAFEMellin.exists_bound 1 (by norm_num) ρ
  obtain ⟨B,hB,hb⟩ := AdmissibleShortSinhNearLowMellin.exists_bound ρ 10
  refine ⟨A+B+1,by positivity,?_⟩
  intro q _ χ T Δ R L M v e k hΔ hDT hR hRT hL hTX t
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT : 0<T := by nlinarith
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  have h0 := ha χ T Δ R L M v e k hΔ hDT hR hL t
  have h10 := hb χ T Δ R L M v e k hΔ (by nlinarith) hR hRT hL hTX t
  let m : ℝ := ‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
    (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))
  have hm : 0≤m := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
    (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _))
  have hh := NearMellinInterpolation.bound (w:=1+‖t‖) (norm_nonneg _) (by positivity)
    (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le (pair_pos 1 hT h1.le h2.le).le
    hA.le hB.le hm (by simpa only [m,mul_assoc] using h0) (by simpa only [m,mul_assoc] using h10)
  simpa only [m,mul_assoc] using hh

end DirichletWeylBound.AdmissibleShortSinhNearInterpolated
