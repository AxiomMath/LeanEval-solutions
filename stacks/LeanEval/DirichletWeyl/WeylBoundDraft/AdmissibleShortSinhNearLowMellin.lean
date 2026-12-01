module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCubicScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLowMellin
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearHSpectrum

lemma carrier_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R s : ℝ) {L : ℝ} (hL : 0<L)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4)
    (hm : ∃i,8*L < |HActualMellin.realSigns e i*PhysicalProfileDyadic.scales k i.castSucc*
      DyadicPoisson.scales v.2 i/((q:ℝ)*PhysicalProfileDyadic.scales k 3)|) :
    carrier χ T Δ R L s M v e k=0 := by
  have he := SinhNearLowWindow.zero_of_large (AdmissibleShortHFullFamily.cutoffs q T M,k) hL
    (m:=AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k))) hm
  funext z
  simp only [carrier,AdmissibleShortSinhNearCompactProfile.profile,
    AdmissibleShortSinhNearCompactProfile.integrand,he,Pi.zero_apply,zero_mul,integral_zero]

/-- True low-frequency Mellin decay of the literal original H profile, uniform even in
inactive packets: the low mask itself supplies all frequency restrictions. -/
theorem exists_bound (ρ : Fin 4→ℝ) (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space 4,
      (1+‖t‖)^N*‖verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*(AdmissibleShortSinhNearCubicScale.bound R L)^N := by
  classical
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearHMellin.exists_bound ρ N
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ R L M v e k hΔ hDT hR hRT hL hTX t
  by_cases hm : ∀i,|AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k)) i|≤8*L
  · apply (hb χ T Δ R L M v e k hΔ hDT hR hRT hL hTX t).trans
    have hsize := AdmissibleShortSinhNearCubicScale.size_le v.2 e k (hΔ.trans hDT) hL hTX hm (R:=R)
    have hs : 0≤AdmissibleShortSinhNearHMellin.size q v.2 R e k := by
      unfold AdmissibleShortSinhNearHMellin.size
      have hh := SinhNearPhaseCoefficients.scale_pos hR
        (AdmissibleShortSinhNearCompactIdentity.cubicScale q e (PhysicalProfileDyadic.scales k))
        (AdmissibleShortSinhNearHProfile.normalizedFrequency q v.2 e (base (PhysicalProfileDyadic.scales k)))
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsize N)
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) (Finset.prod_nonneg
        (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)))
  · push Not at hm
    rw [spectrum_eq χ hΔ hDT hR L M v e k ρ t,
      carrier_zero χ T Δ R 1 hL M v e k hm,carrier_zero χ T Δ R (-1) hL M v e k hm]
    simp only [CompactLogMellin.transform,Pi.zero_apply,mul_zero,integral_zero,add_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) (Finset.prod_nonneg
      (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)))
      (pow_nonneg (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le N)
end DirichletWeylBound.AdmissibleShortSinhNearLowMellin
