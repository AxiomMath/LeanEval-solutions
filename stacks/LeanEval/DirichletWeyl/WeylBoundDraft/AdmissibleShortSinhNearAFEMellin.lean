module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearAFESize
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellinBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearAFEMellin
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson AFEParameterDecay
open AdmissibleShortSinhNearHSpectrum AdmissibleShortHGaussianNormalized

/-- Zeroth Mellin size bound uses the actual AFE factors and a fixed log support. -/
lemma exists_compact_bound (A : ℝ) (hA : 0<A) (ρ : Fin 4→ℝ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ) (m : Fin 3→ℝ)
      (a : BroadUniformLogProfile.Index),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<L → ∀t : Space 4,
      ‖CompactLogMellin.transform (AdmissibleShortSinhNearCompactProfile.profile χ T Δ Y₁ Y₂ s X R c L m a)
        (verticalLine ρ t)‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨B,hB,hb⟩ := AdmissibleShortSinhNearAFESize.exists_bound A hA
  obtain ⟨D,hD,hd⟩ := CompactLogMellinBounds.exists_bound
    (ProductMellin.isCompact_box (d:=4) (fun _=>-Real.log 2) (fun _=>Real.log 2)) ρ 0
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hL t
  have hT : 0<T := by nlinarith
  have hP := pair_pos A hT hY₁.le hY₂.le
  have hh := hd (AdmissibleShortSinhNearCompactProfile.profile χ T Δ Y₁ Y₂ s X R c L m a)
    (AdmissibleShortSinhNearCompactProfile.smooth_profile χ hΔ (by nlinarith) hY₁ hY₂ s X R c L m a)
    (AdmissibleShortSinhNearCompactProfile.support_profile χ T Δ Y₁ Y₂ s X R c L m a)
    (B*pair A T Y₁ Y₂) (mul_nonneg hB.le hP.le) (by
      intro j hj z _
      have he : j=0 := by omega
      subst j
      simpa only [norm_iteratedFDeriv_zero] using hb χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hL z) t
  simpa only [pow_zero,one_mul,mul_assoc] using hh

lemma exists_carrier_bound (A : ℝ) (hA : 0<A) (ρ : Fin 4→ℝ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L s : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ^2≤T → 0<L → ∀t : Space 4,
      ‖CompactLogMellin.transform (carrier χ T Δ R L s M v e k) (verticalLine ρ t)‖≤
        C*pair A T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2) := by
  obtain ⟨C,hC,hb⟩ := exists_compact_bound A hA ρ
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ R L s M v e k hΔ hDT hL t
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  exact hb χ T Δ _ _ s _ R _ L _ _ hΔ hDT h1 h2 hL t

/-- Actual low H Mellin spectrum with its original AFE suppression and all dilations. -/
theorem exists_bound (A : ℝ) (hA : 0<A) (ρ : Fin 4→ℝ) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
      (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ^2≤T → 0<R → 0<L → ∀t : Space 4,
      ‖verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*
          pair A T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2) := by
  obtain ⟨C,hC,hb⟩ := exists_carrier_bound A hA ρ
  refine ⟨2*C,by positivity,?_⟩
  intro q _ χ T Δ R L M v e k hΔ hDT hR hL t
  have hpos := hb χ T Δ R L 1 M v e k hΔ hDT hL t
  have hneg := hb χ T Δ R L (-1) M v e k hΔ hDT hL t
  rw [spectrum_eq χ hΔ (by nlinarith) hR L M v e k ρ t,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans
  simp only [norm_mul,MellinScaling.norm_factor _ (PhysicalProfileDyadic.scales_pos k)]
  calc
    _ = (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i)))*
      (‖CompactLogMellin.transform (carrier χ T Δ R L 1 M v e k) (verticalLine ρ t)‖+
       ‖CompactLogMellin.transform (carrier χ T Δ R L (-1) M v e k) (verticalLine ρ t)‖) := by ring
    _ ≤ (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i)))*
      (C*pair A T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)+
       C*pair A T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpos hneg)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)))
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortSinhNearAFEMellin
