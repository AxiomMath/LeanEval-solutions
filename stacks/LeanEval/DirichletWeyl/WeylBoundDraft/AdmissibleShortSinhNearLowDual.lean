module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearLowMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinDualBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearLowDual
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized

/-- The original low H profile against the genuine nonprincipal arithmetic dual.
The finite-field input remains explicit; no family mass is assumed. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (r ε : ℝ) (hr : 1/2<r) (hε : 0<ε) (hε1 : ε≤1)
    (ρ : Fin 4→ℝ) (hρ : ∀i,r≤ρ i) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs)
        (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
      ‖∫t : Space 4,verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) ρ t*
        SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q true e) (verticalLine ρ t)‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*(AdmissibleShortSinhNearCubicScale.bound R L)^10*
          (q:ℝ)^(3/2+ε) := by
  obtain ⟨D,hD,hd⟩ := MellinDualBound.exists_mellin_bound hA hprime r ε hr hε hε1
  obtain ⟨B,hB,hb⟩ := AdmissibleShortSinhNearLowMellin.exists_bound ρ 10
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q _ hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
  have hh := hd q hq χ hχ (AdmissibleShortHProfile.twist q true e)
    (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k)
    (fun i=>PhysicalProfileDyadic.scales k i/2) (fun i=>2*PhysicalProfileDyadic.scales k i)
    (AdmissibleShortSinhNearHSpectrum.smooth χ hΔ hDT hR L M v e k)
    (fun i=>div_pos (PhysicalProfileDyadic.scales_pos k i) (by norm_num))
    (AdmissibleShortSinhNearHSpectrum.support χ T Δ R L M v e k)
    ρ hρ (B*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(ρ i))*(AdmissibleShortSinhNearCubicScale.bound R L)^10)
    (mul_nonneg (mul_nonneg (mul_nonneg hB.le (norm_nonneg _))
      (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)))
      (pow_nonneg (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le _))
    (hb χ T Δ R L M v e k hΔ hDT hR hRT hL hTX)
  exact hh.trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearLowDual
