module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearInterpolated
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMellinDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearPrincipalRaw
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson AFEParameterDecay
open AdmissibleShortHGaussianNormalized

/-- The complete original low principal contour, including every polar stratum,
retains both the true physical dilation and the original AFE saving. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : PhysicalProfileDyadic.Index 4),
      1≤Δ → Δ^2≤T → 0<R → R≤T → 0<L →
      T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
      ‖AnisotropicPrincipalProfile.error χ
        (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1+ε)) (fun _=>1+ε)‖≤
        C*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
          (∏i,(PhysicalProfileDyadic.scales k i)^(1+ε))*(q:ℝ)^ε*(AdmissibleShortSinhNearCubicScale.bound R L)^5*
          Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)) := by
  obtain ⟨D,hD,hd⟩ := PrincipalMellinDecay.exists_bound (1+ε) ε (by linarith) hε
  obtain ⟨B,hB,hb⟩ := AdmissibleShortSinhNearInterpolated.exists_bound (fun _=>1+ε)
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q _ hq χ hχ T Δ R L M v e k hΔ hDT hR hRT hL hTX
  have hsize := (AdmissibleShortSinhNearCubicScale.bound_pos hR hL).le
  have hP : 0≤∏i,(PhysicalProfileDyadic.scales k i)^(1+ε) := Finset.prod_nonneg
    (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
  have hh := hd q hq χ hχ (fun _=>1+ε) (fun _=>le_rfl)
    (verticalSpectrum (AdmissibleShortSinhNearHProfile.low χ T Δ R L M v e k) (fun _=>1+ε))
    (B*‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v (PhysicalProfileDyadic.scales k)‖*
      (∏i,(PhysicalProfileDyadic.scales k i)^(1+ε))*(AdmissibleShortSinhNearCubicScale.bound R L)^5*
      Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2)))
    (by positivity) (hb χ T Δ R L M v e k hΔ hDT hR hRT hL hTX)
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortSinhNearPrincipalRaw
